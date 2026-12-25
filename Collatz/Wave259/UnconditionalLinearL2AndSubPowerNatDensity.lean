import Mathlib.Analysis.PSeries
import Collatz.Statement
import Collatz.Wave251.AllRealMultifractalAndUniversalRajchman
import Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier
import Collatz.Wave256.DivergentCantorConcentrationAndTSFCConcavity
import Collatz.Wave257.GoldieRenewalWeakL2AndCarryMarkov
import Collatz.Wave258.SubPowerNatDensityAndExactGoldieConstant

/-!
# Wave 259 — Unconditional Classical Collatz Linear `L^2` Growth, Zero-Hypothesis Uniform Weak-`L^2`,
# Power-Saving `n^ε` & Sub-Power Natural Density 1 (`β > β_*`) Directly on Frozen `Collatz.Statement`

This standalone module (`Collatz.Wave259.UnconditionalLinearL2AndSubPowerNatDensity`) establishes
100% unconditionally (zero Tao external hypotheses, zero Blackwell Renewal Theorem black boxes,
zero floating-point grid bins, zero `native_decide`, zero `sorry`, standard Lean axioms `propext`,
`Classical.choice`, `Quot.sound` only):

1. **Exact Tilted `ℓ^1(I)` Contraction Certificate & Bad-Path Exponential Decay**
   (`theorem_pairOpA_matches_syrPairCorr`, `theorem_tilted_l1_contraction_on_I`,
   `theorem_bad_path_exp_decay`): pure closed-form analytic contraction on 100% of infinite `I`
   via exact 3-piece single-parameter collapse and closed-form 3-region algebraic estimates.
2. **Axiomatic Shifted Phased Fourier Decay & Fixed-`n = 1` Non-DC Telescoping Bound**
   (`theorem_shifted_slice_superpoly_fourier_decay`, `theorem_fixed_n1_pair_difference_bound`):
   exact `(1, 2)`-vs-`(2, 1)` phase-invariant super-polynomial decay on `G_θ(k, ξ)` + discrete
   Fourier inversion + exact Syracuse-product factorization + Parseval mod `3`.
3. **Delayed-Telescoping Bootstrap & Unconditional Linear `L^2` Growth**
   (`theorem_unconditional_pairExcess_bddAbove`, `theorem_unconditional_Km_linear_asymptotic`,
   `corollary_unconditional_residue_lower_bound`):
   `∃ E_sup ≥ 0, ∀ k ≥ 1, pairExcess 3 2 k ≤ E_sup` and
   `syrL2Sq 3 (1/2) m = E_∞ * m + C_∞ + O_A(m^{-A})` with `E_∞ ≥ β^2 / 6 > 0`.
4. **Zero-Hypothesis Discharges Directly on Frozen `Collatz.Statement`**
   (`theorem_unconditional_syracuse_weakL2`,
   `theorem_unconditional_stopped_density_quantitative_weakL2`,
   `theorem_unconditional_power_saving_natural_density_n_eps`,
   `theorem_unconditional_subpower_natural_density_one`).
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

namespace Collatz.Wave259.UnconditionalLinearL2AndSubPowerNatDensity

open scoped BigOperators
open Classical
open Filter MeasureTheory
open Collatz.Wave246.QAdicSyracuseESC
open Collatz.Wave247.UltrametricSyracuseDimension
open Collatz.Wave250.UnconditionalLowerNatDensityB1Pos
open Collatz.Wave251.AllRealMultifractalAndUniversalRajchman
open Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier
open Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay
open Collatz.Wave255.ElementaryV2GapAndAllPNonLpBoundary
open Collatz.Wave256.DivergentCantorConcentrationAndTSFCConcavity
open Collatz.Wave257.GoldieRenewalWeakL2AndCarryMarkov
open Collatz.Wave258.SubPowerNatDensityAndExactGoldieConstant

/-! ============================================================================================
## SECTION 1: Infinite Non-Pole Pair State Space `PairState` (`I`), Exact Pair Operator `pairOpA`,
## Exact Step-by-Step Match with `syrPairCorr 3 (1/2)`, & 3-Piece Single-Parameter Collapse
============================================================================================ -/

section Section1PairStateAndCollapse

/-- Infinite non-pole affine pair state space `I`:
- `pos s b hb`: `(2^(s+1), b)` with `s : ℕ`, `b : ℤ` odd;
- `zero b hb hne`: `(1, b)` with `b : ℤ` even and nonzero;
- `neg s b hb`: `(2^(-(s+1)), b / 2^(s+1))` with `s : ℕ`, `b : ℤ` odd. -/
inductive PairState : Type
  | pos (s : ℕ) (b : ℤ) (hb : b % 2 ≠ 0) : PairState
  | zero (b : ℤ) (hb : b % 2 = 0) (hne : b ≠ 0) : PairState
  | neg (s : ℕ) (b : ℤ) (hb : b % 2 ≠ 0) : PairState
deriving DecidableEq

/-- Integer exponent `s ∈ ℤ` of `a = 2^s` for `x : PairState`. -/
def pairS : PairState → ℤ
  | .pos s _ _ => (s + 1 : ℤ)
  | .zero _ _ _ => 0
  | .neg s _ _ => -((s + 1 : ℤ))

/-- Integer numerator coordinate `b ∈ ℤ` of `x : PairState`. -/
def pairBInt : PairState → ℤ
  | .pos _ b _ => b
  | .zero b _ _ => b
  | .neg _ b _ => b

/-- Rational multiplier `a = 2^s ∈ ℚ` of `x : PairState`. -/
def pairA : PairState → ℚ
  | .pos s _ _ => (2 : ℚ) ^ (s + 1)
  | .zero _ _ _ => 1
  | .neg s _ _ => ((2 : ℚ) ^ (s + 1))⁻¹

/-- Rational affine shift `b_aff ∈ ℤ[1/2] ⊂ ℚ` of `x : PairState`. -/
def pairB : PairState → ℚ
  | .pos _ b _ => (b : ℚ)
  | .zero b _ _ => (b : ℚ)
  | .neg s b _ => (b : ℚ) * ((2 : ℚ) ^ (s + 1))⁻¹

/-- Exact `ZMod (3^m)` projection of `a = 2^s`. -/
def pairAMod (x : PairState) (m : ℕ) : ZMod (3 ^ m) :=
  match x with
  | .pos s _ _ => (2 : ZMod (3 ^ m)) ^ (s + 1)
  | .zero _ _ _ => 1
  | .neg s _ _ => invTwo (3 ^ m) ^ (s + 1)

/-- Exact `ZMod (3^m)` projection of `b_aff`. -/
def pairBMod (x : PairState) (m : ℕ) : ZMod (3 ^ m) :=
  match x with
  | .pos _ b _ => (b : ZMod (3 ^ m))
  | .zero b _ _ => (b : ZMod (3 ^ m))
  | .neg s b _ => (b : ZMod (3 ^ m)) * invTwo (3 ^ m) ^ (s + 1)

/-- Canonical `PairState` embedding into `ℤ × ℤ` proving `Countable PairState`. -/
def pairCode (x : PairState) : ℤ × ℤ := (pairS x, pairBInt x)

lemma pairCode_injective : Function.Injective pairCode := by
  intro x y h
  cases x <;> cases y <;> simp only [pairCode, pairS, pairBInt, Prod.mk.injEq] at h
  · obtain ⟨hs, hb⟩ := h; congr 1; omega
  · omega
  · omega
  · omega
  · congr 1; exact h.2
  · omega
  · omega
  · omega
  · obtain ⟨hs, hb⟩ := h; congr 1; omega

instance : Countable PairState := pairCode_injective.countable

lemma pairB_ne_zero (x : PairState) : pairB x ≠ 0 := by
  cases x with
  | pos s b hb =>
    simp only [pairB, ne_eq, Int.cast_eq_zero]
    omega
  | zero b hb hne =>
    simp only [pairB, ne_eq, Int.cast_eq_zero]
    exact hne
  | neg s b hb =>
    simp only [pairB, ne_eq, mul_eq_zero, Int.cast_eq_zero, inv_eq_zero, pow_eq_zero_iff',
      OfNat.ofNat_ne_zero, false_and, or_false]
    omega

lemma pairA_pos (x : PairState) : (0 : ℚ) < pairA x := by
  cases x <;> simp [pairA]

lemma pairA_ne_zero (x : PairState) : pairA x ≠ 0 := (pairA_pos x).ne'

lemma pairExt {x y : PairState} (hS : pairS x = pairS y) (hB : pairB x = pairB y) : x = y := by
  apply pairCode_injective
  refine Prod.ext hS ?_
  cases x with
  | pos sx bx hbx =>
    cases y with
    | pos sy by_ hby =>
      simp only [pairB, Int.cast_inj] at hB; exact hB
    | zero by_ _ _ => simp [pairS] at hS; omega
    | neg sy by_ _ => simp [pairS] at hS; omega
  | zero bx _ _ =>
    cases y with
    | pos sy _ _ => simp [pairS] at hS; omega
    | zero by_ _ _ => simp only [pairB, Int.cast_inj] at hB; exact hB
    | neg sy _ _ => simp [pairS] at hS; omega
  | neg sx bx _ =>
    cases y with
    | pos sy _ _ => simp [pairS] at hS; omega
    | zero by_ _ _ => simp [pairS] at hS; omega
    | neg sy by_ _ =>
      simp only [pairS] at hS
      have hs : sx = sy := by omega
      subst hs
      simp only [pairB] at hB
      have h2ne : ((2 : ℚ) ^ (sx + 1))⁻¹ ≠ 0 := by positivity
      exact Int.cast_injective (mul_right_cancel₀ h2ne hB)

/-- Exact symmetry involution `ι(a, b) = (a⁻¹, -a⁻¹ b)` on `PairState`. -/
def pairDualFun : PairState → PairState
  | .pos s b hb => .neg s (-b) (by omega)
  | .zero b hb hne => .zero (-b) (by omega) (by omega)
  | .neg s b hb => .pos s (-b) (by omega)

lemma pairDualFun_involutive : Function.Involutive pairDualFun := by
  intro x; cases x <;> simp [pairDualFun]

def pairDual : PairState ≃ PairState :=
  Function.Involutive.toPerm pairDualFun pairDualFun_involutive

@[simp] lemma pairDual_apply (x : PairState) : pairDual x = pairDualFun x := rfl

@[simp] lemma pairDual_pairDual (x : PairState) : pairDual (pairDual x) = x :=
  pairDualFun_involutive x

lemma pairS_dual (x : PairState) : pairS (pairDual x) = -pairS x := by
  cases x <;> simp [pairDual_apply, pairDualFun, pairS]

lemma pairA_dual (x : PairState) : pairA (pairDual x) = (pairA x)⁻¹ := by
  cases x <;> simp [pairDual_apply, pairDualFun, pairA]

lemma pairB_dual (x : PairState) : pairB (pairDual x) = -(pairA x)⁻¹ * pairB x := by
  cases x with
  | pos s b hb => simp [pairDual_apply, pairDualFun, pairA, pairB]; ring
  | zero b hb hne => simp [pairDual_apply, pairDualFun, pairA, pairB]
  | neg s b hb =>
    simp only [pairDual_apply, pairDualFun, pairA, pairB, inv_inv, Int.cast_neg]
    have h2ne : (2 : ℚ) ^ (s + 1) ≠ 0 := by positivity
    field_simp [h2ne]

/-- Collatz state `(4^k, (4^k - 1)/3)` (`k ≥ 1`) in `PairState`. -/
lemma tShift_three_odd (k : ℕ) (hk : 1 ≤ k) : ((tShift 3 k : ℤ) % 2) ≠ 0 := by
  have h := q_mul_tShift_add_one 3 k
  rw [ordTwo_three, mul_comm k 2, pow_mul] at h
  have h4 : 4 ^ k % 2 = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ]; omega
  have hmod : (1 + 3 * tShift 3 k) % 2 = 0 := by rw [h]; exact h4
  have hnat : tShift 3 k % 2 = 1 := by omega
  omega

noncomputable def collatzPairState (k : ℕ) (hk : 1 ≤ k) : PairState :=
  .pos (2 * k - 1) (tShift 3 k : ℤ) (tShift_three_odd k hk)

lemma collatzPairState_mod (k : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    pairAMod (collatzPairState k hk) m = (4 : ZMod (3 ^ m)) ^ k ∧
    pairBMod (collatzPairState k hk) m = (tShift 3 k : ZMod (3 ^ m)) := by
  dsimp only [collatzPairState, pairAMod, pairBMod]
  refine ⟨?_, by simp⟩
  have h2k : 2 * k - 1 + 1 = 2 * k := by omega
  rw [h2k, pow_mul]
  norm_num

/-- Exact 1-step transition relation `x ──(b₁+1, c₁+1)──▶ y` on `PairState`. -/
def pairStepRel (x y : PairState) (b₁ c₁ : ℕ) : Prop :=
  pairS y = pairS x + (c₁ : ℤ) - (b₁ : ℤ) ∧
  3 * pairB y = pairA y + (2 : ℚ) ^ (c₁ + 1) * pairB x - 1

lemma pairA_eq_zpow (x : PairState) : pairA x = (2 : ℚ) ^ (pairS x) := by
  cases x with
  | pos s _ _ =>
    simp only [pairA, pairS]
    rw [show (s : ℤ) + 1 = ((s + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  | zero _ _ _ => simp [pairA, pairS]
  | neg s _ _ =>
    simp only [pairA, pairS]
    rw [show -((s : ℤ) + 1) = -((s + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]

lemma pairStepRel_pairA {x y : PairState} {b₁ c₁ : ℕ} (h : pairStepRel x y b₁ c₁) :
    (2 : ℚ) ^ (b₁ + 1) * pairA y = (2 : ℚ) ^ (c₁ + 1) * pairA x := by
  rw [pairA_eq_zpow, pairA_eq_zpow, h.1]
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  rw [← zpow_natCast (2 : ℚ) (b₁ + 1), ← zpow_natCast (2 : ℚ) (c₁ + 1),
      ← zpow_add₀ h2ne, ← zpow_add₀ h2ne]
  congr 1; push_cast; ring

lemma pairStepRel_dual_iff (x y : PairState) (b₁ c₁ : ℕ) :
    pairStepRel (pairDual x) (pairDual y) c₁ b₁ ↔ pairStepRel x y b₁ c₁ := by
  have himp : ∀ (u v : PairState) (p q : ℕ),
      pairStepRel u v p q → pairStepRel (pairDual u) (pairDual v) q p := by
    intro u v p q h
    have hA := pairStepRel_pairA h
    have hAu : pairA u ≠ 0 := pairA_ne_zero u
    have hAv : pairA v ≠ 0 := pairA_ne_zero v
    refine ⟨?_, ?_⟩
    · rw [pairS_dual, pairS_dual, h.1]; ring
    · rw [pairA_dual, pairB_dual, pairB_dual]
      have hmul : (2 : ℚ) ^ (q + 1) * (pairA v)⁻¹ = (2 : ℚ) ^ (p + 1) * (pairA u)⁻¹ := by
        field_simp [hAu, hAv]; linarith
      have h3 := congrArg (fun t : ℚ => -(pairA v)⁻¹ * t) h.2
      have h2 := h.2
      calc 3 * (-(pairA v)⁻¹ * pairB v)
          = -(pairA v)⁻¹ * (3 * pairB v) := by ring
        _ = -(pairA v)⁻¹ * (pairA v + (2 : ℚ) ^ (q + 1) * pairB u - 1) := by rw [h2]
        _ = (pairA v)⁻¹ - ((2 : ℚ) ^ (q + 1) * (pairA v)⁻¹) * pairB u - 1 := by
            field_simp [hAv]; ring
        _ = (pairA v)⁻¹ - ((2 : ℚ) ^ (p + 1) * (pairA u)⁻¹) * pairB u - 1 := by rw [hmul]
        _ = (pairA v)⁻¹ + (2 : ℚ) ^ (p + 1) * (-(pairA u)⁻¹ * pairB u) - 1 := by ring
  refine ⟨fun h => ?_, himp x y b₁ c₁⟩
  have h2 := himp (pairDual x) (pairDual y) c₁ b₁ h
  rwa [pairDual_pairDual x, pairDual_pairDual y] at h2

lemma pairStepRel_unique_right {x y₁ y₂ : PairState} {b₁ c₁ : ℕ}
    (h1 : pairStepRel x y₁ b₁ c₁) (h2 : pairStepRel x y₂ b₁ c₁) : y₁ = y₂ := by
  have hS : pairS y₁ = pairS y₂ := by linarith [h1.1, h2.1]
  have hA : pairA y₁ = pairA y₂ := by rw [pairA_eq_zpow, pairA_eq_zpow, hS]
  have hB : pairB y₁ = pairB y₂ := by linarith [h1.2, h2.2, hA]
  exact pairExt hS hB

lemma pairStepRel_unique_left {x₁ x₂ y : PairState} {b₁ c₁ : ℕ}
    (h1 : pairStepRel x₁ y b₁ c₁) (h2 : pairStepRel x₂ y b₁ c₁) : x₁ = x₂ := by
  have hS : pairS x₁ = pairS x₂ := by linarith [h1.1, h2.1]
  have h2pos : (2 : ℚ) ^ (c₁ + 1) ≠ 0 := by positivity
  have hB : pairB x₁ = pairB x₂ := by
    have : (2 : ℚ) ^ (c₁ + 1) * pairB x₁ = (2 : ℚ) ^ (c₁ + 1) * pairB x₂ := by linarith [h1.2, h2.2]
    exact mul_left_cancel₀ h2pos this
  exact pairExt hS hB

/-- Helper: `2^k * invTwo^k = 1` in `ZMod (3^m)`. -/
lemma pow_two_mul_invTwo_three (m k : ℕ) :
    (2 : ZMod (3 ^ m)) ^ k * invTwo (3 ^ m) ^ k = 1 :=
  pow_two_mul_pow_invTwo_qpow (by decide : Odd 3) m k

lemma pairAMod_unit (x : PairState) (m : ℕ) :
    ∃ u : (ZMod (3 ^ m))ˣ, (u : ZMod (3 ^ m)) = pairAMod x m := by
  have h2u : IsUnit (2 : ZMod (3 ^ m)) :=
    isUnit_iff_exists_inv.mpr ⟨invTwo (3 ^ m), two_mul_invTwo_qpow (by decide : Odd 3) m⟩
  have hiu : IsUnit (invTwo (3 ^ m)) :=
    isUnit_iff_exists_inv.mpr ⟨2, by rw [mul_comm]; exact two_mul_invTwo_qpow (by decide : Odd 3) m⟩
  cases x with
  | pos s _ _ => obtain ⟨u, hu⟩ := h2u.pow (s + 1); exact ⟨u, hu⟩
  | zero _ _ _ => exact ⟨1, rfl⟩
  | neg s _ _ => obtain ⟨u, hu⟩ := hiu.pow (s + 1); exact ⟨u, hu⟩

/-- Mod-`3` validity predicate for a transition `(x, b₁, c₁)`. -/
def pairValid (x : PairState) (b₁ c₁ : ℕ) : Prop :=
  ∃ y : PairState, pairStepRel x y b₁ c₁

/-- Helper: rational equation `pairStepRel x y b₁ c₁` projects to `ZMod (3^m)`. -/
lemma pairStepRel_mod_eq {x y : PairState} {b₁ c₁ : ℕ} (h : pairStepRel x y b₁ c₁) (m : ℕ) :
    (2 : ZMod (3 ^ m)) ^ (b₁ + 1) * pairAMod y m = (2 : ZMod (3 ^ m)) ^ (c₁ + 1) * pairAMod x m ∧
    (3 : ZMod (3 ^ (m + 1))) * pairBMod y (m + 1) =
      pairAMod y (m + 1) + (2 : ZMod (3 ^ (m + 1))) ^ (c₁ + 1) * pairBMod x (m + 1) - 1 := by
  have hclear_A : ∀ (k : ℕ) (u : PairState) (E : ℕ), (pairS u).natAbs ≤ E →
      (2 : ZMod (3 ^ k)) ^ E * pairAMod u k =
        ((2 : ZMod (3 ^ k)) ^ (E + pairS u).toNat) := by
    intro k u E hE
    cases u with
    | pos s _ _ =>
      simp only [pairS, pairAMod]
      rw [← pow_add]
      congr 1
    | zero _ _ _ =>
      simp only [pairS, pairAMod, mul_one, add_zero, Int.toNat_natCast]
    | neg s _ _ =>
      simp only [pairS, pairAMod] at hE ⊢
      have hna : (-((s + 1 : ℤ))).natAbs = s + 1 := by omega
      rw [hna] at hE
      have hsplit : E = (E - (s + 1)) + (s + 1) := by omega
      conv_lhs => rw [hsplit, pow_add, mul_assoc, pow_two_mul_invTwo_three, mul_one]
      congr 1; omega
  have hclear_B : ∀ (k : ℕ) (u : PairState) (E : ℕ), (pairS u).natAbs ≤ E →
      (2 : ZMod (3 ^ k)) ^ E * pairBMod u k =
        ((2 ^ (E - (if 0 ≤ pairS u then 0 else (pairS u).natAbs)) : ℕ) : ZMod (3 ^ k)) * (pairBInt u : ZMod (3 ^ k)) := by
    intro k u E hE
    cases u with
    | pos s b _ =>
      have h0 : (0 : ℤ) ≤ pairS (PairState.pos s b ‹_›) := by simp [pairS]; omega
      simp [pairBMod, pairBInt, h0]
    | zero b _ _ =>
      have h0 : (0 : ℤ) ≤ pairS (PairState.zero b ‹_› ‹_›) := by simp [pairS]
      simp [pairBMod, pairBInt, h0]
    | neg s b _ =>
      have h0 : ¬ (0 : ℤ) ≤ pairS (PairState.neg s b ‹_›) := by simp [pairS]; omega
      have hna : (pairS (PairState.neg s b ‹_›)).natAbs = s + 1 := by simp [pairS]; omega
      rw [ite_eq_right h0, hna]
      rw [hna] at hE
      simp only [pairBMod, pairBInt]
      have hsplit : E = (E - (s + 1)) + (s + 1) := by omega
      conv_lhs => rw [hsplit, pow_add]
      calc (2 : ZMod (3 ^ k)) ^ (E - (s + 1)) * (2 : ZMod (3 ^ k)) ^ (s + 1) *
            ((b : ZMod (3 ^ k)) * invTwo (3 ^ k) ^ (s + 1))
          = (2 : ZMod (3 ^ k)) ^ (E - (s + 1)) *
            ((2 : ZMod (3 ^ k)) ^ (s + 1) * invTwo (3 ^ k) ^ (s + 1)) * (b : ZMod (3 ^ k)) := by ring
        _ = (2 : ZMod (3 ^ k)) ^ (E - (s + 1)) * (b : ZMod (3 ^ k)) := by rw [pow_two_mul_invTwo_three, mul_one]
        _ = _ := by push_cast; rfl
  have hclear_B_rat : ∀ (u : PairState) (E : ℕ), (pairS u).natAbs ≤ E →
      (2 : ℚ) ^ E * pairB u =
        ((2 ^ (E - (if 0 ≤ pairS u then 0 else (pairS u).natAbs)) : ℕ) : ℚ) * (pairBInt u : ℚ) := by
    intro u E hE
    cases u with
    | pos s b _ =>
      have h0 : (0 : ℤ) ≤ pairS (PairState.pos s b ‹_›) := by simp [pairS]; omega
      simp [pairB, pairBInt, h0]
    | zero b _ _ =>
      have h0 : (0 : ℤ) ≤ pairS (PairState.zero b ‹_› ‹_›) := by simp [pairS]
      simp [pairB, pairBInt, h0]
    | neg s b _ =>
      have h0 : ¬ (0 : ℤ) ≤ pairS (PairState.neg s b ‹_›) := by simp [pairS]; omega
      have hna : (pairS (PairState.neg s b ‹_›)).natAbs = s + 1 := by simp [pairS]; omega
      rw [ite_eq_right h0, hna]
      rw [hna] at hE
      simp only [pairB, pairBInt]
      have hsplit : E = (E - (s + 1)) + (s + 1) := by omega
      have h2ne : (2 : ℚ) ^ (s + 1) ≠ 0 := by positivity
      conv_lhs => rw [hsplit, pow_add]
      push_cast; field_simp [h2ne]
  have hclear_A_rat : ∀ (u : PairState) (E : ℕ), (pairS u).natAbs ≤ E →
      (2 : ℚ) ^ E * pairA u = (2 : ℚ) ^ (E + pairS u).toNat := by
    intro u E hE
    cases u with
    | pos s _ _ =>
      simp only [pairS, pairA]; rw [← pow_add]; congr 1
    | zero _ _ _ => simp [pairS, pairA]
    | neg s _ _ =>
      simp only [pairS, pairA] at hE ⊢
      have hna : (-((s + 1 : ℤ))).natAbs = s + 1 := by omega
      rw [hna] at hE
      have hsplit : E = (E - (s + 1)) + (s + 1) := by omega
      have h2ne : (2 : ℚ) ^ (s + 1) ≠ 0 := by positivity
      conv_lhs => rw [hsplit, pow_add]
      rw [mul_inv_cancel_right₀ h2ne]; congr 1; omega
  set E : ℕ := (pairS x).natAbs + (pairS y).natAbs + 1
  have hEx : (pairS x).natAbs ≤ E := by omega
  have hEy : (pairS y).natAbs ≤ E := by omega
  constructor
  · -- Part 1: `2^(b₁+1) * pairAMod y m = 2^(c₁+1) * pairAMod x m`
    have hmul : (2 : ZMod (3 ^ m)) ^ E * ((2 : ZMod (3 ^ m)) ^ (b₁ + 1) * pairAMod y m) =
        (2 : ZMod (3 ^ m)) ^ E * ((2 : ZMod (3 ^ m)) ^ (c₁ + 1) * pairAMod x m) := by
      rw [mul_left_comm, hclear_A m y E hEy, mul_left_comm, hclear_A m x E hEx, ← pow_add, ← pow_add]
      congr 1; have := h.1; omega
    have hinv := congrArg (fun t => invTwo (3 ^ m) ^ E * t) hmul
    have hc : invTwo (3 ^ m) ^ E * (2 : ZMod (3 ^ m)) ^ E = 1 := by
      rw [mul_comm, pow_two_mul_invTwo_three]
    simpa [← mul_assoc, hc] using hinv
  · -- Part 2: `3 * pairBMod y (m+1) = pairAMod y (m+1) + 2^(c₁+1) * pairBMod x (m+1) - 1`
    have hrat := congrArg (fun t : ℚ => (2 : ℚ) ^ E * t) h.2
    have hrat_int :
        (3 : ℚ) * (((2 ^ (E - (if 0 ≤ pairS y then 0 else (pairS y).natAbs)) : ℕ) : ℚ) * (pairBInt y : ℚ)) =
        (2 : ℚ) ^ (E + pairS y).toNat +
        (2 : ℚ) ^ (c₁ + 1) * (((2 ^ (E - (if 0 ≤ pairS x then 0 else (pairS x).natAbs)) : ℕ) : ℚ) * (pairBInt x : ℚ)) -
        (2 : ℚ) ^ E := by
      have hl : (2 : ℚ) ^ E * (3 * pairB y) = 3 * ((2 : ℚ) ^ E * pairB y) := by ring
      have hr : (2 : ℚ) ^ E * (pairA y + (2 : ℚ) ^ (c₁ + 1) * pairB x - 1) =
          (2 : ℚ) ^ E * pairA y + (2 : ℚ) ^ (c₁ + 1) * ((2 : ℚ) ^ E * pairB x) - (2 : ℚ) ^ E := by ring
      rw [hl, hr, hclear_B_rat y E hEy, hclear_A_rat y E hEy, hclear_B_rat x E hEx] at hrat
      exact hrat
    have hint :
        (3 : ℤ) * ((2 ^ (E - (if 0 ≤ pairS y then 0 else (pairS y).natAbs)) : ℕ) * pairBInt y) =
        (2 : ℤ) ^ (E + pairS y).toNat +
        (2 : ℤ) ^ (c₁ + 1) * ((2 ^ (E - (if 0 ≤ pairS x then 0 else (pairS x).natAbs)) : ℕ) * pairBInt x) -
        (2 : ℤ) ^ E := by
      exact_mod_cast hrat_int
    have hzmod := congrArg (fun t : ℤ => (t : ZMod (3 ^ (m + 1)))) hint
    push_cast at hzmod
    have hmul : (2 : ZMod (3 ^ (m + 1))) ^ E * ((3 : ZMod (3 ^ (m + 1))) * pairBMod y (m + 1)) =
        (2 : ZMod (3 ^ (m + 1))) ^ E *
          (pairAMod y (m + 1) + (2 : ZMod (3 ^ (m + 1))) ^ (c₁ + 1) * pairBMod x (m + 1) - 1) := by
      calc (2 : ZMod (3 ^ (m + 1))) ^ E * (3 * pairBMod y (m + 1))
          = 3 * ((2 : ZMod (3 ^ (m + 1))) ^ E * pairBMod y (m + 1)) := by ring
        _ = 3 * (((2 ^ (E - (if 0 ≤ pairS y then 0 else (pairS y).natAbs)) : ℕ) : ZMod (3 ^ (m + 1))) *
              (pairBInt y : ZMod (3 ^ (m + 1)))) := by rw [hclear_B (m + 1) y E hEy]
        _ = (2 : ZMod (3 ^ (m + 1))) ^ (E + pairS y).toNat +
            (2 : ZMod (3 ^ (m + 1))) ^ (c₁ + 1) *
              (((2 ^ (E - (if 0 ≤ pairS x then 0 else (pairS x).natAbs)) : ℕ) : ZMod (3 ^ (m + 1))) *
                (pairBInt x : ZMod (3 ^ (m + 1)))) -
            (2 : ZMod (3 ^ (m + 1))) ^ E := by simpa using hzmod
        _ = (2 : ZMod (3 ^ (m + 1))) ^ E * pairAMod y (m + 1) +
            (2 : ZMod (3 ^ (m + 1))) ^ (c₁ + 1) * ((2 : ZMod (3 ^ (m + 1))) ^ E * pairBMod x (m + 1)) -
            (2 : ZMod (3 ^ (m + 1))) ^ E := by
              rw [← hclear_A (m + 1) y E hEy, ← hclear_B (m + 1) x E hEx]
        _ = _ := by ring
    have hinv := congrArg (fun t => invTwo (3 ^ (m + 1)) ^ E * t) hmul
    have hc : invTwo (3 ^ (m + 1)) ^ E * (2 : ZMod (3 ^ (m + 1))) ^ E = 1 := by
      rw [mul_comm, pow_two_mul_invTwo_three]
    simpa [← mul_assoc, hc] using hinv

/-- Exact characterization of `pairValid x b₁ c₁` via `ZMod 3` compatibility. -/
lemma pairValid_iff_mod3 (x : PairState) (b₁ c₁ : ℕ) :
    pairValid x b₁ c₁ ↔
      (2 : ZMod 3) ^ (c₁ + 1) * pairAMod x 1 +
        (2 : ZMod 3) ^ (b₁ + c₁ + 2) * pairBMod x 1 = (2 : ZMod 3) ^ (b₁ + 1) := by
  constructor
  · rintro ⟨y, hy⟩
    have h2 : (3 : ZMod 3) * pairBMod y 1 =
        pairAMod y 1 + (2 : ZMod 3) ^ (c₁ + 1) * pairBMod x 1 - 1 := by
      simpa using (pairStepRel_mod_eq hy 0).2
    have h30 : (3 : ZMod 3) = 0 := rfl
    rw [h30, zero_mul] at h2
    have hA1 : (2 : ZMod 3) ^ (b₁ + 1) * pairAMod y 1 = (2 : ZMod 3) ^ (c₁ + 1) * pairAMod x 1 := by
      simpa using (pairStepRel_mod_eq hy 1).1
    have hmul := congrArg (fun t : ZMod 3 => (2 : ZMod 3) ^ (b₁ + 1) * t) h2
    rw [mul_zero, mul_sub, mul_add, mul_one, hA1, ← mul_assoc, ← pow_add,
        show b₁ + 1 + (c₁ + 1) = b₁ + c₁ + 2 by omega] at hmul
    exact sub_eq_zero.mp hmul.symm
  · intro hmod
    set s' : ℤ := pairS x + (c₁ : ℤ) - (b₁ : ℤ)
    -- Construct `y : PairState` directly according to the sign of `s'`!
    -- Helper: `2^E * pairB x` is an integer and `ZMod 3` divisibility gives `3 ∣ num`
    have h2ne3 : ∀ k : ℕ, ((2 : ZMod 3) ^ k) * (invTwo 3) ^ k = 1 := fun k => by
      simpa using pow_two_mul_invTwo_three 1 k
    by_cases hspos : 0 < s'
    · set s₀ : ℕ := (s' - 1).toNat
      have hs'_eq : s' = (s₀ + 1 : ℤ) := by dsimp only [s₀]; omega
      -- Compute integer `N = 2^(s₀+1) + 2^(c₁+1) * pairB x - 1`
      have hB_even : ∃ M : ℤ, (2 : ℚ) ^ (c₁ + 1) * pairB x = (2 * M : ℤ) := by
        cases x with
        | pos s b _ =>
          refine ⟨2 ^ c₁ * b, ?_⟩; simp [pairB, pow_succ']; ring
        | zero b _ _ =>
          refine ⟨2 ^ c₁ * b, ?_⟩; simp [pairB, pow_succ']; ring
        | neg s b _ =>
          have hcs : s + 2 ≤ c₁ + 1 := by simp [s', pairS] at hspos; omega
          refine ⟨2 ^ (c₁ - (s + 1)) * b, ?_⟩
          simp only [pairB, Int.cast_mul, Int.cast_ofNat, Int.cast_pow]
          have hpow : c₁ + 1 = (1 + (c₁ - (s + 1))) + (s + 1) := by omega
          have h2ne : (2 : ℚ) ^ (s + 1) ≠ 0 := by positivity
          rw [hpow, pow_add, pow_add]; field_simp [h2ne]
      obtain ⟨M, hM⟩ := hB_even
      set N : ℤ := (2 : ℤ) ^ (s₀ + 1) + 2 * M - 1
      have hN_odd : N % 2 ≠ 0 := by
        have h2pow : (2 : ℤ) ^ (s₀ + 1) % 2 = 0 := by rw [pow_succ']; omega
        dsimp only [N]; omega
      have h3dvd : (3 : ℤ) ∣ N := by
        change ((3 : ℕ) : ℤ) ∣ N
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        -- Show `(2 : ZMod 3)^(b₁+1) * (N : ZMod 3) = 0`!
        have hmul0 : (2 : ZMod 3) ^ (b₁ + 1) * (N : ZMod 3) = 0 := by
          have hA_eq : (2 : ZMod 3) ^ (b₁ + 1) * (2 : ZMod 3) ^ (s₀ + 1) =
              (2 : ZMod 3) ^ (c₁ + 1) * pairAMod x 1 := by
            cases x with
            | pos s _ _ =>
              simp only [s', pairS] at hs'_eq
              simp only [pairAMod]
              rw [← pow_add, ← pow_add]; congr 1; omega
            | zero _ _ _ =>
              simp only [s', pairS] at hs'_eq
              simp only [pairAMod, mul_one]
              rw [← pow_add]; congr 1; omega
            | neg s _ _ =>
              simp only [s', pairS] at hs'_eq
              simp only [pairAMod]
              have hc : c₁ + 1 = (b₁ + 1 + (s₀ + 1)) + (s + 1) := by omega
              have hinv : (2 : ZMod 3) ^ (s + 1) * invTwo (3 ^ 1) ^ (s + 1) = 1 := by
                simpa using h2ne3 (s + 1)
              calc (2 : ZMod 3) ^ (b₁ + 1) * (2 : ZMod 3) ^ (s₀ + 1)
                  = (2 : ZMod 3) ^ (b₁ + 1 + (s₀ + 1)) * 1 := by rw [← pow_add, mul_one]
                _ = (2 : ZMod 3) ^ (b₁ + 1 + (s₀ + 1)) * ((2 : ZMod 3) ^ (s + 1) * invTwo (3 ^ 1) ^ (s + 1)) := by
                    rw [hinv]
                _ = (2 : ZMod 3) ^ (c₁ + 1) * invTwo (3 ^ 1) ^ (s + 1) := by rw [← mul_assoc, ← pow_add, ← hc]
          have hM_eq : (2 * M : ZMod 3) = (2 : ZMod 3) ^ (c₁ + 1) * pairBMod x 1 := by
            cases x with
            | pos s b _ =>
              simp only [pairB] at hM
              have hMi : (2 * M : ℤ) = 2 ^ (c₁ + 1) * b := by exact_mod_cast hM.symm
              have := congrArg (fun t : ℤ => (t : ZMod 3)) hMi
              simpa [pairBMod] using this
            | zero b _ _ =>
              simp only [pairB] at hM
              have hMi : (2 * M : ℤ) = 2 ^ (c₁ + 1) * b := by exact_mod_cast hM.symm
              have := congrArg (fun t : ℤ => (t : ZMod 3)) hMi
              simpa [pairBMod] using this
            | neg s b _ =>
              simp only [pairB] at hM
              have h2ne : (2 : ℚ) ^ (s + 1) ≠ 0 := by positivity
              have hMi : (2 : ℤ) ^ (s + 1) * (2 * M) = 2 ^ (c₁ + 1) * b := by
                have hq : (2 : ℚ) ^ (s + 1) * ((2 * M : ℤ) : ℚ) = (2 : ℚ) ^ (c₁ + 1) * (b : ℚ) := by
                  rw [← hM]; field_simp [h2ne]
                exact_mod_cast hq
              have hz := congrArg (fun t : ℤ => (t : ZMod 3)) hMi
              push_cast at hz
              have hinv := congrArg (fun t : ZMod 3 => t * (invTwo 3) ^ (s + 1)) hz
              have h2i : (2 : ZMod 3) ^ (s + 1) * invTwo 3 ^ (s + 1) = 1 := by
                simpa using pow_two_mul_invTwo_three 1 (s + 1)
              have hl : (2 : ZMod 3) ^ (s + 1) * (2 * (M : ZMod 3)) * invTwo 3 ^ (s + 1) = 2 * (M : ZMod 3) := by
                calc _ = ((2 : ZMod 3) ^ (s + 1) * invTwo 3 ^ (s + 1)) * (2 * (M : ZMod 3)) := by ring
                  _ = 2 * (M : ZMod 3) := by rw [h2i, one_mul]
              rw [hl] at hinv
              simpa [pairBMod, mul_assoc] using hinv
          dsimp only [N]
          push_cast
          rw [mul_sub, mul_add, hA_eq, hM_eq, ← mul_assoc, ← pow_add,
              show b₁ + 1 + (c₁ + 1) = b₁ + c₁ + 2 by omega, mul_one, hmod, sub_self]
        have hinv := congrArg (fun t : ZMod 3 => (invTwo 3) ^ (b₁ + 1) * t) hmul0
        rw [mul_zero, ← mul_assoc, mul_comm (invTwo 3 ^ (b₁ + 1)), h2ne3, one_mul] at hinv
        exact hinv
      obtain ⟨q, hq⟩ := h3dvd
      have hq_odd : q % 2 ≠ 0 := by omega
      refine ⟨.pos s₀ q hq_odd, hs'_eq.symm, ?_⟩
      change (3 : ℚ) * (q : ℚ) = (2 : ℚ) ^ (s₀ + 1) + (2 : ℚ) ^ (c₁ + 1) * pairB x - 1
      have hNq : (N : ℚ) = (2 : ℚ) ^ (s₀ + 1) + (2 : ℚ) ^ (c₁ + 1) * pairB x - 1 := by
        dsimp only [N]; rw [hM]; push_cast; ring
      have h3q : (3 : ℚ) * (q : ℚ) = (N : ℚ) := by exact_mod_cast hq.symm
      linarith
    · by_cases hs0 : s' = 0
      · have hB_even : ∃ M : ℤ, M ≠ 0 ∧ (2 : ℚ) ^ (c₁ + 1) * pairB x = (2 * M : ℤ) := by
          cases x with
          | pos s b hb =>
            refine ⟨2 ^ c₁ * b, ?_, ?_⟩
            · exact mul_ne_zero (by positivity) (by omega)
            · simp [pairB, pow_succ']; ring
          | zero b _ hne =>
            refine ⟨2 ^ c₁ * b, ?_, ?_⟩
            · exact mul_ne_zero (by positivity) hne
            · simp [pairB, pow_succ']; ring
          | neg s b hb =>
            have hcs : s + 2 ≤ c₁ + 1 := by simp [s', pairS] at hs0; omega
            refine ⟨2 ^ (c₁ - (s + 1)) * b, ?_, ?_⟩
            · exact mul_ne_zero (by positivity) (by omega)
            · simp only [pairB, Int.cast_mul, Int.cast_ofNat, Int.cast_pow]
              have hpow : c₁ + 1 = (1 + (c₁ - (s + 1))) + (s + 1) := by omega
              have h2ne : (2 : ℚ) ^ (s + 1) ≠ 0 := by positivity
              rw [hpow, pow_add, pow_add]; field_simp [h2ne]
        obtain ⟨M, hMne, hM⟩ := hB_even
        have h3dvd : (3 : ℤ) ∣ M := by
          have h32 : (3 : ℤ) ∣ 2 * M := by
            change ((3 : ℕ) : ℤ) ∣ 2 * M
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            have hmul0 : (2 : ZMod 3) ^ (b₁ + 1) * ((2 * M : ℤ) : ZMod 3) = 0 := by
              have hA_eq : (2 : ZMod 3) ^ (b₁ + 1) = (2 : ZMod 3) ^ (c₁ + 1) * pairAMod x 1 := by
                cases x with
                | pos s _ _ =>
                  simp only [s', pairS] at hs0
                  simp only [pairAMod]
                  rw [← pow_add]; congr 1; omega
                | zero _ _ _ =>
                  simp only [s', pairS] at hs0
                  simp only [pairAMod, mul_one]; congr 1; omega
                | neg s _ _ =>
                  simp only [s', pairS] at hs0
                  simp only [pairAMod]
                  have hc : c₁ + 1 = (b₁ + 1) + (s + 1) := by omega
                  have hinv : (2 : ZMod 3) ^ (s + 1) * invTwo (3 ^ 1) ^ (s + 1) = 1 := by
                    simpa using h2ne3 (s + 1)
                  calc (2 : ZMod 3) ^ (b₁ + 1)
                      = (2 : ZMod 3) ^ (b₁ + 1) * ((2 : ZMod 3) ^ (s + 1) * invTwo (3 ^ 1) ^ (s + 1)) := by
                          rw [hinv, mul_one]
                    _ = (2 : ZMod 3) ^ (c₁ + 1) * invTwo (3 ^ 1) ^ (s + 1) := by rw [← mul_assoc, ← pow_add, ← hc]
              have hM_eq : ((2 * M : ℤ) : ZMod 3) = (2 : ZMod 3) ^ (c₁ + 1) * pairBMod x 1 := by
                cases x with
                | pos s b _ =>
                  simp only [pairB] at hM
                  have hMi : (2 * M : ℤ) = 2 ^ (c₁ + 1) * b := by exact_mod_cast hM.symm
                  simpa [pairBMod] using congrArg (fun t : ℤ => (t : ZMod 3)) hMi
                | zero b _ _ =>
                  simp only [pairB] at hM
                  have hMi : (2 * M : ℤ) = 2 ^ (c₁ + 1) * b := by exact_mod_cast hM.symm
                  simpa [pairBMod] using congrArg (fun t : ℤ => (t : ZMod 3)) hMi
                | neg s b _ =>
                  simp only [pairB] at hM
                  have h2ne : (2 : ℚ) ^ (s + 1) ≠ 0 := by positivity
                  have hMi : (2 : ℤ) ^ (s + 1) * (2 * M) = 2 ^ (c₁ + 1) * b := by
                    have hq : (2 : ℚ) ^ (s + 1) * ((2 * M : ℤ) : ℚ) = (2 : ℚ) ^ (c₁ + 1) * (b : ℚ) := by
                      rw [← hM]; field_simp [h2ne]
                    exact_mod_cast hq
                  have hz := congrArg (fun t : ℤ => (t : ZMod 3)) hMi
                  push_cast at hz
                  have hinv := congrArg (fun t : ZMod 3 => t * (invTwo 3) ^ (s + 1)) hz
                  have h2i : (2 : ZMod 3) ^ (s + 1) * invTwo 3 ^ (s + 1) = 1 := by
                    simpa using pow_two_mul_invTwo_three 1 (s + 1)
                  have hl : (2 : ZMod 3) ^ (s + 1) * (2 * (M : ZMod 3)) * invTwo 3 ^ (s + 1) = 2 * (M : ZMod 3) := by
                    calc _ = ((2 : ZMod 3) ^ (s + 1) * invTwo 3 ^ (s + 1)) * (2 * (M : ZMod 3)) := by ring
                      _ = 2 * (M : ZMod 3) := by rw [h2i, one_mul]
                  rw [hl] at hinv
                  simpa [pairBMod, mul_assoc] using hinv
              rw [hM_eq, ← mul_assoc, ← pow_add, show b₁ + 1 + (c₁ + 1) = b₁ + c₁ + 2 by omega]
              have : (2 : ZMod 3) ^ (b₁ + c₁ + 2) * pairBMod x 1 =
                  (2 : ZMod 3) ^ (b₁ + 1) - (2 : ZMod 3) ^ (c₁ + 1) * pairAMod x 1 :=
                eq_sub_of_add_eq' hmod
              rw [this, ← hA_eq, sub_self]
            have hinv := congrArg (fun t : ZMod 3 => (invTwo 3) ^ (b₁ + 1) * t) hmul0
            rw [mul_zero, ← mul_assoc, mul_comm (invTwo 3 ^ (b₁ + 1)), h2ne3, one_mul] at hinv
            exact hinv
          omega
        obtain ⟨q, hq⟩ := h3dvd
        refine ⟨.zero (2 * q) (by omega) (by omega), hs0.symm, ?_⟩
        change (3 : ℚ) * ((2 * q : ℤ) : ℚ) = 1 + (2 : ℚ) ^ (c₁ + 1) * pairB x - 1
        have hMq : (2 * M : ℚ) = (2 : ℚ) ^ (c₁ + 1) * pairB x := by exact_mod_cast hM.symm
        have h3q : (3 : ℚ) * ((2 * q : ℤ) : ℚ) = (2 * M : ℚ) := by
          have : (3 : ℤ) * (2 * q) = 2 * M := by omega
          exact_mod_cast this
        linarith
      · -- `s' < 0`
        have hsneg : s' < 0 := by omega
        set s₀ : ℕ := (-s' - 1).toNat
        have hs'_eq : s' = -((s₀ + 1 : ℤ)) := by dsimp only [s₀]; omega
        -- `2^(s₀+1) * (2^(c₁+1) * pairB x)` is an EVEN integer!
        have hB_even : ∃ M : ℤ, (2 : ℚ) ^ (s₀ + 1) * ((2 : ℚ) ^ (c₁ + 1) * pairB x) = (2 * M : ℤ) := by
          cases x with
          | pos s b _ =>
            refine ⟨2 ^ (s₀ + 1 + c₁) * b, ?_⟩
            simp only [pairB, Int.cast_mul, Int.cast_ofNat, Int.cast_pow]
            rw [← mul_assoc, ← pow_add, show s₀ + 1 + (c₁ + 1) = (s₀ + 1 + c₁) + 1 by omega, pow_succ']; ring
          | zero b _ _ =>
            refine ⟨2 ^ (s₀ + 1 + c₁) * b, ?_⟩
            simp only [pairB, Int.cast_mul, Int.cast_ofNat, Int.cast_pow]
            rw [← mul_assoc, ← pow_add, show s₀ + 1 + (c₁ + 1) = (s₀ + 1 + c₁) + 1 by omega, pow_succ']; ring
          | neg s b _ =>
            have hpow_eq : s₀ + 1 + (c₁ + 1) = (b₁ + 1) + (s + 1) := by simp [s', pairS] at hs'_eq; omega
            refine ⟨2 ^ b₁ * b, ?_⟩
            simp only [pairB, Int.cast_mul, Int.cast_ofNat, Int.cast_pow]
            have h2ne : (2 : ℚ) ^ (s + 1) ≠ 0 := by positivity
            calc (2 : ℚ) ^ (s₀ + 1) * ((2 : ℚ) ^ (c₁ + 1) * ((b : ℚ) * ((2 : ℚ) ^ (s + 1))⁻¹))
                = (2 : ℚ) ^ (s₀ + 1 + (c₁ + 1)) * ((2 : ℚ) ^ (s + 1))⁻¹ * (b : ℚ) := by rw [pow_add]; ring
              _ = (2 : ℚ) ^ (b₁ + 1) * (b : ℚ) := by rw [hpow_eq, pow_add, mul_inv_cancel_right₀ h2ne]
              _ = 2 * (2 ^ b₁ * (b : ℚ)) := by rw [pow_succ']; ring
        obtain ⟨M, hM⟩ := hB_even
        set N : ℤ := 1 + 2 * M - (2 : ℤ) ^ (s₀ + 1)
        have hN_odd : N % 2 ≠ 0 := by
          have h2pow : (2 : ℤ) ^ (s₀ + 1) % 2 = 0 := by rw [pow_succ']; omega
          dsimp only [N]; omega
        have h3dvd : (3 : ℤ) ∣ N := by
          change ((3 : ℕ) : ℤ) ∣ N
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have hmul0 : (2 : ZMod 3) ^ (b₁ + 1) * (N : ZMod 3) = 0 := by
            have hA_eq : (2 : ZMod 3) ^ (b₁ + 1) =
                (2 : ZMod 3) ^ (s₀ + 1) * ((2 : ZMod 3) ^ (c₁ + 1) * pairAMod x 1) := by
              cases x with
              | pos s _ _ =>
                simp only [s', pairS] at hs'_eq
                simp only [pairAMod]
                rw [← mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
              | zero _ _ _ =>
                simp only [s', pairS] at hs'_eq
                simp only [pairAMod, mul_one]
                rw [← pow_add]; congr 1; omega
              | neg s _ _ =>
                simp only [s', pairS] at hs'_eq
                simp only [pairAMod]
                have hc : s₀ + 1 + (c₁ + 1) = (b₁ + 1) + (s + 1) := by omega
                have hinv : (2 : ZMod 3) ^ (s + 1) * invTwo (3 ^ 1) ^ (s + 1) = 1 := by
                  simpa using h2ne3 (s + 1)
                calc (2 : ZMod 3) ^ (b₁ + 1)
                    = (2 : ZMod 3) ^ (b₁ + 1) * ((2 : ZMod 3) ^ (s + 1) * invTwo (3 ^ 1) ^ (s + 1)) := by
                        rw [hinv, mul_one]
                  _ = (2 : ZMod 3) ^ (s₀ + 1 + (c₁ + 1)) * invTwo (3 ^ 1) ^ (s + 1) := by
                        rw [← mul_assoc, ← pow_add, ← hc]
                  _ = (2 : ZMod 3) ^ (s₀ + 1) * ((2 : ZMod 3) ^ (c₁ + 1) * invTwo (3 ^ 1) ^ (s + 1)) := by
                        rw [pow_add, mul_assoc]
            have hM_eq : ((2 * M : ℤ) : ZMod 3) =
                (2 : ZMod 3) ^ (s₀ + 1) * ((2 : ZMod 3) ^ (c₁ + 1) * pairBMod x 1) := by
              cases x with
              | pos s b _ =>
                simp only [pairB] at hM
                have hMi : (2 * M : ℤ) = 2 ^ (s₀ + 1) * (2 ^ (c₁ + 1) * b) := by exact_mod_cast hM.symm
                simpa [pairBMod] using congrArg (fun t : ℤ => (t : ZMod 3)) hMi
              | zero b _ _ =>
                simp only [pairB] at hM
                have hMi : (2 * M : ℤ) = 2 ^ (s₀ + 1) * (2 ^ (c₁ + 1) * b) := by exact_mod_cast hM.symm
                simpa [pairBMod] using congrArg (fun t : ℤ => (t : ZMod 3)) hMi
              | neg s b _ =>
                simp only [pairB] at hM
                have h2ne : (2 : ℚ) ^ (s + 1) ≠ 0 := by positivity
                have hMi : (2 : ℤ) ^ (s + 1) * (2 * M) = 2 ^ (s₀ + 1) * (2 ^ (c₁ + 1) * b) := by
                  have hq : (2 : ℚ) ^ (s + 1) * ((2 * M : ℤ) : ℚ) =
                      (2 : ℚ) ^ (s₀ + 1) * ((2 : ℚ) ^ (c₁ + 1) * (b : ℚ)) := by
                    rw [← hM]; field_simp [h2ne]
                  exact_mod_cast hq
                have hz := congrArg (fun t : ℤ => (t : ZMod 3)) hMi
                push_cast at hz
                have hinv := congrArg (fun t : ZMod 3 => t * (invTwo 3) ^ (s + 1)) hz
                have h2i : (2 : ZMod 3) ^ (s + 1) * invTwo 3 ^ (s + 1) = 1 := by
                  simpa using pow_two_mul_invTwo_three 1 (s + 1)
                have hl : (2 : ZMod 3) ^ (s + 1) * (2 * (M : ZMod 3)) * invTwo 3 ^ (s + 1) = 2 * (M : ZMod 3) := by
                  calc _ = ((2 : ZMod 3) ^ (s + 1) * invTwo 3 ^ (s + 1)) * (2 * (M : ZMod 3)) := by ring
                    _ = 2 * (M : ZMod 3) := by rw [h2i, one_mul]
                rw [hl] at hinv
                simpa [pairBMod, mul_assoc] using hinv
            dsimp only [N]
            push_cast
            have hstep1 : (2 : ZMod 3) ^ (b₁ + 1) * (1 + (2 : ZMod 3) * (M : ZMod 3) - (2 : ZMod 3) ^ (s₀ + 1)) =
                (2 : ZMod 3) ^ (s₀ + 1) *
                  ((2 : ZMod 3) ^ (c₁ + 1) * pairAMod x 1 +
                   (2 : ZMod 3) ^ (b₁ + c₁ + 2) * pairBMod x 1 - (2 : ZMod 3) ^ (b₁ + 1)) := by
              have hM_cast : (2 : ZMod 3) * (M : ZMod 3) =
                  (2 : ZMod 3) ^ (s₀ + 1) * ((2 : ZMod 3) ^ (c₁ + 1) * pairBMod x 1) := by
                simpa using hM_eq
              rw [mul_sub, mul_add, mul_one, hM_cast]
              have hpow : (2 : ZMod 3) ^ (b₁ + 1) * (2 : ZMod 3) ^ (c₁ + 1) = (2 : ZMod 3) ^ (b₁ + c₁ + 2) := by
                rw [← pow_add]; congr 1; omega
              calc (2 : ZMod 3) ^ (b₁ + 1) +
                    (2 : ZMod 3) ^ (b₁ + 1) * ((2 : ZMod 3) ^ (s₀ + 1) * ((2 : ZMod 3) ^ (c₁ + 1) * pairBMod x 1)) -
                    (2 : ZMod 3) ^ (b₁ + 1) * (2 : ZMod 3) ^ (s₀ + 1)
                  = (2 : ZMod 3) ^ (s₀ + 1) * ((2 : ZMod 3) ^ (c₁ + 1) * pairAMod x 1) +
                    (2 : ZMod 3) ^ (s₀ + 1) * (((2 : ZMod 3) ^ (b₁ + 1) * (2 : ZMod 3) ^ (c₁ + 1)) * pairBMod x 1) -
                    (2 : ZMod 3) ^ (s₀ + 1) * (2 : ZMod 3) ^ (b₁ + 1) := by rw [← hA_eq]; ring
                _ = _ := by rw [hpow]; ring
            rw [hstep1, hmod, sub_self, mul_zero]
          have hinv := congrArg (fun t : ZMod 3 => (invTwo 3) ^ (b₁ + 1) * t) hmul0
          rw [mul_zero, ← mul_assoc, mul_comm (invTwo 3 ^ (b₁ + 1)), h2ne3, one_mul] at hinv
          exact hinv
        obtain ⟨q, hq⟩ := h3dvd
        have hq_odd : q % 2 ≠ 0 := by omega
        refine ⟨.neg s₀ q hq_odd, hs'_eq.symm, ?_⟩
        simp only [pairA, pairB]
        have h2ne : (2 : ℚ) ^ (s₀ + 1) ≠ 0 := by positivity
        have hNq : (N : ℚ) = 1 + (2 : ℚ) ^ (s₀ + 1) * ((2 : ℚ) ^ (c₁ + 1) * pairB x) - (2 : ℚ) ^ (s₀ + 1) := by
          dsimp only [N]; rw [hM]; push_cast; ring
        have h3q : (3 : ℚ) * (q : ℚ) = (N : ℚ) := by exact_mod_cast hq.symm
        calc 3 * ((q : ℚ) * ((2 : ℚ) ^ (s₀ + 1))⁻¹)
            = (3 * (q : ℚ)) * ((2 : ℚ) ^ (s₀ + 1))⁻¹ := by ring
          _ = (1 + (2 : ℚ) ^ (s₀ + 1) * ((2 : ℚ) ^ (c₁ + 1) * pairB x) - (2 : ℚ) ^ (s₀ + 1)) *
                ((2 : ℚ) ^ (s₀ + 1))⁻¹ := by rw [h3q, hNq]
          _ = ((2 : ℚ) ^ (s₀ + 1))⁻¹ + (2 : ℚ) ^ (c₁ + 1) * pairB x - 1 := by field_simp [h2ne]

/-- Exact forward pair transfer operator `pairOpA` on `PairState` (`q = 3, ρ = 1/2`). -/
noncomputable def pairOpA (f : PairState → ℝ) (x : PairState) : ℝ :=
  ∑' p : ℕ × ℕ,
    if h : pairValid x p.1 p.2 then
      (3 : ℝ) * ((2 : ℝ) ^ (p.1 + p.2 + 2))⁻¹ * f h.choose
    else 0

/-- Exact tilted pair transfer operator `pairOpTilted` with parameters `r₁, r₂ > 0`. -/
noncomputable def pairOpTilted (r₁ r₂ : ℝ) (f : PairState → ℝ) (x : PairState) : ℝ :=
  ∑' p : ℕ × ℕ,
    if h : pairValid x p.1 p.2 then
      (3 : ℝ) * (r₁ ^ (p.1 + 1))⁻¹ * (r₂ ^ (p.2 + 1))⁻¹ * f h.choose
    else 0

/-- Exact transpose (preimage) tilted operator `(A_{r₁, r₂}^T|_I v)(y)`. -/
noncomputable def pairOpTiltedAdj (r₁ r₂ : ℝ) (v : PairState → ℝ) (y : PairState) : ℝ :=
  ∑' p : ℕ × ℕ,
    if h : ∃ x : PairState, pairStepRel x y p.1 p.2 then
      (3 : ℝ) * (r₁ ^ (p.1 + 1))⁻¹ * (r₂ ^ (p.2 + 1))⁻¹ * v h.choose
    else 0

/-- **Section 1, Theorem 1 (`theorem_pairOpA_matches_syrPairCorr`):**
Exact step-by-step match of `pairOpA` with `syrPairCorr 3 (1/2)` on `ZMod (3^m)` for EVERY
`x : PairState` and EVERY `m : ℕ`! -/
theorem theorem_pairOpA_matches_syrPairCorr (m : ℕ) (x : PairState) :
    syrPairCorr 3 (1 / 2) (m + 1) (pairAMod x (m + 1)) (pairBMod x (m + 1)) =
      pairOpA (fun y => syrPairCorr 3 (1 / 2) m (pairAMod y m) (pairBMod y m)) x := by
  have hhalf0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf1 : (1 : ℝ) / 2 < 1 := by norm_num
  -- Expand `syrDistBiased 3 (1/2) (m + 1)` via `syrDistBiased_succ_eq_tsum`
  have hstep_dist : ∀ u : ZMod (3 ^ (m + 1)),
      syrDistBiased 3 (1 / 2) (m + 1) u =
        ∑' a : ℕ, ((2 : ℝ) ^ (a + 1))⁻¹ * stepPushBiased 3 (1 / 2) m a u := by
    intro u
    rw [syrDistBiased_succ_eq_tsum (by decide : Odd 3) hhalf0 hhalf1 m u]
    refine tsum_congr fun a => by rw [geomBiased_half]
  -- Exact inner sum over `y : ZMod (3^(m+1))` for fixed `(b₁, c₁)`!
  have hinner_bc : ∀ (b₁ c₁ : ℕ),
      (3 : ℝ) ^ (m + 1) * ∑ y : ZMod (3 ^ (m + 1)),
        stepPushBiased 3 (1 / 2) m b₁ y *
          stepPushBiased 3 (1 / 2) m c₁ (pairAMod x (m + 1) * y + pairBMod x (m + 1)) =
      if h : pairValid x b₁ c₁ then
        (3 : ℝ) * syrPairCorr 3 (1 / 2) m (pairAMod h.choose m) (pairBMod h.choose m)
      else 0 := by
    intro b₁ c₁
    -- Reindex `y = syrStepMap 3 m ⟨b₁+1, _⟩ z` (nonzero only on the image of `syrStepMap`!)
    let fB : ZMod (3 ^ m) → ZMod (3 ^ (m + 1)) := syrStepMap 3 m ⟨b₁ + 1, Nat.succ_pos b₁⟩
    let fC : ZMod (3 ^ m) → ZMod (3 ^ (m + 1)) := syrStepMap 3 m ⟨c₁ + 1, Nat.succ_pos c₁⟩
    have hfB_inj : Function.Injective fB := syrStepMap_injective (by decide : Odd 3) m b₁
    have hfC_inj : Function.Injective fC := syrStepMap_injective (by decide : Odd 3) m c₁
    have hsum_z :
        ∑ y : ZMod (3 ^ (m + 1)),
          stepPushBiased 3 (1 / 2) m b₁ y *
            stepPushBiased 3 (1 / 2) m c₁ (pairAMod x (m + 1) * y + pairBMod x (m + 1)) =
        ∑ z : ZMod (3 ^ m),
          syrDistBiased 3 (1 / 2) m z *
            stepPushBiased 3 (1 / 2) m c₁ (pairAMod x (m + 1) * fB z + pairBMod x (m + 1)) := by
      have hsupp : ∀ y : ZMod (3 ^ (m + 1)),
          y ∉ Finset.univ.image fB →
            stepPushBiased 3 (1 / 2) m b₁ y *
              stepPushBiased 3 (1 / 2) m c₁ (pairAMod x (m + 1) * y + pairBMod x (m + 1)) = 0 := by
        intro y hy
        have h0 : stepPushBiased 3 (1 / 2) m b₁ y = 0 := by
          unfold stepPushBiased
          refine Finset.sum_eq_zero fun z _ => ite_eq_right fun heq => ?_
          exact hy (Finset.mem_image.mpr ⟨z, Finset.mem_univ z, heq⟩)
        rw [h0, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fB)) (fun y _ hy => hsupp y hy),
          Finset.sum_image (fun z₁ _ z₂ _ h => hfB_inj h)]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [stepPushBiased_apply_stepMap (by decide : Odd 3) (1 / 2) m b₁ z]
    rw [hsum_z]
    -- Helper: characterization of `fC w = pairAMod x (m+1) * fB z + pairBMod x (m+1)`
    have hmatch_zmod : ∀ (z w : ZMod (3 ^ m)),
        fC w = pairAMod x (m + 1) * fB z + pairBMod x (m + 1) ↔
        (2 : ZMod (3 ^ (m + 1))) ^ (b₁ + 1) * (1 + 3 * (w.val : ZMod (3 ^ (m + 1)))) =
          (2 : ZMod (3 ^ (m + 1))) ^ (c₁ + 1) *
            (pairAMod x (m + 1) * (1 + 3 * (z.val : ZMod (3 ^ (m + 1)))) +
              (2 : ZMod (3 ^ (m + 1))) ^ (b₁ + 1) * pairBMod x (m + 1)) := by
      intro z w
      have hBdef : (2 : ZMod (3 ^ (m + 1))) ^ (b₁ + 1) * fB z = 1 + 3 * (z.val : ZMod (3 ^ (m + 1))) := by
        dsimp only [fB, syrStepMap]
        simp only [PNat.mk_coe, ← mul_assoc, pow_two_mul_invTwo_three, one_mul, Nat.cast_ofNat]
      have hCdef : (2 : ZMod (3 ^ (m + 1))) ^ (c₁ + 1) * fC w = 1 + 3 * (w.val : ZMod (3 ^ (m + 1))) := by
        dsimp only [fC, syrStepMap]
        simp only [PNat.mk_coe, ← mul_assoc, pow_two_mul_invTwo_three, one_mul, Nat.cast_ofNat]
      constructor
      · intro heq
        have hmul := congrArg (fun t => (2 : ZMod (3 ^ (m + 1))) ^ (b₁ + 1) * ((2 : ZMod (3 ^ (m + 1))) ^ (c₁ + 1) * t)) heq
        rw [hCdef] at hmul
        rw [hmul]
        calc (2 : ZMod (3 ^ (m + 1))) ^ (b₁ + 1) *
              ((2 : ZMod (3 ^ (m + 1))) ^ (c₁ + 1) * (pairAMod x (m + 1) * fB z + pairBMod x (m + 1)))
            = (2 : ZMod (3 ^ (m + 1))) ^ (c₁ + 1) *
              (pairAMod x (m + 1) * ((2 : ZMod (3 ^ (m + 1))) ^ (b₁ + 1) * fB z) +
                (2 : ZMod (3 ^ (m + 1))) ^ (b₁ + 1) * pairBMod x (m + 1)) := by ring
          _ = _ := by rw [hBdef]
      · intro heq
        rw [← hCdef, ← hBdef] at heq
        have h1 : (2 : ZMod (3 ^ (m + 1))) ^ (b₁ + 1) * ((2 : ZMod (3 ^ (m + 1))) ^ (c₁ + 1) * fC w) =
            (2 : ZMod (3 ^ (m + 1))) ^ (b₁ + 1) *
              ((2 : ZMod (3 ^ (m + 1))) ^ (c₁ + 1) * (pairAMod x (m + 1) * fB z + pairBMod x (m + 1))) := by
          linear_combination heq
        have h2 := congrArg (fun t => invTwo (3 ^ (m + 1)) ^ (c₁ + 1) * (invTwo (3 ^ (m + 1)) ^ (b₁ + 1) * t)) h1
        have hcb : invTwo (3 ^ (m + 1)) ^ (b₁ + 1) * (2 : ZMod (3 ^ (m + 1))) ^ (b₁ + 1) = 1 := by
          rw [mul_comm, pow_two_mul_invTwo_three]
        have hcc : invTwo (3 ^ (m + 1)) ^ (c₁ + 1) * (2 : ZMod (3 ^ (m + 1))) ^ (c₁ + 1) = 1 := by
          rw [mul_comm, pow_two_mul_invTwo_three]
        simpa [← mul_assoc, hcb, hcc] using h2
    by_cases hv : pairValid x b₁ c₁
    · rw [dite_eq_left hv]
      set y₀ := hv.choose
      have hy₀ : pairStepRel x y₀ b₁ c₁ := hv.choose_spec
      have hmod_y := pairStepRel_mod_eq hy₀ m
      -- Show `fC w = pairAMod x (m+1) * fB z + pairBMod x (m+1) ↔ w = pairAMod y₀ m * z + pairBMod y₀ m`!
      have hiff_w : ∀ z w : ZMod (3 ^ m),
          fC w = pairAMod x (m + 1) * fB z + pairBMod x (m + 1) ↔
            w = pairAMod y₀ m * z + pairBMod y₀ m := by
        intro z w
        rw [hmatch_zmod]
        have hA_m1 : (2 : ZMod (3 ^ (m + 1))) ^ (b₁ + 1) * pairAMod y₀ (m + 1) =
            (2 : ZMod (3 ^ (m + 1))) ^ (c₁ + 1) * pairAMod x (m + 1) := (pairStepRel_mod_eq hy₀ (m + 1)).1
        have hB_m1 : (3 : ZMod (3 ^ (m + 1))) * pairBMod y₀ (m + 1) =
            pairAMod y₀ (m + 1) + (2 : ZMod (3 ^ (m + 1))) ^ (c₁ + 1) * pairBMod x (m + 1) - 1 := hmod_y.2
        have h3_equiv :
            (2 : ZMod (3 ^ (m + 1))) ^ (b₁ + 1) * (1 + 3 * (w.val : ZMod (3 ^ (m + 1)))) =
              (2 : ZMod (3 ^ (m + 1))) ^ (c₁ + 1) *
                (pairAMod x (m + 1) * (1 + 3 * (z.val : ZMod (3 ^ (m + 1)))) +
                  (2 : ZMod (3 ^ (m + 1))) ^ (b₁ + 1) * pairBMod x (m + 1)) ↔
            (3 : ZMod (3 ^ (m + 1))) * (w.val : ZMod (3 ^ (m + 1))) =
              (3 : ZMod (3 ^ (m + 1))) * (pairAMod y₀ (m + 1) * (z.val : ZMod (3 ^ (m + 1))) + pairBMod y₀ (m + 1)) := by
          have hid :
              (2 : ZMod (3 ^ (m + 1))) ^ (b₁ + 1) * (1 + 3 * (w.val : ZMod (3 ^ (m + 1)))) -
              (2 : ZMod (3 ^ (m + 1))) ^ (c₁ + 1) *
                (pairAMod x (m + 1) * (1 + 3 * (z.val : ZMod (3 ^ (m + 1)))) +
                  (2 : ZMod (3 ^ (m + 1))) ^ (b₁ + 1) * pairBMod x (m + 1)) =
              (2 : ZMod (3 ^ (m + 1))) ^ (b₁ + 1) *
                ((3 : ZMod (3 ^ (m + 1))) * (w.val : ZMod (3 ^ (m + 1))) -
                  (3 : ZMod (3 ^ (m + 1))) * (pairAMod y₀ (m + 1) * (z.val : ZMod (3 ^ (m + 1))) + pairBMod y₀ (m + 1))) := by
            linear_combination
              (1 + 3 * (z.val : ZMod (3 ^ (m + 1)))) * hA_m1 +
              (2 : ZMod (3 ^ (m + 1))) ^ (b₁ + 1) * hB_m1
          constructor
          · intro h1
            have h0 : (2 : ZMod (3 ^ (m + 1))) ^ (b₁ + 1) *
                ((3 : ZMod (3 ^ (m + 1))) * (w.val : ZMod (3 ^ (m + 1))) -
                  (3 : ZMod (3 ^ (m + 1))) * (pairAMod y₀ (m + 1) * (z.val : ZMod (3 ^ (m + 1))) + pairBMod y₀ (m + 1))) = 0 := by
              rw [← hid, h1, sub_self]
            have hinv := congrArg (fun t => invTwo (3 ^ (m + 1)) ^ (b₁ + 1) * t) h0
            have hc : invTwo (3 ^ (m + 1)) ^ (b₁ + 1) * (2 : ZMod (3 ^ (m + 1))) ^ (b₁ + 1) = 1 := by
              rw [mul_comm, pow_two_mul_invTwo_three]
            rw [mul_zero, ← mul_assoc, hc, one_mul] at hinv
            exact sub_eq_zero.mp hinv
          · intro h1
            have h0 : (2 : ZMod (3 ^ (m + 1))) ^ (b₁ + 1) * (1 + 3 * (w.val : ZMod (3 ^ (m + 1)))) -
                (2 : ZMod (3 ^ (m + 1))) ^ (c₁ + 1) *
                  (pairAMod x (m + 1) * (1 + 3 * (z.val : ZMod (3 ^ (m + 1)))) +
                    (2 : ZMod (3 ^ (m + 1))) ^ (b₁ + 1) * pairBMod x (m + 1)) = 0 := by
              rw [hid, h1, sub_self, mul_zero]
            exact sub_eq_zero.mp h0
        rw [h3_equiv]
        -- Helper: for any `a, b : ZMod (3^(m+1))`, `3 * a = 3 * b ↔ projHom 3 _ a = projHom 3 _ b`
        have hproj_iff : ∀ u v : ZMod (3 ^ (m + 1)),
            (3 : ZMod (3 ^ (m + 1))) * u = (3 : ZMod (3 ^ (m + 1))) * v ↔
              projHom 3 (Nat.le_succ m) u = projHom 3 (Nat.le_succ m) v := by
          intro u v
          rw [← sub_eq_zero (a := (3 : ZMod (3 ^ (m + 1))) * u), ← mul_sub,
              ← sub_eq_zero (a := projHom 3 (Nat.le_succ m) u), ← map_sub]
          set d := u - v
          constructor
          · intro h3d
            have hdvd : ((3 ^ (m + 1) : ℕ) : ℤ) ∣ ((3 * d.val : ℕ) : ℤ) := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast; rwa [ZMod.natCast_zmod_val]
            have hdvd' : (3 : ℤ) * ((3 ^ m : ℕ) : ℤ) ∣ (3 : ℤ) * (d.val : ℤ) := by
              have h1 : ((3 ^ (m + 1) : ℕ) : ℤ) = 3 * ((3 ^ m : ℕ) : ℤ) := by rw [pow_succ']; push_cast; rfl
              have h2 : ((3 * d.val : ℕ) : ℤ) = 3 * (d.val : ℤ) := by push_cast; rfl
              rwa [h1, h2] at hdvd
            have hdm : ((3 ^ m : ℕ) : ℤ) ∣ (d.val : ℤ) := (mul_dvd_mul_iff_left (by norm_num)).mp hdvd'
            have h0 : (d.val : ZMod (3 ^ m)) = 0 := by
              have := (ZMod.intCast_zmod_eq_zero_iff_dvd (d.val : ℤ) (3 ^ m)).mpr hdm
              simpa using this
            conv_lhs => rw [← ZMod.natCast_zmod_val d, map_natCast]
            exact h0
          · intro hp0
            have h0 : (d.val : ZMod (3 ^ m)) = 0 := by
              rwa [← ZMod.natCast_zmod_val d, map_natCast] at hp0
            obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff d.val (3 ^ m)).mp h0
            rw [← ZMod.natCast_zmod_val d, ht]
            push_cast
            have : (3 : ZMod (3 ^ (m + 1))) * ((3 : ZMod (3 ^ (m + 1))) ^ m * (t : ZMod (3 ^ (m + 1)))) =
                ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 1))) * (t : ZMod (3 ^ (m + 1))) := by
              rw [pow_succ']; push_cast; ring
            rw [this, ZMod.natCast_self, zero_mul]
        rw [hproj_iff]
        have hproj_A : projHom 3 (Nat.le_succ m) (pairAMod y₀ (m + 1)) = pairAMod y₀ m := by
          cases y₀ <;> simp [pairAMod, map_ofNat, projHom_invTwo (by decide : Odd 3)]
        have hproj_B : projHom 3 (Nat.le_succ m) (pairBMod y₀ (m + 1)) = pairBMod y₀ m := by
          cases y₀ <;> simp [pairBMod, projHom_invTwo (by decide : Odd 3)]
        simp only [map_add, map_mul, map_natCast, ZMod.natCast_zmod_val, hproj_A, hproj_B]
      have hstep_val : ∀ z : ZMod (3 ^ m),
          stepPushBiased 3 (1 / 2) m c₁ (pairAMod x (m + 1) * fB z + pairBMod x (m + 1)) =
            syrDistBiased 3 (1 / 2) m (pairAMod y₀ m * z + pairBMod y₀ m) := by
        intro z
        unfold stepPushBiased
        rw [Finset.sum_eq_single (pairAMod y₀ m * z + pairBMod y₀ m)]
        · rw [ite_eq_left ((hiff_w z _).mpr rfl)]
        · intro w _ hne
          exact ite_eq_right (fun h => hne ((hiff_w z w).mp h))
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hstep_val]
      unfold syrPairCorr
      rw [pow_succ']; ring
    · -- `¬ pairValid x b₁ c₁`: NO pair `(z, w)` can match mod `3`!
      rw [dite_eq_right hv]
      have hzero_z : ∀ z : ZMod (3 ^ m),
          stepPushBiased 3 (1 / 2) m c₁ (pairAMod x (m + 1) * fB z + pairBMod x (m + 1)) = 0 := by
        intro z
        unfold stepPushBiased
        refine Finset.sum_eq_zero fun w _ => ite_eq_right fun heq => ?_
        apply hv
        rw [pairValid_iff_mod3]
        have hm := (hmatch_zmod z w).mp heq
        have hdvd3 : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (Nat.succ_ne_zero m)
        let π : ZMod (3 ^ (m + 1)) →+* ZMod 3 := ZMod.castHom hdvd3 (ZMod 3)
        have hπ := congrArg π hm
        have hπA : π (pairAMod x (m + 1)) = pairAMod x 1 := by
          have hinv : π (invTwo (3 ^ (m + 1))) = invTwo 3 := by
            have := projHom_invTwo (q := 3) (by decide : Odd 3) (k := 1) (m := m + 1) (by omega)
            simpa [projHom, π] using this
          cases x <;> simp [pairAMod, map_ofNat, hinv]
        have hπB : π (pairBMod x (m + 1)) = pairBMod x 1 := by
          have hinv : π (invTwo (3 ^ (m + 1))) = invTwo 3 := by
            have := projHom_invTwo (q := 3) (by decide : Odd 3) (k := 1) (m := m + 1) (by omega)
            simpa [projHom, π] using this
          cases x <;> simp [pairBMod, hinv]
        simp only [map_mul, map_pow, map_add, map_one, map_ofNat, map_natCast, hπA, hπB] at hπ
        have h30 : (3 : ZMod 3) = 0 := rfl
        rw [h30, zero_mul, add_zero, zero_mul, add_zero, mul_one, mul_one, mul_add,
            ← mul_assoc, ← pow_add, show c₁ + 1 + (b₁ + 1) = b₁ + c₁ + 2 by omega] at hπ
        exact hπ.symm
      simp only [hzero_z, mul_zero, Finset.sum_const_zero]
  -- Swap finite sum over `y : ZMod (3^(m+1))` and double `tsum` over `(b₁, c₁) : ℕ × ℕ`!
  unfold syrPairCorr pairOpA
  simp_rw [hstep_dist]
  have hgeom_s : Summable (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹) := by
    have hrew : (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹) = fun a => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ a := by
      ext a; rw [pow_succ', mul_inv, one_div, inv_pow]
    rw [hrew]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hs_push : ∀ (u : ZMod (3 ^ (m + 1))),
      Summable (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹ * stepPushBiased 3 (1 / 2) m a u) := fun u =>
    Summable.of_nonneg_of_le
      (fun a => mul_nonneg (by positivity) (stepPushBiased_nonneg 3 hhalf0 hhalf1 m a u))
      (fun a => mul_le_of_le_one_right (by positivity) (stepPushBiased_le_one 3 hhalf0 hhalf1 m a u))
      hgeom_s
  have hprod_y : ∀ y : ZMod (3 ^ (m + 1)),
      (∑' a : ℕ, ((2 : ℝ) ^ (a + 1))⁻¹ * stepPushBiased 3 (1 / 2) m a y) *
        (∑' c : ℕ, ((2 : ℝ) ^ (c + 1))⁻¹ *
          stepPushBiased 3 (1 / 2) m c (pairAMod x (m + 1) * y + pairBMod x (m + 1))) =
      ∑' p : ℕ × ℕ,
        ((2 : ℝ) ^ (p.1 + p.2 + 2))⁻¹ *
          (stepPushBiased 3 (1 / 2) m p.1 y *
            stepPushBiased 3 (1 / 2) m p.2 (pairAMod x (m + 1) * y + pairBMod x (m + 1))) := by
    intro y
    have hs1 := hs_push y
    have hs2 := hs_push (pairAMod x (m + 1) * y + pairBMod x (m + 1))
    have hps := Summable.mul_of_nonneg hs1 hs2
      (fun a => mul_nonneg (by positivity) (stepPushBiased_nonneg 3 hhalf0 hhalf1 m a _))
      (fun c => mul_nonneg (by positivity) (stepPushBiased_nonneg 3 hhalf0 hhalf1 m c _))
    rw [hs1.tsum_mul_tsum hs2 hps]
    refine tsum_congr fun p => ?_
    rw [show p.1 + p.2 + 2 = (p.1 + 1) + (p.2 + 1) by omega, pow_add, mul_inv]; ring
  simp_rw [hprod_y]
  have hs_prod_y : ∀ y : ZMod (3 ^ (m + 1)),
      Summable (fun p : ℕ × ℕ => ((2 : ℝ) ^ (p.1 + p.2 + 2))⁻¹ *
        (stepPushBiased 3 (1 / 2) m p.1 y *
          stepPushBiased 3 (1 / 2) m p.2 (pairAMod x (m + 1) * y + pairBMod x (m + 1)))) := fun y =>
    Summable.of_nonneg_of_le
      (fun p => mul_nonneg (by positivity)
        (mul_nonneg (stepPushBiased_nonneg 3 hhalf0 hhalf1 m p.1 _)
          (stepPushBiased_nonneg 3 hhalf0 hhalf1 m p.2 _)))
      (fun p => mul_le_of_le_one_right (by positivity)
        ((mul_le_of_le_one_left (stepPushBiased_nonneg 3 hhalf0 hhalf1 m p.2 _)
          (stepPushBiased_le_one 3 hhalf0 hhalf1 m p.1 _)).trans
          (stepPushBiased_le_one 3 hhalf0 hhalf1 m p.2 _)))
      (by
        have hrew : (fun p : ℕ × ℕ => ((2 : ℝ) ^ (p.1 + p.2 + 2))⁻¹) =
            fun p => ((2 : ℝ) ^ (p.1 + 1))⁻¹ * ((2 : ℝ) ^ (p.2 + 1))⁻¹ := by
          ext p; rw [show p.1 + p.2 + 2 = (p.1 + 1) + (p.2 + 1) by omega, pow_add, mul_inv]
        rw [hrew]; exact Summable.mul_of_nonneg hgeom_s hgeom_s (fun _ => by positivity) (fun _ => by positivity))
  rw [← Summable.tsum_finsetSum fun y _ => hs_prod_y y, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  have hbc := hinner_bc p.1 p.2
  change ((2 : ℝ) ^ (p.1 + p.2 + 2))⁻¹ *
      ((3 : ℝ) ^ (m + 1) * ∑ y : ZMod (3 ^ (m + 1)),
        stepPushBiased 3 (1 / 2) m p.1 y *
          stepPushBiased 3 (1 / 2) m p.2 (pairAMod x (m + 1) * y + pairBMod x (m + 1))) =
    if h : pairValid x p.1 p.2 then
      (3 : ℝ) * ((2 : ℝ) ^ (p.1 + p.2 + 2))⁻¹ *
        syrPairCorr 3 (1 / 2) m (pairAMod h.choose m) (pairBMod h.choose m)
    else 0
  rw [hbc]
  by_cases hv : pairValid x p.1 p.2
  · rw [dite_eq_left hv, dite_eq_left hv]; ring
  · rw [dite_eq_right hv, dite_eq_right hv, mul_zero]

/-! ### Tilted Lyapunov Weight `vTilt`, Explicit Finite `ℓ^1(I)` Norm, & 3-Piece Collapse -/

/-- Core profile `φ(c₀, γ, u) = (c₀^2 + (u - 1)^2)^{-γ/2}`. -/
noncomputable def phiTilt (c₀ γ u : ℝ) : ℝ :=
  (c₀ ^ 2 + (u - 1) ^ 2) ^ (-(γ / 2))

/-- Even-axis profile `ψ₀(c₀, γ, u) = (c₀^2 + (|u| + 1)^2)^{-γ/2}`. -/
noncomputable def psi0Tilt (c₀ γ u : ℝ) : ℝ :=
  (c₀ ^ 2 + (|u| + 1) ^ 2) ^ (-(γ / 2))

/-- Explicit tilted `ℓ^1(I)` Lyapunov weight `vTilt r₁ r₂ c₀ γ x`. -/
noncomputable def vTilt (r₁ r₂ c₀ γ : ℝ) (x : PairState) : ℝ :=
  match x with
  | .pos s b _ => (r₂ ^ (s + 1))⁻¹ * phiTilt c₀ γ ((b : ℝ) / (2 : ℝ) ^ (s + 1))
  | .zero b _ _ => psi0Tilt c₀ γ (b : ℝ)
  | .neg s b _ => (r₁ ^ (s + 1))⁻¹ * phiTilt c₀ γ (-((b : ℝ) / (2 : ℝ) ^ (s + 1)))

lemma phiTilt_pos {c₀ : ℝ} (hc₀ : 0 < c₀) (γ u : ℝ) : 0 < phiTilt c₀ γ u :=
  Real.rpow_pos_of_pos (by positivity) _

lemma psi0Tilt_pos {c₀ : ℝ} (hc₀ : 0 < c₀) (γ u : ℝ) : 0 < psi0Tilt c₀ γ u :=
  Real.rpow_pos_of_pos (by positivity) _

lemma psi0Tilt_eq_phiTilt_neg_abs (c₀ γ u : ℝ) :
    psi0Tilt c₀ γ u = phiTilt c₀ γ (-|u|) := by
  unfold psi0Tilt phiTilt
  congr 2; ring

lemma psi0Tilt_le_phiTilt {c₀ γ : ℝ} (hc₀ : 0 < c₀) (hγ : 0 < γ) (u : ℝ) :
    psi0Tilt c₀ γ u ≤ phiTilt c₀ γ u := by
  unfold psi0Tilt phiTilt
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  refine inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_le_rpow (by positivity) ?_ (by linarith))
  have h1 : (u - 1) ^ 2 ≤ (|u| + 1) ^ 2 := by
    have : |u - 1| ≤ |u| + 1 := by
      calc |u - 1| = |u + (-1)| := by ring_nf
        _ ≤ |u| + |-1| := abs_add_le u (-1)
        _ = |u| + 1 := by norm_num
    calc (u - 1) ^ 2 = |u - 1| ^ 2 := (sq_abs (u - 1)).symm
      _ ≤ (|u| + 1) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (u - 1), abs_nonneg u]) this
  linarith

lemma vTilt_pos {r₁ r₂ c₀ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hc₀ : 0 < c₀) (γ : ℝ)
    (x : PairState) : 0 < vTilt r₁ r₂ c₀ γ x := by
  cases x with
  | pos s b _ => exact mul_pos (by positivity) (phiTilt_pos hc₀ γ _)
  | zero b _ _ => exact psi0Tilt_pos hc₀ γ _
  | neg s b _ => exact mul_pos (by positivity) (phiTilt_pos hc₀ γ _)

lemma vTilt_dual (r₁ r₂ c₀ γ : ℝ) (x : PairState) :
    vTilt r₁ r₂ c₀ γ (pairDual x) = vTilt r₂ r₁ c₀ γ x := by
  cases x with
  | pos s b _ =>
    simp only [pairDual_apply, pairDualFun, vTilt, Int.cast_neg, neg_div, neg_neg]
  | zero b _ _ =>
    simp only [pairDual_apply, pairDualFun, vTilt, psi0Tilt, Int.cast_neg, abs_neg]
  | neg s b _ =>
    simp only [pairDual_apply, pairDualFun, vTilt, Int.cast_neg, neg_div]

/-- Elementary `ℓ^1(ℤ)` summability of `b ↦ (c₀^2 + (b / D - 1)^2)^{-γ/2}` for `γ > 1`, `c₀ > 0`, `D > 0`. -/
lemma summable_phiTilt_int {c₀ γ D : ℝ} (hc₀ : 0 < c₀) (hγ : 1 < γ) (hD : 0 < D) :
    Summable (fun b : ℤ => phiTilt c₀ γ ((b : ℝ) / D)) ∧
    ∑' b : ℤ, phiTilt c₀ γ ((b : ℝ) / D) ≤
      2 * c₀ ^ (-γ) + 2 * (1 + D) * (c₀ ^ (-γ) + (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-γ))) := by
  -- Upper bound `phiTilt c₀ γ (b / D) ≤ min(c₀^(-γ), |b/D - 1|^(-γ))`
  have h1 : ∀ b : ℤ, phiTilt c₀ γ ((b : ℝ) / D) ≤ c₀ ^ (-γ) := fun b => by
    unfold phiTilt
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hc₀.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos hc₀ γ) ?_
    have hsq : c₀ ^ 2 ≤ c₀ ^ 2 + ((b : ℝ) / D - 1) ^ 2 := by nlinarith [sq_nonneg ((b : ℝ) / D - 1)]
    calc c₀ ^ γ = (c₀ ^ 2) ^ (γ / 2) := by
          rw [← Real.rpow_natCast c₀ 2, ← Real.rpow_mul hc₀.le]; congr 1; ring
      _ ≤ (c₀ ^ 2 + ((b : ℝ) / D - 1) ^ 2) ^ (γ / 2) := Real.rpow_le_rpow (by positivity) hsq (by linarith)
  have h2 : ∀ b : ℤ, ((b : ℝ) / D - 1) ≠ 0 →
      phiTilt c₀ γ ((b : ℝ) / D) ≤ |(b : ℝ) / D - 1| ^ (-γ) := fun b hne => by
    unfold phiTilt
    have hpos : 0 < |(b : ℝ) / D - 1| := abs_pos.mpr hne
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hpos.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos hpos γ) ?_
    have hsq : |(b : ℝ) / D - 1| ^ 2 ≤ c₀ ^ 2 + ((b : ℝ) / D - 1) ^ 2 := by
      rw [sq_abs]; nlinarith
    calc |(b : ℝ) / D - 1| ^ γ = (|(b : ℝ) / D - 1| ^ 2) ^ (γ / 2) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; congr 1; ring
      _ ≤ (c₀ ^ 2 + ((b : ℝ) / D - 1) ^ 2) ^ (γ / 2) := Real.rpow_le_rpow (by positivity) hsq (by linarith)
  have hps : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-γ)) :=
    ((Real.summable_nat_rpow (p := -γ)).mpr (by linarith)).comp_injective Nat.succ_injective
  set K : ℕ := Nat.floor D + 1
  have hK_ge : D ≤ (K : ℝ) := by
    dsimp only [K]; push_cast; exact (Nat.lt_floor_add_one D).le
  have hK_le : (K : ℝ) ≤ D + 1 := by
    dsimp only [K]; push_cast; linarith [Nat.floor_le hD.le]
  set b₀ : ℤ := Int.floor D
  have hb₀_lo : (b₀ : ℝ) ≤ D := Int.floor_le D
  have hb₀_hi : D < (b₀ : ℝ) + 1 := Int.lt_floor_add_one D
  let eK : (ℕ × Fin K) ≃ ℕ :=
    { toFun := fun p => p.1 * K + p.2.1
      invFun := fun k => (k / K, ⟨k % K, Nat.mod_lt k (by omega)⟩)
      left_inv := fun ⟨q, ⟨r, hr⟩⟩ => Prod.ext
        (by dsimp only; rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero])
        (Fin.ext (by dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]))
      right_inv := fun k => by dsimp only; rw [mul_comm]; exact Nat.div_add_mod k K }
  -- Generic half-line block bound
  have hhalf_bound : ∀ (f : ℕ → ℝ),
      (∀ k, 0 ≤ f k) →
      (∀ p : ℕ × Fin K, f (eK p) ≤ if p.1 = 0 then c₀ ^ (-γ) else (p.1 : ℝ) ^ (-γ)) →
      Summable f ∧ ∑' k : ℕ, f k ≤ (K : ℝ) * (c₀ ^ (-γ) + ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-γ)) := by
    intro f hf0 hdom
    let g : ℕ × Fin K → ℝ := fun p => if p.1 = 0 then c₀ ^ (-γ) else (p.1 : ℝ) ^ (-γ)
    have hg_sum_q : Summable (fun q : ℕ => if q = 0 then c₀ ^ (-γ) else (q : ℝ) ^ (-γ)) := by
      have hshift : Summable (fun q : ℕ => if q + 1 = 0 then c₀ ^ (-γ) else ((q + 1 : ℕ) : ℝ) ^ (-γ)) :=
        hps.congr fun q => by simp
      exact (summable_nat_add_iff 1).mp hshift
    have hg_sum : Summable g := by
      rw [← (Equiv.prodComm (Fin K) ℕ).summable_iff]
      refine (summable_prod_of_nonneg (f := g ∘ Equiv.prodComm (Fin K) ℕ) fun p => by
        dsimp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap, g]
        split_ifs <;> positivity).mpr
        ⟨fun i => hg_sum_q, (hasSum_fintype _).summable⟩
    have hfg : Summable (fun p : ℕ × Fin K => f (eK p)) :=
      Summable.of_nonneg_of_le (fun p => hf0 _) hdom hg_sum
    refine ⟨(eK.summable_iff (f := f)).mp hfg, ?_⟩
    rw [← eK.tsum_eq]
    calc ∑' p : ℕ × Fin K, f (eK p)
        ≤ ∑' p : ℕ × Fin K, g p := Summable.tsum_le_tsum hdom hfg hg_sum
      _ = ∑' q : ℕ, ∑' _r : Fin K, (if q = 0 then c₀ ^ (-γ) else (q : ℝ) ^ (-γ)) := hg_sum.tsum_prod
      _ = (K : ℝ) * ∑' q : ℕ, (if q = 0 then c₀ ^ (-γ) else (q : ℝ) ^ (-γ)) := by
          simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [tsum_mul_left]
      _ = (K : ℝ) * (c₀ ^ (-γ) + ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-γ)) := by
          rw [hg_sum_q.tsum_eq_zero_add]; simp
  have hup := hhalf_bound (fun k : ℕ => phiTilt c₀ γ (((b₀ + 1 + (k : ℤ) : ℤ) : ℝ) / D))
    (fun k => (phiTilt_pos hc₀ γ _).le) fun ⟨q, ⟨r, hr⟩⟩ => by
      by_cases hq : q = 0
      · rw [ite_eq_left hq]; exact h1 _
      · rw [ite_eq_right hq]
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
        have hge : (q : ℝ) ≤ (((b₀ + 1 + ((q * K + r : ℕ) : ℤ) : ℤ) : ℝ) / D) - 1 := by
          rw [le_sub_iff_add_le, le_div_iff₀ hD]
          have hqK : (q : ℝ) * D ≤ (q : ℝ) * (K : ℝ) := mul_le_mul_of_nonneg_left hK_ge hqpos.le
          push_cast
          have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          nlinarith
        have hne : (((b₀ + 1 + ((q * K + r : ℕ) : ℤ) : ℤ) : ℝ) / D) - 1 ≠ 0 := by linarith
        refine (h2 _ hne).trans ?_
        rw [abs_of_pos (by linarith), Real.rpow_neg (by linarith), Real.rpow_neg hqpos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hqpos γ) (Real.rpow_le_rpow hqpos.le hge (by linarith))
  have hdn := hhalf_bound (fun k : ℕ => phiTilt c₀ γ (((b₀ - (k : ℤ) : ℤ) : ℝ) / D))
    (fun k => (phiTilt_pos hc₀ γ _).le) fun ⟨q, ⟨r, hr⟩⟩ => by
      by_cases hq : q = 0
      · rw [ite_eq_left hq]; exact h1 _
      · rw [ite_eq_right hq]
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
        have hge : (q : ℝ) ≤ 1 - (((b₀ - ((q * K + r : ℕ) : ℤ) : ℤ) : ℝ) / D) := by
          rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hD]
          have hqK : (q : ℝ) * D ≤ (q : ℝ) * (K : ℝ) := mul_le_mul_of_nonneg_left hK_ge hqpos.le
          push_cast
          have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          nlinarith
        have hne : (((b₀ - ((q * K + r : ℕ) : ℤ) : ℤ) : ℝ) / D) - 1 ≠ 0 := by linarith
        refine (h2 _ hne).trans ?_
        have habs : (q : ℝ) ≤ |(((b₀ - ((q * K + r : ℕ) : ℤ) : ℤ) : ℝ) / D) - 1| := by
          rw [abs_of_neg (by linarith)]; linarith
        rw [Real.rpow_neg (abs_nonneg _), Real.rpow_neg hqpos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hqpos γ) (Real.rpow_le_rpow hqpos.le habs (by linarith))
  let eZ : (Bool × ℕ) ≃ ℤ :=
    { toFun := fun p => if p.1 then b₀ + 1 + (p.2 : ℤ) else b₀ - (p.2 : ℤ)
      invFun := fun b => if b₀ < b then (true, (b - (b₀ + 1)).toNat) else (false, (b₀ - b).toNat)
      left_inv := by
        rintro ⟨t, k⟩
        cases t <;> simp only [↓reduceIte, Bool.false_eq_true]
        · rw [ite_eq_right (by omega)]; congr 1; omega
        · rw [ite_eq_left (by omega)]; congr 1; omega
      right_inv := by
        intro b; dsimp only; by_cases h : b₀ < b
        · simp [h]
        · simp [h]; omega }
  have hsum_eZ : Summable (fun p : Bool × ℕ => phiTilt c₀ γ (((eZ p : ℤ) : ℝ) / D)) := by
    refine (summable_prod_of_nonneg (fun p => (phiTilt_pos hc₀ γ _).le)).mpr ⟨fun t => ?_, (hasSum_fintype _).summable⟩
    cases t
    · simpa [eZ] using hdn.1
    · simpa [eZ] using hup.1
  refine ⟨(eZ.summable_iff (f := fun b : ℤ => phiTilt c₀ γ ((b : ℝ) / D))).mp hsum_eZ, ?_⟩
  rw [← eZ.tsum_eq, hsum_eZ.tsum_prod, tsum_fintype, Fintype.sum_bool]
  simp only [eZ, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true]
  have hnn : 0 ≤ c₀ ^ (-γ) + ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-γ) :=
    add_nonneg (by positivity) (tsum_nonneg fun n => by positivity)
  have hK_mul : (K : ℝ) * (c₀ ^ (-γ) + ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-γ)) ≤
      (1 + D) * (c₀ ^ (-γ) + ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-γ)) :=
    mul_le_mul_of_nonneg_right (by linarith) hnn
  have h2c : 0 ≤ 2 * c₀ ^ (-γ) := by positivity
  linarith [hup.2, hdn.2]

/-- `vTilt r₁ r₂ c₀ γ ∈ ℓ¹(PairState)` whenever `r₁ > 2`, `r₂ > 2`, `c₀ > 0`, `γ > 1`! -/
lemma summable_vTilt {r₁ r₂ c₀ γ : ℝ} (hr₁ : 2 < r₁) (hr₂ : 2 < r₂)
    (hc₀ : 0 < c₀) (hγ : 1 < γ) :
    Summable (vTilt r₁ r₂ c₀ γ) := by
  -- Use `pairCode : PairState → ℤ × ℤ` (injective!) to reduce to 3 summable branches!
  have hps : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-γ)) :=
    ((Real.summable_nat_rpow (p := -γ)).mpr (by linarith)).comp_injective Nat.succ_injective
  set C₀ : ℝ := 2 * c₀ ^ (-γ) + 4 * (c₀ ^ (-γ) + ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-γ))
  have hS_nn : 0 ≤ c₀ ^ (-γ) + ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-γ) :=
    add_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; linarith [Real.rpow_pos_of_pos hc₀ (-γ)]
  let g : ℤ × ℤ → ℝ := fun p =>
    if 0 < p.1 then (r₂ ^ p.1.toNat)⁻¹ * phiTilt c₀ γ ((p.2 : ℝ) / (2 : ℝ) ^ p.1.toNat)
    else if p.1 = 0 then psi0Tilt c₀ γ (p.2 : ℝ)
    else (r₁ ^ (-p.1).toNat)⁻¹ * phiTilt c₀ γ (-((p.2 : ℝ) / (2 : ℝ) ^ (-p.1).toNat))
  have hg_nn : ∀ p : ℤ × ℤ, 0 ≤ g p := fun p => by
    dsimp only [g]
    split_ifs
    · exact mul_nonneg (by positivity) (phiTilt_pos hc₀ γ _).le
    · exact (psi0Tilt_pos hc₀ γ _).le
    · exact mul_nonneg (by positivity) (phiTilt_pos hc₀ γ _).le
  have hg_row : ∀ s : ℤ, Summable (fun b : ℤ => g (s, b)) ∧
      ∑' b : ℤ, g (s, b) ≤
        if 0 < s then C₀ * (2 / r₂) ^ s.toNat
        else if s = 0 then C₀
        else C₀ * (2 / r₁) ^ (-s).toNat := by
    intro s
    by_cases hspos : 0 < s
    · have hD := summable_phiTilt_int hc₀ hγ (D := (2 : ℝ) ^ s.toNat) (by positivity)
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ s.toNat := one_le_pow₀ (by norm_num)
      refine ⟨by simpa [g, hspos] using hD.1.mul_left _, ?_⟩
      simp only [g, hspos, ↓reduceIte]
      rw [tsum_mul_left, div_pow, div_eq_mul_inv,
          show C₀ * ((2 : ℝ) ^ s.toNat * (r₂ ^ s.toNat)⁻¹) = (r₂ ^ s.toNat)⁻¹ * (C₀ * (2 : ℝ) ^ s.toNat) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      dsimp only [C₀]
      have h2c_nn : 0 ≤ 2 * c₀ ^ (-γ) := by positivity
      nlinarith [hD.2]
    · by_cases hs0 : s = 0
      · subst hs0
        have hD := summable_phiTilt_int hc₀ hγ (D := 1) (by norm_num)
        have hle : ∀ b : ℤ, psi0Tilt c₀ γ (b : ℝ) ≤ phiTilt c₀ γ ((b : ℝ) / 1) := fun b => by
          rw [div_one]; exact psi0Tilt_le_phiTilt hc₀ (by linarith) _
        have hs' : Summable (fun b : ℤ => psi0Tilt c₀ γ (b : ℝ)) :=
          Summable.of_nonneg_of_le (fun b => (psi0Tilt_pos hc₀ γ _).le) hle hD.1
        refine ⟨by simpa [g] using hs', ?_⟩
        simp only [g, lt_irrefl, ↓reduceIte]
        have h1 := Summable.tsum_le_tsum hle hs' hD.1
        dsimp only [C₀]
        linarith [hD.2]
      · have hD := summable_phiTilt_int hc₀ hγ (D := (2 : ℝ) ^ (-s).toNat) (by positivity)
        have hneg_s : Summable (fun b : ℤ => phiTilt c₀ γ (-((b : ℝ) / (2 : ℝ) ^ (-s).toNat))) := by
          have := (Equiv.neg ℤ).summable_iff (f := fun b : ℤ => phiTilt c₀ γ ((b : ℝ) / (2 : ℝ) ^ (-s).toNat))
          refine (this.mpr hD.1).congr fun b => ?_
          simp [neg_div]
        have hneg_eq : (∑' b : ℤ, phiTilt c₀ γ (-((b : ℝ) / (2 : ℝ) ^ (-s).toNat))) =
            ∑' b : ℤ, phiTilt c₀ γ ((b : ℝ) / (2 : ℝ) ^ (-s).toNat) := by
          rw [← (Equiv.neg ℤ).tsum_eq]
          refine tsum_congr fun b => by simp [neg_div]
        have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-s).toNat := one_le_pow₀ (by norm_num)
        refine ⟨by simpa [g, hspos, hs0] using hneg_s.mul_left _, ?_⟩
        simp only [g, hspos, hs0, ↓reduceIte]
        rw [tsum_mul_left, hneg_eq, div_pow, div_eq_mul_inv,
            show C₀ * ((2 : ℝ) ^ (-s).toNat * (r₁ ^ (-s).toNat)⁻¹) = (r₁ ^ (-s).toNat)⁻¹ * (C₀ * (2 : ℝ) ^ (-s).toNat) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        dsimp only [C₀]
        have h2c_nn : 0 ≤ 2 * c₀ ^ (-γ) := by positivity
        nlinarith [hD.2]
  have hg_col : Summable (fun s : ℤ => ∑' b : ℤ, g (s, b)) := by
    let eS : (Bool × ℕ) ≃ ℤ :=
      { toFun := fun p => if p.1 then (p.2 : ℤ) else -((p.2 + 1 : ℕ) : ℤ)
        invFun := fun s => if 0 ≤ s then (true, s.toNat) else (false, (-s - 1).toNat)
        left_inv := by
          rintro ⟨t, k⟩; cases t <;> simp only [↓reduceIte, Bool.false_eq_true]
          · rw [ite_eq_right (by omega)]; congr 1; omega
          · rw [ite_eq_left (by omega)]; simp
        right_inv := by
          intro s; dsimp only; by_cases h : 0 ≤ s
          · simp [h]
          · simp [h]; omega }
    have hr2_lt1 : 2 / r₂ < 1 := (div_lt_one (by linarith)).mpr hr₂
    have hr1_lt1 : 2 / r₁ < 1 := (div_lt_one (by linarith)).mpr hr₁
    have hsum_pos : Summable (fun k : ℕ => ∑' b : ℤ, g ((k : ℤ), b)) := by
      refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun b => hg_nn _) (fun k => ?_)
        ((summable_geometric_of_lt_one (by positivity) hr2_lt1).mul_left C₀)
      have h := (hg_row (k : ℤ)).2
      cases k with
      | zero => simpa using h
      | succ k =>
        have hpos : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by omega
        simpa [hpos] using h
    have hsum_neg : Summable (fun k : ℕ => ∑' b : ℤ, g (-((k + 1 : ℕ) : ℤ), b)) := by
      refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun b => hg_nn _) (fun k => ?_)
        (((summable_geometric_of_lt_one (by positivity) hr1_lt1).comp_injective Nat.succ_injective).mul_left C₀)
      have h := (hg_row (-((k + 1 : ℕ) : ℤ))).2
      have h1 : ¬ (0 : ℤ) < -((k + 1 : ℕ) : ℤ) := by omega
      have h2 : -((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [ite_eq_right h1, ite_eq_right h2] at h
      simpa using h
    rw [← eS.summable_iff]
    refine (summable_prod_of_nonneg (fun p => tsum_nonneg fun b => hg_nn _)).mpr ⟨fun t => ?_, (hasSum_fintype _).summable⟩
    cases t
    · simpa [eS] using hsum_neg
    · simpa [eS] using hsum_pos
  have hg_sum : Summable g := (summable_prod_of_nonneg hg_nn).mpr ⟨fun s => (hg_row s).1, hg_col⟩
  have hcomp : Summable (fun x : PairState => g (pairCode x)) := hg_sum.comp_injective pairCode_injective
  refine hcomp.congr fun x => ?_
  cases x with
  | pos s b _ =>
    simp only [g, pairCode, pairS, pairBInt, vTilt]
    have hpos : (0 : ℤ) < (s + 1 : ℤ) := by omega
    rw [ite_eq_left hpos]; congr 2
  | zero b _ _ =>
    simp only [g, pairCode, pairS, pairBInt, vTilt, lt_irrefl, ↓reduceIte]
  | neg s b _ =>
    simp only [g, pairCode, pairS, pairBInt, vTilt]
    have h1 : ¬ (0 : ℤ) < -((s + 1 : ℤ)) := by omega
    have h2 : -((s + 1 : ℤ)) ≠ 0 := by omega
    rw [ite_eq_right h1, ite_eq_right h2]; congr 2

/-- Exact 3-piece preimage collapse at `y = PairState.pos s' b'`! -/
lemma pairOpTiltedAdj_pos_le {r₁ r₂ c₀ γ : ℝ} (hr₁ : 2 < r₁) (hr₂ : 2 < r₂)
    (hc₀ : 0 < c₀) (hγ : 0 < γ) (s' : ℕ) (b' : ℤ) (hb' : b' % 2 ≠ 0) :
    let R : ℝ := r₁ * r₂
    let x : ℝ := (b' : ℝ) / (2 : ℝ) ^ (s' + 1)
    let y : ℝ := 3 * x - 1 + ((2 : ℝ) ^ (s' + 1))⁻¹
    let N : ℤ := 3 * b' - (2 : ℤ) ^ (s' + 1) + 1
    pairOpTiltedAdj r₁ r₂ (vTilt r₁ r₂ c₀ γ) (.pos s' b' hb') ≤
      if N = 0 then 0
      else
        let V : ℕ := N.natAbs.factorization 2
        let k : ℕ := V - (s' + 1)
        (r₂ ^ (s' + 1))⁻¹ *
          ((∑ b1 ∈ Finset.Ico 1 k, (3 : ℝ) * (R ^ b1)⁻¹ * psi0Tilt c₀ γ (y / (2 : ℝ) ^ b1)) +
           (∑' j : ℕ, (3 : ℝ) * (R ^ (k + 1 + j))⁻¹ * phiTilt c₀ γ (y / (2 : ℝ) ^ (k + 1 + j))) +
           if 1 ≤ k then ∑' j : ℕ, (3 : ℝ) * (R ^ (k + 1 + j))⁻¹ * phiTilt c₀ γ (-y / (2 : ℝ) ^ (k + 1 + j)) else 0) := by
  intro R x y N
  have hR_gt4 : 4 < R := by dsimp only [R]; nlinarith
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₂_pos : 0 < r₂ := by linarith
  have hR_pos : 0 < R := by linarith
  have hy_eq : y = (N : ℝ) / (2 : ℝ) ^ (s' + 1) := by
    dsimp only [y, x, N]; push_cast
    have h2ne : (2 : ℝ) ^ (s' + 1) ≠ 0 := by positivity
    field_simp [h2ne]
  by_cases hN0 : N = 0
  · rw [ite_eq_left hN0]
    unfold pairOpTiltedAdj
    have h0 : ∀ p : ℕ × ℕ, ¬ ∃ u : PairState, pairStepRel u (.pos s' b' hb') p.1 p.2 := by
      rintro ⟨b₁, c₁⟩ ⟨u, hu⟩
      have h2 : (3 : ℚ) * (b' : ℚ) = (2 : ℚ) ^ (s' + 1) + (2 : ℚ) ^ (c₁ + 1) * pairB u - 1 := hu.2
      have hNrat : (3 : ℚ) * (b' : ℚ) - (2 : ℚ) ^ (s' + 1) + 1 = 0 := by exact_mod_cast hN0
      have hBu0 : (2 : ℚ) ^ (c₁ + 1) * pairB u = 0 := by linarith
      have h2ne : (2 : ℚ) ^ (c₁ + 1) ≠ 0 := by positivity
      exact pairB_ne_zero u ((mul_eq_zero.mp hBu0).resolve_left h2ne)
    simp [h0]
  · rw [ite_eq_right hN0]
    set V : ℕ := N.natAbs.factorization 2
    set k : ℕ := V - (s' + 1)
    have hN_ne : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN0
    have hV_dvd : (2 : ℤ) ^ V ∣ N := Int.natCast_dvd.mpr (Nat.ordProj_dvd N.natAbs 2)
    have hV_not_dvd : ¬ (2 : ℤ) ^ (V + 1) ∣ N := by
      intro hdvd
      have hnat : 2 ^ (V + 1) ∣ N.natAbs := Int.natCast_dvd.mp hdvd
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hN_ne).mp hnat
      omega
    -- Exact characterization of EVERY preimage `(u, b₁, c₁)` of `(.pos s' b' hb')`!
    -- For ANY `(u, b₁, c₁)` with `pairStepRel u (.pos s' b' hb') b₁ c₁`:
    --   `pairS u = (s' + 1) + b₁ - c₁`, and `(2 : ℚ)^(c₁ + 1) * pairB u = (N : ℚ)`!
    -- Therefore:
    --   Case 1 (`u = pos`): `pairB u` is an odd integer, so `c₁ + 1 = V`, `b₁ + 1 = (s' + 1) + b₁ + 1 - V + ...` => `b₁ + 1 ≥ k + 1`!
    --   Case 2 (`u = zero`): `pairS u = 0` => `c₁ = s' + 1 + b₁`, and `pairB u` even => `c₁ + 1 < V` => `b₁ + 1 < k`!
    --   Case 3 (`u = neg`): `2^(-pairS u) * pairB u` odd int => `c₁ + 1 - pairS u = V` => `b₁ + 1 = V - (s' + 1) = k ≥ 1`, and `c₁ + 1 > V`!
    have hterm_class : ∀ (p : ℕ × ℕ) (h : ∃ u : PairState, pairStepRel u (.pos s' b' hb') p.1 p.2),
        ((p.2 + 1 = V ∧ k ≤ p.1) ∧
          (3 : ℝ) * (r₁ ^ (p.1 + 1))⁻¹ * (r₂ ^ (p.2 + 1))⁻¹ * vTilt r₁ r₂ c₀ γ h.choose =
            (r₂ ^ (s' + 1))⁻¹ * ((3 : ℝ) * (R ^ (p.1 + 1))⁻¹ * phiTilt c₀ γ (y / (2 : ℝ) ^ (p.1 + 1)))) ∨
        ((p.2 = s' + 1 + p.1 ∧ p.1 + 1 < k) ∧
          (3 : ℝ) * (r₁ ^ (p.1 + 1))⁻¹ * (r₂ ^ (p.2 + 1))⁻¹ * vTilt r₁ r₂ c₀ γ h.choose =
            (r₂ ^ (s' + 1))⁻¹ * ((3 : ℝ) * (R ^ (p.1 + 1))⁻¹ * psi0Tilt c₀ γ (y / (2 : ℝ) ^ (p.1 + 1)))) ∨
        ((1 ≤ k ∧ p.1 + 1 = k ∧ V < p.2 + 1) ∧
          (3 : ℝ) * (r₁ ^ (p.1 + 1))⁻¹ * (r₂ ^ (p.2 + 1))⁻¹ * vTilt r₁ r₂ c₀ γ h.choose =
            (r₂ ^ (s' + 1))⁻¹ * ((3 : ℝ) * (R ^ (p.2 + 1 - (s' + 1)))⁻¹ *
              phiTilt c₀ γ (-y / (2 : ℝ) ^ (p.2 + 1 - (s' + 1))))) := by
      rintro ⟨b₁, c₁⟩ h
      set u := h.choose
      have hu : pairStepRel u (.pos s' b' hb') b₁ c₁ := h.choose_spec
      have hSu : pairS u = (s' + 1 : ℤ) + (b₁ : ℤ) - (c₁ : ℤ) := by
        have h1 : (s' + 1 : ℤ) = pairS u + (c₁ : ℤ) - (b₁ : ℤ) := hu.1
        omega
      have hBu : (2 : ℚ) ^ (c₁ + 1) * pairB u = (N : ℚ) := by
        have h2 : (3 : ℚ) * (b' : ℚ) = (2 : ℚ) ^ (s' + 1) + (2 : ℚ) ^ (c₁ + 1) * pairB u - 1 := hu.2
        dsimp only [N]; push_cast; linarith
      cases hu_case : u with
      | pos s b hb =>
        left
        rw [hu_case] at hSu hBu
        simp only [pairS, pairB] at hSu hBu
        have hNi : (2 : ℤ) ^ (c₁ + 1) * b = N := by exact_mod_cast hBu
        have hcV : c₁ + 1 = V := by
          have hd : (2 : ℤ) ^ (c₁ + 1) ∣ N := ⟨b, hNi.symm⟩
          have hle : c₁ + 1 ≤ V := by
            have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hN_ne).mp (Int.natCast_dvd.mp hd)
            exact this
          by_contra hne
          have hlt : c₁ + 1 < V := by omega
          have h2dvd : (2 : ℤ) ^ (c₁ + 2) ∣ N := (pow_dvd_pow 2 (by omega : c₁ + 2 ≤ V)).trans hV_dvd
          obtain ⟨t, ht⟩ := h2dvd
          have : (2 : ℤ) ^ (c₁ + 1) * b = (2 : ℤ) ^ (c₁ + 1) * (2 * t) := by rw [hNi, ht, pow_succ]; ring
          have hb2 : b = 2 * t := mul_left_cancel₀ (by positivity) this
          omega
        have hk_le : k ≤ b₁ := by omega
        have hs_eq : s + 1 = s' + 1 + (b₁ + 1) - (c₁ + 1) := by omega
        refine ⟨⟨hcV, hk_le⟩, ?_⟩
        simp only [vTilt]
        have harg : (b : ℝ) / (2 : ℝ) ^ (s + 1) = y / (2 : ℝ) ^ (b₁ + 1) := by
          rw [hy_eq]
          have hNr : (N : ℝ) = (2 : ℝ) ^ (c₁ + 1) * (b : ℝ) := by exact_mod_cast hNi.symm
          rw [hNr, hs_eq]
          have hsum : (s' + 1 + (b₁ + 1) - (c₁ + 1)) + (c₁ + 1) = (s' + 1) + (b₁ + 1) := by omega
          have hpow : (2 : ℝ) ^ (s' + 1 + (b₁ + 1) - (c₁ + 1)) * (2 : ℝ) ^ (c₁ + 1) =
              (2 : ℝ) ^ (s' + 1) * (2 : ℝ) ^ (b₁ + 1) := by rw [← pow_add, ← pow_add, hsum]
          have hne1 : (2 : ℝ) ^ (s' + 1) ≠ 0 := by positivity
          have hne2 : (2 : ℝ) ^ (b₁ + 1) ≠ 0 := by positivity
          have hne3 : (2 : ℝ) ^ (s' + 1 + (b₁ + 1) - (c₁ + 1)) ≠ 0 := by positivity
          field_simp [hne1, hne2, hne3]
          linear_combination (b : ℝ) * hpow.symm
        rw [harg]
        have hr2_pow : r₂ ^ (c₁ + 1) * r₂ ^ (s + 1) = r₂ ^ (s' + 1) * r₂ ^ (b₁ + 1) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        dsimp only [R]; rw [mul_pow, mul_inv]
        calc (3 : ℝ) * (r₁ ^ (b₁ + 1))⁻¹ * (r₂ ^ (c₁ + 1))⁻¹ * ((r₂ ^ (s + 1))⁻¹ * phiTilt c₀ γ (y / (2 : ℝ) ^ (b₁ + 1)))
            = (3 : ℝ) * (r₁ ^ (b₁ + 1))⁻¹ * (r₂ ^ (c₁ + 1) * r₂ ^ (s + 1))⁻¹ * phiTilt c₀ γ (y / (2 : ℝ) ^ (b₁ + 1)) := by
                rw [mul_inv]; ring
          _ = (3 : ℝ) * (r₁ ^ (b₁ + 1))⁻¹ * (r₂ ^ (s' + 1) * r₂ ^ (b₁ + 1))⁻¹ * phiTilt c₀ γ (y / (2 : ℝ) ^ (b₁ + 1)) := by
                rw [hr2_pow]
          _ = (r₂ ^ (s' + 1))⁻¹ * (3 * ((r₁ ^ (b₁ + 1))⁻¹ * (r₂ ^ (b₁ + 1))⁻¹) * phiTilt c₀ γ (y / (2 : ℝ) ^ (b₁ + 1))) := by
                rw [mul_inv]; ring
      | zero b hb hne =>
        right; left
        rw [hu_case] at hSu hBu
        simp only [pairS, pairB] at hSu hBu
        have hNi : (2 : ℤ) ^ (c₁ + 1) * b = N := by exact_mod_cast hBu
        have hc_eq : c₁ = s' + 1 + b₁ := by omega
        have hc_lt : c₁ + 1 < V := by
          obtain ⟨t, ht⟩ : (2 : ℤ) ∣ b := Int.dvd_of_emod_eq_zero hb
          have hd : (2 : ℤ) ^ (c₁ + 2) ∣ N := ⟨t, by rw [← hNi, ht, pow_succ]; ring⟩
          have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hN_ne).mp (Int.natCast_dvd.mp hd)
          omega
        refine ⟨⟨hc_eq, by omega⟩, ?_⟩
        simp only [vTilt]
        have harg : (b : ℝ) = y / (2 : ℝ) ^ (b₁ + 1) := by
          rw [hy_eq]
          have hNr : (N : ℝ) = (2 : ℝ) ^ (c₁ + 1) * (b : ℝ) := by exact_mod_cast hNi.symm
          rw [hNr, hc_eq, show s' + 1 + b₁ + 1 = (s' + 1) + (b₁ + 1) by omega, pow_add]
          have hne1 : (2 : ℝ) ^ (s' + 1) ≠ 0 := by positivity
          have hne2 : (2 : ℝ) ^ (b₁ + 1) ≠ 0 := by positivity
          field_simp [hne1, hne2]
        rw [harg, hc_eq, show s' + 1 + b₁ + 1 = (s' + 1) + (b₁ + 1) by omega, pow_add]
        dsimp only [R]; rw [mul_pow, mul_inv, mul_inv]; ring
      | neg s b hb =>
        right; right
        rw [hu_case] at hSu hBu
        simp only [pairS, pairB] at hSu hBu
        have hNi : (2 : ℤ) ^ (s' + 1 + (b₁ + 1)) * b = N := by
          have hpow : c₁ + 1 = (s' + 1 + (b₁ + 1)) + (s + 1) := by omega
          have h2ne : (2 : ℚ) ^ (s + 1) ≠ 0 := by positivity
          have hq : (2 : ℚ) ^ (s' + 1 + (b₁ + 1)) * (b : ℚ) = (N : ℚ) := by
            conv_rhs => rw [← hBu, hpow, pow_add]
            calc (2 : ℚ) ^ (s' + 1 + (b₁ + 1)) * (b : ℚ)
                = (2 : ℚ) ^ (s' + 1 + (b₁ + 1)) * ((2 : ℚ) ^ (s + 1) * ((2 : ℚ) ^ (s + 1))⁻¹) * (b : ℚ) := by
                    rw [mul_inv_cancel₀ h2ne, mul_one]
              _ = (2 : ℚ) ^ (s' + 1 + (b₁ + 1)) * (2 : ℚ) ^ (s + 1) * ((b : ℚ) * ((2 : ℚ) ^ (s + 1))⁻¹) := by ring
          exact_mod_cast hq
        have hVeq : s' + 1 + (b₁ + 1) = V := by
          have hd : (2 : ℤ) ^ (s' + 1 + (b₁ + 1)) ∣ N := ⟨b, hNi.symm⟩
          have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hN_ne).mp (Int.natCast_dvd.mp hd)
          by_contra hne
          have h2dvd : (2 : ℤ) ^ (s' + 1 + (b₁ + 1) + 1) ∣ N :=
            (pow_dvd_pow 2 (by omega : s' + 1 + (b₁ + 1) + 1 ≤ V)).trans hV_dvd
          obtain ⟨t, ht⟩ := h2dvd
          have : (2 : ℤ) ^ (s' + 1 + (b₁ + 1)) * b = (2 : ℤ) ^ (s' + 1 + (b₁ + 1)) * (2 * t) := by
            rw [hNi, ht, pow_succ]; ring
          have hb2 : b = 2 * t := mul_left_cancel₀ (by positivity) this
          omega
        have hk_eq : b₁ + 1 = k := by omega
        have hk1 : 1 ≤ k := by omega
        have hVlt : V < c₁ + 1 := by omega
        refine ⟨⟨hk1, hk_eq, hVlt⟩, ?_⟩
        simp only [vTilt]
        have harg : -((b : ℝ) / (2 : ℝ) ^ (s + 1)) = -y / (2 : ℝ) ^ (c₁ + 1 - (s' + 1)) := by
          rw [hy_eq]
          have hNr : (N : ℝ) = (2 : ℝ) ^ V * (b : ℝ) := by rw [← hVeq]; exact_mod_cast hNi.symm
          rw [hNr]
          have hsum : (s' + 1) + (c₁ + 1 - (s' + 1)) = V + (s + 1) := by omega
          have hpow : (2 : ℝ) ^ (s' + 1) * (2 : ℝ) ^ (c₁ + 1 - (s' + 1)) = (2 : ℝ) ^ V * (2 : ℝ) ^ (s + 1) := by
            rw [← pow_add, ← pow_add, hsum]
          have hne1 : (2 : ℝ) ^ (s + 1) ≠ 0 := by positivity
          have hne2 : (2 : ℝ) ^ (s' + 1) ≠ 0 := by positivity
          have hne3 : (2 : ℝ) ^ (c₁ + 1 - (s' + 1)) ≠ 0 := by positivity
          field_simp [hne1, hne2, hne3]
          linear_combination -(b : ℝ) * hpow
        rw [harg]
        have he1 : (b₁ + 1) + (s + 1) = c₁ + 1 - (s' + 1) := by omega
        have he2 : c₁ + 1 = (s' + 1) + (c₁ + 1 - (s' + 1)) := by omega
        have hr1_pow : r₁ ^ (b₁ + 1) * r₁ ^ (s + 1) = r₁ ^ (c₁ + 1 - (s' + 1)) := by rw [← pow_add, he1]
        have hr2_pow : r₂ ^ (c₁ + 1) = r₂ ^ (s' + 1) * r₂ ^ (c₁ + 1 - (s' + 1)) := by rw [← pow_add, ← he2]
        dsimp only [R]; rw [mul_pow, hr2_pow, mul_inv, mul_inv]
        calc (3 : ℝ) * (r₁ ^ (b₁ + 1))⁻¹ * ((r₂ ^ (s' + 1))⁻¹ * (r₂ ^ (c₁ + 1 - (s' + 1)))⁻¹) *
              ((r₁ ^ (s + 1))⁻¹ * phiTilt c₀ γ (-y / (2 : ℝ) ^ (c₁ + 1 - (s' + 1))))
            = (r₂ ^ (s' + 1))⁻¹ * (3 * ((r₁ ^ (b₁ + 1) * r₁ ^ (s + 1))⁻¹ * (r₂ ^ (c₁ + 1 - (s' + 1)))⁻¹) *
                phiTilt c₀ γ (-y / (2 : ℝ) ^ (c₁ + 1 - (s' + 1)))) := by rw [mul_inv]; ring
          _ = (r₂ ^ (s' + 1))⁻¹ * (3 * ((r₁ ^ (c₁ + 1 - (s' + 1)))⁻¹ * (r₂ ^ (c₁ + 1 - (s' + 1)))⁻¹) *
                phiTilt c₀ γ (-y / (2 : ℝ) ^ (c₁ + 1 - (s' + 1)))) := by rw [hr1_pow]
    -- Split `tsum` over `p : ℕ × ℕ` into the 3 disjoint pieces!
    let term : ℕ × ℕ → ℝ := fun p =>
      if h : ∃ u : PairState, pairStepRel u (.pos s' b' hb') p.1 p.2 then
        (3 : ℝ) * (r₁ ^ (p.1 + 1))⁻¹ * (r₂ ^ (p.2 + 1))⁻¹ * vTilt r₁ r₂ c₀ γ h.choose
      else 0
    have hterm_nn : ∀ p, 0 ≤ term p := fun p => by
      dsimp only [term]; split_ifs
      · exact mul_nonneg (by positivity) (vTilt_pos hr₁_pos hr₂_pos hc₀ γ _).le
      · exact le_rfl
    have hphi_ub : ∀ u : ℝ, phiTilt c₀ γ u ≤ c₀ ^ (-γ) := fun u => by
      unfold phiTilt
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hc₀.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos hc₀ γ) ?_
      calc c₀ ^ γ = (c₀ ^ 2) ^ (γ / 2) := by
            rw [← Real.rpow_natCast c₀ 2, ← Real.rpow_mul hc₀.le]; congr 1; ring
        _ ≤ (c₀ ^ 2 + (u - 1) ^ 2) ^ (γ / 2) :=
            Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg (u - 1)]) (by linarith)
    -- Summability of the three RHS pieces
    have hgeom_R : Summable (fun j : ℕ => (3 : ℝ) * (R ^ (k + 1 + j))⁻¹ * c₀ ^ (-γ)) := by
      have hrew : (fun j : ℕ => (3 : ℝ) * (R ^ (k + 1 + j))⁻¹ * c₀ ^ (-γ)) =
          fun j => ((3 : ℝ) * (R ^ (k + 1))⁻¹ * c₀ ^ (-γ)) * (R⁻¹) ^ j := by
        ext j; rw [pow_add, mul_inv, inv_pow]; ring
      rw [hrew]
      exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))).mul_left _
    have hs_p2 : Summable (fun j : ℕ => (3 : ℝ) * (R ^ (k + 1 + j))⁻¹ * phiTilt c₀ γ (y / (2 : ℝ) ^ (k + 1 + j))) :=
      Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (phiTilt_pos hc₀ γ _).le)
        (fun j => mul_le_mul_of_nonneg_left (hphi_ub _) (by positivity)) hgeom_R
    have hs_p3 : Summable (fun j : ℕ => (3 : ℝ) * (R ^ (k + 1 + j))⁻¹ * phiTilt c₀ γ (-y / (2 : ℝ) ^ (k + 1 + j))) :=
      Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (phiTilt_pos hc₀ γ _).le)
        (fun j => mul_le_mul_of_nonneg_left (hphi_ub _) (by positivity)) hgeom_R
    -- Define 3 dominating functions on `ℕ × ℕ` corresponding to Pieces 1, 2, 3
    let d1 : ℕ × ℕ → ℝ := fun p =>
      if p.2 = s' + 1 + p.1 ∧ p.1 + 1 < k then
        (r₂ ^ (s' + 1))⁻¹ * ((3 : ℝ) * (R ^ (p.1 + 1))⁻¹ * psi0Tilt c₀ γ (y / (2 : ℝ) ^ (p.1 + 1)))
      else 0
    let d2 : ℕ × ℕ → ℝ := fun p =>
      if p.2 + 1 = V ∧ k ≤ p.1 then
        (r₂ ^ (s' + 1))⁻¹ * ((3 : ℝ) * (R ^ (p.1 + 1))⁻¹ * phiTilt c₀ γ (y / (2 : ℝ) ^ (p.1 + 1)))
      else 0
    let d3 : ℕ × ℕ → ℝ := fun p =>
      if 1 ≤ k ∧ p.1 + 1 = k ∧ V < p.2 + 1 then
        (r₂ ^ (s' + 1))⁻¹ * ((3 : ℝ) * (R ^ (p.2 + 1 - (s' + 1)))⁻¹ *
          phiTilt c₀ γ (-y / (2 : ℝ) ^ (p.2 + 1 - (s' + 1))))
      else 0
    have hd1_sum : Summable d1 ∧ ∑' p : ℕ × ℕ, d1 p =
        (r₂ ^ (s' + 1))⁻¹ * ∑ b1 ∈ Finset.Ico 1 k, (3 : ℝ) * (R ^ b1)⁻¹ * psi0Tilt c₀ γ (y / (2 : ℝ) ^ b1) := by
      let S1 : Finset (ℕ × ℕ) := (Finset.Ico 1 k).image (fun b1 => (b1 - 1, s' + b1))
      have hsupp : ∀ p : ℕ × ℕ, p ∉ S1 → d1 p = 0 := by
        intro p hp; dsimp only [d1]; refine ite_eq_right fun ⟨h1, h2⟩ => hp ?_
        refine Finset.mem_image.mpr ⟨p.1 + 1, Finset.mem_Ico.mpr ⟨by omega, h2⟩, ?_⟩
        ext <;> dsimp only <;> omega
      refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
      rw [tsum_eq_sum hsupp, Finset.sum_image (fun a _ b _ h => by injection h with h1 h2; omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun b1 hb1 => ?_
      have hb1' := Finset.mem_Ico.mp hb1
      dsimp only [d1]
      rw [ite_eq_left ⟨by omega, by omega⟩, Nat.sub_add_cancel hb1'.1]
    have hd2_sum : Summable d2 ∧ ∑' p : ℕ × ℕ, d2 p =
        (r₂ ^ (s' + 1))⁻¹ * ∑' j : ℕ, (3 : ℝ) * (R ^ (k + 1 + j))⁻¹ * phiTilt c₀ γ (y / (2 : ℝ) ^ (k + 1 + j)) := by
      by_cases hV0 : V = 0
      · have h0 : d2 = 0 := by ext p; dsimp only [d2]; rw [ite_eq_right (by omega)]; rfl
        -- Note `V = 0` is actually impossible since `N = 3 b' - 2^(s'+1) + 1` is even!
        exfalso
        have h2pow : (2 : ℤ) ^ (s' + 1) % 2 = 0 := by rw [pow_succ']; omega
        have hNeven : (2 : ℤ) ∣ N := by dsimp only [N]; omega
        have hge1 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hN_ne).mp
          (by simpa using Int.natCast_dvd.mp hNeven : 2 ^ 1 ∣ N.natAbs)
        omega
      · let f2 : ℕ → ℕ × ℕ := fun j => (k + j, V - 1)
        have hf2_inj : Function.Injective f2 := fun j₁ j₂ h => by injection h with h1 _; omega
        have hsupp : Function.support d2 ⊆ Set.range f2 := by
          intro p hp; rw [Function.mem_support] at hp
          by_cases hc : p.2 + 1 = V ∧ k ≤ p.1
          · exact ⟨p.1 - k, by dsimp only [f2]; ext <;> dsimp only <;> omega⟩
          · exact absurd (ite_eq_right hc) hp
        have hcomp : (fun j : ℕ => d2 (f2 j)) =
            fun j => (r₂ ^ (s' + 1))⁻¹ * ((3 : ℝ) * (R ^ (k + 1 + j))⁻¹ * phiTilt c₀ γ (y / (2 : ℝ) ^ (k + 1 + j))) := by
          ext j; dsimp only [d2, f2]
          rw [ite_eq_left ⟨by omega, by omega⟩, show k + j + 1 = k + 1 + j by omega]
        have hs_comp : Summable (fun j : ℕ => d2 (f2 j)) := by rw [hcomp]; exact hs_p2.mul_left _
        have hs_d2 : Summable d2 := (Function.Injective.summable_iff hf2_inj (fun p hp => by
          by_contra hne; exact hp (hsupp (Function.mem_support.mpr hne)))).mp hs_comp
        refine ⟨hs_d2, ?_⟩
        rw [← tsum_subtype_eq_of_support_subset hsupp, ← (Equiv.ofInjective f2 hf2_inj).tsum_eq]
        change ∑' j : ℕ, d2 (f2 j) = _
        rw [hcomp, tsum_mul_left]
    have hd3_sum : Summable d3 ∧ ∑' p : ℕ × ℕ, d3 p =
        (r₂ ^ (s' + 1))⁻¹ * (if 1 ≤ k then ∑' j : ℕ, (3 : ℝ) * (R ^ (k + 1 + j))⁻¹ * phiTilt c₀ γ (-y / (2 : ℝ) ^ (k + 1 + j)) else 0) := by
      by_cases hk1 : 1 ≤ k
      · rw [ite_eq_left hk1]
        let f3 : ℕ → ℕ × ℕ := fun j => (k - 1, V + j)
        have hf3_inj : Function.Injective f3 := fun j₁ j₂ h => by injection h with _ h2; omega
        have hsupp : Function.support d3 ⊆ Set.range f3 := by
          intro p hp; rw [Function.mem_support] at hp
          by_cases hc : 1 ≤ k ∧ p.1 + 1 = k ∧ V < p.2 + 1
          · exact ⟨p.2 - V, by dsimp only [f3]; ext <;> dsimp only <;> omega⟩
          · exact absurd (ite_eq_right hc) hp
        have hcomp : (fun j : ℕ => d3 (f3 j)) =
            fun j => (r₂ ^ (s' + 1))⁻¹ * ((3 : ℝ) * (R ^ (k + 1 + j))⁻¹ * phiTilt c₀ γ (-y / (2 : ℝ) ^ (k + 1 + j))) := by
          ext j; dsimp only [d3, f3]
          rw [ite_eq_left ⟨hk1, by omega, by omega⟩, show V + j + 1 - (s' + 1) = k + 1 + j by omega]
        have hs_comp : Summable (fun j : ℕ => d3 (f3 j)) := by rw [hcomp]; exact hs_p3.mul_left _
        have hs_d3 : Summable d3 := (Function.Injective.summable_iff hf3_inj (fun p hp => by
          by_contra hne; exact hp (hsupp (Function.mem_support.mpr hne)))).mp hs_comp
        refine ⟨hs_d3, ?_⟩
        rw [← tsum_subtype_eq_of_support_subset hsupp, ← (Equiv.ofInjective f3 hf3_inj).tsum_eq]
        change ∑' j : ℕ, d3 (f3 j) = _
        rw [hcomp, tsum_mul_left]
      · rw [ite_eq_right hk1, mul_zero]
        have h0 : d3 = 0 := by ext p; dsimp only [d3]; rw [ite_eq_right (fun h => hk1 h.1)]; rfl
        rw [h0]; exact ⟨summable_zero, tsum_zero⟩
    have hpt_le : ∀ p : ℕ × ℕ, term p ≤ d1 p + d2 p + d3 p := by
      intro p
      have hd1_nn : 0 ≤ d1 p := by dsimp only [d1]; split_ifs <;> [exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (psi0Tilt_pos hc₀ γ _).le); exact le_rfl]
      have hd2_nn : 0 ≤ d2 p := by dsimp only [d2]; split_ifs <;> [exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (phiTilt_pos hc₀ γ _).le); exact le_rfl]
      have hd3_nn : 0 ≤ d3 p := by dsimp only [d3]; split_ifs <;> [exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (phiTilt_pos hc₀ γ _).le); exact le_rfl]
      dsimp only [term]
      by_cases h : ∃ u : PairState, pairStepRel u (.pos s' b' hb') p.1 p.2
      · rw [dite_eq_left h]
        rcases hterm_class p h with ⟨hc2, heq⟩ | ⟨hc1, heq⟩ | ⟨hc3, heq⟩
        · rw [heq]; have : d2 p = _ := ite_eq_left hc2; linarith
        · rw [heq]; have : d1 p = _ := ite_eq_left hc1; linarith
        · rw [heq]; have : d3 p = _ := ite_eq_left hc3; linarith
      · rw [dite_eq_right h]; linarith
    have hs_term : Summable term :=
      Summable.of_nonneg_of_le hterm_nn hpt_le ((hd1_sum.1.add hd2_sum.1).add hd3_sum.1)
    calc pairOpTiltedAdj r₁ r₂ (vTilt r₁ r₂ c₀ γ) (.pos s' b' hb')
        = ∑' p : ℕ × ℕ, term p := rfl
      _ ≤ ∑' p : ℕ × ℕ, (d1 p + d2 p + d3 p) :=
          Summable.tsum_le_tsum hpt_le hs_term ((hd1_sum.1.add hd2_sum.1).add hd3_sum.1)
      _ = (∑' p : ℕ × ℕ, d1 p) + (∑' p : ℕ × ℕ, d2 p) + (∑' p : ℕ × ℕ, d3 p) := by
          rw [Summable.tsum_add (hd1_sum.1.add hd2_sum.1) hd3_sum.1, Summable.tsum_add hd1_sum.1 hd2_sum.1]
      _ = _ := by rw [hd1_sum.2, hd2_sum.2, hd3_sum.2]; ring

/-- Exact 3-piece preimage collapse at `y = PairState.zero b'`! -/
lemma pairOpTiltedAdj_zero_le {r₁ r₂ c₀ γ : ℝ} (hr₁ : 2 < r₁) (hr₂ : 2 < r₂)
    (hc₀ : 0 < c₀) (hγ : 0 < γ) (b' : ℤ) (hb' : b' % 2 = 0) (hne' : b' ≠ 0) :
    let R : ℝ := r₁ * r₂
    let V : ℕ := b'.natAbs.factorization 2
    pairOpTiltedAdj r₁ r₂ (vTilt r₁ r₂ c₀ γ) (.zero b' hb' hne') ≤
      (∑ b1 ∈ Finset.Ico 1 V, (3 : ℝ) * (R ^ b1)⁻¹ * psi0Tilt c₀ γ (3 * (b' : ℝ) / (2 : ℝ) ^ b1)) +
      (∑' j : ℕ, (3 : ℝ) * (R ^ (V + 1 + j))⁻¹ *
        (phiTilt c₀ γ (3 * (b' : ℝ) / (2 : ℝ) ^ (V + 1 + j)) +
         phiTilt c₀ γ (-(3 * (b' : ℝ)) / (2 : ℝ) ^ (V + 1 + j)))) := by
  intro R V
  have hR_gt4 : 4 < R := by dsimp only [R]; nlinarith
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₂_pos : 0 < r₂ := by linarith
  have hR_pos : 0 < R := by linarith
  set N : ℤ := 3 * b'
  have hN_ne : N.natAbs ≠ 0 := by dsimp only [N]; omega
  have hV_eq : N.natAbs.factorization 2 = V := by
    dsimp only [N, V]
    have hna : (3 * b').natAbs = 3 * b'.natAbs := by simp [Int.natAbs_mul]
    rw [hna, Nat.factorization_mul (by decide) (Int.natAbs_ne_zero.mpr hne'), Finsupp.add_apply]
    have h30 : (3 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    omega
  have hV_dvd : (2 : ℤ) ^ V ∣ N := by rw [← hV_eq]; exact Int.natCast_dvd.mpr (Nat.ordProj_dvd N.natAbs 2)
  have hV_ge1 : 1 ≤ V := by
    have h2 : (2 : ℤ) ∣ b' := Int.dvd_of_emod_eq_zero hb'
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Int.natAbs_ne_zero.mpr hne')).mp
      (by simpa using Int.natCast_dvd.mp h2 : 2 ^ 1 ∣ b'.natAbs)
  have hterm_class : ∀ (p : ℕ × ℕ) (h : ∃ u : PairState, pairStepRel u (.zero b' hb' hne') p.1 p.2),
      ((p.1 = p.2 ∧ p.1 + 1 < V) ∧
        (3 : ℝ) * (r₁ ^ (p.1 + 1))⁻¹ * (r₂ ^ (p.2 + 1))⁻¹ * vTilt r₁ r₂ c₀ γ h.choose =
          (3 : ℝ) * (R ^ (p.1 + 1))⁻¹ * psi0Tilt c₀ γ (3 * (b' : ℝ) / (2 : ℝ) ^ (p.1 + 1))) ∨
      ((p.2 + 1 = V ∧ V < p.1 + 1) ∧
        (3 : ℝ) * (r₁ ^ (p.1 + 1))⁻¹ * (r₂ ^ (p.2 + 1))⁻¹ * vTilt r₁ r₂ c₀ γ h.choose =
          (3 : ℝ) * (R ^ (p.1 + 1))⁻¹ * phiTilt c₀ γ (3 * (b' : ℝ) / (2 : ℝ) ^ (p.1 + 1))) ∨
      ((p.1 + 1 = V ∧ V < p.2 + 1) ∧
        (3 : ℝ) * (r₁ ^ (p.1 + 1))⁻¹ * (r₂ ^ (p.2 + 1))⁻¹ * vTilt r₁ r₂ c₀ γ h.choose =
          (3 : ℝ) * (R ^ (p.2 + 1))⁻¹ * phiTilt c₀ γ (-(3 * (b' : ℝ)) / (2 : ℝ) ^ (p.2 + 1))) := by
    rintro ⟨b₁, c₁⟩ h
    set u := h.choose
    have hu : pairStepRel u (.zero b' hb' hne') b₁ c₁ := h.choose_spec
    have hSu : pairS u = (b₁ : ℤ) - (c₁ : ℤ) := by
      have h1 : (0 : ℤ) = pairS u + (c₁ : ℤ) - (b₁ : ℤ) := hu.1
      omega
    have hBu : (2 : ℚ) ^ (c₁ + 1) * pairB u = (N : ℚ) := by
      have h2 : (3 : ℚ) * (b' : ℚ) = 1 + (2 : ℚ) ^ (c₁ + 1) * pairB u - 1 := hu.2
      dsimp only [N]; push_cast; linarith
    cases hu_case : u with
    | zero b hb hne =>
      left
      rw [hu_case] at hSu hBu; simp only [pairS, pairB] at hSu hBu
      have hNi : (2 : ℤ) ^ (c₁ + 1) * b = N := by exact_mod_cast hBu
      have hbc : b₁ = c₁ := by omega
      have hlt : b₁ + 1 < V := by
        obtain ⟨t, ht⟩ : (2 : ℤ) ∣ b := Int.dvd_of_emod_eq_zero hb
        have hd : (2 : ℤ) ^ (b₁ + 2) ∣ N := ⟨t, by rw [← hNi, hbc, ht, pow_succ]; ring⟩
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hN_ne).mp (Int.natCast_dvd.mp hd)
        omega
      refine ⟨⟨hbc, hlt⟩, ?_⟩
      simp only [vTilt]
      have harg : (b : ℝ) = 3 * (b' : ℝ) / (2 : ℝ) ^ (b₁ + 1) := by
        have hNr : (3 : ℝ) * (b' : ℝ) = (2 : ℝ) ^ (b₁ + 1) * (b : ℝ) := by
          rw [hbc]; exact_mod_cast hNi.symm
        rw [hNr, mul_div_cancel_left₀ _ (by positivity)]
      rw [harg, ← hbc]; dsimp only [R]; rw [mul_pow, mul_inv]; ring
    | pos s b hb =>
      right; left
      rw [hu_case] at hSu hBu; simp only [pairS, pairB] at hSu hBu
      have hNi : (2 : ℤ) ^ (c₁ + 1) * b = N := by exact_mod_cast hBu
      have hcV : c₁ + 1 = V := by
        have hd : (2 : ℤ) ^ (c₁ + 1) ∣ N := ⟨b, hNi.symm⟩
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hN_ne).mp (Int.natCast_dvd.mp hd)
        by_contra hne
        have h2dvd : (2 : ℤ) ^ (c₁ + 2) ∣ N := (pow_dvd_pow 2 (by omega : c₁ + 2 ≤ V)).trans hV_dvd
        obtain ⟨t, ht⟩ := h2dvd
        have : (2 : ℤ) ^ (c₁ + 1) * b = (2 : ℤ) ^ (c₁ + 1) * (2 * t) := by rw [hNi, ht, pow_succ]; ring
        have hb2 : b = 2 * t := mul_left_cancel₀ (by positivity) this
        omega
      have hs_eq : s + 1 = (b₁ + 1) - V := by omega
      refine ⟨⟨hcV, by omega⟩, ?_⟩
      simp only [vTilt]
      have harg : (b : ℝ) / (2 : ℝ) ^ (s + 1) = 3 * (b' : ℝ) / (2 : ℝ) ^ (b₁ + 1) := by
        have hNr : (3 : ℝ) * (b' : ℝ) = (2 : ℝ) ^ V * (b : ℝ) := by rw [← hcV]; exact_mod_cast hNi.symm
        have hsplit : b₁ + 1 = V + (s + 1) := by omega
        rw [hNr, hsplit, pow_add]
        have hne1 : (2 : ℝ) ^ V ≠ 0 := by positivity
        have hne2 : (2 : ℝ) ^ (s + 1) ≠ 0 := by positivity
        field_simp [hne1, hne2]; rw [pow_add, pow_succ]; ring
      rw [harg, hcV, hs_eq]
      have hr2_pow : r₂ ^ V * r₂ ^ (b₁ + 1 - V) = r₂ ^ (b₁ + 1) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      dsimp only [R]; rw [mul_pow, ← hr2_pow, mul_inv, mul_inv]; ring
    | neg s b hb =>
      right; right
      rw [hu_case] at hSu hBu; simp only [pairS, pairB] at hSu hBu
      have hNi : (2 : ℤ) ^ (b₁ + 1) * b = N := by
        have hpow : c₁ + 1 = (b₁ + 1) + (s + 1) := by omega
        have h2ne : (2 : ℚ) ^ (s + 1) ≠ 0 := by positivity
        have hq : (2 : ℚ) ^ (b₁ + 1) * (b : ℚ) = (N : ℚ) := by
          conv_rhs => rw [← hBu, hpow, pow_add]
          calc (2 : ℚ) ^ (b₁ + 1) * (b : ℚ)
              = (2 : ℚ) ^ (b₁ + 1) * ((2 : ℚ) ^ (s + 1) * ((2 : ℚ) ^ (s + 1))⁻¹) * (b : ℚ) := by
                  rw [mul_inv_cancel₀ h2ne, mul_one]
            _ = (2 : ℚ) ^ (b₁ + 1) * (2 : ℚ) ^ (s + 1) * ((b : ℚ) * ((2 : ℚ) ^ (s + 1))⁻¹) := by ring
        exact_mod_cast hq
      have hbV : b₁ + 1 = V := by
        have hd : (2 : ℤ) ^ (b₁ + 1) ∣ N := ⟨b, hNi.symm⟩
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hN_ne).mp (Int.natCast_dvd.mp hd)
        by_contra hne
        have h2dvd : (2 : ℤ) ^ (b₁ + 2) ∣ N := (pow_dvd_pow 2 (by omega : b₁ + 2 ≤ V)).trans hV_dvd
        obtain ⟨t, ht⟩ := h2dvd
        have : (2 : ℤ) ^ (b₁ + 1) * b = (2 : ℤ) ^ (b₁ + 1) * (2 * t) := by rw [hNi, ht, pow_succ]; ring
        have hb2 : b = 2 * t := mul_left_cancel₀ (by positivity) this
        omega
      have hs_eq : s + 1 = (c₁ + 1) - V := by omega
      refine ⟨⟨hbV, by omega⟩, ?_⟩
      simp only [vTilt]
      have harg : -((b : ℝ) / (2 : ℝ) ^ (s + 1)) = -(3 * (b' : ℝ)) / (2 : ℝ) ^ (c₁ + 1) := by
        have hNr : (3 : ℝ) * (b' : ℝ) = (2 : ℝ) ^ V * (b : ℝ) := by rw [← hbV]; exact_mod_cast hNi.symm
        have hsplit : c₁ + 1 = V + (s + 1) := by omega
        rw [hNr, hsplit, pow_add]
        have hne1 : (2 : ℝ) ^ V ≠ 0 := by positivity
        have hne2 : (2 : ℝ) ^ (s + 1) ≠ 0 := by positivity
        field_simp [hne1, hne2]; rw [pow_add, pow_succ]; ring
      rw [harg, hbV, hs_eq]
      have hr1_pow : r₁ ^ V * r₁ ^ (c₁ + 1 - V) = r₁ ^ (c₁ + 1) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      dsimp only [R]; rw [mul_pow, ← hr1_pow, mul_inv, mul_inv]; ring
  let term : ℕ × ℕ → ℝ := fun p =>
    if h : ∃ u : PairState, pairStepRel u (.zero b' hb' hne') p.1 p.2 then
      (3 : ℝ) * (r₁ ^ (p.1 + 1))⁻¹ * (r₂ ^ (p.2 + 1))⁻¹ * vTilt r₁ r₂ c₀ γ h.choose
    else 0
  have hterm_nn : ∀ p, 0 ≤ term p := fun p => by
    dsimp only [term]; split_ifs
    · exact mul_nonneg (by positivity) (vTilt_pos hr₁_pos hr₂_pos hc₀ γ _).le
    · exact le_rfl
  have hphi_ub : ∀ u : ℝ, phiTilt c₀ γ u ≤ c₀ ^ (-γ) := fun u => by
    unfold phiTilt
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hc₀.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos hc₀ γ) ?_
    calc c₀ ^ γ = (c₀ ^ 2) ^ (γ / 2) := by
          rw [← Real.rpow_natCast c₀ 2, ← Real.rpow_mul hc₀.le]; congr 1; ring
      _ ≤ (c₀ ^ 2 + (u - 1) ^ 2) ^ (γ / 2) :=
          Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg (u - 1)]) (by linarith)
  have hgeom_R : Summable (fun j : ℕ => (3 : ℝ) * (R ^ (V + 1 + j))⁻¹ * c₀ ^ (-γ)) := by
    have hrew : (fun j : ℕ => (3 : ℝ) * (R ^ (V + 1 + j))⁻¹ * c₀ ^ (-γ)) =
        fun j => ((3 : ℝ) * (R ^ (V + 1))⁻¹ * c₀ ^ (-γ)) * (R⁻¹) ^ j := by
      ext j; rw [pow_add, mul_inv, inv_pow]; ring
    rw [hrew]; exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))).mul_left _
  have hs_p2 : Summable (fun j : ℕ => (3 : ℝ) * (R ^ (V + 1 + j))⁻¹ * phiTilt c₀ γ (3 * (b' : ℝ) / (2 : ℝ) ^ (V + 1 + j))) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (phiTilt_pos hc₀ γ _).le)
      (fun j => mul_le_mul_of_nonneg_left (hphi_ub _) (by positivity)) hgeom_R
  have hs_p3 : Summable (fun j : ℕ => (3 : ℝ) * (R ^ (V + 1 + j))⁻¹ * phiTilt c₀ γ (-(3 * (b' : ℝ)) / (2 : ℝ) ^ (V + 1 + j))) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (phiTilt_pos hc₀ γ _).le)
      (fun j => mul_le_mul_of_nonneg_left (hphi_ub _) (by positivity)) hgeom_R
  let d1 : ℕ × ℕ → ℝ := fun p =>
    if p.1 = p.2 ∧ p.1 + 1 < V then (3 : ℝ) * (R ^ (p.1 + 1))⁻¹ * psi0Tilt c₀ γ (3 * (b' : ℝ) / (2 : ℝ) ^ (p.1 + 1)) else 0
  let d2 : ℕ × ℕ → ℝ := fun p =>
    if p.2 + 1 = V ∧ V < p.1 + 1 then (3 : ℝ) * (R ^ (p.1 + 1))⁻¹ * phiTilt c₀ γ (3 * (b' : ℝ) / (2 : ℝ) ^ (p.1 + 1)) else 0
  let d3 : ℕ × ℕ → ℝ := fun p =>
    if p.1 + 1 = V ∧ V < p.2 + 1 then (3 : ℝ) * (R ^ (p.2 + 1))⁻¹ * phiTilt c₀ γ (-(3 * (b' : ℝ)) / (2 : ℝ) ^ (p.2 + 1)) else 0
  have hd1_sum : Summable d1 ∧ ∑' p : ℕ × ℕ, d1 p =
      ∑ b1 ∈ Finset.Ico 1 V, (3 : ℝ) * (R ^ b1)⁻¹ * psi0Tilt c₀ γ (3 * (b' : ℝ) / (2 : ℝ) ^ b1) := by
    let S1 : Finset (ℕ × ℕ) := (Finset.Ico 1 V).image (fun b1 => (b1 - 1, b1 - 1))
    have hsupp : ∀ p : ℕ × ℕ, p ∉ S1 → d1 p = 0 := by
      intro p hp; dsimp only [d1]; refine ite_eq_right fun ⟨h1, h2⟩ => hp ?_
      refine Finset.mem_image.mpr ⟨p.1 + 1, Finset.mem_Ico.mpr ⟨by omega, h2⟩, ?_⟩
      ext <;> dsimp only <;> omega
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    rw [tsum_eq_sum hsupp, Finset.sum_image (fun a ha b hb h => by
      have ha' := (Finset.mem_Ico.mp ha).1; have hb' := (Finset.mem_Ico.mp hb).1
      injection h with h1 _; omega)]
    refine Finset.sum_congr rfl fun b1 hb1 => ?_
    have hb1' := Finset.mem_Ico.mp hb1
    dsimp only [d1]; rw [ite_eq_left ⟨rfl, by omega⟩, Nat.sub_add_cancel hb1'.1]
  have hd2_sum : Summable d2 ∧ ∑' p : ℕ × ℕ, d2 p =
      ∑' j : ℕ, (3 : ℝ) * (R ^ (V + 1 + j))⁻¹ * phiTilt c₀ γ (3 * (b' : ℝ) / (2 : ℝ) ^ (V + 1 + j)) := by
    let f2 : ℕ → ℕ × ℕ := fun j => (V + j, V - 1)
    have hf2_inj : Function.Injective f2 := fun j₁ j₂ h => by injection h with h1 _; omega
    have hsupp : Function.support d2 ⊆ Set.range f2 := by
      intro p hp; rw [Function.mem_support] at hp
      by_cases hc : p.2 + 1 = V ∧ V < p.1 + 1
      · exact ⟨p.1 - V, by dsimp only [f2]; ext <;> dsimp only <;> omega⟩
      · exact absurd (ite_eq_right hc) hp
    have hcomp : (fun j : ℕ => d2 (f2 j)) =
        fun j => (3 : ℝ) * (R ^ (V + 1 + j))⁻¹ * phiTilt c₀ γ (3 * (b' : ℝ) / (2 : ℝ) ^ (V + 1 + j)) := by
      ext j; dsimp only [d2, f2]; rw [ite_eq_left ⟨by omega, by omega⟩, show V + j + 1 = V + 1 + j by omega]
    have hs_comp : Summable (fun j : ℕ => d2 (f2 j)) := by rw [hcomp]; exact hs_p2
    have hs_d2 : Summable d2 := (Function.Injective.summable_iff hf2_inj (fun p hp => by
      by_contra hne; exact hp (hsupp (Function.mem_support.mpr hne)))).mp hs_comp
    refine ⟨hs_d2, ?_⟩
    rw [← tsum_subtype_eq_of_support_subset hsupp, ← (Equiv.ofInjective f2 hf2_inj).tsum_eq]
    change ∑' j : ℕ, d2 (f2 j) = _; rw [hcomp]
  have hd3_sum : Summable d3 ∧ ∑' p : ℕ × ℕ, d3 p =
      ∑' j : ℕ, (3 : ℝ) * (R ^ (V + 1 + j))⁻¹ * phiTilt c₀ γ (-(3 * (b' : ℝ)) / (2 : ℝ) ^ (V + 1 + j)) := by
    let f3 : ℕ → ℕ × ℕ := fun j => (V - 1, V + j)
    have hf3_inj : Function.Injective f3 := fun j₁ j₂ h => by injection h with _ h2; omega
    have hsupp : Function.support d3 ⊆ Set.range f3 := by
      intro p hp; rw [Function.mem_support] at hp
      by_cases hc : p.1 + 1 = V ∧ V < p.2 + 1
      · exact ⟨p.2 - V, by dsimp only [f3]; ext <;> dsimp only <;> omega⟩
      · exact absurd (ite_eq_right hc) hp
    have hcomp : (fun j : ℕ => d3 (f3 j)) =
        fun j => (3 : ℝ) * (R ^ (V + 1 + j))⁻¹ * phiTilt c₀ γ (-(3 * (b' : ℝ)) / (2 : ℝ) ^ (V + 1 + j)) := by
      ext j; dsimp only [d3, f3]; rw [ite_eq_left ⟨by omega, by omega⟩, show V + j + 1 = V + 1 + j by omega]
    have hs_comp : Summable (fun j : ℕ => d3 (f3 j)) := by rw [hcomp]; exact hs_p3
    have hs_d3 : Summable d3 := (Function.Injective.summable_iff hf3_inj (fun p hp => by
      by_contra hne; exact hp (hsupp (Function.mem_support.mpr hne)))).mp hs_comp
    refine ⟨hs_d3, ?_⟩
    rw [← tsum_subtype_eq_of_support_subset hsupp, ← (Equiv.ofInjective f3 hf3_inj).tsum_eq]
    change ∑' j : ℕ, d3 (f3 j) = _; rw [hcomp]
  have hpt_le : ∀ p : ℕ × ℕ, term p ≤ d1 p + d2 p + d3 p := by
    intro p
    have hd1_nn : 0 ≤ d1 p := by dsimp only [d1]; split_ifs <;> [exact mul_nonneg (by positivity) (psi0Tilt_pos hc₀ γ _).le; exact le_rfl]
    have hd2_nn : 0 ≤ d2 p := by dsimp only [d2]; split_ifs <;> [exact mul_nonneg (by positivity) (phiTilt_pos hc₀ γ _).le; exact le_rfl]
    have hd3_nn : 0 ≤ d3 p := by dsimp only [d3]; split_ifs <;> [exact mul_nonneg (by positivity) (phiTilt_pos hc₀ γ _).le; exact le_rfl]
    dsimp only [term]
    by_cases h : ∃ u : PairState, pairStepRel u (.zero b' hb' hne') p.1 p.2
    · rw [dite_eq_left h]
      rcases hterm_class p h with ⟨hc1, heq⟩ | ⟨hc2, heq⟩ | ⟨hc3, heq⟩
      · rw [heq]; have : d1 p = _ := ite_eq_left hc1; linarith
      · rw [heq]; have : d2 p = _ := ite_eq_left hc2; linarith
      · rw [heq]; have : d3 p = _ := ite_eq_left hc3; linarith
    · rw [dite_eq_right h]; linarith
  have hs_term : Summable term :=
    Summable.of_nonneg_of_le hterm_nn hpt_le ((hd1_sum.1.add hd2_sum.1).add hd3_sum.1)
  calc pairOpTiltedAdj r₁ r₂ (vTilt r₁ r₂ c₀ γ) (.zero b' hb' hne')
      = ∑' p : ℕ × ℕ, term p := rfl
    _ ≤ ∑' p : ℕ × ℕ, (d1 p + d2 p + d3 p) :=
        Summable.tsum_le_tsum hpt_le hs_term ((hd1_sum.1.add hd2_sum.1).add hd3_sum.1)
    _ = (∑' p : ℕ × ℕ, d1 p) + (∑' p : ℕ × ℕ, d2 p) + (∑' p : ℕ × ℕ, d3 p) := by
        rw [Summable.tsum_add (hd1_sum.1.add hd2_sum.1) hd3_sum.1, Summable.tsum_add hd1_sum.1 hd2_sum.1]
    _ = _ := by
        rw [hd1_sum.2, hd2_sum.2, hd3_sum.2, add_assoc, ← hs_p2.tsum_add hs_p3]
        congr 1; refine tsum_congr fun j => by ring

/-- Exact `pairDual` symmetry of `pairOpTiltedAdj`: swapping `(r₁, r₂) ↔ (r₂, r₁)` handles `s' < 0` in 3 lines! -/
lemma pairOpTiltedAdj_dual (r₁ r₂ c₀ γ : ℝ) (y : PairState) :
    pairOpTiltedAdj r₁ r₂ (vTilt r₁ r₂ c₀ γ) (pairDual y) =
      pairOpTiltedAdj r₂ r₁ (vTilt r₂ r₁ c₀ γ) y := by
  unfold pairOpTiltedAdj
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun ⟨c₁, b₁⟩ => ?_
  change (if h : ∃ x : PairState, pairStepRel x (pairDual y) b₁ c₁ then
      (3 : ℝ) * (r₁ ^ (b₁ + 1))⁻¹ * (r₂ ^ (c₁ + 1))⁻¹ * vTilt r₁ r₂ c₀ γ h.choose
    else 0) =
    if h : ∃ x : PairState, pairStepRel x y c₁ b₁ then
      (3 : ℝ) * (r₂ ^ (c₁ + 1))⁻¹ * (r₁ ^ (b₁ + 1))⁻¹ * vTilt r₂ r₁ c₀ γ h.choose
    else 0
  have hiff : (∃ x : PairState, pairStepRel x (pairDual y) b₁ c₁) ↔
      (∃ u : PairState, pairStepRel u y c₁ b₁) := by
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨pairDual x, ?_⟩
      have h1 := (pairStepRel_dual_iff x (pairDual y) b₁ c₁).mpr hx
      rwa [pairDual_pairDual] at h1
    · rintro ⟨u, hu⟩
      refine ⟨pairDual u, ?_⟩
      exact (pairStepRel_dual_iff u y c₁ b₁).mpr hu
  by_cases h : ∃ u : PairState, pairStepRel u y c₁ b₁
  · have h' : ∃ x : PairState, pairStepRel x (pairDual y) b₁ c₁ := hiff.mpr h
    rw [dite_eq_left h', dite_eq_left h]
    have hch : h'.choose = pairDual h.choose := by
      apply pairStepRel_unique_left h'.choose_spec
      exact (pairStepRel_dual_iff h.choose y c₁ b₁).mpr h.choose_spec
    rw [hch, vTilt_dual]
    ring
  · have h' : ¬ ∃ x : PairState, pairStepRel x (pairDual y) b₁ c₁ := mt hiff.mp h
    rw [dite_eq_right h', dite_eq_right h]

end Section1PairStateAndCollapse

/-! ## Section 2: Pure-Analytic Zero-Bin Tilted `ℓ¹(I)` Contraction & Bad-Path Exponential Decay

Using `u = 1/1000`, `θ = u^7 = 10^{-21}`, `c₀ = u^{-3} = 10^9`, `δ = u^{14} = 10^{-42}`,
`κ = 1/1000`, `γ = 1 + δ`, we prove `exp((33/20) θ) * A^*_{θ, κ θ}[v] ≤ (1 - θ/10) * v`
on 100% of infinite `PairState` with ZERO floating-point grids, ZERO interval-bin tables,
and ZERO `native_decide`.
-/
section Section2PureAnalyticContractionAndBadPaths

/-- Explicit rational parameters for the zero-bin tilted `ℓ^1(I)` contraction certificate. -/
noncomputable def uParam : ℝ := (1 : ℝ) / 1000
noncomputable def thetaTilt : ℝ := uParam ^ 7
noncomputable def c0Tilt : ℝ := (1000 : ℝ) ^ 3
noncomputable def deltaTilt : ℝ := uParam ^ 14
noncomputable def kappaTilt : ℝ := (1 : ℝ) / 1000
noncomputable def gammaTilt : ℝ := 1 + deltaTilt
noncomputable def rhoTilt : ℝ := 1 - thetaTilt / 10
noncomputable def r1Tilt : ℝ := 2 * Real.exp thetaTilt
noncomputable def r2Tilt : ℝ := 2 * Real.exp (kappaTilt * thetaTilt)
noncomputable def RTilt : ℝ := r1Tilt * r2Tilt
noncomputable def ReffTilt : ℝ := RTilt / (2 : ℝ) ^ (2 * deltaTilt)

lemma thetaTilt_eq : thetaTilt = (1 : ℝ) / 10 ^ 21 := by unfold thetaTilt uParam; norm_num
lemma thetaTilt_pos : 0 < thetaTilt := by rw [thetaTilt_eq]; positivity
lemma thetaTilt_le : thetaTilt ≤ (1 : ℝ) / 10 ^ 20 := by rw [thetaTilt_eq]; norm_num
lemma c0Tilt_eq : c0Tilt = (10 : ℝ) ^ 9 := by unfold c0Tilt; norm_num
lemma c0Tilt_pos : 0 < c0Tilt := by rw [c0Tilt_eq]; positivity
lemma deltaTilt_eq : deltaTilt = (1 : ℝ) / 10 ^ 42 := by unfold deltaTilt uParam; norm_num
lemma deltaTilt_pos : 0 < deltaTilt := by rw [deltaTilt_eq]; positivity
lemma kappaTilt_eq : kappaTilt = (1 : ℝ) / 1000 := rfl
lemma kappaTilt_pos : 0 < kappaTilt := by rw [kappaTilt_eq]; positivity
lemma gammaTilt_eq : gammaTilt = 1 + deltaTilt := rfl
lemma gammaTilt_gt_one : 1 < gammaTilt := by rw [gammaTilt_eq]; linarith [deltaTilt_pos]
lemma rhoTilt_eq : rhoTilt = 1 - thetaTilt / 10 := rfl
lemma rhoTilt_pos : 0 < rhoTilt := by rw [rhoTilt_eq]; linarith [thetaTilt_le]
lemma rhoTilt_lt_one : rhoTilt < 1 := by rw [rhoTilt_eq]; linarith [thetaTilt_pos]
lemma r1Tilt_eq : r1Tilt = 2 * Real.exp thetaTilt := rfl
lemma r2Tilt_eq : r2Tilt = 2 * Real.exp (kappaTilt * thetaTilt) := rfl
lemma RTilt_mul_eq : RTilt = r1Tilt * r2Tilt := rfl
lemma ReffTilt_eq : ReffTilt = RTilt / (2 : ℝ) ^ (2 * deltaTilt) := rfl
lemma r1Tilt_gt_two : 2 < r1Tilt := by
  rw [r1Tilt_eq]
  have h1 : 1 < Real.exp thetaTilt := Real.one_lt_exp_iff.mpr thetaTilt_pos
  linarith
lemma r2Tilt_gt_two : 2 < r2Tilt := by
  rw [r2Tilt_eq]
  have h1 : 1 < Real.exp (kappaTilt * thetaTilt) :=
    Real.one_lt_exp_iff.mpr (mul_pos kappaTilt_pos thetaTilt_pos)
  linarith
lemma RTilt_eq : RTilt = 4 * Real.exp ((1 + kappaTilt) * thetaTilt) := by
  rw [RTilt_mul_eq, r1Tilt_eq, r2Tilt_eq]
  rw [show (2 * Real.exp thetaTilt) * (2 * Real.exp (kappaTilt * thetaTilt)) =
      4 * (Real.exp thetaTilt * Real.exp (kappaTilt * thetaTilt)) by ring, ← Real.exp_add]
  congr 2; ring
lemma RTilt_pos : 0 < RTilt := by rw [RTilt_eq]; positivity

/-- Elementary exponential upper bound: for `0 ≤ x ≤ 1/2`, `exp x ≤ 1 + x + x^2`. -/
lemma exp_le_one_add_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg hx0]; linarith) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at h
  rw [abs_of_nonneg hx0] at h
  have hle := (abs_le.mp h).2
  have h2 : |x| ^ 2 * ((2 : ℕ) + 1) / ((Nat.factorial 2 : ℝ) * (2 : ℕ)) ≤ x ^ 2 := by
    rw [abs_of_nonneg hx0]
    norm_num; nlinarith
  nlinarith

lemma ReffTilt_ge : 4 * (1 + (1 + kappaTilt / 2) * thetaTilt) ≤ ReffTilt := by
  rw [ReffTilt_eq, RTilt_eq]
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have := Real.log_le_log (by norm_num) h2
    rwa [Real.log_exp] at this
  have h2d : (2 : ℝ) ^ (2 * deltaTilt) ≤ Real.exp (2 * deltaTilt) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    exact Real.exp_le_exp.mpr (by nlinarith [deltaTilt_pos])
  have hdel_le : 2 * deltaTilt ≤ (kappaTilt / 2) * thetaTilt := by
    rw [deltaTilt_eq, kappaTilt_eq, thetaTilt_eq]; norm_num
  have h2d' : (2 : ℝ) ^ (2 * deltaTilt) ≤ Real.exp ((kappaTilt / 2) * thetaTilt) :=
    h2d.trans (Real.exp_le_exp.mpr hdel_le)
  have hdiv : 4 * Real.exp ((1 + kappaTilt / 2) * thetaTilt) ≤
      4 * Real.exp ((1 + kappaTilt) * thetaTilt) / (2 : ℝ) ^ (2 * deltaTilt) := by
    rw [le_div_iff₀ (by positivity)]
    calc 4 * Real.exp ((1 + kappaTilt / 2) * thetaTilt) * (2 : ℝ) ^ (2 * deltaTilt)
        ≤ 4 * Real.exp ((1 + kappaTilt / 2) * thetaTilt) * Real.exp ((kappaTilt / 2) * thetaTilt) :=
            mul_le_mul_of_nonneg_left h2d' (by positivity)
      _ = 4 * Real.exp ((1 + kappaTilt) * thetaTilt) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hlin : 1 + (1 + kappaTilt / 2) * thetaTilt ≤ Real.exp ((1 + kappaTilt / 2) * thetaTilt) := by
    linarith [Real.add_one_le_exp ((1 + kappaTilt / 2) * thetaTilt)]
  linarith

lemma ReffTilt_gt_four : 4 < ReffTilt := by
  have h := ReffTilt_ge
  have hp : 0 < (1 + kappaTilt / 2) * thetaTilt := by
    have := kappaTilt_pos; have := thetaTilt_pos; positivity
  linarith

lemma RTilt_gt_one : 1 < RTilt := by
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * deltaTilt) :=
    Real.one_le_rpow (by norm_num) (by linarith [deltaTilt_pos])
  have : ReffTilt ≤ RTilt := by rw [ReffTilt_eq]; exact div_le_self RTilt_pos.le h2ge1
  linarith [ReffTilt_gt_four]

lemma ReffTilt_le : ReffTilt ≤ 4 * (1 + 2 * thetaTilt) := by
  rw [ReffTilt_eq, RTilt_eq]
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * deltaTilt) :=
    Real.one_le_rpow (by norm_num) (by linarith [deltaTilt_pos])
  have hexp : Real.exp ((1 + kappaTilt) * thetaTilt) ≤ 1 + 2 * thetaTilt := by
    have h0 : 0 ≤ (1 + kappaTilt) * thetaTilt := by
      have := kappaTilt_pos; have := thetaTilt_pos; positivity
    have h1 : (1 + kappaTilt) * thetaTilt ≤ 1 / 2 := by
      rw [kappaTilt_eq, thetaTilt_eq]; norm_num
    have hb := exp_le_one_add_add_sq h0 h1
    have hsq : ((1 + kappaTilt) * thetaTilt) ^ 2 ≤ (1 / 2) * thetaTilt := by
      rw [kappaTilt_eq, thetaTilt_eq]; norm_num
    have hkt : kappaTilt * thetaTilt ≤ (1 / 2) * thetaTilt := by
      rw [kappaTilt_eq, thetaTilt_eq]; norm_num
    linarith
  calc 4 * Real.exp ((1 + kappaTilt) * thetaTilt) / (2 : ℝ) ^ (2 * deltaTilt)
      ≤ 4 * Real.exp ((1 + kappaTilt) * thetaTilt) / 1 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) h2ge1
    _ = 4 * Real.exp ((1 + kappaTilt) * thetaTilt) := div_one _
    _ ≤ 4 * (1 + 2 * thetaTilt) := by linarith

lemma two_div_Reff_sub_two_le : 2 / (ReffTilt - 2) ≤ 1 - (19 / 10 : ℝ) * thetaTilt := by
  have hge := ReffTilt_ge
  have hden : 0 < ReffTilt - 2 := by linarith [ReffTilt_gt_four]
  rw [div_le_iff₀ hden]
  have hkt : 0 ≤ kappaTilt * thetaTilt := mul_nonneg kappaTilt_pos.le thetaTilt_pos.le
  have hsq : thetaTilt ^ 2 ≤ thetaTilt / 100 := by rw [thetaTilt_eq]; norm_num
  have h1 : 2 + 4 * thetaTilt ≤ ReffTilt - 2 := by linarith
  have h2 : (1 - (19 / 10 : ℝ) * thetaTilt) * (2 + 4 * thetaTilt) ≤
      (1 - (19 / 10 : ℝ) * thetaTilt) * (ReffTilt - 2) :=
    mul_le_mul_of_nonneg_left h1 (by linarith [thetaTilt_le])
  nlinarith

lemma exp_alpha_theta_le : Real.exp ((33 / 20 : ℝ) * thetaTilt) ≤ 1 + (17 / 10 : ℝ) * thetaTilt := by
  have h0 : 0 ≤ (33 / 20 : ℝ) * thetaTilt := by linarith [thetaTilt_pos]
  have h1 : (33 / 20 : ℝ) * thetaTilt ≤ 1 / 2 := by linarith [thetaTilt_le]
  have hb := exp_le_one_add_add_sq h0 h1
  have hsq : ((33 / 20 : ℝ) * thetaTilt) ^ 2 ≤ (1 / 20 : ℝ) * thetaTilt := by
    rw [thetaTilt_eq]; norm_num
  linarith

-- Lock all 11 scalar parameters as `irreducible` so `whnf` / `isDefEq` NEVER expands `10^42`!
attribute [irreducible] uParam thetaTilt c0Tilt deltaTilt kappaTilt gammaTilt rhoTilt
  r1Tilt r2Tilt RTilt ReffTilt

/-! ### Elementary Square-Root, Geometric Series, & Closed-Form 3-Region Bounds -/

lemma sqrt_one_add_le {x : ℝ} (hx : -1 ≤ x) : Real.sqrt (1 + x) ≤ 1 + x / 2 := by
  rw [Real.sqrt_le_iff]
  exact ⟨by linarith, by nlinarith [sq_nonneg x]⟩

/-- Exact universal Taylor bound: `∀ A ≥ 0, B ≥ 0`, `√((1 + A)/(1 + B)) ≤ 1 + (A - B)/2 + B^2/2`! -/
lemma sqrt_div_taylor_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Real.sqrt ((1 + A) / (1 + B)) ≤ 1 + (A - B) / 2 + B ^ 2 / 2 := by
  have hpos : 0 ≤ 1 + (A - B) / 2 + B ^ 2 / 2 := by nlinarith [sq_nonneg (B - 1 / 2)]
  rw [Real.sqrt_le_iff]
  refine ⟨hpos, ?_⟩
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + B)]
  have hpoly : (1 + B) * (2 + A - B + B ^ 2) ^ 2 - 4 * (1 + A) =
      B ^ 2 * (1 + 2 * B + B * (B - 1) ^ 2) + B ^ 4 + 2 * A * B * (1 + B ^ 2) + A ^ 2 * (1 + B) := by
    ring
  have h1 : 0 ≤ B ^ 2 * (1 + 2 * B + B * (B - 1) ^ 2) + B ^ 4 := by positivity
  have h2 : 0 ≤ 2 * A * B * (1 + B ^ 2) := by positivity
  have h3 : 0 ≤ A ^ 2 * (1 + B) := by positivity
  nlinarith

/-- One-line shift perturbation lemma for Region B: `1 + (a + e)^2 ≥ (1 - |e|) (1 + a^2)`. -/
lemma one_add_shift_sq_ge (a e : ℝ) : (1 - |e|) * (1 + a ^ 2) ≤ 1 + (a + e) ^ 2 := by
  have habs : -(|e| * (1 + a ^ 2)) ≤ 2 * a * e := by
    have h1 : 2 * |a| ≤ 1 + a ^ 2 := by nlinarith [sq_nonneg (|a| - 1), sq_abs a]
    have h2 : |2 * a * e| ≤ |e| * (1 + a ^ 2) := by
      calc |2 * a * e| = (2 * |a|) * |e| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ (1 + a ^ 2) * |e| := mul_le_mul_of_nonneg_right h1 (abs_nonneg e)
        _ = |e| * (1 + a ^ 2) := mul_comm _ _
    linarith [(abs_le.mp h2).1]
  nlinarith [sq_nonneg e]

/-- Exact geometric summability helper for `n ↦ r^{n+1}` (`0 ≤ r < 1`). -/
lemma summable_geom_succ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => r ^ (n + 1)) :=
  ((summable_geometric_of_lt_one hr0 hr1).mul_left r).congr fun n => (pow_succ' r n).symm

/-- Exact geometric sum helper: `∑_{n ≥ 0} r^{n+1} = r / (1 - r)` for `0 ≤ r < 1`. -/
lemma tsum_geom_succ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, r ^ (n + 1)) = r / (1 - r) := by
  have hrew : (fun n : ℕ => r ^ (n + 1)) = fun n => r * r ^ n := by ext n; rw [pow_succ']
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

/-- Exact geometric tail helper: `∑_{n ≥ J} r^{n+1} = r^{J+1} / (1 - r)` for `0 ≤ r < 1`. -/
lemma tsum_geom_from {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (J : ℕ) :
    (∑' j : ℕ, r ^ (J + 1 + j)) = r ^ (J + 1) / (1 - r) := by
  have hrew : (fun j : ℕ => r ^ (J + 1 + j)) = fun j => r ^ (J + 1) * r ^ j := by
    ext j; rw [pow_add]
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

/-- Closed-form Region A quadratic bound for `s' ≥ 1`:
    `∑_{b ≥ 1} (3 / 4^b) * (z^2 - ((3 z + 2 - 2^b + δ_s) / 2^b)^2) ≤ -(1/5) z^2 - 1/40`
    for ALL `z ∈ ℝ` and ALL `δ_s ∈ [0, 1/2]`! -/
lemma regionA_quad_le (z δs : ℝ) (hδ0 : 0 ≤ δs) (hδ1 : δs ≤ 1 / 2) :
    (∑' n : ℕ, (3 : ℝ) / (4 : ℝ) ^ (n + 1) *
      (z ^ 2 - ((3 * z + 2 + δs - (2 : ℝ) ^ (n + 1)) / (2 : ℝ) ^ (n + 1)) ^ 2)) ≤
    -(1 / 5 : ℝ) * z ^ 2 - 1 / 40 := by
  have hrew : ∀ n : ℕ,
      (3 : ℝ) / (4 : ℝ) ^ (n + 1) *
        (z ^ 2 - ((3 * z + 2 + δs - (2 : ℝ) ^ (n + 1)) / (2 : ℝ) ^ (n + 1)) ^ 2) =
      (3 * (z ^ 2 - 1)) * ((1 / 4 : ℝ) ^ (n + 1)) +
      (6 * (3 * z + 2 + δs)) * ((1 / 8 : ℝ) ^ (n + 1)) +
      (-3 * (3 * z + 2 + δs) ^ 2) * ((1 / 16 : ℝ) ^ (n + 1)) := by
    intro n
    have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    have h4 : (4 : ℝ) ^ (n + 1) = ((2 : ℝ) ^ (n + 1)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h8 : (8 : ℝ) ^ (n + 1) = ((2 : ℝ) ^ (n + 1)) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h16 : (16 : ℝ) ^ (n + 1) = ((2 : ℝ) ^ (n + 1)) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    simp only [one_div, inv_pow, h4, h8, h16]
    field_simp [h2]; ring
  simp_rw [hrew]
  have hs4 : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ (n + 1)) :=
    summable_geom_succ (by norm_num) (by norm_num)
  have hs8 : Summable (fun n : ℕ => (1 / 8 : ℝ) ^ (n + 1)) :=
    summable_geom_succ (by norm_num) (by norm_num)
  have hs16 : Summable (fun n : ℕ => (1 / 16 : ℝ) ^ (n + 1)) :=
    summable_geom_succ (by norm_num) (by norm_num)
  rw [Summable.tsum_add ((hs4.mul_left _).add (hs8.mul_left _)) (hs16.mul_left _),
      Summable.tsum_add (hs4.mul_left _) (hs8.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left,
      tsum_geom_succ (by norm_num) (by norm_num),
      tsum_geom_succ (by norm_num) (by norm_num),
      tsum_geom_succ (by norm_num) (by norm_num)]
  -- Exact rational evaluation: `-(4/5) z^2 + (6/35 - 6 δs / 5) z + (-1/5 * δs^2 + 2/35 * δs - 3/35)`!
  -- Complete the square in `z` for `-(3/5) z^2 + (6/35 - 6 δs / 5) z + (-1/5 * δs^2 + 2/35 * δs - 3/35) ≤ -1/40`:
  have hsq : 0 ≤ (3 / 5 : ℝ) * (z - (1 / 7 - δs)) ^ 2 := by positivity
  -- At `z = 1/7 - δs`, remainder is `-(1/5) δs^2 + (2/35) δs - 3/35 + (3/5)(1/7 - δs)^2 = (2/5) δs^2 - (4/35) δs - 18/245`
  -- Wait: for `δs ∈ [0, 1/2]`: `(2/5) δs^2 - (4/35) δs - 18/245 ≤ (2/5)(1/4) - (4/35)(1/2) - 18/245`!
  -- Let's check: at `δs = 1/2`: `0.1 - 0.05714 - 0.07347 = -0.03061 < -1/40 = -0.025`!
  have hδ_poly : (2 / 5 : ℝ) * δs ^ 2 - (4 / 35 : ℝ) * δs - 18 / 245 ≤ -(1 / 40 : ℝ) := by
    have : δs * (δs - 1 / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ0 (by linarith)
    nlinarith
  nlinarith

/-- Closed-form Region A quadratic bound for `s' = 0` (`B ≥ 2`). -/
lemma regionA_quad0_le (B : ℝ) (hB : 2 ≤ B) :
    (∑' n : ℕ, (3 : ℝ) / (4 : ℝ) ^ (n + 1) *
      ((B + 1) ^ 2 - (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2)) ≤
    -(4 / 5 : ℝ) * B ^ 2 - 8 / 7 := by
  have hrew : ∀ n : ℕ,
      (3 : ℝ) / (4 : ℝ) ^ (n + 1) * ((B + 1) ^ 2 - (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2) =
      (3 * (B ^ 2 + 2 * B)) * ((1 / 4 : ℝ) ^ (n + 1)) +
      (-18 * B) * ((1 / 8 : ℝ) ^ (n + 1)) +
      (-27 * B ^ 2) * ((1 / 16 : ℝ) ^ (n + 1)) := by
    intro n
    have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    have h4 : (4 : ℝ) ^ (n + 1) = ((2 : ℝ) ^ (n + 1)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h8 : (8 : ℝ) ^ (n + 1) = ((2 : ℝ) ^ (n + 1)) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h16 : (16 : ℝ) ^ (n + 1) = ((2 : ℝ) ^ (n + 1)) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    simp only [one_div, inv_pow, h4, h8, h16]
    field_simp [h2]; ring
  simp_rw [hrew]
  have hs4 : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ (n + 1)) :=
    summable_geom_succ (by norm_num) (by norm_num)
  have hs8 : Summable (fun n : ℕ => (1 / 8 : ℝ) ^ (n + 1)) :=
    summable_geom_succ (by norm_num) (by norm_num)
  have hs16 : Summable (fun n : ℕ => (1 / 16 : ℝ) ^ (n + 1)) :=
    summable_geom_succ (by norm_num) (by norm_num)
  rw [Summable.tsum_add ((hs4.mul_left _).add (hs8.mul_left _)) (hs16.mul_left _),
      Summable.tsum_add (hs4.mul_left _) (hs8.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left,
      tsum_geom_succ (by norm_num) (by norm_num),
      tsum_geom_succ (by norm_num) (by norm_num),
      tsum_geom_succ (by norm_num) (by norm_num)]
  linarith

/-- Scale-invariant Region B kernel `scalingF t = ∑_{b ≥ 1} (3 / 4^b) √((1 + t^2) / (1 + (3 t / 2^b)^2))`. -/
noncomputable def scalingF (t : ℝ) : ℝ :=
  ∑' n : ℕ, (3 : ℝ) / (4 : ℝ) ^ (n + 1) *
    Real.sqrt ((1 + t ^ 2) / (1 + (3 * t / (2 : ℝ) ^ (n + 1)) ^ 2))

lemma summable_scalingF (t : ℝ) :
    Summable (fun n : ℕ => (3 : ℝ) / (4 : ℝ) ^ (n + 1) *
      Real.sqrt ((1 + t ^ 2) / (1 + (3 * t / (2 : ℝ) ^ (n + 1)) ^ 2))) := by
  have hg : Summable (fun n : ℕ => (3 * Real.sqrt (1 + t ^ 2)) * ((1 / 4 : ℝ) ^ (n + 1))) :=
    (summable_geom_succ (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hg
  rw [show (3 : ℝ) / (4 : ℝ) ^ (n + 1) = 3 * (1 / 4 : ℝ) ^ (n + 1) by rw [one_div, inv_pow, div_eq_mul_inv]]
  have hsq : Real.sqrt ((1 + t ^ 2) / (1 + (3 * t / (2 : ℝ) ^ (n + 1)) ^ 2)) ≤ Real.sqrt (1 + t ^ 2) := by
    refine Real.sqrt_le_sqrt ?_
    exact div_le_self (by positivity) (by nlinarith [sq_nonneg (3 * t / (2 : ℝ) ^ (n + 1))])
  calc 3 * (1 / 4 : ℝ) ^ (n + 1) * Real.sqrt ((1 + t ^ 2) / (1 + (3 * t / (2 : ℝ) ^ (n + 1)) ^ 2))
      ≤ 3 * (1 / 4 : ℝ) ^ (n + 1) * Real.sqrt (1 + t ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 3 * Real.sqrt (1 + t ^ 2) * (1 / 4 : ℝ) ^ (n + 1) := by ring

/-- Exact closed-form Region B bound: `∀ t` with `1/20 ≤ |t| ≤ 101`, `scalingF t ≤ 1 - 1 / 50000`! -/
lemma scalingF_le_regionB {t : ℝ} (hlo : (1 / 20 : ℝ) ≤ |t|) (hhi : |t| ≤ 101) :
    scalingF t ≤ 1 - (1 / 50000 : ℝ) := by
  set u : ℝ := t ^ 2
  have hu_lo : (1 / 400 : ℝ) ≤ u := by
    have : ((1 / 20 : ℝ)) ^ 2 ≤ |t| ^ 2 := sq_le_sq' (by linarith [abs_nonneg t]) hlo
    rw [sq_abs] at this; dsimp only [u]; linarith
  have hu_hi : u ≤ 10201 := by
    have : |t| ^ 2 ≤ (101 : ℝ) ^ 2 := sq_le_sq' (by linarith [abs_nonneg t]) hhi
    rw [sq_abs] at this; dsimp only [u]; linarith
  have hu_pos : 0 < u := by linarith
  have hterm : ∀ n : ℕ,
      (3 : ℝ) / (4 : ℝ) ^ (n + 1) * Real.sqrt ((1 + t ^ 2) / (1 + (3 * t / (2 : ℝ) ^ (n + 1)) ^ 2)) =
      (3 : ℝ) / (4 : ℝ) ^ (n + 1) * Real.sqrt ((1 + u) / (1 + (9 / (4 : ℝ) ^ (n + 1)) * u)) := by
    intro n; congr 2; congr 1
    have h4 : ((2 : ℝ) ^ (n + 1)) ^ 2 = (4 : ℝ) ^ (n + 1) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [div_pow, mul_pow, h4]; dsimp only [u]; ring
  have hF_eq : scalingF t =
      ∑' n : ℕ, (3 : ℝ) / (4 : ℝ) ^ (n + 1) * Real.sqrt ((1 + u) / (1 + (9 / (4 : ℝ) ^ (n + 1)) * u)) := by
    unfold scalingF; exact tsum_congr hterm
  have hsum_u : Summable (fun n : ℕ => (3 : ℝ) / (4 : ℝ) ^ (n + 1) *
      Real.sqrt ((1 + u) / (1 + (9 / (4 : ℝ) ^ (n + 1)) * u))) :=
    (summable_scalingF t).congr hterm
  rw [hF_eq]
  by_cases hle2 : u ≤ 2
  · -- Case 1: `1/400 ≤ u ≤ 2` → closed form `≤ 1 - u / 100 ≤ 1 - 1 / 40000`
    rw [hsum_u.tsum_eq_zero_add]
    have h0 : (3 : ℝ) / (4 : ℝ) ^ 1 * Real.sqrt ((1 + u) / (1 + (9 / (4 : ℝ) ^ 1) * u)) ≤
        3 / 4 - (15 / 176 : ℝ) * u := by
      have hratio : (1 + u) / (1 + (9 / 4 : ℝ) * u) ≤ 1 + (-(5 / 22 : ℝ) * u) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have hsq : Real.sqrt ((1 + u) / (1 + (9 / 4 : ℝ) * u)) ≤ 1 - (5 / 44 : ℝ) * u :=
        (Real.sqrt_le_sqrt hratio).trans (by linarith [sqrt_one_add_le (x := -(5 / 22 : ℝ) * u) (by linarith)])
      norm_num at hsq ⊢; linarith
    have htail_dom : ∀ n : ℕ,
        (3 : ℝ) / (4 : ℝ) ^ (n + 2) * Real.sqrt ((1 + u) / (1 + (9 / (4 : ℝ) ^ (n + 2)) * u)) ≤
        (3 * (1 + u / 2)) * (1 / 4 : ℝ) ^ (n + 2) + (-(27 / 2 : ℝ) * u) * (1 / 16 : ℝ) ^ (n + 2) := by
      intro n
      have h4ge : (16 : ℝ) ≤ (4 : ℝ) ^ (n + 2) := by
        calc (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
          _ ≤ (4 : ℝ) ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hratio : (1 + u) / (1 + (9 / (4 : ℝ) ^ (n + 2)) * u) ≤ 1 + (1 - 9 / (4 : ℝ) ^ (n + 2)) * u := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : 0 ≤ (1 - 9 / (4 : ℝ) ^ (n + 2)) * u := mul_nonneg (by
          rw [sub_nonneg, div_le_one (by positivity)]; linarith) hu_pos.le
        have h2 : 0 ≤ (9 / (4 : ℝ) ^ (n + 2)) * u := by positivity
        nlinarith
      have hsq : Real.sqrt ((1 + u) / (1 + (9 / (4 : ℝ) ^ (n + 2)) * u)) ≤
          1 + ((1 - 9 / (4 : ℝ) ^ (n + 2)) * u) / 2 :=
        (Real.sqrt_le_sqrt hratio).trans (sqrt_one_add_le (by
          have : 0 ≤ (1 - 9 / (4 : ℝ) ^ (n + 2)) * u := mul_nonneg (by
            rw [sub_nonneg, div_le_one (by positivity)]; linarith) hu_pos.le
          linarith))
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (3 : ℝ) / (4 : ℝ) ^ (n + 2))
      have h16 : (16 : ℝ) ^ (n + 2) = ((4 : ℝ) ^ (n + 2)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h4ne : (4 : ℝ) ^ (n + 2) ≠ 0 := by positivity
      have heq : (3 : ℝ) / (4 : ℝ) ^ (n + 2) * (1 + (1 - 9 / (4 : ℝ) ^ (n + 2)) * u / 2) =
          (3 * (1 + u / 2)) * (1 / 4 : ℝ) ^ (n + 2) + (-(27 / 2 : ℝ) * u) * (1 / 16 : ℝ) ^ (n + 2) := by
        simp only [one_div, inv_pow, h16]; field_simp [h4ne]; ring
      linarith
    have hs4 : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ (n + 2)) := by
      have := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left ((1 / 4 : ℝ) ^ 2)
      exact this.congr fun n => by rw [pow_add, mul_comm]
    have hs16 : Summable (fun n : ℕ => (1 / 16 : ℝ) ^ (n + 2)) := by
      have := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 16 : ℝ) < 1)).mul_left ((1 / 16 : ℝ) ^ 2)
      exact this.congr fun n => by rw [pow_add, mul_comm]
    have htail_le := Summable.tsum_le_tsum htail_dom
      ((summable_nat_add_iff 1).mpr hsum_u) ((hs4.mul_left _).add (hs16.mul_left _))
    rw [Summable.tsum_add (hs4.mul_left _) (hs16.mul_left _), tsum_mul_left, tsum_mul_left] at htail_le
    have hsum4 : (∑' n : ℕ, (1 / 4 : ℝ) ^ (n + 2)) = 1 / 12 := by
      have := tsum_geom_from (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num) 1
      have heq : (fun j : ℕ => (1 / 4 : ℝ) ^ (1 + 1 + j)) = fun n => (1 / 4 : ℝ) ^ (n + 2) := by
        ext j; congr 1; omega
      rw [heq] at this; rw [this]; norm_num
    have hsum16 : (∑' n : ℕ, (1 / 16 : ℝ) ^ (n + 2)) = 1 / 240 := by
      have := tsum_geom_from (r := (1 / 16 : ℝ)) (by norm_num) (by norm_num) 1
      have heq : (fun j : ℕ => (1 / 16 : ℝ) ^ (1 + 1 + j)) = fun n => (1 / 16 : ℝ) ^ (n + 2) := by
        ext j; congr 1; omega
      rw [heq] at this; rw [this]; norm_num
    rw [hsum4, hsum16] at htail_le
    linarith
  · -- `u > 2`: peel off first 4 terms `n = 0, 1, 2, 3` (`b = 1, 2, 3, 4`) and tail `n ≥ 4` (`b ≥ 5`)!
    have hu_gt2 : 2 < u := not_le.mp hle2
    have hpeel : (∑' n : ℕ, (3 : ℝ) / (4 : ℝ) ^ (n + 1) * Real.sqrt ((1 + u) / (1 + (9 / (4 : ℝ) ^ (n + 1)) * u))) =
        (3 / 4 : ℝ) * Real.sqrt ((1 + u) / (1 + (9 / 4 : ℝ) * u)) +
        (3 / 16 : ℝ) * Real.sqrt ((1 + u) / (1 + (9 / 16 : ℝ) * u)) +
        (3 / 64 : ℝ) * Real.sqrt ((1 + u) / (1 + (9 / 64 : ℝ) * u)) +
        (3 / 256 : ℝ) * Real.sqrt ((1 + u) / (1 + (9 / 256 : ℝ) * u)) +
        ∑' j : ℕ, (3 : ℝ) / (4 : ℝ) ^ (j + 5) * Real.sqrt ((1 + u) / (1 + (9 / (4 : ℝ) ^ (j + 5)) * u)) := by
      have hs1 := (summable_nat_add_iff 1).mpr hsum_u
      have hs2 := (summable_nat_add_iff 2).mpr hsum_u
      have hs3 := (summable_nat_add_iff 3).mpr hsum_u
      rw [hsum_u.tsum_eq_zero_add, hs1.tsum_eq_zero_add, hs2.tsum_eq_zero_add, hs3.tsum_eq_zero_add]
      norm_num; ring_nf
    rw [hpeel]
    -- Universal tail bound for `b ≥ 5`: `≤ (1/16) * (1 + 1 / (2 u))`
    have htail_u : (∑' j : ℕ, (3 : ℝ) / (4 : ℝ) ^ (j + 5) *
        Real.sqrt ((1 + u) / (1 + (9 / (4 : ℝ) ^ (j + 5)) * u))) ≤
        (1 / 16 : ℝ) * (1 + 1 / (2 * u)) := by
      have hdom : ∀ j : ℕ,
          (3 : ℝ) / (4 : ℝ) ^ (j + 5) * Real.sqrt ((1 + u) / (1 + (9 / (4 : ℝ) ^ (j + 5)) * u)) ≤
          (1 + 1 / (2 * u)) * (1 / 2 : ℝ) ^ (j + 5) := by
        intro j
        have hstep1 : (1 + u) / (1 + (9 / (4 : ℝ) ^ (j + 5)) * u) ≤
            ((4 : ℝ) ^ (j + 5) / 9) * (1 + 1 / u) := by
          rw [div_le_iff₀ (by positivity)]
          have h4pos : (0 : ℝ) < (4 : ℝ) ^ (j + 5) := by positivity
          have heq : (4 : ℝ) ^ (j + 5) / 9 * (1 + 1 / u) * (1 + 9 / (4 : ℝ) ^ (j + 5) * u) =
              (1 + u) + (4 : ℝ) ^ (j + 5) / 9 * (1 + 1 / u) := by
            field_simp [h4pos.ne', hu_pos.ne']; ring
          rw [heq]; linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ (j + 5) / 9 * (1 + 1 / u) by positivity]
        have hsq : Real.sqrt ((1 + u) / (1 + (9 / (4 : ℝ) ^ (j + 5)) * u)) ≤
            ((2 : ℝ) ^ (j + 5) / 3) * (1 + 1 / (2 * u)) := by
          calc Real.sqrt ((1 + u) / (1 + (9 / (4 : ℝ) ^ (j + 5)) * u))
              ≤ Real.sqrt (((4 : ℝ) ^ (j + 5) / 9) * (1 + 1 / u)) := Real.sqrt_le_sqrt hstep1
            _ = Real.sqrt (((2 : ℝ) ^ (j + 5) / 3) ^ 2 * (1 + 1 / u)) := by
                  congr 1; rw [div_pow, show ((2 : ℝ) ^ (j + 5)) ^ 2 = (4 : ℝ) ^ (j + 5) by
                    rw [← pow_mul, mul_comm, pow_mul]; norm_num]; norm_num
            _ = ((2 : ℝ) ^ (j + 5) / 3) * Real.sqrt (1 + 1 / u) := by
                  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
            _ ≤ ((2 : ℝ) ^ (j + 5) / 3) * (1 + 1 / (2 * u)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  have := sqrt_one_add_le (x := 1 / u) (by linarith [div_pos zero_lt_one hu_pos])
                  linarith [show (1 / u) / 2 = 1 / (2 * u) by ring]
        have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (3 : ℝ) / (4 : ℝ) ^ (j + 5))
        have h4eq : (4 : ℝ) ^ (j + 5) = (2 : ℝ) ^ (j + 5) * (2 : ℝ) ^ (j + 5) := by
          rw [← mul_pow]; norm_num
        have h2ne : (2 : ℝ) ^ (j + 5) ≠ 0 := by positivity
        have heq : (3 : ℝ) / (4 : ℝ) ^ (j + 5) * (((2 : ℝ) ^ (j + 5) / 3) * (1 + 1 / (2 * u))) =
            (1 + 1 / (2 * u)) * (1 / 2 : ℝ) ^ (j + 5) := by
          rw [h4eq, show (1 / 2 : ℝ) ^ (j + 5) = ((2 : ℝ) ^ (j + 5))⁻¹ by rw [one_div, inv_pow]]
          field_simp [h2ne]
        linarith
      have hs2 : Summable (fun j : ℕ => (1 + 1 / (2 * u)) * (1 / 2 : ℝ) ^ (j + 5)) := by
        have := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((1 / 2 : ℝ) ^ 5)
        exact (this.congr fun j => by rw [pow_add, mul_comm]).mul_left _
      have hs_tail : Summable (fun j : ℕ => (3 : ℝ) / (4 : ℝ) ^ (j + 5) *
          Real.sqrt ((1 + u) / (1 + (9 / (4 : ℝ) ^ (j + 5)) * u))) := by
        exact ((summable_nat_add_iff 4).mpr hsum_u).congr fun j => by congr 2
      calc _ ≤ ∑' j : ℕ, (1 + 1 / (2 * u)) * (1 / 2 : ℝ) ^ (j + 5) :=
            Summable.tsum_le_tsum hdom hs_tail hs2
        _ = (1 + 1 / (2 * u)) * ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 5) := tsum_mul_left
        _ = (1 / 16 : ℝ) * (1 + 1 / (2 * u)) := by
            have := tsum_geom_from (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 4
            have heq : (fun j : ℕ => (1 / 2 : ℝ) ^ (4 + 1 + j)) = fun j => (1 / 2 : ℝ) ^ (j + 5) := by
              ext j; congr 1; omega
            rw [heq] at this; rw [this]; norm_num; ring
    by_cases hle6 : u ≤ 6
    · -- Case 2: `2 < u ≤ 6` (`b=1` decreasing, `b=2,3,4` increasing)
      have hb1 : (3 / 4 : ℝ) * Real.sqrt ((1 + u) / (1 + (9 / 4 : ℝ) * u)) ≤ 56 / 100 := by
        have h1 : (1 + u) / (1 + (9 / 4 : ℝ) * u) ≤ (1 + 2) / (1 + (9 / 4 : ℝ) * 2) := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
        have h2 : Real.sqrt ((1 + 2) / (1 + (9 / 4 : ℝ) * 2)) ≤ 56 / 75 := by
          rw [Real.sqrt_le_iff]; constructor <;> norm_num
        linarith [Real.sqrt_le_sqrt h1]
      have hb2 : (3 / 16 : ℝ) * Real.sqrt ((1 + u) / (1 + (9 / 16 : ℝ) * u)) ≤ 24 / 100 := by
        have h1 : (1 + u) / (1 + (9 / 16 : ℝ) * u) ≤ (1 + 6) / (1 + (9 / 16 : ℝ) * 6) := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
        have h2 : Real.sqrt ((1 + 6) / (1 + (9 / 16 : ℝ) * 6)) ≤ 24 / 100 * (16 / 3) := by
          rw [Real.sqrt_le_iff]; constructor <;> norm_num
        linarith [Real.sqrt_le_sqrt h1]
      have hb3 : (3 / 64 : ℝ) * Real.sqrt ((1 + u) / (1 + (9 / 64 : ℝ) * u)) ≤ 92 / 1000 := by
        have h1 : (1 + u) / (1 + (9 / 64 : ℝ) * u) ≤ (1 + 6) / (1 + (9 / 64 : ℝ) * 6) := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
        have h2 : Real.sqrt ((1 + 6) / (1 + (9 / 64 : ℝ) * 6)) ≤ 92 / 1000 * (64 / 3) := by
          rw [Real.sqrt_le_iff]; constructor <;> norm_num
        linarith [Real.sqrt_le_sqrt h1]
      have hb4 : (3 / 256 : ℝ) * Real.sqrt ((1 + u) / (1 + (9 / 256 : ℝ) * u)) ≤ 29 / 1000 := by
        have h1 : (1 + u) / (1 + (9 / 256 : ℝ) * u) ≤ (1 + 6) / (1 + (9 / 256 : ℝ) * 6) := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
        have h2 : Real.sqrt ((1 + 6) / (1 + (9 / 256 : ℝ) * 6)) ≤ 29 / 1000 * (256 / 3) := by
          rw [Real.sqrt_le_iff]; constructor <;> norm_num
        linarith [Real.sqrt_le_sqrt h1]
      have htu : (1 / 16 : ℝ) * (1 + 1 / (2 * u)) ≤ 5 / 64 := by
        have : 1 / (2 * u) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      linarith
    · by_cases hle16 : u ≤ 16
      · -- Case 3: `6 < u ≤ 16`
        have hu_gt6 : 6 < u := not_le.mp hle6
        have hb1 : (3 / 4 : ℝ) * Real.sqrt ((1 + u) / (1 + (9 / 4 : ℝ) * u)) ≤ 53 / 100 := by
          have h1 : (1 + u) / (1 + (9 / 4 : ℝ) * u) ≤ (1 + 6) / (1 + (9 / 4 : ℝ) * 6) := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
          have h2 : Real.sqrt ((1 + 6) / (1 + (9 / 4 : ℝ) * 6)) ≤ 53 / 75 := by
            rw [Real.sqrt_le_iff]; constructor <;> norm_num
          linarith [Real.sqrt_le_sqrt h1]
        have hb2 : (3 / 16 : ℝ) * Real.sqrt ((1 + u) / (1 + (9 / 16 : ℝ) * u)) ≤ 25 / 100 := by
          have h1 : (1 + u) / (1 + (9 / 16 : ℝ) * u) ≤ (1 + 16) / (1 + (9 / 16 : ℝ) * 16) := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
          have h2 : Real.sqrt ((1 + 16) / (1 + (9 / 16 : ℝ) * 16)) ≤ 25 / 100 * (16 / 3) := by
            rw [Real.sqrt_le_iff]; constructor <;> norm_num
          linarith [Real.sqrt_le_sqrt h1]
        have hb3 : (3 / 64 : ℝ) * Real.sqrt ((1 + u) / (1 + (9 / 64 : ℝ) * u)) ≤ 11 / 100 := by
          have h1 : (1 + u) / (1 + (9 / 64 : ℝ) * u) ≤ (1 + 16) / (1 + (9 / 64 : ℝ) * 16) := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
          have h2 : Real.sqrt ((1 + 16) / (1 + (9 / 64 : ℝ) * 16)) ≤ 11 / 100 * (64 / 3) := by
            rw [Real.sqrt_le_iff]; constructor <;> norm_num
          linarith [Real.sqrt_le_sqrt h1]
        have hb4 : (3 / 256 : ℝ) * Real.sqrt ((1 + u) / (1 + (9 / 256 : ℝ) * u)) ≤ 4 / 100 := by
          have h1 : (1 + u) / (1 + (9 / 256 : ℝ) * u) ≤ (1 + 16) / (1 + (9 / 256 : ℝ) * 16) := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
          have h2 : Real.sqrt ((1 + 16) / (1 + (9 / 256 : ℝ) * 16)) ≤ 4 / 100 * (256 / 3) := by
            rw [Real.sqrt_le_iff]; constructor <;> norm_num
          linarith [Real.sqrt_le_sqrt h1]
        have htu : (1 / 16 : ℝ) * (1 + 1 / (2 * u)) ≤ 69 / 1000 := by
          have : 1 / (2 * u) ≤ 1 / 12 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          linarith
        linarith
      · -- Case 4: `16 < u ≤ 10201` (`w := 1/u < 1/16`) → closed form `≤ 1 - w / 4 ≤ 1 - 1 / 50000`!
        have hu_gt16 : 16 < u := not_le.mp hle16
        set w : ℝ := 1 / u
        have hw_pos : 0 < w := by positivity
        have hw_le : w ≤ 1 / 16 := by dsimp only [w]; rw [div_le_div_iff₀ hu_pos (by norm_num)]; linarith
        have hw_lo : (1 / 10201 : ℝ) ≤ w := by
          dsimp only [w]; rw [div_le_div_iff₀ (by norm_num) hu_pos]; linarith
        have hrewrite : ∀ (b : ℕ) (c : ℝ), 0 < c →
            (1 + u) / (1 + (9 / c ^ 2) * u) = (c / 3) ^ 2 * ((1 + w) / (1 + (c ^ 2 / 9) * w)) := by
          intro b c hc; dsimp only [w]; field_simp [hu_pos.ne', hc.ne']; ring
        have hb1 : (3 / 4 : ℝ) * Real.sqrt ((1 + u) / (1 + (9 / 4 : ℝ) * u)) ≤
            1 / 2 + (5 / 36 : ℝ) * w := by
          have hr : (1 + u) / (1 + (9 / 4 : ℝ) * u) = (2 / 3 : ℝ) ^ 2 * ((1 + w) / (1 + (4 / 9 : ℝ) * w)) := by
            dsimp only [w]; field_simp [hu_pos.ne']; ring
          rw [hr, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
          have h1 : (1 + w) / (1 + (4 / 9 : ℝ) * w) ≤ 1 + (5 / 9 : ℝ) * w := by
            rw [div_le_iff₀ (by positivity)]; nlinarith
          have h2 := (Real.sqrt_le_sqrt h1).trans (sqrt_one_add_le (by linarith))
          linarith
        have hb2 : (3 / 16 : ℝ) * Real.sqrt ((1 + u) / (1 + (9 / 16 : ℝ) * u)) ≤
            1 / 4 - (7 / 80 : ℝ) * w := by
          have hr : (1 + u) / (1 + (9 / 16 : ℝ) * u) = (4 / 3 : ℝ) ^ 2 * ((1 + w) / (1 + (16 / 9 : ℝ) * w)) := by
            dsimp only [w]; field_simp [hu_pos.ne']; ring
          rw [hr, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
          have h1 : (1 + w) / (1 + (16 / 9 : ℝ) * w) ≤ 1 + (-(7 / 10 : ℝ) * w) := by
            rw [div_le_iff₀ (by positivity)]; nlinarith
          have h2 := (Real.sqrt_le_sqrt h1).trans (sqrt_one_add_le (by linarith))
          linarith
        have hb3 : (3 / 64 : ℝ) * Real.sqrt ((1 + u) / (1 + (9 / 64 : ℝ) * u)) ≤
            1 / 8 - (55 / 208 : ℝ) * w := by
          have hr : (1 + u) / (1 + (9 / 64 : ℝ) * u) = (8 / 3 : ℝ) ^ 2 * ((1 + w) / (1 + (64 / 9 : ℝ) * w)) := by
            dsimp only [w]; field_simp [hu_pos.ne']; ring
          rw [hr, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
          have h1 : (1 + w) / (1 + (64 / 9 : ℝ) * w) ≤ 1 + (-(55 / 13 : ℝ) * w) := by
            rw [div_le_iff₀ (by positivity)]; nlinarith
          have h2 := (Real.sqrt_le_sqrt h1).trans (sqrt_one_add_le (by linarith))
          linarith
        have hb4 : (3 / 256 : ℝ) * Real.sqrt ((1 + u) / (1 + (9 / 256 : ℝ) * u)) ≤
            1 / 16 - (247 / 800 : ℝ) * w := by
          have hr : (1 + u) / (1 + (9 / 256 : ℝ) * u) = (16 / 3 : ℝ) ^ 2 * ((1 + w) / (1 + (256 / 9 : ℝ) * w)) := by
            dsimp only [w]; field_simp [hu_pos.ne']; ring
          rw [hr, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
          have h1 : (1 + w) / (1 + (256 / 9 : ℝ) * w) ≤ 1 + (-(247 / 25 : ℝ) * w) := by
            rw [div_le_iff₀ (by positivity)]; nlinarith
          have h2 := (Real.sqrt_le_sqrt h1).trans (sqrt_one_add_le (by linarith))
          linarith
        have htu : (1 / 16 : ℝ) * (1 + 1 / (2 * u)) = 1 / 16 + (1 / 32 : ℝ) * w := by
          dsimp only [w]; ring
        linarith

/-- Helper: convert `((A / B) ^ (γ / 2))` to `2^{2 δ b} * √(A / B)` when `A ≤ 4 * 4^b * B`. -/
lemma rpow_gammaTilt_half_le {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {b : ℕ} (hb : 1 ≤ b)
    (hratio : A ≤ 4 * (4 : ℝ) ^ b * B) :
    (A / B) ^ (gammaTilt / 2) ≤ ((2 : ℝ) ^ (2 * deltaTilt)) ^ b * Real.sqrt (A / B) := by
  rw [gammaTilt_eq]
  rw [show (1 + deltaTilt) / 2 = 1 / 2 + deltaTilt / 2 by ring,
      Real.rpow_add (div_pos hA hB), ← Real.sqrt_eq_rpow, mul_comm (Real.sqrt _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have h1 : A / B ≤ (4 : ℝ) ^ (2 * b) := by
    rw [div_le_iff₀ hB]
    have h4le : (4 : ℝ) ≤ (4 : ℝ) ^ b := by
      calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
        _ ≤ (4 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) hb
    have h4mul : (4 : ℝ) * (4 : ℝ) ^ b ≤ (4 : ℝ) ^ (2 * b) := by
      rw [two_mul, pow_add]; exact mul_le_mul_of_nonneg_right h4le (by positivity)
    exact hratio.trans (mul_le_mul_of_nonneg_right h4mul hB.le)
  calc (A / B) ^ (deltaTilt / 2)
      ≤ ((4 : ℝ) ^ (2 * b)) ^ (deltaTilt / 2) :=
          Real.rpow_le_rpow (div_pos hA hB).le h1 (by linarith [deltaTilt_pos])
    _ = ((2 : ℝ) ^ (2 * deltaTilt)) ^ b := by
          have h42 : (4 : ℝ) ^ (2 * b) = (2 : ℝ) ^ (4 * b) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; omega
          rw [h42, ← Real.rpow_natCast (2 : ℝ) (4 * b), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((2 : ℝ) ^ (2 * deltaTilt)) b, ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring

/-- Helper: given `X ≥ 2`, find `J ≥ 1` with `2^J ≤ X < 2^(J+1)`. -/
lemma exists_pow_two_bracket {X : ℝ} (hX : 2 ≤ X) :
    ∃ J : ℕ, 1 ≤ J ∧ (2 : ℝ) ^ J ≤ X ∧ X < (2 : ℝ) ^ (J + 1) := by
  set n : ℕ := Nat.floor X
  have hn_ge2 : 2 ≤ n := by
    have : (2 : ℕ) ≤ Nat.floor X := Nat.le_floor (by exact_mod_cast hX)
    exact this
  set J : ℕ := Nat.log 2 n
  have hJ1 : 1 ≤ J := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn_ge2)
  have hlo_nat : 2 ^ J ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hhi_nat : n < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hlo : (2 : ℝ) ^ J ≤ X :=
    (show (2 : ℝ) ^ J ≤ (n : ℝ) by exact_mod_cast hlo_nat).trans (Nat.floor_le (by linarith))
  have hhi : X < (2 : ℝ) ^ (J + 1) := by
    have h1 : X < (n : ℝ) + 1 := Nat.lt_floor_add_one X
    have h2 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (J + 1) := by exact_mod_cast (show n + 1 ≤ 2 ^ (J + 1) by omega)
    linarith
  exact ⟨J, hJ1, hlo, hhi⟩

/-- Helper: for `J ≤ 130`, `(4 / ReffTilt) ^ (J + 1) ≥ 1 / 2`. -/
lemma four_div_Reff_pow_ge_half {J : ℕ} (hJ : J ≤ 130) :
    (1 / 2 : ℝ) ≤ (4 / ReffTilt) ^ (J + 1) := by
  have hth : 0 < thetaTilt := thetaTilt_pos
  have hR_le : ReffTilt ≤ 4 * (1 + 2 * thetaTilt) := ReffTilt_le
  have hbase : (1 + 2 * thetaTilt)⁻¹ ≤ 4 / ReffTilt := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith [ReffTilt_gt_four])]
    linarith
  have hpow : ((1 + 2 * thetaTilt)⁻¹) ^ (J + 1) ≤ (4 / ReffTilt) ^ (J + 1) :=
    pow_le_pow_left₀ (by positivity) hbase (J + 1)
  have h1 : (1 + 2 * thetaTilt) ^ (J + 1) ≤ 2 := by
    calc (1 + 2 * thetaTilt) ^ (J + 1)
        ≤ (1 + 2 * thetaTilt) ^ 131 := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ Real.exp (2 * thetaTilt) ^ 131 :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (2 * thetaTilt)]) 131
      _ = Real.exp ((131 : ℝ) * (2 * thetaTilt)) := by rw [← Real.exp_nat_mul]; congr 1
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by rw [thetaTilt_eq]; norm_num)
      _ ≤ 2 := by linarith [exp_le_one_add_add_sq (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]
  calc (1 / 2 : ℝ) ≤ ((1 + 2 * thetaTilt) ^ (J + 1))⁻¹ := by
        rw [one_div]; exact inv_anti₀ (by positivity) h1
    _ = ((1 + 2 * thetaTilt)⁻¹) ^ (J + 1) := by rw [inv_pow]
    _ ≤ (4 / ReffTilt) ^ (J + 1) := hpow

/-- **Piece 3 Elimination Lemma (Zero-Bin Exact Analytic Proof):**
    For ALL `w ∈ ℝ`, `∑_{j ≥ 1} RTilt^{-j} * phiTilt c0Tilt gammaTilt (-w / 2^j) ≤ phiTilt c0Tilt gammaTilt w`!
    This collapses Piece 3 directly into the missing `b₁ = k` term for EVERY `(s', b')` with NO `k`-casework! -/
lemma piece3_le_missing_term (w : ℝ) :
    (∑' j : ℕ, (RTilt ^ (j + 1))⁻¹ * phiTilt c0Tilt gammaTilt (-w / (2 : ℝ) ^ (j + 1))) ≤
      phiTilt c0Tilt gammaTilt w := by
  have hR_pos : 0 < RTilt := by linarith [RTilt_eq, Real.exp_pos ((1 + kappaTilt) * thetaTilt)]
  have hReff_gt4 : 4 < ReffTilt := ReffTilt_gt_four
  have hReff_pos : 0 < ReffTilt := by linarith
  have hphi_pos : 0 < phiTilt c0Tilt gammaTilt w := phiTilt_pos c0Tilt_pos gammaTilt w
  have hc0_eq : c0Tilt = (10 : ℝ) ^ 9 := c0Tilt_eq
  -- Divide by `phiTilt c0Tilt gammaTilt w > 0`!
  rw [← div_le_one hphi_pos, ← tsum_div_const]
  -- Reduce `gammaTilt = 1 + deltaTilt` to `ReffTilt` + `Real.sqrt`!
  have hterm_red : ∀ j : ℕ,
      (RTilt ^ (j + 1))⁻¹ * phiTilt c0Tilt gammaTilt (-w / (2 : ℝ) ^ (j + 1)) / phiTilt c0Tilt gammaTilt w ≤
      (ReffTilt ^ (j + 1))⁻¹ * Real.sqrt ((c0Tilt ^ 2 + (w - 1) ^ 2) / (c0Tilt ^ 2 + (w / (2 : ℝ) ^ (j + 1) + 1) ^ 2)) := by
    intro j
    have hA : 0 < c0Tilt ^ 2 + (w - 1) ^ 2 := by positivity
    have hB : 0 < c0Tilt ^ 2 + (w / (2 : ℝ) ^ (j + 1) + 1) ^ 2 := by positivity
    have hphi_ratio : phiTilt c0Tilt gammaTilt (-w / (2 : ℝ) ^ (j + 1)) / phiTilt c0Tilt gammaTilt w =
        ((c0Tilt ^ 2 + (w - 1) ^ 2) / (c0Tilt ^ 2 + (w / (2 : ℝ) ^ (j + 1) + 1) ^ 2)) ^ (gammaTilt / 2) := by
      unfold phiTilt
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hA.le, inv_div_inv,
          ← Real.div_rpow hA.le (by positivity)]
      congr 2; ring
    have hbound : c0Tilt ^ 2 + (w - 1) ^ 2 ≤ 4 * (4 : ℝ) ^ (j + 1) * (c0Tilt ^ 2 + (w / (2 : ℝ) ^ (j + 1) + 1) ^ 2) := by
      set D : ℝ := (2 : ℝ) ^ (j + 1)
      have hD_ge2 : 2 ≤ D := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hD2 : D ^ 2 = (4 : ℝ) ^ (j + 1) := by
        dsimp only [D]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hident : w - 1 = D * (w / D + 1) - (D + 1) := by
        have hDne : D ≠ 0 := by linarith
        field_simp [hDne]; ring
      have hsq : (w - 1) ^ 2 ≤ 2 * D ^ 2 * (w / D + 1) ^ 2 + 2 * (D + 1) ^ 2 := by
        rw [hident]; nlinarith [sq_nonneg (D * (w / D + 1) + (D + 1))]
      have hD1 : 2 * (D + 1) ^ 2 ≤ 5 * D ^ 2 := by nlinarith
      rw [← hD2]
      nlinarith [sq_nonneg (w / D + 1), show (4 : ℝ) ≤ c0Tilt ^ 2 by rw [hc0_eq]; norm_num]
    have hrpow := rpow_gammaTilt_half_le hA hB (Nat.succ_pos j) hbound
    rw [mul_div_assoc, hphi_ratio]
    calc (RTilt ^ (j + 1))⁻¹ * ((c0Tilt ^ 2 + (w - 1) ^ 2) / (c0Tilt ^ 2 + (w / (2 : ℝ) ^ (j + 1) + 1) ^ 2)) ^ (gammaTilt / 2)
        ≤ (RTilt ^ (j + 1))⁻¹ * (((2 : ℝ) ^ (2 * deltaTilt)) ^ (j + 1) *
            Real.sqrt ((c0Tilt ^ 2 + (w - 1) ^ 2) / (c0Tilt ^ 2 + (w / (2 : ℝ) ^ (j + 1) + 1) ^ 2))) :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = (ReffTilt ^ (j + 1))⁻¹ * Real.sqrt ((c0Tilt ^ 2 + (w - 1) ^ 2) / (c0Tilt ^ 2 + (w / (2 : ℝ) ^ (j + 1) + 1) ^ 2)) := by
          rw [ReffTilt_eq, div_pow, inv_div, div_eq_mul_inv]; ring
  have hs_orig : Summable (fun j : ℕ =>
      (RTilt ^ (j + 1))⁻¹ * phiTilt c0Tilt gammaTilt (-w / (2 : ℝ) ^ (j + 1)) / phiTilt c0Tilt gammaTilt w) := by
    have hRgt1 : 1 < RTilt := RTilt_gt_one
    have hg : Summable (fun j : ℕ => (c0Tilt ^ (-gammaTilt) / phiTilt c0Tilt gammaTilt w) * (RTilt⁻¹) ^ (j + 1)) := by
      have := (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hRgt1)).mul_left RTilt⁻¹
      exact (this.congr fun j => by rw [pow_succ']).mul_left _
    refine Summable.of_nonneg_of_le (fun j => div_nonneg (mul_nonneg (by positivity) (phiTilt_pos c0Tilt_pos _ _).le) hphi_pos.le) (fun j => ?_) hg
    rw [inv_pow]
    have hphi_ub : phiTilt c0Tilt gammaTilt (-w / (2 : ℝ) ^ (j + 1)) ≤ c0Tilt ^ (-gammaTilt) := by
      unfold phiTilt
      rw [Real.rpow_neg (by positivity), Real.rpow_neg c0Tilt_pos.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos c0Tilt_pos gammaTilt) ?_
      calc c0Tilt ^ gammaTilt = (c0Tilt ^ 2) ^ (gammaTilt / 2) := by
            rw [← Real.rpow_natCast c0Tilt 2, ← Real.rpow_mul c0Tilt_pos.le]; congr 1; ring
        _ ≤ (c0Tilt ^ 2 + (-w / (2 : ℝ) ^ (j + 1) - 1) ^ 2) ^ (gammaTilt / 2) :=
            Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg (-w / (2 : ℝ) ^ (j + 1) - 1)]) (by linarith [gammaTilt_gt_one])
    calc (RTilt ^ (j + 1))⁻¹ * phiTilt c0Tilt gammaTilt (-w / (2 : ℝ) ^ (j + 1)) / phiTilt c0Tilt gammaTilt w
        ≤ (RTilt ^ (j + 1))⁻¹ * c0Tilt ^ (-gammaTilt) / phiTilt c0Tilt gammaTilt w :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hphi_ub (by positivity)) hphi_pos.le
      _ = (c0Tilt ^ (-gammaTilt) / phiTilt c0Tilt gammaTilt w) * (RTilt ^ (j + 1))⁻¹ := by ring
  have hs_sqrt : Summable (fun j : ℕ =>
      (ReffTilt ^ (j + 1))⁻¹ * Real.sqrt ((c0Tilt ^ 2 + (w - 1) ^ 2) / (c0Tilt ^ 2 + (w / (2 : ℝ) ^ (j + 1) + 1) ^ 2))) := by
    have hg : Summable (fun j : ℕ => (Real.sqrt (c0Tilt ^ 2 + (w - 1) ^ 2) / c0Tilt) * (ReffTilt⁻¹) ^ (j + 1)) := by
      have := (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith : 1 < ReffTilt))).mul_left ReffTilt⁻¹
      exact (this.congr fun j => by rw [pow_succ']).mul_left _
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hg
    rw [inv_pow]
    have hsq : Real.sqrt ((c0Tilt ^ 2 + (w - 1) ^ 2) / (c0Tilt ^ 2 + (w / (2 : ℝ) ^ (j + 1) + 1) ^ 2)) ≤
        Real.sqrt (c0Tilt ^ 2 + (w - 1) ^ 2) / c0Tilt := by
      rw [Real.sqrt_div (by positivity)]
      refine div_le_div_of_nonneg_left (Real.sqrt_nonneg _) c0Tilt_pos ?_
      calc c0Tilt = Real.sqrt (c0Tilt ^ 2) := (Real.sqrt_sq c0Tilt_pos.le).symm
        _ ≤ Real.sqrt (c0Tilt ^ 2 + (w / (2 : ℝ) ^ (j + 1) + 1) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (w / (2 : ℝ) ^ (j + 1) + 1)])
    calc (ReffTilt ^ (j + 1))⁻¹ * Real.sqrt ((c0Tilt ^ 2 + (w - 1) ^ 2) / (c0Tilt ^ 2 + (w / (2 : ℝ) ^ (j + 1) + 1) ^ 2))
        ≤ (ReffTilt ^ (j + 1))⁻¹ * (Real.sqrt (c0Tilt ^ 2 + (w - 1) ^ 2) / c0Tilt) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by ring
  refine (Summable.tsum_le_tsum hterm_red hs_orig hs_sqrt).trans ?_
  -- Split into `w ≥ -c0Tilt^2 / 2` vs `w < -c0Tilt^2 / 2`!
  by_cases hw : -(c0Tilt ^ 2 / 2) ≤ w
  · -- Case 1: `w ≥ -c0^2 / 2` ⇒ `c0^2 + (w-1)^2 ≤ 4^(j+1) (c0^2 + (w/2^(j+1) + 1)^2)` for ALL `j ≥ 0`!
    have hdom : ∀ j : ℕ,
        (ReffTilt ^ (j + 1))⁻¹ * Real.sqrt ((c0Tilt ^ 2 + (w - 1) ^ 2) / (c0Tilt ^ 2 + (w / (2 : ℝ) ^ (j + 1) + 1) ^ 2)) ≤
        (2 / ReffTilt) ^ (j + 1) := by
      intro j
      set D : ℝ := (2 : ℝ) ^ (j + 1)
      have hD_ge2 : 2 ≤ D := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hdiff : c0Tilt ^ 2 + (w - 1) ^ 2 ≤ D ^ 2 * (c0Tilt ^ 2 + (w / D + 1) ^ 2) := by
        have hDne : D ≠ 0 := by linarith
        have heq : D ^ 2 * (c0Tilt ^ 2 + (w / D + 1) ^ 2) - (c0Tilt ^ 2 + (w - 1) ^ 2) =
            (D ^ 2 - 1) * (c0Tilt ^ 2 + 1) + (2 * D + 2) * w := by field_simp [hDne]; ring
        have hpos_d : 0 ≤ (D ^ 2 - 1) * (c0Tilt ^ 2 + 1) + (2 * D + 2) * w := by
          have h1 : (D ^ 2 - 1) * (c0Tilt ^ 2 + 1) + (2 * D + 2) * (-(c0Tilt ^ 2 / 2)) =
              (D + 1) * ((D - 2) * c0Tilt ^ 2 + (D - 1)) := by ring
          have h2 : 0 ≤ (D + 1) * ((D - 2) * c0Tilt ^ 2 + (D - 1)) :=
            mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (sq_nonneg c0Tilt)) (by linarith))
          nlinarith
        linarith
      have hsq : Real.sqrt ((c0Tilt ^ 2 + (w - 1) ^ 2) / (c0Tilt ^ 2 + (w / D + 1) ^ 2)) ≤ D := by
        rw [Real.sqrt_le_iff]
        exact ⟨by linarith, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
      calc (ReffTilt ^ (j + 1))⁻¹ * Real.sqrt ((c0Tilt ^ 2 + (w - 1) ^ 2) / (c0Tilt ^ 2 + (w / D + 1) ^ 2))
          ≤ (ReffTilt ^ (j + 1))⁻¹ * D := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (2 / ReffTilt) ^ (j + 1) := by rw [div_pow, div_eq_mul_inv, mul_comm]
    have h2R : Summable (fun j : ℕ => (2 / ReffTilt) ^ (j + 1)) := by
      have hlt : 2 / ReffTilt < 1 := (div_lt_one hReff_pos).mpr (by linarith)
      simpa [pow_succ'] using (summable_geometric_of_lt_one (by positivity) hlt).mul_left (2 / ReffTilt)
    calc _ ≤ ∑' j : ℕ, (2 / ReffTilt) ^ (j + 1) := Summable.tsum_le_tsum hdom hs_sqrt h2R
      _ = (2 / ReffTilt) / (1 - 2 / ReffTilt) := tsum_geom_succ (by positivity) ((div_lt_one hReff_pos).mpr (by linarith))
      _ = 2 / (ReffTilt - 2) := by field_simp [hReff_pos.ne', (show ReffTilt - 2 ≠ 0 by linarith)]
      _ ≤ 1 := by linarith [two_div_Reff_sub_two_le, thetaTilt_pos]
  · -- Case 2: `W := -w > c0Tilt^2 / 2`!
    set W : ℝ := -w
    have hW_gt : c0Tilt ^ 2 / 2 < W := by dsimp only [W]; linarith
    have hW_pos : 0 < W := by linarith [sq_pos_of_pos c0Tilt_pos]
    have hnum_le : Real.sqrt (c0Tilt ^ 2 + (w - 1) ^ 2) ≤ W + 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      have : (w - 1) ^ 2 = (W + 1) ^ 2 := by dsimp only [W]; ring
      rw [this]; nlinarith
    have h2Wc : 2 ≤ 2 * W / c0Tilt := by
      rw [le_div_iff₀ c0Tilt_pos]; rw [hc0_eq] at hW_gt ⊢; nlinarith
    obtain ⟨J, hJ1, hJ_lo, hJ_hi⟩ := exists_pow_two_bracket h2Wc
    -- Split `tsum` at `J`: `∑_{j < J}` + `∑_{k ≥ 0} term(J + k)`!
    rw [← hs_sqrt.sum_add_tsum_nat_add J]
    -- Bound finite prefix `j < J`:
    have hpref : (∑ j ∈ Finset.range J,
        (ReffTilt ^ (j + 1))⁻¹ * Real.sqrt ((c0Tilt ^ 2 + (w - 1) ^ 2) / (c0Tilt ^ 2 + (w / (2 : ℝ) ^ (j + 1) + 1) ^ 2))) ≤
        (∑ j ∈ Finset.range J, (2 / ReffTilt) ^ (j + 1)) +
        (6 / W) * (∑ j ∈ Finset.range J, (4 / ReffTilt) ^ (j + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_lt : j < J := Finset.mem_range.mp hj
      set D : ℝ := (2 : ℝ) ^ (j + 1)
      have hD_pos : 0 < D := by positivity
      have hD_le : D ≤ 2 * W / c0Tilt := by
        calc D = (2 : ℝ) ^ (j + 1) := rfl
          _ ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ 2 * W / c0Tilt := hJ_lo
      have hD_le_half : D ≤ W / 2 := by
        have h1 : 2 * W / c0Tilt ≤ W / 2 := by
          rw [div_le_div_iff₀ c0Tilt_pos (by norm_num)]; rw [hc0_eq]; linarith
        exact hD_le.trans h1
      have hW_sub_D : W / 2 ≤ W - D := by linarith
      have hden_ge : (W - D) / D ≤ Real.sqrt (c0Tilt ^ 2 + (w / D + 1) ^ 2) := by
        have hnn : 0 ≤ (W - D) / D := div_nonneg (by linarith) hD_pos.le
        rw [Real.le_sqrt hnn (by positivity)]
        have heq : (w / D + 1) ^ 2 = ((W - D) / D) ^ 2 := by
          dsimp only [W]; field_simp [hD_pos.ne']; ring
        rw [heq]; nlinarith [sq_nonneg c0Tilt]
      have hsq : Real.sqrt ((c0Tilt ^ 2 + (w - 1) ^ 2) / (c0Tilt ^ 2 + (w / D + 1) ^ 2)) ≤
          D + 6 * D ^ 2 / W := by
        rw [Real.sqrt_div (by positivity)]
        calc Real.sqrt (c0Tilt ^ 2 + (w - 1) ^ 2) / Real.sqrt (c0Tilt ^ 2 + (w / D + 1) ^ 2)
            ≤ (W + 2) / ((W - D) / D) :=
              div_le_div₀ (by linarith) hnum_le (div_pos (by linarith) hD_pos) hden_ge
          _ = D + D * (D + 2) / (W - D) := by
              field_simp [hD_pos.ne', (show W - D ≠ 0 by linarith)]; ring
          _ ≤ D + D * (D + 2) / (W / 2) := by
              gcongr
          _ ≤ D + 6 * D ^ 2 / W := by
              have hD_ge2 : 2 ≤ D := by
                calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
                  _ ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
              have hD_quad : D * (D + 2) ≤ 3 * D ^ 2 := by nlinarith
              rw [add_le_add_iff_left, div_le_div_iff₀ (by linarith) hW_pos]; nlinarith
      have hD2 : D ^ 2 = (4 : ℝ) ^ (j + 1) := by dsimp only [D]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc (ReffTilt ^ (j + 1))⁻¹ * Real.sqrt ((c0Tilt ^ 2 + (w - 1) ^ 2) / (c0Tilt ^ 2 + (w / D + 1) ^ 2))
          ≤ (ReffTilt ^ (j + 1))⁻¹ * (D + 6 * D ^ 2 / W) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (2 / ReffTilt) ^ (j + 1) + (6 / W) * (4 / ReffTilt) ^ (j + 1) := by
            rw [div_pow, div_pow, ← hD2]; field_simp [hReff_pos.ne', hW_pos.ne']; dsimp only [D]; ring
    -- Bound tail `k ≥ 0` (`j = J + k`):
    have htail : (∑' k : ℕ,
        (ReffTilt ^ (J + k + 1))⁻¹ *
          Real.sqrt ((c0Tilt ^ 2 + (w - 1) ^ 2) / (c0Tilt ^ 2 + (w / (2 : ℝ) ^ (J + k + 1) + 1) ^ 2))) ≤
        (4 / 3 : ℝ) * (2 / ReffTilt) ^ (J + 1) := by
      have hdom : ∀ k : ℕ,
          (ReffTilt ^ (J + k + 1))⁻¹ *
            Real.sqrt ((c0Tilt ^ 2 + (w - 1) ^ 2) / (c0Tilt ^ 2 + (w / (2 : ℝ) ^ (J + k + 1) + 1) ^ 2)) ≤
          ((2 : ℝ) ^ (J + 1)) * (ReffTilt⁻¹) ^ (J + 1 + k) := by
        intro k
        have hsq : Real.sqrt ((c0Tilt ^ 2 + (w - 1) ^ 2) / (c0Tilt ^ 2 + (w / (2 : ℝ) ^ (J + k + 1) + 1) ^ 2)) ≤
            (2 : ℝ) ^ (J + 1) := by
          rw [Real.sqrt_div (by positivity)]
          have hden : c0Tilt ≤ Real.sqrt (c0Tilt ^ 2 + (w / (2 : ℝ) ^ (J + k + 1) + 1) ^ 2) := by
            calc c0Tilt = Real.sqrt (c0Tilt ^ 2) := (Real.sqrt_sq c0Tilt_pos.le).symm
              _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (w / (2 : ℝ) ^ (J + k + 1) + 1)])
          have hnum2 : W + 2 ≤ 2 * W := by rw [hc0_eq] at hW_gt; linarith
          calc Real.sqrt (c0Tilt ^ 2 + (w - 1) ^ 2) / Real.sqrt (c0Tilt ^ 2 + (w / (2 : ℝ) ^ (J + k + 1) + 1) ^ 2)
              ≤ (W + 2) / c0Tilt := div_le_div₀ (by linarith) hnum_le c0Tilt_pos hden
            _ ≤ 2 * W / c0Tilt := div_le_div_of_nonneg_right hnum2 c0Tilt_pos.le
            _ ≤ (2 : ℝ) ^ (J + 1) := hJ_hi.le
        rw [inv_pow, show J + 1 + k = J + k + 1 by omega, mul_comm]
        exact mul_le_mul_of_nonneg_right hsq (by positivity)
      have hs_rhs : Summable (fun k : ℕ => (2 : ℝ) ^ (J + 1) * (ReffTilt⁻¹) ^ (J + 1 + k)) := by
        have h1 := (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith : 1 < ReffTilt))).mul_left ((ReffTilt⁻¹) ^ (J + 1))
        exact (h1.congr fun k => (pow_add _ _ _).symm).mul_left _
      have hs_lhs : Summable (fun k : ℕ =>
          (ReffTilt ^ (J + k + 1))⁻¹ *
            Real.sqrt ((c0Tilt ^ 2 + (w - 1) ^ 2) / (c0Tilt ^ 2 + (w / (2 : ℝ) ^ (J + k + 1) + 1) ^ 2))) := by
        exact ((summable_nat_add_iff J).mpr hs_sqrt).congr fun k => by
          have : k + J + 1 = J + k + 1 := by omega
          rw [this]
      calc _ ≤ ∑' k : ℕ, (2 : ℝ) ^ (J + 1) * (ReffTilt⁻¹) ^ (J + 1 + k) :=
            Summable.tsum_le_tsum hdom hs_lhs hs_rhs
        _ = (2 : ℝ) ^ (J + 1) * ((ReffTilt⁻¹) ^ (J + 1) / (1 - ReffTilt⁻¹)) := by
            rw [tsum_mul_left, tsum_geom_from (by positivity) (inv_lt_one_of_one_lt₀ (by linarith : 1 < ReffTilt))]
        _ = (ReffTilt / (ReffTilt - 1)) * (2 / ReffTilt) ^ (J + 1) := by
            rw [div_pow, inv_pow]; field_simp [hReff_pos.ne', (show ReffTilt - 1 ≠ 0 by linarith)]
        _ ≤ (4 / 3 : ℝ) * (2 / ReffTilt) ^ (J + 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ (by linarith)]; linarith
    -- Exact identity: `∑_{j < J} (2/Reff)^(j+1) = 2/(Reff-2) - (Reff/(Reff-2)) * (2/Reff)^(J+1)`!
    have h2R_sum : (∑ j ∈ Finset.range J, (2 / ReffTilt) ^ (j + 1)) =
        2 / (ReffTilt - 2) - (ReffTilt / (ReffTilt - 2)) * (2 / ReffTilt) ^ (J + 1) := by
      have h2R_lt1 : 2 / ReffTilt < 1 := (div_lt_one hReff_pos).mpr (by linarith)
      have hs2R : Summable (fun j : ℕ => (2 / ReffTilt) ^ (j + 1)) := by
        simpa [pow_succ'] using (summable_geometric_of_lt_one (by positivity) h2R_lt1).mul_left (2 / ReffTilt)
      have hsplit := hs2R.sum_add_tsum_nat_add J
      have htot : (∑' j : ℕ, (2 / ReffTilt) ^ (j + 1)) = 2 / (ReffTilt - 2) := by
        rw [tsum_geom_succ (by positivity) h2R_lt1]
        field_simp [hReff_pos.ne', (show ReffTilt - 2 ≠ 0 by linarith)]
      have htl : (∑' k : ℕ, (2 / ReffTilt) ^ (k + J + 1)) = (ReffTilt / (ReffTilt - 2)) * (2 / ReffTilt) ^ (J + 1) := by
        have heq : (fun k : ℕ => (2 / ReffTilt) ^ (k + J + 1)) = fun k => (2 / ReffTilt) ^ (J + 1 + k) := by
          ext k; congr 1; omega
        rw [heq, tsum_geom_from (by positivity) h2R_lt1 J]
        field_simp [hReff_pos.ne', (show ReffTilt - 2 ≠ 0 by linarith)]
      linarith
    have hReff_sub_ge : (5 / 3 : ℝ) ≤ ReffTilt / (ReffTilt - 2) := by
      rw [le_div_iff₀ (by linarith)]
      have : ReffTilt ≤ 5 := by linarith [ReffTilt_le, thetaTilt_le]
      linarith
    have hcomb : (∑ j ∈ Finset.range J,
          (ReffTilt ^ (j + 1))⁻¹ * Real.sqrt ((c0Tilt ^ 2 + (w - 1) ^ 2) / (c0Tilt ^ 2 + (w / (2 : ℝ) ^ (j + 1) + 1) ^ 2))) +
        (∑' k : ℕ,
          (ReffTilt ^ (k + J + 1))⁻¹ * Real.sqrt ((c0Tilt ^ 2 + (w - 1) ^ 2) / (c0Tilt ^ 2 + (w / (2 : ℝ) ^ (k + J + 1) + 1) ^ 2))) ≤
        2 / (ReffTilt - 2) - (1 / 3 : ℝ) * (2 / ReffTilt) ^ (J + 1) +
        (6 / W) * (∑ j ∈ Finset.range J, (4 / ReffTilt) ^ (j + 1)) := by
      have htl' : (∑' k : ℕ,
          (ReffTilt ^ (k + J + 1))⁻¹ * Real.sqrt ((c0Tilt ^ 2 + (w - 1) ^ 2) / (c0Tilt ^ 2 + (w / (2 : ℝ) ^ (k + J + 1) + 1) ^ 2))) ≤
          (4 / 3 : ℝ) * (2 / ReffTilt) ^ (J + 1) := by
        refine (le_of_eq (tsum_congr fun k => ?_)).trans htail
        have : k + J + 1 = J + k + 1 := by omega
        rw [this]
      have hneg : (5 / 3 : ℝ) * (2 / ReffTilt) ^ (J + 1) ≤ (ReffTilt / (ReffTilt - 2)) * (2 / ReffTilt) ^ (J + 1) :=
        mul_le_mul_of_nonneg_right hReff_sub_ge (by positivity)
      linarith
    refine hcomb.trans ?_
    by_cases hW_big : 100 / thetaTilt ^ 2 ≤ W
    · -- Subcase 2a (`W ≥ 100 / θ^2`): drop negative term, error `≤ 6 θ / 100` beaten by `2 / (Reff - 2) ≤ 1 - 1.9 θ`!
      have h4R_lt1 : 4 / ReffTilt < 1 := (div_lt_one hReff_pos).mpr hReff_gt4
      have hs4R : Summable (fun j : ℕ => (4 / ReffTilt) ^ (j + 1)) := by
        simpa [pow_succ'] using (summable_geometric_of_lt_one (by positivity) h4R_lt1).mul_left (4 / ReffTilt)
      have hsum4R : (∑ j ∈ Finset.range J, (4 / ReffTilt) ^ (j + 1)) ≤ 1 / thetaTilt := by
        calc (∑ j ∈ Finset.range J, (4 / ReffTilt) ^ (j + 1))
            ≤ ∑' j : ℕ, (4 / ReffTilt) ^ (j + 1) :=
              hs4R.sum_le_tsum (Finset.range J) (fun _ _ => by positivity)
          _ = 4 / (ReffTilt - 4) := by
              rw [tsum_geom_succ (by positivity) h4R_lt1]
              field_simp [hReff_pos.ne', (show ReffTilt - 4 ≠ 0 by linarith)]
          _ ≤ 1 / thetaTilt := by
              rw [div_le_div_iff₀ (by linarith) thetaTilt_pos]
              have := ReffTilt_ge
              have : 0 ≤ (kappaTilt / 2) * thetaTilt := by have := kappaTilt_pos; have := thetaTilt_pos; positivity
              linarith
      have herr : (6 / W) * (∑ j ∈ Finset.range J, (4 / ReffTilt) ^ (j + 1)) ≤ (6 / 100 : ℝ) * thetaTilt := by
        have hW_inv : 6 / W ≤ 6 * thetaTilt ^ 2 / 100 := by
          have hth := thetaTilt_pos
          rw [div_le_div_iff₀ hW_pos (by norm_num)]
          have h1 : 100 ≤ W * thetaTilt ^ 2 := (div_le_iff₀ (by positivity)).mp hW_big
          linarith
        calc (6 / W) * (∑ j ∈ Finset.range J, (4 / ReffTilt) ^ (j + 1))
            ≤ (6 * thetaTilt ^ 2 / 100) * (1 / thetaTilt) :=
              mul_le_mul hW_inv hsum4R (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ = (6 / 100 : ℝ) * thetaTilt := by field_simp [thetaTilt_pos.ne']
      have hneg0 : 0 ≤ (1 / 3 : ℝ) * (2 / ReffTilt) ^ (J + 1) := by positivity
      linarith [two_div_Reff_sub_two_le, thetaTilt_pos]
    · -- Subcase 2b (`W < 100 / θ^2`): `J ≤ 120 ≪ c₀ = 10^9`, negative term crushes `6 J / W`!
      have hW_lt : W < 100 / thetaTilt ^ 2 := not_le.mp hW_big
      have hJ_le : J ≤ 120 := by
        by_contra hgt
        have h121 : 121 ≤ J := by omega
        have h2_121 : (2 : ℝ) ^ 121 ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) h121
        have hlt_bound : 2 * W / c0Tilt < (2 : ℝ) ^ 121 := by
          calc 2 * W / c0Tilt < 2 * (100 / thetaTilt ^ 2) / c0Tilt := by gcongr
            _ < (2 : ℝ) ^ 121 := by rw [hc0_eq, thetaTilt_eq]; norm_num
        linarith
      have hsum4R : (∑ j ∈ Finset.range J, (4 / ReffTilt) ^ (j + 1)) ≤ 120 := by
        calc (∑ j ∈ Finset.range J, (4 / ReffTilt) ^ (j + 1))
            ≤ ∑ _j ∈ Finset.range J, (1 : ℝ) := Finset.sum_le_sum fun j _ =>
              pow_le_one₀ (by positivity) ((div_le_one hReff_pos).mpr hReff_gt4.le)
          _ = (J : ℝ) := by simp
          _ ≤ 120 := by exact_mod_cast hJ_le
      have hpow_ge : c0Tilt / (8 * W) ≤ (2 / ReffTilt) ^ (J + 1) := by
        have hsplit : (2 / ReffTilt) ^ (J + 1) = ((2 : ℝ) ^ (J + 1))⁻¹ * (4 / ReffTilt) ^ (J + 1) := by
          rw [div_pow, div_pow, show (4 : ℝ) ^ (J + 1) = (2 : ℝ) ^ (J + 1) * (2 : ℝ) ^ (J + 1) by
            rw [← mul_pow]; norm_num]
          field_simp [(by positivity : (2 : ℝ) ^ (J + 1) ≠ 0), hReff_pos.ne']
        have hinv2 : c0Tilt / (4 * W) ≤ ((2 : ℝ) ^ (J + 1))⁻¹ := by
          rw [div_le_iff₀ (by positivity)]
          have h2J1 : (2 : ℝ) ^ (J + 1) ≤ 4 * W / c0Tilt := by
            calc (2 : ℝ) ^ (J + 1) = (2 : ℝ) ^ J * 2 := pow_succ _ _
              _ ≤ (2 * W / c0Tilt) * 2 := by linarith
              _ = 4 * W / c0Tilt := by ring
          calc c0Tilt = c0Tilt * ((2 : ℝ) ^ (J + 1) * ((2 : ℝ) ^ (J + 1))⁻¹) := by
                rw [mul_inv_cancel₀ (by positivity), mul_one]
            _ = (c0Tilt * (2 : ℝ) ^ (J + 1)) * ((2 : ℝ) ^ (J + 1))⁻¹ := by ring
            _ ≤ (4 * W) * ((2 : ℝ) ^ (J + 1))⁻¹ := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have := (le_div_iff₀ c0Tilt_pos).mp h2J1; linarith
            _ = ((2 : ℝ) ^ (J + 1))⁻¹ * (4 * W) := mul_comm _ _
        rw [hsplit]
        calc c0Tilt / (8 * W) = (c0Tilt / (4 * W)) * (1 / 2) := by ring
          _ ≤ ((2 : ℝ) ^ (J + 1))⁻¹ * (4 / ReffTilt) ^ (J + 1) :=
              mul_le_mul hinv2 (four_div_Reff_pow_ge_half (by omega)) (by norm_num) (by positivity)
      have herr_neg : (6 / W) * (∑ j ∈ Finset.range J, (4 / ReffTilt) ^ (j + 1)) ≤
          (1 / 3 : ℝ) * (2 / ReffTilt) ^ (J + 1) := by
        calc (6 / W) * (∑ j ∈ Finset.range J, (4 / ReffTilt) ^ (j + 1))
            ≤ (6 / W) * 120 := mul_le_mul_of_nonneg_left hsum4R (by positivity)
          _ = 720 / W := by ring
          _ ≤ (1 / 3 : ℝ) * (c0Tilt / (8 * W)) := by
              rw [hc0_eq, div_le_iff₀ hW_pos]
              have : (1 / 3 : ℝ) * ((10 : ℝ) ^ 9 / (8 * W)) * W = (10 : ℝ) ^ 9 / 24 := by
                field_simp [hW_pos.ne']; ring
              rw [this]; norm_num
          _ ≤ (1 / 3 : ℝ) * (2 / ReffTilt) ^ (J + 1) := by linarith
      linarith [two_div_Reff_sub_two_le, thetaTilt_pos]

/-- **Unified 3-Region Analytic Contraction for `s' ≥ 1`** (zero floating-point grids, ALL `x ∈ ℝ`, ALL `δ_s ∈ [0, 1/2]`):
    `exp((33/20) θ) * ∑_{b ≥ 1} 3 RTilt^{-b} phiTilt((3 x - 1 + δ_s) / 2^b) ≤ rhoTilt * phiTilt(x)`! -/
lemma unified_pos_contraction (x δs : ℝ) (hδ0 : 0 ≤ δs) (hδ1 : δs ≤ 1 / 2) :
    Real.exp ((33 / 20 : ℝ) * thetaTilt) *
      (∑' n : ℕ, (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ *
        phiTilt c0Tilt gammaTilt ((3 * x - 1 + δs) / (2 : ℝ) ^ (n + 1))) ≤
    rhoTilt * phiTilt c0Tilt gammaTilt x := by
  have hphi_pos : 0 < phiTilt c0Tilt gammaTilt x := phiTilt_pos c0Tilt_pos gammaTilt x
  have hReff_gt4 : 4 < ReffTilt := ReffTilt_gt_four
  have hReff_pos : 0 < ReffTilt := by linarith
  have hc0_eq : c0Tilt = (10 : ℝ) ^ 9 := c0Tilt_eq
  set y : ℝ := 3 * x - 1 + δs
  set z : ℝ := x - 1
  have hy_eq : y = 3 * z + 2 + δs := by dsimp only [y, z]; ring
  -- Divide by `phiTilt c0Tilt gammaTilt x > 0`:
  suffices hM : (∑' n : ℕ, (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ *
      phiTilt c0Tilt gammaTilt (y / (2 : ℝ) ^ (n + 1)) / phiTilt c0Tilt gammaTilt x) ≤
      1 - (185 / 100 : ℝ) * thetaTilt by
    have hexp := exp_alpha_theta_le
    have hM_mul : (∑' n : ℕ, (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ *
        phiTilt c0Tilt gammaTilt (y / (2 : ℝ) ^ (n + 1))) ≤
        (1 - (185 / 100 : ℝ) * thetaTilt) * phiTilt c0Tilt gammaTilt x := by
      rwa [← div_le_iff₀ hphi_pos, ← tsum_div_const]
    have hprod : Real.exp ((33 / 20 : ℝ) * thetaTilt) * (1 - (185 / 100 : ℝ) * thetaTilt) ≤ rhoTilt := by
      rw [rhoTilt_eq]
      have h1 : (1 + (17 / 10 : ℝ) * thetaTilt) * (1 - (185 / 100 : ℝ) * thetaTilt) ≤ 1 - thetaTilt / 10 := by
        nlinarith [thetaTilt_pos, thetaTilt_le]
      have h2 : Real.exp ((33 / 20 : ℝ) * thetaTilt) * (1 - (185 / 100 : ℝ) * thetaTilt) ≤
          (1 + (17 / 10 : ℝ) * thetaTilt) * (1 - (185 / 100 : ℝ) * thetaTilt) :=
        mul_le_mul_of_nonneg_right hexp (by linarith [thetaTilt_le])
      linarith
    calc Real.exp ((33 / 20 : ℝ) * thetaTilt) *
          (∑' n : ℕ, (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * phiTilt c0Tilt gammaTilt (y / (2 : ℝ) ^ (n + 1)))
        ≤ Real.exp ((33 / 20 : ℝ) * thetaTilt) * ((1 - (185 / 100 : ℝ) * thetaTilt) * phiTilt c0Tilt gammaTilt x) :=
          mul_le_mul_of_nonneg_left hM_mul (Real.exp_pos _).le
      _ = (Real.exp ((33 / 20 : ℝ) * thetaTilt) * (1 - (185 / 100 : ℝ) * thetaTilt)) * phiTilt c0Tilt gammaTilt x := by ring
      _ ≤ rhoTilt * phiTilt c0Tilt gammaTilt x := mul_le_mul_of_nonneg_right hprod hphi_pos.le
  -- Reduce `gammaTilt = 1 + deltaTilt` to `ReffTilt` + `Real.sqrt`!
  have hterm_red : ∀ n : ℕ,
      (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * phiTilt c0Tilt gammaTilt (y / (2 : ℝ) ^ (n + 1)) / phiTilt c0Tilt gammaTilt x ≤
      (3 : ℝ) * (ReffTilt ^ (n + 1))⁻¹ *
        Real.sqrt ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (n + 1) - 1) ^ 2)) := by
    intro n
    have hA : 0 < c0Tilt ^ 2 + z ^ 2 := by positivity
    have hB : 0 < c0Tilt ^ 2 + (y / (2 : ℝ) ^ (n + 1) - 1) ^ 2 := by positivity
    have hphi_ratio : phiTilt c0Tilt gammaTilt (y / (2 : ℝ) ^ (n + 1)) / phiTilt c0Tilt gammaTilt x =
        ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (n + 1) - 1) ^ 2)) ^ (gammaTilt / 2) := by
      unfold phiTilt
      rw [Real.rpow_neg hB.le, Real.rpow_neg hA.le, inv_div_inv, ← Real.div_rpow hA.le hB.le]
    have hbound : c0Tilt ^ 2 + z ^ 2 ≤ 4 * (4 : ℝ) ^ (n + 1) * (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (n + 1) - 1) ^ 2) := by
      set D : ℝ := (2 : ℝ) ^ (n + 1)
      have hD_ge2 : 2 ≤ D := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hD2 : D ^ 2 = (4 : ℝ) ^ (n + 1) := by dsimp only [D]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hident : 3 * z = D * (y / D - 1) + (D - 2 - δs) := by
        have hDne : D ≠ 0 := by linarith
        rw [hy_eq]; field_simp [hDne]; ring
      have hsq : 9 * z ^ 2 ≤ 2 * D ^ 2 * (y / D - 1) ^ 2 + 2 * (D - 2 - δs) ^ 2 := by
        have : (3 * z) ^ 2 = 9 * z ^ 2 := by ring
        rw [← this, hident]; nlinarith [sq_nonneg (D * (y / D - 1) - (D - 2 - δs))]
      have hDerr : (D - 2 - δs) ^ 2 ≤ D ^ 2 := by nlinarith
      have hD4 : 4 ≤ D ^ 2 := by nlinarith
      have hc4 : 4 ≤ c0Tilt ^ 2 := by rw [hc0_eq]; norm_num
      rw [← hD2]
      nlinarith [sq_nonneg (y / D - 1), mul_nonneg (by linarith : 0 ≤ D ^ 2 - 1) (sq_nonneg c0Tilt)]
    have hrpow := rpow_gammaTilt_half_le hA hB (Nat.succ_pos n) hbound
    rw [mul_div_assoc, hphi_ratio]
    calc (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (n + 1) - 1) ^ 2)) ^ (gammaTilt / 2)
        ≤ (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * (((2 : ℝ) ^ (2 * deltaTilt)) ^ (n + 1) *
            Real.sqrt ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (n + 1) - 1) ^ 2))) :=
          mul_le_mul_of_nonneg_left hrpow (by have := RTilt_pos; positivity)
      _ = (3 : ℝ) * (ReffTilt ^ (n + 1))⁻¹ *
            Real.sqrt ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (n + 1) - 1) ^ 2)) := by
          rw [ReffTilt_eq, div_pow, inv_div, div_eq_mul_inv]; ring
  have hs_orig : Summable (fun n : ℕ =>
      (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * phiTilt c0Tilt gammaTilt (y / (2 : ℝ) ^ (n + 1)) / phiTilt c0Tilt gammaTilt x) := by
    have hRgt1 : 1 < RTilt := RTilt_gt_one
    have hg : Summable (fun n : ℕ => (3 * c0Tilt ^ (-gammaTilt) / phiTilt c0Tilt gammaTilt x) * (RTilt⁻¹) ^ (n + 1)) := by
      have := (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hRgt1)).mul_left RTilt⁻¹
      exact (this.congr fun n => by rw [pow_succ']).mul_left _
    refine Summable.of_nonneg_of_le (fun n => by
      exact div_nonneg (mul_nonneg (by positivity) (phiTilt_pos c0Tilt_pos _ _).le) hphi_pos.le) (fun n => ?_) hg
    rw [inv_pow]
    have hphi_ub : phiTilt c0Tilt gammaTilt (y / (2 : ℝ) ^ (n + 1)) ≤ c0Tilt ^ (-gammaTilt) := by
      unfold phiTilt
      rw [Real.rpow_neg (by positivity), Real.rpow_neg c0Tilt_pos.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos c0Tilt_pos gammaTilt) ?_
      calc c0Tilt ^ gammaTilt = (c0Tilt ^ 2) ^ (gammaTilt / 2) := by
            rw [← Real.rpow_natCast c0Tilt 2, ← Real.rpow_mul c0Tilt_pos.le]; congr 1; ring
        _ ≤ (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (n + 1) - 1) ^ 2) ^ (gammaTilt / 2) :=
            Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg (y / (2 : ℝ) ^ (n + 1) - 1)]) (by linarith [gammaTilt_gt_one])
    calc (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * phiTilt c0Tilt gammaTilt (y / (2 : ℝ) ^ (n + 1)) / phiTilt c0Tilt gammaTilt x
        ≤ (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * c0Tilt ^ (-gammaTilt) / phiTilt c0Tilt gammaTilt x :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hphi_ub (by positivity)) hphi_pos.le
      _ = _ := by ring
  have hs_sqrt : Summable (fun n : ℕ =>
      (3 : ℝ) * (ReffTilt ^ (n + 1))⁻¹ *
        Real.sqrt ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (n + 1) - 1) ^ 2))) := by
    have hg : Summable (fun n : ℕ => (3 * Real.sqrt (c0Tilt ^ 2 + z ^ 2) / c0Tilt) * (ReffTilt⁻¹) ^ (n + 1)) := by
      have := (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith : 1 < ReffTilt))).mul_left ReffTilt⁻¹
      exact (this.congr fun n => by rw [pow_succ']).mul_left _
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hg
    rw [inv_pow]
    have hsq : Real.sqrt ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (n + 1) - 1) ^ 2)) ≤
        Real.sqrt (c0Tilt ^ 2 + z ^ 2) / c0Tilt := by
      rw [Real.sqrt_div (by positivity)]
      refine div_le_div_of_nonneg_left (Real.sqrt_nonneg _) c0Tilt_pos ?_
      calc c0Tilt = Real.sqrt (c0Tilt ^ 2) := (Real.sqrt_sq c0Tilt_pos.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y / (2 : ℝ) ^ (n + 1) - 1)])
    calc (3 : ℝ) * (ReffTilt ^ (n + 1))⁻¹ * Real.sqrt ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (n + 1) - 1) ^ 2))
        ≤ (3 : ℝ) * (ReffTilt ^ (n + 1))⁻¹ * (Real.sqrt (c0Tilt ^ 2 + z ^ 2) / c0Tilt) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by ring
  refine (Summable.tsum_le_tsum hterm_red hs_orig hs_sqrt).trans ?_
  set t : ℝ := z / c0Tilt
  by_cases hRegA : |t| ≤ 1 / 20
  · -- **Region A (`|t| ≤ 1/20`):** drop `ReffTilt > 4` to `4` and apply `sqrt_div_taylor_le` + `regionA_quad_le`!
    have hsq_t : t ^ 2 ≤ 1 / 400 := by
      have := sq_le_sq' (by linarith [abs_nonneg t]) hRegA
      rw [sq_abs] at this; linarith
    have hz_abs : |z| ≤ c0Tilt / 20 := by
      have : |z| / c0Tilt ≤ 1 / 20 := by
        simpa [t, abs_div, abs_of_pos c0Tilt_pos] using hRegA
      rw [div_le_iff₀ c0Tilt_pos] at this; linarith
    have hz_sq : z ^ 2 ≤ c0Tilt ^ 2 / 400 := by
      have := sq_le_sq' (by linarith [abs_nonneg z]) hz_abs
      rw [sq_abs] at this; linarith
    have h4dom : ∀ n : ℕ,
        (3 : ℝ) * (ReffTilt ^ (n + 1))⁻¹ *
          Real.sqrt ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (n + 1) - 1) ^ 2)) ≤
        (3 : ℝ) / (4 : ℝ) ^ (n + 1) *
          (1 + (z ^ 2 - ((3 * z + 2 + δs - (2 : ℝ) ^ (n + 1)) / (2 : ℝ) ^ (n + 1)) ^ 2) / (2 * c0Tilt ^ 2) +
            (25 * z ^ 4 + 4) / c0Tilt ^ 4) := by
      intro n
      have hinv4 : (ReffTilt ^ (n + 1))⁻¹ ≤ ((4 : ℝ) ^ (n + 1))⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hReff_gt4.le _)
      have hfrac : (c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (n + 1) - 1) ^ 2) =
          (1 + z ^ 2 / c0Tilt ^ 2) / (1 + (y / (2 : ℝ) ^ (n + 1) - 1) ^ 2 / c0Tilt ^ 2) := by
        field_simp [c0Tilt_pos.ne']
      have htay := sqrt_div_taylor_le (A := z ^ 2 / c0Tilt ^ 2)
        (B := (y / (2 : ℝ) ^ (n + 1) - 1) ^ 2 / c0Tilt ^ 2) (by positivity) (by positivity)
      have hyn : y / (2 : ℝ) ^ (n + 1) - 1 = (3 * z + 2 + δs - (2 : ℝ) ^ (n + 1)) / (2 : ℝ) ^ (n + 1) := by
        rw [hy_eq]; field_simp [(by positivity : (2 : ℝ) ^ (n + 1) ≠ 0)]
      have hB_le : (y / (2 : ℝ) ^ (n + 1) - 1) ^ 2 ≤ 5 * z ^ 2 + 2 := by
        set D : ℝ := (2 : ℝ) ^ (n + 1)
        have hD_ge2 : 2 ≤ D := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hDne : D ≠ 0 := by linarith
        have h1 : |y / D - 1| ≤ (3 / 2 : ℝ) * |z| + 1 := by
          rw [hy_eq]
          have hsplit : (3 * z + 2 + δs) / D - 1 = (3 / D) * z + ((2 + δs) / D - 1) := by field_simp [hDne]; ring
          rw [hsplit]
          have h3D : |3 / D| ≤ 3 / 2 := by
            rw [abs_of_pos (by positivity), div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          have hrem : |(2 + δs) / D - 1| ≤ 1 := by
            rw [abs_le]
            have hlo_d : 0 ≤ (2 + δs) / D := by positivity
            have hhi_d : (2 + δs) / D ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
            constructor <;> linarith
          calc |(3 / D) * z + ((2 + δs) / D - 1)|
              ≤ |(3 / D) * z| + |(2 + δs) / D - 1| := abs_add_le _ _
            _ = |3 / D| * |z| + |(2 + δs) / D - 1| := by rw [abs_mul]
            _ ≤ (3 / 2 : ℝ) * |z| + 1 := by nlinarith [abs_nonneg z]
        have h2 : (y / D - 1) ^ 2 ≤ ((3 / 2 : ℝ) * |z| + 1) ^ 2 := by
          rw [← sq_abs (y / D - 1)]
          exact sq_le_sq' (by linarith [abs_nonneg (y / D - 1), abs_nonneg z]) h1
        have h3 : ((3 / 2 : ℝ) * |z| + 1) ^ 2 ≤ 5 * z ^ 2 + 2 := by
          rw [← sq_abs z]; nlinarith [sq_nonneg (|z| - 6 / 11)]
        linarith
      have hB2 : ((y / (2 : ℝ) ^ (n + 1) - 1) ^ 2 / c0Tilt ^ 2) ^ 2 / 2 ≤ (25 * z ^ 4 + 4) / c0Tilt ^ 4 := by
        rw [div_pow, div_div, show (c0Tilt ^ 2) ^ 2 * 2 = 2 * c0Tilt ^ 4 by ring]
        rw [div_le_div_iff₀ (by have := c0Tilt_pos; positivity) (by have := c0Tilt_pos; positivity)]
        have hsqB : ((y / (2 : ℝ) ^ (n + 1) - 1) ^ 2) ^ 2 ≤ (5 * z ^ 2 + 2) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hB_le 2
        have h52 : (5 * z ^ 2 + 2) ^ 2 ≤ 2 * (25 * z ^ 4 + 4) := by nlinarith [sq_nonneg (5 * z ^ 2 - 2)]
        have hc4p : 0 < c0Tilt ^ 4 := pow_pos c0Tilt_pos 4
        nlinarith
      calc (3 : ℝ) * (ReffTilt ^ (n + 1))⁻¹ * Real.sqrt ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (n + 1) - 1) ^ 2))
          ≤ (3 : ℝ) / (4 : ℝ) ^ (n + 1) * Real.sqrt ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (n + 1) - 1) ^ 2)) := by
            rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv4 (by norm_num)) (Real.sqrt_nonneg _)
        _ ≤ (3 : ℝ) / (4 : ℝ) ^ (n + 1) *
              (1 + (z ^ 2 - ((3 * z + 2 + δs - (2 : ℝ) ^ (n + 1)) / (2 : ℝ) ^ (n + 1)) ^ 2) / (2 * c0Tilt ^ 2) +
                (25 * z ^ 4 + 4) / c0Tilt ^ 4) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [hfrac]
            have hdiff : (z ^ 2 / c0Tilt ^ 2 - (y / (2 : ℝ) ^ (n + 1) - 1) ^ 2 / c0Tilt ^ 2) / 2 =
                (z ^ 2 - ((3 * z + 2 + δs - (2 : ℝ) ^ (n + 1)) / (2 : ℝ) ^ (n + 1)) ^ 2) / (2 * c0Tilt ^ 2) := by
              rw [hyn]; ring
            linarith
    have hs4 : Summable (fun n : ℕ => (3 : ℝ) / (4 : ℝ) ^ (n + 1)) :=
      ((summable_geom_succ (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left 3).congr fun n => by
        rw [one_div, inv_pow, div_eq_mul_inv]
    have hsum4 : (∑' n : ℕ, (3 : ℝ) / (4 : ℝ) ^ (n + 1)) = 1 := by
      have heq : (fun n : ℕ => (3 : ℝ) / (4 : ℝ) ^ (n + 1)) = fun n => 3 * (1 / 4 : ℝ) ^ (n + 1) := by
        ext n; rw [one_div, inv_pow, div_eq_mul_inv]
      rw [heq, tsum_mul_left, tsum_geom_succ (by norm_num) (by norm_num)]; norm_num
    have hs_quad : Summable (fun n : ℕ => (3 : ℝ) / (4 : ℝ) ^ (n + 1) *
        (z ^ 2 - ((3 * z + 2 + δs - (2 : ℝ) ^ (n + 1)) / (2 : ℝ) ^ (n + 1)) ^ 2)) := by
      have hs8 : Summable (fun n : ℕ => (1 / 8 : ℝ) ^ (n + 1)) := summable_geom_succ (by norm_num) (by norm_num)
      have hs16 : Summable (fun n : ℕ => (1 / 16 : ℝ) ^ (n + 1)) := summable_geom_succ (by norm_num) (by norm_num)
      have hs4' : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ (n + 1)) := summable_geom_succ (by norm_num) (by norm_num)
      refine (((hs4'.mul_left (3 * (z ^ 2 - 1))).add (hs8.mul_left (6 * (3 * z + 2 + δs)))).add
        (hs16.mul_left (-3 * (3 * z + 2 + δs) ^ 2))).congr fun n => ?_
      have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      have h4 : (4 : ℝ) ^ (n + 1) = ((2 : ℝ) ^ (n + 1)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h8 : (8 : ℝ) ^ (n + 1) = ((2 : ℝ) ^ (n + 1)) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h16 : (16 : ℝ) ^ (n + 1) = ((2 : ℝ) ^ (n + 1)) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      simp only [one_div, inv_pow, h4, h8, h16]; field_simp [h2]; ring
    have hs_rhs : Summable (fun n : ℕ => (3 : ℝ) / (4 : ℝ) ^ (n + 1) *
        (1 + (z ^ 2 - ((3 * z + 2 + δs - (2 : ℝ) ^ (n + 1)) / (2 : ℝ) ^ (n + 1)) ^ 2) / (2 * c0Tilt ^ 2) +
          (25 * z ^ 4 + 4) / c0Tilt ^ 4)) := by
      refine ((hs4.mul_right (1 + (25 * z ^ 4 + 4) / c0Tilt ^ 4)).add
        (hs_quad.mul_right (1 / (2 * c0Tilt ^ 2)))).congr fun n => by ring
    have htsum_rhs : (∑' n : ℕ, (3 : ℝ) / (4 : ℝ) ^ (n + 1) *
        (1 + (z ^ 2 - ((3 * z + 2 + δs - (2 : ℝ) ^ (n + 1)) / (2 : ℝ) ^ (n + 1)) ^ 2) / (2 * c0Tilt ^ 2) +
          (25 * z ^ 4 + 4) / c0Tilt ^ 4)) =
        (1 + (25 * z ^ 4 + 4) / c0Tilt ^ 4) +
        (∑' n : ℕ, (3 : ℝ) / (4 : ℝ) ^ (n + 1) *
          (z ^ 2 - ((3 * z + 2 + δs - (2 : ℝ) ^ (n + 1)) / (2 : ℝ) ^ (n + 1)) ^ 2)) / (2 * c0Tilt ^ 2) := by
      have heq : (fun n : ℕ => (3 : ℝ) / (4 : ℝ) ^ (n + 1) *
          (1 + (z ^ 2 - ((3 * z + 2 + δs - (2 : ℝ) ^ (n + 1)) / (2 : ℝ) ^ (n + 1)) ^ 2) / (2 * c0Tilt ^ 2) +
            (25 * z ^ 4 + 4) / c0Tilt ^ 4)) =
          fun n => ((3 : ℝ) / (4 : ℝ) ^ (n + 1)) * (1 + (25 * z ^ 4 + 4) / c0Tilt ^ 4) +
            ((3 : ℝ) / (4 : ℝ) ^ (n + 1) *
              (z ^ 2 - ((3 * z + 2 + δs - (2 : ℝ) ^ (n + 1)) / (2 : ℝ) ^ (n + 1)) ^ 2)) * (1 / (2 * c0Tilt ^ 2)) := by
        ext n; ring
      rw [heq, Summable.tsum_add (hs4.mul_right _) (hs_quad.mul_right _),
          tsum_mul_right, tsum_mul_right, hsum4, one_mul, mul_one_div]
    calc _ ≤ _ := Summable.tsum_le_tsum h4dom hs_sqrt hs_rhs
      _ = _ := htsum_rhs
      _ ≤ 1 + (25 * z ^ 4 + 4) / c0Tilt ^ 4 + (-(1 / 5 : ℝ) * z ^ 2 - 1 / 40) / (2 * c0Tilt ^ 2) := by
          gcongr; exact regionA_quad_le z δs hδ0 hδ1
      _ ≤ 1 - (1 / 160 : ℝ) / c0Tilt ^ 2 := by
          have hz4 : 25 * z ^ 4 / c0Tilt ^ 4 ≤ (1 / 16 : ℝ) * (z ^ 2 / c0Tilt ^ 2) := by
            have h1 : 25 * z ^ 4 / c0Tilt ^ 4 = (25 * (z ^ 2 / c0Tilt ^ 2)) * (z ^ 2 / c0Tilt ^ 2) := by ring
            have h2 : z ^ 2 / c0Tilt ^ 2 ≤ 1 / 400 := by
              rw [div_le_iff₀ (pow_pos c0Tilt_pos 2)]; linarith
            rw [h1]; nlinarith [div_nonneg (sq_nonneg z) (sq_nonneg c0Tilt)]
          have hc4 : 4 / c0Tilt ^ 4 ≤ (1 / 160 : ℝ) / c0Tilt ^ 2 := by rw [hc0_eq]; norm_num
          have hlin1 : (-(1 / 5 : ℝ) * z ^ 2 - 1 / 40) / (2 * c0Tilt ^ 2) =
              -(1 / 10 : ℝ) * (z ^ 2 / c0Tilt ^ 2) - (1 / 80 : ℝ) / c0Tilt ^ 2 := by ring
          have hlin2 : (25 * z ^ 4 + 4) / c0Tilt ^ 4 = 25 * z ^ 4 / c0Tilt ^ 4 + 4 / c0Tilt ^ 4 := by ring
          have h80 : (1 / 80 : ℝ) / c0Tilt ^ 2 = 2 * ((1 / 160 : ℝ) / c0Tilt ^ 2) := by ring
          have hz_nn : 0 ≤ z ^ 2 / c0Tilt ^ 2 := by positivity
          linarith only [hz4, hc4, hlin1, hlin2, h80, hz_nn]
      _ ≤ 1 - (185 / 100 : ℝ) * thetaTilt := by
          rw [hc0_eq, thetaTilt_eq]; norm_num
  · by_cases hRegB : |t| ≤ 100
    · -- **Region B (`1/20 < |t| ≤ 100`):** shift perturbation + `scalingF_le_regionB`!
      have hlo : (1 / 20 : ℝ) ≤ |t| := (not_le.mp hRegA).le
      have hdom : ∀ n : ℕ,
          (3 : ℝ) * (ReffTilt ^ (n + 1))⁻¹ *
            Real.sqrt ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (n + 1) - 1) ^ 2)) ≤
          (1 + 2 / c0Tilt) * ((3 : ℝ) / (4 : ℝ) ^ (n + 1) *
            Real.sqrt ((1 + t ^ 2) / (1 + (3 * t / (2 : ℝ) ^ (n + 1)) ^ 2))) := by
        intro n
        have hinv4 : (ReffTilt ^ (n + 1))⁻¹ ≤ ((4 : ℝ) ^ (n + 1))⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hReff_gt4.le _)
        set D : ℝ := (2 : ℝ) ^ (n + 1)
        have hD_ge2 : 2 ≤ D := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hDne : D ≠ 0 := by linarith
        set e : ℝ := ((2 + δs) / D - 1) / c0Tilt
        have he_abs : |e| ≤ 1 / c0Tilt := by
          dsimp only [e]; rw [abs_div, abs_of_pos c0Tilt_pos]
          refine div_le_div_of_nonneg_right ?_ c0Tilt_pos.le
          rw [abs_le]
          have h1 : 0 ≤ (2 + δs) / D := by positivity
          have h2 : (2 + δs) / D ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
          constructor <;> linarith
        have hshift : (y / D - 1) / c0Tilt = 3 * t / D + e := by
          dsimp only [t, e]; rw [hy_eq]; field_simp [hDne, c0Tilt_pos.ne']; ring
        have hden_ge : (1 - 1 / c0Tilt) * (1 + (3 * t / D) ^ 2) ≤ 1 + ((y / D - 1) / c0Tilt) ^ 2 := by
          rw [hshift]
          have h1 := one_add_shift_sq_ge (3 * t / D) e
          have h2 : (1 - 1 / c0Tilt) * (1 + (3 * t / D) ^ 2) ≤ (1 - |e|) * (1 + (3 * t / D) ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          exact h2.trans h1
        have h1mc : 0 < 1 - 1 / c0Tilt := by rw [hc0_eq]; norm_num
        have hinv_sqrt : Real.sqrt (1 / (1 - 1 / c0Tilt)) ≤ 1 + 2 / c0Tilt := by
          rw [Real.sqrt_le_iff]
          refine ⟨by positivity, ?_⟩
          rw [div_le_iff₀ h1mc, hc0_eq]; norm_num
        have hfrac : (c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / D - 1) ^ 2) =
            (1 + t ^ 2) / (1 + ((y / D - 1) / c0Tilt) ^ 2) := by
          dsimp only [t]; field_simp [c0Tilt_pos.ne']
        have hsq : Real.sqrt ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / D - 1) ^ 2)) ≤
            (1 + 2 / c0Tilt) * Real.sqrt ((1 + t ^ 2) / (1 + (3 * t / D) ^ 2)) := by
          rw [hfrac]
          have h1 : (1 + t ^ 2) / (1 + ((y / D - 1) / c0Tilt) ^ 2) ≤
              (1 / (1 - 1 / c0Tilt)) * ((1 + t ^ 2) / (1 + (3 * t / D) ^ 2)) := by
            rw [div_mul_div_comm, one_mul]
            exact div_le_div_of_nonneg_left (by positivity) (mul_pos h1mc (by positivity)) hden_ge
          calc Real.sqrt ((1 + t ^ 2) / (1 + ((y / D - 1) / c0Tilt) ^ 2))
              ≤ Real.sqrt ((1 / (1 - 1 / c0Tilt)) * ((1 + t ^ 2) / (1 + (3 * t / D) ^ 2))) :=
                Real.sqrt_le_sqrt h1
            _ = Real.sqrt (1 / (1 - 1 / c0Tilt)) * Real.sqrt ((1 + t ^ 2) / (1 + (3 * t / D) ^ 2)) :=
                Real.sqrt_mul (by positivity) _
            _ ≤ (1 + 2 / c0Tilt) * Real.sqrt ((1 + t ^ 2) / (1 + (3 * t / D) ^ 2)) :=
                mul_le_mul_of_nonneg_right hinv_sqrt (Real.sqrt_nonneg _)
        calc (3 : ℝ) * (ReffTilt ^ (n + 1))⁻¹ * Real.sqrt ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / D - 1) ^ 2))
            ≤ (3 : ℝ) / (4 : ℝ) ^ (n + 1) * Real.sqrt ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / D - 1) ^ 2)) := by
              rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv4 (by norm_num)) (Real.sqrt_nonneg _)
          _ ≤ (3 : ℝ) / (4 : ℝ) ^ (n + 1) * ((1 + 2 / c0Tilt) * Real.sqrt ((1 + t ^ 2) / (1 + (3 * t / D) ^ 2))) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (1 + 2 / c0Tilt) * ((3 : ℝ) / (4 : ℝ) ^ (n + 1) * Real.sqrt ((1 + t ^ 2) / (1 + (3 * t / D) ^ 2))) := by ring
      calc _ ≤ ∑' n : ℕ, (1 + 2 / c0Tilt) * ((3 : ℝ) / (4 : ℝ) ^ (n + 1) *
              Real.sqrt ((1 + t ^ 2) / (1 + (3 * t / (2 : ℝ) ^ (n + 1)) ^ 2))) :=
            Summable.tsum_le_tsum hdom hs_sqrt ((summable_scalingF t).mul_left _)
        _ = (1 + 2 / c0Tilt) * scalingF t := tsum_mul_left
        _ ≤ (1 + 2 / c0Tilt) * (1 - 1 / 50000) :=
            mul_le_mul_of_nonneg_left (scalingF_le_regionB hlo (by linarith)) (by positivity)
        _ ≤ 1 - (185 / 100 : ℝ) * thetaTilt := by
            rw [hc0_eq, thetaTilt_eq]; norm_num
    · -- **Region C (`|t| > 100`, i.e. `Z := |z| > 100 c₀`):** dyadic split at `2^J ≤ 6 Z / c₀ < 2^(J+1)`!
      set Z : ℝ := |z|
      have hZ_gt : 100 * c0Tilt < Z := by
        have h1 : 100 < |t| := not_le.mp hRegB
        have : |t| = Z / c0Tilt := by dsimp only [t, Z]; rw [abs_div, abs_of_pos c0Tilt_pos]
        rw [this, lt_div_iff₀ c0Tilt_pos] at h1; linarith
      have hZ_pos : 0 < Z := by linarith [c0Tilt_pos]
      have hnum_le : Real.sqrt (c0Tilt ^ 2 + z ^ 2) ≤ Z + c0Tilt ^ 2 / (2 * Z) := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [← sq_abs z]
        have heq : (Z + c0Tilt ^ 2 / (2 * Z)) ^ 2 = c0Tilt ^ 2 + Z ^ 2 + (c0Tilt ^ 2 / (2 * Z)) ^ 2 := by
          field_simp [hZ_pos.ne']; ring
        rw [heq]; linarith [sq_nonneg (c0Tilt ^ 2 / (2 * Z))]
      have h6Zc : 2 ≤ 6 * Z / c0Tilt := by rw [le_div_iff₀ c0Tilt_pos]; linarith
      obtain ⟨J, hJ1, hJ_lo, hJ_hi⟩ := exists_pow_two_bracket h6Zc
      rw [← hs_sqrt.sum_add_tsum_nat_add J]
      -- Prefix `n < J`:
      have hpref : (∑ n ∈ Finset.range J,
          (3 : ℝ) * (ReffTilt ^ (n + 1))⁻¹ *
            Real.sqrt ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (n + 1) - 1) ^ 2))) ≤
          (∑ n ∈ Finset.range J, (2 / ReffTilt) ^ (n + 1)) +
          (2 / Z) * (∑ n ∈ Finset.range J, (4 / ReffTilt) ^ (n + 1)) +
          (c0Tilt ^ 2 / Z ^ 2) * (∑ n ∈ Finset.range J, (2 / ReffTilt) ^ (n + 1)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun n hn => ?_
        have hn_lt : n < J := Finset.mem_range.mp hn
        set D : ℝ := (2 : ℝ) ^ (n + 1)
        have hD_pos : 0 < D := by positivity
        have hD_ge2 : 2 ≤ D := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hD_le : D ≤ 6 * Z / c0Tilt :=
          (pow_le_pow_right₀ (by norm_num) (by omega : n + 1 ≤ J)).trans hJ_lo
        have hD_small : D ≤ Z / 100 := by
          have : 6 * Z / c0Tilt ≤ Z / 100 := by
            rw [div_le_div_iff₀ c0Tilt_pos (by norm_num), hc0_eq]; linarith
          exact hD_le.trans this
        have h3_small : 3 ≤ Z / 100 := by rw [hc0_eq] at hZ_gt; linarith
        have hy_abs : 3 * Z - 3 ≤ |y| := by
          rw [hy_eq]
          have h1 : |3 * z| - |2 + δs| ≤ |3 * z + (2 + δs)| := abs_sub_abs_le_abs_add (3 * z) (2 + δs)
          have h2 : |3 * z| = 3 * Z := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          have h3 : |2 + δs| ≤ 3 := by rw [abs_of_pos (by linarith)]; linarith
          have h4 : 3 * z + 2 + δs = 3 * z + (2 + δs) := by ring
          rw [h4]; linarith
        have hden_ge : (3 * Z - 3 - D) / D ≤ Real.sqrt (c0Tilt ^ 2 + (y / D - 1) ^ 2) := by
          have hpos_num : 0 < 3 * Z - 3 - D := by linarith
          have h1 : (3 * Z - 3 - D) / D ≤ |y / D - 1| := by
            have h2 : |y / D| - |1| ≤ |y / D - 1| := abs_sub_abs_le_abs_sub (y / D) 1
            rw [abs_div, abs_of_pos hD_pos, abs_one] at h2
            have h3 : (3 * Z - 3) / D ≤ |y| / D := div_le_div_of_nonneg_right hy_abs hD_pos.le
            have h4 : (3 * Z - 3 - D) / D = (3 * Z - 3) / D - 1 := by field_simp [hD_pos.ne']
            linarith
          rw [Real.le_sqrt (by positivity) (by positivity)]
          calc ((3 * Z - 3 - D) / D) ^ 2 ≤ |y / D - 1| ^ 2 :=
                sq_le_sq' (by linarith [abs_nonneg (y / D - 1), div_nonneg hpos_num.le hD_pos.le]) h1
            _ = (y / D - 1) ^ 2 := sq_abs _
            _ ≤ c0Tilt ^ 2 + (y / D - 1) ^ 2 := by nlinarith [sq_nonneg c0Tilt]
        have hsq : 3 * Real.sqrt ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / D - 1) ^ 2)) ≤
            D + 2 * D ^ 2 / Z + D * (c0Tilt ^ 2 / Z ^ 2) := by
          rw [Real.sqrt_div (by positivity)]
          have h2Z_le : 2 * Z ≤ 3 * Z - 3 - D := by linarith
          calc 3 * (Real.sqrt (c0Tilt ^ 2 + z ^ 2) / Real.sqrt (c0Tilt ^ 2 + (y / D - 1) ^ 2))
              ≤ 3 * ((Z + c0Tilt ^ 2 / (2 * Z)) / ((3 * Z - 3 - D) / D)) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div₀ (by positivity) hnum_le (div_pos (by linarith) hD_pos) hden_ge) (by norm_num)
            _ = D + D * (3 + D + 3 * c0Tilt ^ 2 / (2 * Z)) / (3 * Z - 3 - D) := by
                have hden_ne : 3 * Z - 3 - D ≠ 0 := by linarith
                rw [div_div_eq_mul_div, ← mul_div_assoc]
                have hnum : 3 * ((Z + c0Tilt ^ 2 / (2 * Z)) * D) =
                    D * (3 * Z - 3 - D) + D * (3 + D + 3 * c0Tilt ^ 2 / (2 * Z)) := by ring
                rw [hnum, add_div, mul_div_cancel_right₀ D hden_ne]
            _ ≤ D + D * (3 + D + 3 * c0Tilt ^ 2 / (2 * Z)) / (2 * Z) := by
                gcongr
            _ = D + D * (3 + D) / (2 * Z) + D * (3 / 4) * (c0Tilt ^ 2 / Z ^ 2) := by
                field_simp [hZ_pos.ne']; ring
            _ ≤ D + 2 * D ^ 2 / Z + D * (c0Tilt ^ 2 / Z ^ 2) := by
                have h1 : D * (3 + D) / (2 * Z) ≤ 2 * D ^ 2 / Z := by
                  have hD_q : D * (3 + D) ≤ 4 * D ^ 2 := by nlinarith
                  rw [div_le_div_iff₀ (by positivity) hZ_pos]; nlinarith
                have h2 : D * (3 / 4 : ℝ) * (c0Tilt ^ 2 / Z ^ 2) ≤ D * (c0Tilt ^ 2 / Z ^ 2) := by
                  have : 0 ≤ D * (c0Tilt ^ 2 / Z ^ 2) := by positivity
                  linarith
                linarith
        have hD2 : D ^ 2 = (4 : ℝ) ^ (n + 1) := by dsimp only [D]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
        calc (3 : ℝ) * (ReffTilt ^ (n + 1))⁻¹ * Real.sqrt ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / D - 1) ^ 2))
            = (ReffTilt ^ (n + 1))⁻¹ * (3 * Real.sqrt ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / D - 1) ^ 2))) := by ring
          _ ≤ (ReffTilt ^ (n + 1))⁻¹ * (D + 2 * D ^ 2 / Z + D * (c0Tilt ^ 2 / Z ^ 2)) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (2 / ReffTilt) ^ (n + 1) + (2 / Z) * (4 / ReffTilt) ^ (n + 1) +
              (c0Tilt ^ 2 / Z ^ 2) * (2 / ReffTilt) ^ (n + 1) := by
              rw [div_pow, div_pow, ← hD2]; field_simp [hReff_pos.ne', hZ_pos.ne']; dsimp only [D]; ring
      -- Tail `k ≥ 0` (`n = J + k`):
      have htail : (∑' k : ℕ,
          (3 : ℝ) * (ReffTilt ^ (k + J + 1))⁻¹ *
            Real.sqrt ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (k + J + 1) - 1) ^ 2))) ≤
          (3 / 4 : ℝ) * (2 / ReffTilt) ^ (J + 1) := by
        have hdom : ∀ k : ℕ,
            (3 : ℝ) * (ReffTilt ^ (k + J + 1))⁻¹ *
              Real.sqrt ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (k + J + 1) - 1) ^ 2)) ≤
            ((9 / 16 : ℝ) * (2 : ℝ) ^ (J + 1)) * (ReffTilt⁻¹) ^ (J + 1 + k) := by
          intro k
          have hsq : 3 * Real.sqrt ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (k + J + 1) - 1) ^ 2)) ≤
              (9 / 16 : ℝ) * (2 : ℝ) ^ (J + 1) := by
            rw [Real.sqrt_div (by positivity)]
            have hden : c0Tilt ≤ Real.sqrt (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (k + J + 1) - 1) ^ 2) := by
              calc c0Tilt = Real.sqrt (c0Tilt ^ 2) := (Real.sqrt_sq c0Tilt_pos.le).symm
                _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y / (2 : ℝ) ^ (k + J + 1) - 1)])
            have hnum2 : 3 * (Z + c0Tilt ^ 2 / (2 * Z)) ≤ (9 / 16 : ℝ) * (6 * Z) := by
              have hcZ : c0Tilt ^ 2 / (2 * Z) ≤ Z / 20000 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
              linarith
            calc 3 * (Real.sqrt (c0Tilt ^ 2 + z ^ 2) / Real.sqrt (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (k + J + 1) - 1) ^ 2))
                ≤ 3 * ((Z + c0Tilt ^ 2 / (2 * Z)) / c0Tilt) :=
                  mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum_le c0Tilt_pos hden) (by norm_num)
              _ = (3 * (Z + c0Tilt ^ 2 / (2 * Z))) / c0Tilt := by ring
              _ ≤ ((9 / 16 : ℝ) * (6 * Z)) / c0Tilt := div_le_div_of_nonneg_right hnum2 c0Tilt_pos.le
              _ = (9 / 16 : ℝ) * (6 * Z / c0Tilt) := by ring
              _ ≤ (9 / 16 : ℝ) * (2 : ℝ) ^ (J + 1) := by linarith
          rw [inv_pow, show J + 1 + k = k + J + 1 by omega]
          calc (3 : ℝ) * (ReffTilt ^ (k + J + 1))⁻¹ *
                Real.sqrt ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (k + J + 1) - 1) ^ 2))
              = (ReffTilt ^ (k + J + 1))⁻¹ *
                (3 * Real.sqrt ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (k + J + 1) - 1) ^ 2))) := by ring
            _ ≤ (ReffTilt ^ (k + J + 1))⁻¹ * ((9 / 16 : ℝ) * (2 : ℝ) ^ (J + 1)) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = _ := by ring
        have hs_rhs : Summable (fun k : ℕ => ((9 / 16 : ℝ) * (2 : ℝ) ^ (J + 1)) * (ReffTilt⁻¹) ^ (J + 1 + k)) := by
          have h1 := (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith : 1 < ReffTilt))).mul_left ((ReffTilt⁻¹) ^ (J + 1))
          exact (h1.congr fun k => (pow_add _ _ _).symm).mul_left _
        calc _ ≤ ∑' k : ℕ, ((9 / 16 : ℝ) * (2 : ℝ) ^ (J + 1)) * (ReffTilt⁻¹) ^ (J + 1 + k) :=
              Summable.tsum_le_tsum hdom ((summable_nat_add_iff J).mpr hs_sqrt) hs_rhs
          _ = ((9 / 16 : ℝ) * (2 : ℝ) ^ (J + 1)) * ((ReffTilt⁻¹) ^ (J + 1) / (1 - ReffTilt⁻¹)) := by
              rw [tsum_mul_left, tsum_geom_from (by positivity) (inv_lt_one_of_one_lt₀ (by linarith : 1 < ReffTilt))]
          _ = ((9 / 16 : ℝ) * (ReffTilt / (ReffTilt - 1))) * (2 / ReffTilt) ^ (J + 1) := by
              rw [div_pow, inv_pow]; field_simp [hReff_pos.ne', (show ReffTilt - 1 ≠ 0 by linarith)]
          _ ≤ (3 / 4 : ℝ) * (2 / ReffTilt) ^ (J + 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have : ReffTilt / (ReffTilt - 1) ≤ 4 / 3 := by rw [div_le_iff₀ (by linarith)]; linarith
              linarith
      -- Combine prefix + tail using exact `∑_{n < J} (2/Reff)^(n+1)`!
      have h2R_lt1 : 2 / ReffTilt < 1 := (div_lt_one hReff_pos).mpr (by linarith)
      have hs2R : Summable (fun n : ℕ => (2 / ReffTilt) ^ (n + 1)) := by
        simpa [pow_succ'] using (summable_geometric_of_lt_one (by positivity) h2R_lt1).mul_left (2 / ReffTilt)
      have h2R_le1 : (∑ n ∈ Finset.range J, (2 / ReffTilt) ^ (n + 1)) ≤ 1 := by
        calc (∑ n ∈ Finset.range J, (2 / ReffTilt) ^ (n + 1))
            ≤ ∑' n : ℕ, (2 / ReffTilt) ^ (n + 1) := hs2R.sum_le_tsum (Finset.range J) (fun _ _ => by positivity)
          _ = 2 / (ReffTilt - 2) := by
              rw [tsum_geom_succ (by positivity) h2R_lt1]
              field_simp [hReff_pos.ne', (show ReffTilt - 2 ≠ 0 by linarith)]
          _ ≤ 1 := by linarith [two_div_Reff_sub_two_le, thetaTilt_pos]
      have h2R_eq : (∑ n ∈ Finset.range J, (2 / ReffTilt) ^ (n + 1)) =
          2 / (ReffTilt - 2) - (ReffTilt / (ReffTilt - 2)) * (2 / ReffTilt) ^ (J + 1) := by
        have hsplit := hs2R.sum_add_tsum_nat_add J
        have htot : (∑' n : ℕ, (2 / ReffTilt) ^ (n + 1)) = 2 / (ReffTilt - 2) := by
          rw [tsum_geom_succ (by positivity) h2R_lt1]
          field_simp [hReff_pos.ne', (show ReffTilt - 2 ≠ 0 by linarith)]
        have htl : (∑' k : ℕ, (2 / ReffTilt) ^ (k + J + 1)) = (ReffTilt / (ReffTilt - 2)) * (2 / ReffTilt) ^ (J + 1) := by
          have heq : (fun k : ℕ => (2 / ReffTilt) ^ (k + J + 1)) = fun k => (2 / ReffTilt) ^ (J + 1 + k) := by
            ext k; congr 1; omega
          rw [heq, tsum_geom_from (by positivity) h2R_lt1 J]
          field_simp [hReff_pos.ne', (show ReffTilt - 2 ≠ 0 by linarith)]
        linarith
      have hReff_sub_ge : (5 / 3 : ℝ) ≤ ReffTilt / (ReffTilt - 2) := by
        rw [le_div_iff₀ (by linarith)]
        have : ReffTilt ≤ 5 := by linarith [ReffTilt_le, thetaTilt_le]
        linarith
      have hcomb : (∑ n ∈ Finset.range J,
            (3 : ℝ) * (ReffTilt ^ (n + 1))⁻¹ *
              Real.sqrt ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (n + 1) - 1) ^ 2))) +
          (∑' k : ℕ,
            (3 : ℝ) * (ReffTilt ^ (k + J + 1))⁻¹ *
              Real.sqrt ((c0Tilt ^ 2 + z ^ 2) / (c0Tilt ^ 2 + (y / (2 : ℝ) ^ (k + J + 1) - 1) ^ 2))) ≤
          2 / (ReffTilt - 2) - (1 / 2 : ℝ) * (2 / ReffTilt) ^ (J + 1) +
          (2 / Z) * (∑ n ∈ Finset.range J, (4 / ReffTilt) ^ (n + 1)) + c0Tilt ^ 2 / Z ^ 2 := by
        have hc2_le : (c0Tilt ^ 2 / Z ^ 2) * (∑ n ∈ Finset.range J, (2 / ReffTilt) ^ (n + 1)) ≤ c0Tilt ^ 2 / Z ^ 2 :=
          mul_le_of_le_one_right (by positivity) h2R_le1
        have hneg : (5 / 3 : ℝ) * (2 / ReffTilt) ^ (J + 1) ≤ (ReffTilt / (ReffTilt - 2)) * (2 / ReffTilt) ^ (J + 1) :=
          mul_le_mul_of_nonneg_right hReff_sub_ge (by positivity)
        linarith [show (0 : ℝ) ≤ (2 / ReffTilt) ^ (J + 1) by positivity]
      refine hcomb.trans ?_
      by_cases hZ_big : 100 / thetaTilt ^ 2 ≤ Z
      · -- Subcase C1 (`Z ≥ 100 / θ^2`): drop negative term!
        have h4R_lt1 : 4 / ReffTilt < 1 := (div_lt_one hReff_pos).mpr hReff_gt4
        have hs4R : Summable (fun n : ℕ => (4 / ReffTilt) ^ (n + 1)) := by
          simpa [pow_succ'] using (summable_geometric_of_lt_one (by positivity) h4R_lt1).mul_left (4 / ReffTilt)
        have hsum4R : (∑ n ∈ Finset.range J, (4 / ReffTilt) ^ (n + 1)) ≤ 1 / thetaTilt := by
          calc _ ≤ ∑' n : ℕ, (4 / ReffTilt) ^ (n + 1) :=
                hs4R.sum_le_tsum (Finset.range J) (fun _ _ => by positivity)
            _ = 4 / (ReffTilt - 4) := by
                rw [tsum_geom_succ (by positivity) h4R_lt1]
                field_simp [hReff_pos.ne', (show ReffTilt - 4 ≠ 0 by linarith)]
            _ ≤ 1 / thetaTilt := by
                rw [div_le_div_iff₀ (by linarith) thetaTilt_pos]
                have := ReffTilt_ge
                have : 0 ≤ (kappaTilt / 2) * thetaTilt := by have := kappaTilt_pos; have := thetaTilt_pos; positivity
                linarith
        have herr1 : (2 / Z) * (∑ n ∈ Finset.range J, (4 / ReffTilt) ^ (n + 1)) ≤ (2 / 100 : ℝ) * thetaTilt := by
          have hth := thetaTilt_pos
          have hZ_inv : 2 / Z ≤ 2 * thetaTilt ^ 2 / 100 := by
            rw [div_le_div_iff₀ hZ_pos (by norm_num)]
            have : 100 ≤ Z * thetaTilt ^ 2 := (div_le_iff₀ (by positivity)).mp hZ_big
            linarith
          calc (2 / Z) * (∑ n ∈ Finset.range J, (4 / ReffTilt) ^ (n + 1))
              ≤ (2 * thetaTilt ^ 2 / 100) * (1 / thetaTilt) :=
                mul_le_mul hZ_inv hsum4R (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
            _ = (2 / 100 : ℝ) * thetaTilt := by field_simp [thetaTilt_pos.ne']
        have herr2 : c0Tilt ^ 2 / Z ^ 2 ≤ (2 / 100 : ℝ) * thetaTilt := by
          have hth := thetaTilt_pos
          have hZ2 : (100 / thetaTilt ^ 2) ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ (by positivity) hZ_big 2
          calc c0Tilt ^ 2 / Z ^ 2 ≤ c0Tilt ^ 2 / (100 / thetaTilt ^ 2) ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hZ2
            _ ≤ (2 / 100 : ℝ) * thetaTilt := by rw [hc0_eq, thetaTilt_eq]; norm_num
        have hneg0 : 0 ≤ (1 / 2 : ℝ) * (2 / ReffTilt) ^ (J + 1) := by positivity
        linarith only [hcomb, herr1, herr2, hneg0, two_div_Reff_sub_two_le, thetaTilt_pos]
      · -- Subcase C2 (`100 c₀ < Z < 100 / θ^2`): `J ≤ 125 ≪ c₀`, negative term crushes errors!
        have hZ_lt : Z < 100 / thetaTilt ^ 2 := not_le.mp hZ_big
        have hJ_le : J ≤ 125 := by
          by_contra hgt
          have h126 : 126 ≤ J := by omega
          have h2_126 : (2 : ℝ) ^ 126 ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) h126
          have hlt_bound : 6 * Z / c0Tilt < (2 : ℝ) ^ 126 := by
            calc 6 * Z / c0Tilt < 6 * (100 / thetaTilt ^ 2) / c0Tilt := by gcongr
              _ < (2 : ℝ) ^ 126 := by rw [hc0_eq, thetaTilt_eq]; norm_num
          linarith
        have hsum4R : (∑ n ∈ Finset.range J, (4 / ReffTilt) ^ (n + 1)) ≤ 125 := by
          calc (∑ n ∈ Finset.range J, (4 / ReffTilt) ^ (n + 1))
              ≤ ∑ _n ∈ Finset.range J, (1 : ℝ) := Finset.sum_le_sum fun n _ =>
                pow_le_one₀ (by positivity) ((div_le_one hReff_pos).mpr hReff_gt4.le)
            _ = (J : ℝ) := by simp
            _ ≤ 125 := by exact_mod_cast hJ_le
        have hpow_ge : c0Tilt / (24 * Z) ≤ (2 / ReffTilt) ^ (J + 1) := by
          have hsplit : (2 / ReffTilt) ^ (J + 1) = ((2 : ℝ) ^ (J + 1))⁻¹ * (4 / ReffTilt) ^ (J + 1) := by
            rw [div_pow, div_pow, show (4 : ℝ) ^ (J + 1) = (2 : ℝ) ^ (J + 1) * (2 : ℝ) ^ (J + 1) by
              rw [← mul_pow]; norm_num]
            field_simp [(by positivity : (2 : ℝ) ^ (J + 1) ≠ 0), hReff_pos.ne']
          have hinv2 : c0Tilt / (12 * Z) ≤ ((2 : ℝ) ^ (J + 1))⁻¹ := by
            rw [div_le_iff₀ (by positivity)]
            have h2J1 : (2 : ℝ) ^ (J + 1) ≤ 12 * Z / c0Tilt := by
              calc (2 : ℝ) ^ (J + 1) = (2 : ℝ) ^ J * 2 := pow_succ _ _
                _ ≤ (6 * Z / c0Tilt) * 2 := by linarith
                _ = 12 * Z / c0Tilt := by ring
            calc c0Tilt = c0Tilt * ((2 : ℝ) ^ (J + 1) * ((2 : ℝ) ^ (J + 1))⁻¹) := by
                  rw [mul_inv_cancel₀ (by positivity), mul_one]
              _ = (c0Tilt * (2 : ℝ) ^ (J + 1)) * ((2 : ℝ) ^ (J + 1))⁻¹ := by ring
              _ ≤ (12 * Z) * ((2 : ℝ) ^ (J + 1))⁻¹ := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  have := (le_div_iff₀ c0Tilt_pos).mp h2J1; linarith
              _ = ((2 : ℝ) ^ (J + 1))⁻¹ * (12 * Z) := mul_comm _ _
          rw [hsplit]
          calc c0Tilt / (24 * Z) = (c0Tilt / (12 * Z)) * (1 / 2) := by ring
            _ ≤ ((2 : ℝ) ^ (J + 1))⁻¹ * (4 / ReffTilt) ^ (J + 1) :=
                mul_le_mul hinv2 (four_div_Reff_pow_ge_half (by omega)) (by norm_num) (by positivity)
        have herr1 : (2 / Z) * (∑ n ∈ Finset.range J, (4 / ReffTilt) ^ (n + 1)) ≤ c0Tilt / (1000 * Z) := by
          calc (2 / Z) * (∑ n ∈ Finset.range J, (4 / ReffTilt) ^ (n + 1))
              ≤ (2 / Z) * 125 := mul_le_mul_of_nonneg_left hsum4R (by positivity)
            _ = 250 / Z := by ring
            _ ≤ c0Tilt / (1000 * Z) := by
                rw [hc0_eq, div_le_div_iff₀ hZ_pos (by positivity)]; linarith
        have herr2 : c0Tilt ^ 2 / Z ^ 2 ≤ c0Tilt / (100 * Z) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hcZ : c0Tilt * (100 * c0Tilt) ≤ c0Tilt * Z := mul_le_mul_of_nonneg_left hZ_gt.le c0Tilt_pos.le
          have hcZ2 : c0Tilt * (100 * c0Tilt) * Z ≤ c0Tilt * Z * Z := mul_le_mul_of_nonneg_right hcZ hZ_pos.le
          linarith only [hcZ2]
        have hcrush : c0Tilt / (1000 * Z) + c0Tilt / (100 * Z) ≤ (1 / 2 : ℝ) * (c0Tilt / (24 * Z)) := by
          have hposZ : 0 < c0Tilt / Z := div_pos c0Tilt_pos hZ_pos
          have heq1 : c0Tilt / (1000 * Z) = (1 / 1000 : ℝ) * (c0Tilt / Z) := by ring
          have heq2 : c0Tilt / (100 * Z) = (1 / 100 : ℝ) * (c0Tilt / Z) := by ring
          have heq3 : (1 / 2 : ℝ) * (c0Tilt / (24 * Z)) = (1 / 48 : ℝ) * (c0Tilt / Z) := by ring
          linarith only [hposZ, heq1, heq2, heq3]
        linarith only [hcomb, herr1, herr2, hcrush, hpow_ge, two_div_Reff_sub_two_le, thetaTilt_pos]

/-- **Unified 3-Region Analytic Contraction for `s' = 0`** (`B ≥ 2`):
    `exp((33/20) θ) * ∑_{b ≥ 1} 3 RTilt^{-b} psi0Tilt(3 B / 2^b) ≤ rhoTilt * psi0Tilt(B)`! -/
lemma unified_zero_contraction (B : ℝ) (hB : 2 ≤ B) :
    Real.exp ((33 / 20 : ℝ) * thetaTilt) *
      (∑' n : ℕ, (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ *
        psi0Tilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (n + 1))) ≤
    rhoTilt * psi0Tilt c0Tilt gammaTilt B := by
  have hpsi_pos : 0 < psi0Tilt c0Tilt gammaTilt B := psi0Tilt_pos c0Tilt_pos gammaTilt B
  have hReff_gt4 : 4 < ReffTilt := ReffTilt_gt_four
  have hReff_pos : 0 < ReffTilt := by linarith
  have hc0_eq : c0Tilt = (10 : ℝ) ^ 9 := c0Tilt_eq
  have hB_pos : 0 < B := by linarith
  suffices hM : (∑' n : ℕ, (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ *
      psi0Tilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (n + 1)) / psi0Tilt c0Tilt gammaTilt B) ≤
      1 - (185 / 100 : ℝ) * thetaTilt by
    have hexp := exp_alpha_theta_le
    have hM_mul : (∑' n : ℕ, (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ *
        psi0Tilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (n + 1))) ≤
        (1 - (185 / 100 : ℝ) * thetaTilt) * psi0Tilt c0Tilt gammaTilt B := by
      rwa [← div_le_iff₀ hpsi_pos, ← tsum_div_const]
    have hprod : Real.exp ((33 / 20 : ℝ) * thetaTilt) * (1 - (185 / 100 : ℝ) * thetaTilt) ≤ rhoTilt := by
      rw [rhoTilt_eq]
      have h1 : (1 + (17 / 10 : ℝ) * thetaTilt) * (1 - (185 / 100 : ℝ) * thetaTilt) ≤ 1 - thetaTilt / 10 := by
        nlinarith [thetaTilt_pos, thetaTilt_le]
      have h2 := mul_le_mul_of_nonneg_right hexp (by linarith [thetaTilt_le] : 0 ≤ 1 - (185 / 100 : ℝ) * thetaTilt)
      linarith
    calc Real.exp ((33 / 20 : ℝ) * thetaTilt) *
          (∑' n : ℕ, (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * psi0Tilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (n + 1)))
        ≤ Real.exp ((33 / 20 : ℝ) * thetaTilt) * ((1 - (185 / 100 : ℝ) * thetaTilt) * psi0Tilt c0Tilt gammaTilt B) :=
          mul_le_mul_of_nonneg_left hM_mul (Real.exp_pos _).le
      _ = (Real.exp ((33 / 20 : ℝ) * thetaTilt) * (1 - (185 / 100 : ℝ) * thetaTilt)) * psi0Tilt c0Tilt gammaTilt B := by ring
      _ ≤ rhoTilt * psi0Tilt c0Tilt gammaTilt B := mul_le_mul_of_nonneg_right hprod hpsi_pos.le
  have hterm_red : ∀ n : ℕ,
      (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * psi0Tilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (n + 1)) / psi0Tilt c0Tilt gammaTilt B ≤
      (3 : ℝ) * (ReffTilt ^ (n + 1))⁻¹ *
        Real.sqrt ((c0Tilt ^ 2 + (B + 1) ^ 2) / (c0Tilt ^ 2 + (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2)) := by
    intro n
    have hA : 0 < c0Tilt ^ 2 + (B + 1) ^ 2 := by positivity
    have hD_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    have hB' : 0 < c0Tilt ^ 2 + (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2 := by positivity
    have hpsi_ratio : psi0Tilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (n + 1)) / psi0Tilt c0Tilt gammaTilt B =
        ((c0Tilt ^ 2 + (B + 1) ^ 2) / (c0Tilt ^ 2 + (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2)) ^ (gammaTilt / 2) := by
      unfold psi0Tilt
      rw [abs_of_pos (div_pos (by linarith) hD_pos), abs_of_pos hB_pos,
          Real.rpow_neg hB'.le, Real.rpow_neg hA.le, inv_div_inv, ← Real.div_rpow hA.le hB'.le]
    have hbound : c0Tilt ^ 2 + (B + 1) ^ 2 ≤ 4 * (4 : ℝ) ^ (n + 1) * (c0Tilt ^ 2 + (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2) := by
      set D : ℝ := (2 : ℝ) ^ (n + 1)
      have hD_ge2 : 2 ≤ D := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hD2 : D ^ 2 = (4 : ℝ) ^ (n + 1) := by dsimp only [D]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hident : 3 * (B + 1) = D * (3 * B / D + 1) + (3 - D) := by field_simp [hD_pos.ne']; ring
      have hsq : 9 * (B + 1) ^ 2 ≤ 2 * D ^ 2 * (3 * B / D + 1) ^ 2 + 2 * (3 - D) ^ 2 := by
        have : (3 * (B + 1)) ^ 2 = 9 * (B + 1) ^ 2 := by ring
        rw [← this, hident]; nlinarith [sq_nonneg (D * (3 * B / D + 1) - (3 - D))]
      have hDerr : (3 - D) ^ 2 ≤ D ^ 2 := by nlinarith
      rw [← hD2]
      nlinarith [sq_nonneg (3 * B / D + 1), show (4 : ℝ) ≤ c0Tilt ^ 2 by rw [hc0_eq]; norm_num]
    have hrpow := rpow_gammaTilt_half_le hA hB' (Nat.succ_pos n) hbound
    rw [mul_div_assoc, hpsi_ratio]
    calc (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * ((c0Tilt ^ 2 + (B + 1) ^ 2) / (c0Tilt ^ 2 + (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2)) ^ (gammaTilt / 2)
        ≤ (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * (((2 : ℝ) ^ (2 * deltaTilt)) ^ (n + 1) *
            Real.sqrt ((c0Tilt ^ 2 + (B + 1) ^ 2) / (c0Tilt ^ 2 + (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2))) :=
          mul_le_mul_of_nonneg_left hrpow (by have := RTilt_pos; positivity)
      _ = _ := by rw [ReffTilt_eq, div_pow, inv_div, div_eq_mul_inv]; ring
  have hs_orig : Summable (fun n : ℕ =>
      (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * psi0Tilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (n + 1)) / psi0Tilt c0Tilt gammaTilt B) := by
    have hRgt1 : 1 < RTilt := RTilt_gt_one
    have hg : Summable (fun n : ℕ => (3 * c0Tilt ^ (-gammaTilt) / psi0Tilt c0Tilt gammaTilt B) * (RTilt⁻¹) ^ (n + 1)) := by
      have := (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hRgt1)).mul_left RTilt⁻¹
      exact (this.congr fun n => by rw [pow_succ']).mul_left _
    refine Summable.of_nonneg_of_le (fun n =>
      div_nonneg (mul_nonneg (by positivity) (psi0Tilt_pos c0Tilt_pos _ _).le) hpsi_pos.le) (fun n => ?_) hg
    rw [inv_pow]
    have hpsi_ub : psi0Tilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (n + 1)) ≤ c0Tilt ^ (-gammaTilt) := by
      unfold psi0Tilt
      rw [Real.rpow_neg (by positivity), Real.rpow_neg c0Tilt_pos.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos c0Tilt_pos gammaTilt) ?_
      calc c0Tilt ^ gammaTilt = (c0Tilt ^ 2) ^ (gammaTilt / 2) := by
            rw [← Real.rpow_natCast c0Tilt 2, ← Real.rpow_mul c0Tilt_pos.le]; congr 1; ring
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg (|3 * B / (2 : ℝ) ^ (n + 1)| + 1)]) (by linarith [gammaTilt_gt_one])
    calc (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * psi0Tilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (n + 1)) / psi0Tilt c0Tilt gammaTilt B
        ≤ (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * c0Tilt ^ (-gammaTilt) / psi0Tilt c0Tilt gammaTilt B :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpsi_ub (by positivity)) hpsi_pos.le
      _ = _ := by ring
  have hs_sqrt : Summable (fun n : ℕ =>
      (3 : ℝ) * (ReffTilt ^ (n + 1))⁻¹ *
        Real.sqrt ((c0Tilt ^ 2 + (B + 1) ^ 2) / (c0Tilt ^ 2 + (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2))) := by
    have hg : Summable (fun n : ℕ => (3 * Real.sqrt (c0Tilt ^ 2 + (B + 1) ^ 2) / c0Tilt) * (ReffTilt⁻¹) ^ (n + 1)) := by
      have := (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith : 1 < ReffTilt))).mul_left ReffTilt⁻¹
      exact (this.congr fun n => by rw [pow_succ']).mul_left _
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hg
    rw [inv_pow]
    have hsq : Real.sqrt ((c0Tilt ^ 2 + (B + 1) ^ 2) / (c0Tilt ^ 2 + (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2)) ≤
        Real.sqrt (c0Tilt ^ 2 + (B + 1) ^ 2) / c0Tilt := by
      rw [Real.sqrt_div (by positivity)]
      refine div_le_div_of_nonneg_left (Real.sqrt_nonneg _) c0Tilt_pos ?_
      calc c0Tilt = Real.sqrt (c0Tilt ^ 2) := (Real.sqrt_sq c0Tilt_pos.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (3 * B / (2 : ℝ) ^ (n + 1) + 1)])
    calc (3 : ℝ) * (ReffTilt ^ (n + 1))⁻¹ * Real.sqrt ((c0Tilt ^ 2 + (B + 1) ^ 2) / (c0Tilt ^ 2 + (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2))
        ≤ (3 : ℝ) * (ReffTilt ^ (n + 1))⁻¹ * (Real.sqrt (c0Tilt ^ 2 + (B + 1) ^ 2) / c0Tilt) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by ring
  refine (Summable.tsum_le_tsum hterm_red hs_orig hs_sqrt).trans ?_
  by_cases hRegA : B ≤ c0Tilt / 20
  · -- **Region A (`2 ≤ B ≤ c₀ / 20`):** `sqrt_div_taylor_le` + `regionA_quad0_le`!
    have h4dom : ∀ n : ℕ,
        (3 : ℝ) * (ReffTilt ^ (n + 1))⁻¹ *
          Real.sqrt ((c0Tilt ^ 2 + (B + 1) ^ 2) / (c0Tilt ^ 2 + (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2)) ≤
        (3 : ℝ) / (4 : ℝ) ^ (n + 1) *
          (1 + ((B + 1) ^ 2 - (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2) / (2 * c0Tilt ^ 2) +
            81 * B ^ 4 / (2 * c0Tilt ^ 4)) := by
      intro n
      have hinv4 : (ReffTilt ^ (n + 1))⁻¹ ≤ ((4 : ℝ) ^ (n + 1))⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hReff_gt4.le _)
      have hfrac : (c0Tilt ^ 2 + (B + 1) ^ 2) / (c0Tilt ^ 2 + (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2) =
          (1 + (B + 1) ^ 2 / c0Tilt ^ 2) / (1 + (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2 / c0Tilt ^ 2) := by
        field_simp [c0Tilt_pos.ne']
      have htay := sqrt_div_taylor_le (A := (B + 1) ^ 2 / c0Tilt ^ 2)
        (B := (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2 / c0Tilt ^ 2) (by positivity) (by positivity)
      have hD_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hB_le : (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2 ≤ 9 * B ^ 2 := by
        have h1 : 3 * B / (2 : ℝ) ^ (n + 1) ≤ (3 / 2 : ℝ) * B := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        have hnn : 0 ≤ 3 * B / (2 : ℝ) ^ (n + 1) := by positivity
        nlinarith
      have hB2 : ((3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2 / c0Tilt ^ 2) ^ 2 / 2 ≤ 81 * B ^ 4 / (2 * c0Tilt ^ 4) := by
        rw [div_pow, div_div, show (c0Tilt ^ 2) ^ 2 * 2 = 2 * c0Tilt ^ 4 by ring]
        refine div_le_div_of_nonneg_right ?_ (by have := c0Tilt_pos; positivity)
        have := pow_le_pow_left₀ (sq_nonneg _) hB_le 2
        linarith [show (9 * B ^ 2) ^ 2 = 81 * B ^ 4 by ring]
      calc _ ≤ (3 : ℝ) / (4 : ℝ) ^ (n + 1) *
              Real.sqrt ((c0Tilt ^ 2 + (B + 1) ^ 2) / (c0Tilt ^ 2 + (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2)) := by
            rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv4 (by norm_num)) (Real.sqrt_nonneg _)
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [hfrac]
            have hdiff : ((B + 1) ^ 2 / c0Tilt ^ 2 - (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2 / c0Tilt ^ 2) / 2 =
                ((B + 1) ^ 2 - (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2) / (2 * c0Tilt ^ 2) := by ring
            linarith
    have hs4 : Summable (fun n : ℕ => (3 : ℝ) / (4 : ℝ) ^ (n + 1)) :=
      ((summable_geom_succ (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left 3).congr fun n => by
        rw [one_div, inv_pow, div_eq_mul_inv]
    have hsum4 : (∑' n : ℕ, (3 : ℝ) / (4 : ℝ) ^ (n + 1)) = 1 := by
      have heq : (fun n : ℕ => (3 : ℝ) / (4 : ℝ) ^ (n + 1)) = fun n => 3 * (1 / 4 : ℝ) ^ (n + 1) := by
        ext n; rw [one_div, inv_pow, div_eq_mul_inv]
      rw [heq, tsum_mul_left, tsum_geom_succ (by norm_num) (by norm_num)]; norm_num
    have hs_quad : Summable (fun n : ℕ => (3 : ℝ) / (4 : ℝ) ^ (n + 1) *
        ((B + 1) ^ 2 - (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2)) := by
      have hs4' : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ (n + 1)) := summable_geom_succ (by norm_num) (by norm_num)
      have hs8 : Summable (fun n : ℕ => (1 / 8 : ℝ) ^ (n + 1)) := summable_geom_succ (by norm_num) (by norm_num)
      have hs16 : Summable (fun n : ℕ => (1 / 16 : ℝ) ^ (n + 1)) := summable_geom_succ (by norm_num) (by norm_num)
      refine (((hs4'.mul_left (3 * (B ^ 2 + 2 * B))).add (hs8.mul_left (-18 * B))).add
        (hs16.mul_left (-27 * B ^ 2))).congr fun n => ?_
      have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      have h4 : (4 : ℝ) ^ (n + 1) = ((2 : ℝ) ^ (n + 1)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h8 : (8 : ℝ) ^ (n + 1) = ((2 : ℝ) ^ (n + 1)) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h16 : (16 : ℝ) ^ (n + 1) = ((2 : ℝ) ^ (n + 1)) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      simp only [one_div, inv_pow, h4, h8, h16]; field_simp [h2]; ring
    have hs_rhs : Summable (fun n : ℕ => (3 : ℝ) / (4 : ℝ) ^ (n + 1) *
        (1 + ((B + 1) ^ 2 - (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2) / (2 * c0Tilt ^ 2) +
          81 * B ^ 4 / (2 * c0Tilt ^ 4))) := by
      refine ((hs4.mul_right (1 + 81 * B ^ 4 / (2 * c0Tilt ^ 4))).add
        (hs_quad.mul_right (1 / (2 * c0Tilt ^ 2)))).congr fun n => by ring
    have htsum_rhs : (∑' n : ℕ, (3 : ℝ) / (4 : ℝ) ^ (n + 1) *
        (1 + ((B + 1) ^ 2 - (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2) / (2 * c0Tilt ^ 2) +
          81 * B ^ 4 / (2 * c0Tilt ^ 4))) =
        (1 + 81 * B ^ 4 / (2 * c0Tilt ^ 4)) +
        (∑' n : ℕ, (3 : ℝ) / (4 : ℝ) ^ (n + 1) *
          ((B + 1) ^ 2 - (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2)) / (2 * c0Tilt ^ 2) := by
      have heq : (fun n : ℕ => (3 : ℝ) / (4 : ℝ) ^ (n + 1) *
          (1 + ((B + 1) ^ 2 - (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2) / (2 * c0Tilt ^ 2) +
            81 * B ^ 4 / (2 * c0Tilt ^ 4))) =
          fun n => ((3 : ℝ) / (4 : ℝ) ^ (n + 1)) * (1 + 81 * B ^ 4 / (2 * c0Tilt ^ 4)) +
            ((3 : ℝ) / (4 : ℝ) ^ (n + 1) *
              ((B + 1) ^ 2 - (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2)) * (1 / (2 * c0Tilt ^ 2)) := by
        ext n; ring
      rw [heq, Summable.tsum_add (hs4.mul_right _) (hs_quad.mul_right _),
          tsum_mul_right, tsum_mul_right, hsum4, one_mul, mul_one_div]
    calc _ ≤ _ := Summable.tsum_le_tsum h4dom hs_sqrt hs_rhs
      _ = _ := htsum_rhs
      _ ≤ 1 + 81 * B ^ 4 / (2 * c0Tilt ^ 4) + (-(4 / 5 : ℝ) * B ^ 2 - 8 / 7) / (2 * c0Tilt ^ 2) := by
          gcongr; exact regionA_quad0_le B hB
      _ ≤ 1 - (4 / 7 : ℝ) / c0Tilt ^ 2 := by
          have hB4 : 81 * B ^ 4 / (2 * c0Tilt ^ 4) ≤ (2 / 5 : ℝ) * (B ^ 2 / c0Tilt ^ 2) := by
            have h1 : 81 * B ^ 4 / (2 * c0Tilt ^ 4) = ((81 / 2 : ℝ) * (B ^ 2 / c0Tilt ^ 2)) * (B ^ 2 / c0Tilt ^ 2) := by ring
            have h2 : B ^ 2 / c0Tilt ^ 2 ≤ 1 / 400 := by
              rw [div_le_iff₀ (pow_pos c0Tilt_pos 2)]; nlinarith
            rw [h1]; nlinarith [div_nonneg (sq_nonneg B) (sq_nonneg c0Tilt)]
          have hlin : (-(4 / 5 : ℝ) * B ^ 2 - 8 / 7) / (2 * c0Tilt ^ 2) =
              -(2 / 5 : ℝ) * (B ^ 2 / c0Tilt ^ 2) - (4 / 7 : ℝ) / c0Tilt ^ 2 := by ring
          linarith only [hB4, hlin]
      _ ≤ 1 - (185 / 100 : ℝ) * thetaTilt := by rw [hc0_eq, thetaTilt_eq]; norm_num
  · by_cases hRegB : B ≤ 100 * c0Tilt
    · -- **Region B (`c₀ / 20 < B ≤ 100 c₀`):** shift perturbation + `scalingF_le_regionB`!
      set t : ℝ := (B + 1) / c0Tilt
      have ht_lo : (1 / 20 : ℝ) ≤ |t| := by
        rw [abs_of_pos (by positivity)]; dsimp only [t]; rw [le_div_iff₀ c0Tilt_pos]
        have := not_le.mp hRegA; linarith
      have ht_hi : |t| ≤ 101 := by
        rw [abs_of_pos (by positivity)]; dsimp only [t]; rw [div_le_iff₀ c0Tilt_pos]
        rw [hc0_eq] at hRegB ⊢; linarith
      have hdom : ∀ n : ℕ,
          (3 : ℝ) * (ReffTilt ^ (n + 1))⁻¹ *
            Real.sqrt ((c0Tilt ^ 2 + (B + 1) ^ 2) / (c0Tilt ^ 2 + (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2)) ≤
          (1 + 2 / c0Tilt) * ((3 : ℝ) / (4 : ℝ) ^ (n + 1) *
            Real.sqrt ((1 + t ^ 2) / (1 + (3 * t / (2 : ℝ) ^ (n + 1)) ^ 2))) := by
        intro n
        have hinv4 : (ReffTilt ^ (n + 1))⁻¹ ≤ ((4 : ℝ) ^ (n + 1))⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hReff_gt4.le _)
        set D : ℝ := (2 : ℝ) ^ (n + 1)
        have hD_ge2 : 2 ≤ D := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hDne : D ≠ 0 := by linarith
        set e : ℝ := (1 - 3 / D) / c0Tilt
        have he_abs : |e| ≤ 1 / c0Tilt := by
          dsimp only [e]; rw [abs_div, abs_of_pos c0Tilt_pos]
          refine div_le_div_of_nonneg_right ?_ c0Tilt_pos.le
          rw [abs_le]
          have h1 : 0 ≤ 3 / D := by positivity
          have h2 : 3 / D ≤ 3 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          constructor <;> linarith
        have hshift : (3 * B / D + 1) / c0Tilt = 3 * t / D + e := by
          dsimp only [t, e]; field_simp [hDne, c0Tilt_pos.ne']; ring
        have hden_ge : (1 - 1 / c0Tilt) * (1 + (3 * t / D) ^ 2) ≤ 1 + ((3 * B / D + 1) / c0Tilt) ^ 2 := by
          rw [hshift]
          exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans (one_add_shift_sq_ge (3 * t / D) e)
        have h1mc : 0 < 1 - 1 / c0Tilt := by rw [hc0_eq]; norm_num
        have hinv_sqrt : Real.sqrt (1 / (1 - 1 / c0Tilt)) ≤ 1 + 2 / c0Tilt := by
          rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩; rw [div_le_iff₀ h1mc, hc0_eq]; norm_num
        have hfrac : (c0Tilt ^ 2 + (B + 1) ^ 2) / (c0Tilt ^ 2 + (3 * B / D + 1) ^ 2) =
            (1 + t ^ 2) / (1 + ((3 * B / D + 1) / c0Tilt) ^ 2) := by
          dsimp only [t]; field_simp [c0Tilt_pos.ne']
        have hsq : Real.sqrt ((c0Tilt ^ 2 + (B + 1) ^ 2) / (c0Tilt ^ 2 + (3 * B / D + 1) ^ 2)) ≤
            (1 + 2 / c0Tilt) * Real.sqrt ((1 + t ^ 2) / (1 + (3 * t / D) ^ 2)) := by
          rw [hfrac]
          have h1 : (1 + t ^ 2) / (1 + ((3 * B / D + 1) / c0Tilt) ^ 2) ≤
              (1 / (1 - 1 / c0Tilt)) * ((1 + t ^ 2) / (1 + (3 * t / D) ^ 2)) := by
            rw [div_mul_div_comm, one_mul]
            exact div_le_div_of_nonneg_left (by positivity) (mul_pos h1mc (by positivity)) hden_ge
          calc _ ≤ Real.sqrt ((1 / (1 - 1 / c0Tilt)) * ((1 + t ^ 2) / (1 + (3 * t / D) ^ 2))) := Real.sqrt_le_sqrt h1
            _ = Real.sqrt (1 / (1 - 1 / c0Tilt)) * Real.sqrt ((1 + t ^ 2) / (1 + (3 * t / D) ^ 2)) := Real.sqrt_mul (by positivity) _
            _ ≤ _ := mul_le_mul_of_nonneg_right hinv_sqrt (Real.sqrt_nonneg _)
        calc _ ≤ (3 : ℝ) / (4 : ℝ) ^ (n + 1) * Real.sqrt ((c0Tilt ^ 2 + (B + 1) ^ 2) / (c0Tilt ^ 2 + (3 * B / D + 1) ^ 2)) := by
              rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv4 (by norm_num)) (Real.sqrt_nonneg _)
          _ ≤ (3 : ℝ) / (4 : ℝ) ^ (n + 1) * ((1 + 2 / c0Tilt) * Real.sqrt ((1 + t ^ 2) / (1 + (3 * t / D) ^ 2))) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = _ := by ring
      calc _ ≤ ∑' n : ℕ, (1 + 2 / c0Tilt) * ((3 : ℝ) / (4 : ℝ) ^ (n + 1) *
              Real.sqrt ((1 + t ^ 2) / (1 + (3 * t / (2 : ℝ) ^ (n + 1)) ^ 2))) :=
            Summable.tsum_le_tsum hdom hs_sqrt ((summable_scalingF t).mul_left _)
        _ = (1 + 2 / c0Tilt) * scalingF t := tsum_mul_left
        _ ≤ (1 + 2 / c0Tilt) * (1 - 1 / 50000) :=
            mul_le_mul_of_nonneg_left (scalingF_le_regionB ht_lo ht_hi) (by positivity)
        _ ≤ 1 - (185 / 100 : ℝ) * thetaTilt := by rw [hc0_eq, thetaTilt_eq]; norm_num
    · -- **Region C (`B > 100 c₀`):** even cleaner than `s' ≥ 1` because `3 B / D + 1 ≥ 3 B / D`!
      have hB_gt : 100 * c0Tilt < B := not_le.mp hRegB
      have hnum_le : Real.sqrt (c0Tilt ^ 2 + (B + 1) ^ 2) ≤ B + 1 + c0Tilt ^ 2 / (2 * B) := by
        rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
        have h1 : 0 ≤ c0Tilt ^ 2 / (2 * B) := by positivity
        have heq : (B + 1 + c0Tilt ^ 2 / (2 * B)) ^ 2 =
            c0Tilt ^ 2 + (B + 1) ^ 2 + c0Tilt ^ 2 / B + (c0Tilt ^ 2 / (2 * B)) ^ 2 := by
          field_simp [hB_pos.ne']; ring
        rw [heq]; linarith [show 0 ≤ c0Tilt ^ 2 / B + (c0Tilt ^ 2 / (2 * B)) ^ 2 by positivity]
      have h6Bc : 2 ≤ 6 * B / c0Tilt := by rw [le_div_iff₀ c0Tilt_pos]; linarith
      obtain ⟨J, hJ1, hJ_lo, hJ_hi⟩ := exists_pow_two_bracket h6Bc
      rw [← hs_sqrt.sum_add_tsum_nat_add J]
      have hpref : (∑ n ∈ Finset.range J,
          (3 : ℝ) * (ReffTilt ^ (n + 1))⁻¹ *
            Real.sqrt ((c0Tilt ^ 2 + (B + 1) ^ 2) / (c0Tilt ^ 2 + (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2))) ≤
          (∑ n ∈ Finset.range J, (2 / ReffTilt) ^ (n + 1)) +
          (1 / B + c0Tilt ^ 2 / (2 * B ^ 2)) * (∑ n ∈ Finset.range J, (2 / ReffTilt) ^ (n + 1)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun n _ => ?_
        set D : ℝ := (2 : ℝ) ^ (n + 1)
        have hD_pos : 0 < D := by positivity
        have hden_ge : 3 * B / D ≤ Real.sqrt (c0Tilt ^ 2 + (3 * B / D + 1) ^ 2) := by
          rw [Real.le_sqrt (by positivity) (by positivity)]
          nlinarith [sq_nonneg c0Tilt, div_pos (by linarith : 0 < 3 * B) hD_pos]
        have hsq : 3 * Real.sqrt ((c0Tilt ^ 2 + (B + 1) ^ 2) / (c0Tilt ^ 2 + (3 * B / D + 1) ^ 2)) ≤
            D * (1 + 1 / B + c0Tilt ^ 2 / (2 * B ^ 2)) := by
          rw [Real.sqrt_div (by positivity)]
          calc 3 * (Real.sqrt (c0Tilt ^ 2 + (B + 1) ^ 2) / Real.sqrt (c0Tilt ^ 2 + (3 * B / D + 1) ^ 2))
              ≤ 3 * ((B + 1 + c0Tilt ^ 2 / (2 * B)) / (3 * B / D)) :=
                mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge) (by norm_num)
            _ = D * (1 + 1 / B + c0Tilt ^ 2 / (2 * B ^ 2)) := by field_simp [hD_pos.ne', hB_pos.ne']
        calc (3 : ℝ) * (ReffTilt ^ (n + 1))⁻¹ * Real.sqrt ((c0Tilt ^ 2 + (B + 1) ^ 2) / (c0Tilt ^ 2 + (3 * B / D + 1) ^ 2))
            = (ReffTilt ^ (n + 1))⁻¹ * (3 * Real.sqrt ((c0Tilt ^ 2 + (B + 1) ^ 2) / (c0Tilt ^ 2 + (3 * B / D + 1) ^ 2))) := by ring
          _ ≤ (ReffTilt ^ (n + 1))⁻¹ * (D * (1 + 1 / B + c0Tilt ^ 2 / (2 * B ^ 2))) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (2 / ReffTilt) ^ (n + 1) + (1 / B + c0Tilt ^ 2 / (2 * B ^ 2)) * (2 / ReffTilt) ^ (n + 1) := by
              rw [div_pow]; field_simp [hReff_pos.ne']; dsimp only [D]; ring
      have htail : (∑' k : ℕ,
          (3 : ℝ) * (ReffTilt ^ (k + J + 1))⁻¹ *
            Real.sqrt ((c0Tilt ^ 2 + (B + 1) ^ 2) / (c0Tilt ^ 2 + (3 * B / (2 : ℝ) ^ (k + J + 1) + 1) ^ 2))) ≤
          (3 / 4 : ℝ) * (2 / ReffTilt) ^ (J + 1) := by
        have hdom : ∀ k : ℕ,
            (3 : ℝ) * (ReffTilt ^ (k + J + 1))⁻¹ *
              Real.sqrt ((c0Tilt ^ 2 + (B + 1) ^ 2) / (c0Tilt ^ 2 + (3 * B / (2 : ℝ) ^ (k + J + 1) + 1) ^ 2)) ≤
            ((9 / 16 : ℝ) * (2 : ℝ) ^ (J + 1)) * (ReffTilt⁻¹) ^ (J + 1 + k) := by
          intro k
          have hsq : 3 * Real.sqrt ((c0Tilt ^ 2 + (B + 1) ^ 2) / (c0Tilt ^ 2 + (3 * B / (2 : ℝ) ^ (k + J + 1) + 1) ^ 2)) ≤
              (9 / 16 : ℝ) * (2 : ℝ) ^ (J + 1) := by
            rw [Real.sqrt_div (by positivity)]
            have hden : c0Tilt ≤ Real.sqrt (c0Tilt ^ 2 + (3 * B / (2 : ℝ) ^ (k + J + 1) + 1) ^ 2) := by
              calc c0Tilt = Real.sqrt (c0Tilt ^ 2) := (Real.sqrt_sq c0Tilt_pos.le).symm
                _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (3 * B / (2 : ℝ) ^ (k + J + 1) + 1)])
            have hnum2 : 3 * (B + 1 + c0Tilt ^ 2 / (2 * B)) ≤ (9 / 16 : ℝ) * (6 * B) := by
              have hcB : c0Tilt ^ 2 / (2 * B) ≤ B / 20000 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
              have h1B : 1 ≤ B / 100 := by rw [hc0_eq] at hB_gt; linarith
              linarith
            calc 3 * (Real.sqrt (c0Tilt ^ 2 + (B + 1) ^ 2) / Real.sqrt (c0Tilt ^ 2 + (3 * B / (2 : ℝ) ^ (k + J + 1) + 1) ^ 2))
                ≤ 3 * ((B + 1 + c0Tilt ^ 2 / (2 * B)) / c0Tilt) :=
                  mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum_le c0Tilt_pos hden) (by norm_num)
              _ = (3 * (B + 1 + c0Tilt ^ 2 / (2 * B))) / c0Tilt := by ring
              _ ≤ ((9 / 16 : ℝ) * (6 * B)) / c0Tilt := div_le_div_of_nonneg_right hnum2 c0Tilt_pos.le
              _ = (9 / 16 : ℝ) * (6 * B / c0Tilt) := by ring
              _ ≤ (9 / 16 : ℝ) * (2 : ℝ) ^ (J + 1) := by linarith
          rw [inv_pow, show J + 1 + k = k + J + 1 by omega]
          calc _ = (ReffTilt ^ (k + J + 1))⁻¹ *
                  (3 * Real.sqrt ((c0Tilt ^ 2 + (B + 1) ^ 2) / (c0Tilt ^ 2 + (3 * B / (2 : ℝ) ^ (k + J + 1) + 1) ^ 2))) := by ring
            _ ≤ (ReffTilt ^ (k + J + 1))⁻¹ * ((9 / 16 : ℝ) * (2 : ℝ) ^ (J + 1)) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = _ := by ring
        have hs_rhs : Summable (fun k : ℕ => ((9 / 16 : ℝ) * (2 : ℝ) ^ (J + 1)) * (ReffTilt⁻¹) ^ (J + 1 + k)) := by
          have h1 := (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith : 1 < ReffTilt))).mul_left ((ReffTilt⁻¹) ^ (J + 1))
          exact (h1.congr fun k => (pow_add _ _ _).symm).mul_left _
        calc _ ≤ _ := Summable.tsum_le_tsum hdom ((summable_nat_add_iff J).mpr hs_sqrt) hs_rhs
          _ = ((9 / 16 : ℝ) * (ReffTilt / (ReffTilt - 1))) * (2 / ReffTilt) ^ (J + 1) := by
              rw [tsum_mul_left, tsum_geom_from (by positivity) (inv_lt_one_of_one_lt₀ (by linarith : 1 < ReffTilt)),
                  div_pow, inv_pow]
              field_simp [hReff_pos.ne', (show ReffTilt - 1 ≠ 0 by linarith)]
          _ ≤ (3 / 4 : ℝ) * (2 / ReffTilt) ^ (J + 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have : ReffTilt / (ReffTilt - 1) ≤ 4 / 3 := by rw [div_le_iff₀ (by linarith)]; linarith
              linarith
      have h2R_lt1 : 2 / ReffTilt < 1 := (div_lt_one hReff_pos).mpr (by linarith)
      have hs2R : Summable (fun n : ℕ => (2 / ReffTilt) ^ (n + 1)) := by
        simpa [pow_succ'] using (summable_geometric_of_lt_one (by positivity) h2R_lt1).mul_left (2 / ReffTilt)
      have h2R_le1 : (∑ n ∈ Finset.range J, (2 / ReffTilt) ^ (n + 1)) ≤ 1 := by
        calc _ ≤ ∑' n : ℕ, (2 / ReffTilt) ^ (n + 1) := hs2R.sum_le_tsum (Finset.range J) (fun _ _ => by positivity)
          _ = 2 / (ReffTilt - 2) := by
              rw [tsum_geom_succ (by positivity) h2R_lt1]
              field_simp [hReff_pos.ne', (show ReffTilt - 2 ≠ 0 by linarith)]
          _ ≤ 1 := by linarith [two_div_Reff_sub_two_le, thetaTilt_pos]
      have h2R_eq : (∑ n ∈ Finset.range J, (2 / ReffTilt) ^ (n + 1)) =
          2 / (ReffTilt - 2) - (ReffTilt / (ReffTilt - 2)) * (2 / ReffTilt) ^ (J + 1) := by
        have hsplit := hs2R.sum_add_tsum_nat_add J
        have htot : (∑' n : ℕ, (2 / ReffTilt) ^ (n + 1)) = 2 / (ReffTilt - 2) := by
          rw [tsum_geom_succ (by positivity) h2R_lt1]
          field_simp [hReff_pos.ne', (show ReffTilt - 2 ≠ 0 by linarith)]
        have htl : (∑' k : ℕ, (2 / ReffTilt) ^ (k + J + 1)) = (ReffTilt / (ReffTilt - 2)) * (2 / ReffTilt) ^ (J + 1) := by
          have heq : (fun k : ℕ => (2 / ReffTilt) ^ (k + J + 1)) = fun k => (2 / ReffTilt) ^ (J + 1 + k) := by
            ext k; congr 1; omega
          rw [heq, tsum_geom_from (by positivity) h2R_lt1 J]
          field_simp [hReff_pos.ne', (show ReffTilt - 2 ≠ 0 by linarith)]
        linarith
      have hReff_sub_ge : (5 / 3 : ℝ) ≤ ReffTilt / (ReffTilt - 2) := by
        rw [le_div_iff₀ (by linarith)]; linarith [ReffTilt_le, thetaTilt_le]
      have hcomb : (∑ n ∈ Finset.range J,
            (3 : ℝ) * (ReffTilt ^ (n + 1))⁻¹ *
              Real.sqrt ((c0Tilt ^ 2 + (B + 1) ^ 2) / (c0Tilt ^ 2 + (3 * B / (2 : ℝ) ^ (n + 1) + 1) ^ 2))) +
          (∑' k : ℕ,
            (3 : ℝ) * (ReffTilt ^ (k + J + 1))⁻¹ *
              Real.sqrt ((c0Tilt ^ 2 + (B + 1) ^ 2) / (c0Tilt ^ 2 + (3 * B / (2 : ℝ) ^ (k + J + 1) + 1) ^ 2))) ≤
          2 / (ReffTilt - 2) - (1 / 2 : ℝ) * (2 / ReffTilt) ^ (J + 1) +
          (1 / B + c0Tilt ^ 2 / (2 * B ^ 2)) := by
        have herr_le : (1 / B + c0Tilt ^ 2 / (2 * B ^ 2)) * (∑ n ∈ Finset.range J, (2 / ReffTilt) ^ (n + 1)) ≤
            1 / B + c0Tilt ^ 2 / (2 * B ^ 2) := mul_le_of_le_one_right (by positivity) h2R_le1
        have hneg : (5 / 3 : ℝ) * (2 / ReffTilt) ^ (J + 1) ≤ (ReffTilt / (ReffTilt - 2)) * (2 / ReffTilt) ^ (J + 1) :=
          mul_le_mul_of_nonneg_right hReff_sub_ge (by positivity)
        linarith [show (0 : ℝ) ≤ (2 / ReffTilt) ^ (J + 1) by positivity]
      refine hcomb.trans ?_
      by_cases hB_big : 100 / thetaTilt ≤ B
      · have herr1 : 1 / B ≤ (1 / 100 : ℝ) * thetaTilt := by
          rw [div_le_iff₀ hB_pos]
          have : 100 ≤ B * thetaTilt := (div_le_iff₀ thetaTilt_pos).mp hB_big
          linarith
        have herr2 : c0Tilt ^ 2 / (2 * B ^ 2) ≤ (1 / 100 : ℝ) * thetaTilt := by
          have hth := thetaTilt_pos
          have hB2 : (100 / thetaTilt) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) hB_big 2
          calc c0Tilt ^ 2 / (2 * B ^ 2) ≤ c0Tilt ^ 2 / (2 * (100 / thetaTilt) ^ 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
            _ ≤ (1 / 100 : ℝ) * thetaTilt := by rw [hc0_eq, thetaTilt_eq]; norm_num
        have hneg0 : 0 ≤ (1 / 2 : ℝ) * (2 / ReffTilt) ^ (J + 1) := by positivity
        linarith only [hcomb, herr1, herr2, hneg0, two_div_Reff_sub_two_le, thetaTilt_pos]
      · have hB_lt : B < 100 / thetaTilt := not_le.mp hB_big
        have hJ_le : J ≤ 125 := by
          by_contra hgt
          have h126 : 126 ≤ J := by omega
          have h2_126 : (2 : ℝ) ^ 126 ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) h126
          have hlt_bound : 6 * B / c0Tilt < (2 : ℝ) ^ 126 := by
            calc 6 * B / c0Tilt < 6 * (100 / thetaTilt) / c0Tilt := by gcongr
              _ < (2 : ℝ) ^ 126 := by rw [hc0_eq, thetaTilt_eq]; norm_num
          linarith
        have hpow_ge : c0Tilt / (24 * B) ≤ (2 / ReffTilt) ^ (J + 1) := by
          have hsplit : (2 / ReffTilt) ^ (J + 1) = ((2 : ℝ) ^ (J + 1))⁻¹ * (4 / ReffTilt) ^ (J + 1) := by
            rw [div_pow, div_pow, show (4 : ℝ) ^ (J + 1) = (2 : ℝ) ^ (J + 1) * (2 : ℝ) ^ (J + 1) by
              rw [← mul_pow]; norm_num]
            field_simp [(by positivity : (2 : ℝ) ^ (J + 1) ≠ 0), hReff_pos.ne']
          have hinv2 : c0Tilt / (12 * B) ≤ ((2 : ℝ) ^ (J + 1))⁻¹ := by
            rw [div_le_iff₀ (by positivity)]
            have h2J1 : (2 : ℝ) ^ (J + 1) ≤ 12 * B / c0Tilt := by
              calc (2 : ℝ) ^ (J + 1) = (2 : ℝ) ^ J * 2 := pow_succ _ _
                _ ≤ (6 * B / c0Tilt) * 2 := by linarith
                _ = 12 * B / c0Tilt := by ring
            calc c0Tilt = c0Tilt * ((2 : ℝ) ^ (J + 1) * ((2 : ℝ) ^ (J + 1))⁻¹) := by
                  rw [mul_inv_cancel₀ (by positivity), mul_one]
              _ = (c0Tilt * (2 : ℝ) ^ (J + 1)) * ((2 : ℝ) ^ (J + 1))⁻¹ := by ring
              _ ≤ (12 * B) * ((2 : ℝ) ^ (J + 1))⁻¹ := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  have := (le_div_iff₀ c0Tilt_pos).mp h2J1; linarith
              _ = ((2 : ℝ) ^ (J + 1))⁻¹ * (12 * B) := mul_comm _ _
          rw [hsplit]
          calc c0Tilt / (24 * B) = (c0Tilt / (12 * B)) * (1 / 2) := by ring
            _ ≤ ((2 : ℝ) ^ (J + 1))⁻¹ * (4 / ReffTilt) ^ (J + 1) :=
                mul_le_mul hinv2 (four_div_Reff_pow_ge_half (by omega)) (by norm_num) (by positivity)
        have hcrush : 1 / B + c0Tilt ^ 2 / (2 * B ^ 2) ≤ (1 / 2 : ℝ) * (c0Tilt / (24 * B)) := by
          have h1 : 1 / B ≤ c0Tilt / (1000 * B) := by
            rw [hc0_eq, div_le_div_iff₀ hB_pos (by positivity)]; linarith
          have h2 : c0Tilt ^ 2 / (2 * B ^ 2) ≤ c0Tilt / (200 * B) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hcB : c0Tilt * (100 * c0Tilt) ≤ c0Tilt * B := mul_le_mul_of_nonneg_left hB_gt.le c0Tilt_pos.le
            have hcB2 : c0Tilt * (100 * c0Tilt) * (2 * B) ≤ c0Tilt * B * (2 * B) :=
              mul_le_mul_of_nonneg_right hcB (by positivity)
            linarith only [hcB2]
          have hposB : 0 < c0Tilt / B := div_pos c0Tilt_pos hB_pos
          have heq1 : c0Tilt / (1000 * B) = (1 / 1000 : ℝ) * (c0Tilt / B) := by ring
          have heq2 : c0Tilt / (200 * B) = (1 / 200 : ℝ) * (c0Tilt / B) := by ring
          have heq3 : (1 / 2 : ℝ) * (c0Tilt / (24 * B)) = (1 / 48 : ℝ) * (c0Tilt / B) := by ring
          linarith only [h1, h2, hposB, heq1, heq2, heq3]
        linarith only [hcomb, hcrush, hpow_ge, two_div_Reff_sub_two_le, thetaTilt_pos]

/-- Generic contraction for any `(r₁, r₂)` with `r₁ > 2, r₂ > 2, r₁ * r₂ = RTilt`!
    Handles BOTH `(r1Tilt, r2Tilt)` AND `(r2Tilt, r1Tilt)` simultaneously! -/
lemma pairOpTiltedAdj_contraction_of_mul_eq {r₁ r₂ : ℝ} (hr₁ : 2 < r₁) (hr₂ : 2 < r₂)
    (hmul : r₁ * r₂ = RTilt) :
    ∀ y : PairState,
      Real.exp ((33 / 20 : ℝ) * thetaTilt) *
        pairOpTiltedAdj r₁ r₂ (vTilt r₁ r₂ c0Tilt gammaTilt) y ≤
      rhoTilt * vTilt r₁ r₂ c0Tilt gammaTilt y := by
  -- Prove `.pos` and `.zero` for ANY `(a, b)` with `a > 2, b > 2, a * b = RTilt`, then get `.neg` by `pairDual`!
  have hpos_any : ∀ (a b : ℝ), 2 < a → 2 < b → a * b = RTilt →
      ∀ (s' : ℕ) (b' : ℤ) (hb' : b' % 2 ≠ 0),
        Real.exp ((33 / 20 : ℝ) * thetaTilt) *
          pairOpTiltedAdj a b (vTilt a b c0Tilt gammaTilt) (.pos s' b' hb') ≤
        rhoTilt * vTilt a b c0Tilt gammaTilt (.pos s' b' hb') := by
    intro a b ha hb hab s' b' hb'
    have hcoll := pairOpTiltedAdj_pos_le ha hb c0Tilt_pos (show 0 < gammaTilt by linarith [gammaTilt_gt_one]) s' b' hb'
    dsimp only at hcoll
    rw [hab] at hcoll
    set x : ℝ := (b' : ℝ) / (2 : ℝ) ^ (s' + 1)
    set y : ℝ := 3 * x - 1 + ((2 : ℝ) ^ (s' + 1))⁻¹
    set N : ℤ := 3 * b' - (2 : ℤ) ^ (s' + 1) + 1
    by_cases hN0 : N = 0
    · rw [ite_eq_left hN0] at hcoll
      have hvpos : 0 < vTilt a b c0Tilt gammaTilt (.pos s' b' hb') :=
        vTilt_pos (by linarith) (by linarith) c0Tilt_pos gammaTilt _
      calc Real.exp ((33 / 20 : ℝ) * thetaTilt) *
            pairOpTiltedAdj a b (vTilt a b c0Tilt gammaTilt) (.pos s' b' hb')
          ≤ Real.exp ((33 / 20 : ℝ) * thetaTilt) * 0 := mul_le_mul_of_nonneg_left hcoll (Real.exp_pos _).le
        _ = 0 := mul_zero _
        _ ≤ rhoTilt * vTilt a b c0Tilt gammaTilt (.pos s' b' hb') :=
            mul_nonneg rhoTilt_pos.le hvpos.le
    · rw [ite_eq_right hN0] at hcoll
      set V : ℕ := N.natAbs.factorization 2
      set k : ℕ := V - (s' + 1)
      have hR_gt1 : 1 < RTilt := RTilt_gt_one
      have hsum_all : Summable (fun n : ℕ => (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * phiTilt c0Tilt gammaTilt (y / (2 : ℝ) ^ (n + 1))) := by
        have hg : Summable (fun n : ℕ => (3 * c0Tilt ^ (-gammaTilt)) * (RTilt⁻¹) ^ (n + 1)) := by
          have := (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hR_gt1)).mul_left RTilt⁻¹
          exact (this.congr fun n => by rw [pow_succ']).mul_left _
        refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (phiTilt_pos c0Tilt_pos _ _).le) (fun n => ?_) hg
        rw [inv_pow]
        have hphi_ub : phiTilt c0Tilt gammaTilt (y / (2 : ℝ) ^ (n + 1)) ≤ c0Tilt ^ (-gammaTilt) := by
          unfold phiTilt
          rw [Real.rpow_neg (by positivity), Real.rpow_neg c0Tilt_pos.le]
          refine inv_anti₀ (Real.rpow_pos_of_pos c0Tilt_pos gammaTilt) ?_
          calc c0Tilt ^ gammaTilt = (c0Tilt ^ 2) ^ (gammaTilt / 2) := by
                rw [← Real.rpow_natCast c0Tilt 2, ← Real.rpow_mul c0Tilt_pos.le]; congr 1; ring
            _ ≤ _ := Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg (y / (2 : ℝ) ^ (n + 1) - 1)]) (by linarith [gammaTilt_gt_one])
        calc (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * phiTilt c0Tilt gammaTilt (y / (2 : ℝ) ^ (n + 1))
            ≤ (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * c0Tilt ^ (-gammaTilt) := mul_le_mul_of_nonneg_left hphi_ub (by positivity)
          _ = _ := by ring
      -- Collapse Pieces 1 + 2 + 3 into the SINGLE unified sum `∑' n, 3 * RTilt^{-(n+1)} * phiTilt(y / 2^{n+1})`!
      have hcollapse_le :
          (∑ b1 ∈ Finset.Ico 1 k, (3 : ℝ) * (RTilt ^ b1)⁻¹ * psi0Tilt c0Tilt gammaTilt (y / (2 : ℝ) ^ b1)) +
          (∑' j : ℕ, (3 : ℝ) * (RTilt ^ (k + 1 + j))⁻¹ * phiTilt c0Tilt gammaTilt (y / (2 : ℝ) ^ (k + 1 + j))) +
          (if 1 ≤ k then
              ∑' j : ℕ, (3 : ℝ) * (RTilt ^ (k + 1 + j))⁻¹ * phiTilt c0Tilt gammaTilt (-y / (2 : ℝ) ^ (k + 1 + j))
            else 0) ≤
          ∑' n : ℕ, (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * phiTilt c0Tilt gammaTilt (y / (2 : ℝ) ^ (n + 1)) := by
        by_cases hk : 1 ≤ k
        · rw [ite_eq_left hk]
          -- Piece 1 (`1 ≤ b₁ < k`): `psi0Tilt ≤ phiTilt`
          have hp1 : (∑ b1 ∈ Finset.Ico 1 k, (3 : ℝ) * (RTilt ^ b1)⁻¹ * psi0Tilt c0Tilt gammaTilt (y / (2 : ℝ) ^ b1)) ≤
              ∑ n ∈ Finset.range (k - 1), (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * phiTilt c0Tilt gammaTilt (y / (2 : ℝ) ^ (n + 1)) := by
            have hbij : (∑ b1 ∈ Finset.Ico 1 k, (3 : ℝ) * (RTilt ^ b1)⁻¹ * psi0Tilt c0Tilt gammaTilt (y / (2 : ℝ) ^ b1)) =
                ∑ n ∈ Finset.range (k - 1), (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * psi0Tilt c0Tilt gammaTilt (y / (2 : ℝ) ^ (n + 1)) := by
              refine Finset.sum_bij (fun b1 _ => b1 - 1) ?_ ?_ ?_ ?_
              · intro b1 hb1; rw [Finset.mem_Ico] at hb1; rw [Finset.mem_range]; omega
              · intro a ha b hb h; rw [Finset.mem_Ico] at ha hb; omega
              · intro n hn; rw [Finset.mem_range] at hn
                exact ⟨n + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro b1 hb1; rw [Finset.mem_Ico] at hb1; rw [Nat.sub_add_cancel hb1.1]
            rw [hbij]
            refine Finset.sum_le_sum fun n _ =>
              mul_le_mul_of_nonneg_left (psi0Tilt_le_phiTilt c0Tilt_pos (by linarith [gammaTilt_gt_one]) _) (by positivity)
          -- Piece 3: `≤ 3 * RTilt^{-k} * phiTilt(y / 2^k)` via `piece3_le_missing_term (y / 2^k)`!
          have hp3 : (∑' j : ℕ, (3 : ℝ) * (RTilt ^ (k + 1 + j))⁻¹ * phiTilt c0Tilt gammaTilt (-y / (2 : ℝ) ^ (k + 1 + j))) ≤
              (3 : ℝ) * (RTilt ^ k)⁻¹ * phiTilt c0Tilt gammaTilt (y / (2 : ℝ) ^ k) := by
            have hrew : (fun j : ℕ => (3 : ℝ) * (RTilt ^ (k + 1 + j))⁻¹ * phiTilt c0Tilt gammaTilt (-y / (2 : ℝ) ^ (k + 1 + j))) =
                fun j => ((3 : ℝ) * (RTilt ^ k)⁻¹) *
                  ((RTilt ^ (j + 1))⁻¹ * phiTilt c0Tilt gammaTilt (-(y / (2 : ℝ) ^ k) / (2 : ℝ) ^ (j + 1))) := by
              ext j
              rw [show k + 1 + j = k + (j + 1) by omega, pow_add RTilt k (j + 1), mul_inv]
              have hdiv : -y / (2 : ℝ) ^ (k + (j + 1)) = -(y / (2 : ℝ) ^ k) / (2 : ℝ) ^ (j + 1) := by
                rw [pow_add]; field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0), (by positivity : (2 : ℝ) ^ (j + 1) ≠ 0)]
              rw [hdiv]; ring
            rw [hrew, tsum_mul_left]
            exact mul_le_mul_of_nonneg_left (piece3_le_missing_term (y / (2 : ℝ) ^ k)) (by positivity)
          -- Reassemble `range (k - 1)` + term `(k - 1)` + tail `k + j` = full `tsum`!
          have hsplit := hsum_all.sum_add_tsum_nat_add k
          have hrange_k : (∑ n ∈ Finset.range k, (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * phiTilt c0Tilt gammaTilt (y / (2 : ℝ) ^ (n + 1))) =
              (∑ n ∈ Finset.range (k - 1), (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * phiTilt c0Tilt gammaTilt (y / (2 : ℝ) ^ (n + 1))) +
              (3 : ℝ) * (RTilt ^ k)⁻¹ * phiTilt c0Tilt gammaTilt (y / (2 : ℝ) ^ k) := by
            have hk_eq : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk_eq, Finset.sum_range_succ]
            rw [← hk_eq]
          have htail_eq : (∑' j : ℕ, (3 : ℝ) * (RTilt ^ (j + k + 1))⁻¹ * phiTilt c0Tilt gammaTilt (y / (2 : ℝ) ^ (j + k + 1))) =
              ∑' j : ℕ, (3 : ℝ) * (RTilt ^ (k + 1 + j))⁻¹ * phiTilt c0Tilt gammaTilt (y / (2 : ℝ) ^ (k + 1 + j)) := by
            refine tsum_congr fun j => ?_
            have hj : j + k + 1 = k + 1 + j := by omega
            rw [hj]
          linarith
        · have hk0 : k = 0 := by omega
          rw [ite_eq_right hk, hk0]
          simp only [Finset.Ico_eq_empty (by omega : ¬ 1 < 0), Finset.sum_empty, zero_add, add_zero]
          refine le_of_eq (tsum_congr fun j => ?_)
          have : 1 + j = j + 1 := by omega
          rw [this]
      -- Invoke `unified_pos_contraction` with `δ_s = (2^(s'+1))⁻¹ ∈ [0, 1/2]`!
      have hδ0 : 0 ≤ ((2 : ℝ) ^ (s' + 1))⁻¹ := by positivity
      have hδ1 : ((2 : ℝ) ^ (s' + 1))⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ (s' + 1) := pow_le_pow_right₀ (by norm_num) (by omega))
      have huc := unified_pos_contraction x ((2 : ℝ) ^ (s' + 1))⁻¹ hδ0 hδ1
      change Real.exp ((33 / 20 : ℝ) * thetaTilt) *
          pairOpTiltedAdj a b (vTilt a b c0Tilt gammaTilt) (.pos s' b' hb') ≤
        rhoTilt * ((b ^ (s' + 1))⁻¹ * phiTilt c0Tilt gammaTilt x)
      calc Real.exp ((33 / 20 : ℝ) * thetaTilt) *
            pairOpTiltedAdj a b (vTilt a b c0Tilt gammaTilt) (.pos s' b' hb')
          ≤ Real.exp ((33 / 20 : ℝ) * thetaTilt) *
              ((b ^ (s' + 1))⁻¹ * (∑' n : ℕ, (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * phiTilt c0Tilt gammaTilt (y / (2 : ℝ) ^ (n + 1)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            exact hcoll.trans (mul_le_mul_of_nonneg_left hcollapse_le (by positivity))
        _ = (b ^ (s' + 1))⁻¹ * (Real.exp ((33 / 20 : ℝ) * thetaTilt) *
              (∑' n : ℕ, (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * phiTilt c0Tilt gammaTilt ((3 * x - 1 + ((2 : ℝ) ^ (s' + 1))⁻¹) / (2 : ℝ) ^ (n + 1)))) := by ring
        _ ≤ (b ^ (s' + 1))⁻¹ * (rhoTilt * phiTilt c0Tilt gammaTilt x) :=
            mul_le_mul_of_nonneg_left huc (by positivity)
        _ = rhoTilt * ((b ^ (s' + 1))⁻¹ * phiTilt c0Tilt gammaTilt x) := by ring
  -- Now dispatch all 3 constructors of `y : PairState`!
  intro y
  cases y with
  | pos s' b' hb' => exact hpos_any r₁ r₂ hr₁ hr₂ hmul s' b' hb'
  | neg s' b' hb' =>
    have hdual_eq : PairState.neg s' b' hb' = pairDual (PairState.pos s' (-b') (by omega)) := by
      simp [pairDual_apply, pairDualFun]
    rw [hdual_eq, pairOpTiltedAdj_dual, vTilt_dual]
    exact hpos_any r₂ r₁ hr₂ hr₁ (by rw [mul_comm, hmul]) s' (-b') (by omega)
  | zero b' hb' hne' =>
    have hcoll := pairOpTiltedAdj_zero_le hr₁ hr₂ c0Tilt_pos (show 0 < gammaTilt by linarith [gammaTilt_gt_one]) b' hb' hne'
    dsimp only at hcoll
    rw [hmul] at hcoll
    set V : ℕ := b'.natAbs.factorization 2
    have hV1 : 1 ≤ V := by
      have h2dvd : 2 ∣ b'.natAbs := by
        have : (2 : ℤ) ∣ b' := Int.dvd_of_emod_eq_zero hb'
        exact Int.natCast_dvd.mp this
      have hne_abs : b'.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne'
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne_abs).mp (by simpa using h2dvd)
    set B : ℝ := |(b' : ℝ)|
    have hB_ge2 : 2 ≤ B := by
      have h2 : 2 ≤ b'.natAbs := by
        have : (2 : ℤ) ∣ b' := Int.dvd_of_emod_eq_zero hb'
        have h1 : 2 ∣ b'.natAbs := Int.natCast_dvd.mp this
        have hne_abs : b'.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne'
        exact Nat.le_of_dvd (Nat.pos_of_ne_zero hne_abs) h1
      have : B = (b'.natAbs : ℝ) := by
        dsimp only [B]; rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [this]; exact_mod_cast h2
    have hR_gt1 : 1 < RTilt := RTilt_gt_one
    have hsum_all : Summable (fun n : ℕ => (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * psi0Tilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (n + 1))) := by
      have hg : Summable (fun n : ℕ => (3 * c0Tilt ^ (-gammaTilt)) * (RTilt⁻¹) ^ (n + 1)) := by
        have := (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hR_gt1)).mul_left RTilt⁻¹
        exact (this.congr fun n => by rw [pow_succ']).mul_left _
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (psi0Tilt_pos c0Tilt_pos _ _).le) (fun n => ?_) hg
      rw [inv_pow]
      have hpsi_ub : psi0Tilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (n + 1)) ≤ c0Tilt ^ (-gammaTilt) := by
        unfold psi0Tilt
        rw [Real.rpow_neg (by positivity), Real.rpow_neg c0Tilt_pos.le]
        refine inv_anti₀ (Real.rpow_pos_of_pos c0Tilt_pos gammaTilt) ?_
        calc c0Tilt ^ gammaTilt = (c0Tilt ^ 2) ^ (gammaTilt / 2) := by
              rw [← Real.rpow_natCast c0Tilt 2, ← Real.rpow_mul c0Tilt_pos.le]; congr 1; ring
          _ ≤ _ := Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg (|3 * B / (2 : ℝ) ^ (n + 1)| + 1)]) (by linarith [gammaTilt_gt_one])
      calc (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * psi0Tilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (n + 1))
          ≤ (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * c0Tilt ^ (-gammaTilt) := mul_le_mul_of_nonneg_left hpsi_ub (by positivity)
        _ = _ := by ring
    -- Note `phiTilt(u) + phiTilt(-u) = phiTilt(|u|) + phiTilt(-|u|)` and `psi0Tilt(3 b'/2^b) = psi0Tilt(3 B/2^b)`!
    -- Even better: for `j ≥ 0`, `phiTilt(3 B / 2^{V+1+j}) + phiTilt(-3 B / 2^{V+1+j})`:
    -- Wait: `phiTilt(-3 B / 2^{V+1+j}) = psi0Tilt(3 B / 2^{V+1+j})` (since `3 B / 2^{V+1+j} > 0`, `(-u - 1)^2 = (|u| + 1)^2`!)
    -- AND `∑_{j ≥ 0} RTilt^{-(V+1+j)} phiTilt(3 B / 2^{V+1+j}) = RTilt^{-V} ∑_{j ≥ 1} RTilt^{-j} phiTilt(-(-3 B / 2^V) / 2^j)`
    -- `≤ RTilt^{-V} phiTilt(-3 B / 2^V) = RTilt^{-V} psi0Tilt(3 B / 2^V)` by `piece3_le_missing_term (-3 B / 2^V)`!!
    have hphi_neg_eq_psi0 : ∀ u : ℝ, 0 ≤ u → phiTilt c0Tilt gammaTilt (-u) = psi0Tilt c0Tilt gammaTilt u := by
      intro u hu; unfold phiTilt psi0Tilt; rw [abs_of_nonneg hu]; congr 2; ring
    have hpair_sym : ∀ u : ℝ,
        phiTilt c0Tilt gammaTilt u + phiTilt c0Tilt gammaTilt (-u) =
        phiTilt c0Tilt gammaTilt |u| + psi0Tilt c0Tilt gammaTilt |u| := by
      intro u
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu, hphi_neg_eq_psi0 u hu]
      · rw [abs_of_nonpos hu, add_comm, ← hphi_neg_eq_psi0 (-u) (by linarith), neg_neg]
    have hpsi0_abs : ∀ d : ℝ, 0 < d →
        psi0Tilt c0Tilt gammaTilt (3 * (b' : ℝ) / d) = psi0Tilt c0Tilt gammaTilt (3 * B / d) := by
      intro d hd; unfold psi0Tilt; dsimp only [B]
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hd,
          abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hd, abs_abs]
    have hsum_pos_branch : Summable (fun j : ℕ =>
        (3 : ℝ) * (RTilt ^ (V + 1 + j))⁻¹ * phiTilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (V + 1 + j))) := by
      have hg : Summable (fun j : ℕ => (3 * c0Tilt ^ (-gammaTilt)) * (RTilt⁻¹) ^ (V + 1 + j)) := by
        have := (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hR_gt1)).mul_left ((RTilt⁻¹) ^ (V + 1))
        exact (this.congr fun j => by rw [← pow_add]).mul_left _
      refine Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (phiTilt_pos c0Tilt_pos _ _).le) (fun j => ?_) hg
      rw [inv_pow]
      have hphi_ub : phiTilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (V + 1 + j)) ≤ c0Tilt ^ (-gammaTilt) := by
        unfold phiTilt
        rw [Real.rpow_neg (by positivity), Real.rpow_neg c0Tilt_pos.le]
        refine inv_anti₀ (Real.rpow_pos_of_pos c0Tilt_pos gammaTilt) ?_
        calc c0Tilt ^ gammaTilt = (c0Tilt ^ 2) ^ (gammaTilt / 2) := by
              rw [← Real.rpow_natCast c0Tilt 2, ← Real.rpow_mul c0Tilt_pos.le]; congr 1; ring
          _ ≤ _ := Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg (3 * B / (2 : ℝ) ^ (V + 1 + j) - 1)]) (by linarith [gammaTilt_gt_one])
      calc (3 : ℝ) * (RTilt ^ (V + 1 + j))⁻¹ * phiTilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (V + 1 + j))
          ≤ (3 : ℝ) * (RTilt ^ (V + 1 + j))⁻¹ * c0Tilt ^ (-gammaTilt) := mul_le_mul_of_nonneg_left hphi_ub (by positivity)
        _ = _ := by ring
    have hsum_psi_branch : Summable (fun j : ℕ =>
        (3 : ℝ) * (RTilt ^ (V + 1 + j))⁻¹ * psi0Tilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (V + 1 + j))) := by
      exact ((summable_nat_add_iff V).mpr hsum_all).congr fun j => by
        have : j + V + 1 = V + 1 + j := by omega
        rw [this]
    have htail_split : (∑' j : ℕ, (3 : ℝ) * (RTilt ^ (V + 1 + j))⁻¹ *
          (phiTilt c0Tilt gammaTilt (3 * (b' : ℝ) / (2 : ℝ) ^ (V + 1 + j)) +
           phiTilt c0Tilt gammaTilt (-(3 * (b' : ℝ)) / (2 : ℝ) ^ (V + 1 + j)))) =
        (∑' j : ℕ, (3 : ℝ) * (RTilt ^ (V + 1 + j))⁻¹ * phiTilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (V + 1 + j))) +
        (∑' j : ℕ, (3 : ℝ) * (RTilt ^ (V + 1 + j))⁻¹ * psi0Tilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (V + 1 + j))) := by
      rw [← hsum_pos_branch.tsum_add hsum_psi_branch]
      refine tsum_congr fun j => ?_
      have harg : |3 * (b' : ℝ) / (2 : ℝ) ^ (V + 1 + j)| = 3 * B / (2 : ℝ) ^ (V + 1 + j) := by
        dsimp only [B]
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (V + 1 + j))]
      have hs := hpair_sym (3 * (b' : ℝ) / (2 : ℝ) ^ (V + 1 + j))
      rw [← neg_div, harg] at hs
      rw [← mul_add, hs]
    have hp3_zero : (∑' j : ℕ, (3 : ℝ) * (RTilt ^ (V + 1 + j))⁻¹ *
          phiTilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (V + 1 + j))) ≤
        (3 : ℝ) * (RTilt ^ V)⁻¹ * psi0Tilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ V) := by
      have hrew : (fun j : ℕ => (3 : ℝ) * (RTilt ^ (V + 1 + j))⁻¹ * phiTilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (V + 1 + j))) =
          fun j => ((3 : ℝ) * (RTilt ^ V)⁻¹) *
            ((RTilt ^ (j + 1))⁻¹ * phiTilt c0Tilt gammaTilt (-(-(3 * B / (2 : ℝ) ^ V)) / (2 : ℝ) ^ (j + 1))) := by
        ext j
        rw [show V + 1 + j = V + (j + 1) by omega, pow_add RTilt V (j + 1), mul_inv, neg_neg]
        have hdiv : 3 * B / (2 : ℝ) ^ (V + (j + 1)) = (3 * B / (2 : ℝ) ^ V) / (2 : ℝ) ^ (j + 1) := by
          rw [pow_add]; field_simp [(by positivity : (2 : ℝ) ^ V ≠ 0), (by positivity : (2 : ℝ) ^ (j + 1) ≠ 0)]
        rw [hdiv]; ring
      rw [hrew, tsum_mul_left, ← hphi_neg_eq_psi0 (3 * B / (2 : ℝ) ^ V) (by positivity)]
      exact mul_le_mul_of_nonneg_left (piece3_le_missing_term (-(3 * B / (2 : ℝ) ^ V))) (by positivity)
    have hcollapse_zero :
        (∑ b1 ∈ Finset.Ico 1 V, (3 : ℝ) * (RTilt ^ b1)⁻¹ * psi0Tilt c0Tilt gammaTilt (3 * (b' : ℝ) / (2 : ℝ) ^ b1)) +
        (∑' j : ℕ, (3 : ℝ) * (RTilt ^ (V + 1 + j))⁻¹ *
          (phiTilt c0Tilt gammaTilt (3 * (b' : ℝ) / (2 : ℝ) ^ (V + 1 + j)) +
           phiTilt c0Tilt gammaTilt (-(3 * (b' : ℝ)) / (2 : ℝ) ^ (V + 1 + j)))) ≤
        ∑' n : ℕ, (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * psi0Tilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (n + 1)) := by
      rw [htail_split]
      have hp1 : (∑ b1 ∈ Finset.Ico 1 V, (3 : ℝ) * (RTilt ^ b1)⁻¹ * psi0Tilt c0Tilt gammaTilt (3 * (b' : ℝ) / (2 : ℝ) ^ b1)) =
          ∑ n ∈ Finset.range (V - 1), (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * psi0Tilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (n + 1)) := by
        refine Finset.sum_bij (fun b1 _ => b1 - 1) ?_ ?_ ?_ ?_
        · intro b1 hb1; rw [Finset.mem_Ico] at hb1; rw [Finset.mem_range]; omega
        · intro a ha b hb h; rw [Finset.mem_Ico] at ha hb; omega
        · intro n hn; rw [Finset.mem_range] at hn
          exact ⟨n + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro b1 hb1; rw [Finset.mem_Ico] at hb1
          rw [Nat.sub_add_cancel hb1.1, hpsi0_abs _ (by positivity)]
      have hsplit := hsum_all.sum_add_tsum_nat_add V
      have hrange_V : (∑ n ∈ Finset.range V, (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * psi0Tilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (n + 1))) =
          (∑ n ∈ Finset.range (V - 1), (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * psi0Tilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (n + 1))) +
          (3 : ℝ) * (RTilt ^ V)⁻¹ * psi0Tilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ V) := by
        have hV_eq : V = (V - 1) + 1 := by omega
        conv_lhs => rw [hV_eq, Finset.sum_range_succ]
        rw [← hV_eq]
      have htail_eq : (∑' j : ℕ, (3 : ℝ) * (RTilt ^ (j + V + 1))⁻¹ * psi0Tilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (j + V + 1))) =
          ∑' j : ℕ, (3 : ℝ) * (RTilt ^ (V + 1 + j))⁻¹ * psi0Tilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (V + 1 + j)) := by
        refine tsum_congr fun j => ?_
        have hj : j + V + 1 = V + 1 + j := by omega
        rw [hj]
      linarith
    have huc := unified_zero_contraction B hB_ge2
    have hpsi_eq : vTilt r₁ r₂ c0Tilt gammaTilt (.zero b' hb' hne') = psi0Tilt c0Tilt gammaTilt B := by
      simp only [vTilt, psi0Tilt, B, abs_abs]
    rw [hpsi_eq]
    calc Real.exp ((33 / 20 : ℝ) * thetaTilt) *
          pairOpTiltedAdj r₁ r₂ (vTilt r₁ r₂ c0Tilt gammaTilt) (.zero b' hb' hne')
        ≤ Real.exp ((33 / 20 : ℝ) * thetaTilt) *
            (∑' n : ℕ, (3 : ℝ) * (RTilt ^ (n + 1))⁻¹ * psi0Tilt c0Tilt gammaTilt (3 * B / (2 : ℝ) ^ (n + 1))) :=
          mul_le_mul_of_nonneg_left (hcoll.trans hcollapse_zero) (Real.exp_pos _).le
      _ ≤ rhoTilt * psi0Tilt c0Tilt gammaTilt B := huc

/-- **Pillar 1A (Exact Zero-Bin Tilted `ℓ^1(I)` Contraction Certificate on 100% of Infinite `PairState`):**
    Establishes unconditional contraction `exp((33/20) θ) * A^*_{θ, κ θ}[v] ≤ ρ_tilt * v` (and the dual
    `(κ θ, θ)` contraction) with `v ∈ ℓ^1(PairState)`, `0 < ρ_tilt < 1`, ZERO floating-point grids! -/
theorem theorem_tilted_l1_contraction_on_I :
    ∃ θ κ c₀ γ ρ_tilt : ℝ,
      0 < θ ∧ 0 < κ ∧ κ < 1 / 50 ∧ 0 < c₀ ∧ 1 < γ ∧ 0 < ρ_tilt ∧ ρ_tilt < 1 ∧
      Summable (vTilt (2 * Real.exp θ) (2 * Real.exp (κ * θ)) c₀ γ) ∧
      Summable (vTilt (2 * Real.exp (κ * θ)) (2 * Real.exp θ) c₀ γ) ∧
      (∀ y : PairState,
        Real.exp ((33 / 20 : ℝ) * θ) *
          pairOpTiltedAdj (2 * Real.exp θ) (2 * Real.exp (κ * θ))
            (vTilt (2 * Real.exp θ) (2 * Real.exp (κ * θ)) c₀ γ) y ≤
        ρ_tilt * vTilt (2 * Real.exp θ) (2 * Real.exp (κ * θ)) c₀ γ y) ∧
      (∀ y : PairState,
        Real.exp ((33 / 20 : ℝ) * θ) *
          pairOpTiltedAdj (2 * Real.exp (κ * θ)) (2 * Real.exp θ)
            (vTilt (2 * Real.exp (κ * θ)) (2 * Real.exp θ) c₀ γ) y ≤
        ρ_tilt * vTilt (2 * Real.exp (κ * θ)) (2 * Real.exp θ) c₀ γ y) := by
  refine ⟨thetaTilt, kappaTilt, c0Tilt, gammaTilt, rhoTilt,
    thetaTilt_pos, kappaTilt_pos, by rw [kappaTilt_eq]; norm_num, c0Tilt_pos, gammaTilt_gt_one,
    rhoTilt_pos, rhoTilt_lt_one,
    by rw [← r1Tilt_eq, ← r2Tilt_eq]; exact summable_vTilt r1Tilt_gt_two r2Tilt_gt_two c0Tilt_pos gammaTilt_gt_one,
    by rw [← r1Tilt_eq, ← r2Tilt_eq]; exact summable_vTilt r2Tilt_gt_two r1Tilt_gt_two c0Tilt_pos gammaTilt_gt_one,
    by rw [← r1Tilt_eq, ← r2Tilt_eq]; exact pairOpTiltedAdj_contraction_of_mul_eq r1Tilt_gt_two r2Tilt_gt_two RTilt_mul_eq.symm,
    by rw [← r1Tilt_eq, ← r2Tilt_eq]; exact pairOpTiltedAdj_contraction_of_mul_eq r2Tilt_gt_two r1Tilt_gt_two (by rw [mul_comm, ← RTilt_mul_eq])⟩

/-! ### Multi-Step Pair Paths, NegBin Upper-Tail Chernoff, & Bad-Path Exponential Decay -/

/-- Sum of shifted exponents `∑ i : Fin r, (w i + 1)` for a word `w : Fin r → ℕ`. -/
def wordSum0 {r : ℕ} (w : Fin r → ℕ) : ℕ :=
  ∑ i : Fin r, (w i + 1)

/-- `r`-step transition relation `pairPathRel x y u v` on `PairState` (recursing on the last step so
    `r + (q + 1) = (r + q) + 1` is definitional!). -/
def pairPathRel : ∀ {r : ℕ}, PairState → PairState → (Fin r → ℕ) → (Fin r → ℕ) → Prop
  | 0, x, y, _, _ => x = y
  | r + 1, x, y, u, v =>
      ∃ z : PairState, pairPathRel x z (Fin.init u) (Fin.init v) ∧
        pairStepRel z y (u (Fin.last r)) (v (Fin.last r))

lemma pairPathRel_unique_right : ∀ {r : ℕ} {x y₁ y₂ : PairState} {u v : Fin r → ℕ},
    pairPathRel x y₁ u v → pairPathRel x y₂ u v → y₁ = y₂
  | 0, _, _, _, _, _, h1, h2 => h1.symm.trans h2
  | _ + 1, _, _, _, _, _, ⟨z₁, hp₁, hs₁⟩, ⟨z₂, hp₂, hs₂⟩ => by
      have hz : z₁ = z₂ := pairPathRel_unique_right hp₁ hp₂
      subst hz; exact pairStepRel_unique_right hs₁ hs₂

lemma pairPathRel_unique_left : ∀ {r : ℕ} {x₁ x₂ y : PairState} {u v : Fin r → ℕ},
    pairPathRel x₁ y u v → pairPathRel x₂ y u v → x₁ = x₂
  | 0, _, _, _, _, _, h1, h2 => h1.trans h2.symm
  | _ + 1, _, _, _, _, _, ⟨z₁, hp₁, hs₁⟩, ⟨z₂, hp₂, hs₂⟩ => by
      have hz : z₁ = z₂ := pairStepRel_unique_left hs₁ hs₂
      subst hz; exact pairPathRel_unique_left hp₁ hp₂

/-- Existence of a valid `r`-step path starting at `x` with exponent words `(u, v)`. -/
def pairPathValid {r : ℕ} (x : PairState) (u v : Fin r → ℕ) : Prop :=
  ∃ y : PairState, pairPathRel x y u v

/-- Split a `(r + q)`-step word `w : Fin (r + q) → ℕ` into prefix `Fin r → ℕ` and suffix `Fin q → ℕ`. -/
def wordPrefix {r q : ℕ} (w : Fin (r + q) → ℕ) : Fin r → ℕ :=
  fun i => w (Fin.castAdd q i)

def wordSuffix {r q : ℕ} (w : Fin (r + q) → ℕ) : Fin q → ℕ :=
  fun j => w (Fin.natAdd r j)

def wordAppend {r q : ℕ} (u₁ : Fin r → ℕ) (u₂ : Fin q → ℕ) : Fin (r + q) → ℕ :=
  Fin.append u₁ u₂

def wordSplitEquiv (r q : ℕ) : (Fin (r + q) → ℕ) ≃ (Fin r → ℕ) × (Fin q → ℕ) where
  toFun w := (wordPrefix w, wordSuffix w)
  invFun p := wordAppend p.1 p.2
  left_inv w := by
    funext i
    dsimp only [wordAppend]
    exact Fin.addCases (fun a => by simp [wordPrefix, Fin.append_left]) (fun b => by simp [wordSuffix, Fin.append_right]) i
  right_inv p := by
    ext i
    · simp [wordPrefix, wordAppend, Fin.append_left]
    · simp [wordSuffix, wordAppend, Fin.append_right]

/-- Equivalence `(Fin (r + 1) → ℕ) ≃ (Fin r → ℕ) × ℕ` peeling off the last coordinate. -/
def wordSnocEquiv (r : ℕ) : (Fin (r + 1) → ℕ) ≃ (Fin r → ℕ) × ℕ where
  toFun w := (Fin.init w, w (Fin.last r))
  invFun p := Fin.snoc p.1 p.2
  left_inv w := Fin.snoc_init_self w
  right_inv := fun ⟨w, a⟩ => by ext <;> simp

lemma wordSum0_split {r q : ℕ} (w : Fin (r + q) → ℕ) :
    wordSum0 w = wordSum0 (wordPrefix w) + wordSum0 (wordSuffix w) := by
  unfold wordSum0 wordPrefix wordSuffix
  rw [Fin.sum_univ_add]

lemma wordSum0_snoc {r : ℕ} (w : Fin (r + 1) → ℕ) :
    wordSum0 w = wordSum0 (Fin.init w) + (w (Fin.last r) + 1) := by
  unfold wordSum0; rw [Fin.sum_univ_castSucc]; rfl

lemma wordSum0_fin_snoc {r : ℕ} (w : Fin r → ℕ) (a : ℕ) :
    wordSum0 (Fin.snoc w a) = wordSum0 w + (a + 1) := by
  rw [wordSum0_snoc, Fin.init_snoc, Fin.snoc_last]

lemma wordSum0_ge_len {r : ℕ} (w : Fin r → ℕ) : r ≤ wordSum0 w := by
  unfold wordSum0
  calc r = ∑ _i : Fin r, 1 := by simp
    _ ≤ ∑ i : Fin r, (w i + 1) := Finset.sum_le_sum fun i _ => by omega

lemma pairPathRel_split : ∀ {r q : ℕ} {x y : PairState} {u v : Fin (r + q) → ℕ},
    pairPathRel x y u v ↔
      ∃ z : PairState, pairPathRel x z (wordPrefix u) (wordPrefix v) ∧
        pairPathRel z y (wordSuffix u) (wordSuffix v)
  | r, 0, x, y, u, v => by
      have hu : wordPrefix u = u := by funext i; simp [wordPrefix]
      have hv : wordPrefix v = v := by funext i; simp [wordPrefix]
      simp only [pairPathRel, hu, hv]
      exact ⟨fun h => ⟨y, h, rfl⟩, fun ⟨z, h1, h2⟩ => h2 ▸ h1⟩
  | r, q + 1, x, y, u, v => by
      have hpre_u : wordPrefix (Fin.init u) = wordPrefix u := by
        funext i; dsimp only [wordPrefix, Fin.init]; congr 1
      have hpre_v : wordPrefix (Fin.init v) = wordPrefix v := by
        funext i; dsimp only [wordPrefix, Fin.init]; congr 1
      have hsuf_u : wordSuffix (Fin.init u) = Fin.init (wordSuffix u) := by
        funext i; simp [wordSuffix, Fin.init, Fin.natAdd, Fin.castSucc]
      have hsuf_v : wordSuffix (Fin.init v) = Fin.init (wordSuffix v) := by
        funext i; simp [wordSuffix, Fin.init, Fin.natAdd, Fin.castSucc]
      have hlast_u : u (Fin.last (r + q)) = wordSuffix u (Fin.last q) := by
        simp [wordSuffix, Fin.last, Fin.natAdd]
      have hlast_v : v (Fin.last (r + q)) = wordSuffix v (Fin.last q) := by
        simp [wordSuffix, Fin.last, Fin.natAdd]
      constructor
      · rintro ⟨w, hinit, hlast⟩
        obtain ⟨z, hz1, hz2⟩ := (@pairPathRel_split r q x w (Fin.init u) (Fin.init v)).mp hinit
        rw [hpre_u, hpre_v] at hz1
        rw [hsuf_u, hsuf_v] at hz2
        change pairStepRel w y (u (Fin.last (r + q))) (v (Fin.last (r + q))) at hlast
        rw [hlast_u, hlast_v] at hlast
        exact ⟨z, hz1, ⟨w, hz2, hlast⟩⟩
      · rintro ⟨z, hz1, ⟨w, hw1, hw2⟩⟩
        refine ⟨w, (@pairPathRel_split r q x w (Fin.init u) (Fin.init v)).mpr ⟨z, ?_, ?_⟩, ?_⟩
        · rwa [hpre_u, hpre_v]
        · rwa [hsuf_u, hsuf_v]
        · change pairStepRel w y (u (Fin.last (r + q))) (v (Fin.last (r + q)))
          rwa [hlast_u, hlast_v]

/-- Exact geometric product sum `∑' w : Fin r → ℕ, (s ^ wordSum0 w)⁻¹ = (s - 1)⁻¹ ^ r` for `1 < s`. -/
lemma summable_and_tsum_inv_pow_wordSum0 {s : ℝ} (hs : 1 < s) :
    ∀ r : ℕ, Summable (fun w : Fin r → ℕ => (s ^ wordSum0 w)⁻¹) ∧
      (∑' w : Fin r → ℕ, (s ^ wordSum0 w)⁻¹) = (s - 1)⁻¹ ^ r
  | 0 => by
      refine ⟨(hasSum_fintype _).summable, ?_⟩
      simp [wordSum0]
  | r + 1 => by
      have ih := summable_and_tsum_inv_pow_wordSum0 hs r
      have hs1 : Summable (fun a : ℕ => (s ^ (a + 1))⁻¹) := by
        have hrew : (fun a : ℕ => (s ^ (a + 1))⁻¹) = fun a => s⁻¹ * (s⁻¹) ^ a := by
          ext a; rw [pow_succ', mul_inv, inv_pow]
        rw [hrew]; exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hs)).mul_left _
      have hsum1 : (∑' a : ℕ, (s ^ (a + 1))⁻¹) = (s - 1)⁻¹ := by
        have hrew : (fun a : ℕ => (s ^ (a + 1))⁻¹) = fun a => (s⁻¹) ^ (a + 1) := by ext a; rw [inv_pow]
        rw [hrew, tsum_geom_succ (by positivity) (inv_lt_one_of_one_lt₀ hs)]
        have hs0 : s ≠ 0 := by linarith
        have hs1ne : s - 1 ≠ 0 := by linarith
        field_simp [hs0, hs1ne]
      have hprod : Summable (fun p : (Fin r → ℕ) × ℕ => (s ^ wordSum0 p.1)⁻¹ * (s ^ (p.2 + 1))⁻¹) :=
        Summable.mul_of_nonneg ih.1 hs1 (fun _ => by positivity) (fun _ => by positivity)
      have hcomp : (fun p : (Fin r → ℕ) × ℕ => (s ^ wordSum0 ((wordSnocEquiv r).symm p))⁻¹) =
          fun p => (s ^ wordSum0 p.1)⁻¹ * (s ^ (p.2 + 1))⁻¹ := by
        ext ⟨w, a⟩; change (s ^ wordSum0 (Fin.snoc w a))⁻¹ = _; rw [wordSum0_fin_snoc, pow_add, mul_inv]
      refine ⟨((wordSnocEquiv r).symm.summable_iff).mp (by change Summable (fun p => (s ^ wordSum0 ((wordSnocEquiv r).symm p))⁻¹); rw [hcomp]; exact hprod), ?_⟩
      rw [← (wordSnocEquiv r).symm.tsum_eq, hcomp, ← ih.1.tsum_mul_tsum hs1 hprod, ih.2, hsum1, pow_succ]

/-- **1-Line NegBin(r, 1/2) Upper-Tail Chernoff Bound:**
    `3^r * ∑_{u : Fin r → ℕ, 6 r < wordSum0 u} 2^{-wordSum0 u} ≤ (64 / 81)^r`! -/
lemma negbin_upper_tail_three_pow_le (r : ℕ) :
    (3 : ℝ) ^ r *
      (∑' u : Fin r → ℕ, if 6 * r < wordSum0 u then ((2 : ℝ) ^ wordSum0 u)⁻¹ else 0) ≤
    (64 / 81 : ℝ) ^ r := by
  have h43 : (1 : ℝ) < 4 / 3 := by norm_num
  have hsum43 := summable_and_tsum_inv_pow_wordSum0 h43 r
  have hsum2 := summable_and_tsum_inv_pow_wordSum0 (s := 2) (by norm_num) r
  have hs_ind : Summable (fun u : Fin r → ℕ => if 6 * r < wordSum0 u then ((2 : ℝ) ^ wordSum0 u)⁻¹ else 0) :=
    Summable.of_nonneg_of_le (fun u => by split_ifs <;> positivity)
      (fun u => by split_ifs <;> [exact le_rfl; positivity]) hsum2.1
  have hdom : ∀ u : Fin r → ℕ,
      (if 6 * r < wordSum0 u then ((2 : ℝ) ^ wordSum0 u)⁻¹ else 0) ≤
      ((3 / 2 : ℝ) ^ (6 * r))⁻¹ * (((4 / 3 : ℝ) ^ wordSum0 u)⁻¹) := by
    intro u
    by_cases h : 6 * r < wordSum0 u
    · rw [ite_eq_left h]
      have hpow : (3 / 2 : ℝ) ^ (6 * r) ≤ (3 / 2 : ℝ) ^ wordSum0 u :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hinv : ((3 / 2 : ℝ) ^ wordSum0 u)⁻¹ ≤ ((3 / 2 : ℝ) ^ (6 * r))⁻¹ :=
        inv_anti₀ (by positivity) hpow
      have heq : ((2 : ℝ) ^ wordSum0 u)⁻¹ = ((3 / 2 : ℝ) ^ wordSum0 u)⁻¹ * ((4 / 3 : ℝ) ^ wordSum0 u)⁻¹ := by
        rw [← mul_inv, ← mul_pow]; norm_num
      rw [heq]; exact mul_le_mul_of_nonneg_right hinv (by positivity)
    · rw [ite_eq_right h]; positivity
  calc (3 : ℝ) ^ r * (∑' u : Fin r → ℕ, if 6 * r < wordSum0 u then ((2 : ℝ) ^ wordSum0 u)⁻¹ else 0)
      ≤ (3 : ℝ) ^ r * (∑' u : Fin r → ℕ, ((3 / 2 : ℝ) ^ (6 * r))⁻¹ * ((4 / 3 : ℝ) ^ wordSum0 u)⁻¹) :=
        mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum hdom hs_ind (hsum43.1.mul_left _)) (by positivity)
    _ = (3 : ℝ) ^ r * (((3 / 2 : ℝ) ^ (6 * r))⁻¹ * ((4 / 3 : ℝ) - 1)⁻¹ ^ r) := by
        rw [tsum_mul_left, hsum43.2]
    _ = (64 / 81 : ℝ) ^ r := by
        rw [show (4 / 3 : ℝ) - 1 = (1 / 3 : ℝ) by norm_num, inv_div, div_one,
            pow_mul, ← inv_pow, ← mul_pow, ← mul_pow]
        congr 1; norm_num

/-- **Deterministic 1-step & `q`-step row-sum bound on `pairOpA`:**
    For EVERY `x : PairState`, `∑_{(b₁, c₁)} 1_{pairValid x b₁ c₁} * 3 * 2^{-(b₁+1)} * 2^{-(c₁+1)} ≤ 2`,
    hence for EVERY `q : ℕ`, `∑_{(u, v)} 1_{pairPathValid x u v} * 3^q * 2^{-(B_q + C_q)} ≤ 2^q`! -/
lemma pairStep_row_sum_le_two (x : PairState) :
    (∑' p : ℕ × ℕ, if pairValid x p.1 p.2 then
      (3 : ℝ) * ((2 : ℝ) ^ (p.1 + 1))⁻¹ * ((2 : ℝ) ^ (p.2 + 1))⁻¹ else 0) ≤ 2 := by
  have h1 : ∀ b₁ : ℕ, (∑' c₁ : ℕ, if pairValid x b₁ c₁ then
      (3 : ℝ) * ((2 : ℝ) ^ (c₁ + 1))⁻¹ else 0) ≤ 2 := by
    intro b₁
    -- By `pairValid_iff_mod3`, `(2 : ZMod 3)^{c₁+1} * M = (2 : ZMod 3)^{b₁+1}`, so valid `c₁` have FIXED parity!
    have hpar : ∀ c₁ c₂ : ℕ, pairValid x b₁ c₁ → pairValid x b₁ c₂ → c₁ % 2 = c₂ % 2 := by
      intro c₁ c₂ h1 h2
      rw [pairValid_iff_mod3] at h1 h2
      have hmul_eq : ∀ c : ℕ, (2 : ZMod 3) ^ (c + 1) * (pairAMod x 1 + (2 : ZMod 3) ^ (b₁ + 1) * pairBMod x 1) =
          (2 : ZMod 3) ^ (b₁ + 1) ↔
          (2 : ZMod 3) ^ (c + 1) * pairAMod x 1 + (2 : ZMod 3) ^ (b₁ + c + 2) * pairBMod x 1 = (2 : ZMod 3) ^ (b₁ + 1) := by
        intro c
        rw [mul_add, ← mul_assoc, ← pow_add, show c + 1 + (b₁ + 1) = b₁ + c + 2 by omega]
      rw [← hmul_eq] at h1 h2
      set M : ZMod 3 := pairAMod x 1 + (2 : ZMod 3) ^ (b₁ + 1) * pairBMod x 1
      have h2ne : (2 : ZMod 3) ^ (b₁ + 1) ≠ 0 := by
        intro hz
        have h1 := congrArg (fun t : ZMod 3 => t * invTwo 3 ^ (b₁ + 1)) hz
        have hinv : (2 : ZMod 3) ^ (b₁ + 1) * invTwo 3 ^ (b₁ + 1) = 1 := by
          simpa using pow_two_mul_invTwo_three 1 (b₁ + 1)
        rw [zero_mul, hinv] at h1
        exact one_ne_zero h1
      have hMne : M ≠ 0 := by intro hM0; rw [hM0, mul_zero] at h1; exact h2ne h1.symm
      have heq_pow : (2 : ZMod 3) ^ (c₁ + 1) = (2 : ZMod 3) ^ (c₂ + 1) := by
        have hdiff : ((2 : ZMod 3) ^ (c₁ + 1) - (2 : ZMod 3) ^ (c₂ + 1)) * M = 0 := by
          rw [sub_mul, h1, h2, sub_self]
        -- `ZMod 3` is a field (`Prime 3`), so `M ≠ 0` cancels!
        have : Fact (Nat.Prime 3) := ⟨by decide⟩
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hMne)
      have hmod2 : ∀ c : ℕ, (2 : ZMod 3) ^ (c + 1) = if c % 2 = 0 then 2 else 1 := by
        intro c
        induction c with
        | zero => decide
        | succ k ih =>
          rw [pow_succ, ih]
          by_cases hk : k % 2 = 0
          · rw [ite_eq_left hk, ite_eq_right (by omega)]; decide
          · rw [ite_eq_right hk, ite_eq_left (by omega)]; decide
      rw [hmod2 c₁, hmod2 c₂] at heq_pow
      by_cases h1p : c₁ % 2 = 0 <;> by_cases h2p : c₂ % 2 = 0
      · omega
      · rw [ite_eq_left h1p, ite_eq_right h2p] at heq_pow; exact absurd heq_pow (by decide)
      · rw [ite_eq_right h1p, ite_eq_left h2p] at heq_pow; exact absurd heq_pow (by decide)
      · omega
    have hs_all : Summable (fun c₁ : ℕ => (3 : ℝ) * ((2 : ℝ) ^ (c₁ + 1))⁻¹) := by
      have hrew : (fun c₁ : ℕ => (3 : ℝ) * ((2 : ℝ) ^ (c₁ + 1))⁻¹) = fun c₁ => (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ c₁ := by
        ext c₁; rw [pow_succ', mul_inv, one_div, inv_pow]; ring
      rw [hrew]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hs_ind : Summable (fun c₁ : ℕ => if pairValid x b₁ c₁ then (3 : ℝ) * ((2 : ℝ) ^ (c₁ + 1))⁻¹ else 0) :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; positivity]) hs_all
    by_cases hex : ∃ c₀ : ℕ, pairValid x b₁ c₀
    · obtain ⟨c₀, hc₀⟩ := hex
      by_cases hp : c₀ % 2 = 0
      · -- Only even `c₁ = 2 k`: sum ≤ `∑ 3 * 2^{-(2k+1)} = 2`!
        have hev : Summable (fun c₁ : ℕ => if c₁ % 2 = 0 then (3 : ℝ) * ((2 : ℝ) ^ (c₁ + 1))⁻¹ else 0) :=
          Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
            (fun _ => by split_ifs <;> [exact le_rfl; positivity]) hs_all
        have hle : ∀ c₁ : ℕ, (if pairValid x b₁ c₁ then (3 : ℝ) * ((2 : ℝ) ^ (c₁ + 1))⁻¹ else 0) ≤
            (if c₁ % 2 = 0 then (3 : ℝ) * ((2 : ℝ) ^ (c₁ + 1))⁻¹ else 0) := fun c₁ => by
          by_cases hv : pairValid x b₁ c₁
          · rw [ite_eq_left hv, ite_eq_left (by have := hpar c₁ c₀ hv hc₀; omega)]
          · rw [ite_eq_right hv]; split_ifs <;> positivity
        calc _ ≤ ∑' c₁ : ℕ, if c₁ % 2 = 0 then (3 : ℝ) * ((2 : ℝ) ^ (c₁ + 1))⁻¹ else 0 :=
              Summable.tsum_le_tsum hle hs_ind hev
          _ = ∑' k : ℕ, (3 : ℝ) * ((2 : ℝ) ^ (2 * k + 1))⁻¹ := by
              have hsupp : Function.support (fun c₁ : ℕ => if c₁ % 2 = 0 then (3 : ℝ) * ((2 : ℝ) ^ (c₁ + 1))⁻¹ else 0) ⊆
                  Set.range (fun k : ℕ => 2 * k) := by
                intro c hc; rw [Function.mem_support] at hc
                by_cases h2 : c % 2 = 0
                · exact ⟨c / 2, by dsimp only; omega⟩
                · exact absurd (ite_eq_right h2) hc
              have hinj2 : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp only at h; omega
              rw [← tsum_subtype_eq_of_support_subset hsupp,
                  ← (Equiv.ofInjective (fun k : ℕ => 2 * k) hinj2).tsum_eq]
              refine tsum_congr fun k => by
                change (if (2 * k) % 2 = 0 then (3 : ℝ) * ((2 : ℝ) ^ (2 * k + 1))⁻¹ else 0) = _
                rw [ite_eq_left (by omega)]
          _ = 2 := by
              have hrew : (fun k : ℕ => (3 : ℝ) * ((2 : ℝ) ^ (2 * k + 1))⁻¹) = fun k => (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ k := by
                ext k; rw [pow_succ, pow_mul, mul_inv, one_div, inv_pow]; norm_num; ring
              rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      · -- Only odd `c₁ = 2 k + 1`: sum ≤ `1 ≤ 2`!
        have hodd : Summable (fun c₁ : ℕ => if c₁ % 2 = 1 then (3 : ℝ) * ((2 : ℝ) ^ (c₁ + 1))⁻¹ else 0) :=
          Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
            (fun _ => by split_ifs <;> [exact le_rfl; positivity]) hs_all
        have hle : ∀ c₁ : ℕ, (if pairValid x b₁ c₁ then (3 : ℝ) * ((2 : ℝ) ^ (c₁ + 1))⁻¹ else 0) ≤
            (if c₁ % 2 = 1 then (3 : ℝ) * ((2 : ℝ) ^ (c₁ + 1))⁻¹ else 0) := fun c₁ => by
          by_cases hv : pairValid x b₁ c₁
          · rw [ite_eq_left hv, ite_eq_left (by have := hpar c₁ c₀ hv hc₀; omega)]
          · rw [ite_eq_right hv]; split_ifs <;> positivity
        calc _ ≤ ∑' c₁ : ℕ, if c₁ % 2 = 1 then (3 : ℝ) * ((2 : ℝ) ^ (c₁ + 1))⁻¹ else 0 :=
              Summable.tsum_le_tsum hle hs_ind hodd
          _ = ∑' k : ℕ, (3 : ℝ) * ((2 : ℝ) ^ (2 * k + 2))⁻¹ := by
              have hsupp : Function.support (fun c₁ : ℕ => if c₁ % 2 = 1 then (3 : ℝ) * ((2 : ℝ) ^ (c₁ + 1))⁻¹ else 0) ⊆
                  Set.range (fun k : ℕ => 2 * k + 1) := by
                intro c hc; rw [Function.mem_support] at hc
                by_cases h2 : c % 2 = 1
                · exact ⟨c / 2, by dsimp only; omega⟩
                · exact absurd (ite_eq_right h2) hc
              have hinj21 : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by dsimp only at h; omega
              rw [← tsum_subtype_eq_of_support_subset hsupp,
                  ← (Equiv.ofInjective (fun k : ℕ => 2 * k + 1) hinj21).tsum_eq]
              refine tsum_congr fun k => by
                change (if (2 * k + 1) % 2 = 1 then (3 : ℝ) * ((2 : ℝ) ^ (2 * k + 1 + 1))⁻¹ else 0) = _
                rw [ite_eq_left (by omega)]
          _ = 1 := by
              have hrew : (fun k : ℕ => (3 : ℝ) * ((2 : ℝ) ^ (2 * k + 2))⁻¹) = fun k => (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
                ext k; rw [pow_add, pow_mul, mul_inv, one_div, inv_pow]; norm_num; ring
              rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
          _ ≤ 2 := by norm_num
    · have h0 : ∀ c₁ : ℕ, (if pairValid x b₁ c₁ then (3 : ℝ) * ((2 : ℝ) ^ (c₁ + 1))⁻¹ else 0) = 0 := fun c₁ =>
        ite_eq_right (fun h => hex ⟨c₁, h⟩)
      simp [h0]
  have hs_geom : Summable (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹) := by
    have hrew : (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹) = fun a => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ a := by
      ext a; rw [pow_succ', mul_inv, one_div, inv_pow]
    rw [hrew]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hs_prod_dom : Summable (fun p : ℕ × ℕ => (3 : ℝ) * ((2 : ℝ) ^ (p.1 + 1))⁻¹ * ((2 : ℝ) ^ (p.2 + 1))⁻¹) :=
    ((Summable.mul_of_nonneg hs_geom hs_geom (fun _ => by positivity) (fun _ => by positivity)).mul_left 3).congr
      fun p => by ring
  have hs_prod : Summable (fun p : ℕ × ℕ =>
      if pairValid x p.1 p.2 then (3 : ℝ) * ((2 : ℝ) ^ (p.1 + 1))⁻¹ * ((2 : ℝ) ^ (p.2 + 1))⁻¹ else 0) :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> [exact le_rfl; positivity]) hs_prod_dom
  rw [hs_prod.tsum_prod]
  have hrow_eq : ∀ b₁ : ℕ,
      (∑' c₁ : ℕ, if pairValid x b₁ c₁ then (3 : ℝ) * ((2 : ℝ) ^ (b₁ + 1))⁻¹ * ((2 : ℝ) ^ (c₁ + 1))⁻¹ else 0) =
      ((2 : ℝ) ^ (b₁ + 1))⁻¹ * (∑' c₁ : ℕ, if pairValid x b₁ c₁ then (3 : ℝ) * ((2 : ℝ) ^ (c₁ + 1))⁻¹ else 0) := by
    intro b₁; rw [← tsum_mul_left]; refine tsum_congr fun c₁ => by split_ifs <;> ring
  simp_rw [hrow_eq]
  have hsum_row : Summable (fun b₁ : ℕ => ((2 : ℝ) ^ (b₁ + 1))⁻¹ *
      ∑' c₁ : ℕ, if pairValid x b₁ c₁ then (3 : ℝ) * ((2 : ℝ) ^ (c₁ + 1))⁻¹ else 0) := by
    refine Summable.of_nonneg_of_le (fun b₁ => mul_nonneg (by positivity) (tsum_nonneg fun _ => by split_ifs <;> positivity))
      (fun b₁ => mul_le_mul_of_nonneg_left (h1 b₁) (by positivity)) (hs_geom.mul_right 2)
  calc _ ≤ ∑' b₁ : ℕ, ((2 : ℝ) ^ (b₁ + 1))⁻¹ * 2 :=
        Summable.tsum_le_tsum (fun b₁ => mul_le_mul_of_nonneg_left (h1 b₁) (by positivity)) hsum_row (hs_geom.mul_right 2)
    _ = (∑' b₁ : ℕ, ((2 : ℝ) ^ (b₁ + 1))⁻¹) * 2 := tsum_mul_right
    _ = 2 := by
        have hrew : (fun b₁ : ℕ => ((2 : ℝ) ^ (b₁ + 1))⁻¹) = fun b₁ => (1 / 2 : ℝ) ^ (b₁ + 1) := by
          ext b₁; rw [one_div, inv_pow]
        rw [hrew, tsum_geom_succ (by norm_num) (by norm_num)]; norm_num

/-- `q`-step row-sum bound: `∀ q x`, `∑_{(u, v)} 1_{pairPathValid x u v} * 3^q * 2^{-(B_q + C_q)} ≤ 2^q`! -/
lemma pairPath_row_sum_le_two_pow : ∀ (q : ℕ) (x : PairState),
    (∑' p : (Fin q → ℕ) × (Fin q → ℕ),
      if pairPathValid x p.1 p.2 then
        (3 : ℝ) ^ q * ((2 : ℝ) ^ wordSum0 p.1)⁻¹ * ((2 : ℝ) ^ wordSum0 p.2)⁻¹
      else 0) ≤ (2 : ℝ) ^ q
  | 0, x => by
      rw [tsum_fintype]
      have h : ∀ p : (Fin 0 → ℕ) × (Fin 0 → ℕ), p = (Fin.elim0, Fin.elim0) := by
        rintro ⟨u, v⟩; ext i <;> exact Fin.elim0 i
      have hcard : (Finset.univ : Finset ((Fin 0 → ℕ) × (Fin 0 → ℕ))) = {(Fin.elim0, Fin.elim0)} := by
        ext p; simp [h p]
      rw [hcard, Finset.sum_singleton]
      have hv : pairPathValid x Fin.elim0 Fin.elim0 := ⟨x, rfl⟩
      rw [ite_eq_left hv]; simp [wordSum0]
  | q + 1, x => by
      have hsum2 := summable_and_tsum_inv_pow_wordSum0 (s := 2) (by norm_num) (q + 1)
      have hs_dom : Summable (fun p : (Fin (q + 1) → ℕ) × (Fin (q + 1) → ℕ) =>
          (3 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ wordSum0 p.1)⁻¹ * ((2 : ℝ) ^ wordSum0 p.2)⁻¹) :=
        ((Summable.mul_of_nonneg hsum2.1 hsum2.1 (fun _ => by positivity) (fun _ => by positivity)).mul_left ((3 : ℝ) ^ (q + 1))).congr
          fun p => by ring
      have hs_lhs : Summable (fun p : (Fin (q + 1) → ℕ) × (Fin (q + 1) → ℕ) =>
          if pairPathValid x p.1 p.2 then
            (3 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ wordSum0 p.1)⁻¹ * ((2 : ℝ) ^ wordSum0 p.2)⁻¹
          else 0) :=
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun _ => by split_ifs <;> [exact le_rfl; positivity]) hs_dom
      -- Peel off the LAST step via `wordSnocEquiv q`!
      let e : ((Fin q → ℕ) × (Fin q → ℕ)) × (ℕ × ℕ) ≃ (Fin (q + 1) → ℕ) × (Fin (q + 1) → ℕ) :=
        { toFun := fun t => (Fin.snoc t.1.1 t.2.1, Fin.snoc t.1.2 t.2.2)
          invFun := fun p => ((Fin.init p.1, Fin.init p.2), (p.1 (Fin.last q), p.2 (Fin.last q)))
          left_inv := fun ⟨⟨u, v⟩, ⟨a, b⟩⟩ => by
            ext <;> simp [Fin.init_snoc, Fin.snoc_last]
          right_inv := fun ⟨u, v⟩ => Prod.ext (Fin.snoc_init_self u) (Fin.snoc_init_self v) }
      rw [← e.tsum_eq]
      have hs_e : Summable (fun c : ((Fin q → ℕ) × (Fin q → ℕ)) × (ℕ × ℕ) =>
          if pairPathValid x (e c).1 (e c).2 then
            (3 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ wordSum0 (e c).1)⁻¹ * ((2 : ℝ) ^ wordSum0 (e c).2)⁻¹
          else 0) := (e.summable_iff).mpr hs_lhs
      rw [hs_e.tsum_prod]
      have hterm_eq : ∀ uv : (Fin q → ℕ) × (Fin q → ℕ),
          (∑' bc : ℕ × ℕ,
            if pairPathValid x (Fin.snoc uv.1 bc.1) (Fin.snoc uv.2 bc.2) then
              (3 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ wordSum0 (Fin.snoc uv.1 bc.1))⁻¹ *
                ((2 : ℝ) ^ wordSum0 (Fin.snoc uv.2 bc.2))⁻¹
            else 0) ≤
          (if pairPathValid x uv.1 uv.2 then
            (3 : ℝ) ^ q * ((2 : ℝ) ^ wordSum0 uv.1)⁻¹ * ((2 : ℝ) ^ wordSum0 uv.2)⁻¹ * 2
          else 0) := by
        intro ⟨u, v⟩
        by_cases hv : pairPathValid x u v
        · rw [ite_eq_left hv]
          obtain ⟨z, hz⟩ := hv
          have hiff : ∀ bc : ℕ × ℕ, pairPathValid x (Fin.snoc u bc.1) (Fin.snoc v bc.2) ↔ pairValid z bc.1 bc.2 := by
            intro ⟨b₁, c₁⟩
            constructor
            · rintro ⟨y, z', hz', hstep⟩
              rw [Fin.init_snoc, Fin.init_snoc] at hz'
              rw [Fin.snoc_last, Fin.snoc_last] at hstep
              have hzeq : z' = z := pairPathRel_unique_right hz' hz
              subst hzeq; exact ⟨y, hstep⟩
            · rintro ⟨y, hstep⟩
              refine ⟨y, z, ?_, ?_⟩
              · rwa [Fin.init_snoc, Fin.init_snoc]
              · rwa [Fin.snoc_last, Fin.snoc_last]
          have hrew : (fun bc : ℕ × ℕ =>
              if pairPathValid x (Fin.snoc u bc.1) (Fin.snoc v bc.2) then
                (3 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ wordSum0 (Fin.snoc u bc.1))⁻¹ *
                  ((2 : ℝ) ^ wordSum0 (Fin.snoc v bc.2))⁻¹
              else 0) =
              fun bc => ((3 : ℝ) ^ q * ((2 : ℝ) ^ wordSum0 u)⁻¹ * ((2 : ℝ) ^ wordSum0 v)⁻¹) *
                (if pairValid z bc.1 bc.2 then (3 : ℝ) * ((2 : ℝ) ^ (bc.1 + 1))⁻¹ * ((2 : ℝ) ^ (bc.2 + 1))⁻¹ else 0) := by
            ext ⟨b₁, c₁⟩
            by_cases hstep : pairValid z b₁ c₁
            · rw [ite_eq_left ((hiff (b₁, c₁)).mpr hstep), ite_eq_left hstep,
                  wordSum0_fin_snoc, wordSum0_fin_snoc, pow_succ (3 : ℝ), pow_add (2 : ℝ), pow_add (2 : ℝ),
                  mul_inv, mul_inv]
              ring
            · rw [ite_eq_right (mt (hiff (b₁, c₁)).mp hstep), ite_eq_right hstep, mul_zero]
          rw [hrew, tsum_mul_left]
          exact mul_le_mul_of_nonneg_left (pairStep_row_sum_le_two z) (by positivity)
        · rw [ite_eq_right hv]
          have h0 : ∀ bc : ℕ × ℕ, ¬ pairPathValid x (Fin.snoc u bc.1) (Fin.snoc v bc.2) := by
            rintro ⟨b₁, c₁⟩ ⟨y, z', hz', _⟩
            rw [Fin.init_snoc, Fin.init_snoc] at hz'
            exact hv ⟨z', hz'⟩
          simp [h0]
      have hsum2_q := summable_and_tsum_inv_pow_wordSum0 (s := 2) (by norm_num) q
      have hs_q : Summable (fun uv : (Fin q → ℕ) × (Fin q → ℕ) =>
          if pairPathValid x uv.1 uv.2 then
            (3 : ℝ) ^ q * ((2 : ℝ) ^ wordSum0 uv.1)⁻¹ * ((2 : ℝ) ^ wordSum0 uv.2)⁻¹ * 2
          else 0) :=
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun _ => by split_ifs <;> [exact le_rfl; positivity])
          ((((Summable.mul_of_nonneg hsum2_q.1 hsum2_q.1 (fun _ => by positivity) (fun _ => by positivity)).mul_left ((3 : ℝ) ^ q)).mul_right 2).congr
            fun p => by ring)
      have hs_inner : Summable (fun uv : (Fin q → ℕ) × (Fin q → ℕ) =>
          ∑' bc : ℕ × ℕ,
            if pairPathValid x (Fin.snoc uv.1 bc.1) (Fin.snoc uv.2 bc.2) then
              (3 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ wordSum0 (Fin.snoc uv.1 bc.1))⁻¹ *
                ((2 : ℝ) ^ wordSum0 (Fin.snoc uv.2 bc.2))⁻¹
            else 0) :=
        Summable.of_nonneg_of_le (fun uv => tsum_nonneg fun _ => by split_ifs <;> positivity) hterm_eq hs_q
      have hrew_q : (fun uv : (Fin q → ℕ) × (Fin q → ℕ) =>
          if pairPathValid x uv.1 uv.2 then
            (3 : ℝ) ^ q * ((2 : ℝ) ^ wordSum0 uv.1)⁻¹ * ((2 : ℝ) ^ wordSum0 uv.2)⁻¹ * 2
          else 0) =
          fun uv => (if pairPathValid x uv.1 uv.2 then
            (3 : ℝ) ^ q * ((2 : ℝ) ^ wordSum0 uv.1)⁻¹ * ((2 : ℝ) ^ wordSum0 uv.2)⁻¹ else 0) * 2 := by
        ext uv; split_ifs <;> ring
      calc _ ≤ ∑' uv : (Fin q → ℕ) × (Fin q → ℕ),
              if pairPathValid x uv.1 uv.2 then
                (3 : ℝ) ^ q * ((2 : ℝ) ^ wordSum0 uv.1)⁻¹ * ((2 : ℝ) ^ wordSum0 uv.2)⁻¹ * 2
              else 0 := Summable.tsum_le_tsum hterm_eq hs_inner hs_q
        _ = (∑' uv : (Fin q → ℕ) × (Fin q → ℕ),
              if pairPathValid x uv.1 uv.2 then
                (3 : ℝ) ^ q * ((2 : ℝ) ^ wordSum0 uv.1)⁻¹ * ((2 : ℝ) ^ wordSum0 uv.2)⁻¹
              else 0) * 2 := by rw [hrew_q, tsum_mul_right]
        _ ≤ (2 : ℝ) ^ q * 2 := mul_le_mul_of_nonneg_right (pairPath_row_sum_le_two_pow q x) (by norm_num)
        _ = (2 : ℝ) ^ (q + 1) := by rw [pow_succ]

/-- `r`-step tilted pushforward mass `pushTilt r₁ r₂ x₀ r y`: sum of tilted weights of all `r`-step paths `x₀ → y`. -/
noncomputable def pushTilt (r₁ r₂ : ℝ) (x₀ : PairState) (r : ℕ) (y : PairState) : ℝ :=
  ∑' p : (Fin r → ℕ) × (Fin r → ℕ),
    if pairPathRel x₀ y p.1 p.2 then
      (3 : ℝ) ^ r * (r₁ ^ wordSum0 p.1)⁻¹ * (r₂ ^ wordSum0 p.2)⁻¹
    else 0

lemma pushTilt_nonneg {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (x₀ : PairState) (r : ℕ) (y : PairState) :
    0 ≤ pushTilt r₁ r₂ x₀ r y :=
  tsum_nonneg fun _ => by split_ifs <;> positivity

/-- Exact 1-step recursion & Lyapunov domination for `pushTilt`! -/
lemma pushTilt_le_vTilt {r₁ r₂ : ℝ} (hr₁ : 2 < r₁) (hr₂ : 2 < r₂)
    (hmul : r₁ * r₂ = RTilt) (x₀ : PairState) :
    ∀ (r : ℕ) (y : PairState),
      pushTilt r₁ r₂ x₀ r y ≤
        (vTilt r₁ r₂ c0Tilt gammaTilt x₀)⁻¹ *
          (rhoTilt * Real.exp (-((33 / 20 : ℝ) * thetaTilt))) ^ r *
          vTilt r₁ r₂ c0Tilt gammaTilt y
  | 0, y => by
      unfold pushTilt
      rw [tsum_fintype]
      have h : ∀ p : (Fin 0 → ℕ) × (Fin 0 → ℕ), p = (Fin.elim0, Fin.elim0) := by
        rintro ⟨u, v⟩; ext i <;> exact Fin.elim0 i
      have hcard : (Finset.univ : Finset ((Fin 0 → ℕ) × (Fin 0 → ℕ))) = {(Fin.elim0, Fin.elim0)} := by
        ext p; simp [h p]
      rw [hcard, Finset.sum_singleton]
      have hv0 : 0 < vTilt r₁ r₂ c0Tilt gammaTilt x₀ := vTilt_pos (by linarith) (by linarith) c0Tilt_pos gammaTilt x₀
      have hvy : 0 < vTilt r₁ r₂ c0Tilt gammaTilt y := vTilt_pos (by linarith) (by linarith) c0Tilt_pos gammaTilt y
      by_cases hxy : x₀ = y
      · subst hxy
        have hr0 : pairPathRel x₀ x₀ Fin.elim0 Fin.elim0 := rfl
        rw [ite_eq_left hr0]; simp only [wordSum0, Finset.univ_eq_empty, Finset.sum_empty, pow_zero,
          inv_one, mul_one, inv_mul_cancel₀ hv0.ne', le_refl]
      · have hr0 : ¬ pairPathRel x₀ y Fin.elim0 Fin.elim0 := hxy
        rw [ite_eq_right hr0]; positivity
  | r + 1, y => by
      have ih := pushTilt_le_vTilt hr₁ hr₂ hmul x₀ r
      have hr₁_gt1 : 1 < r₁ := by linarith
      have hr₂_gt1 : 1 < r₂ := by linarith
      have hs1 := summable_and_tsum_inv_pow_wordSum0 hr₁_gt1 (r + 1)
      have hs2 := summable_and_tsum_inv_pow_wordSum0 hr₂_gt1 (r + 1)
      have hs_dom : Summable (fun p : (Fin (r + 1) → ℕ) × (Fin (r + 1) → ℕ) =>
          (3 : ℝ) ^ (r + 1) * (r₁ ^ wordSum0 p.1)⁻¹ * (r₂ ^ wordSum0 p.2)⁻¹) :=
        ((Summable.mul_of_nonneg hs1.1 hs2.1 (fun _ => by positivity) (fun _ => by positivity)).mul_left ((3 : ℝ) ^ (r + 1))).congr
          fun p => by ring
      have hs_push : Summable (fun p : (Fin (r + 1) → ℕ) × (Fin (r + 1) → ℕ) =>
          if pairPathRel x₀ y p.1 p.2 then
            (3 : ℝ) ^ (r + 1) * (r₁ ^ wordSum0 p.1)⁻¹ * (r₂ ^ wordSum0 p.2)⁻¹
          else 0) :=
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun _ => by split_ifs <;> [exact le_rfl; positivity]) hs_dom
      -- Peel off the LAST step `(b₁, c₁)`!
      let e : (ℕ × ℕ) × ((Fin r → ℕ) × (Fin r → ℕ)) ≃ (Fin (r + 1) → ℕ) × (Fin (r + 1) → ℕ) :=
        { toFun := fun t => (Fin.snoc t.2.1 t.1.1, Fin.snoc t.2.2 t.1.2)
          invFun := fun p => ((p.1 (Fin.last r), p.2 (Fin.last r)), (Fin.init p.1, Fin.init p.2))
          left_inv := fun ⟨⟨a, b⟩, ⟨u, v⟩⟩ => by ext <;> simp [Fin.init_snoc, Fin.snoc_last]
          right_inv := fun ⟨u, v⟩ => Prod.ext (Fin.snoc_init_self u) (Fin.snoc_init_self v) }
      unfold pushTilt
      rw [← e.tsum_eq]
      have hs_e : Summable (fun c : (ℕ × ℕ) × ((Fin r → ℕ) × (Fin r → ℕ)) =>
          if pairPathRel x₀ y (e c).1 (e c).2 then
            (3 : ℝ) ^ (r + 1) * (r₁ ^ wordSum0 (e c).1)⁻¹ * (r₂ ^ wordSum0 (e c).2)⁻¹
          else 0) := (e.summable_iff).mpr hs_push
      rw [hs_e.tsum_prod]
      have hbc_eq : ∀ bc : ℕ × ℕ,
          (∑' uv : (Fin r → ℕ) × (Fin r → ℕ),
            if pairPathRel x₀ y (Fin.snoc uv.1 bc.1) (Fin.snoc uv.2 bc.2) then
              (3 : ℝ) ^ (r + 1) * (r₁ ^ wordSum0 (Fin.snoc uv.1 bc.1))⁻¹ *
                (r₂ ^ wordSum0 (Fin.snoc uv.2 bc.2))⁻¹
            else 0) =
          if h : ∃ z : PairState, pairStepRel z y bc.1 bc.2 then
            (3 : ℝ) * (r₁ ^ (bc.1 + 1))⁻¹ * (r₂ ^ (bc.2 + 1))⁻¹ * pushTilt r₁ r₂ x₀ r h.choose
          else 0 := by
        intro ⟨b₁, c₁⟩
        by_cases h : ∃ z : PairState, pairStepRel z y b₁ c₁
        · rw [dite_eq_left h]
          set z₀ := h.choose
          have hz₀ : pairStepRel z₀ y b₁ c₁ := h.choose_spec
          unfold pushTilt
          rw [← tsum_mul_left]
          refine tsum_congr fun ⟨u, v⟩ => ?_
          have hiff : pairPathRel x₀ y (Fin.snoc u b₁) (Fin.snoc v c₁) ↔ pairPathRel x₀ z₀ u v := by
            constructor
            · rintro ⟨z', hp, hst⟩
              rw [Fin.init_snoc, Fin.init_snoc] at hp
              rw [Fin.snoc_last, Fin.snoc_last] at hst
              have : z' = z₀ := pairStepRel_unique_left hst hz₀
              rwa [← this]
            · intro hp
              exact ⟨z₀, by rwa [Fin.init_snoc, Fin.init_snoc], by rwa [Fin.snoc_last, Fin.snoc_last]⟩
          by_cases hp : pairPathRel x₀ z₀ u v
          · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp, wordSum0_fin_snoc, wordSum0_fin_snoc,
                pow_succ, pow_add, pow_add, mul_inv, mul_inv]; ring
          · rw [ite_eq_right (mt hiff.mp hp), ite_eq_right hp, mul_zero]
        · rw [dite_eq_right h]
          have h0 : ∀ uv : (Fin r → ℕ) × (Fin r → ℕ),
              ¬ pairPathRel x₀ y (Fin.snoc uv.1 b₁) (Fin.snoc uv.2 c₁) := by
            rintro ⟨u, v⟩ ⟨z', _, hst⟩
            rw [Fin.snoc_last, Fin.snoc_last] at hst
            exact h ⟨z', hst⟩
          rw [tsum_congr (fun uv => ite_eq_right (h0 uv)), tsum_zero]
      have hswap_bc : (∑' (b : ℕ × ℕ) (c : (Fin r → ℕ) × (Fin r → ℕ)),
          if pairPathRel x₀ y (e (b, c)).1 (e (b, c)).2 then
            (3 : ℝ) ^ (r + 1) * (r₁ ^ wordSum0 (e (b, c)).1)⁻¹ * (r₂ ^ wordSum0 (e (b, c)).2)⁻¹
          else 0) =
          ∑' bc : ℕ × ℕ,
            if h : ∃ z : PairState, pairStepRel z y bc.1 bc.2 then
              (3 : ℝ) * (r₁ ^ (bc.1 + 1))⁻¹ * (r₂ ^ (bc.2 + 1))⁻¹ * pushTilt r₁ r₂ x₀ r h.choose
            else 0 := tsum_congr fun bc => hbc_eq bc
      rw [hswap_bc]
      -- Now apply IH pointwise to `pushTilt r₁ r₂ x₀ r h.choose ≤ C * vTilt ... h.choose`!
      set C : ℝ := (vTilt r₁ r₂ c0Tilt gammaTilt x₀)⁻¹ * (rhoTilt * Real.exp (-((33 / 20 : ℝ) * thetaTilt))) ^ r
      have hC_nn : 0 ≤ C := by
        dsimp only [C]
        have := vTilt_pos (by linarith : 0 < r₁) (by linarith : 0 < r₂) c0Tilt_pos gammaTilt x₀
        have := rhoTilt_pos
        positivity
      have hsum_adj : Summable (fun bc : ℕ × ℕ =>
          if h : ∃ z : PairState, pairStepRel z y bc.1 bc.2 then
            (3 : ℝ) * (r₁ ^ (bc.1 + 1))⁻¹ * (r₂ ^ (bc.2 + 1))⁻¹ * vTilt r₁ r₂ c0Tilt gammaTilt h.choose
          else 0) := by
        have h1 : Summable (fun a : ℕ => (r₁ ^ (a + 1))⁻¹) := by
          have hrew : (fun a : ℕ => (r₁ ^ (a + 1))⁻¹) = fun a => r₁⁻¹ * (r₁⁻¹) ^ a := by
            ext a; rw [pow_succ', mul_inv, inv_pow]
          rw [hrew]; exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr₁_gt1)).mul_left _
        have h2 : Summable (fun a : ℕ => (r₂ ^ (a + 1))⁻¹) := by
          have hrew : (fun a : ℕ => (r₂ ^ (a + 1))⁻¹) = fun a => r₂⁻¹ * (r₂⁻¹) ^ a := by
            ext a; rw [pow_succ', mul_inv, inv_pow]
          rw [hrew]; exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr₂_gt1)).mul_left _
        have hv_ub : ∀ z : PairState, vTilt r₁ r₂ c0Tilt gammaTilt z ≤ c0Tilt ^ (-gammaTilt) := by
          intro z
          have hphi_ub : ∀ u : ℝ, phiTilt c0Tilt gammaTilt u ≤ c0Tilt ^ (-gammaTilt) := fun u => by
            unfold phiTilt
            rw [Real.rpow_neg (by positivity), Real.rpow_neg c0Tilt_pos.le]
            refine inv_anti₀ (Real.rpow_pos_of_pos c0Tilt_pos gammaTilt) ?_
            calc c0Tilt ^ gammaTilt = (c0Tilt ^ 2) ^ (gammaTilt / 2) := by
                  rw [← Real.rpow_natCast c0Tilt 2, ← Real.rpow_mul c0Tilt_pos.le]; congr 1; ring
              _ ≤ _ := Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg (u - 1)]) (by linarith [gammaTilt_gt_one])
          cases z with
          | pos s b _ =>
            simp only [vTilt]
            have hinv : (r₂ ^ (s + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
            exact (mul_le_of_le_one_left (phiTilt_pos c0Tilt_pos _ _).le hinv).trans (hphi_ub _)
          | zero b _ _ =>
            simp only [vTilt]
            exact (psi0Tilt_le_phiTilt c0Tilt_pos (by linarith [gammaTilt_gt_one]) _).trans (hphi_ub _)
          | neg s b _ =>
            simp only [vTilt]
            have hinv : (r₁ ^ (s + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
            exact (mul_le_of_le_one_left (phiTilt_pos c0Tilt_pos _ _).le hinv).trans (hphi_ub _)
        refine Summable.of_nonneg_of_le (fun bc => by
            split_ifs
            · exact mul_nonneg (by positivity) (vTilt_pos (by linarith) (by linarith) c0Tilt_pos gammaTilt _).le
            · exact le_rfl)
          (fun bc => by
            split_ifs
            · exact mul_le_mul_of_nonneg_left (hv_ub _) (by positivity)
            · have := c0Tilt_pos; positivity)
          ((((Summable.mul_of_nonneg h1 h2 (fun _ => by positivity) (fun _ => by positivity)).mul_left 3).mul_right (c0Tilt ^ (-gammaTilt))).congr
            fun p => by ring)
      have hdom_bc : ∀ bc : ℕ × ℕ,
          (if h : ∃ z : PairState, pairStepRel z y bc.1 bc.2 then
            (3 : ℝ) * (r₁ ^ (bc.1 + 1))⁻¹ * (r₂ ^ (bc.2 + 1))⁻¹ * pushTilt r₁ r₂ x₀ r h.choose
          else 0) ≤
          C * (if h : ∃ z : PairState, pairStepRel z y bc.1 bc.2 then
            (3 : ℝ) * (r₁ ^ (bc.1 + 1))⁻¹ * (r₂ ^ (bc.2 + 1))⁻¹ * vTilt r₁ r₂ c0Tilt gammaTilt h.choose
          else 0) := fun bc => by
        by_cases h : ∃ z : PairState, pairStepRel z y bc.1 bc.2
        · rw [dite_eq_left h, dite_eq_left h]
          have hih := ih h.choose
          have h1 := mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℝ) ≤ (3 : ℝ) * (r₁ ^ (bc.1 + 1))⁻¹ * (r₂ ^ (bc.2 + 1))⁻¹)
          linarith
        · rw [dite_eq_right h, dite_eq_right h, mul_zero]
      have hs_lhs_bc : Summable (fun bc : ℕ × ℕ =>
          if h : ∃ z : PairState, pairStepRel z y bc.1 bc.2 then
            (3 : ℝ) * (r₁ ^ (bc.1 + 1))⁻¹ * (r₂ ^ (bc.2 + 1))⁻¹ * pushTilt r₁ r₂ x₀ r h.choose
          else 0) :=
        Summable.of_nonneg_of_le (fun bc => by
            split_ifs
            · exact mul_nonneg (by positivity) (pushTilt_nonneg (by linarith) (by linarith) x₀ r _)
            · exact le_rfl)
          hdom_bc (hsum_adj.mul_left C)
      have hcontr := pairOpTiltedAdj_contraction_of_mul_eq hr₁ hr₂ hmul y
      have hcontr' : pairOpTiltedAdj r₁ r₂ (vTilt r₁ r₂ c0Tilt gammaTilt) y ≤
          (rhoTilt * Real.exp (-((33 / 20 : ℝ) * thetaTilt))) * vTilt r₁ r₂ c0Tilt gammaTilt y := by
        have := mul_le_mul_of_nonneg_left hcontr (Real.exp_pos (-((33 / 20 : ℝ) * thetaTilt))).le
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
        linarith
      calc _ ≤ ∑' bc : ℕ × ℕ, C * (if h : ∃ z : PairState, pairStepRel z y bc.1 bc.2 then
              (3 : ℝ) * (r₁ ^ (bc.1 + 1))⁻¹ * (r₂ ^ (bc.2 + 1))⁻¹ * vTilt r₁ r₂ c0Tilt gammaTilt h.choose
            else 0) := Summable.tsum_le_tsum hdom_bc hs_lhs_bc (hsum_adj.mul_left C)
        _ = C * pairOpTiltedAdj r₁ r₂ (vTilt r₁ r₂ c0Tilt gammaTilt) y := tsum_mul_left
        _ ≤ C * ((rhoTilt * Real.exp (-((33 / 20 : ℝ) * thetaTilt))) * vTilt r₁ r₂ c0Tilt gammaTilt y) :=
            mul_le_mul_of_nonneg_left hcontr' hC_nn
        _ = (vTilt r₁ r₂ c0Tilt gammaTilt x₀)⁻¹ *
            (rhoTilt * Real.exp (-((33 / 20 : ℝ) * thetaTilt))) ^ (r + 1) *
            vTilt r₁ r₂ c0Tilt gammaTilt y := by dsimp only [C]; rw [pow_succ]; ring

/-- Total `r`-step tilted mass starting from `x₀`:
    `∑_{(u, v)} 1_{pairPathValid x₀ u v} * 3^r * r₁^{-B_r} * r₂^{-C_r} ≤ (v(x₀))⁻¹ * ‖v‖_1 * (ρ_tilt * e^{-(33/20) θ})^r`! -/
lemma total_tilted_mass_le {r₁ r₂ : ℝ} (hr₁ : 2 < r₁) (hr₂ : 2 < r₂)
    (hmul : r₁ * r₂ = RTilt) (x₀ : PairState) (r : ℕ) :
    (∑' p : (Fin r → ℕ) × (Fin r → ℕ),
      if pairPathValid x₀ p.1 p.2 then
        (3 : ℝ) ^ r * (r₁ ^ wordSum0 p.1)⁻¹ * (r₂ ^ wordSum0 p.2)⁻¹
      else 0) ≤
    (vTilt r₁ r₂ c0Tilt gammaTilt x₀)⁻¹ *
      (∑' y : PairState, vTilt r₁ r₂ c0Tilt gammaTilt y) *
      (rhoTilt * Real.exp (-((33 / 20 : ℝ) * thetaTilt))) ^ r := by
  have hs_v : Summable (vTilt r₁ r₂ c0Tilt gammaTilt) :=
    summable_vTilt hr₁ hr₂ c0Tilt_pos gammaTilt_gt_one
  have hs1 := summable_and_tsum_inv_pow_wordSum0 (by linarith : 1 < r₁) r
  have hs2 := summable_and_tsum_inv_pow_wordSum0 (by linarith : 1 < r₂) r
  have hs_dom : Summable (fun p : (Fin r → ℕ) × (Fin r → ℕ) =>
      (3 : ℝ) ^ r * (r₁ ^ wordSum0 p.1)⁻¹ * (r₂ ^ wordSum0 p.2)⁻¹) :=
    ((Summable.mul_of_nonneg hs1.1 hs2.1 (fun _ => by positivity) (fun _ => by positivity)).mul_left ((3 : ℝ) ^ r)).congr
      fun p => by ring
  let g : PairState × ((Fin r → ℕ) × (Fin r → ℕ)) → ℝ := fun q =>
    if pairPathRel x₀ q.1 q.2.1 q.2.2 then
      (3 : ℝ) ^ r * (r₁ ^ wordSum0 q.2.1)⁻¹ * (r₂ ^ wordSum0 q.2.2)⁻¹
    else 0
  have hg_nn : ∀ q, 0 ≤ g q := fun q => by dsimp only [g]; split_ifs <;> positivity
  -- Fiber sum over `y : PairState` for fixed `(u, v)` has at most ONE nonzero term (by `pairPathRel_unique_right`)!
  have hfiber_y : ∀ p : (Fin r → ℕ) × (Fin r → ℕ),
      Summable (fun y : PairState => g (y, p)) ∧
      (∑' y : PairState, g (y, p)) =
        if pairPathValid x₀ p.1 p.2 then
          (3 : ℝ) ^ r * (r₁ ^ wordSum0 p.1)⁻¹ * (r₂ ^ wordSum0 p.2)⁻¹
        else 0 := by
    intro ⟨u, v⟩
    by_cases hv : pairPathValid x₀ u v
    · obtain ⟨y₀, hy₀⟩ := hv
      have hsupp : ∀ y : PairState, y ≠ y₀ → g (y, (u, v)) = 0 := fun y hne => by
        dsimp only [g]; exact ite_eq_right fun h => hne (pairPathRel_unique_right h hy₀)
      refine ⟨summable_of_ne_finset_zero (s := {y₀}) (fun y hy => hsupp y (Finset.notMem_singleton.mp hy)), ?_⟩
      rw [tsum_eq_single y₀ hsupp, ite_eq_left ⟨y₀, hy₀⟩]
      dsimp only [g]; exact ite_eq_left hy₀
    · have h0 : ∀ y : PairState, g (y, (u, v)) = 0 := fun y => by
        dsimp only [g]; exact ite_eq_right fun h => hv ⟨y, h⟩
      refine ⟨by simp [h0], ?_⟩
      rw [ite_eq_right hv]; simp [h0]
  have hs_p_valid : Summable (fun p : (Fin r → ℕ) × (Fin r → ℕ) => ∑' y : PairState, g (y, p)) := by
    simp_rw [(hfiber_y _).2]
    exact Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> [exact le_rfl; positivity]) hs_dom
  have hs_g : Summable g := by
    rw [← (Equiv.prodComm ((Fin r → ℕ) × (Fin r → ℕ)) PairState).summable_iff]
    exact (summable_prod_of_nonneg (fun q => hg_nn _)).mpr ⟨fun p => (hfiber_y p).1, hs_p_valid⟩
  have hswap : (∑' p : (Fin r → ℕ) × (Fin r → ℕ), ∑' y : PairState, g (y, p)) =
      ∑' y : PairState, pushTilt r₁ r₂ x₀ r y := by
    have hs_g' : Summable (fun q : ((Fin r → ℕ) × (Fin r → ℕ)) × PairState => g (q.2, q.1)) :=
      (Equiv.prodComm ((Fin r → ℕ) × (Fin r → ℕ)) PairState).summable_iff.mpr hs_g
    calc (∑' p : (Fin r → ℕ) × (Fin r → ℕ), ∑' y : PairState, g (y, p))
        = ∑' q : ((Fin r → ℕ) × (Fin r → ℕ)) × PairState, g (q.2, q.1) := hs_g'.tsum_prod.symm
      _ = ∑' q : PairState × ((Fin r → ℕ) × (Fin r → ℕ)), g q :=
          (Equiv.prodComm ((Fin r → ℕ) × (Fin r → ℕ)) PairState).tsum_eq g
      _ = ∑' y : PairState, pushTilt r₁ r₂ x₀ r y := hs_g.tsum_prod
  have hpush_le := pushTilt_le_vTilt hr₁ hr₂ hmul x₀ r
  have hs_push_y : Summable (pushTilt r₁ r₂ x₀ r) :=
    Summable.of_nonneg_of_le (fun y => pushTilt_nonneg (by linarith) (by linarith) x₀ r y)
      hpush_le (hs_v.mul_left _)
  calc (∑' p : (Fin r → ℕ) × (Fin r → ℕ),
        if pairPathValid x₀ p.1 p.2 then (3 : ℝ) ^ r * (r₁ ^ wordSum0 p.1)⁻¹ * (r₂ ^ wordSum0 p.2)⁻¹ else 0)
      = ∑' p : (Fin r → ℕ) × (Fin r → ℕ), ∑' y : PairState, g (y, p) := tsum_congr fun p => (hfiber_y p).2.symm
    _ = ∑' y : PairState, pushTilt r₁ r₂ x₀ r y := hswap
    _ ≤ ∑' y : PairState, ((vTilt r₁ r₂ c0Tilt gammaTilt x₀)⁻¹ *
          (rhoTilt * Real.exp (-((33 / 20 : ℝ) * thetaTilt))) ^ r) * vTilt r₁ r₂ c0Tilt gammaTilt y :=
        Summable.tsum_le_tsum hpush_le hs_push_y (hs_v.mul_left _)
    _ = ((vTilt r₁ r₂ c0Tilt gammaTilt x₀)⁻¹ *
          (rhoTilt * Real.exp (-((33 / 20 : ℝ) * thetaTilt))) ^ r) *
        ∑' y : PairState, vTilt r₁ r₂ c0Tilt gammaTilt y := tsum_mul_left
    _ = _ := by ring

/-- Exact `4^{-k}`-cancelled initial-state inverse weight bound for `collatzPairState k hk`! -/
lemma inv_vTilt_collatzPairState_le (k : ℕ) (hk : 1 ≤ k) :
    ((4 : ℝ) ^ k)⁻¹ * (vTilt r1Tilt r2Tilt c0Tilt gammaTilt (collatzPairState k hk))⁻¹ ≤
      (c0Tilt ^ 2 + 1) ^ (gammaTilt / 2) * Real.exp (2 * thetaTilt * k) ∧
    ((4 : ℝ) ^ k)⁻¹ * (vTilt r2Tilt r1Tilt c0Tilt gammaTilt (collatzPairState k hk))⁻¹ ≤
      (c0Tilt ^ 2 + 1) ^ (gammaTilt / 2) * Real.exp (2 * thetaTilt * k) := by
  have h2k : 2 * k - 1 + 1 = 2 * k := by omega
  have hfrac_bounds : (0 : ℝ) ≤ (tShift 3 k : ℝ) / (2 : ℝ) ^ (2 * k) ∧
      (tShift 3 k : ℝ) / (2 : ℝ) ^ (2 * k) ≤ 1 := by
    have hq := q_mul_tShift_add_one 3 k
    rw [ordTwo_three, mul_comm k 2] at hq
    have hqR : (1 : ℝ) + 3 * (tShift 3 k : ℝ) = (2 : ℝ) ^ (2 * k) := by exact_mod_cast hq
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]; linarith
  have hphi_ge : ((c0Tilt ^ 2 + 1) ^ (gammaTilt / 2))⁻¹ ≤
      phiTilt c0Tilt gammaTilt ((tShift 3 k : ℝ) / (2 : ℝ) ^ (2 * k)) := by
    unfold phiTilt
    rw [Real.rpow_neg (by positivity)]
    refine inv_anti₀ (Real.rpow_pos_of_pos (by have := c0Tilt_pos; positivity) _) ?_
    refine Real.rpow_le_rpow (by positivity) ?_ (by linarith [gammaTilt_gt_one])
    nlinarith [hfrac_bounds.1, hfrac_bounds.2]
  have hphi_inv : (phiTilt c0Tilt gammaTilt ((tShift 3 k : ℝ) / (2 : ℝ) ^ (2 * k)))⁻¹ ≤
      (c0Tilt ^ 2 + 1) ^ (gammaTilt / 2) := by
    have := inv_anti₀ (by have := c0Tilt_pos; positivity) hphi_ge
    rwa [inv_inv] at this
  have h4k : ((2 : ℝ) ^ (2 * k)) = (4 : ℝ) ^ k := by rw [pow_mul]; norm_num
  constructor
  · unfold collatzPairState vTilt; dsimp only; rw [h2k, mul_inv, inv_inv]
    have hr2_pow : r2Tilt ^ (2 * k) = (4 : ℝ) ^ k * Real.exp (2 * kappaTilt * thetaTilt * k) := by
      rw [r2Tilt_eq, mul_pow, h4k, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    rw [hr2_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by positivity : (4 : ℝ) ^ k ≠ 0), one_mul]
    have hexp_le : Real.exp (2 * kappaTilt * thetaTilt * k) ≤ Real.exp (2 * thetaTilt * k) := by
      refine Real.exp_le_exp.mpr ?_
      have hk1 : kappaTilt ≤ 1 := by rw [kappaTilt_eq]; norm_num
      have hnn : 0 ≤ 2 * thetaTilt * (k : ℝ) := by have := thetaTilt_pos; positivity
      nlinarith
    calc Real.exp (2 * kappaTilt * thetaTilt * k) *
          (phiTilt c0Tilt gammaTilt ((tShift 3 k : ℝ) / (2 : ℝ) ^ (2 * k)))⁻¹
        ≤ Real.exp (2 * thetaTilt * k) * (c0Tilt ^ 2 + 1) ^ (gammaTilt / 2) :=
          mul_le_mul hexp_le hphi_inv (inv_nonneg.mpr (phiTilt_pos c0Tilt_pos _ _).le) (Real.exp_pos _).le
      _ = _ := mul_comm _ _
  · unfold collatzPairState vTilt; dsimp only; rw [h2k, mul_inv, inv_inv]
    have hr1_pow : r1Tilt ^ (2 * k) = (4 : ℝ) ^ k * Real.exp (2 * thetaTilt * k) := by
      rw [r1Tilt_eq, mul_pow, h4k, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    rw [hr1_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by positivity : (4 : ℝ) ^ k ≠ 0), one_mul]
    calc Real.exp (2 * thetaTilt * k) *
          (phiTilt c0Tilt gammaTilt ((tShift 3 k : ℝ) / (2 : ℝ) ^ (2 * k)))⁻¹
        ≤ Real.exp (2 * thetaTilt * k) * (c0Tilt ^ 2 + 1) ^ (gammaTilt / 2) :=
          mul_le_mul_of_nonneg_left hphi_inv (Real.exp_pos _).le
      _ = _ := mul_comm _ _

/-- Good-path predicate for a `(r + q)`-step pair path `(u, v)`:
    both prefix sums `B_r, C_r` lie in `( (8/5) * (r + q), 6 * r ]`! -/
def isGoodPairPath (r q : ℕ) (u v : Fin (r + q) → ℕ) : Prop :=
  (8 / 5 : ℝ) * ((r + q : ℕ) : ℝ) < (wordSum0 (wordPrefix u) : ℝ) ∧
  wordSum0 (wordPrefix u) ≤ 6 * r ∧
  (8 / 5 : ℝ) * ((r + q : ℕ) : ℝ) < (wordSum0 (wordPrefix v) : ℝ) ∧
  wordSum0 (wordPrefix v) ≤ 6 * r

/-- **Pillar 1B (Unconditional Bad-Path Exponential Decay `ρ_bad^t` with Exact `4^{-k}` Cancellation):**
    There exist `M_split ≥ 200` (giving `q = t / M_split, r = t - q`), `ρ_bad ∈ (0, 1)`, and `C_bad > 0`
    such that for ALL `k ≥ 1` and ALL `t ≥ M_split`, the `4^{-k}`-scaled bad-path mass satisfies:
    `4^{-k} * ∑_{(u, v) bad} 1_{valid} * 3^t * 2^{-(B_t + C_t)} ≤ C_bad * exp(2 θ k) * ρ_bad^t`! -/
theorem theorem_bad_path_exp_decay :
    ∃ (M_split : ℕ) (ρ_bad C_bad : ℝ),
      200 ≤ M_split ∧ 0 < ρ_bad ∧ ρ_bad < 1 ∧ 0 < C_bad ∧
      ∀ (k : ℕ) (hk : 1 ≤ k) (t : ℕ), M_split ≤ t →
        let q : ℕ := t / M_split
        let r : ℕ := t - q
        ((4 : ℝ) ^ k)⁻¹ *
          (∑' p : (Fin (r + q) → ℕ) × (Fin (r + q) → ℕ),
            if pairPathValid (collatzPairState k hk) p.1 p.2 ∧ ¬ isGoodPairPath r q p.1 p.2 then
              (3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ wordSum0 p.1)⁻¹ * ((2 : ℝ) ^ wordSum0 p.2)⁻¹
            else 0) ≤
        C_bad * Real.exp (2 * thetaTilt * k) * ρ_bad ^ t := by
  -- Pick `M_split ≥ 200` so that `2 * (max rhoTilt (64 / 81)) ^ ((M_split - 1) / 2) ≤ 1`!
  set ρ₀ : ℝ := max rhoTilt (64 / 81 : ℝ)
  have hρ₀_pos : 0 < ρ₀ := lt_of_lt_of_le rhoTilt_pos (le_max_left _ _)
  have hρ₀_lt1 : ρ₀ < 1 := max_lt rhoTilt_lt_one (by norm_num)
  have hlim : Filter.Tendsto (fun n : ℕ => ρ₀ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀_pos.le hρ₀_lt1
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) (1 / 2) (by norm_num)
  set M_split : ℕ := max 200 (2 * N₀ + 3)
  have hM200 : 200 ≤ M_split := le_max_left _ _
  have h2ρ : 2 * ρ₀ ^ ((M_split - 1) / 2) ≤ 1 := by
    have hge : N₀ ≤ (M_split - 1) / 2 := by dsimp only [M_split]; omega
    have hd := hN₀ ((M_split - 1) / 2) hge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hρ₀_pos.le _)] at hd
    linarith
  set ρ_bad : ℝ := ρ₀ ^ ((1 : ℝ) / 4)
  have hρb_pos : 0 < ρ_bad := Real.rpow_pos_of_pos hρ₀_pos _
  have hρb_lt1 : ρ_bad < 1 := Real.rpow_lt_one hρ₀_pos.le hρ₀_lt1 (by norm_num)
  set V1 : ℝ := ∑' y : PairState, vTilt r1Tilt r2Tilt c0Tilt gammaTilt y
  set V2 : ℝ := ∑' y : PairState, vTilt r2Tilt r1Tilt c0Tilt gammaTilt y
  have hV1_nn : 0 ≤ V1 := tsum_nonneg fun y => (vTilt_pos (by linarith [r1Tilt_gt_two]) (by linarith [r2Tilt_gt_two]) c0Tilt_pos gammaTilt y).le
  have hV2_nn : 0 ≤ V2 := tsum_nonneg fun y => (vTilt_pos (by linarith [r2Tilt_gt_two]) (by linarith [r1Tilt_gt_two]) c0Tilt_pos gammaTilt y).le
  set C_bad : ℝ := 2 + (c0Tilt ^ 2 + 1) ^ (gammaTilt / 2) * (V1 + V2)
  have hC_pos : 0 < C_bad := by dsimp only [C_bad]; have := c0Tilt_pos; positivity
  refine ⟨M_split, ρ_bad, C_bad, hM200, hρb_pos, hρb_lt1, hC_pos, ?_⟩
  intro k hk t ht
  dsimp only
  set q : ℕ := t / M_split
  set r : ℕ := t - q
  have hrq : r + q = t := Nat.sub_add_cancel (Nat.div_le_self t M_split)
  have hq_le_r : (M_split - 1) * q ≤ r := by
    have h1 : M_split * q ≤ t := Nat.mul_div_le t M_split
    have h2 : (M_split - 1) * q + q = M_split * q := by
      have : M_split = (M_split - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.add_mul, one_mul]
    omega
  have hr_ge_half : t ≤ 2 * r := by
    have h1 : 1 * q ≤ (M_split - 1) * q := Nat.mul_le_mul_right q (by omega)
    omega
  -- Key exponent lemma: `2^q * ρ₀^r ≤ ρ_bad^t`!
  have hpow_comb : (2 : ℝ) ^ q * ρ₀ ^ r ≤ ρ_bad ^ t := by
    set halfM : ℕ := (M_split - 1) / 2
    have hsplit_r : halfM * q + (r - halfM * q) = r := by
      have : halfM * q ≤ r := by
        have h1 : halfM ≤ M_split - 1 := Nat.div_le_self _ 2
        exact (Nat.mul_le_mul_right q h1).trans hq_le_r
      omega
    have hrem_ge : t ≤ 4 * (r - halfM * q) := by
      have h1 : 2 * halfM ≤ M_split - 1 := Nat.mul_div_le (M_split - 1) 2
      have h2 : 2 * (halfM * q) ≤ r := by
        calc 2 * (halfM * q) = (2 * halfM) * q := by ring
          _ ≤ (M_split - 1) * q := Nat.mul_le_mul_right q h1
          _ ≤ r := hq_le_r
      omega
    have h1 : (2 : ℝ) ^ q * ρ₀ ^ (halfM * q) ≤ 1 := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_one₀ (by positivity) h2ρ
    have h2 : ρ₀ ^ (r - halfM * q) ≤ ρ_bad ^ t := by
      dsimp only [ρ_bad]
      rw [← Real.rpow_natCast ρ₀ (r - halfM * q), ← Real.rpow_natCast (ρ₀ ^ ((1 : ℝ) / 4)) t,
          ← Real.rpow_mul hρ₀_pos.le]
      refine Real.rpow_le_rpow_of_exponent_ge hρ₀_pos hρ₀_lt1.le ?_
      have hcast : (t : ℝ) ≤ 4 * ((r - halfM * q : ℕ) : ℝ) := by exact_mod_cast hrem_ge
      linarith
    have hpow_split : ρ₀ ^ r = ρ₀ ^ (halfM * q) * ρ₀ ^ (r - halfM * q) := by
      conv_lhs => rw [← hsplit_r, pow_add]
    calc (2 : ℝ) ^ q * ρ₀ ^ r
        = ((2 : ℝ) ^ q * ρ₀ ^ (halfM * q)) * ρ₀ ^ (r - halfM * q) := by
            rw [hpow_split]; ring
      _ ≤ 1 * ρ_bad ^ t := mul_le_mul h1 h2 (pow_nonneg hρ₀_pos.le _) (by norm_num)
      _ = ρ_bad ^ t := one_mul _
  -- Step 1: Split `(r + q)`-step paths into prefix `(u₁, v₁)` and suffix `(u₂, v₂)` and bound the suffix sum by `2^q`!
  set x₀ : PairState := collatzPairState k hk
  have hsum2_rq := summable_and_tsum_inv_pow_wordSum0 (s := 2) (by norm_num) (r + q)
  have hs_dom_rq : Summable (fun p : (Fin (r + q) → ℕ) × (Fin (r + q) → ℕ) =>
      (3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ wordSum0 p.1)⁻¹ * ((2 : ℝ) ^ wordSum0 p.2)⁻¹) :=
    ((Summable.mul_of_nonneg hsum2_rq.1 hsum2_rq.1 (fun _ => by positivity) (fun _ => by positivity)).mul_left ((3 : ℝ) ^ (r + q))).congr
      fun p => by ring
  have hs_bad : Summable (fun p : (Fin (r + q) → ℕ) × (Fin (r + q) → ℕ) =>
      if pairPathValid x₀ p.1 p.2 ∧ ¬ isGoodPairPath r q p.1 p.2 then
        (3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ wordSum0 p.1)⁻¹ * ((2 : ℝ) ^ wordSum0 p.2)⁻¹
      else 0) :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> [exact le_rfl; positivity]) hs_dom_rq
  let badPref (u₁ v₁ : Fin r → ℕ) : Prop :=
    (wordSum0 u₁ : ℝ) ≤ (8 / 5 : ℝ) * ((r + q : ℕ) : ℝ) ∨ 6 * r < wordSum0 u₁ ∨
    (wordSum0 v₁ : ℝ) ≤ (8 / 5 : ℝ) * ((r + q : ℕ) : ℝ) ∨ 6 * r < wordSum0 v₁
  have hbad_pref_iff : ∀ u v : Fin (r + q) → ℕ,
      ¬ isGoodPairPath r q u v ↔ badPref (wordPrefix u) (wordPrefix v) := by
    intro u v; unfold isGoodPairPath badPref
    simp only [not_and_or, not_lt, not_le]
  let eSplit : ((Fin r → ℕ) × (Fin r → ℕ)) × ((Fin q → ℕ) × (Fin q → ℕ)) ≃
      (Fin (r + q) → ℕ) × (Fin (r + q) → ℕ) :=
    { toFun := fun a => (wordAppend a.1.1 a.2.1, wordAppend a.1.2 a.2.2)
      invFun := fun p => ((wordPrefix p.1, wordPrefix p.2), (wordSuffix p.1, wordSuffix p.2))
      left_inv := fun ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩ => by
        ext i <;> simp [wordPrefix, wordSuffix, wordAppend, Fin.append_left, Fin.append_right]
      right_inv := fun ⟨u, v⟩ => Prod.ext ((wordSplitEquiv r q).left_inv u) ((wordSplitEquiv r q).left_inv v) }
  have hs_e : Summable (fun c : ((Fin r → ℕ) × (Fin r → ℕ)) × ((Fin q → ℕ) × (Fin q → ℕ)) =>
      if pairPathValid x₀ (eSplit c).1 (eSplit c).2 ∧ ¬ isGoodPairPath r q (eSplit c).1 (eSplit c).2 then
        (3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ wordSum0 (eSplit c).1)⁻¹ * ((2 : ℝ) ^ wordSum0 (eSplit c).2)⁻¹
      else 0) := (eSplit.summable_iff).mpr hs_bad
  have hsum2_r := summable_and_tsum_inv_pow_wordSum0 (s := 2) (by norm_num) r
  have hs_dom_r : Summable (fun uv : (Fin r → ℕ) × (Fin r → ℕ) =>
      (3 : ℝ) ^ r * ((2 : ℝ) ^ wordSum0 uv.1)⁻¹ * ((2 : ℝ) ^ wordSum0 uv.2)⁻¹) :=
    ((Summable.mul_of_nonneg hsum2_r.1 hsum2_r.1 (fun _ => by positivity) (fun _ => by positivity)).mul_left ((3 : ℝ) ^ r)).congr
      fun p => by ring
  have hpref_collapse :
      (∑' p : (Fin (r + q) → ℕ) × (Fin (r + q) → ℕ),
        if pairPathValid x₀ p.1 p.2 ∧ ¬ isGoodPairPath r q p.1 p.2 then
          (3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ wordSum0 p.1)⁻¹ * ((2 : ℝ) ^ wordSum0 p.2)⁻¹
        else 0) ≤
      (2 : ℝ) ^ q * (∑' uv : (Fin r → ℕ) × (Fin r → ℕ),
        if pairPathValid x₀ uv.1 uv.2 ∧ badPref uv.1 uv.2 then
          (3 : ℝ) ^ r * ((2 : ℝ) ^ wordSum0 uv.1)⁻¹ * ((2 : ℝ) ^ wordSum0 uv.2)⁻¹
        else 0) := by
    rw [← eSplit.tsum_eq, hs_e.tsum_prod, ← tsum_mul_left]
    have hinner : ∀ uv : (Fin r → ℕ) × (Fin r → ℕ),
        (∑' sw : (Fin q → ℕ) × (Fin q → ℕ),
          if pairPathValid x₀ (wordAppend uv.1 sw.1) (wordAppend uv.2 sw.2) ∧
              ¬ isGoodPairPath r q (wordAppend uv.1 sw.1) (wordAppend uv.2 sw.2) then
            (3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ wordSum0 (wordAppend uv.1 sw.1))⁻¹ *
              ((2 : ℝ) ^ wordSum0 (wordAppend uv.2 sw.2))⁻¹
          else 0) ≤
        (2 : ℝ) ^ q * (if pairPathValid x₀ uv.1 uv.2 ∧ badPref uv.1 uv.2 then
          (3 : ℝ) ^ r * ((2 : ℝ) ^ wordSum0 uv.1)⁻¹ * ((2 : ℝ) ^ wordSum0 uv.2)⁻¹ else 0) := by
      intro ⟨u₁, v₁⟩
      have hpre_eq : ∀ u₂ v₂ : Fin q → ℕ,
          wordPrefix (wordAppend u₁ u₂) = u₁ ∧ wordPrefix (wordAppend v₁ v₂) = v₁ ∧
          wordSuffix (wordAppend u₁ u₂) = u₂ ∧ wordSuffix (wordAppend v₁ v₂) = v₂ := by
        intro u₂ v₂
        refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> simp [wordPrefix, wordSuffix, wordAppend, Fin.append_left, Fin.append_right]
      by_cases hcond : pairPathValid x₀ u₁ v₁ ∧ badPref u₁ v₁
      · rw [ite_eq_left hcond]
        obtain ⟨⟨z, hz⟩, hbad⟩ := hcond
        have hrew : (fun sw : (Fin q → ℕ) × (Fin q → ℕ) =>
            if pairPathValid x₀ (wordAppend u₁ sw.1) (wordAppend v₁ sw.2) ∧
                ¬ isGoodPairPath r q (wordAppend u₁ sw.1) (wordAppend v₁ sw.2) then
              (3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ wordSum0 (wordAppend u₁ sw.1))⁻¹ *
                ((2 : ℝ) ^ wordSum0 (wordAppend v₁ sw.2))⁻¹
            else 0) =
            fun sw => ((3 : ℝ) ^ r * ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * ((2 : ℝ) ^ wordSum0 v₁)⁻¹) *
              (if pairPathValid z sw.1 sw.2 then
                (3 : ℝ) ^ q * ((2 : ℝ) ^ wordSum0 sw.1)⁻¹ * ((2 : ℝ) ^ wordSum0 sw.2)⁻¹ else 0) := by
          ext ⟨u₂, v₂⟩
          obtain ⟨hp1, hp2, hs1, hs2⟩ := hpre_eq u₂ v₂
          have hbad' : ¬ isGoodPairPath r q (wordAppend u₁ u₂) (wordAppend v₁ v₂) := by
            rw [hbad_pref_iff, hp1, hp2]; exact hbad
          have hv_iff : pairPathValid x₀ (wordAppend u₁ u₂) (wordAppend v₁ v₂) ↔ pairPathValid z u₂ v₂ := by
            constructor
            · rintro ⟨y, hy⟩
              obtain ⟨z', hz', hy'⟩ := pairPathRel_split.mp hy
              rw [hp1, hp2] at hz'; rw [hs1, hs2] at hy'
              have : z' = z := pairPathRel_unique_right hz' hz
              subst this; exact ⟨y, hy'⟩
            · rintro ⟨y, hy⟩
              exact ⟨y, pairPathRel_split.mpr ⟨z, by rwa [hp1, hp2], by rwa [hs1, hs2]⟩⟩
          by_cases hv2 : pairPathValid z u₂ v₂
          · rw [ite_eq_left ⟨hv_iff.mpr hv2, hbad'⟩, ite_eq_left hv2,
                wordSum0_split (wordAppend u₁ u₂), wordSum0_split (wordAppend v₁ v₂),
                hp1, hp2, hs1, hs2, pow_add, pow_add, pow_add, mul_inv, mul_inv]; ring
          · rw [ite_eq_right (fun h => hv2 (hv_iff.mp h.1)), ite_eq_right hv2, mul_zero]
        rw [hrew, tsum_mul_left, mul_comm ((2 : ℝ) ^ q)]
        exact mul_le_mul_of_nonneg_left (pairPath_row_sum_le_two_pow q z) (by positivity)
      · rw [ite_eq_right hcond, mul_zero]
        have h0 : ∀ sw : (Fin q → ℕ) × (Fin q → ℕ),
            ¬ (pairPathValid x₀ (wordAppend u₁ sw.1) (wordAppend v₁ sw.2) ∧
               ¬ isGoodPairPath r q (wordAppend u₁ sw.1) (wordAppend v₁ sw.2)) := by
          rintro ⟨u₂, v₂⟩ ⟨⟨y, hy⟩, hbad'⟩
          obtain ⟨hp1, hp2, _, _⟩ := hpre_eq u₂ v₂
          obtain ⟨z, hz, _⟩ := pairPathRel_split.mp hy
          rw [hp1, hp2] at hz
          rw [hbad_pref_iff, hp1, hp2] at hbad'
          exact hcond ⟨⟨z, hz⟩, hbad'⟩
        simp [h0]
    have hs_rhs : Summable (fun uv : (Fin r → ℕ) × (Fin r → ℕ) =>
        (2 : ℝ) ^ q * (if pairPathValid x₀ uv.1 uv.2 ∧ badPref uv.1 uv.2 then
          (3 : ℝ) ^ r * ((2 : ℝ) ^ wordSum0 uv.1)⁻¹ * ((2 : ℝ) ^ wordSum0 uv.2)⁻¹ else 0)) :=
      (Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; positivity]) hs_dom_r).mul_left _
    have hs_lhs' : Summable (fun uv : (Fin r → ℕ) × (Fin r → ℕ) =>
        ∑' sw : (Fin q → ℕ) × (Fin q → ℕ),
          if pairPathValid x₀ (wordAppend uv.1 sw.1) (wordAppend uv.2 sw.2) ∧
              ¬ isGoodPairPath r q (wordAppend uv.1 sw.1) (wordAppend uv.2 sw.2) then
            (3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ wordSum0 (wordAppend uv.1 sw.1))⁻¹ *
              ((2 : ℝ) ^ wordSum0 (wordAppend uv.2 sw.2))⁻¹
          else 0) :=
      Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by split_ifs <;> positivity) hinner hs_rhs
    exact Summable.tsum_le_tsum hinner hs_lhs' hs_rhs
  -- Step 2: Union-bound the 4 bad prefix events on `Fin r → ℕ`:
  --   E1: `6 r < B_r`, E2: `6 r < C_r`, E3: `B_r ≤ (8/5) t ∧ C_r ≤ 6 r`, E4: `C_r ≤ (8/5) t ∧ B_r ≤ 6 r`!
  let wR : (Fin r → ℕ) × (Fin r → ℕ) → ℝ := fun uv =>
    (3 : ℝ) ^ r * ((2 : ℝ) ^ wordSum0 uv.1)⁻¹ * ((2 : ℝ) ^ wordSum0 uv.2)⁻¹
  let f1 : (Fin r → ℕ) × (Fin r → ℕ) → ℝ := fun uv => if 6 * r < wordSum0 uv.1 then wR uv else 0
  let f2 : (Fin r → ℕ) × (Fin r → ℕ) → ℝ := fun uv => if 6 * r < wordSum0 uv.2 then wR uv else 0
  let f3 : (Fin r → ℕ) × (Fin r → ℕ) → ℝ := fun uv =>
    if pairPathValid x₀ uv.1 uv.2 ∧ (wordSum0 uv.1 : ℝ) ≤ (8 / 5 : ℝ) * ((r + q : ℕ) : ℝ) ∧ wordSum0 uv.2 ≤ 6 * r then wR uv else 0
  let f4 : (Fin r → ℕ) × (Fin r → ℕ) → ℝ := fun uv =>
    if pairPathValid x₀ uv.1 uv.2 ∧ (wordSum0 uv.2 : ℝ) ≤ (8 / 5 : ℝ) * ((r + q : ℕ) : ℝ) ∧ wordSum0 uv.1 ≤ 6 * r then wR uv else 0
  have hsf : Summable f1 ∧ Summable f2 ∧ Summable f3 ∧ Summable f4 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Summable.of_nonneg_of_le (fun _ => by dsimp only [f1, wR]; split_ifs <;> positivity)
        (fun _ => by dsimp only [f1, wR]; split_ifs <;> [exact le_rfl; positivity]) hs_dom_r
    · exact Summable.of_nonneg_of_le (fun _ => by dsimp only [f2, wR]; split_ifs <;> positivity)
        (fun _ => by dsimp only [f2, wR]; split_ifs <;> [exact le_rfl; positivity]) hs_dom_r
    · exact Summable.of_nonneg_of_le (fun _ => by dsimp only [f3, wR]; split_ifs <;> positivity)
        (fun _ => by dsimp only [f3, wR]; split_ifs <;> [exact le_rfl; positivity]) hs_dom_r
    · exact Summable.of_nonneg_of_le (fun _ => by dsimp only [f4, wR]; split_ifs <;> positivity)
        (fun _ => by dsimp only [f4, wR]; split_ifs <;> [exact le_rfl; positivity]) hs_dom_r
  have hunion_pt : ∀ uv : (Fin r → ℕ) × (Fin r → ℕ),
      (if pairPathValid x₀ uv.1 uv.2 ∧ badPref uv.1 uv.2 then wR uv else 0) ≤
      f1 uv + f2 uv + f3 uv + f4 uv := by
    intro uv
    have hnn1 : 0 ≤ f1 uv := by dsimp only [f1, wR]; split_ifs <;> positivity
    have hnn2 : 0 ≤ f2 uv := by dsimp only [f2, wR]; split_ifs <;> positivity
    have hnn3 : 0 ≤ f3 uv := by dsimp only [f3, wR]; split_ifs <;> positivity
    have hnn4 : 0 ≤ f4 uv := by dsimp only [f4, wR]; split_ifs <;> positivity
    by_cases hcond : pairPathValid x₀ uv.1 uv.2 ∧ badPref uv.1 uv.2
    · rw [ite_eq_left hcond]
      obtain ⟨hv, hbad⟩ := hcond
      by_cases h61 : 6 * r < wordSum0 uv.1
      · have : f1 uv = wR uv := ite_eq_left h61; linarith
      · by_cases h62 : 6 * r < wordSum0 uv.2
        · have : f2 uv = wR uv := ite_eq_left h62; linarith
        · rcases hbad with hle1 | hgt1 | hle2 | hgt2
          · have : f3 uv = wR uv := ite_eq_left ⟨hv, hle1, by omega⟩; linarith
          · exact absurd hgt1 h61
          · have : f4 uv = wR uv := ite_eq_left ⟨hv, hle2, by omega⟩; linarith
          · exact absurd hgt2 h62
    · rw [ite_eq_right hcond]; linarith
  -- Bound `∑' f1 ≤ (64 / 81)^r ≤ ρ₀^r` and `∑' f2 ≤ (64 / 81)^r ≤ ρ₀^r`:
  have hf1_le : (∑' uv, f1 uv) ≤ ρ₀ ^ r := by
    have hrew : f1 = fun uv =>
        ((3 : ℝ) ^ r * (if 6 * r < wordSum0 uv.1 then ((2 : ℝ) ^ wordSum0 uv.1)⁻¹ else 0)) *
        ((2 : ℝ) ^ wordSum0 uv.2)⁻¹ := by
      ext uv; dsimp only [f1, wR]; split_ifs <;> ring
    have hs_u : Summable (fun u : Fin r → ℕ =>
        (3 : ℝ) ^ r * (if 6 * r < wordSum0 u then ((2 : ℝ) ^ wordSum0 u)⁻¹ else 0)) :=
      (Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; positivity]) hsum2_r.1).mul_left _
    have hprod := Summable.mul_of_nonneg hs_u hsum2_r.1
      (fun _ => mul_nonneg (by positivity) (by split_ifs <;> positivity)) (fun _ => by positivity)
    rw [hrew, ← hs_u.tsum_mul_tsum hsum2_r.1 hprod, hsum2_r.2,
        show ((2 : ℝ) - 1)⁻¹ ^ r = 1 by norm_num, mul_one, tsum_mul_left]
    exact (negbin_upper_tail_three_pow_le r).trans (pow_le_pow_left₀ (by norm_num) (le_max_right _ _) r)
  have hf2_le : (∑' uv, f2 uv) ≤ ρ₀ ^ r := by
    have hrew : f2 = fun uv =>
        ((2 : ℝ) ^ wordSum0 uv.1)⁻¹ *
        ((3 : ℝ) ^ r * (if 6 * r < wordSum0 uv.2 then ((2 : ℝ) ^ wordSum0 uv.2)⁻¹ else 0)) := by
      ext uv; dsimp only [f2, wR]; split_ifs <;> ring
    have hs_v : Summable (fun v : Fin r → ℕ =>
        (3 : ℝ) ^ r * (if 6 * r < wordSum0 v then ((2 : ℝ) ^ wordSum0 v)⁻¹ else 0)) :=
      (Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; positivity]) hsum2_r.1).mul_left _
    have hprod := Summable.mul_of_nonneg hsum2_r.1 hs_v
      (fun _ => by positivity) (fun _ => mul_nonneg (by positivity) (by split_ifs <;> positivity))
    rw [hrew, ← hsum2_r.1.tsum_mul_tsum hs_v hprod, hsum2_r.2,
        show ((2 : ℝ) - 1)⁻¹ ^ r = 1 by norm_num, one_mul, tsum_mul_left]
    exact (negbin_upper_tail_three_pow_le r).trans (pow_le_pow_left₀ (by norm_num) (le_max_right _ _) r)
  -- Key tilt inequality: `(8/5) t + 6 κ r ≤ (33/20) r` (since `M_split ≥ 200` and `κ = 1/1000`)!
  have htilt_exp : (8 / 5 : ℝ) * ((r + q : ℕ) : ℝ) + 6 * kappaTilt * (r : ℝ) ≤ (33 / 20 : ℝ) * (r : ℝ) := by
    have h1 : 199 * q ≤ r := by
      have : 199 ≤ M_split - 1 := by omega
      exact (Nat.mul_le_mul_right q this).trans hq_le_r
    have h1R : 199 * (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1
    push_cast; rw [kappaTilt_eq]; linarith
  -- Bound `∑' f3 ≤ (v1(x₀))⁻¹ * V1 * ρ₀^r` via `total_tilted_mass_le (r1Tilt, r2Tilt)`!
  have hr1_pos : 0 < r1Tilt := by linarith [r1Tilt_gt_two]
  have hr2_pos : 0 < r2Tilt := by linarith [r2Tilt_gt_two]
  have hf3_le : (∑' uv, f3 uv) ≤ (vTilt r1Tilt r2Tilt c0Tilt gammaTilt x₀)⁻¹ * V1 * ρ₀ ^ r := by
    have hdom3 : ∀ uv : (Fin r → ℕ) × (Fin r → ℕ),
        f3 uv ≤ Real.exp ((33 / 20 : ℝ) * thetaTilt * (r : ℝ)) *
          (if pairPathValid x₀ uv.1 uv.2 then
            (3 : ℝ) ^ r * (r1Tilt ^ wordSum0 uv.1)⁻¹ * (r2Tilt ^ wordSum0 uv.2)⁻¹ else 0) := by
      intro ⟨u₁, v₁⟩
      dsimp only [f3, wR]
      by_cases hc : pairPathValid x₀ u₁ v₁ ∧ (wordSum0 u₁ : ℝ) ≤ (8 / 5 : ℝ) * ((r + q : ℕ) : ℝ) ∧ wordSum0 v₁ ≤ 6 * r
      · rw [ite_eq_left hc, ite_eq_left hc.1]
        have hr1_eq : (r1Tilt ^ wordSum0 u₁)⁻¹ = ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * Real.exp (-(thetaTilt * (wordSum0 u₁ : ℝ))) := by
          rw [r1Tilt_eq, mul_pow, mul_inv, ← Real.exp_nat_mul, ← Real.exp_neg]; ring_nf
        have hr2_eq : (r2Tilt ^ wordSum0 v₁)⁻¹ = ((2 : ℝ) ^ wordSum0 v₁)⁻¹ * Real.exp (-(kappaTilt * thetaTilt * (wordSum0 v₁ : ℝ))) := by
          rw [r2Tilt_eq, mul_pow, mul_inv, ← Real.exp_nat_mul, ← Real.exp_neg]; ring_nf
        rw [hr1_eq, hr2_eq]
        have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((33 / 20 : ℝ) * thetaTilt * (r : ℝ)) *
            Real.exp (-(thetaTilt * (wordSum0 u₁ : ℝ))) * Real.exp (-(kappaTilt * thetaTilt * (wordSum0 v₁ : ℝ))) := by
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.one_le_exp ?_
          have hv_cast : (wordSum0 v₁ : ℝ) ≤ 6 * (r : ℝ) := by exact_mod_cast hc.2.2
          have hkt_pos : 0 < kappaTilt * thetaTilt := mul_pos kappaTilt_pos thetaTilt_pos
          have hth_pos : 0 < thetaTilt := thetaTilt_pos
          nlinarith
        calc (3 : ℝ) ^ r * ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * ((2 : ℝ) ^ wordSum0 v₁)⁻¹
            = ((3 : ℝ) ^ r * ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * ((2 : ℝ) ^ wordSum0 v₁)⁻¹) * 1 := (mul_one _).symm
          _ ≤ ((3 : ℝ) ^ r * ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * ((2 : ℝ) ^ wordSum0 v₁)⁻¹) *
                (Real.exp ((33 / 20 : ℝ) * thetaTilt * (r : ℝ)) *
                 Real.exp (-(thetaTilt * (wordSum0 u₁ : ℝ))) *
                 Real.exp (-(kappaTilt * thetaTilt * (wordSum0 v₁ : ℝ)))) :=
              mul_le_mul_of_nonneg_left hexp_ge1 (by positivity)
          _ = _ := by ring
      · rw [ite_eq_right hc]; split_ifs <;> positivity
    have hs1 := summable_and_tsum_inv_pow_wordSum0 (by linarith [r1Tilt_gt_two] : 1 < r1Tilt) r
    have hs2 := summable_and_tsum_inv_pow_wordSum0 (by linarith [r2Tilt_gt_two] : 1 < r2Tilt) r
    have hs_t1 : Summable (fun uv : (Fin r → ℕ) × (Fin r → ℕ) =>
        if pairPathValid x₀ uv.1 uv.2 then
          (3 : ℝ) ^ r * (r1Tilt ^ wordSum0 uv.1)⁻¹ * (r2Tilt ^ wordSum0 uv.2)⁻¹ else 0) :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; positivity])
        (((Summable.mul_of_nonneg hs1.1 hs2.1 (fun _ => by positivity) (fun _ => by positivity)).mul_left ((3 : ℝ) ^ r)).congr
          fun p => by ring)
    have htm := total_tilted_mass_le r1Tilt_gt_two r2Tilt_gt_two RTilt_mul_eq.symm x₀ r
    have hexp_cancel : Real.exp ((33 / 20 : ℝ) * thetaTilt * (r : ℝ)) *
        (rhoTilt * Real.exp (-((33 / 20 : ℝ) * thetaTilt))) ^ r = rhoTilt ^ r := by
      rw [mul_pow, ← Real.exp_nat_mul,
          show (r : ℝ) * -((33 / 20 : ℝ) * thetaTilt) = -((33 / 20 : ℝ) * thetaTilt * (r : ℝ)) by ring,
          mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    calc (∑' uv : (Fin r → ℕ) × (Fin r → ℕ), f3 uv)
        ≤ ∑' uv : (Fin r → ℕ) × (Fin r → ℕ), Real.exp ((33 / 20 : ℝ) * thetaTilt * (r : ℝ)) *
            (if pairPathValid x₀ uv.1 uv.2 then (3 : ℝ) ^ r * (r1Tilt ^ wordSum0 uv.1)⁻¹ * (r2Tilt ^ wordSum0 uv.2)⁻¹ else 0) :=
          Summable.tsum_le_tsum hdom3 hsf.2.2.1 (hs_t1.mul_left _)
      _ = Real.exp ((33 / 20 : ℝ) * thetaTilt * (r : ℝ)) *
            (∑' uv : (Fin r → ℕ) × (Fin r → ℕ), if pairPathValid x₀ uv.1 uv.2 then (3 : ℝ) ^ r * (r1Tilt ^ wordSum0 uv.1)⁻¹ * (r2Tilt ^ wordSum0 uv.2)⁻¹ else 0) := by
          rw [tsum_mul_left]
      _ ≤ Real.exp ((33 / 20 : ℝ) * thetaTilt * (r : ℝ)) *
            ((vTilt r1Tilt r2Tilt c0Tilt gammaTilt x₀)⁻¹ * V1 *
              (rhoTilt * Real.exp (-((33 / 20 : ℝ) * thetaTilt))) ^ r) := by
          dsimp only [V1]; exact mul_le_mul_of_nonneg_left htm (Real.exp_pos _).le
      _ = (vTilt r1Tilt r2Tilt c0Tilt gammaTilt x₀)⁻¹ * V1 *
            (Real.exp ((33 / 20 : ℝ) * thetaTilt * (r : ℝ)) *
              (rhoTilt * Real.exp (-((33 / 20 : ℝ) * thetaTilt))) ^ r) := by ring
      _ = (vTilt r1Tilt r2Tilt c0Tilt gammaTilt x₀)⁻¹ * V1 * rhoTilt ^ r := by rw [hexp_cancel]
      _ ≤ (vTilt r1Tilt r2Tilt c0Tilt gammaTilt x₀)⁻¹ * V1 * ρ₀ ^ r :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rhoTilt_pos.le (le_max_left _ _) r)
            (mul_nonneg (inv_nonneg.mpr (vTilt_pos hr1_pos hr2_pos c0Tilt_pos gammaTilt x₀).le) hV1_nn)
  -- Bound `∑' f4 ≤ (v2(x₀))⁻¹ * V2 * ρ₀^r` via `total_tilted_mass_le (r2Tilt, r1Tilt)`!
  have hf4_le : (∑' uv, f4 uv) ≤ (vTilt r2Tilt r1Tilt c0Tilt gammaTilt x₀)⁻¹ * V2 * ρ₀ ^ r := by
    have hdom4 : ∀ uv : (Fin r → ℕ) × (Fin r → ℕ),
        f4 uv ≤ Real.exp ((33 / 20 : ℝ) * thetaTilt * (r : ℝ)) *
          (if pairPathValid x₀ uv.1 uv.2 then
            (3 : ℝ) ^ r * (r2Tilt ^ wordSum0 uv.1)⁻¹ * (r1Tilt ^ wordSum0 uv.2)⁻¹ else 0) := by
      intro ⟨u₁, v₁⟩
      dsimp only [f4, wR]
      by_cases hc : pairPathValid x₀ u₁ v₁ ∧ (wordSum0 v₁ : ℝ) ≤ (8 / 5 : ℝ) * ((r + q : ℕ) : ℝ) ∧ wordSum0 u₁ ≤ 6 * r
      · rw [ite_eq_left hc, ite_eq_left hc.1]
        have hr2_eq : (r2Tilt ^ wordSum0 u₁)⁻¹ = ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * Real.exp (-(kappaTilt * thetaTilt * (wordSum0 u₁ : ℝ))) := by
          rw [r2Tilt_eq, mul_pow, mul_inv, ← Real.exp_nat_mul, ← Real.exp_neg]; ring_nf
        have hr1_eq : (r1Tilt ^ wordSum0 v₁)⁻¹ = ((2 : ℝ) ^ wordSum0 v₁)⁻¹ * Real.exp (-(thetaTilt * (wordSum0 v₁ : ℝ))) := by
          rw [r1Tilt_eq, mul_pow, mul_inv, ← Real.exp_nat_mul, ← Real.exp_neg]; ring_nf
        rw [hr2_eq, hr1_eq]
        have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((33 / 20 : ℝ) * thetaTilt * (r : ℝ)) *
            Real.exp (-(kappaTilt * thetaTilt * (wordSum0 u₁ : ℝ))) * Real.exp (-(thetaTilt * (wordSum0 v₁ : ℝ))) := by
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.one_le_exp ?_
          have hu_cast : (wordSum0 u₁ : ℝ) ≤ 6 * (r : ℝ) := by exact_mod_cast hc.2.2
          have hkt_pos : 0 < kappaTilt * thetaTilt := mul_pos kappaTilt_pos thetaTilt_pos
          have hth_pos : 0 < thetaTilt := thetaTilt_pos
          nlinarith
        calc (3 : ℝ) ^ r * ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * ((2 : ℝ) ^ wordSum0 v₁)⁻¹
            = ((3 : ℝ) ^ r * ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * ((2 : ℝ) ^ wordSum0 v₁)⁻¹) * 1 := (mul_one _).symm
          _ ≤ ((3 : ℝ) ^ r * ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * ((2 : ℝ) ^ wordSum0 v₁)⁻¹) *
                (Real.exp ((33 / 20 : ℝ) * thetaTilt * (r : ℝ)) *
                 Real.exp (-(kappaTilt * thetaTilt * (wordSum0 u₁ : ℝ))) *
                 Real.exp (-(thetaTilt * (wordSum0 v₁ : ℝ)))) :=
              mul_le_mul_of_nonneg_left hexp_ge1 (by positivity)
          _ = _ := by ring
      · rw [ite_eq_right hc]; split_ifs <;> positivity
    have hs1 := summable_and_tsum_inv_pow_wordSum0 (by linarith [r2Tilt_gt_two] : 1 < r2Tilt) r
    have hs2 := summable_and_tsum_inv_pow_wordSum0 (by linarith [r1Tilt_gt_two] : 1 < r1Tilt) r
    have hs_t2 : Summable (fun uv : (Fin r → ℕ) × (Fin r → ℕ) =>
        if pairPathValid x₀ uv.1 uv.2 then
          (3 : ℝ) ^ r * (r2Tilt ^ wordSum0 uv.1)⁻¹ * (r1Tilt ^ wordSum0 uv.2)⁻¹ else 0) :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; positivity])
        (((Summable.mul_of_nonneg hs1.1 hs2.1 (fun _ => by positivity) (fun _ => by positivity)).mul_left ((3 : ℝ) ^ r)).congr
          fun p => by ring)
    have htm := total_tilted_mass_le r2Tilt_gt_two r1Tilt_gt_two (by rw [mul_comm, ← RTilt_mul_eq]) x₀ r
    have hexp_cancel : Real.exp ((33 / 20 : ℝ) * thetaTilt * (r : ℝ)) *
        (rhoTilt * Real.exp (-((33 / 20 : ℝ) * thetaTilt))) ^ r = rhoTilt ^ r := by
      rw [mul_pow, ← Real.exp_nat_mul,
          show (r : ℝ) * -((33 / 20 : ℝ) * thetaTilt) = -((33 / 20 : ℝ) * thetaTilt * (r : ℝ)) by ring,
          mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    calc (∑' uv : (Fin r → ℕ) × (Fin r → ℕ), f4 uv)
        ≤ ∑' uv : (Fin r → ℕ) × (Fin r → ℕ), Real.exp ((33 / 20 : ℝ) * thetaTilt * (r : ℝ)) *
            (if pairPathValid x₀ uv.1 uv.2 then (3 : ℝ) ^ r * (r2Tilt ^ wordSum0 uv.1)⁻¹ * (r1Tilt ^ wordSum0 uv.2)⁻¹ else 0) :=
          Summable.tsum_le_tsum hdom4 hsf.2.2.2 (hs_t2.mul_left _)
      _ = Real.exp ((33 / 20 : ℝ) * thetaTilt * (r : ℝ)) *
            (∑' uv : (Fin r → ℕ) × (Fin r → ℕ), if pairPathValid x₀ uv.1 uv.2 then (3 : ℝ) ^ r * (r2Tilt ^ wordSum0 uv.1)⁻¹ * (r1Tilt ^ wordSum0 uv.2)⁻¹ else 0) := by
          rw [tsum_mul_left]
      _ ≤ Real.exp ((33 / 20 : ℝ) * thetaTilt * (r : ℝ)) *
            ((vTilt r2Tilt r1Tilt c0Tilt gammaTilt x₀)⁻¹ * V2 *
              (rhoTilt * Real.exp (-((33 / 20 : ℝ) * thetaTilt))) ^ r) := by
          dsimp only [V2]; exact mul_le_mul_of_nonneg_left htm (Real.exp_pos _).le
      _ = (vTilt r2Tilt r1Tilt c0Tilt gammaTilt x₀)⁻¹ * V2 *
            (Real.exp ((33 / 20 : ℝ) * thetaTilt * (r : ℝ)) *
              (rhoTilt * Real.exp (-((33 / 20 : ℝ) * thetaTilt))) ^ r) := by ring
      _ = (vTilt r2Tilt r1Tilt c0Tilt gammaTilt x₀)⁻¹ * V2 * rhoTilt ^ r := by rw [hexp_cancel]
      _ ≤ (vTilt r2Tilt r1Tilt c0Tilt gammaTilt x₀)⁻¹ * V2 * ρ₀ ^ r :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rhoTilt_pos.le (le_max_left _ _) r)
            (mul_nonneg (inv_nonneg.mpr (vTilt_pos hr2_pos hr1_pos c0Tilt_pos gammaTilt x₀).le) hV2_nn)
  -- Assemble all 4 pieces + `inv_vTilt_collatzPairState_le` + `hpow_comb`!
  have hs_bad_r : Summable (fun uv : (Fin r → ℕ) × (Fin r → ℕ) =>
      if pairPathValid x₀ uv.1 uv.2 ∧ badPref uv.1 uv.2 then wR uv else 0) :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> [exact le_rfl; positivity]) hs_dom_r
  have hsum_union : (∑' uv, if pairPathValid x₀ uv.1 uv.2 ∧ badPref uv.1 uv.2 then wR uv else 0) ≤
      (2 + (vTilt r1Tilt r2Tilt c0Tilt gammaTilt x₀)⁻¹ * V1 + (vTilt r2Tilt r1Tilt c0Tilt gammaTilt x₀)⁻¹ * V2) * ρ₀ ^ r := by
    have h1 := Summable.tsum_le_tsum hunion_pt hs_bad_r (((hsf.1.add hsf.2.1).add hsf.2.2.1).add hsf.2.2.2)
    rw [Summable.tsum_add ((hsf.1.add hsf.2.1).add hsf.2.2.1) hsf.2.2.2,
        Summable.tsum_add (hsf.1.add hsf.2.1) hsf.2.2.1,
        Summable.tsum_add hsf.1 hsf.2.1] at h1
    linarith
  have h4k_inv : ((4 : ℝ) ^ k)⁻¹ ≤ Real.exp (2 * thetaTilt * k) := by
    have h1 : ((4 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have h2 : (1 : ℝ) ≤ Real.exp (2 * thetaTilt * k) := Real.one_le_exp (by have := thetaTilt_pos; positivity)
    linarith
  have hinv_v := inv_vTilt_collatzPairState_le k hk
  have hC_bound : ((4 : ℝ) ^ k)⁻¹ *
      (2 + (vTilt r1Tilt r2Tilt c0Tilt gammaTilt x₀)⁻¹ * V1 + (vTilt r2Tilt r1Tilt c0Tilt gammaTilt x₀)⁻¹ * V2) ≤
      C_bad * Real.exp (2 * thetaTilt * k) := by
    dsimp only [C_bad]
    have h1 : ((4 : ℝ) ^ k)⁻¹ * ((vTilt r1Tilt r2Tilt c0Tilt gammaTilt x₀)⁻¹ * V1) ≤
        ((c0Tilt ^ 2 + 1) ^ (gammaTilt / 2) * Real.exp (2 * thetaTilt * k)) * V1 := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hinv_v.1 hV1_nn
    have h2 : ((4 : ℝ) ^ k)⁻¹ * ((vTilt r2Tilt r1Tilt c0Tilt gammaTilt x₀)⁻¹ * V2) ≤
        ((c0Tilt ^ 2 + 1) ^ (gammaTilt / 2) * Real.exp (2 * thetaTilt * k)) * V2 := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hinv_v.2 hV2_nn
    nlinarith
  calc ((4 : ℝ) ^ k)⁻¹ *
        (∑' p : (Fin (r + q) → ℕ) × (Fin (r + q) → ℕ),
          if pairPathValid x₀ p.1 p.2 ∧ ¬ isGoodPairPath r q p.1 p.2 then
            (3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ wordSum0 p.1)⁻¹ * ((2 : ℝ) ^ wordSum0 p.2)⁻¹
          else 0)
      ≤ ((4 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ q *
          ((2 + (vTilt r1Tilt r2Tilt c0Tilt gammaTilt x₀)⁻¹ * V1 +
            (vTilt r2Tilt r1Tilt c0Tilt gammaTilt x₀)⁻¹ * V2) * ρ₀ ^ r)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hpref_collapse.trans (mul_le_mul_of_nonneg_left hsum_union (by positivity))
    _ = (((4 : ℝ) ^ k)⁻¹ * (2 + (vTilt r1Tilt r2Tilt c0Tilt gammaTilt x₀)⁻¹ * V1 +
          (vTilt r2Tilt r1Tilt c0Tilt gammaTilt x₀)⁻¹ * V2)) * ((2 : ℝ) ^ q * ρ₀ ^ r) := by ring
    _ ≤ (C_bad * Real.exp (2 * thetaTilt * k)) * ρ_bad ^ t :=
        mul_le_mul hC_bound hpow_comb (by positivity) (by positivity)
    _ = C_bad * Real.exp (2 * thetaTilt * k) * ρ_bad ^ t := by ring

end Section2PureAnalyticContractionAndBadPaths

/-! ============================================================================================
## SECTION 3: Axiomatic `q = 3, ρ = 1/2` Shifted Phased Super-Polynomial Fourier Decay
## & Discrete Fourier Inversion for Fixed-Sum Slices `syrSliceHat` (Wave 251B + 252A + 255D)
============================================================================================ -/

section Section3ShiftedPhasedFourierDecay

private lemma odd_three : Odd 3 := by decide
private lemma half_pos_s3 : (0 : ℝ) < 1 / 2 := by norm_num
private lemma half_lt_one_s3 : (1 : ℝ) / 2 < 1 := by norm_num

private lemma half_sup_three : (1 / 2 : ℝ) * Real.log (3 : ℝ) < Real.log 2 := by
  have h1 : Real.log (3 : ℝ) < Real.log ((2 : ℝ) ^ (2 : ℕ)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1; linarith

private lemma summable_prod_mul_s3 {ι ι' : Type*} (f : ι → ℝ) (g : ι' → ℝ)
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ j, 0 ≤ g j) :
    Summable (fun p : ι × ι' => f p.1 * g p.2) :=
  Summable.mul_of_nonneg hf hg hf0 hg0

private lemma prod_le_one_of_nonneg_s3 {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    exact (mul_le_of_le_one_left hs0 ha1).trans hs1

private lemma prod_le_prod_of_nonneg_s3 {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf0 a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hsle := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hsle hs0 (ha0.trans hag)

private lemma nat_le_two_pow_half_s3 : ∀ n : ℕ, 10 ≤ n → n ≤ 2 ^ (n / 2) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    by_cases he : k % 2 = 0
    · have h1 : (k + 1) / 2 = k / 2 := by omega
      have h2 : 2 ^ (k / 2) ≥ k + 1 := by
        have hstrong : ∀ m : ℕ, 5 ≤ m → 2 * m + 2 ≤ 2 ^ m := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ j hj ihj => rw [pow_succ]; omega
        have := hstrong (k / 2) (by omega)
        omega
      rw [h1]; omega
    · have h1 : (k + 1) / 2 = k / 2 + 1 := by omega
      rw [h1, pow_succ]; omega

private lemma isFarQ_of_adelic_top3_s3 {N E : ℕ} (_hN : 1 ≤ N) (hE : 3 ≤ E)
    (w : ℤ) (ξ : ZMod (3 ^ N))
    (hy : yFreqQ 3 N ξ = (w : ZMod (3 ^ N)) * invTwo (3 ^ N) ^ E)
    (herr : |(w : ℝ)| / ((2 : ℝ) ^ E * (3 : ℝ) ^ N) < 1 / (16 * (3 : ℝ)))
    (htop : let q2 : ZMod (2 ^ E) := (w : ZMod (2 ^ E)) * invQ 3 odd_three E ^ N
      1 ≤ q2.val / 2 ^ (E - 3) ∧ q2.val / 2 ^ (E - 3) ≤ 6) :
    isFarQ 3 N ξ := by
  set qQ : ZMod (3 ^ N) := (w : ZMod (3 ^ N)) * invTwo (3 ^ N) ^ E
  set q2 : ZMod (2 ^ E) := (w : ZMod (2 ^ E)) * invQ 3 odd_three E ^ N
  obtain ⟨z, hz⟩ := adelic_partial_fraction_odd_q odd_three N E w
  change (qQ.val : ℝ) / (3 : ℝ) ^ N + (q2.val : ℝ) / (2 : ℝ) ^ E =
    (w : ℝ) / ((2 : ℝ) ^ E * (3 : ℝ) ^ N) + (z : ℝ) at hz
  have h2E : 2 ^ E = 8 * 2 ^ (E - 3) := by
    rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add, show 3 + (E - 3) = E by omega]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
  have hqNpos : (0 : ℝ) < (3 : ℝ) ^ N := by positivity
  have hq2_lo : (1 / 8 : ℝ) ≤ (q2.val : ℝ) / (2 : ℝ) ^ E := by
    have h1 : 2 ^ (E - 3) ≤ q2.val := by
      have := htop.1; have hdm := Nat.div_mul_le_self q2.val (2 ^ (E - 3)); nlinarith
    have h1r : (2 : ℝ) ^ (E - 3) ≤ (q2.val : ℝ) := by exact_mod_cast h1
    have h2Er : (2 : ℝ) ^ E = 8 * (2 : ℝ) ^ (E - 3) := by exact_mod_cast h2E
    rw [div_le_div_iff₀ (by norm_num) h2pos, h2Er]; linarith
  have hq2_hi : (q2.val : ℝ) / (2 : ℝ) ^ E < 7 / 8 := by
    have h1 : q2.val < 7 * 2 ^ (E - 3) := by
      have hle6 : q2.val / 2 ^ (E - 3) ≤ 6 := htop.2
      have hdm := Nat.div_add_mod q2.val (2 ^ (E - 3))
      have hmod := Nat.mod_lt q2.val (by positivity : 0 < 2 ^ (E - 3))
      have hmul6 : 2 ^ (E - 3) * (q2.val / 2 ^ (E - 3)) ≤ 2 ^ (E - 3) * 6 :=
        Nat.mul_le_mul_left _ hle6
      omega
    have h1r : (q2.val : ℝ) < 7 * (2 : ℝ) ^ (E - 3) := by exact_mod_cast h1
    have h2Er : (2 : ℝ) ^ E = 8 * (2 : ℝ) ^ (E - 3) := by exact_mod_cast h2E
    rw [div_lt_div_iff₀ h2pos (by norm_num), h2Er]; linarith
  have hqQ_lo : (0 : ℝ) ≤ (qQ.val : ℝ) / (3 : ℝ) ^ N := by positivity
  have hqQ_hi : (qQ.val : ℝ) / (3 : ℝ) ^ N < 1 :=
    (div_lt_one hqNpos).mpr (by exact_mod_cast ZMod.val_lt qQ)
  have herr_abs : |(w : ℝ) / ((2 : ℝ) ^ E * (3 : ℝ) ^ N)| < 1 / 48 := by
    rw [abs_div, abs_of_pos (mul_pos h2pos hqNpos)]; linarith
  have herr_lo : -(1 / 48 : ℝ) < (w : ℝ) / ((2 : ℝ) ^ E * (3 : ℝ) ^ N) := (abs_lt.mp herr_abs).1
  have herr_hi : (w : ℝ) / ((2 : ℝ) ^ E * (3 : ℝ) ^ N) < 1 / 48 := (abs_lt.mp herr_abs).2
  have hz_eq1 : z = 1 := by
    have hzr_lo : (0 : ℝ) < (z : ℝ) := by linarith
    have hzr_hi : (z : ℝ) < 2 := by linarith
    have hz1 : (0 : ℤ) < z := by exact_mod_cast hzr_lo
    have hz2 : z < 2 := by exact_mod_cast hzr_hi
    omega
  rw [hz_eq1, Int.cast_one] at hz
  have hqQ_ge : (1 / 12 : ℝ) ≤ (qQ.val : ℝ) / (3 : ℝ) ^ N := by linarith
  have hqQ_le : (qQ.val : ℝ) / (3 : ℝ) ^ N ≤ 11 / 12 := by linarith
  unfold isFarQ
  rw [hy]
  change 3 ^ N ≤ 12 * qQ.val ∧ 12 * qQ.val ≤ 11 * 3 ^ N
  constructor
  · have : (3 : ℝ) ^ N ≤ 12 * (qQ.val : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hqNpos] at hqQ_ge; linarith
    exact_mod_cast this
  · have : 12 * (qQ.val : ℝ) ≤ 11 * (3 : ℝ) ^ N := by
      rw [div_le_div_iff₀ hqNpos (by norm_num)] at hqQ_le; linarith
    exact_mod_cast this

/-- Abstract `q = 3, ρ = 1/2` Feynman–Kac axioms (satisfied identically by `‖syrHatPhased θ‖`
    for EVERY real phase `θ : ℝ`!). -/
structure IsSyr3FK (G : (m : ℕ) → ZMod (3 ^ m) → ℝ) : Prop where
  nonneg : ∀ m ξ, 0 ≤ G m ξ
  le_one : ∀ m ξ, G m ξ ≤ 1
  step1 : ∀ m ξ, G (m + 1) ξ ≤
    ∑' a : ℕ, geomBiased (1 / 2) a * G m (shiftFreqQ 3 m (Nat.le_succ m) ξ (a + 1))
  step2 : ∀ m, 1 ≤ m → ∀ ξ : ZMod (3 ^ (m + 2)), G (m + 2) ξ ≤
    ∑' p : ℕ × ℕ, geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 *
      twoStepWeightQ 3 (m + 2) ξ p.1 p.2 *
      G m (shiftFreqQ 3 m (by omega) ξ (p.1 + p.2 + 2))

private lemma primFilter3_nonempty {m : ℕ} (hm : 1 ≤ m) :
    (Finset.univ.filter (fun ξ : ZMod (3 ^ m) => ¬ 3 ∣ ξ.val)).Nonempty := by
  refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have hgt1 : 1 < 3 ^ m := by
    calc 1 < 3 ^ 1 := by norm_num
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm
  have : NeZero (3 ^ m) := ⟨by positivity⟩
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hgt1]
  omega

/-- Maximal primitive value `M_G G m = sup_{3 ∤ ξ} G m ξ` for an abstract `IsSyr3FK` family `G`. -/
noncomputable def M_G (G : (m : ℕ) → ZMod (3 ^ m) → ℝ) (m : ℕ) : ℝ :=
  if h : 1 ≤ m then
    (Finset.univ.filter (fun ξ : ZMod (3 ^ m) => ¬ 3 ∣ ξ.val)).sup'
      (primFilter3_nonempty h) (fun ξ => G m ξ)
  else 1

private lemma G_le_M_G {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} {m : ℕ} (hm : 1 ≤ m)
    {ξ : ZMod (3 ^ m)} (hξ : ¬ 3 ∣ ξ.val) : G m ξ ≤ M_G G m := by
  unfold M_G; rw [dite_eq_left hm]
  exact Finset.le_sup' (fun η : ZMod (3 ^ m) => G m η) (Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, hξ⟩)

private lemma M_G_nonneg {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} (hG : IsSyr3FK G) (m : ℕ) :
    0 ≤ M_G G m := by
  unfold M_G
  split_ifs with h
  · obtain ⟨ξ, hξ⟩ := primFilter3_nonempty h
    exact (hG.nonneg m ξ).trans (Finset.le_sup' (fun η => G m η) hξ)
  · exact zero_le_one

private lemma M_G_le_one {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} (hG : IsSyr3FK G) (m : ℕ) :
    M_G G m ≤ 1 := by
  unfold M_G
  split_ifs with h
  · exact Finset.sup'_le _ _ fun ξ _ => hG.le_one m ξ
  · exact le_rfl

private lemma M_G_le_of_forall {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} {m : ℕ} (hm : 1 ≤ m) {B : ℝ}
    (h : ∀ ξ : ZMod (3 ^ m), ¬ 3 ∣ ξ.val → G m ξ ≤ B) : M_G G m ≤ B := by
  unfold M_G; rw [dite_eq_left hm]
  exact Finset.sup'_le _ _ fun ξ hξ => h ξ (Finset.mem_filter.mp hξ).2

private lemma M_G_antitone {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} (hG : IsSyr3FK G)
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : M_G G m₂ ≤ M_G G m₁ := by
  have hsucc : ∀ m : ℕ, M_G G (m + 1) ≤ M_G G m := fun m => by
    by_cases hm : 1 ≤ m
    · refine M_G_le_of_forall (by omega) fun ξ hξ => ?_
      have hs := summable_geomBiased half_pos_s3 half_lt_one_s3
      have h1 := hG.step1 m ξ
      have h2 : (∑' a : ℕ, geomBiased (1 / 2) a * G m (shiftFreqQ 3 m (Nat.le_succ m) ξ (a + 1))) ≤
          ∑' a : ℕ, geomBiased (1 / 2) a * M_G G m :=
        Summable.tsum_le_tsum
          (fun a => mul_le_mul_of_nonneg_left
            (G_le_M_G hm (shiftFreqQ_not_dvd_q odd_three hm (Nat.le_succ m) hξ (a + 1)))
            (geomBiased_nonneg half_pos_s3 half_lt_one_s3 a))
          (Summable.of_nonneg_of_le
            (fun a => mul_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 a) (hG.nonneg _ _))
            (fun a => mul_le_of_le_one_right (geomBiased_nonneg half_pos_s3 half_lt_one_s3 a) (hG.le_one _ _)) hs)
          (hs.mul_right _)
      rw [tsum_mul_right, tsum_geomBiased half_pos_s3 half_lt_one_s3, one_mul] at h2
      exact h1.trans h2
    · have hm0 : m = 0 := by omega
      subst hm0; unfold M_G; simp only [Nat.not_le.mpr Nat.zero_lt_one, ↓reduceDIte]
      exact M_G_le_one hG 1
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (hsucc _).trans ih

private lemma G_shiftFreqQ_congr {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} {m k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (h₁ : k₁ ≤ m) (h₂ : k₂ ≤ m) (ξ : ZMod (3 ^ m)) (e₁ e₂ : ℕ) (he : e₁ = e₂) :
    G k₁ (shiftFreqQ 3 k₁ h₁ ξ e₁) = G k₂ (shiftFreqQ 3 k₂ h₂ ξ e₂) := by
  subst hk; subst he; rfl

private lemma G_two_step_far_le {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} (hG : IsSyr3FK G)
    {m : ℕ} (hm : 1 ≤ m) {ξ : ZMod (3 ^ (m + 2))} (hξ : ¬ 3 ∣ ξ.val)
    (hfar : isFarQ 3 (m + 2) ξ) {B : ℝ}
    (hB : ∀ η : ZMod (3 ^ m), ¬ 3 ∣ η.val → G m η ≤ B) :
    G (m + 2) ξ ≤ (1 - ηQ 3 (1 / 2)) * B := by
  have hB0 : 0 ≤ B := (hG.nonneg m (shiftFreqQ 3 m (by omega) ξ 2)).trans
    (hB _ (shiftFreqQ_not_dvd_q odd_three hm (by omega) hξ 2))
  have hs := summable_geomBiased half_pos_s3 half_lt_one_s3
  have hs2 := Summable.mul_of_nonneg hs hs (geomBiased_nonneg half_pos_s3 half_lt_one_s3)
    (geomBiased_nonneg half_pos_s3 half_lt_one_s3)
  have h1 := hG.step2 m hm ξ
  have hsumm_lhs : Summable (fun p : ℕ × ℕ => geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 *
      twoStepWeightQ 3 (m + 2) ξ p.1 p.2 * G m (shiftFreqQ 3 m (by omega) ξ (p.1 + p.2 + 2))) :=
    Summable.of_nonneg_of_le
      (fun p => mul_nonneg (mul_nonneg (mul_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _)
        (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _)) (twoStepWeightQ_nonneg (by omega) _ _ _ _)) (hG.nonneg _ _))
      (fun p => by
        have hle1 : twoStepWeightQ 3 (m + 2) ξ p.1 p.2 * G m (shiftFreqQ 3 m (by omega) ξ (p.1 + p.2 + 2)) ≤ 1 :=
          (mul_le_of_le_one_left (hG.nonneg _ _) (twoStepWeightQ_le_one (by omega) _ _ _ _)).trans (hG.le_one _ _)
        calc _ = (geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2) *
              (twoStepWeightQ 3 (m + 2) ξ p.1 p.2 * G m (shiftFreqQ 3 m (by omega) ξ (p.1 + p.2 + 2))) := by ring
          _ ≤ geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 :=
              mul_le_of_le_one_right (mul_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _)
                (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _)) hle1)
      hs2
  have hsumm_w : Summable (fun p : ℕ × ℕ => geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 *
      twoStepWeightQ 3 (m + 2) ξ p.1 p.2 * B) :=
    Summable.of_nonneg_of_le
      (fun p => mul_nonneg (mul_nonneg (mul_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _)
        (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _)) (twoStepWeightQ_nonneg (by omega) _ _ _ _)) hB0)
      (fun p => mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (mul_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _)
          (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _)) (twoStepWeightQ_le_one (by omega) _ _ _ _)) hB0)
      (hs2.mul_right B)
  have h2 : (∑' p : ℕ × ℕ, geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 *
      twoStepWeightQ 3 (m + 2) ξ p.1 p.2 * G m (shiftFreqQ 3 m (by omega) ξ (p.1 + p.2 + 2))) ≤
      (∑' p : ℕ × ℕ, geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 *
        twoStepWeightQ 3 (m + 2) ξ p.1 p.2) * B := by
    rw [← tsum_mul_right]
    exact Summable.tsum_le_tsum (fun p => mul_le_mul_of_nonneg_left
      (hB _ (shiftFreqQ_not_dvd_q odd_three hm (by omega) hξ _))
      (mul_nonneg (mul_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _)
        (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _)) (twoStepWeightQ_nonneg (by omega) _ _ _ _)))
      hsumm_lhs hsumm_w
  let pair : Finset (ℕ × ℕ) := {(0, 1), (1, 0)}
  have hw_eval : (∑' p : ℕ × ℕ, geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 *
      twoStepWeightQ 3 (m + 2) ξ p.1 p.2) = 1 - ηQ 3 (1 / 2) := by
    have hrew : (fun p : ℕ × ℕ => geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 *
        twoStepWeightQ 3 (m + 2) ξ p.1 p.2) =
        fun p => geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 -
          (if p ∈ pair then geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 * (4 * δQ 3) else 0) := by
      ext p
      unfold twoStepWeightQ
      by_cases hp : p ∈ pair
      · have hor : (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0) := by
          simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> simp
        rw [ite_eq_left ⟨hfar, hor⟩, ite_eq_left hp]; ring
      · have hnot : ¬ (isFarQ 3 (m + 2) ξ ∧ ((p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0))) := by
          rintro ⟨_, h⟩; apply hp
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Finset.mem_insert_self _ _ |> fun hm => by rwa [show p = (0, 1) by ext <;> assumption]
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _) |> fun hm => by rwa [show p = (1, 0) by ext <;> assumption]
        rw [ite_eq_right hnot, ite_eq_right hp]; ring
    have hs_pair : Summable (fun p : ℕ × ℕ => if p ∈ pair then geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 * (4 * δQ 3) else 0) :=
      summable_of_ne_finset_zero (s := pair) (fun p hp => ite_eq_right hp)
    rw [hrew, hs2.tsum_sub hs_pair, ← hs.tsum_mul_tsum hs hs2, tsum_geomBiased half_pos_s3 half_lt_one_s3, mul_one,
        tsum_eq_sum (s := pair) (fun p hp => ite_eq_right hp)]
    have hne : ((0, 1) : ℕ × ℕ) ≠ (1, 0) := by decide
    simp only [pair, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte]
    unfold ηQ geomBiased; ring
  rw [hw_eval] at h2
  exact h1.trans h2

private lemma G_two_step_far_le_sub {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} (hG : IsSyr3FK G)
    {n : ℕ} (hn : 3 ≤ n) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) (hfar : isFarQ 3 n ξ) {B : ℝ}
    (hB : ∀ η : ZMod (3 ^ (n - 2)), ¬ 3 ∣ η.val → G (n - 2) η ≤ B) :
    G n ξ ≤ (1 - ηQ 3 (1 / 2)) * B := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact G_two_step_far_le hG (by omega) hξ hfar hB

private noncomputable def G_stop (G : (m : ℕ) → ZMod (3 ^ m) → ℝ)
    (m' m_bot j d : ℕ) (ξ : ZMod (3 ^ m')) : ℝ :=
  if h : m_bot + 1 ≤ m' - j then
    ∑' a : ℕ, geomBiased (1 / 2) a *
      G (m' - j - 1) (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (d + a + 1))
  else M_G G m_bot

private lemma G_stop_nonneg {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} (hG : IsSyr3FK G)
    (m' m_bot j d : ℕ) (ξ : ZMod (3 ^ m')) : 0 ≤ G_stop G m' m_bot j d ξ := by
  unfold G_stop
  split_ifs
  · exact tsum_nonneg fun a => mul_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 a) (hG.nonneg _ _)
  · exact M_G_nonneg hG m_bot

private lemma G_stop_le_M_G {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} (hG : IsSyr3FK G)
    {m' m_bot : ℕ} (hbot : 1 ≤ m_bot) (j d : ℕ) {ξ : ZMod (3 ^ m')} (hξ : ¬ 3 ∣ ξ.val) :
    G_stop G m' m_bot j d ξ ≤ M_G G m_bot := by
  unfold G_stop
  split_ifs with h
  · have hs := summable_geomBiased half_pos_s3 half_lt_one_s3
    have h1 : (∑' a : ℕ, geomBiased (1 / 2) a * G (m' - j - 1) (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (d + a + 1))) ≤
        ∑' a : ℕ, geomBiased (1 / 2) a * M_G G m_bot :=
      Summable.tsum_le_tsum
        (fun a => mul_le_mul_of_nonneg_left
          ((G_le_M_G (by omega) (shiftFreqQ_not_dvd_q odd_three (by omega) (by omega) hξ _)).trans
            (M_G_antitone hG (by omega)))
          (geomBiased_nonneg half_pos_s3 half_lt_one_s3 a))
        (Summable.of_nonneg_of_le
          (fun a => mul_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 a) (hG.nonneg _ _))
          (fun a => mul_le_of_le_one_right (geomBiased_nonneg half_pos_s3 half_lt_one_s3 a) (hG.le_one _ _)) hs)
        (hs.mul_right _)
    rwa [tsum_mul_right, tsum_geomBiased half_pos_s3 half_lt_one_s3, one_mul] at h1
  · exact le_rfl

private lemma G_le_G_stop_zero {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} (hG : IsSyr3FK G)
    {m' m_bot : ℕ} (hm' : m_bot + 1 ≤ m') (ξ : ZMod (3 ^ m')) :
    G m' ξ ≤ G_stop G m' m_bot 0 0 ξ := by
  unfold G_stop
  have h1 : m_bot + 1 ≤ m' - 0 := by omega
  rw [dite_eq_left h1]
  obtain ⟨m₁, rfl⟩ : ∃ m₁, m' = m₁ + 1 := ⟨m' - 1, by omega⟩
  refine (hG.step1 m₁ ξ).trans (le_of_eq (tsum_congr fun a => ?_))
  exact congrArg (geomBiased (1 / 2) a * ·) (G_shiftFreqQ_congr (by omega) _ _ ξ _ _ (by omega))

private lemma G_stop_coin_step {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} (hG : IsSyr3FK G)
    {m' m_bot : ℕ} (hbot : 1 ≤ m_bot) (j d : ℕ) {ξ : ZMod (3 ^ m')} (hξ : ¬ 3 ∣ ξ.val) :
    G_stop G m' m_bot j d ξ ≤
      (1 / 2 : ℝ) * G_stop G m' m_bot (j + 1) (d + 1) ξ +
      (1 - 1 / 2 : ℝ) * G_stop G m' m_bot j (d + 1) ξ := by
  by_cases h1 : m_bot + 1 ≤ m' - j
  · have hs := summable_geomBiased half_pos_s3 half_lt_one_s3
    have hsumm : Summable (fun a : ℕ => geomBiased (1 / 2) a *
        G (m' - j - 1) (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (d + a + 1))) :=
      Summable.of_nonneg_of_le
        (fun a => mul_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 a) (hG.nonneg _ _))
        (fun a => mul_le_of_le_one_right (geomBiased_nonneg half_pos_s3 half_lt_one_s3 a) (hG.le_one _ _)) hs
    have hsplit : G_stop G m' m_bot j d ξ =
        (1 / 2 : ℝ) * G (m' - j - 1) (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (d + 1)) +
        (1 - 1 / 2 : ℝ) * G_stop G m' m_bot j (d + 1) ξ := by
      unfold G_stop
      rw [dite_eq_left h1, dite_eq_left h1, hsumm.tsum_eq_zero_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · unfold geomBiased; simp
      · have hstep : ∀ a : ℕ,
            geomBiased (1 / 2) (a + 1) * G (m' - j - 1) (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (d + (a + 1) + 1)) =
            (1 - 1 / 2 : ℝ) * (geomBiased (1 / 2) a *
              G (m' - j - 1) (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (d + 1 + a + 1))) := by
          intro a
          have hg : geomBiased (1 / 2) (a + 1) = (1 - 1 / 2 : ℝ) * geomBiased (1 / 2) a := by
            unfold geomBiased; rw [pow_succ']; ring
          have hda : d + (a + 1) + 1 = d + 1 + a + 1 := by omega
          rw [hg, hda, mul_assoc]
        simp_rw [hstep, tsum_mul_left]
    rw [hsplit]
    have hnn : (0 : ℝ) ≤ 1 / 2 := by norm_num
    gcongr
    by_cases h2 : m_bot + 1 ≤ m' - (j + 1)
    · unfold G_stop; rw [dite_eq_left h2]
      set n₂ : ℕ := m' - (j + 1) - 1
      have hn : m' - j - 1 = n₂ + 1 := by omega
      have hstep := hG.step1 n₂ (shiftFreqQ 3 (n₂ + 1) (by omega) ξ (d + 1))
      have hcast := G_shiftFreqQ_congr (G := G) hn (by omega) (by omega) ξ (d + 1) (d + 1) rfl
      rw [hcast]
      refine hstep.trans (le_of_eq (tsum_congr fun a => ?_))
      rw [shiftFreqQ_comp odd_three]
      exact congrArg (geomBiased (1 / 2) a * ·) (G_shiftFreqQ_congr rfl (by omega) (by omega) ξ _ _ (by omega))
    · unfold G_stop; rw [dite_eq_right h2]
      exact (G_le_M_G (by omega) (shiftFreqQ_not_dvd_q odd_three (by omega) (by omega) hξ _)).trans
        (M_G_antitone hG (by omega))
  · have h2 : ¬ m_bot + 1 ≤ m' - (j + 1) := by omega
    unfold G_stop; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h1]; ring_nf; exact le_rfl

private lemma G_coin_flip_crossing_binomial {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} (hG : IsSyr3FK G)
    {m' m_bot : ℕ} (hbot : 1 ≤ m_bot) (hm' : m_bot + 1 ≤ m')
    {ξ : ZMod (3 ^ m')} (hξ : ¬ 3 ∣ ξ.val) (K : ℕ) :
    G m' ξ ≤
      ∑ j ∈ Finset.range (K + 1),
        (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) *
          G_stop G m' m_bot j K ξ := by
  have hind : ∀ k : ℕ, ∀ j d : ℕ,
      G_stop G m' m_bot j d ξ ≤
        ∑ i ∈ Finset.range (k + 1),
          (Nat.choose k i : ℝ) * (1 / 2 : ℝ) ^ i * (1 - 1 / 2 : ℝ) ^ (k - i) *
            G_stop G m' m_bot (j + i) (d + k) ξ := by
    intro k
    induction k with
    | zero => intro j d; simp
    | succ k ih =>
      intro j d
      have hstep := G_stop_coin_step hG hbot j d hξ
      have hih1 := ih (j + 1) (d + 1)
      have hih2 := ih j (d + 1)
      have hsum1 : (1 / 2 : ℝ) * (∑ i ∈ Finset.range (k + 1),
            (Nat.choose k i : ℝ) * (1 / 2 : ℝ) ^ i * (1 - 1 / 2 : ℝ) ^ (k - i) *
              G_stop G m' m_bot (j + 1 + i) (d + 1 + k) ξ) =
          ∑ i ∈ Finset.range (k + 2),
            (if i = 0 then (0 : ℝ) else (Nat.choose k (i - 1) : ℝ)) *
              (1 / 2 : ℝ) ^ i * (1 - 1 / 2 : ℝ) ^ (k + 1 - i) *
              G_stop G m' m_bot (j + i) (d + (k + 1)) ξ := by
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [↓reduceIte, zero_mul, add_zero, Nat.add_sub_cancel, Nat.succ_ne_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : j + 1 + i = j + (i + 1) := by omega
        have h2 : d + 1 + k = d + (k + 1) := by omega
        have h3 : k + 1 - (i + 1) = k - i := by omega
        rw [h1, h2, h3, pow_succ']; ring
      have hsum2 : (1 - 1 / 2 : ℝ) * (∑ i ∈ Finset.range (k + 1),
            (Nat.choose k i : ℝ) * (1 / 2 : ℝ) ^ i * (1 - 1 / 2 : ℝ) ^ (k - i) *
              G_stop G m' m_bot (j + i) (d + 1 + k) ξ) =
          ∑ i ∈ Finset.range (k + 2),
            (if i = k + 1 then (0 : ℝ) else (Nat.choose k i : ℝ)) *
              (1 / 2 : ℝ) ^ i * (1 - 1 / 2 : ℝ) ^ (k + 1 - i) *
              G_stop G m' m_bot (j + i) (d + (k + 1)) ξ := by
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [↓reduceIte, zero_mul, add_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < k + 1 := Finset.mem_range.mp hi
        have hne : i ≠ k + 1 := by omega
        have h2 : d + 1 + k = d + (k + 1) := by omega
        have h3 : k + 1 - i = (k - i) + 1 := by omega
        rw [ite_eq_right hne, h2, h3, pow_succ']; ring
      have hnn1 : (0 : ℝ) ≤ 1 / 2 := by norm_num
      have hnn2 : (0 : ℝ) ≤ 1 - 1 / 2 := by norm_num
      calc G_stop G m' m_bot j d ξ
          ≤ (1 / 2 : ℝ) * G_stop G m' m_bot (j + 1) (d + 1) ξ +
            (1 - 1 / 2 : ℝ) * G_stop G m' m_bot j (d + 1) ξ := hstep
        _ ≤ (1 / 2 : ℝ) * (∑ i ∈ Finset.range (k + 1),
              (Nat.choose k i : ℝ) * (1 / 2 : ℝ) ^ i * (1 - 1 / 2 : ℝ) ^ (k - i) *
                G_stop G m' m_bot (j + 1 + i) (d + 1 + k) ξ) +
            (1 - 1 / 2 : ℝ) * (∑ i ∈ Finset.range (k + 1),
              (Nat.choose k i : ℝ) * (1 / 2 : ℝ) ^ i * (1 - 1 / 2 : ℝ) ^ (k - i) *
                G_stop G m' m_bot (j + i) (d + 1 + k) ξ) := by gcongr
        _ = ∑ i ∈ Finset.range (k + 2),
              ((if i = 0 then (0 : ℝ) else (Nat.choose k (i - 1) : ℝ)) +
               (if i = k + 1 then (0 : ℝ) else (Nat.choose k i : ℝ))) *
              (1 / 2 : ℝ) ^ i * (1 - 1 / 2 : ℝ) ^ (k + 1 - i) *
              G_stop G m' m_bot (j + i) (d + (k + 1)) ξ := by
              rw [hsum1, hsum2, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hi_le : i ≤ k + 1 := by have := Finset.mem_range.mp hi; omega
              congr 3
              cases i with
              | zero => simp
              | succ i' =>
                by_cases heq : i' + 1 = k + 1
                · have hk : i' = k := by omega
                  subst hk; simp
                · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                    Nat.add_sub_cancel, ite_eq_right heq, Nat.choose_succ_succ, Nat.cast_add]
  simpa using (G_le_G_stop_zero hG hm' ξ).trans (hind K 0 0)

private lemma G_subcase1 {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} (hG : IsSyr3FK G) :
    ∀ K : ℕ, ∀ m' : ℕ, K + 4 ≤ m' → ∀ ξ : ZMod (3 ^ m'), ¬ 3 ∣ ξ.val →
      ∀ u : ℤ, u ≠ 0 → 4 * 3 * u.natAbs < 3 ^ m' → (u : ZMod (3 ^ m')) = yFreqQ 3 m' ξ →
      u.natAbs.factorization 2 = K →
      ∀ B : ℝ, 0 ≤ B →
        (∀ n : ℕ, m' - (K + 3) ≤ n → n < m' →
          ∀ η : ZMod (3 ^ n), ¬ 3 ∣ η.val → G n η ≤ B) →
      G m' ξ ≤ (1 - (1 / 2 : ℝ) * ηQ 3 (1 / 2)) * B := by
  have hη0 := ηQ_pos (by omega : 3 ≤ 3) half_pos_s3 half_lt_one_s3
  have hηhalf := ηQ_lt_half (by omega : 3 ≤ 3) half_pos_s3 half_lt_one_s3
  intro K
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    intro m' hm' ξ hξ u hu0 hu4q huy huK B hB0 hB
    have hpow2_dvd : 2 ^ K ∣ u.natAbs := by rw [← huK]; exact Nat.ordProj_dvd u.natAbs 2
    obtain ⟨w, hw⟩ := Int.natCast_dvd.mpr hpow2_dvd
    have hw_odd : w.natAbs % 2 = 1 := by
      have hne : u.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hu0
      have hmul : u.natAbs = 2 ^ K * w.natAbs := by
        have := congrArg Int.natAbs hw; simpa [Int.natAbs_mul] using this
      have hnot2 : ¬ 2 ∣ w.natAbs := by
        intro h2w
        have h2K1 : 2 ^ (K + 1) ∣ u.natAbs := by
          obtain ⟨t, ht⟩ := h2w; refine ⟨t, ?_⟩; rw [hmul, ht, pow_succ]; ring
        have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp h2K1
        omega
      omega
    obtain ⟨m₁, hm₁⟩ : ∃ m₁, m' = m₁ + 1 := ⟨m' - 1, by omega⟩
    have hstep1 : G m' ξ ≤
        ∑' a : ℕ, geomBiased (1 / 2) a * G (m' - 1) (shiftFreqQ 3 (m' - 1) (by omega) ξ (a + 1)) := by
      subst hm₁; simpa [Nat.add_sub_cancel] using hG.step1 m₁ ξ
    let g : ℕ → ℝ := fun a =>
      if a < K then (1 - (1 / 2 : ℝ) * ηQ 3 (1 / 2)) * B
      else if a = K then (1 - ηQ 3 (1 / 2)) * B
      else B
    have hqpow : 3 ^ m' = 3 * 3 ^ (m' - 1) := by
      have : m' = (m' - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hbranch : ∀ a : ℕ, G (m' - 1) (shiftFreqQ 3 (m' - 1) (by omega) ξ (a + 1)) ≤ g a := by
      intro a
      set ξ₁ := shiftFreqQ 3 (m' - 1) (by omega) ξ (a + 1)
      have hξ₁ : ¬ 3 ∣ ξ₁.val := shiftFreqQ_not_dvd_q odd_three (by omega) (by omega) hξ (a + 1)
      have hy₁ : (2 : ZMod (3 ^ (m' - 1))) ^ (a + 1) * yFreqQ 3 (m' - 1) ξ₁ = (u : ZMod (3 ^ (m' - 1))) := by
        have hcast_u : (u : ZMod (3 ^ (m' - 1))) = projHom 3 (by omega : m' - 1 ≤ m') (yFreqQ 3 m' ξ) := by
          rw [← huy, map_intCast]
        rw [hcast_u]; unfold yFreqQ ξ₁; rw [shiftFreqQ_comp odd_three]; unfold shiftFreqQ
        have hc := pow_two_mul_pow_invTwo_qpow odd_three (m' - 1) (a + 1)
        calc (2 : ZMod (3 ^ (m' - 1))) ^ (a + 1) *
              (projHom 3 (by omega) ξ * invTwo (3 ^ (m' - 1)) ^ (a + 1 + 2))
            = ((2 : ZMod (3 ^ (m' - 1))) ^ (a + 1) * invTwo (3 ^ (m' - 1)) ^ (a + 1)) *
              (projHom 3 (by omega) ξ * invTwo (3 ^ (m' - 1)) ^ 2) := by rw [pow_add]; ring
          _ = projHom 3 (by omega) ξ * invTwo (3 ^ (m' - 1)) ^ 2 := by rw [hc, one_mul]
          _ = projHom 3 (by omega) (projHom 3 le_rfl ξ * invTwo (3 ^ m') ^ 2) := by
                rw [map_mul, map_pow, projHom_comp_w, projHom_invTwo odd_three]
      by_cases hlt : a < K
      · dsimp only [g]; rw [ite_eq_left hlt]
        set K' : ℕ := K - (a + 1)
        set u' : ℤ := ((2 ^ K' : ℕ) : ℤ) * w
        have hu'_eq : ((2 ^ (a + 1) : ℕ) : ℤ) * u' = u := by
          dsimp only [u']; rw [hw, ← mul_assoc]; congr 1
          norm_cast; rw [← pow_add, show a + 1 + K' = K by omega]
        have hy₁_u' : (u' : ZMod (3 ^ (m' - 1))) = yFreqQ 3 (m' - 1) ξ₁ := by
          have h1 : (2 : ZMod (3 ^ (m' - 1))) ^ (a + 1) * (u' : ZMod (3 ^ (m' - 1))) =
              (2 : ZMod (3 ^ (m' - 1))) ^ (a + 1) * yFreqQ 3 (m' - 1) ξ₁ := by
            rw [hy₁, ← hu'_eq]; push_cast; rfl
          have h2 := congrArg (fun z => invTwo (3 ^ (m' - 1)) ^ (a + 1) * z) h1
          have hc : invTwo (3 ^ (m' - 1)) ^ (a + 1) * (2 : ZMod (3 ^ (m' - 1))) ^ (a + 1) = 1 := by
            rw [mul_comm, pow_two_mul_pow_invTwo_qpow odd_three]
          simpa [← mul_assoc, hc] using h2
        by_cases hfar₁ : isFarQ 3 (m' - 1) ξ₁
        · exact (G_two_step_far_le_sub hG (by omega) hξ₁ hfar₁
            (fun η hη => hB (m' - 1 - 2) (by omega) (by omega) η hη)).trans
            (mul_le_mul_of_nonneg_right (by linarith) hB0)
        · have hu'_abs : 2 ^ (a + 1) * u'.natAbs = u.natAbs := by
            have := congrArg Int.natAbs hu'_eq; simpa [Int.natAbs_mul] using this
          have h2ge : 2 ≤ 2 ^ (a + 1) :=
            (by norm_num : 2 = 2 ^ 1).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
          have h2u' : 2 * u'.natAbs ≤ u.natAbs := (Nat.mul_le_mul_right _ h2ge).trans hu'_abs.le
          have hu'_lt_eighth : 8 * u'.natAbs < 3 ^ (m' - 1) := by nlinarith
          have hu'_small : 4 * 3 * u'.natAbs < 3 ^ (m' - 1) := by
            by_contra hbig; push Not at hbig
            apply hfar₁; unfold isFarQ
            set v : ℕ := u'.natAbs
            have hv_ltq : v < 3 ^ (m' - 1) := by omega
            rcases le_or_gt 0 u' with hpos | hneg
            · have hpos_eq : u' = (v : ℤ) := (Int.natAbs_of_nonneg hpos).symm
              have hval : (yFreqQ 3 (m' - 1) ξ₁).val = v := by
                rw [← hy₁_u', hpos_eq, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hv_ltq]
              rw [hval]; omega
            · have hneg_eq : u' = -(v : ℤ) := by dsimp only [v]; omega
              have hval : (yFreqQ 3 (m' - 1) ξ₁).val = 3 ^ (m' - 1) - v := by
                have hzeq : yFreqQ 3 (m' - 1) ξ₁ + (v : ZMod (3 ^ (m' - 1))) = 0 := by
                  rw [← hy₁_u', hneg_eq, Int.cast_neg, Int.cast_natCast, neg_add_cancel]
                have hdvd : 3 ^ (m' - 1) ∣ (yFreqQ 3 (m' - 1) ξ₁).val + v := by
                  have h1 : (((yFreqQ 3 (m' - 1) ξ₁).val + v : ℕ) : ZMod (3 ^ (m' - 1))) = 0 := by
                    push_cast; rwa [ZMod.natCast_zmod_val]
                  exact (ZMod.natCast_eq_zero_iff _ _).mp h1
                have hy_lt : (yFreqQ 3 (m' - 1) ξ₁).val < 3 ^ (m' - 1) := ZMod.val_lt _
                have hv_pos : 0 < v := by dsimp only [v]; omega
                obtain ⟨t, ht⟩ := hdvd
                have ht1 : t = 1 := by nlinarith
                rw [ht1, mul_one] at ht; omega
              rw [hval]; omega
          have hu'_ne0 : u' ≠ 0 := fun h0 => hu0 (by rw [← hu'_eq, h0, mul_zero])
          have hu'_val2 : u'.natAbs.factorization 2 = K' := by
            have hmul : u'.natAbs = 2 ^ K' * w.natAbs := by dsimp only [u']; simp [Int.natAbs_mul]
            have hw_ne0 : w.natAbs ≠ 0 := by omega
            rw [hmul, Nat.factorization_mul (by positivity) hw_ne0, Finsupp.add_apply,
              Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
            have hw0 : w.natAbs.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
            omega
          exact ih K' (by omega) (m' - 1) (by omega) ξ₁ hξ₁ u' hu'_ne0 hu'_small hy₁_u' hu'_val2 B hB0
            (fun n hn1 hn2 η hη => hB n (by omega) (by omega) η hη)
      · by_cases heq : a = K
        · dsimp only [g]; rw [ite_eq_right hlt, ite_eq_left heq]
          have hy₁_w : (2 : ZMod (3 ^ (m' - 1))) * yFreqQ 3 (m' - 1) ξ₁ = (w : ZMod (3 ^ (m' - 1))) := by
            have h1 : (2 : ZMod (3 ^ (m' - 1))) ^ K * ((2 : ZMod (3 ^ (m' - 1))) * yFreqQ 3 (m' - 1) ξ₁) =
                (2 : ZMod (3 ^ (m' - 1))) ^ K * (w : ZMod (3 ^ (m' - 1))) := by
              have hlhs : (2 : ZMod (3 ^ (m' - 1))) ^ K * ((2 : ZMod (3 ^ (m' - 1))) * yFreqQ 3 (m' - 1) ξ₁) =
                  (2 : ZMod (3 ^ (m' - 1))) ^ (a + 1) * yFreqQ 3 (m' - 1) ξ₁ := by rw [heq, pow_succ']; ring
              rw [hlhs, hy₁, hw]; push_cast; rfl
            have h2 := congrArg (fun z => invTwo (3 ^ (m' - 1)) ^ K * z) h1
            have hc : invTwo (3 ^ (m' - 1)) ^ K * (2 : ZMod (3 ^ (m' - 1))) ^ K = 1 := by
              rw [mul_comm, pow_two_mul_pow_invTwo_qpow odd_three]
            simpa [← mul_assoc, hc] using h2
          have hw_small : 4 * w.natAbs < 3 ^ (m' - 1) := by
            have hmul : u.natAbs = 2 ^ K * w.natAbs := by
              have := congrArg Int.natAbs hw; simpa [Int.natAbs_mul] using this
            have hwle : w.natAbs ≤ u.natAbs := by
              calc w.natAbs = 1 * w.natAbs := (one_mul _).symm
                _ ≤ 2 ^ K * w.natAbs := Nat.mul_le_mul_right _ (Nat.one_le_pow K 2 (by decide))
                _ = u.natAbs := hmul.symm
            nlinarith
          have hfar₁ : isFarQ 3 (m' - 1) ξ₁ := by
            unfold isFarQ
            have hqodd : 3 ^ (m' - 1) % 2 = 1 := Nat.odd_iff.mp odd_three.pow
            set v : ℕ := w.natAbs
            rcases le_or_gt 0 w with hpos | hneg
            · have hpos_eq : w = (v : ℤ) := (Int.natAbs_of_nonneg hpos).symm
              set t : ℕ := (3 ^ (m' - 1) + v) / 2
              have ht_lt : t < 3 ^ (m' - 1) := by omega
              have h2t : 2 * t = 3 ^ (m' - 1) + v := by omega
              have hval : (yFreqQ 3 (m' - 1) ξ₁).val = t := by
                have heq_z : yFreqQ 3 (m' - 1) ξ₁ = (t : ZMod (3 ^ (m' - 1))) := by
                  have h1 : (2 : ZMod (3 ^ (m' - 1))) * (t : ZMod (3 ^ (m' - 1))) = (w : ZMod (3 ^ (m' - 1))) := by
                    have : ((2 * t : ℕ) : ZMod (3 ^ (m' - 1))) = (v : ZMod (3 ^ (m' - 1))) := by
                      rw [h2t]; push_cast
                      have hq0 : ((3 : ZMod (3 ^ (m' - 1))) ^ (m' - 1)) = 0 := by
                        exact_mod_cast ZMod.natCast_self (3 ^ (m' - 1))
                      rw [hq0, zero_add]
                    push_cast at this; rwa [hpos_eq, Int.cast_natCast]
                  have h2 := congrArg (fun z => invTwo (3 ^ (m' - 1)) * z) (hy₁_w.trans h1.symm)
                  have hc : invTwo (3 ^ (m' - 1)) * 2 = 1 := by rw [mul_comm, two_mul_invTwo_qpow odd_three]
                  simpa [← mul_assoc, hc] using h2
                rw [heq_z, ZMod.val_natCast, Nat.mod_eq_of_lt ht_lt]
              rw [hval]; omega
            · have hneg_eq : w = -(v : ℤ) := by dsimp only [v]; omega
              set t : ℕ := (3 ^ (m' - 1) - v) / 2
              have ht_lt : t < 3 ^ (m' - 1) := by omega
              have h2t : 2 * t + v = 3 ^ (m' - 1) := by omega
              have hval : (yFreqQ 3 (m' - 1) ξ₁).val = t := by
                have heq_z : yFreqQ 3 (m' - 1) ξ₁ = (t : ZMod (3 ^ (m' - 1))) := by
                  have h1 : (2 : ZMod (3 ^ (m' - 1))) * (t : ZMod (3 ^ (m' - 1))) = (w : ZMod (3 ^ (m' - 1))) := by
                    have : ((2 * t + v : ℕ) : ZMod (3 ^ (m' - 1))) = 0 := by rw [h2t, ZMod.natCast_self]
                    push_cast at this; rw [hneg_eq, Int.cast_neg, Int.cast_natCast]
                    exact eq_of_sub_eq_zero (by linear_combination this)
                  have h2 := congrArg (fun z => invTwo (3 ^ (m' - 1)) * z) (hy₁_w.trans h1.symm)
                  have hc : invTwo (3 ^ (m' - 1)) * 2 = 1 := by rw [mul_comm, two_mul_invTwo_qpow odd_three]
                  simpa [← mul_assoc, hc] using h2
                rw [heq_z, ZMod.val_natCast, Nat.mod_eq_of_lt ht_lt]
              rw [hval]; omega
          exact G_two_step_far_le_sub hG (by omega) hξ₁ hfar₁
            (fun η hη => hB (m' - 1 - 2) (by omega) (by omega) η hη)
        · dsimp only [g]; rw [ite_eq_right hlt, ite_eq_right heq]
          exact hB (m' - 1) (by omega) (by omega) ξ₁ hξ₁
    have hg_le : ∀ a : ℕ, 0 ≤ g a ∧ g a ≤ B := fun a => by
      dsimp only [g]; split_ifs
      · exact ⟨mul_nonneg (by linarith) hB0, mul_le_of_le_one_left hB0 (by linarith)⟩
      · exact ⟨mul_nonneg (by linarith) hB0, mul_le_of_le_one_left hB0 (by linarith)⟩
      · exact ⟨hB0, le_rfl⟩
    have hs := summable_geomBiased half_pos_s3 half_lt_one_s3
    have hsumm_lhs : Summable (fun a : ℕ => geomBiased (1 / 2) a * G (m' - 1) (shiftFreqQ 3 (m' - 1) (by omega) ξ (a + 1))) :=
      Summable.of_nonneg_of_le
        (fun a => mul_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 a) (hG.nonneg _ _))
        (fun a => mul_le_of_le_one_right (geomBiased_nonneg half_pos_s3 half_lt_one_s3 a) (hG.le_one _ _)) hs
    have hsumm_rhs : Summable (fun a : ℕ => geomBiased (1 / 2) a * g a) :=
      Summable.of_nonneg_of_le
        (fun a => mul_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 a) (hg_le a).1)
        (fun a => mul_le_mul_of_nonneg_left (hg_le a).2 (geomBiased_nonneg half_pos_s3 half_lt_one_s3 a))
        (hs.mul_right B)
    have hsum_g : ∑' a : ℕ, geomBiased (1 / 2) a * g a = (1 - (1 / 2 : ℝ) * ηQ 3 (1 / 2)) * B := by
      have hrew : (fun a : ℕ => geomBiased (1 / 2) a * g a) =
          fun a => geomBiased (1 / 2) a * B -
            ((if a < K then geomBiased (1 / 2) a * ((1 / 2 : ℝ) * ηQ 3 (1 / 2) * B) else 0) +
             (if a = K then geomBiased (1 / 2) a * (ηQ 3 (1 / 2) * B) else 0)) := by
        ext a; dsimp only [g]
        by_cases h1 : a < K
        · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by omega : a ≠ K)]; ring
        · by_cases h2 : a = K
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]; ring
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]; ring
      have hs1 : Summable (fun a : ℕ => if a < K then geomBiased (1 / 2) a * ((1 / 2 : ℝ) * ηQ 3 (1 / 2) * B) else 0) :=
        summable_of_ne_finset_zero (s := Finset.range K) (fun a ha => ite_eq_right (by simpa [Finset.mem_range] using ha))
      have hs2 : Summable (fun a : ℕ => if a = K then geomBiased (1 / 2) a * (ηQ 3 (1 / 2) * B) else 0) :=
        summable_of_ne_finset_zero (s := {K}) (fun a ha => ite_eq_right (by simpa using ha))
      rw [hrew, (hs.mul_right B).tsum_sub (hs1.add hs2), hs1.tsum_add hs2,
        tsum_mul_right, tsum_geomBiased half_pos_s3 half_lt_one_s3, one_mul,
        tsum_eq_sum (s := Finset.range K) (fun a ha => ite_eq_right (by simpa [Finset.mem_range] using ha)),
        tsum_eq_sum (s := {K}) (fun a ha => ite_eq_right (by simpa using ha))]
      have hrange : ∑ a ∈ Finset.range K, (if a < K then geomBiased (1 / 2) a * ((1 / 2 : ℝ) * ηQ 3 (1 / 2) * B) else 0) =
          (1 - (1 - 1 / 2 : ℝ) ^ K) * ((1 / 2 : ℝ) * ηQ 3 (1 / 2) * B) := by
        have hcongr : ∑ a ∈ Finset.range K, (if a < K then geomBiased (1 / 2) a * ((1 / 2 : ℝ) * ηQ 3 (1 / 2) * B) else 0) =
            (∑ a ∈ Finset.range K, geomBiased (1 / 2) a) * ((1 / 2 : ℝ) * ηQ 3 (1 / 2) * B) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a ha => by rw [ite_eq_left (Finset.mem_range.mp ha)]
        rw [hcongr]
        have hgeom : ∑ a ∈ Finset.range K, geomBiased (1 / 2) a = 1 - (1 - 1 / 2 : ℝ) ^ K := by
          have hpull : ∑ a ∈ Finset.range K, geomBiased (1 / 2) a = (1 / 2 : ℝ) * ∑ a ∈ Finset.range K, (1 - 1 / 2 : ℝ) ^ a := by
            rw [Finset.mul_sum]; rfl
          rw [hpull, geom_sum_eq (by norm_num : (1 - 1 / 2 : ℝ) ≠ 1)]; ring
        rw [hgeom]
      rw [hrange]; simp only [Finset.sum_singleton, ↓reduceIte]; unfold geomBiased; ring
    exact hstep1.trans ((Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (hbranch a)
      (geomBiased_nonneg half_pos_s3 half_lt_one_s3 a)) hsumm_lhs hsumm_rhs).trans hsum_g.le)

private lemma G_k_step_le {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} (hG : IsSyr3FK G) :
    ∀ k : ℕ, ∀ n : ℕ, k ≤ n → ∀ ξ : ZMod (3 ^ n),
      G n ξ ≤ ∑' u : Fin k → ℕ, wordWeightB (1 / 2) u *
        G (n - k) (shiftFreqQ 3 (n - k) (by omega) ξ (wordSumN u)) := by
  intro k
  induction k with
  | zero =>
    intro n _ ξ
    rw [tsum_fintype]; simp only [Finset.univ_unique, Finset.sum_singleton, wordWeightB, wordSumN,
      Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, one_mul]
    rw [G_shiftFreqQ_congr (G := G) (by omega : n - 0 = n) _ le_rfl ξ 0 0 rfl, shiftFreqQ_zero]
  | succ k ih =>
    intro n hkn ξ
    obtain ⟨n₁, rfl⟩ : ∃ n₁, n = n₁ + 1 := ⟨n - 1, by omega⟩
    have h1 := hG.step1 n₁ ξ
    let e := Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)
    have hsumm_u : Summable (fun u : Fin (k + 1) → ℕ => wordWeightB (1 / 2) u *
        G (n₁ + 1 - (k + 1)) (shiftFreqQ 3 (n₁ + 1 - (k + 1)) (by omega) ξ (wordSumN u))) :=
      Summable.of_nonneg_of_le
        (fun u => mul_nonneg (wordWeightB_nonneg half_pos_s3 half_lt_one_s3 u) (hG.nonneg _ _))
        (fun u => mul_le_of_le_one_right (wordWeightB_nonneg half_pos_s3 half_lt_one_s3 u) (hG.le_one _ _))
        (summable_wordWeightB half_pos_s3 half_lt_one_s3 (k + 1))
    have hsumm_e : Summable (fun c : ℕ × (Fin k → ℕ) => wordWeightB (1 / 2) (e c) *
        G (n₁ + 1 - (k + 1)) (shiftFreqQ 3 (n₁ + 1 - (k + 1)) (by omega) ξ (wordSumN (e c)))) :=
      (e.summable_iff (f := fun u : Fin (k + 1) → ℕ => wordWeightB (1 / 2) u *
        G (n₁ + 1 - (k + 1)) (shiftFreqQ 3 (n₁ + 1 - (k + 1)) (by omega) ξ (wordSumN u)))).mpr hsumm_u
    rw [← e.tsum_eq, hsumm_e.tsum_prod]
    refine h1.trans (Summable.tsum_le_tsum (fun a => ?_)
      (Summable.of_nonneg_of_le
        (fun a => mul_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 a) (hG.nonneg _ _))
        (fun a => mul_le_of_le_one_right (geomBiased_nonneg half_pos_s3 half_lt_one_s3 a) (hG.le_one _ _))
        (summable_geomBiased half_pos_s3 half_lt_one_s3))
      (Summable.of_nonneg_of_le
        (fun a => tsum_nonneg fun w => mul_nonneg (wordWeightB_nonneg half_pos_s3 half_lt_one_s3 _) (hG.nonneg _ _))
        (fun a => by
          calc ∑' w : Fin k → ℕ, wordWeightB (1 / 2) (e (a, w)) * _
              ≤ ∑' w : Fin k → ℕ, geomBiased (1 / 2) a * wordWeightB (1 / 2) w :=
                Summable.tsum_le_tsum (fun w => by
                  rw [show wordWeightB (1 / 2) (e (a, w)) = geomBiased (1 / 2) a * wordWeightB (1 / 2) w from wordWeightB_cons _ a w]
                  exact mul_le_of_le_one_right (mul_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 a)
                    (wordWeightB_nonneg half_pos_s3 half_lt_one_s3 w)) (hG.le_one _ _))
                  (hsumm_e.prod_factor a) ((summable_wordWeightB half_pos_s3 half_lt_one_s3 k).mul_left _)
            _ = geomBiased (1 / 2) a := by rw [tsum_mul_left, tsum_wordWeightB half_pos_s3 half_lt_one_s3 k, mul_one])
        (summable_geomBiased half_pos_s3 half_lt_one_s3)))
    have hih := ih n₁ (by omega) (shiftFreqQ 3 n₁ (Nat.le_succ n₁) ξ (a + 1))
    calc geomBiased (1 / 2) a * G n₁ (shiftFreqQ 3 n₁ (Nat.le_succ n₁) ξ (a + 1))
        ≤ geomBiased (1 / 2) a * ∑' w : Fin k → ℕ, wordWeightB (1 / 2) w *
            G (n₁ - k) (shiftFreqQ 3 (n₁ - k) (by omega) (shiftFreqQ 3 n₁ (Nat.le_succ n₁) ξ (a + 1)) (wordSumN w)) :=
          mul_le_mul_of_nonneg_left hih (geomBiased_nonneg half_pos_s3 half_lt_one_s3 a)
      _ = ∑' w : Fin k → ℕ, wordWeightB (1 / 2) (e (a, w)) *
            G (n₁ + 1 - (k + 1)) (shiftFreqQ 3 (n₁ + 1 - (k + 1)) (by omega) ξ (wordSumN (e (a, w)))) := by
          rw [← tsum_mul_left]; refine tsum_congr fun w => ?_
          change geomBiased (1 / 2) a * (wordWeightB (1 / 2) w * _) =
            wordWeightB (1 / 2) (Fin.cons a w) * G (n₁ + 1 - (k + 1)) (shiftFreqQ 3 (n₁ + 1 - (k + 1)) (by omega) ξ (wordSumN (Fin.cons a w)))
          rw [wordWeightB_cons, wordSumN_cons, shiftFreqQ_comp odd_three, mul_assoc]
          congr 2; exact G_shiftFreqQ_congr (by omega) _ _ ξ _ _ (by omega)

private lemma G_four_step_le {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} (hG : IsSyr3FK G)
    {n : ℕ} (hn : 4 ≤ n) (ξ : ZMod (3 ^ n)) :
    G n ξ ≤ ∑' u : Fin 4 → ℕ, wordWeightB (1 / 2) u * twoStepWeightQ 3 n ξ (u 0) (u 1) *
      G (n - 4) (shiftFreqQ 3 (n - 4) (by omega) ξ (wordSumN u)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h2 := hG.step2 m (by omega) ξ
  let e : (ℕ × ℕ) × (Fin 2 → ℕ) ≃ (Fin 4 → ℕ) :=
    { toFun := fun ⟨⟨a, b⟩, w⟩ => Fin.cons a (Fin.cons b w)
      invFun := fun u => ((u 0, u 1), fun i => u i.succ.succ)
      left_inv := fun ⟨⟨a, b⟩, w⟩ => Prod.ext (Prod.ext rfl rfl) (funext fun i => by fin_cases i <;> rfl)
      right_inv := fun u => by ext i; fin_cases i <;> rfl }
  have hsumm_u : Summable (fun u : Fin 4 → ℕ => wordWeightB (1 / 2) u * twoStepWeightQ 3 (m + 2) ξ (u 0) (u 1) *
      G (m + 2 - 4) (shiftFreqQ 3 (m + 2 - 4) (by omega) ξ (wordSumN u))) :=
    Summable.of_nonneg_of_le
      (fun u => mul_nonneg (mul_nonneg (wordWeightB_nonneg half_pos_s3 half_lt_one_s3 u)
        (twoStepWeightQ_nonneg (by omega) _ _ _ _)) (hG.nonneg _ _))
      (fun u => by
        have h1 : twoStepWeightQ 3 (m + 2) ξ (u 0) (u 1) *
            G (m + 2 - 4) (shiftFreqQ 3 (m + 2 - 4) (by omega) ξ (wordSumN u)) ≤ 1 :=
          (mul_le_of_le_one_left (hG.nonneg _ _) (twoStepWeightQ_le_one (by omega) _ _ _ _)).trans (hG.le_one _ _)
        calc _ = wordWeightB (1 / 2) u * (twoStepWeightQ 3 (m + 2) ξ (u 0) (u 1) *
              G (m + 2 - 4) (shiftFreqQ 3 (m + 2 - 4) (by omega) ξ (wordSumN u))) := by ring
          _ ≤ wordWeightB (1 / 2) u := mul_le_of_le_one_right (wordWeightB_nonneg half_pos_s3 half_lt_one_s3 u) h1)
      (summable_wordWeightB half_pos_s3 half_lt_one_s3 4)
  have hsumm_e : Summable (fun c : (ℕ × ℕ) × (Fin 2 → ℕ) => wordWeightB (1 / 2) (e c) *
      twoStepWeightQ 3 (m + 2) ξ (e c 0) (e c 1) *
      G (m + 2 - 4) (shiftFreqQ 3 (m + 2 - 4) (by omega) ξ (wordSumN (e c)))) :=
    (e.summable_iff (f := fun u : Fin 4 → ℕ => wordWeightB (1 / 2) u *
      twoStepWeightQ 3 (m + 2) ξ (u 0) (u 1) *
      G (m + 2 - 4) (shiftFreqQ 3 (m + 2 - 4) (by omega) ξ (wordSumN u)))).mpr hsumm_u
  rw [← e.tsum_eq, hsumm_e.tsum_prod]
  have hs := summable_geomBiased half_pos_s3 half_lt_one_s3
  have hs2 := Summable.mul_of_nonneg hs hs (geomBiased_nonneg half_pos_s3 half_lt_one_s3)
    (geomBiased_nonneg half_pos_s3 half_lt_one_s3)
  refine h2.trans (Summable.tsum_le_tsum (fun p => ?_)
    (Summable.of_nonneg_of_le
      (fun p => mul_nonneg (mul_nonneg (mul_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _)
        (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _)) (twoStepWeightQ_nonneg (by omega) _ _ _ _)) (hG.nonneg _ _))
      (fun p => by
        have h1 : twoStepWeightQ 3 (m + 2) ξ p.1 p.2 *
            G m (shiftFreqQ 3 m (by omega) ξ (p.1 + p.2 + 2)) ≤ 1 :=
          (mul_le_of_le_one_left (hG.nonneg _ _) (twoStepWeightQ_le_one (by omega) _ _ _ _)).trans (hG.le_one _ _)
        calc _ = (geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2) *
              (twoStepWeightQ 3 (m + 2) ξ p.1 p.2 * G m (shiftFreqQ 3 m (by omega) ξ (p.1 + p.2 + 2))) := by ring
          _ ≤ geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 :=
              mul_le_of_le_one_right (mul_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _)
                (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _)) h1) hs2)
    (Summable.of_nonneg_of_le
      (fun p => tsum_nonneg fun w => mul_nonneg (mul_nonneg (wordWeightB_nonneg half_pos_s3 half_lt_one_s3 _)
        (twoStepWeightQ_nonneg (by omega) _ _ _ _)) (hG.nonneg _ _))
      (fun p => by
        calc ∑' w : Fin 2 → ℕ, wordWeightB (1 / 2) (e (p, w)) * twoStepWeightQ 3 (m + 2) ξ (e (p, w) 0) (e (p, w) 1) *
              G (m + 2 - 4) (shiftFreqQ 3 (m + 2 - 4) (by omega) ξ (wordSumN (e (p, w))))
            ≤ ∑' w : Fin 2 → ℕ, (geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2) * wordWeightB (1 / 2) w :=
              Summable.tsum_le_tsum (fun w => by
                have hw : wordWeightB (1 / 2) (e (p, w)) =
                    geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 * wordWeightB (1 / 2) w := by
                  change wordWeightB (1 / 2) (Fin.cons p.1 (Fin.cons p.2 w)) = _
                  rw [wordWeightB_cons, wordWeightB_cons, mul_assoc]
                have h1 : twoStepWeightQ 3 (m + 2) ξ (e (p, w) 0) (e (p, w) 1) *
                    G (m + 2 - 4) (shiftFreqQ 3 (m + 2 - 4) (by omega) ξ (wordSumN (e (p, w)))) ≤ 1 :=
                  (mul_le_of_le_one_left (hG.nonneg _ _) (twoStepWeightQ_le_one (by omega) _ _ _ _)).trans (hG.le_one _ _)
                calc _ = wordWeightB (1 / 2) (e (p, w)) * (twoStepWeightQ 3 (m + 2) ξ (e (p, w) 0) (e (p, w) 1) *
                      G (m + 2 - 4) (shiftFreqQ 3 (m + 2 - 4) (by omega) ξ (wordSumN (e (p, w))))) := by ring
                  _ ≤ wordWeightB (1 / 2) (e (p, w)) := mul_le_of_le_one_right (wordWeightB_nonneg half_pos_s3 half_lt_one_s3 _) h1
                  _ = _ := hw)
                (hsumm_e.prod_factor p) ((summable_wordWeightB half_pos_s3 half_lt_one_s3 2).mul_left _)
          _ = geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 := by
              rw [tsum_mul_left, tsum_wordWeightB half_pos_s3 half_lt_one_s3 2, mul_one]) hs2))
  have hk := G_k_step_le hG 2 m (by omega) (shiftFreqQ 3 m (by omega) ξ (p.1 + p.2 + 2))
  calc geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 * twoStepWeightQ 3 (m + 2) ξ p.1 p.2 *
        G m (shiftFreqQ 3 m (by omega) ξ (p.1 + p.2 + 2))
      ≤ (geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 * twoStepWeightQ 3 (m + 2) ξ p.1 p.2) *
        ∑' w : Fin 2 → ℕ, wordWeightB (1 / 2) w *
          G (m - 2) (shiftFreqQ 3 (m - 2) (by omega) (shiftFreqQ 3 m (by omega) ξ (p.1 + p.2 + 2)) (wordSumN w)) :=
        mul_le_mul_of_nonneg_left hk (mul_nonneg (mul_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _)
          (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _)) (twoStepWeightQ_nonneg (by omega) _ _ _ _))
    _ = ∑' w : Fin 2 → ℕ, wordWeightB (1 / 2) (e (p, w)) * twoStepWeightQ 3 (m + 2) ξ (e (p, w) 0) (e (p, w) 1) *
          G (m + 2 - 4) (shiftFreqQ 3 (m + 2 - 4) (by omega) ξ (wordSumN (e (p, w)))) := by
        rw [← tsum_mul_left]; refine tsum_congr fun w => ?_
        have hw : wordWeightB (1 / 2) (e (p, w)) =
            geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 * wordWeightB (1 / 2) w := by
          change wordWeightB (1 / 2) (Fin.cons p.1 (Fin.cons p.2 w)) = _
          rw [wordWeightB_cons, wordWeightB_cons, mul_assoc]
        have hs' : wordSumN (e (p, w)) = (p.1 + p.2 + 2) + wordSumN w := by
          change wordSumN (Fin.cons p.1 (Fin.cons p.2 w)) = _
          rw [wordSumN_cons, wordSumN_cons]; omega
        rw [hw, shiftFreqQ_comp odd_three]
        have he0 : e (p, w) 0 = p.1 := rfl
        have he1 : e (p, w) 1 = p.2 := rfl
        rw [he0, he1, G_shiftFreqQ_congr (G := G) (by omega : m - 2 = m + 2 - 4) (by omega) (by omega) ξ _ _ hs'.symm]; ring

private lemma G_blocks_le {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} (hG : IsSyr3FK G) :
    ∀ L : ℕ, ∀ n m_bot : ℕ, 1 ≤ m_bot → m_bot + 4 * L ≤ n →
      ∀ ξ : ZMod (3 ^ n), ¬ 3 ∣ ξ.val →
      G n ξ ≤ ∑' v : Fin L → (Fin 4 → ℕ),
        blockWeightB (1 / 2) v *
          (∏ i : Fin L, twoStepWeightQ 3 (n - 4 * i.val)
            (shiftFreqQ 3 (n - 4 * i.val) (by omega) ξ (blockPrefixSumN v i)) (v i 0) (v i 1)) *
          M_G G m_bot := by
  intro L
  induction L with
  | zero =>
    intro n m_bot hbot hle ξ hξ
    rw [tsum_fintype]; simp only [Finset.univ_unique, Finset.sum_singleton, blockWeightB,
      Finset.univ_eq_empty, Finset.prod_empty, mul_one, one_mul]
    exact (G_le_M_G (by omega) hξ).trans (M_G_antitone hG (by omega))
  | succ L ih =>
    intro n m_bot hbot hle ξ hξ
    have h4 := G_four_step_le hG (by omega : 4 ≤ n) ξ
    let e := Fin.consEquiv (fun _ : Fin (L + 1) => (Fin 4 → ℕ))
    have hsumm_v : Summable (fun v : Fin (L + 1) → (Fin 4 → ℕ) =>
        blockWeightB (1 / 2) v *
          (∏ i : Fin (L + 1), twoStepWeightQ 3 (n - 4 * i.val)
            (shiftFreqQ 3 (n - 4 * i.val) (by omega) ξ (blockPrefixSumN v i)) (v i 0) (v i 1)) *
          M_G G m_bot) :=
      Summable.of_nonneg_of_le
        (fun v => mul_nonneg (mul_nonneg (blockWeightB_nonneg half_pos_s3 half_lt_one_s3 v)
          (Finset.prod_nonneg fun i _ => twoStepWeightQ_nonneg (by omega) _ _ _ _)) (M_G_nonneg hG m_bot))
        (fun v => mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (blockWeightB_nonneg half_pos_s3 half_lt_one_s3 v)
            (prod_le_one_of_nonneg_s3 _ _ (fun i _ => twoStepWeightQ_nonneg (by omega) _ _ _ _)
              (fun i _ => twoStepWeightQ_le_one (by omega) _ _ _ _))) (M_G_nonneg hG m_bot))
        ((summable_blockWeightB half_pos_s3 half_lt_one_s3 (L + 1)).mul_right _)
    have hsumm_e : Summable (fun c : (Fin 4 → ℕ) × (Fin L → (Fin 4 → ℕ)) =>
        blockWeightB (1 / 2) (e c) *
          (∏ i : Fin (L + 1), twoStepWeightQ 3 (n - 4 * i.val)
            (shiftFreqQ 3 (n - 4 * i.val) (by omega) ξ (blockPrefixSumN (e c) i)) (e c i 0) (e c i 1)) *
          M_G G m_bot) :=
      (e.summable_iff (f := fun v : Fin (L + 1) → (Fin 4 → ℕ) =>
        blockWeightB (1 / 2) v *
          (∏ i : Fin (L + 1), twoStepWeightQ 3 (n - 4 * i.val)
            (shiftFreqQ 3 (n - 4 * i.val) (by omega) ξ (blockPrefixSumN v i)) (v i 0) (v i 1)) *
          M_G G m_bot)).mpr hsumm_v
    rw [← e.tsum_eq, hsumm_e.tsum_prod]
    have hstep_u : ∀ u : Fin 4 → ℕ,
        wordWeightB (1 / 2) u * twoStepWeightQ 3 n ξ (u 0) (u 1) *
          G (n - 4) (shiftFreqQ 3 (n - 4) (by omega) ξ (wordSumN u)) ≤
        ∑' v : Fin L → (Fin 4 → ℕ),
          blockWeightB (1 / 2) (e (u, v)) *
            (∏ i : Fin (L + 1), twoStepWeightQ 3 (n - 4 * i.val)
              (shiftFreqQ 3 (n - 4 * i.val) (by omega) ξ (blockPrefixSumN (e (u, v)) i))
              (e (u, v) i 0) (e (u, v) i 1)) * M_G G m_bot := by
      intro u
      have hih := ih (n - 4) m_bot hbot (by omega) (shiftFreqQ 3 (n - 4) (by omega) ξ (wordSumN u))
        (shiftFreqQ_not_dvd_q odd_three (by omega) (by omega) hξ _)
      calc wordWeightB (1 / 2) u * twoStepWeightQ 3 n ξ (u 0) (u 1) *
            G (n - 4) (shiftFreqQ 3 (n - 4) (by omega) ξ (wordSumN u))
          ≤ wordWeightB (1 / 2) u * twoStepWeightQ 3 n ξ (u 0) (u 1) * _ :=
            mul_le_mul_of_nonneg_left hih (mul_nonneg (wordWeightB_nonneg half_pos_s3 half_lt_one_s3 u)
              (twoStepWeightQ_nonneg (by omega) _ _ _ _))
        _ = ∑' v : Fin L → (Fin 4 → ℕ), _ := by
            rw [← tsum_mul_left]; refine tsum_congr fun v => ?_
            let wv : Fin (L + 1) → (Fin 4 → ℕ) := Fin.cons (α := fun _ => Fin 4 → ℕ) u v
            change (wordWeightB (1 / 2) u * twoStepWeightQ 3 n ξ (u 0) (u 1)) * _ =
              blockWeightB (1 / 2) wv *
                (∏ i : Fin (L + 1), twoStepWeightQ 3 (n - 4 * i.val)
                  (shiftFreqQ 3 (n - 4 * i.val) (by omega) ξ (blockPrefixSumN wv i))
                  (wv i 0) (wv i 1)) * M_G G m_bot
            rw [show blockWeightB (1 / 2) wv = wordWeightB (1 / 2) u * blockWeightB (1 / 2) v from blockWeightB_cons _ u v,
              Fin.prod_univ_succ]
            simp only [wv, Fin.val_zero, blockPrefixSumN_cons_zero, Fin.cons_zero, Fin.cons_succ]
            have h0 : twoStepWeightQ 3 (n - 4 * 0) (shiftFreqQ 3 (n - 4 * 0) (by omega) ξ 0) (u 0) (u 1) =
                twoStepWeightQ 3 n ξ (u 0) (u 1) := by
              have hcongr0 : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h₁ : k₁ ≤ n) (h₂ : k₂ ≤ n),
                  twoStepWeightQ 3 k₁ (shiftFreqQ 3 k₁ h₁ ξ 0) (u 0) (u 1) =
                  twoStepWeightQ 3 k₂ (shiftFreqQ 3 k₂ h₂ ξ 0) (u 0) (u 1) := by
                intro k₁ k₂ hk _ _; subst hk; rfl
              rw [hcongr0 (by omega : n - 4 * 0 = n) (by omega) le_rfl, shiftFreqQ_zero]
            have hprod_eq : ∏ i : Fin L, twoStepWeightQ 3 (n - 4 - 4 * i.val)
                  (shiftFreqQ 3 (n - 4 - 4 * i.val) (by omega)
                    (shiftFreqQ 3 (n - 4) (by omega) ξ (wordSumN u)) (blockPrefixSumN v i)) (v i 0) (v i 1) =
                ∏ i : Fin L, twoStepWeightQ 3 (n - 4 * i.succ.val)
                  (shiftFreqQ 3 (n - 4 * i.succ.val) (by omega) ξ
                    (blockPrefixSumN (Fin.cons (α := fun _ => Fin 4 → ℕ) u v) i.succ)) (v i 0) (v i 1) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [shiftFreqQ_comp odd_three, blockPrefixSumN_cons_succ]
              have hsub : n - 4 - 4 * i.val = n - 4 * i.succ.val := by simp [Fin.val_succ]; omega
              have hcongr : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h₁ : k₁ ≤ n) (h₂ : k₂ ≤ n) (e : ℕ) (a b : ℕ),
                  twoStepWeightQ 3 k₁ (shiftFreqQ 3 k₁ h₁ ξ e) a b =
                  twoStepWeightQ 3 k₂ (shiftFreqQ 3 k₂ h₂ ξ e) a b := by
                intro k₁ k₂ hk _ _ _ _ _; subst hk; rfl
              exact hcongr hsub (by omega) (by omega) _ _ _
            rw [h0, hprod_eq]; ring
    exact h4.trans (Summable.tsum_le_tsum hstep_u
      (Summable.of_nonneg_of_le
        (fun u => mul_nonneg (mul_nonneg (wordWeightB_nonneg half_pos_s3 half_lt_one_s3 u)
          (twoStepWeightQ_nonneg (by omega) _ _ _ _)) (hG.nonneg _ _))
        (fun u => by
          have h1 : twoStepWeightQ 3 n ξ (u 0) (u 1) *
              G (n - 4) (shiftFreqQ 3 (n - 4) (by omega) ξ (wordSumN u)) ≤ 1 :=
            (mul_le_of_le_one_left (hG.nonneg _ _) (twoStepWeightQ_le_one (by omega) _ _ _ _)).trans (hG.le_one _ _)
          calc _ = wordWeightB (1 / 2) u * (twoStepWeightQ 3 n ξ (u 0) (u 1) *
                G (n - 4) (shiftFreqQ 3 (n - 4) (by omega) ξ (wordSumN u))) := by ring
            _ ≤ wordWeightB (1 / 2) u := mul_le_of_le_one_right (wordWeightB_nonneg half_pos_s3 half_lt_one_s3 u) h1)
        (summable_wordWeightB half_pos_s3 half_lt_one_s3 4))
      (Summable.of_nonneg_of_le
        (fun u => tsum_nonneg fun v => mul_nonneg (mul_nonneg (blockWeightB_nonneg half_pos_s3 half_lt_one_s3 _)
          (Finset.prod_nonneg fun i _ => twoStepWeightQ_nonneg (by omega) _ _ _ _)) (M_G_nonneg hG m_bot))
        (fun u => by
          calc ∑' v : Fin L → (Fin 4 → ℕ), blockWeightB (1 / 2) (e (u, v)) * _ * M_G G m_bot
              ≤ ∑' v : Fin L → (Fin 4 → ℕ), (wordWeightB (1 / 2) u * M_G G m_bot) * blockWeightB (1 / 2) v :=
                Summable.tsum_le_tsum (fun v => by
                  have hw : blockWeightB (1 / 2) (e (u, v)) = wordWeightB (1 / 2) u * blockWeightB (1 / 2) v := blockWeightB_cons _ u v
                  have hp : (∏ i : Fin (L + 1), twoStepWeightQ 3 (n - 4 * i.val)
                      (shiftFreqQ 3 (n - 4 * i.val) (by omega) ξ (blockPrefixSumN (e (u, v)) i))
                      (e (u, v) i 0) (e (u, v) i 1)) ≤ 1 :=
                    prod_le_one_of_nonneg_s3 Finset.univ
                      (fun i : Fin (L + 1) => twoStepWeightQ 3 (n - 4 * i.val)
                        (shiftFreqQ 3 (n - 4 * i.val) (by omega) ξ (blockPrefixSumN (e (u, v)) i))
                        (e (u, v) i 0) (e (u, v) i 1))
                      (fun i _ => twoStepWeightQ_nonneg (by omega) _ _ _ _)
                      (fun i _ => twoStepWeightQ_le_one (by omega) _ _ _ _)
                  calc blockWeightB (1 / 2) (e (u, v)) * _ * M_G G m_bot
                      ≤ blockWeightB (1 / 2) (e (u, v)) * M_G G m_bot :=
                        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (blockWeightB_nonneg half_pos_s3 half_lt_one_s3 _) hp)
                          (M_G_nonneg hG m_bot)
                    _ = (wordWeightB (1 / 2) u * M_G G m_bot) * blockWeightB (1 / 2) v := by rw [hw]; ring)
                  (hsumm_e.prod_factor u) ((summable_blockWeightB half_pos_s3 half_lt_one_s3 L).mul_left _)
            _ = wordWeightB (1 / 2) u * M_G G m_bot := by rw [tsum_mul_left, tsum_blockWeightB half_pos_s3 half_lt_one_s3, mul_one])
        ((summable_wordWeightB half_pos_s3 half_lt_one_s3 4).mul_right (M_G G m_bot))))

set_option maxHeartbeats 2000000 in
/-- Uniform single-block contraction for EVERY abstract `IsSyr3FK` family `G` (constants
    `D, B_min, C₁, c_star` are 100% independent of `G`!). -/
private theorem G_block_contraction :
    ∃ (D B_min : ℕ) (C₁ c_star : ℝ), 10 ≤ D ∧ 0 < C₁ ∧ 0 < c_star ∧
      ∀ (G : (m : ℕ) → ZMod (3 ^ m) → ℝ), IsSyr3FK G →
        ∀ m : ℕ, B_min ≤ Nat.log 2 m →
          M_G G m ≤ C₁ * Real.exp (-c_star * Real.log (m : ℝ)) * M_G G (m / D) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogq : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hqpos : (0 : ℝ) < (3 : ℝ) := by norm_num
  have hv0 : 3 ≤ v0 3 := v0_ge_three odd_three (by omega)
  have hη0 := ηQ_pos (by omega : 3 ≤ 3) half_pos_s3 half_lt_one_s3
  have hηhalf := ηQ_lt_half (by omega : 3 ≤ 3) half_pos_s3 half_lt_one_s3
  set W0 : ℕ := 2 * (v0 3 + 4)
  set β : ℝ := ((1 / 2 : ℝ) + Real.log 2 / Real.log (3 : ℝ)) / 2
  have hρ_lt_log : (1 / 2 : ℝ) < Real.log 2 / Real.log (3 : ℝ) := (lt_div_iff₀ hlogq).mpr half_sup_three
  have hρβ : (1 / 2 : ℝ) < β := by dsimp only [β]; linarith
  have hβ_lt_log : β < Real.log 2 / Real.log (3 : ℝ) := by dsimp only [β]; linarith
  have hlog2_lt_logq : Real.log 2 < Real.log (3 : ℝ) := Real.log_lt_log (by norm_num) (by norm_num)
  have hβ1 : β < 1 := by have : Real.log 2 / Real.log (3 : ℝ) < 1 := (div_lt_one hlogq).mpr hlog2_lt_logq; linarith
  set α_gap : ℝ := Real.log 2 - β * Real.log (3 : ℝ)
  have hα_pos : 0 < α_gap := by dsimp only [α_gap]; have := (lt_div_iff₀ hlogq).mp hβ_lt_log; linarith
  obtain ⟨r_tail, hr_tail0, hr_tail1, htail_bound⟩ := biased_binom_upper_tail half_pos_s3 hρβ hβ1
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt (4 * Real.log 2 / α_gap)
  set D : ℕ := max 10 D₀
  have hD10 : 10 ≤ D := le_max_left _ _
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD_gap : (4 : ℝ) / (D : ℝ) ≤ α_gap / Real.log 2 := by
    have hDgt : 4 * Real.log 2 / α_gap < (D : ℝ) := lt_of_lt_of_le hD₀ (by exact_mod_cast le_max_right 10 D₀)
    rw [div_le_div_iff₀ hDpos hlog2]; have := (div_lt_iff₀ hα_pos).mp hDgt; linarith
  have hbase_t : 0 < (2 - (1 / 2 : ℝ)) / 2 ∧ (2 - (1 / 2 : ℝ)) / 2 < 1 := by norm_num
  obtain ⟨B₀, hB₀⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hbase_t.2
  set B_sum : ℕ := max 4 B₀
  have hBsum4 : 4 ≤ B_sum := le_max_left _ _
  have hBsum_pow : ((2 - (1 / 2 : ℝ)) / 2) ^ B_sum * 2 ≤ 1 / 2 := by
    have h1 : ((2 - (1 / 2 : ℝ)) / 2) ^ B_sum ≤ ((2 - (1 / 2 : ℝ)) / 2) ^ B₀ :=
      pow_le_pow_of_le_one hbase_t.1.le hbase_t.2.le (le_max_right 4 B₀)
    linarith
  set C_L : ℕ := 16 * B_sum + 10
  have hCL_pos : 1 ≤ C_L := by dsimp only [C_L]; omega
  set q_act : ℝ := 1 - 3 / 4 * ηQ 3 (1 / 2)
  set r_sub1 : ℝ := 1 - (1 / 2 : ℝ) * ηQ 3 (1 / 2)
  set r_base : ℝ := max (max r_sub1 q_act) (1 / 2)
  have hr_base_ge_half : (1 / 2 : ℝ) ≤ r_base := le_max_right _ _
  have hr_base_pos : 0 < r_base := by linarith
  have hr_base_lt1 : r_base < 1 := by
    dsimp only [r_base, r_sub1, q_act]; rw [max_lt_iff, max_lt_iff]
    exact ⟨⟨by nlinarith, by linarith⟩, by norm_num⟩
  have hqact_le : q_act ≤ r_base := (le_max_right _ _).trans (le_max_left _ _)
  have hrsub1_le : r_sub1 ≤ r_base := (le_max_left _ _).trans (le_max_left _ _)
  have h1subη_le : 1 - ηQ 3 (1 / 2) ≤ r_base := (by dsimp only [r_sub1]; linarith : 1 - ηQ 3 (1 / 2) ≤ r_sub1).trans hrsub1_le
  obtain ⟨N_tail, hN_tail⟩ := exists_pow_lt_of_lt_one hr_base_pos hr_tail1
  obtain ⟨N_err1, hN_err1⟩ := exists_nat_gt ((5 * Real.log (3 : ℝ) + Real.log 4) / α_gap)
  obtain ⟨N_err2, hN_err2⟩ := exists_nat_gt (1 / (8 * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
  set L_min : ℕ := max (max 20 (1 + W0)) (max (2 * N_tail + 2) (max (2 * N_err1 + 2) (2 * N_err2 + 2)))
  have hLmin_20 : 20 ≤ L_min := (le_max_left _ _).trans (le_max_left _ _)
  have hLmin_W0 : 1 + W0 ≤ L_min := (le_max_right _ _).trans (le_max_left _ _)
  set c_star : ℝ := -Real.log r_base / ((5 * (C_L : ℝ)) * Real.log 2)
  have hlogr_neg : Real.log r_base < 0 := Real.log_neg hr_base_pos hr_base_lt1
  have hc_pos : 0 < c_star := div_pos (by linarith) (by positivity)
  set C₁ : ℝ := 5 * r_base⁻¹ ^ 2
  have hC₁_pos : 0 < C₁ := by positivity
  set B_min : ℕ := max 1000 (max (4 * C_L * L_min + 20) (8 * (D + W0 + 3 + 100)))
  refine ⟨D, B_min, C₁, c_star, hD10, hC₁_pos, hc_pos, fun G hG m hm => ?_⟩
  -- Subcase 2 contraction specialized to `G`
  have hsubcase2 : ∀ {m' : ℕ},
      (2 * D ≤ m) → (m - m / (2 * D) ≤ m') → (m' ≤ m) →
      ∀ {ξ : ZMod (3 ^ m')}, ¬ 3 ∣ ξ.val →
      ∀ {u : ℤ}, u ≠ 0 → 4 * 3 * u.natAbs < 3 ^ m' → (u : ZMod (3 ^ m')) = yFreqQ 3 m' ξ →
      ∀ {K : ℕ}, u.natAbs.factorization 2 = K →
      (L_min ≤ Nat.log 2 K / C_L) →
      (1 + W0 + 4 * (Nat.log 2 K / C_L) ≤ m / D) →
      G m' ξ ≤ 4 * r_base ^ (Nat.log 2 K / C_L) * M_G G (m / D) := by
    intro m' hm_2D hm'_lo hm'_hi ξ hξ u hu0 hu4q huy K huK hL_ge hL_small
    set m_bot : ℕ := m / D
    have hbot1 : 1 ≤ m_bot := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    set L : ℕ := Nat.log 2 K / C_L
    have hL_ge20 : 20 ≤ L := hLmin_20.trans hL_ge
    have hL_W0 : 1 + W0 ≤ L := hLmin_W0.trans hL_ge
    have hK_pos : 0 < K := by
      by_contra h0; have : K = 0 := by omega
      subst this; simp [L] at hL_ge20
    have h2powL_le_K : 2 ^ (C_L * L) ≤ K :=
      (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le (Nat.log 2 K) C_L)).trans (Nat.pow_log_le_self 2 (by omega))
    have h2L_le_K : 2 ^ L ≤ K := (Nat.pow_le_pow_right (by decide) (by nlinarith : L ≤ C_L * L)).trans h2powL_le_K
    have hpow2_dvd : 2 ^ K ∣ u.natAbs := by rw [← huK]; exact Nat.ordProj_dvd u.natAbs 2
    obtain ⟨w, hw⟩ := Int.natCast_dvd.mpr hpow2_dvd
    have hmul_abs : u.natAbs = 2 ^ K * w.natAbs := by
      have := congrArg Int.natAbs hw; simpa [Int.natAbs_mul] using this
    have hw_odd : w.natAbs % 2 = 1 := by
      have hne : u.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hu0
      have hnot2 : ¬ 2 ∣ w.natAbs := by
        intro h2w
        have h2K1 : 2 ^ (K + 1) ∣ u.natAbs := by
          obtain ⟨t, ht⟩ := h2w; refine ⟨t, ?_⟩; rw [hmul_abs, ht, pow_succ]; ring
        have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp h2K1; omega
      omega
    have h2K_lt_qm' : 2 ^ K < 3 ^ m' := by
      have hw_pos : 1 ≤ w.natAbs := by omega
      have h2le : 2 ^ K ≤ u.natAbs := by rw [hmul_abs]; exact Nat.le_mul_of_pos_right _ hw_pos
      omega
    have hK_log_lt : (K : ℝ) * Real.log 2 < (m' : ℝ) * Real.log (3 : ℝ) := by
      have h1 : ((2 : ℝ) ^ K) < ((3 : ℝ) ^ m') := by exact_mod_cast h2K_lt_qm'
      have h2 := Real.log_lt_log (by positivity) h1
      rwa [Real.log_pow, Real.log_pow] at h2
    have hm_bot_lt : m_bot + 1 ≤ m' := by
      have hdiv1 : m / (2 * D) ≤ m / D := Nat.div_le_div_left (by omega) (by omega)
      have hdiv2 : 10 * (m / D) ≤ m :=
        (Nat.mul_le_mul_right _ hD10).trans (by rw [mul_comm]; exact Nat.div_mul_le_self m D)
      have h2m : 2 ≤ m / D := by
        have h1 := Nat.div_le_div_right (c := D) hm_2D
        rw [Nat.mul_div_cancel _ (by omega)] at h1; exact h1
      dsimp only [m_bot]; omega
    have hcoin := G_coin_flip_crossing_binomial hG hbot1 hm_bot_lt hξ K
    let Sgood := (Finset.range (K + 1)).filter (fun j : ℕ => (j : ℝ) ≤ β * (K : ℝ))
    let Sbad := (Finset.range (K + 1)).filter (fun j : ℕ => β * (K : ℝ) < (j : ℝ))
    have hsplit_j : ∑ j ∈ Finset.range (K + 1),
          (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) * G_stop G m' m_bot j K ξ =
        (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) * G_stop G m' m_bot j K ξ) +
        (∑ j ∈ Sbad, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) * G_stop G m' m_bot j K ξ) := by
      have hdisj : Disjoint Sgood Sbad := by rw [Finset.disjoint_filter]; intro _ _ h1 h2; linarith
      have hunion : Sgood ∪ Sbad = Finset.range (K + 1) := by
        ext j; simp only [Sgood, Sbad, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases le_or_gt (j : ℝ) (β * (K : ℝ)) with hle | hgt
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, hgt⟩
      rw [← Finset.sum_union hdisj, hunion]
    have hbad_j : ∑ j ∈ Sbad, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) *
          G_stop G m' m_bot j K ξ ≤ r_tail ^ K * M_G G m_bot := by
      calc _ ≤ ∑ j ∈ Sbad, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) * M_G G m_bot :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (G_stop_le_M_G hG hbot1 j K hξ) (by positivity)
        _ = (∑ j ∈ Sbad, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j)) * M_G G m_bot :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ r_tail ^ K * M_G G m_bot := mul_le_mul_of_nonneg_right (htail_bound K) (M_G_nonneg hG m_bot)
    set n_post : ℕ := 1 + W0 + 4 * L
    set E_cap : ℕ := B_sum * n_post
    set M : ℕ := 2 ^ (E_cap - v0 3 + 1)
    have : NeZero M := ⟨by dsimp only [M]; positivity⟩
    have hEcap_ge : v0 3 + 6 ≤ E_cap := by dsimp only [E_cap, n_post, W0]; nlinarith
    have hM_ge2 : 2 ≤ M := (by norm_num : 2 = 2 ^ 1).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hj_depth : ∀ j ∈ Sgood, m_bot + n_post ≤ m' - j := by
      intro j hj
      have hjβ : (j : ℝ) ≤ β * (K : ℝ) := (Finset.mem_filter.mp hj).2
      have hj_real : (j : ℝ) ≤ (1 - 4 / (D : ℝ)) * (m' : ℝ) := by
        have h1 : β * (K : ℝ) * Real.log 2 ≤ β * ((m' : ℝ) * Real.log (3 : ℝ)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hK_log_lt.le (by linarith)
        have h2 : (j : ℝ) * Real.log 2 ≤ (β * Real.log (3 : ℝ)) * (m' : ℝ) := by
          calc (j : ℝ) * Real.log 2 ≤ (β * (K : ℝ)) * Real.log 2 := mul_le_mul_of_nonneg_right hjβ hlog2.le
            _ ≤ β * ((m' : ℝ) * Real.log (3 : ℝ)) := h1
            _ = (β * Real.log (3 : ℝ)) * (m' : ℝ) := by ring
        have h3 : β * Real.log (3 : ℝ) ≤ (1 - 4 / (D : ℝ)) * Real.log 2 := by
          have := (div_le_div_iff₀ hDpos hlog2).mp hD_gap
          have h4le : 4 * Real.log 2 / (D : ℝ) ≤ α_gap := (div_le_iff₀ hDpos).mpr (by linarith)
          have h4D : (4 / (D : ℝ)) * Real.log 2 = 4 * Real.log 2 / (D : ℝ) := by ring
          dsimp only [α_gap] at h4le; linarith
        exact le_of_mul_le_mul_right (h2.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) m'])) hlog2
      have hm'_real : ((m : ℝ) - (m : ℝ) / (2 * (D : ℝ))) ≤ (m' : ℝ) := by
        have hdiv : ((m / (2 * D) : ℕ) : ℝ) ≤ (m : ℝ) / (2 * (D : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self m (2 * D)
        have hr : (m : ℝ) ≤ (m' : ℝ) + ((m / (2 * D) : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m' + m / (2 * D))
        linarith
      have hdiff_real : (2 : ℝ) * (m : ℝ) / (D : ℝ) ≤ (m' : ℝ) - (j : ℝ) := by
        have h1 : (4 / (D : ℝ)) * (m' : ℝ) ≤ (m' : ℝ) - (j : ℝ) := by linarith
        have h2 : (4 / (D : ℝ)) * ((m : ℝ) - (m : ℝ) / (2 * (D : ℝ))) ≤ (4 / (D : ℝ)) * (m' : ℝ) :=
          mul_le_mul_of_nonneg_left hm'_real (by positivity)
        have h3 : (2 : ℝ) * (m : ℝ) / (D : ℝ) ≤ (4 / (D : ℝ)) * ((m : ℝ) - (m : ℝ) / (2 * (D : ℝ))) := by
          have hDge10 : (10 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD10
          have heq : (4 / (D : ℝ)) * ((m : ℝ) - (m : ℝ) / (2 * (D : ℝ))) - 2 * (m : ℝ) / (D : ℝ) =
              2 * (m : ℝ) * ((D : ℝ) - 1) / ((D : ℝ) ^ 2) := by field_simp [hDpos.ne']; ring
          have hpos_num : 0 ≤ 2 * (m : ℝ) * ((D : ℝ) - 1) / ((D : ℝ) ^ 2) :=
            div_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)
          linarith
        linarith
      have hmbot_real : ((m_bot : ℕ) : ℝ) ≤ (m : ℝ) / (D : ℝ) := by
        rw [le_div_iff₀ hDpos]; exact_mod_cast Nat.div_mul_le_self m D
      have hnpost_real : ((n_post : ℕ) : ℝ) ≤ (m : ℝ) / (D : ℝ) :=
        le_trans (by exact_mod_cast hL_small : (n_post : ℝ) ≤ (m_bot : ℝ)) hmbot_real
      have htot_real : ((m_bot + n_post + j : ℕ) : ℝ) ≤ (m' : ℝ) := by
        have h2m : (2 : ℝ) * (m : ℝ) / (D : ℝ) = (m : ℝ) / (D : ℝ) + (m : ℝ) / (D : ℝ) := by ring
        push_cast; linarith only [hdiff_real, h2m, hmbot_real, hnpost_real]
      have htot_nat : m_bot + n_post + j ≤ m' := by exact_mod_cast htot_real
      omega
    set w₀ : ZMod (2 ^ E_cap) := (w : ZMod (2 ^ E_cap)) * invQ 3 odd_three E_cap ^ (m' - 1)
    have hw₀_odd : w₀.val % 2 = 1 := by
      have h2dvd : 2 ∣ 2 ^ E_cap := dvd_pow_self 2 (by omega)
      let f2 : ZMod (2 ^ E_cap) →+* ZMod 2 := ZMod.castHom h2dvd (ZMod 2)
      have hf_inv : f2 (invQ 3 odd_three E_cap) = 1 := by
        have h1 := congrArg f2 (q_mul_invQ odd_three E_cap)
        rw [map_mul, map_natCast, map_one, Nat.cast_ofNat, show (3 : ZMod 2) = 1 by decide, one_mul] at h1; exact h1
      have hf_w : f2 (w : ZMod (2 ^ E_cap)) = 1 := by
        rw [map_intCast]; set v : ℕ := w.natAbs with hv_def
        have hv1 : (v : ZMod 2) = 1 := by
          rw [← Nat.mod_add_div v 2, hw_odd]; push_cast
          rw [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_mul, add_zero]
        have : (w : ZMod 2) = (v : ZMod 2) := by
          rcases le_or_gt 0 w with h | h
          · rw [← Int.natAbs_of_nonneg h, Int.cast_natCast]
          · have hwv : w = -(v : ℤ) := by dsimp only [v]; omega
            rw [hwv, Int.cast_neg, Int.cast_natCast, hv1]; decide
        rw [this, hv1]
      have hf_w0 : f2 w₀ = 1 := by dsimp only [w₀]; rw [map_mul, map_pow, hf_w, hf_inv, one_pow, mul_one]
      have hval2 : (w₀.val : ZMod 2) = 1 := by rwa [← ZMod.natCast_zmod_val w₀, map_natCast] at hf_w0
      have := congrArg ZMod.val hval2; rwa [ZMod.val_natCast] at this
    let PostType := ℕ × (Fin W0 → ℕ) × (Fin L → (Fin 4 → ℕ))
    let postWeight : PostType → ℝ := fun p => geomBiased (1 / 2) p.1 * wordWeightB (1 / 2) p.2.1 * blockWeightB (1 / 2) p.2.2
    let postSum : PostType → ℕ := fun p => (p.1 + 1) + wordSumN p.2.1 + blockSumN p.2.2
    let postBox : Finset PostType :=
      (Finset.range (E_cap + 1)) ×ˢ
      ((sumWordBoxN W0 E_cap) ×ˢ (Fintype.piFinset (fun _ : Fin L => sumWordBoxN 4 E_cap)))
    let goodBox : Finset PostType := postBox.filter (fun p => postSum p ≤ E_cap)
    have hmem_postBox : ∀ p : PostType, postSum p ≤ E_cap → p ∈ postBox := by
      rintro ⟨r, u0, v⟩ hp; dsimp only [postBox, postSum] at hp ⊢
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset]; dsimp only
      refine ⟨by omega, mem_sumWordBoxN_of_le (by omega), fun i => mem_sumWordBoxN_of_le ?_⟩
      have hle : wordSumN (v i) ≤ blockSumN v :=
        Finset.single_le_sum (f := fun t : Fin L => wordSumN (v t)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hpostWeight_nonneg : ∀ p : PostType, 0 ≤ postWeight p := fun p =>
      mul_nonneg (mul_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 p.1)
        (wordWeightB_nonneg half_pos_s3 half_lt_one_s3 p.2.1))
        (blockWeightB_nonneg half_pos_s3 half_lt_one_s3 p.2.2)
    have hsumm_post_mgf : ∀ {t : ℝ}, 0 ≤ t → (1 - (1 / 2 : ℝ)) * t < 1 →
        Summable (fun p : PostType => postWeight p * t ^ postSum p) ∧
        ∑' p : PostType, postWeight p * t ^ postSum p = ((1 / 2 : ℝ) * t / (1 - (1 - 1 / 2 : ℝ) * t)) ^ n_post := by
      intro t ht0 ht
      obtain ⟨h1s, h1v⟩ := summable_geomBiased_mul_pow half_pos_s3 half_lt_one_s3 ht0 ht
      obtain ⟨hWs, hWv⟩ := summable_wordWeightB_mul_pow half_pos_s3 half_lt_one_s3 ht0 ht W0
      obtain ⟨hLs, hLv⟩ := summable_blockWeightB_mul_pow half_pos_s3 half_lt_one_s3 ht0 ht L
      have h23s := summable_prod_mul_s3 (fun u0 : Fin W0 → ℕ => wordWeightB (1 / 2) u0 * t ^ wordSumN u0)
        (fun v : Fin L → (Fin 4 → ℕ) => blockWeightB (1 / 2) v * t ^ blockSumN v) hWs hLs
        (fun u0 => mul_nonneg (wordWeightB_nonneg half_pos_s3 half_lt_one_s3 u0) (pow_nonneg ht0 _))
        (fun v => mul_nonneg (blockWeightB_nonneg half_pos_s3 half_lt_one_s3 v) (pow_nonneg ht0 _))
      have h123s := summable_prod_mul_s3 (fun r : ℕ => geomBiased (1 / 2) r * t ^ (r + 1))
        (fun p : (Fin W0 → ℕ) × (Fin L → (Fin 4 → ℕ)) =>
          (wordWeightB (1 / 2) p.1 * t ^ wordSumN p.1) * (blockWeightB (1 / 2) p.2 * t ^ blockSumN p.2)) h1s h23s
        (fun r => mul_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 r) (pow_nonneg ht0 _))
        (fun p => mul_nonneg (mul_nonneg (wordWeightB_nonneg half_pos_s3 half_lt_one_s3 p.1) (pow_nonneg ht0 _))
          (mul_nonneg (blockWeightB_nonneg half_pos_s3 half_lt_one_s3 p.2) (pow_nonneg ht0 _)))
      have hrew : (fun p : PostType => postWeight p * t ^ postSum p) =
          fun p => (geomBiased (1 / 2) p.1 * t ^ (p.1 + 1)) *
            ((wordWeightB (1 / 2) p.2.1 * t ^ wordSumN p.2.1) * (blockWeightB (1 / 2) p.2.2 * t ^ blockSumN p.2.2)) := by
        ext ⟨r, u0, v⟩; dsimp only [postWeight, postSum]; rw [pow_add, pow_add]; ring
      rw [hrew]; refine ⟨h123s, ?_⟩
      rw [← h1s.tsum_mul_tsum h23s h123s, ← hWs.tsum_mul_tsum hLs h23s, h1v, hWv, hLv, ← pow_add, ← pow_succ']
      congr 1; dsimp only [n_post]; omega
    have hsumm_post : Summable postWeight := by
      simpa using (hsumm_post_mgf (t := 1) (by norm_num) (by norm_num)).1
    have htsum_post : ∑' p : PostType, postWeight p = 1 := by
      have h := (hsumm_post_mgf (t := 1) (by norm_num) (by norm_num)).2
      simp only [one_pow, mul_one] at h; rw [h]; norm_num
    have hpost_tail : (∑' p : PostType, if E_cap < postSum p then postWeight p else 0) ≤ (1 / 2 : ℝ) ^ n_post := by
      set t : ℝ := 4 / 3
      obtain ⟨hts, htv⟩ := hsumm_post_mgf (t := t) (by norm_num) (by norm_num)
      have hbase2 : (1 / 2 : ℝ) * t / (1 - (1 - 1 / 2 : ℝ) * t) = 2 := by dsimp only [t]; norm_num
      rw [hbase2] at htv
      have hmark : ∀ p : PostType, (if E_cap < postSum p then postWeight p else 0) ≤
          ((2 - (1 / 2 : ℝ)) / 2) ^ E_cap * (postWeight p * t ^ postSum p) := by
        intro p; by_cases h : E_cap < postSum p
        · rw [ite_eq_left h]
          have hpow : t ^ E_cap ≤ t ^ postSum p := pow_le_pow_right₀ (by norm_num) h.le
          have hc : ((2 - (1 / 2 : ℝ)) / 2) ^ E_cap * t ^ E_cap = 1 := by
            rw [← mul_pow]; dsimp only [t]; norm_num
          have h1 : 1 ≤ ((2 - (1 / 2 : ℝ)) / 2) ^ E_cap * t ^ postSum p := by
            calc (1 : ℝ) = ((2 - (1 / 2 : ℝ)) / 2) ^ E_cap * t ^ E_cap := hc.symm
              _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
          calc postWeight p = 1 * postWeight p := (one_mul _).symm
            _ ≤ (((2 - (1 / 2 : ℝ)) / 2) ^ E_cap * t ^ postSum p) * postWeight p :=
                mul_le_mul_of_nonneg_right h1 (hpostWeight_nonneg p)
            _ = _ := by ring
        · rw [ite_eq_right h]; exact mul_nonneg (by positivity) (mul_nonneg (hpostWeight_nonneg p) (by positivity))
      have hsumm_ite : Summable (fun p : PostType => if E_cap < postSum p then postWeight p else 0) :=
        Summable.of_nonneg_of_le (fun p => by split_ifs; exact hpostWeight_nonneg p; exact le_rfl)
          (fun p => by split_ifs; exact le_rfl; exact hpostWeight_nonneg p) hsumm_post
      calc (∑' p : PostType, if E_cap < postSum p then postWeight p else 0)
          ≤ ∑' p : PostType, ((2 - (1 / 2 : ℝ)) / 2) ^ E_cap * (postWeight p * t ^ postSum p) :=
            Summable.tsum_le_tsum hmark hsumm_ite (hts.mul_left _)
        _ = ((2 - (1 / 2 : ℝ)) / 2) ^ E_cap * (2 : ℝ) ^ n_post := by rw [tsum_mul_left, htv]
        _ = (((2 - (1 / 2 : ℝ)) / 2) ^ B_sum * 2) ^ n_post := by dsimp only [E_cap]; rw [pow_mul, ← mul_pow]
        _ ≤ (1 / 2 : ℝ) ^ n_post := pow_le_pow_left₀ (by positivity) hBsum_pow n_post
    let blockExp : PostType → Fin L → ℕ := fun p i => (p.1 + 1) + wordSumN p.2.1 + blockPrefixSumN p.2.2 i
    let gPost : PostType → ℕ → ℝ := fun p j =>
      ∏ i : Fin L,
        if isActiveBlockN (p.2.2 i) ∧
          (1 ≤ ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) /
                2 ^ (blockExp p i - 3) ∧
           ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) /
                2 ^ (blockExp p i - 3) ≤ 6)
        then 1 - 4 * δQ 3 else 1
    have hgPost_nonneg : ∀ p j, 0 ≤ gPost p j := fun p j =>
      Finset.prod_nonneg fun i _ => by split_ifs; linarith [four_mul_δQ_lt_one (by omega : 3 ≤ 3)]; norm_num
    have hgPost_le_one : ∀ p j, gPost p j ≤ 1 := fun p j =>
      prod_le_one_of_nonneg_s3 _ _ (fun i _ => by split_ifs; linarith [four_mul_δQ_lt_one (by omega : 3 ≤ 3)]; norm_num)
        (fun i _ => by split_ifs; linarith [δQ_pos (by omega : 3 ≤ 3)]; exact le_rfl)
    have herr_small : ∀ j ∈ Sgood, ∀ p ∈ goodBox, ∀ i : Fin L,
        |(w : ℝ)| / ((2 : ℝ) ^ blockExp p i * (3 : ℝ) ^ (m' - j - 1 - W0 - 4 * i.val)) < 1 / (16 * (3 : ℝ)) := by
      intro j hj p _ i
      have hjβ : (j : ℝ) ≤ β * (K : ℝ) := (Finset.mem_filter.mp hj).2
      have hj_d := hj_depth j hj
      set N := m' - j - 1 - W0 - 4 * i.val
      set E := blockExp p i
      have hm'eq : m' = N + (j + (1 + W0 + 4 * i.val)) := by
        dsimp only [N, n_post] at *; have := i.isLt; omega
      have hw_bound : 4 * (3 : ℝ) * (2 : ℝ) ^ K * |(w : ℝ)| < (3 : ℝ) ^ m' := by
        have hnat : 4 * 3 * 2 ^ K * w.natAbs < 3 ^ m' := by rw [mul_assoc, ← hmul_abs]; exact hu4q
        have hr : ((4 * 3 * 2 ^ K * w.natAbs : ℕ) : ℝ) < ((3 ^ m' : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hr
        have hwabs : ((w.natAbs : ℕ) : ℝ) = |(w : ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        rw [hwabs] at hr; linarith
      have h1_le_2E : (1 : ℝ) ≤ (2 : ℝ) ^ E := one_le_pow₀ (by norm_num)
      have hfrac : |(w : ℝ)| / ((2 : ℝ) ^ E * (3 : ℝ) ^ N) <
          (1 / (4 * (3 : ℝ))) * ((3 : ℝ) ^ (1 + W0 + 4 * i.val) * ((3 : ℝ) ^ j / (2 : ℝ) ^ K)) := by
        have h1 : |(w : ℝ)| < (3 : ℝ) ^ m' / (4 * (3 : ℝ) * (2 : ℝ) ^ K) :=
          (lt_div_iff₀ (by positivity)).mpr (by linarith)
        calc |(w : ℝ)| / ((2 : ℝ) ^ E * (3 : ℝ) ^ N)
            < ((3 : ℝ) ^ m' / (4 * (3 : ℝ) * (2 : ℝ) ^ K)) / ((2 : ℝ) ^ E * (3 : ℝ) ^ N) :=
              div_lt_div_of_pos_right h1 (by positivity)
          _ ≤ ((3 : ℝ) ^ m' / (4 * (3 : ℝ) * (2 : ℝ) ^ K)) / (1 * (3 : ℝ) ^ N) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_right h1_le_2E (by positivity))
          _ = _ := by
              rw [hm'eq, pow_add, pow_add (3 : ℝ) j (1 + W0 + 4 * i.val)]
              have hqN : (3 : ℝ) ^ N ≠ 0 := by positivity
              have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
              field_simp [hqN, h2K]
      have hqj_2K : (3 : ℝ) ^ j / (2 : ℝ) ^ K ≤ Real.exp (-α_gap * (K : ℝ)) := by
        have hlhs : (3 : ℝ) ^ j / (2 : ℝ) ^ K = Real.exp ((j : ℝ) * Real.log (3 : ℝ) - (K : ℝ) * Real.log 2) := by
          rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hqpos, Real.exp_log (by norm_num)]
        rw [hlhs]; refine Real.exp_le_exp.mpr ?_
        have h1 : (j : ℝ) * Real.log (3 : ℝ) ≤ (β * (K : ℝ)) * Real.log (3 : ℝ) :=
          mul_le_mul_of_nonneg_right hjβ hlogq.le
        dsimp only [α_gap]; linarith
      have hprod_lt : (3 : ℝ) ^ (1 + W0 + 4 * i.val) * Real.exp (-α_gap * (K : ℝ)) ≤ 1 / 4 := by
        have hi5L : 1 + W0 + 4 * i.val ≤ 5 * L := by have := i.isLt; omega
        have hqpow : (3 : ℝ) ^ (1 + W0 + 4 * i.val) ≤ (3 : ℝ) ^ (5 * L) := pow_le_pow_right₀ (by norm_num) hi5L
        have h5L_exp : (3 : ℝ) ^ (5 * L) * Real.exp (-α_gap * (K : ℝ)) =
            Real.exp ((5 * L : ℕ) * Real.log (3 : ℝ) - α_gap * (K : ℝ)) := by
          rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hqpos, neg_mul, Real.exp_neg, div_eq_mul_inv]
        have hK_ge_L2 : L * 2 ^ (L / 2) ≤ K := by
          have h1 := nat_le_two_pow_half_s3 L (by omega)
          have h2 : 2 ^ (L / 2) * 2 ^ (L / 2) ≤ 2 ^ L := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
          exact ((Nat.mul_le_mul_right _ h1).trans h2).trans h2L_le_K
        have hN1_le : N_err1 ≤ 2 ^ (L / 2) := by
          have h1 : 2 * N_err1 + 2 ≤ L_min := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
          exact (by omega : N_err1 ≤ L / 2).trans Nat.lt_two_pow_self.le
        have harg_le : ((5 * L : ℕ) : ℝ) * Real.log (3 : ℝ) - α_gap * (K : ℝ) ≤ -Real.log 4 := by
          have h1 : (5 * Real.log (3 : ℝ) + Real.log 4) / α_gap < ((2 ^ (L / 2) : ℕ) : ℝ) :=
            lt_of_lt_of_le hN_err1 (by exact_mod_cast hN1_le)
          have h2 : 5 * Real.log (3 : ℝ) + Real.log 4 < α_gap * ((2 ^ (L / 2) : ℕ) : ℝ) := by linarith [(div_lt_iff₀ hα_pos).mp h1]
          have h3 : (5 * Real.log (3 : ℝ) + Real.log 4) * (L : ℝ) ≤ α_gap * ((L : ℝ) * ((2 ^ (L / 2) : ℕ) : ℝ)) := by
            linarith [mul_le_mul_of_nonneg_right h2.le (Nat.cast_nonneg L)]
          have h4 : (L : ℝ) * ((2 ^ (L / 2) : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge_L2
          have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
          have hlog4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
          push_cast; nlinarith
        calc (3 : ℝ) ^ (1 + W0 + 4 * i.val) * Real.exp (-α_gap * (K : ℝ))
            ≤ (3 : ℝ) ^ (5 * L) * Real.exp (-α_gap * (K : ℝ)) := mul_le_mul_of_nonneg_right hqpow (Real.exp_pos _).le
          _ = Real.exp (((5 * L : ℕ) : ℝ) * Real.log (3 : ℝ) - α_gap * (K : ℝ)) := h5L_exp
          _ ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr harg_le
          _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      have hcombine := (mul_le_mul_of_nonneg_left hqj_2K (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (1 + W0 + 4 * i.val))).trans hprod_lt
      linarith [mul_le_mul_of_nonneg_left hcombine (by norm_num : (0 : ℝ) ≤ 1 / (4 * (3 : ℝ)))]
    have hgood_j : ∀ j ∈ Sgood,
        G_stop G m' m_bot j K ξ ≤ ((1 / 2 : ℝ) ^ n_post + ∑ p ∈ goodBox, postWeight p * gPost p j) * M_G G m_bot := by
      intro j hj
      have hj_d := hj_depth j hj
      unfold G_stop; rw [dite_eq_left (by dsimp only [n_post] at hj_d; omega : m_bot + 1 ≤ m' - j)]
      let fFull : PostType → ℝ := fun p =>
        postWeight p *
          (∏ i : Fin L, twoStepWeightQ 3 (m' - j - 1 - W0 - 4 * i.val)
            (shiftFreqQ 3 (m' - j - 1 - W0 - 4 * i.val) (by omega) ξ (K + blockExp p i))
            (p.2.2 i 0) (p.2.2 i 1)) * M_G G m_bot
      have hfFull_le : ∀ p : PostType, fFull p ≤ postWeight p * M_G G m_bot := fun p => by
        dsimp only [fFull]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hpostWeight_nonneg p)
          (prod_le_one_of_nonneg_s3 _ _ (fun i _ => twoStepWeightQ_nonneg (by omega) _ _ _ _)
            (fun i _ => twoStepWeightQ_le_one (by omega) _ _ _ _))) (M_G_nonneg hG m_bot)
      have hsumm_fFull : Summable fFull :=
        Summable.of_nonneg_of_le
          (fun p => mul_nonneg (mul_nonneg (hpostWeight_nonneg p)
            (Finset.prod_nonneg fun i _ => twoStepWeightQ_nonneg (by omega) _ _ _ _)) (M_G_nonneg hG m_bot))
          hfFull_le (hsumm_post.mul_right _)
      have hunroll : ∑' r : ℕ, geomBiased (1 / 2) r *
            G (m' - j - 1) (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (K + r + 1)) ≤ ∑' p : PostType, fFull p := by
        rw [hsumm_fFull.tsum_prod]
        have hstep_r : ∀ r : ℕ,
            geomBiased (1 / 2) r * G (m' - j - 1) (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (K + r + 1)) ≤
            ∑' p : (Fin W0 → ℕ) × (Fin L → (Fin 4 → ℕ)), fFull (r, p) := by
          intro r
          have hW := G_k_step_le hG W0 (m' - j - 1) (by dsimp only [n_post] at hj_d; omega)
            (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (K + r + 1))
          have hsumm_q : Summable (fun p : (Fin W0 → ℕ) × (Fin L → (Fin 4 → ℕ)) => fFull (r, p)) :=
            hsumm_fFull.comp_injective (fun q₁ q₂ h => by injection h)
          rw [hsumm_q.tsum_prod]
          calc geomBiased (1 / 2) r * G (m' - j - 1) (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (K + r + 1))
              ≤ geomBiased (1 / 2) r * _ := mul_le_mul_of_nonneg_left hW (geomBiased_nonneg half_pos_s3 half_lt_one_s3 r)
            _ = ∑' u0 : Fin W0 → ℕ, geomBiased (1 / 2) r * (wordWeightB (1 / 2) u0 *
                  G (m' - j - 1 - W0) (shiftFreqQ 3 (m' - j - 1 - W0) (by omega)
                    (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (K + r + 1)) (wordSumN u0))) := tsum_mul_left.symm
            _ ≤ ∑' u0 : Fin W0 → ℕ, ∑' v : Fin L → (Fin 4 → ℕ), fFull (r, u0, v) := by
                have hsumm_u0_rhs : Summable (fun u0 : Fin W0 → ℕ => ∑' v : Fin L → (Fin 4 → ℕ), fFull (r, u0, v)) := by
                  refine Summable.of_nonneg_of_le
                    (fun u0 => tsum_nonneg fun v => mul_nonneg (mul_nonneg (hpostWeight_nonneg _)
                      (Finset.prod_nonneg fun i _ => twoStepWeightQ_nonneg (by omega) _ _ _ _)) (M_G_nonneg hG m_bot))
                    (fun u0 => by
                      calc ∑' v : Fin L → (Fin 4 → ℕ), fFull (r, u0, v)
                          ≤ ∑' v : Fin L → (Fin 4 → ℕ), (geomBiased (1 / 2) r * M_G G m_bot * wordWeightB (1 / 2) u0) *
                              blockWeightB (1 / 2) v :=
                            Summable.tsum_le_tsum (fun v => (hfFull_le (r, u0, v)).trans (le_of_eq (by dsimp only [postWeight]; ring)))
                              (hsumm_q.prod_factor u0) ((summable_blockWeightB half_pos_s3 half_lt_one_s3 L).mul_left _)
                        _ = geomBiased (1 / 2) r * M_G G m_bot * wordWeightB (1 / 2) u0 := by
                            rw [tsum_mul_left, tsum_blockWeightB half_pos_s3 half_lt_one_s3, mul_one])
                    ((summable_wordWeightB half_pos_s3 half_lt_one_s3 W0).mul_left _)
                refine Summable.tsum_le_tsum (fun u0 => ?_)
                  ((Summable.of_nonneg_of_le
                    (fun u0 => mul_nonneg (wordWeightB_nonneg half_pos_s3 half_lt_one_s3 u0) (hG.nonneg _ _))
                    (fun u0 => mul_le_of_le_one_right (wordWeightB_nonneg half_pos_s3 half_lt_one_s3 u0) (hG.le_one _ _))
                    (summable_wordWeightB half_pos_s3 half_lt_one_s3 W0)).mul_left _) hsumm_u0_rhs
                have hbl := G_blocks_le hG L (m' - j - 1 - W0) m_bot hbot1 (by dsimp only [n_post] at hj_d; omega)
                  (shiftFreqQ 3 (m' - j - 1 - W0) (by omega) (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (K + r + 1)) (wordSumN u0))
                  (shiftFreqQ_not_dvd_q odd_three (by dsimp only [n_post] at hj_d; omega) (by omega)
                    (shiftFreqQ_not_dvd_q odd_three (by dsimp only [n_post] at hj_d; omega) (by omega) hξ _) _)
                calc geomBiased (1 / 2) r * (wordWeightB (1 / 2) u0 *
                      G (m' - j - 1 - W0) (shiftFreqQ 3 (m' - j - 1 - W0) (by omega)
                        (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (K + r + 1)) (wordSumN u0)))
                    ≤ (geomBiased (1 / 2) r * wordWeightB (1 / 2) u0) * ∑' v : Fin L → (Fin 4 → ℕ),
                        blockWeightB (1 / 2) v *
                          (∏ i : Fin L, twoStepWeightQ 3 (m' - j - 1 - W0 - 4 * i.val)
                            (shiftFreqQ 3 (m' - j - 1 - W0 - 4 * i.val) (by omega)
                              (shiftFreqQ 3 (m' - j - 1 - W0) (by omega)
                                (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (K + r + 1)) (wordSumN u0))
                              (blockPrefixSumN v i)) (v i 0) (v i 1)) * M_G G m_bot := by
                      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hbl
                        (mul_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 r) (wordWeightB_nonneg half_pos_s3 half_lt_one_s3 u0))
                  _ = ∑' v : Fin L → (Fin 4 → ℕ), fFull (r, u0, v) := by
                      rw [← tsum_mul_left]; refine tsum_congr fun v => ?_
                      dsimp only [fFull, postWeight, blockExp]
                      have hprod_eq : ∏ i : Fin L, twoStepWeightQ 3 (m' - j - 1 - W0 - 4 * i.val)
                            (shiftFreqQ 3 (m' - j - 1 - W0 - 4 * i.val) (by omega)
                              (shiftFreqQ 3 (m' - j - 1 - W0) (by omega)
                                (shiftFreqQ 3 (m' - j - 1) (by omega) ξ (K + r + 1)) (wordSumN u0))
                              (blockPrefixSumN v i)) (v i 0) (v i 1) =
                          ∏ i : Fin L, twoStepWeightQ 3 (m' - j - 1 - W0 - 4 * i.val)
                            (shiftFreqQ 3 (m' - j - 1 - W0 - 4 * i.val) (by omega) ξ
                              (K + (r + 1 + wordSumN u0 + blockPrefixSumN v i))) (v i 0) (v i 1) := by
                        refine Finset.prod_congr rfl fun i _ => ?_
                        rw [shiftFreqQ_comp odd_three, shiftFreqQ_comp odd_three]
                        have he : K + r + 1 + (wordSumN u0 + blockPrefixSumN v i) = K + (r + 1 + wordSumN u0 + blockPrefixSumN v i) := by omega
                        rw [he]
                      rw [hprod_eq]; ring
        refine Summable.tsum_le_tsum hstep_r
          (Summable.of_nonneg_of_le
            (fun r => mul_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 r) (hG.nonneg _ _))
            (fun r => mul_le_of_le_one_right (geomBiased_nonneg half_pos_s3 half_lt_one_s3 r) (hG.le_one _ _))
            (summable_geomBiased half_pos_s3 half_lt_one_s3))
          (Summable.of_nonneg_of_le
            (fun r => tsum_nonneg fun p => mul_nonneg (mul_nonneg (hpostWeight_nonneg _)
              (Finset.prod_nonneg fun i _ => twoStepWeightQ_nonneg (by omega) _ _ _ _)) (M_G_nonneg hG m_bot))
            (fun r => by
              have h23s := summable_prod_mul_s3 (wordWeightB (1 / 2) (k := W0)) (blockWeightB (1 / 2) (L := L))
                (summable_wordWeightB half_pos_s3 half_lt_one_s3 W0) (summable_blockWeightB half_pos_s3 half_lt_one_s3 L)
                (wordWeightB_nonneg half_pos_s3 half_lt_one_s3) (blockWeightB_nonneg half_pos_s3 half_lt_one_s3)
              calc ∑' p : (Fin W0 → ℕ) × (Fin L → (Fin 4 → ℕ)), fFull (r, p)
                  ≤ ∑' p : (Fin W0 → ℕ) × (Fin L → (Fin 4 → ℕ)),
                      (geomBiased (1 / 2) r * M_G G m_bot) * (wordWeightB (1 / 2) p.1 * blockWeightB (1 / 2) p.2) :=
                    Summable.tsum_le_tsum (fun p => (hfFull_le (r, p)).trans (le_of_eq (by dsimp only [postWeight]; ring)))
                      (hsumm_fFull.prod_factor r) (h23s.mul_left _)
                _ = geomBiased (1 / 2) r * M_G G m_bot := by
                    rw [tsum_mul_left, ← (summable_wordWeightB half_pos_s3 half_lt_one_s3 W0).tsum_mul_tsum
                      (summable_blockWeightB half_pos_s3 half_lt_one_s3 L) h23s,
                      tsum_wordWeightB half_pos_s3 half_lt_one_s3 W0, tsum_blockWeightB half_pos_s3 half_lt_one_s3, mul_one, mul_one])
            ((summable_geomBiased half_pos_s3 half_lt_one_s3).mul_right (M_G G m_bot)))
      have hpt_good : ∀ p ∈ goodBox, fFull p ≤ postWeight p * gPost p j * M_G G m_bot := by
        intro p hp
        have hp_le : postSum p ≤ E_cap := (Finset.mem_filter.mp hp).2
        dsimp only [fFull, gPost]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hpostWeight_nonneg p)) (M_G_nonneg hG m_bot)
        refine prod_le_prod_of_nonneg_s3 _ _ _ (fun i _ => twoStepWeightQ_nonneg (by omega) _ _ _ _) (fun i _ => ?_)
        set N := m' - j - 1 - W0 - 4 * i.val
        set E := blockExp p i
        have hE_lo : v0 3 + 6 ≤ E := by dsimp only [E, blockExp, W0]; have := wordSumN_ge_len p.2.1; omega
        have hE_le : E ≤ E_cap := by
          have := blockPrefixSumN_le_blockSumN p.2.2 i; dsimp only [E, blockExp, postSum] at *; omega
        by_cases hcond : isActiveBlockN (p.2.2 i) ∧
            (1 ≤ ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ E) / 2 ^ (E - 3) ∧
             ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ E) / 2 ^ (E - 3) ≤ 6)
        · rw [ite_eq_left hcond]
          have hy_eq : yFreqQ 3 N (shiftFreqQ 3 N (by omega) ξ (K + E)) = (w : ZMod (3 ^ N)) * invTwo (3 ^ N) ^ E := by
            unfold yFreqQ; rw [shiftFreqQ_comp odd_three]
            have h1 : shiftFreqQ 3 N (by omega) ξ (K + E + 2) =
                projHom 3 (by omega : N ≤ m') (yFreqQ 3 m' ξ) * invTwo (3 ^ N) ^ (K + E) := by
              unfold yFreqQ shiftFreqQ
              rw [map_mul, map_pow, projHom_comp_w, projHom_invTwo odd_three, mul_assoc, ← pow_add,
                show 2 + (K + E) = K + E + 2 by omega]
            rw [h1, ← huy, hw, Int.cast_mul, Int.cast_natCast, map_mul, map_natCast, map_intCast, pow_add]
            have hc := pow_two_mul_pow_invTwo_qpow odd_three N K
            calc ((2 ^ K : ℕ) : ZMod (3 ^ N)) * (w : ZMod (3 ^ N)) * (invTwo (3 ^ N) ^ K * invTwo (3 ^ N) ^ E)
                = ((2 : ZMod (3 ^ N)) ^ K * invTwo (3 ^ N) ^ K) * ((w : ZMod (3 ^ N)) * invTwo (3 ^ N) ^ E) := by push_cast; ring
              _ = _ := by rw [hc, one_mul]
          have hq2_val : ((w : ZMod (2 ^ E)) * invQ 3 odd_three E ^ N).val =
              (3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ E := by
            let π : ZMod (2 ^ E_cap) →+* ZMod (2 ^ E) := ZMod.castHom (Nat.pow_dvd_pow 2 hE_le) (ZMod (2 ^ E))
            have hzeq : (w : ZMod (2 ^ E)) * invQ 3 odd_three E ^ N =
                ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val : ℕ) : ZMod (2 ^ E)) := by
              have hpi : π ((3 : ZMod (2 ^ E_cap)) ^ j * w₀) =
                  (3 : ZMod (2 ^ E)) ^ j * (w : ZMod (2 ^ E)) * invQ 3 odd_three E ^ (m' - 1) := by
                dsimp only [w₀]; rw [map_mul, map_pow, map_ofNat, map_mul, map_intCast, map_pow, cast_invQ_two odd_three hE_le]; ring
              have hval_cast : ((((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val : ℕ) : ZMod (2 ^ E)) =
                  π ((3 : ZMod (2 ^ E_cap)) ^ j * w₀) := by
                conv_rhs => rw [← ZMod.natCast_zmod_val ((3 : ZMod (2 ^ E_cap)) ^ j * w₀)]
                rw [map_natCast]
              push_cast; rw [hval_cast, hpi]
              have hm'1 : m' - 1 = (W0 + 4 * i.val + j) + N := by dsimp only [N, n_post] at *; have := i.isLt; omega
              rw [hm'1, pow_add (invQ 3 odd_three E) (W0 + 4 * i.val + j) N]
              have hc : (3 : ZMod (2 ^ E)) ^ (W0 + 4 * i.val + j) * invQ 3 odd_three E ^ (W0 + 4 * i.val + j) = 1 := by
                simpa [Nat.cast_ofNat] using pow_q_mul_pow_invQ odd_three E (W0 + 4 * i.val + j)
              calc (w : ZMod (2 ^ E)) * invQ 3 odd_three E ^ N
                  = ((3 : ZMod (2 ^ E)) ^ (W0 + 4 * i.val + j) * invQ 3 odd_three E ^ (W0 + 4 * i.val + j)) *
                    ((w : ZMod (2 ^ E)) * invQ 3 odd_three E ^ N) := by rw [hc, one_mul]
                _ = (3 : ZMod (2 ^ E)) ^ (W0 + 4 * i.val) *
                    ((3 : ZMod (2 ^ E)) ^ j * (w : ZMod (2 ^ E)) *
                      (invQ 3 odd_three E ^ (W0 + 4 * i.val + j) * invQ 3 odd_three E ^ N)) := by
                    rw [pow_add (3 : ZMod (2 ^ E)) (W0 + 4 * i.val) j]; ring
            rw [hzeq, ZMod.val_natCast]
          have hfar_i : isFarQ 3 N (shiftFreqQ 3 N (by omega) ξ (K + E)) :=
            isFarQ_of_adelic_top3_s3 (by dsimp only [N, n_post] at *; have := i.isLt; omega) (by omega)
              w _ hy_eq (herr_small j hj p hp i) (by dsimp only; rw [hq2_val]; exact hcond.2)
          unfold twoStepWeightQ; rw [ite_eq_left ⟨hfar_i, hcond.1⟩]
        · rw [ite_eq_right hcond]; exact twoStepWeightQ_le_one (by omega) _ _ _ _
      have hsplit_p : ∑' p : PostType, fFull p ≤
          (∑ p ∈ goodBox, postWeight p * gPost p j) * M_G G m_bot +
          (∑' p : PostType, if E_cap < postSum p then postWeight p else 0) * M_G G m_bot := by
        have hs1 : Summable (fun p : PostType => if p ∈ goodBox then fFull p else 0) :=
          summable_of_ne_finset_zero (s := goodBox) (fun p hp => ite_eq_right hp)
        have hs2 : Summable (fun p : PostType => if p ∈ goodBox then 0 else fFull p) :=
          Summable.of_nonneg_of_le
            (fun p => by split_ifs; exact le_rfl; exact mul_nonneg (mul_nonneg (hpostWeight_nonneg p)
              (Finset.prod_nonneg fun i _ => twoStepWeightQ_nonneg (by omega) _ _ _ _)) (M_G_nonneg hG m_bot))
            (fun p => by split_ifs; exact mul_nonneg (hpostWeight_nonneg p) (M_G_nonneg hG m_bot); exact hfFull_le p)
            (hsumm_post.mul_right _)
        have hadd : fFull = fun p => (if p ∈ goodBox then fFull p else 0) + (if p ∈ goodBox then 0 else fFull p) := by
          ext p; split_ifs <;> simp
        have htsum_eq : ∑' p : PostType, fFull p =
            (∑ p ∈ goodBox, fFull p) + ∑' p : PostType, if p ∈ goodBox then 0 else fFull p := by
          conv_lhs => rw [hadd]
          rw [hs1.tsum_add hs2]; congr 1
          rw [tsum_eq_sum (s := goodBox) (f := fun p => if p ∈ goodBox then fFull p else 0) (fun p hp => ite_eq_right hp)]
          exact Finset.sum_congr rfl fun p hp => ite_eq_left hp
        rw [htsum_eq]; refine add_le_add ?_ ?_
        · rw [Finset.sum_mul]; exact Finset.sum_le_sum hpt_good
        · rw [← tsum_mul_right]
          refine Summable.tsum_le_tsum (fun p => ?_) hs2
            ((Summable.of_nonneg_of_le (fun p => by split_ifs; exact hpostWeight_nonneg p; exact le_rfl)
              (fun p => by split_ifs; exact le_rfl; exact hpostWeight_nonneg p) hsumm_post).mul_right _)
          by_cases hpg : p ∈ goodBox
          · rw [ite_eq_left hpg]; split_ifs
            · exact mul_nonneg (hpostWeight_nonneg p) (M_G_nonneg hG m_bot)
            · simp
          · rw [ite_eq_right hpg]
            have hgt : E_cap < postSum p := by
              by_contra hle; push Not at hle; exact hpg (Finset.mem_filter.mpr ⟨hmem_postBox p hle, hle⟩)
            rw [ite_eq_left hgt]; exact hfFull_le p
      calc _ ≤ ∑' p : PostType, fFull p := hunroll
        _ ≤ _ := hsplit_p
        _ ≤ (∑ p ∈ goodBox, postWeight p * gPost p j) * M_G G m_bot + (1 / 2 : ℝ) ^ n_post * M_G G m_bot :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hpost_tail (M_G_nonneg hG m_bot))
        _ = _ := by ring
    have hsum_P_le1 : ∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) ≤ 1 := by
      have hall : ∑ j ∈ Finset.range (K + 1), (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) = 1 := by
        have hbin := add_pow (1 / 2 : ℝ) (1 - 1 / 2 : ℝ) K
        rw [show (1 / 2 : ℝ) + (1 - 1 / 2 : ℝ) = 1 by norm_num, one_pow] at hbin
        exact (Finset.sum_congr rfl fun j _ => by ring).trans hbin.symm
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans hall.le
    have havg_p : ∀ p ∈ goodBox,
        ∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) * gPost p j ≤
          (∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ 3 else 1) +
          Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * (K : ℝ)) / (M : ℝ) ^ 2) := by
      intro p hp
      have hp_le : postSum p ≤ E_cap := (Finset.mem_filter.mp hp).2
      have hper : ∀ j : ℕ, gPost p j = gPost p ((j : ZMod M).val) := by
        intro j; dsimp only [gPost]
        have hqpow : (3 : ZMod (2 ^ E_cap)) ^ j = (3 : ZMod (2 ^ E_cap)) ^ ((j : ZMod M).val) := by
          have hnat : j = (j : ZMod M).val + M * (j / M) := by rw [ZMod.val_natCast]; exact (Nat.mod_add_div j M).symm
          have hM1 : (3 : ZMod (2 ^ E_cap)) ^ M = 1 := powQ_mod_two_pow_period odd_three (by omega) (by omega)
          calc (3 : ZMod (2 ^ E_cap)) ^ j = (3 : ZMod (2 ^ E_cap)) ^ ((j : ZMod M).val + M * (j / M)) := by rw [← hnat]
            _ = (3 : ZMod (2 ^ E_cap)) ^ ((j : ZMod M).val) * ((3 : ZMod (2 ^ E_cap)) ^ M) ^ (j / M) := by
                rw [pow_add, pow_mul (3 : ZMod (2 ^ E_cap)) M (j / M)]
            _ = _ := by rw [hM1, one_pow, mul_one]
        rw [hqpow]
      have hgroup : ∑ j ∈ Finset.range (K + 1), (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) * gPost p j =
          ∑ a : ZMod M, binomModDistBiased K M (1 / 2) a * gPost p a.val := by
        unfold binomModDistBiased; simp_rw [Finset.sum_mul]
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range (K + 1)) (t := Finset.univ)
          (g := fun j : ℕ => (j : ZMod M)) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j hj => by rw [hper j, (Finset.mem_filter.mp hj).2]
      let act : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => isActiveBlockN (p.2.2 i))
      let s : ℕ := act.card
      let emb : Fin s ↪o Fin L := act.orderEmbOfFin rfl
      have hprod_act : ∀ j : ℕ, gPost p j =
          ∏ t : Fin s,
            (if 1 ≤ ((3 ^ (W0 + 4 * (emb t).val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) %
                  2 ^ blockExp p (emb t)) / 2 ^ (blockExp p (emb t) - 3) ∧
                 ((3 ^ (W0 + 4 * (emb t).val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) %
                  2 ^ blockExp p (emb t)) / 2 ^ (blockExp p (emb t) - 3) ≤ 6
             then 1 - 4 * δQ 3 else 1) := by
        intro j; dsimp only [gPost]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin L => isActiveBlockN (p.2.2 i))]
        have hnot1 : ∏ i ∈ Finset.univ.filter (fun i : Fin L => ¬ isActiveBlockN (p.2.2 i)),
            (if isActiveBlockN (p.2.2 i) ∧
                (1 ≤ ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) / 2 ^ (blockExp p i - 3) ∧
                 ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) / 2 ^ (blockExp p i - 3) ≤ 6)
             then 1 - 4 * δQ 3 else 1) = 1 :=
          Finset.prod_eq_one fun i hi => ite_eq_right fun h => (Finset.mem_filter.mp hi).2 h.1
        rw [hnot1, mul_one]
        have hact_eq : ∏ i ∈ act, (if isActiveBlockN (p.2.2 i) ∧
              (1 ≤ ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) / 2 ^ (blockExp p i - 3) ∧
               ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) / 2 ^ (blockExp p i - 3) ≤ 6)
            then 1 - 4 * δQ 3 else 1) =
            ∏ i ∈ act, (if 1 ≤ ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) / 2 ^ (blockExp p i - 3) ∧
               ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) / 2 ^ (blockExp p i - 3) ≤ 6
            then 1 - 4 * δQ 3 else 1) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hact := (Finset.mem_filter.mp hi).2
          by_cases h2 : 1 ≤ ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) / 2 ^ (blockExp p i - 3) ∧
              ((3 ^ (W0 + 4 * i.val) * ((3 : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) / 2 ^ (blockExp p i - 3) ≤ 6
          · rw [ite_eq_left ⟨hact, h2⟩, ite_eq_left h2]
          · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2]
        rw [hact_eq]; symm
        refine Finset.prod_bij (fun t _ => emb t) (fun t _ => Finset.orderEmbOfFin_mem act rfl t)
          (fun _ _ _ _ h => emb.injective h)
          (fun i hi => by
            have hmem : i ∈ Set.range (act.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hi
            obtain ⟨t, rfl⟩ := hmem
            exact ⟨t, Finset.mem_univ t, rfl⟩)
          (fun _ _ => rfl)
      have hunif_avg : (M : ℝ)⁻¹ * ∑ a : ZMod M, gPost p a.val =
          ∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ 3 else 1 := by
        have hsum_range : ∑ a : ZMod M, gPost p a.val = ∑ j ∈ Finset.range M, gPost p j :=
          Finset.sum_bij (fun a _ => a.val) (fun a _ => Finset.mem_range.mpr (ZMod.val_lt a))
            (fun _ _ _ _ h => ZMod.val_injective M h)
            (fun j hj => ⟨(j : ZMod M), Finset.mem_univ _, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]⟩)
            (fun _ _ => rfl)
        rw [hsum_range]; simp_rw [hprod_act]
        have hL13 := lemma_universal_odd_q_fresh_bits odd_three (by omega : 3 ≤ 3) (s := s) (E_max := E_cap)
          (by omega) w₀ hw₀_odd (fun t => blockExp p (emb t)) (fun t => 3 ^ (W0 + 4 * (emb t).val))
          (fun t => ⟨by dsimp only [blockExp, W0]; have := wordSumN_ge_len p.2.1; omega,
            by dsimp only [blockExp, postSum] at *; have := blockPrefixSumN_le_blockSumN p.2.2 (emb t); omega⟩)
          (fun t₁ t₂ hlt => by dsimp only [blockExp]; have := blockPrefixSumN_gap p.2.2 (emb.strictMono hlt); omega)
          (fun t => by
            have heven : W0 + 4 * (emb t).val = 2 * (W0 / 2 + 2 * (emb t).val) := by dsimp only [W0]; omega
            rw [heven, pow_mul, Nat.pow_mod, show (3 ^ 2) % 8 = 1 by decide, one_pow]; rfl)
        have hM_cast : (M : ℝ) = (2 : ℝ) ^ (E_cap - v0 3 + 1) := by dsimp only [M]; push_cast; rfl
        have hL13' : ((2 : ℝ) ^ (E_cap - v0 3 + 1))⁻¹ * ∑ x ∈ Finset.range M,
            ∏ t : Fin s,
              (if 1 ≤ ((3 ^ (W0 + 4 * (emb t).val) * ((3 : ZMod (2 ^ E_cap)) ^ x * w₀).val) %
                    2 ^ blockExp p (emb t)) / 2 ^ (blockExp p (emb t) - 3) ∧
                  ((3 ^ (W0 + 4 * (emb t).val) * ((3 : ZMod (2 ^ E_cap)) ^ x * w₀).val) %
                    2 ^ blockExp p (emb t)) / 2 ^ (blockExp p (emb t) - 3) ≤ 6
               then 1 - 4 * δQ 3 else 1) = (1 - 3 * δQ 3) ^ s := by
          simpa only [M, Nat.cast_ofNat] using hL13
        rw [hM_cast, hL13', ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin L => isActiveBlockN (p.2.2 i))]
        have h1 : ∏ i ∈ act, (if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ 3 else 1) = (1 - 3 * δQ 3) ^ s := by
          rw [Finset.prod_congr rfl (fun i hi => ite_eq_left (Finset.mem_filter.mp hi).2), Finset.prod_const]
        have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin L => ¬ isActiveBlockN (p.2.2 i)),
            (if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ 3 else 1) = 1 :=
          Finset.prod_eq_one fun i hi => ite_eq_right (Finset.mem_filter.mp hi).2
        change (1 - 3 * δQ 3) ^ s = (∏ i ∈ act, _) * _; rw [h1, h2, mul_one]
      have htv := lemma_biased_binomial_mod_M_fourier_tv (K := K) (M := M) half_pos_s3 half_lt_one_s3 (by omega) hM_ge2
      calc _ ≤ ∑ j ∈ Finset.range (K + 1), (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) * gPost p j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
              mul_nonneg (by positivity) (hgPost_nonneg p j)
        _ = ∑ a : ZMod M, binomModDistBiased K M (1 / 2) a * gPost p a.val := hgroup
        _ = (M : ℝ)⁻¹ * ∑ a : ZMod M, gPost p a.val +
            ∑ a : ZMod M, (binomModDistBiased K M (1 / 2) a - (M : ℝ)⁻¹) * gPost p a.val := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
        _ ≤ (∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ 3 else 1) +
            ∑ a : ZMod M, |binomModDistBiased K M (1 / 2) a - (M : ℝ)⁻¹| := by
            rw [hunif_avg]; refine add_le_add le_rfl (Finset.sum_le_sum fun a _ => ?_)
            exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hgPost_nonneg p a.val)).trans
              (mul_le_of_le_one_right (abs_nonneg _) (hgPost_le_one p a.val))
        _ ≤ _ := by linarith
    have hsum_goodBox_le1 : ∑ p ∈ goodBox, postWeight p ≤ 1 :=
      (Summable.sum_le_tsum goodBox (fun p _ => hpostWeight_nonneg p) hsumm_post).trans htsum_post.le
    have hsum_active_le : ∑ p ∈ goodBox, postWeight p *
          (∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ 3 else 1) ≤ q_act ^ L := by
      obtain ⟨hLs, hLv⟩ := tsum_blockWeightB_active_prod half_pos_s3 half_lt_one_s3
        (α := 1 - 3 * δQ 3) (by linarith [four_mul_δQ_lt_one (by omega : 3 ≤ 3)]) (by linarith [δQ_pos (by omega : 3 ≤ 3)]) L
      have hqact_eq : 1 - 2 * (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) * (1 - (1 - 3 * δQ 3)) = q_act := by
        dsimp only [q_act, ηQ]; ring
      rw [hqact_eq] at hLv
      have h23 := summable_prod_mul_s3 (wordWeightB (1 / 2) (k := W0))
        (fun v : Fin L → (Fin 4 → ℕ) => blockWeightB (1 / 2) v * ∏ i : Fin L, if isActiveBlockN (v i) then 1 - 3 * δQ 3 else 1)
        (summable_wordWeightB half_pos_s3 half_lt_one_s3 W0) hLs (wordWeightB_nonneg half_pos_s3 half_lt_one_s3)
        (fun v => mul_nonneg (blockWeightB_nonneg half_pos_s3 half_lt_one_s3 v)
          (Finset.prod_nonneg fun i _ => by split_ifs <;> linarith [four_mul_δQ_lt_one (by omega : 3 ≤ 3)]))
      have h123 := summable_prod_mul_s3 (geomBiased (1 / 2))
        (fun p : (Fin W0 → ℕ) × (Fin L → (Fin 4 → ℕ)) =>
          wordWeightB (1 / 2) p.1 * (blockWeightB (1 / 2) p.2 * ∏ i : Fin L, if isActiveBlockN (p.2 i) then 1 - 3 * δQ 3 else 1))
        (summable_geomBiased half_pos_s3 half_lt_one_s3) h23 (geomBiased_nonneg half_pos_s3 half_lt_one_s3)
        (fun p => mul_nonneg (wordWeightB_nonneg half_pos_s3 half_lt_one_s3 p.1)
          (mul_nonneg (blockWeightB_nonneg half_pos_s3 half_lt_one_s3 p.2)
            (Finset.prod_nonneg fun i _ => by split_ifs <;> linarith [four_mul_δQ_lt_one (by omega : 3 ≤ 3)])))
      have hrew : (fun p : PostType => postWeight p * (∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ 3 else 1)) =
          fun p => geomBiased (1 / 2) p.1 * (wordWeightB (1 / 2) p.2.1 * (blockWeightB (1 / 2) p.2.2 *
            ∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ 3 else 1)) := by
        ext ⟨r, u0, v⟩; dsimp only [postWeight]; ring
      have hprod_s : Summable (fun p : PostType => postWeight p * (∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ 3 else 1)) := by
        rwa [hrew]
      have htsum_val : ∑' p : PostType, postWeight p * (∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ 3 else 1) = q_act ^ L := by
        rw [hrew, ← (summable_geomBiased half_pos_s3 half_lt_one_s3).tsum_mul_tsum h23 h123,
          ← (summable_wordWeightB half_pos_s3 half_lt_one_s3 W0).tsum_mul_tsum hLs h23,
          tsum_geomBiased half_pos_s3 half_lt_one_s3, tsum_wordWeightB half_pos_s3 half_lt_one_s3 W0, one_mul, one_mul, hLv]
      exact (Summable.sum_le_tsum goodBox (fun p _ => mul_nonneg (hpostWeight_nonneg p)
        (Finset.prod_nonneg fun i _ => by split_ifs <;> linarith [four_mul_δQ_lt_one (by omega : 3 ≤ 3)])) hprod_s).trans htsum_val.le
    have hmain : G m' ξ ≤
        (r_tail ^ K + (1 / 2 : ℝ) ^ n_post +
         Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * (K : ℝ)) / (M : ℝ) ^ 2) +
         q_act ^ L) * M_G G m_bot := by
      have hgood_sum : ∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) * G_stop G m' m_bot j K ξ ≤
          ((1 / 2 : ℝ) ^ n_post + Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * (K : ℝ)) / (M : ℝ) ^ 2) +
           q_act ^ L) * M_G G m_bot := by
        have h1 : ∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) * G_stop G m' m_bot j K ξ ≤
            (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) *
              ((1 / 2 : ℝ) ^ n_post + ∑ p ∈ goodBox, postWeight p * gPost p j)) * M_G G m_bot := by
          rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j hj => ?_
          rw [mul_assoc ((Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j))]
          exact mul_le_mul_of_nonneg_left (hgood_j j hj) (by positivity)
        have h2 : ∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) *
              ((1 / 2 : ℝ) ^ n_post + ∑ p ∈ goodBox, postWeight p * gPost p j) =
            (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j)) * (1 / 2 : ℝ) ^ n_post +
            ∑ p ∈ goodBox, postWeight p *
              (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) * gPost p j) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
          congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring
        have h3 : ∑ p ∈ goodBox, postWeight p *
              (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j) * gPost p j) ≤
            q_act ^ L + Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * (K : ℝ)) / (M : ℝ) ^ 2) := by
          calc _ ≤ ∑ p ∈ goodBox, postWeight p *
                  ((∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ 3 else 1) +
                   Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * (K : ℝ)) / (M : ℝ) ^ 2)) :=
                Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (havg_p p hp) (hpostWeight_nonneg p)
            _ = (∑ p ∈ goodBox, postWeight p * (∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ 3 else 1)) +
                (∑ p ∈ goodBox, postWeight p) *
                  (Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * (K : ℝ)) / (M : ℝ) ^ 2)) := by
                simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
            _ ≤ q_act ^ L + 1 *
                  (Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * (K : ℝ)) / (M : ℝ) ^ 2)) :=
                add_le_add hsum_active_le (mul_le_mul_of_nonneg_right hsum_goodBox_le1 (by positivity))
            _ = _ := by ring
        have h4 : (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (K - j)) * (1 / 2 : ℝ) ^ n_post ≤
            (1 / 2 : ℝ) ^ n_post := by simpa using mul_le_mul_of_nonneg_right hsum_P_le1 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n_post)
        exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [h2, h3, h4]) (M_G_nonneg hG m_bot))
      calc G m' ξ ≤ _ := hcoin
        _ = _ := hsplit_j
        _ ≤ _ := add_le_add hgood_sum hbad_j
        _ = _ := by ring
    have herr1 : r_tail ^ K ≤ r_base ^ L := by
      have hN_le_K : N_tail * L ≤ K := by
        have h1 := nat_le_two_pow_half_s3 L (by omega)
        have h2 : 2 ^ (L / 2) * 2 ^ (L / 2) ≤ 2 ^ L := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hNt : N_tail ≤ L / 2 := by
          have : 2 * N_tail + 2 ≤ L_min := (le_max_left _ _).trans (le_max_right _ _); omega
        exact ((Nat.mul_le_mul (hNt.trans Nat.lt_two_pow_self.le) h1).trans h2).trans h2L_le_K
      calc r_tail ^ K ≤ r_tail ^ (N_tail * L) := pow_le_pow_of_le_one hr_tail0.le hr_tail1.le hN_le_K
        _ = (r_tail ^ N_tail) ^ L := pow_mul r_tail N_tail L
        _ ≤ r_base ^ L := pow_le_pow_left₀ (pow_nonneg hr_tail0.le _) hN_tail.le L
    have herr2 : (1 / 2 : ℝ) ^ n_post ≤ r_base ^ L :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp only [n_post]; omega : L ≤ n_post)).trans
        (pow_le_pow_left₀ (by norm_num) hr_base_ge_half L)
    have herr3 : Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * (K : ℝ)) / (M : ℝ) ^ 2) ≤
        r_base ^ L := by
      have hEcap_le : E_cap ≤ 5 * B_sum * L := by
        dsimp only [E_cap, n_post]
        calc B_sum * (1 + W0 + 4 * L) ≤ B_sum * (5 * L) := Nat.mul_le_mul_left B_sum (by omega)
          _ = 5 * B_sum * L := by ring
      have hM_le : M ≤ 2 ^ (5 * B_sum * L) := by dsimp only [M]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hM2_le : M ^ 2 * 2 ^ ((5 * B_sum + 1) * L) * 2 ^ (L / 2) ≤ K := by
        have hCL_ineq : 10 * B_sum * L + (5 * B_sum + 1) * L + L / 2 ≤ C_L * L := by
          have h1 : 10 * B_sum * L + (5 * B_sum + 1) * L = (15 * B_sum + 1) * L := by ring
          have h2 : L / 2 ≤ L := Nat.div_le_self L 2
          have h3 : (15 * B_sum + 1) * L + L = (15 * B_sum + 2) * L := by ring
          have h4 : (15 * B_sum + 2) * L ≤ C_L * L := Nat.mul_le_mul_right L (by dsimp only [C_L]; omega)
          omega
        calc M ^ 2 * 2 ^ ((5 * B_sum + 1) * L) * 2 ^ (L / 2)
            ≤ (2 ^ (5 * B_sum * L)) ^ 2 * 2 ^ ((5 * B_sum + 1) * L) * 2 ^ (L / 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM_le 2))
          _ = 2 ^ (10 * B_sum * L + (5 * B_sum + 1) * L + L / 2) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
          _ ≤ 2 ^ (C_L * L) := Nat.pow_le_pow_right (by decide) hCL_ineq
          _ ≤ K := h2powL_le_K
      have hN2_le : 1 ≤ 8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * ((2 ^ (L / 2) : ℕ) : ℝ) := by
        have hLhalf : N_err2 ≤ L / 2 := by
          have : 2 * N_err2 + 2 ≤ L_min := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)); omega
        have h1 : 1 / (8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ)) < ((2 ^ (L / 2) : ℕ) : ℝ) :=
          lt_of_lt_of_le hN_err2 (by exact_mod_cast hLhalf.trans Nat.lt_two_pow_self.le)
        linarith [(div_lt_iff₀ (by norm_num : (0 : ℝ) < 8 * (1 / 2) * (1 - 1 / 2))).mp h1]
      have hexp_arg : -(8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * (K : ℝ)) / (M : ℝ) ^ 2 ≤ -(2 : ℝ) ^ ((5 * B_sum + 1) * L) := by
        have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := by exact_mod_cast (by positivity : 0 < M ^ 2)
        have hK_r : (M : ℝ) ^ 2 * (2 : ℝ) ^ ((5 * B_sum + 1) * L) * ((2 ^ (L / 2) : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hM2_le
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ hM2_pos]
        calc (2 : ℝ) ^ ((5 * B_sum + 1) * L) * (M : ℝ) ^ 2
            = 1 * ((M : ℝ) ^ 2 * (2 : ℝ) ^ ((5 * B_sum + 1) * L)) := by ring
          _ ≤ (8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * ((2 ^ (L / 2) : ℕ) : ℝ)) * ((M : ℝ) ^ 2 * (2 : ℝ) ^ ((5 * B_sum + 1) * L)) :=
              mul_le_mul_of_nonneg_right hN2_le (by positivity)
          _ = 8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * ((M : ℝ) ^ 2 * (2 : ℝ) ^ ((5 * B_sum + 1) * L) * ((2 ^ (L / 2) : ℕ) : ℝ)) := by ring
          _ ≤ 8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * (K : ℝ) := mul_le_mul_of_nonneg_left hK_r (by norm_num)
      have hsqrt_le : Real.sqrt ((M : ℝ) - 1) ≤ (2 : ℝ) ^ (5 * B_sum * L) := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
        have h1 : Real.sqrt ((M : ℝ) - 1) ≤ (M : ℝ) := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
        exact h1.trans (by exact_mod_cast hM_le)
      have hexp_inv : Real.exp (-(2 : ℝ) ^ ((5 * B_sum + 1) * L)) ≤ ((2 : ℝ) ^ ((5 * B_sum + 1) * L))⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (by linarith only [Real.add_one_le_exp ((2 : ℝ) ^ ((5 * B_sum + 1) * L))])
      have h2inv : (2 : ℝ) ^ (5 * B_sum * L) * ((2 : ℝ) ^ ((5 * B_sum + 1) * L))⁻¹ = (1 / 2 : ℝ) ^ L := by
        rw [one_div, inv_pow, show (2 : ℝ) ^ ((5 * B_sum + 1) * L) = (2 : ℝ) ^ (5 * B_sum * L) * (2 : ℝ) ^ L by rw [← pow_add]; congr 1; ring]
        field_simp [(by positivity : (2 : ℝ) ^ (5 * B_sum * L) ≠ 0), (by positivity : (2 : ℝ) ^ L ≠ 0)]
      calc Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * (K : ℝ)) / (M : ℝ) ^ 2)
          ≤ (2 : ℝ) ^ (5 * B_sum * L) * Real.exp (-(2 : ℝ) ^ ((5 * B_sum + 1) * L)) :=
            mul_le_mul hsqrt_le (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le (by positivity)
        _ ≤ (2 : ℝ) ^ (5 * B_sum * L) * ((2 : ℝ) ^ ((5 * B_sum + 1) * L))⁻¹ := mul_le_mul_of_nonneg_left hexp_inv (by positivity)
        _ = (1 / 2 : ℝ) ^ L := h2inv
        _ ≤ r_base ^ L := pow_le_pow_left₀ (by norm_num) hr_base_ge_half L
    have herr4 : q_act ^ L ≤ r_base ^ L := pow_le_pow_left₀ (by dsimp only [q_act]; linarith only [hη0, hηhalf]) hqact_le L
    exact hmain.trans (mul_le_mul_of_nonneg_right (by linarith only [herr1, herr2, herr3, herr4]) (M_G_nonneg hG m_bot))
  -- Adaptive stage induction identical to Wave 252A
  set b : ℕ := Nat.log 2 m
  have hb_ge1000 : 1000 ≤ b := (le_max_left _ _).trans hm
  have hb_big : 8 * (D + W0 + 3 + 100) ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have hm_ne0 : m ≠ 0 := by intro h0; subst h0; simp [b] at hb_ge1000
  have h2b_le : 2 ^ b ≤ m := Nat.pow_log_le_self 2 hm_ne0
  have hm_lt : m < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have hb_le_qpow : b ≤ 2 ^ (b / 4 + 2) := by
    have h1 := nat_le_two_pow_half_s3 (b / 2) (by omega)
    rw [show b / 2 / 2 = b / 4 by omega] at h1
    have hpow : 2 ^ (b / 4 + 2) = 4 * 2 ^ (b / 4) := by rw [pow_add]; norm_num; ring
    omega
  have hm_2D : 2 * D ≤ m := (by omega : 2 * D ≤ b).trans (Nat.lt_two_pow_self.le.trans h2b_le)
  set K_thr : ℕ := Nat.sqrt (Nat.sqrt m)
  set J : ℕ := b
  set ε₂ : ℝ := 4 * r_base ^ (Nat.log 2 K_thr / C_L)
  have hε₂_nonneg : 0 ≤ ε₂ := by positivity
  have hlogKthr_ge : b ≤ 4 * Nat.log 2 K_thr + 4 := by
    have h1 : m < (K_thr + 1) ^ 4 := by
      have hs1 : m < (Nat.sqrt m + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt m
      have hs2 : Nat.sqrt m + 1 ≤ (K_thr + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt (Nat.sqrt m)
      calc m < (Nat.sqrt m + 1) ^ 2 := hs1
        _ ≤ ((K_thr + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hs2 2
        _ = (K_thr + 1) ^ 4 := by rw [← pow_mul]
    have h3 : 2 ^ b < 2 ^ (4 * (Nat.log 2 K_thr + 1)) := by
      calc 2 ^ b ≤ m := h2b_le
        _ < (K_thr + 1) ^ 4 := h1
        _ ≤ (2 ^ (Nat.log 2 K_thr + 1)) ^ 4 := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) K_thr) 4
        _ = 2 ^ (4 * (Nat.log 2 K_thr + 1)) := by rw [← pow_mul, mul_comm]
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h3; omega
  have hLmin_Kthr : L_min ≤ Nat.log 2 K_thr / C_L := by
    have hb_CL : 4 * C_L * L_min + 20 ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
    have h1 : 4 * (C_L * L_min) + 20 ≤ b := by rw [← mul_assoc]; exact hb_CL
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
  have hL_small_all : ∀ K : ℕ, 2 ^ K < 3 ^ m → 1 + W0 + 4 * (Nat.log 2 K / C_L) ≤ m / D := by
    intro K h2Km
    have hK_lt_qm : K < 3 * m := by
      have hq_le : 3 ^ m ≤ (2 ^ 3) ^ m := Nat.pow_le_pow_left (by decide) m
      have hpow : 2 ^ K < 2 ^ (3 * m) := by rw [pow_mul]; exact h2Km.trans_le hq_le
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    have hK_lt_2b : K < 2 ^ (2 * b) := by
      calc K < 3 * m := hK_lt_qm
        _ ≤ 2 ^ 3 * 2 ^ (b + 1) := Nat.mul_le_mul (by decide) hm_lt.le
        _ = 2 ^ (3 + (b + 1)) := (pow_add 2 3 (b + 1)).symm
        _ ≤ 2 ^ (2 * b) := Nat.pow_le_pow_right (by decide) (by omega)
    have hlogK_le : Nat.log 2 K ≤ 2 * b := (Nat.log_mono_right hK_lt_2b.le).trans (Nat.log_pow (by decide) _).le
    have hdiv_le : Nat.log 2 K / C_L ≤ 2 * b := (Nat.div_le_self _ _).trans hlogK_le
    have hmul_le : D * (1 + W0 + 4 * (Nat.log 2 K / C_L)) ≤ m := by
      have h1 : 1 + W0 + 4 * (Nat.log 2 K / C_L) ≤ 10 * b := by omega
      have h2 : D * (10 * b) ≤ 16 * (b * b) := by
        calc D * (10 * b) ≤ b * (10 * b) := Nat.mul_le_mul_right _ (by omega : D ≤ b)
          _ = 10 * (b * b) := by ring
          _ ≤ 16 * (b * b) := Nat.mul_le_mul_right _ (by decide)
      have h3 : 16 * (b * b) ≤ 2 ^ (b / 2 + 8) := by
        have hbb : b * b ≤ 2 ^ (b / 4 + 2) * 2 ^ (b / 4 + 2) := Nat.mul_le_mul hb_le_qpow hb_le_qpow
        have hpow : 16 * (2 ^ (b / 4 + 2) * 2 ^ (b / 4 + 2)) ≤ 2 ^ (b / 2 + 8) := by
          rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, ← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        exact (Nat.mul_le_mul_left 16 hbb).trans hpow
      exact ((Nat.mul_le_mul_left D h1).trans (h2.trans h3)).trans
        ((Nat.pow_le_pow_right (by decide) (by omega : b / 2 + 8 ≤ b)).trans h2b_le)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul_le)
  have hstage : ∀ j : ℕ, ∀ t : ℕ, t + j * (K_thr + 4) ≤ m / (2 * D) →
      ∀ ξ : ZMod (3 ^ (m - t)), ¬ 3 ∣ ξ.val →
        G (m - t) ξ ≤ (r_base ^ j + ε₂) * M_G G (m / D) := by
    intro j; induction j with
    | zero =>
      intro t ht ξ hξ
      have hmbot_le : m / D ≤ m - t := by
        have hdiv1 : m / (2 * D) ≤ m / D := Nat.div_le_div_left (by omega) (by omega)
        have hdiv2 : 10 * (m / D) ≤ m :=
          (Nat.mul_le_mul_right _ hD10).trans (by rw [mul_comm]; exact Nat.div_mul_le_self m D)
        omega
      have h1 : G (m - t) ξ ≤ M_G G (m / D) :=
        (G_le_M_G (by have : 1 ≤ m / D := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega); omega) hξ).trans
          (M_G_antitone hG hmbot_le)
      exact h1.trans (by rw [pow_zero]; nlinarith only [M_G_nonneg hG (m / D), hε₂_nonneg])
    | succ j ih =>
      intro t ht ξ hξ
      have hm'_lo : m - m / (2 * D) ≤ m - t := by omega
      have hm'_hi : m - t ≤ m := Nat.sub_le m t
      have hmt_ge4 : 4 ≤ m - t := by
        have hdiv1 : m / (2 * D) ≤ m / D := Nat.div_le_div_left (by omega) (by omega)
        have hdiv2 : 10 * (m / D) ≤ m :=
          (Nat.mul_le_mul_right _ hD10).trans (by rw [mul_comm]; exact Nat.div_mul_le_self m D)
        omega
      by_cases hfar : isFarQ 3 (m - t) ξ
      · have hsub0 : G (m - t) ξ ≤ (1 - ηQ 3 (1 / 2)) * ((r_base ^ j + ε₂) * M_G G (m / D)) :=
          G_two_step_far_le_sub hG (by omega) hξ hfar (fun η hη => by
            have hsub : m - t - 2 = m - (t + 2) := by omega
            have ht2 : t + 2 + j * (K_thr + 4) ≤ m / (2 * D) := by rw [Nat.succ_mul] at ht; omega
            have hih := ih (t + 2) ht2; rw [← hsub] at hih; exact hih η hη)
        have hle : (1 - ηQ 3 (1 / 2)) * ((r_base ^ j + ε₂) * M_G G (m / D)) ≤
            (r_base ^ (j + 1) + ε₂) * M_G G (m / D) := by
          have h2 : r_base * (r_base ^ j + ε₂) ≤ r_base ^ (j + 1) + ε₂ := by rw [pow_succ']; nlinarith only [hr_base_lt1, hε₂_nonneg]
          have h3 : (1 - ηQ 3 (1 / 2)) * (r_base ^ j + ε₂) ≤ r_base * (r_base ^ j + ε₂) :=
            mul_le_mul_of_nonneg_right h1subη_le (add_nonneg (pow_nonneg hr_base_pos.le j) hε₂_nonneg)
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h3.trans h2) (M_G_nonneg hG (m / D))
        exact hsub0.trans hle
      · obtain ⟨u, hu0, hu4q, huy⟩ := signed_rep_of_not_isFarQ odd_three (by omega) (by omega) hξ hfar
        set K : ℕ := u.natAbs.factorization 2
        by_cases hK : K ≤ K_thr
        · have hm'_ge : K + 4 ≤ m - t := by
            have hK4 : K_thr + 4 ≤ m / (2 * D) := by
              have : 1 * (K_thr + 4) ≤ (j + 1) * (K_thr + 4) := Nat.mul_le_mul_right _ (by omega); omega
            have hdiv1 : 2 * (m / (2 * D)) ≤ m :=
              (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2 * D)).trans (Nat.mul_div_le m (2 * D))
            omega
          have hsub1 : G (m - t) ξ ≤ r_sub1 * ((r_base ^ j + ε₂) * M_G G (m / D)) :=
            G_subcase1 hG K (m - t) hm'_ge ξ hξ u hu0 hu4q huy rfl
              ((r_base ^ j + ε₂) * M_G G (m / D))
              (mul_nonneg (add_nonneg (pow_nonneg hr_base_pos.le j) hε₂_nonneg) (M_G_nonneg hG (m / D)))
              (fun n hn1 hn2 η hη => by
                set t' := m - n
                have ht'eq : m - t' = n := by dsimp only [t']; omega
                have ht'_le : t' + j * (K_thr + 4) ≤ m / (2 * D) := by rw [Nat.succ_mul] at ht; dsimp only [t'] at *; omega
                have hih := ih t' ht'_le; rw [ht'eq] at hih; exact hih η hη)
          rw [← mul_assoc] at hsub1
          exact hsub1.trans (mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right hrsub1_le (add_nonneg (pow_nonneg hr_base_pos.le j) hε₂_nonneg)).trans
              (by rw [pow_succ']; nlinarith only [hr_base_lt1, hε₂_nonneg])) (M_G_nonneg hG (m / D)))
        · push Not at hK
          have h2Km : 2 ^ K < 3 ^ m := by
            have h2K_le_u : 2 ^ K ≤ u.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hu0) (Nat.ordProj_dvd u.natAbs 2)
            have hqm_mono : 3 ^ (m - t) ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m t)
            omega
          have hL_ge : L_min ≤ Nat.log 2 K / C_L := hLmin_Kthr.trans (Nat.div_le_div_right (Nat.log_mono_right hK.le))
          have hsub2 := hsubcase2 hm_2D hm'_lo hm'_hi hξ hu0 hu4q huy rfl hL_ge (hL_small_all K h2Km)
          have hpow_le : r_base ^ (Nat.log 2 K / C_L) ≤ r_base ^ (Nat.log 2 K_thr / C_L) :=
            pow_le_pow_of_le_one hr_base_pos.le hr_base_lt1.le (Nat.div_le_div_right (Nat.log_mono_right hK.le))
          have h1 : 4 * r_base ^ (Nat.log 2 K / C_L) * M_G G (m / D) ≤ ε₂ * M_G G (m / D) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) (M_G_nonneg hG (m / D))
          have h2 : ε₂ * M_G G (m / D) ≤ (r_base ^ (j + 1) + ε₂) * M_G G (m / D) :=
            mul_le_mul_of_nonneg_right (by linarith only [pow_nonneg hr_base_pos.le (j + 1)]) (M_G_nonneg hG (m / D))
          exact hsub2.trans (h1.trans h2)
  have hJ_depth : 0 + J * (K_thr + 4) ≤ m / (2 * D) := by
    have hKthr_le : K_thr ≤ 2 ^ (b / 4 + 2) := by
      have hs1 : Nat.sqrt m ≤ 2 ^ (b / 2 + 1) := (Nat.sqrt_lt'.mpr (by
        calc m < 2 ^ (b + 1) := hm_lt
          _ ≤ 2 ^ (2 * (b / 2 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = (2 ^ (b / 2 + 1)) ^ 2 := by rw [sq, ← pow_add]; congr 1; omega)).le
      exact (Nat.sqrt_lt'.mpr (by
        calc Nat.sqrt m ≤ 2 ^ (b / 2 + 1) := hs1
          _ < 2 ^ (b / 2 + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
          _ ≤ 2 ^ (2 * (b / 4 + 2)) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = (2 ^ (b / 4 + 2)) ^ 2 := by rw [sq, ← pow_add]; congr 1; omega)).le
    have h4_le : 4 ≤ 2 ^ (b / 4 + 2) := (by norm_num : 4 = 2 ^ 2).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hmul : 2 * D * (b * (K_thr + 4)) ≤ m := by
      have hprod1 : 2 * D * b ≤ 2 ^ (b / 2 + 4) := by
        have h1 : 2 * D * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
        have h2 : b * b ≤ 2 ^ (b / 4 + 2) * 2 ^ (b / 4 + 2) := Nat.mul_le_mul hb_le_qpow hb_le_qpow
        exact (h1.trans h2).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
      have hprod2 : K_thr + 4 ≤ 2 ^ (b / 4 + 3) := by
        have h2p : 2 ^ (b / 4 + 3) = 2 * 2 ^ (b / 4 + 2) := by rw [pow_succ']
        omega
      calc 2 * D * (b * (K_thr + 4)) = (2 * D * b) * (K_thr + 4) := by ring
        _ ≤ 2 ^ (b / 2 + 4) * 2 ^ (b / 4 + 3) := Nat.mul_le_mul hprod1 hprod2
        _ = 2 ^ (b / 2 + 4 + (b / 4 + 3)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ m := h2b_le
    rw [zero_add]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by dsimp only [J]; rw [mul_comm]; exact hmul)
  refine M_G_le_of_forall (by omega) fun ξ hξ => ?_
  have hJ_bound : G m ξ ≤ (r_base ^ J + ε₂) * M_G G (m / D) := by
    have := hstage J 0 hJ_depth (cast (by simp) ξ) (by simpa using hξ); simpa using this
  have hlogm_le : Real.log (m : ℝ) / Real.log 2 ≤ (J : ℝ) + 1 := by
    rw [div_le_iff₀ hlog2]
    have h1 := Real.log_lt_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hm_lt : (m : ℝ) < (2 : ℝ) ^ (J + 1))
    rw [Real.log_pow] at h1; push_cast at h1; linarith only [h1]
  have hexp_ge : Real.log (m : ℝ) / (5 * (C_L : ℝ) * Real.log 2) ≤ ((Nat.log 2 K_thr / C_L : ℕ) : ℝ) + 2 := by
    have hJ_real : (J : ℝ) ≤ 4 * (Nat.log 2 K_thr : ℝ) + 4 := by exact_mod_cast hlogKthr_ge
    have hdiv_real : (Nat.log 2 K_thr : ℝ) ≤ (C_L : ℝ) * ((Nat.log 2 K_thr / C_L : ℕ) : ℝ) + (C_L : ℝ) := by
      have : Nat.log 2 K_thr ≤ C_L * (Nat.log 2 K_thr / C_L) + C_L := by
        have := Nat.div_add_mod (Nat.log 2 K_thr) C_L
        have := Nat.mod_lt (Nat.log 2 K_thr) (by omega : 0 < C_L); omega
      exact_mod_cast this
    have hCL_ge1 : (1 : ℝ) ≤ (C_L : ℝ) := by exact_mod_cast hCL_pos
    rw [div_le_iff₀ (by positivity)]
    have h1 : Real.log (m : ℝ) ≤ ((J : ℝ) + 1) * Real.log 2 := (div_le_iff₀ hlog2).mp hlogm_le
    have h2 : (J : ℝ) + 1 ≤ 5 * (C_L : ℝ) * (((Nat.log 2 K_thr / C_L : ℕ) : ℝ) + 2) := by
      have hK_nn : (0 : ℝ) ≤ ((Nat.log 2 K_thr / C_L : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [hJ_real, hdiv_real, hCL_ge1, hK_nn]
    linarith only [h1, mul_le_mul_of_nonneg_right h2 hlog2.le]
  have hr_exp : r_base ^ (Nat.log 2 K_thr / C_L) ≤ r_base⁻¹ ^ 2 * Real.exp (-c_star * Real.log (m : ℝ)) := by
    have hrhs : Real.exp (-c_star * Real.log (m : ℝ)) =
        Real.exp ((Real.log (m : ℝ) / (5 * (C_L : ℝ) * Real.log 2)) * Real.log r_base) := by
      congr 1; dsimp only [c_star]; ring
    rw [hrhs, show r_base ^ (Nat.log 2 K_thr / C_L) = Real.exp (((Nat.log 2 K_thr / C_L : ℕ) : ℝ) * Real.log r_base) by
        rw [Real.exp_nat_mul, Real.exp_log hr_base_pos],
      show r_base⁻¹ ^ 2 = Real.exp (-2 * Real.log r_base) by
        rw [inv_pow, show (-2 : ℝ) * Real.log r_base = -((2 : ℕ) * Real.log r_base) by push_cast; ring,
          Real.exp_neg, Real.exp_nat_mul, Real.exp_log hr_base_pos],
      ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith only [hexp_ge, hlogr_neg])
  have hrJ_le : r_base ^ J ≤ r_base ^ (Nat.log 2 K_thr / C_L) :=
    pow_le_pow_of_le_one hr_base_pos.le hr_base_lt1.le
      ((Nat.div_le_self _ _).trans (Nat.log_mono_right ((Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _))))
  exact hJ_bound.trans (mul_le_mul_of_nonneg_right (by dsimp only [C₁, ε₂]; linarith only [hrJ_le, hr_exp]) (M_G_nonneg hG (m / D)))

/-- **Axiomatic `q = 3, ρ = 1/2` Uniform Super-Polynomial Decay (`theorem_axiomatic_syr3_superpoly_decay`):**
    For EVERY `A : ℕ`, there exists `C > 0` (UNIFORM over ALL `IsSyr3FK` families `G`, in particular
    100% uniform over all real phases `θ : ℝ`!) such that `G m ξ ≤ C / m^A` for all `m ≥ 1` and `3 ∤ ξ`. -/
theorem theorem_axiomatic_syr3_superpoly_decay (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : (m : ℕ) → ZMod (3 ^ m) → ℝ), IsSyr3FK G →
        ∀ m : ℕ, 1 ≤ m → ∀ ξ : ZMod (3 ^ m), ¬ 3 ∣ ξ.val →
          G m ξ ≤ C / (m : ℝ) ^ A := by
  obtain ⟨D, B_min, C₁, c_star, hD10, hC₁, hc_star, hblock⟩ := G_block_contraction
  set c₁ : ℝ := c_star / 2
  have hc₁ : 0 < c₁ := half_pos hc_star
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, B_min ≤ Nat.log 2 N₁ := ⟨2 ^ B_min, by rw [Nat.log_pow (by decide : 1 < 2)]⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp (Real.log (max C₁ 1) / c₁))
  set M₀ : ℕ := max (max N₁ (2 * D)) N₀
  have hM₀_log : B_min ≤ Nat.log 2 M₀ := hN₁.trans (Nat.log_mono_right ((le_max_left _ _).trans (le_max_left _ _)))
  have hM₀_2D : 2 * D ≤ M₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hM₀_N₀ : N₀ ≤ M₀ := le_max_right _ _
  set a : ℝ := Real.log (2 * (D : ℝ))
  have ha_pos : 0 < a := Real.log_pos (by
    have hD10r : (10 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD10
    linarith)
  set c_qp : ℝ := c₁ / (2 * a)
  have hc_qp : 0 < c_qp := div_pos hc₁ (by positivity)
  set C₀ : ℝ := Real.exp (c_qp * (Real.log (M₀ : ℝ)) ^ 2)
  have hC₀_pos : 0 < C₀ := Real.exp_pos _
  set C : ℝ := max 1 (C₀ * Real.exp ((A : ℝ) ^ 2 / (4 * c_qp)))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun G hG m hm ξ hξ => ?_⟩
  have hM_bound : ∀ n : ℕ, 2 ≤ n → M_G G n ≤ C₀ * Real.exp (-c_qp * (Real.log (n : ℝ)) ^ 2) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn2
      by_cases hbig : M₀ ≤ n
      · have hn'_ge2 : 2 ≤ n / D := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hih := ih (n / D) (Nat.div_lt_self (by omega) (by omega)) hn'_ge2
        have hb := hblock G hG n (hM₀_log.trans (Nat.log_mono_right hbig))
        have hC_kill : C₁ * Real.exp (-c₁ * Real.log (n : ℝ)) ≤ 1 := by
          have hn_gt : Real.exp (Real.log (max C₁ 1) / c₁) < (n : ℝ) :=
            lt_of_lt_of_le hN₀ (by exact_mod_cast (hM₀_N₀.trans hbig))
          have hlog_gt : Real.log (max C₁ 1) / c₁ < Real.log (n : ℝ) := by
            have := Real.log_lt_log (Real.exp_pos _) hn_gt; rwa [Real.log_exp] at this
          have hmul : Real.log (max C₁ 1) < c₁ * Real.log (n : ℝ) := by linarith [(div_lt_iff₀ hc₁).mp hlog_gt]
          have hC_le : C₁ ≤ Real.exp (c₁ * Real.log (n : ℝ)) :=
            (le_max_left C₁ 1).trans (by
              have h := Real.exp_le_exp.mpr hmul.le
              rwa [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right C₁ 1))] at h)
          have h1 := mul_le_mul_of_nonneg_right hC_le (Real.exp_pos (-c₁ * Real.log (n : ℝ))).le
          rwa [← Real.exp_add, show c₁ * Real.log (n : ℝ) + -c₁ * Real.log (n : ℝ) = 0 by ring, Real.exp_zero] at h1
        have hstep : M_G G n ≤ Real.exp (-c₁ * Real.log (n : ℝ)) * M_G G (n / D) := by
          have hsplit_exp : C₁ * Real.exp (-c_star * Real.log (n : ℝ)) =
              (C₁ * Real.exp (-c₁ * Real.log (n : ℝ))) * Real.exp (-c₁ * Real.log (n : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [c₁]; ring
          rw [hsplit_exp] at hb
          exact hb.trans (by
            calc _ ≤ 1 * Real.exp (-c₁ * Real.log (n : ℝ)) * M_G G (n / D) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_kill (Real.exp_pos _).le) (M_G_nonneg hG _)
              _ = _ := by rw [one_mul])
        have hlog_ge : Real.log (n : ℝ) - a ≤ Real.log ((n / D : ℕ) : ℝ) := by
          have hn2D : (n : ℝ) / (2 * (D : ℝ)) ≤ ((n / D : ℕ) : ℝ) := by
            have hnat : n ≤ (n / D) * (2 * D) := by
              have hdm := Nat.div_add_mod n D
              have hmod := Nat.mod_lt n (by omega : 0 < D)
              have hge1 : 1 ≤ n / D := by omega
              nlinarith
            rw [div_le_iff₀ (by positivity)]; exact_mod_cast hnat
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have h1 := Real.log_le_log (by positivity) hn2D; rwa [Real.log_div hn_pos.ne' (by positivity)] at h1
        have hdiff_nn : 0 ≤ Real.log (n : ℝ) - a := by
          have := Real.log_le_log (by positivity) (by exact_mod_cast (hM₀_2D.trans hbig) : (2 * (D : ℝ)) ≤ (n : ℝ))
          dsimp only [a]; linarith
        have hsq_le := pow_le_pow_left₀ hdiff_nn hlog_ge 2
        have hexp_le : -c₁ * Real.log (n : ℝ) + -c_qp * (Real.log ((n / D : ℕ) : ℝ)) ^ 2 ≤
            -c_qp * (Real.log (n : ℝ)) ^ 2 := by
          have h2a : 2 * a * c_qp = c₁ := by dsimp only [c_qp]; field_simp [ha_pos.ne']
          nlinarith [sq_nonneg a]
        calc M_G G n ≤ Real.exp (-c₁ * Real.log (n : ℝ)) * M_G G (n / D) := hstep
          _ ≤ Real.exp (-c₁ * Real.log (n : ℝ)) * (C₀ * Real.exp (-c_qp * (Real.log ((n / D : ℕ) : ℝ)) ^ 2)) :=
              mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
          _ = C₀ * Real.exp (-c₁ * Real.log (n : ℝ) + -c_qp * (Real.log ((n / D : ℕ) : ℝ)) ^ 2) := by rw [Real.exp_add]; ring
          _ ≤ C₀ * Real.exp (-c_qp * (Real.log (n : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hC₀_pos.le
      · push Not at hbig
        have hsq_le : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (M₀ : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
            (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hbig.le)) 2
        exact (M_G_le_one hG n).trans (by dsimp only [C₀]; rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith))
  by_cases hm1 : m = 1
  · subst hm1; simp only [Nat.cast_one, one_pow, div_one]
    exact (hG.le_one 1 ξ).trans (le_max_left _ _)
  · have hm2 : 2 ≤ m := by omega
    have h1 := (G_le_M_G hm hξ).trans (hM_bound m hm2)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hsq_comp : -c_qp * (Real.log (m : ℝ)) ^ 2 ≤ (A : ℝ) ^ 2 / (4 * c_qp) - (A : ℝ) * Real.log (m : ℝ) := by
      have hid : (A : ℝ) ^ 2 / (4 * c_qp) - (A : ℝ) * Real.log (m : ℝ) - (-c_qp * (Real.log (m : ℝ)) ^ 2) =
          (2 * c_qp * Real.log (m : ℝ) - (A : ℝ)) ^ 2 / (4 * c_qp) := by field_simp [hc_qp.ne']; ring
      linarith [div_nonneg (sq_nonneg (2 * c_qp * Real.log (m : ℝ) - (A : ℝ))) (by linarith : (0 : ℝ) ≤ 4 * c_qp)]
    have hexp_mA : Real.exp (-(A : ℝ) * Real.log (m : ℝ)) = ((m : ℝ) ^ A)⁻¹ := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hm_pos]
    calc G m ξ ≤ C₀ * Real.exp (-c_qp * (Real.log (m : ℝ)) ^ 2) := h1
      _ ≤ C₀ * Real.exp ((A : ℝ) ^ 2 / (4 * c_qp) + -(A : ℝ) * Real.log (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC₀_pos.le
      _ = (C₀ * Real.exp ((A : ℝ) ^ 2 / (4 * c_qp))) / (m : ℝ) ^ A := by
          rw [Real.exp_add, hexp_mA, div_eq_mul_inv]; ring
      _ ≤ C / (m : ℝ) ^ A := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ### Part 3B: Exact 0-Indexed Word Numerator `wordNum3`, Phased & Sliced Transforms, & Discrete Fourier Inversion -/

/-- Exact 0-indexed Syracuse numerator `c_r(w) = ∑_{j=0}^{r-1} 3^j * 2^{S_r(w) - S_{j+1}(w)}`,
    defined recursively on `Fin.init` + `Fin.last` to match `pairPathRel` identically! -/
def wordNum3 : {r : ℕ} → (Fin r → ℕ) → ℕ
  | 0, _ => 0
  | r + 1, w => 2 ^ (w (Fin.last r) + 1) * wordNum3 (Fin.init w) + 3 ^ r

lemma wordNum3_zero (w : Fin 0 → ℕ) : wordNum3 w = 0 := rfl

lemma wordNum3_snoc {r : ℕ} (w : Fin r → ℕ) (a : ℕ) :
    wordNum3 (Fin.snoc w a) = 2 ^ (a + 1) * wordNum3 w + 3 ^ r := by
  simp only [wordNum3, Fin.init_snoc, Fin.snoc_last]

lemma wordNum3_cons {r : ℕ} (a : ℕ) (w : Fin r → ℕ) :
    wordNum3 (Fin.cons a w) = 2 ^ wordSum0 w + 3 * wordNum3 w := by
  induction r with
  | zero =>
    have hw : w = Fin.elim0 := funext fun i => i.elim0
    subst hw
    have h0 : wordSum0 (Fin.elim0 : Fin 0 → ℕ) = 0 := by unfold wordSum0; simp
    simp only [wordNum3, h0, pow_zero, mul_zero, add_zero, zero_add]
  | succ r ih =>
    have hw : w = Fin.snoc (Fin.init w) (w (Fin.last r)) := (Fin.snoc_init_self w).symm
    have hcons_snoc : Fin.cons (α := fun _ => ℕ) a (Fin.snoc (α := fun _ => ℕ) (Fin.init w) (w (Fin.last r))) =
        Fin.snoc (α := fun _ => ℕ) (Fin.cons (α := fun _ => ℕ) a (Fin.init w)) (w (Fin.last r)) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero, show (0 : Fin (r + 1 + 1)) = (0 : Fin (r + 1)).castSucc by rfl,
            Fin.snoc_castSucc, Fin.cons_zero]
      · refine Fin.lastCases ?_ (fun k => ?_) j
        · rw [Fin.cons_succ, Fin.snoc_last,
              show (Fin.last r).succ = Fin.last (r + 1) by rfl, Fin.snoc_last]
        · rw [Fin.cons_succ, Fin.snoc_castSucc,
              show k.castSucc.succ = k.succ.castSucc by rfl, Fin.snoc_castSucc, Fin.cons_succ]
    conv_lhs => rw [hw, hcons_snoc, wordNum3_snoc, ih (Fin.init w)]
    conv_rhs => rw [hw, wordSum0_fin_snoc, wordNum3_snoc]
    rw [pow_add, pow_succ']; ring

lemma wordNum3_append {r q : ℕ} (u : Fin r → ℕ) (v : Fin q → ℕ) :
    wordNum3 (wordAppend u v) = 2 ^ wordSum0 v * wordNum3 u + 3 ^ r * wordNum3 v := by
  induction q with
  | zero =>
    have hv : v = Fin.elim0 := funext fun i => i.elim0
    subst hv
    have happ : wordAppend u (Fin.elim0 : Fin 0 → ℕ) = u := by
      ext i; simp [wordAppend]
    have h0 : wordSum0 (Fin.elim0 : Fin 0 → ℕ) = 0 := by unfold wordSum0; simp
    rw [happ, h0, wordNum3_zero]; simp
  | succ q ih =>
    have hv : v = Fin.snoc (Fin.init v) (v (Fin.last q)) := (Fin.snoc_init_self v).symm
    have happ_snoc : wordAppend u (Fin.snoc (α := fun _ => ℕ) (Fin.init v) (v (Fin.last q))) =
        Fin.snoc (α := fun _ => ℕ) (wordAppend u (Fin.init v)) (v (Fin.last q)) := by
      ext i
      change Fin.append u (Fin.snoc (α := fun _ => ℕ) (Fin.init v) (v (Fin.last q))) i =
        Fin.snoc (α := fun _ => ℕ) (Fin.append u (Fin.init v)) (v (Fin.last q)) i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left,
            show Fin.castAdd (q + 1) j = (Fin.castAdd q j).castSucc by ext; simp,
            Fin.snoc_castSucc, Fin.append_left]
      · rw [Fin.append_right]
        refine Fin.lastCases ?_ (fun k => ?_) j
        · rw [Fin.snoc_last,
              show Fin.natAdd r (Fin.last q) = Fin.last (r + q) by ext; simp, Fin.snoc_last]
        · rw [Fin.snoc_castSucc,
              show Fin.natAdd r k.castSucc = (Fin.natAdd r k).castSucc by ext; simp,
              Fin.snoc_castSucc, Fin.append_right]
    conv_lhs => rw [hv, happ_snoc, wordNum3_snoc, ih (Fin.init v)]
    conv_rhs => rw [hv, wordSum0_fin_snoc, wordNum3_snoc]
    simp only [pow_add, pow_one]; ring

lemma wordSum0_wordAppend {r q : ℕ} (u : Fin r → ℕ) (v : Fin q → ℕ) :
    wordSum0 (wordAppend u v) = wordSum0 u + wordSum0 v := by
  have h := wordSum0_split (wordAppend u v)
  have h1 : wordPrefix (wordAppend u v) = u := by ext i; simp [wordPrefix, wordAppend, Fin.append_left]
  have h2 : wordSuffix (wordAppend u v) = v := by ext i; simp [wordSuffix, wordAppend, Fin.append_right]
  rwa [h1, h2] at h

/-- Modular `3^M` residue `wordRes3 M w = wordNum3 w * 2^{-wordSum0 w} : ZMod (3^M)`. -/
def wordRes3 (M : ℕ) {r : ℕ} (w : Fin r → ℕ) : ZMod (3 ^ M) :=
  (wordNum3 w : ZMod (3 ^ M)) * invTwo (3 ^ M) ^ wordSum0 w

lemma wordRes3_zero (M : ℕ) (w : Fin 0 → ℕ) : wordRes3 M w = 0 := by
  simp [wordRes3, wordNum3_zero]

lemma wordRes3_cons (M : ℕ) {r : ℕ} (a : ℕ) (w : Fin r → ℕ) :
    wordRes3 M (Fin.cons a w) = invTwo (3 ^ M) ^ (a + 1) * (1 + 3 * wordRes3 M w) := by
  unfold wordRes3
  have hsum : wordSum0 (Fin.cons a w) = (a + 1) + wordSum0 w := by
    unfold wordSum0; rw [Fin.sum_univ_succ]; simp
  rw [wordNum3_cons, hsum, pow_add]
  push_cast
  have hc := pow_two_mul_pow_invTwo_qpow odd_three M (wordSum0 w)
  calc ((2 : ZMod (3 ^ M)) ^ wordSum0 w + 3 * (wordNum3 w : ZMod (3 ^ M))) *
        (invTwo (3 ^ M) ^ (a + 1) * invTwo (3 ^ M) ^ wordSum0 w)
      = invTwo (3 ^ M) ^ (a + 1) *
        (((2 : ZMod (3 ^ M)) ^ wordSum0 w * invTwo (3 ^ M) ^ wordSum0 w) +
          3 * ((wordNum3 w : ZMod (3 ^ M)) * invTwo (3 ^ M) ^ wordSum0 w)) := by ring
    _ = _ := by rw [hc]

lemma wordRes3_append (M : ℕ) {r q : ℕ} (u : Fin r → ℕ) (v : Fin q → ℕ) :
    wordRes3 M (wordAppend u v) =
      wordRes3 M u + (3 : ZMod (3 ^ M)) ^ r * invTwo (3 ^ M) ^ wordSum0 u * wordRes3 M v := by
  unfold wordRes3
  rw [wordNum3_append, wordSum0_wordAppend, pow_add]
  push_cast
  have hc := pow_two_mul_pow_invTwo_qpow odd_three M (wordSum0 v)
  calc ((2 : ZMod (3 ^ M)) ^ wordSum0 v * (wordNum3 u : ZMod (3 ^ M)) +
        (3 : ZMod (3 ^ M)) ^ r * (wordNum3 v : ZMod (3 ^ M))) *
        (invTwo (3 ^ M) ^ wordSum0 u * invTwo (3 ^ M) ^ wordSum0 v)
      = ((2 : ZMod (3 ^ M)) ^ wordSum0 v * invTwo (3 ^ M) ^ wordSum0 v) *
          ((wordNum3 u : ZMod (3 ^ M)) * invTwo (3 ^ M) ^ wordSum0 u) +
        (3 : ZMod (3 ^ M)) ^ r * invTwo (3 ^ M) ^ wordSum0 u *
          ((wordNum3 v : ZMod (3 ^ M)) * invTwo (3 ^ M) ^ wordSum0 v) := by ring
    _ = _ := by rw [hc, one_mul]

/-- Disambiguated alias for `eReal (t) = exp(2 π i t)` from Wave 250 / 252. -/
private noncomputable abbrev eR (t : ℝ) : ℂ := Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal t

/-- Phased `q`-step Syracuse Fourier transform at modulus `3^(q + 1)`. -/
noncomputable def syrHatPhased (θ : ℝ) (q : ℕ) (ξ : ZMod (3 ^ (q + 1))) : ℂ :=
  ∑' w : Fin q → ℕ,
    ((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eR (θ * (wordSum0 w : ℝ)) *
      eQ 3 (q + 1) (ξ * wordRes3 (q + 1) w)

/-- Fixed-sum `q`-step Syracuse slice Fourier transform at modulus `3^(q + 1)`. -/
noncomputable def syrSliceHat (q B₂ : ℕ) (ξ : ZMod (3 ^ (q + 1))) : ℂ :=
  ∑' w : Fin q → ℕ,
    if wordSum0 w = B₂ then
      ((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eQ 3 (q + 1) (ξ * wordRes3 (q + 1) w)
    else 0

private lemma summable_syrHatPhased_term (θ : ℝ) (q : ℕ) (ξ : ZMod (3 ^ (q + 1))) :
    Summable (fun w : Fin q → ℕ =>
      ((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eR (θ * (wordSum0 w : ℝ)) *
        eQ 3 (q + 1) (ξ * wordRes3 (q + 1) w)) := by
  refine Summable.of_norm_bounded (g := fun w : Fin q → ℕ => ((2 : ℝ) ^ wordSum0 w)⁻¹)
    (summable_and_tsum_inv_pow_wordSum0 (s := 2) (by norm_num) q).1 fun w => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_eReal, norm_eQ, mul_one, mul_one]

lemma norm_syrHatPhased_le_one (θ : ℝ) (q : ℕ) (ξ : ZMod (3 ^ (q + 1))) :
    ‖syrHatPhased θ q ξ‖ ≤ 1 := by
  have hs := summable_and_tsum_inv_pow_wordSum0 (s := 2) (by norm_num) q
  have h1 : ‖syrHatPhased θ q ξ‖ ≤ ∑' w : Fin q → ℕ,
      ‖((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eR (θ * (wordSum0 w : ℝ)) *
        eQ 3 (q + 1) (ξ * wordRes3 (q + 1) w)‖ :=
    norm_tsum_le_tsum_norm (summable_syrHatPhased_term θ q ξ).norm
  have h2 : (∑' w : Fin q → ℕ,
      ‖((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eR (θ * (wordSum0 w : ℝ)) *
        eQ 3 (q + 1) (ξ * wordRes3 (q + 1) w)‖) = ∑' w : Fin q → ℕ, ((2 : ℝ) ^ wordSum0 w)⁻¹ :=
    tsum_congr fun w => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          norm_eReal, norm_eQ, mul_one, mul_one]
  rw [h2, hs.2] at h1
  norm_num at h1; exact h1

private lemma eQ_three_mul_wordRes3 {m r : ℕ} (ξ : ZMod (3 ^ (m + 1))) (w : Fin r → ℕ) :
    eQ 3 (m + 1) (3 * ξ * wordRes3 (m + 1) w) =
      eQ 3 m (projHom 3 (Nat.le_succ m) ξ * wordRes3 m w) := by
  have hcast : (3 : ZMod (3 ^ (m + 1))) * ξ * wordRes3 (m + 1) w =
      ((3 : ℕ) : ZMod (3 ^ (m + 1))) * (ξ * wordRes3 (m + 1) w) := by simp [Nat.cast_ofNat]; ring
  rw [hcast, eQ_q_mul]
  congr 1
  unfold wordRes3
  rw [map_mul, map_mul, map_natCast, map_pow, projHom_invTwo odd_three]

lemma syrHatPhased_succ (θ : ℝ) (q : ℕ) (ξ : ZMod (3 ^ (q + 2))) :
    syrHatPhased θ (q + 1) ξ =
      ∑' a : ℕ, (geomBiased (1 / 2) a : ℂ) * eR (θ * ((a + 1 : ℕ) : ℝ)) *
        eQ 3 (q + 2) (ξ * invTwo (3 ^ (q + 2)) ^ (a + 1)) *
        syrHatPhased θ q (shiftFreqQ 3 (q + 1) (Nat.le_succ (q + 1)) ξ (a + 1)) := by
  let e := Fin.consEquiv (fun _ : Fin (q + 1) => ℕ)
  unfold syrHatPhased
  rw [← e.tsum_eq]
  have hs_e : Summable (fun p : ℕ × (Fin q → ℕ) =>
      ((((2 : ℝ) ^ wordSum0 (e p))⁻¹ : ℝ) : ℂ) * eR (θ * (wordSum0 (e p) : ℝ)) *
        eQ 3 (q + 2) (ξ * wordRes3 (q + 2) (e p))) :=
    (e.summable_iff (f := fun w : Fin (q + 1) → ℕ =>
      ((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eR (θ * (wordSum0 w : ℝ)) *
        eQ 3 (q + 2) (ξ * wordRes3 (q + 2) w))).mpr (summable_syrHatPhased_term θ (q + 1) ξ)
  rw [hs_e.tsum_prod]
  refine tsum_congr fun a => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun w => ?_
  change ((((2 : ℝ) ^ wordSum0 (Fin.cons a w))⁻¹ : ℝ) : ℂ) *
      eR (θ * (wordSum0 (Fin.cons a w) : ℝ)) *
      eQ 3 (q + 2) (ξ * wordRes3 (q + 2) (Fin.cons a w)) = _
  have hsum : wordSum0 (Fin.cons a w) = (a + 1) + wordSum0 w := by
    unfold wordSum0; rw [Fin.sum_univ_succ]; simp
  have hgeom : geomBiased (1 / 2) a = ((2 : ℝ) ^ (a + 1))⁻¹ := by
    unfold geomBiased; rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, inv_pow, pow_succ']; ring
  have hpow : ((((2 : ℝ) ^ wordSum0 (Fin.cons a w))⁻¹ : ℝ) : ℂ) =
      (geomBiased (1 / 2) a : ℂ) * ((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) := by
    rw [hsum, pow_add, mul_inv, hgeom]; push_cast; rfl
  have hph : eR (θ * (wordSum0 (Fin.cons a w) : ℝ)) =
      eR (θ * ((a + 1 : ℕ) : ℝ)) * eR (θ * (wordSum0 w : ℝ)) := by
    rw [hsum, Nat.cast_add, mul_add]; exact eReal_add _ _
  have heq_char : eQ 3 (q + 2) (ξ * wordRes3 (q + 2) (Fin.cons a w)) =
      eQ 3 (q + 2) (ξ * invTwo (3 ^ (q + 2)) ^ (a + 1)) *
      eQ 3 (q + 1) (shiftFreqQ 3 (q + 1) (Nat.le_succ (q + 1)) ξ (a + 1) * wordRes3 (q + 1) w) := by
    rw [wordRes3_cons]
    have hmul : ξ * (invTwo (3 ^ (q + 2)) ^ (a + 1) * (1 + 3 * wordRes3 (q + 2) w)) =
        ξ * invTwo (3 ^ (q + 2)) ^ (a + 1) + 3 * (ξ * invTwo (3 ^ (q + 2)) ^ (a + 1)) * wordRes3 (q + 2) w := by
      ring
    rw [hmul, eQ_add, eQ_three_mul_wordRes3]
    congr 2
    unfold shiftFreqQ
    rw [map_mul, map_pow, projHom_invTwo odd_three]
  rw [hpow, hph, heq_char]; ring

lemma norm_syrHatPhased_one_step_le (θ : ℝ) (q : ℕ) (ξ : ZMod (3 ^ (q + 2))) :
    ‖syrHatPhased θ (q + 1) ξ‖ ≤
      ∑' a : ℕ, geomBiased (1 / 2) a *
        ‖syrHatPhased θ q (shiftFreqQ 3 (q + 1) (Nat.le_succ (q + 1)) ξ (a + 1))‖ := by
  rw [syrHatPhased_succ]
  have hs : Summable (fun a : ℕ =>
      ‖(geomBiased (1 / 2) a : ℂ) * eR (θ * ((a + 1 : ℕ) : ℝ)) *
        eQ 3 (q + 2) (ξ * invTwo (3 ^ (q + 2)) ^ (a + 1)) *
        syrHatPhased θ q (shiftFreqQ 3 (q + 1) (Nat.le_succ (q + 1)) ξ (a + 1))‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_)
      (summable_geomBiased half_pos_s3 half_lt_one_s3)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 a),
        norm_eReal, norm_eQ, mul_one, mul_one]
    exact mul_le_of_le_one_right (geomBiased_nonneg half_pos_s3 half_lt_one_s3 a)
      (norm_syrHatPhased_le_one θ q _)
  refine (norm_tsum_le_tsum_norm hs).trans (le_of_eq (tsum_congr fun a => ?_))
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 a),
      norm_eReal, norm_eQ, mul_one, mul_one]

/-- Exact `(0, 1)`-vs-`(1, 0)` phase-invariant 2-step cancellation for `syrHatPhased θ`:
    both `(0, 1)` and `(1, 0)` share the IDENTICAL phase `eR (3 * θ)`! -/
lemma norm_syrHatPhased_two_step_le (θ : ℝ) (q : ℕ) (ξ : ZMod (3 ^ (q + 3))) :
    ‖syrHatPhased θ (q + 2) ξ‖ ≤
      ∑' p : ℕ × ℕ, geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 *
        twoStepWeightQ 3 (q + 3) ξ p.1 p.2 *
        ‖syrHatPhased θ q (shiftFreqQ 3 (q + 1) (by omega) ξ (p.1 + p.2 + 2))‖ := by
  let term : ℕ × ℕ → ℂ := fun p =>
    (geomBiased (1 / 2) p.1 : ℂ) * (geomBiased (1 / 2) p.2 : ℂ) *
      eR (θ * ((p.1 + p.2 + 2 : ℕ) : ℝ)) *
      eQ 3 (q + 3) (ξ * invTwo (3 ^ (q + 3)) ^ (p.1 + 1)) *
      eQ 3 (q + 2) (shiftFreqQ 3 (q + 2) (Nat.le_succ (q + 2)) ξ (p.1 + 1) * invTwo (3 ^ (q + 2)) ^ (p.2 + 1)) *
      syrHatPhased θ q (shiftFreqQ 3 (q + 1) (by omega) ξ (p.1 + p.2 + 2))
  have hnorm_term : ∀ p : ℕ × ℕ, ‖term p‖ = geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 *
      ‖syrHatPhased θ q (shiftFreqQ 3 (q + 1) (by omega) ξ (p.1 + p.2 + 2))‖ := by
    intro p; dsimp only [term]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 p.1),
        Real.norm_of_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 p.2),
        norm_eReal, norm_eQ, norm_eQ, mul_one, mul_one, mul_one]
  have hs := summable_geomBiased half_pos_s3 half_lt_one_s3
  have hs2 := Summable.mul_of_nonneg hs hs (geomBiased_nonneg half_pos_s3 half_lt_one_s3)
    (geomBiased_nonneg half_pos_s3 half_lt_one_s3)
  have hsumm_term_norm : Summable (fun p : ℕ × ℕ => ‖term p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => by
        rw [hnorm_term p]
        exact mul_le_of_le_one_right (mul_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _)
          (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _)) (norm_syrHatPhased_le_one θ q _)) hs2
  have hsumm_term : Summable term := hsumm_term_norm.of_norm
  have htwo_eq : syrHatPhased θ (q + 2) ξ = ∑' p : ℕ × ℕ, term p := by
    rw [syrHatPhased_succ, hsumm_term.tsum_prod]
    refine tsum_congr fun a => ?_
    rw [syrHatPhased_succ, ← tsum_mul_left]
    refine tsum_congr fun b => ?_
    dsimp only [term]
    have hph : eR (θ * ((a + 1 : ℕ) : ℝ)) * eR (θ * ((b + 1 : ℕ) : ℝ)) =
        eR (θ * ((a + b + 2 : ℕ) : ℝ)) := by
      rw [show eR (θ * ((a + 1 : ℕ) : ℝ)) * eR (θ * ((b + 1 : ℕ) : ℝ)) =
            eR (θ * ((a + 1 : ℕ) : ℝ) + θ * ((b + 1 : ℕ) : ℝ)) from (eReal_add _ _).symm]
      congr 1; push_cast; ring
    rw [shiftFreqQ_comp odd_three]
    have hsum_ab : a + 1 + (b + 1) = a + b + 2 := by omega
    rw [hsum_ab, ← hph]; ring
  rw [htwo_eq]
  by_cases hfar : isFarQ 3 (q + 3) ξ
  · -- Pair `(0, 1)` and `(1, 0)` share identical phase `eR (3 * θ)` and identical shifted frequency `ξ 3`!
    let pair : Finset (ℕ × ℕ) := {(0, 1), (1, 0)}
    have hsplit : ∑' p : ℕ × ℕ, term p = (term (0, 1) + term (1, 0)) + ∑' p : ℕ × ℕ, if p ∈ pair then 0 else term p := by
      have hs1 : Summable (fun p : ℕ × ℕ => if p ∈ pair then term p else 0) :=
        summable_of_ne_finset_zero (s := pair) (fun p hp => ite_eq_right hp)
      have hs2' : Summable (fun p : ℕ × ℕ => if p ∈ pair then 0 else term p) :=
        Summable.of_norm_bounded (g := fun p => ‖term p‖) hsumm_term_norm
          (fun p => by split_ifs <;> [simp; exact le_rfl])
      have hadd : term = fun p => (if p ∈ pair then term p else 0) + (if p ∈ pair then 0 else term p) := by
        ext p; split_ifs <;> simp
      conv_lhs => rw [hadd]
      rw [hs1.tsum_add hs2', tsum_eq_sum (s := pair) (fun p hp => ite_eq_right hp)]
      have hne : ((0, 1) : ℕ × ℕ) ≠ (1, 0) := by decide
      simp only [pair, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton,
        Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte]
    have hchar_lift : ∀ a b : ℕ,
        eQ 3 (q + 2) (shiftFreqQ 3 (q + 2) (Nat.le_succ (q + 2)) ξ (a + 1) * invTwo (3 ^ (q + 2)) ^ (b + 1)) =
          eQ 3 (q + 3) (3 * ξ * invTwo (3 ^ (q + 3)) ^ (a + b + 2)) := by
      intro a b
      have h1 : (3 : ZMod (3 ^ (q + 3))) * ξ * invTwo (3 ^ (q + 3)) ^ (a + b + 2) =
          ((3 : ℕ) : ZMod (3 ^ (q + 3))) * (ξ * invTwo (3 ^ (q + 3)) ^ (a + 1) * invTwo (3 ^ (q + 3)) ^ (b + 1)) := by
        rw [show a + b + 2 = (a + 1) + (b + 1) by omega, pow_add (invTwo (3 ^ (q + 3))) (a + 1) (b + 1), Nat.cast_ofNat]; ring
      rw [h1, eQ_q_mul]
      congr 1; unfold shiftFreqQ
      rw [map_mul, map_mul, map_pow, map_pow, projHom_invTwo odd_three]
    have hpair_eq : term (0, 1) + term (1, 0) =
        (((1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) : ℝ) : ℂ) * eR (θ * ((3 : ℕ) : ℝ)) *
          eQ 3 (q + 3) (3 * ξ * invTwo (3 ^ (q + 3)) ^ 3) *
          eQ 3 (q + 3) (ξ * invTwo (3 ^ (q + 3)) ^ 2) *
          ((1 : ℂ) + eQ 3 (q + 3) (yFreqQ 3 (q + 3) ξ)) *
          syrHatPhased θ q (shiftFreqQ 3 (q + 1) (by omega) ξ 3) := by
      dsimp only [term]
      rw [hchar_lift 0 1, hchar_lift 1 0]
      have hg01 : (geomBiased (1 / 2) 0 : ℂ) * (geomBiased (1 / 2) 1 : ℂ) =
          (((1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) : ℝ) : ℂ) := by unfold geomBiased; push_cast; ring
      have hg10 : (geomBiased (1 / 2) 1 : ℂ) * (geomBiased (1 / 2) 0 : ℂ) =
          (((1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) : ℝ) : ℂ) := by unfold geomBiased; push_cast; ring
      rw [hg01, hg10]
      have hinv_split : ξ * invTwo (3 ^ (q + 3)) ^ 1 =
          ξ * invTwo (3 ^ (q + 3)) ^ 2 + yFreqQ 3 (q + 3) ξ := by
        unfold yFreqQ shiftFreqQ
        rw [projHom_rfl, pow_one]
        have h2 : (2 : ZMod (3 ^ (q + 3))) * invTwo (3 ^ (q + 3)) ^ 2 = invTwo (3 ^ (q + 3)) := by
          rw [sq, ← mul_assoc, two_mul_invTwo_qpow odd_three, one_mul]
        calc ξ * invTwo (3 ^ (q + 3)) = ξ * (2 * invTwo (3 ^ (q + 3)) ^ 2) := by rw [h2]
          _ = ξ * invTwo (3 ^ (q + 3)) ^ 2 + ξ * invTwo (3 ^ (q + 3)) ^ 2 := by ring
      rw [show (0 + 1 : ℕ) = 1 by rfl, show (1 + 1 : ℕ) = 2 by rfl,
          show (0 + 1 + 2 : ℕ) = 3 by rfl, hinv_split, eQ_add]
      ring
    have hcos_le : |Real.cos (Real.pi * ((yFreqQ 3 (q + 3) ξ).val : ℝ) / (3 : ℝ) ^ (q + 3))| ≤ 1 - 4 * δQ 3 := by
      have hfar' : 3 ^ (q + 3) ≤ 12 * (yFreqQ 3 (q + 3) ξ).val ∧
          12 * (yFreqQ 3 (q + 3) ξ).val ≤ 11 * 3 ^ (q + 3) := hfar
      have hqmpos : (0 : ℝ) < (3 : ℝ) ^ (q + 3) := by positivity
      have hlo : Real.pi / 12 ≤ Real.pi * ((yFreqQ 3 (q + 3) ξ).val : ℝ) / (3 : ℝ) ^ (q + 3) := by
        rw [div_le_div_iff₀ (by norm_num) hqmpos]
        have h1 : (3 : ℝ) ^ (q + 3) ≤ 12 * ((yFreqQ 3 (q + 3) ξ).val : ℝ) := by exact_mod_cast hfar'.1
        nlinarith [Real.pi_pos]
      have hhi : Real.pi * ((yFreqQ 3 (q + 3) ξ).val : ℝ) / (3 : ℝ) ^ (q + 3) ≤ Real.pi - Real.pi / 12 := by
        have h1 : 12 * ((yFreqQ 3 (q + 3) ξ).val : ℝ) ≤ 11 * (3 : ℝ) ^ (q + 3) := by exact_mod_cast hfar'.2
        rw [show Real.pi - Real.pi / 12 = 11 * Real.pi / 12 by ring, div_le_div_iff₀ hqmpos (by norm_num)]
        nlinarith [Real.pi_pos]
      rw [one_sub_four_δQ_eq 3, show (4 : ℝ) * (3 : ℕ) = 12 by norm_num, abs_le]
      constructor
      · have h1 := Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hhi
        rwa [Real.cos_pi_sub] at h1
      · exact Real.strictAntiOn_cos.antitoneOn
          ⟨by positivity, by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlo
    have hpair_norm : ‖term (0, 1) + term (1, 0)‖ ≤
        geomBiased (1 / 2) 0 * geomBiased (1 / 2) 1 * twoStepWeightQ 3 (q + 3) ξ 0 1 *
          ‖syrHatPhased θ q (shiftFreqQ 3 (q + 1) (by omega) ξ 3)‖ +
        geomBiased (1 / 2) 1 * geomBiased (1 / 2) 0 * twoStepWeightQ 3 (q + 3) ξ 1 0 *
          ‖syrHatPhased θ q (shiftFreqQ 3 (q + 1) (by omega) ξ 3)‖ := by
      rw [hpair_eq, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 2) ^ 2 * (1 - 1 / 2)),
          norm_eReal, norm_eQ, norm_eQ, mul_one, mul_one, mul_one]
      have he1 : ‖(1 : ℂ) + eQ 3 (q + 3) (yFreqQ 3 (q + 3) ξ)‖ =
          2 * |Real.cos (Real.pi * ((yFreqQ 3 (q + 3) ξ).val : ℝ) / (3 : ℝ) ^ (q + 3))| := by
        unfold eQ; rw [eReal_one_add_norm, mul_div_assoc]; rfl
      rw [he1]
      have hw01 : twoStepWeightQ 3 (q + 3) ξ 0 1 = 1 - 4 * δQ 3 := ite_eq_left ⟨hfar, Or.inl ⟨rfl, rfl⟩⟩
      have hw10 : twoStepWeightQ 3 (q + 3) ξ 1 0 = 1 - 4 * δQ 3 := ite_eq_left ⟨hfar, Or.inr ⟨rfl, rfl⟩⟩
      rw [hw01, hw10]
      have hg01 : geomBiased (1 / 2) 0 * geomBiased (1 / 2) 1 = (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) := by unfold geomBiased; norm_num
      have hg10 : geomBiased (1 / 2) 1 * geomBiased (1 / 2) 0 = (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) := by unfold geomBiased; norm_num
      rw [hg01, hg10]
      nlinarith [norm_nonneg (syrHatPhased θ q (shiftFreqQ 3 (q + 1) (by omega) ξ 3))]
    let rhs : ℕ × ℕ → ℝ := fun p => geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2 *
      twoStepWeightQ 3 (q + 3) ξ p.1 p.2 * ‖syrHatPhased θ q (shiftFreqQ 3 (q + 1) (by omega) ξ (p.1 + p.2 + 2))‖
    have hsumm_rhs : Summable rhs :=
      Summable.of_nonneg_of_le
        (fun p => mul_nonneg (mul_nonneg (mul_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _)
          (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _)) (twoStepWeightQ_nonneg (by omega) _ _ _ _)) (norm_nonneg _))
        (fun p => by
          have h1 : twoStepWeightQ 3 (q + 3) ξ p.1 p.2 *
              ‖syrHatPhased θ q (shiftFreqQ 3 (q + 1) (by omega) ξ (p.1 + p.2 + 2))‖ ≤ 1 :=
            (mul_le_of_le_one_left (norm_nonneg _) (twoStepWeightQ_le_one (by omega) _ _ _ _)).trans
              (norm_syrHatPhased_le_one θ q _)
          calc rhs p = (geomBiased (1 / 2) p.1 * geomBiased (1 / 2) p.2) *
                (twoStepWeightQ 3 (q + 3) ξ p.1 p.2 *
                  ‖syrHatPhased θ q (shiftFreqQ 3 (q + 1) (by omega) ξ (p.1 + p.2 + 2))‖) := by dsimp only [rhs]; ring
            _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _)
                (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _)) h1) hs2
    have hrhs_split : ∑' p : ℕ × ℕ, rhs p = (rhs (0, 1) + rhs (1, 0)) + ∑' p : ℕ × ℕ, if p ∈ pair then 0 else rhs p := by
      have hs1 : Summable (fun p : ℕ × ℕ => if p ∈ pair then rhs p else 0) :=
        summable_of_ne_finset_zero (s := pair) (fun p hp => ite_eq_right hp)
      have hs2' : Summable (fun p : ℕ × ℕ => if p ∈ pair then 0 else rhs p) :=
        Summable.of_nonneg_of_le (fun p => by split_ifs; exact le_rfl; exact mul_nonneg (mul_nonneg (mul_nonneg
          (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _) (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _))
          (twoStepWeightQ_nonneg (by omega) _ _ _ _)) (norm_nonneg _))
          (fun p => by split_ifs; exact mul_nonneg (mul_nonneg (mul_nonneg (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _)
            (geomBiased_nonneg half_pos_s3 half_lt_one_s3 _)) (twoStepWeightQ_nonneg (by omega) _ _ _ _)) (norm_nonneg _); exact le_rfl) hsumm_rhs
      have hadd : rhs = fun p => (if p ∈ pair then rhs p else 0) + (if p ∈ pair then 0 else rhs p) := by
        ext p; split_ifs <;> simp
      conv_lhs => rw [hadd]
      rw [hs1.tsum_add hs2', tsum_eq_sum (s := pair) (fun p hp => ite_eq_right hp)]
      have hne : ((0, 1) : ℕ × ℕ) ≠ (1, 0) := by decide
      simp only [pair, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton,
        Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte]
    have hrest : ‖∑' p : ℕ × ℕ, if p ∈ pair then 0 else term p‖ ≤ ∑' p : ℕ × ℕ, if p ∈ pair then 0 else rhs p := by
      have hs_norm : Summable (fun p : ℕ × ℕ => ‖if p ∈ pair then (0 : ℂ) else term p‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => by split_ifs <;> [simp; exact le_rfl]) hsumm_term_norm
      refine (norm_tsum_le_tsum_norm hs_norm).trans (le_of_eq (tsum_congr fun p => ?_))
      by_cases hp : p ∈ pair
      · simp [hp]
      · rw [ite_eq_right hp, ite_eq_right hp, hnorm_term p]
        have hnot : ¬ (isFarQ 3 (q + 3) ξ ∧ ((p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0))) := by
          rintro ⟨_, h⟩; apply hp
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Finset.mem_insert_self _ _ |> fun hm => by rwa [show p = (0, 1) by ext <;> assumption]
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _) |> fun hm => by rwa [show p = (1, 0) by ext <;> assumption]
        dsimp only [rhs]; unfold twoStepWeightQ; rw [ite_eq_right hnot, mul_one]
    rw [hsplit, hrhs_split]
    exact (norm_add_le _ _).trans (add_le_add hpair_norm hrest)
  · -- When `¬ isFarQ 3 (q + 3) ξ`, `twoStepWeightQ = 1` everywhere!
    refine (norm_tsum_le_tsum_norm hsumm_term_norm).trans (le_of_eq (tsum_congr fun p => ?_))
    rw [hnorm_term p]
    have h1 : twoStepWeightQ 3 (q + 3) ξ p.1 p.2 = 1 := ite_eq_right (fun h => hfar h.1)
    rw [h1, mul_one]

/-- Shifted phased norm `G_phased θ m ξ = ‖syrHatPhased θ (m - 1) ξ‖` (`m ≥ 1`), `1` at `m = 0`. -/
noncomputable def G_phased (θ : ℝ) (m : ℕ) (ξ : ZMod (3 ^ m)) : ℝ :=
  if h : 1 ≤ m then ‖syrHatPhased θ (m - 1) (cast (congrArg (fun k => ZMod (3 ^ k)) (by omega)) ξ)‖ else 1

lemma isSyr3FK_G_phased (θ : ℝ) : IsSyr3FK (G_phased θ) where
  nonneg m ξ := by unfold G_phased; split_ifs <;> [exact norm_nonneg _; exact zero_le_one]
  le_one m ξ := by unfold G_phased; split_ifs <;> [exact norm_syrHatPhased_le_one θ _ _; exact le_rfl]
  step1 m ξ := by
    cases m with
    | zero =>
      have h0 : ∀ a : ℕ, G_phased θ 0 (shiftFreqQ 3 0 (Nat.le_succ 0) ξ (a + 1)) = 1 := fun _ => by
        unfold G_phased; simp
      simp_rw [h0, mul_one, tsum_geomBiased half_pos_s3 half_lt_one_s3]
      unfold G_phased; simp only [le_refl, ↓reduceDIte]
      exact norm_syrHatPhased_le_one θ 0 _
    | succ q =>
      have hL : G_phased θ (q + 2) ξ = ‖syrHatPhased θ (q + 1) ξ‖ := by
        unfold G_phased; simp
      have hR : ∀ a : ℕ, G_phased θ (q + 1) (shiftFreqQ 3 (q + 1) (Nat.le_succ (q + 1)) ξ (a + 1)) =
          ‖syrHatPhased θ q (shiftFreqQ 3 (q + 1) (Nat.le_succ (q + 1)) ξ (a + 1))‖ := fun _ => by
        unfold G_phased; simp
      rw [hL]; simp_rw [hR]
      exact norm_syrHatPhased_one_step_le θ q ξ
  step2 m hm ξ := by
    obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    have hL : G_phased θ (q + 3) ξ = ‖syrHatPhased θ (q + 2) ξ‖ := by unfold G_phased; simp
    have hR : ∀ p : ℕ × ℕ, G_phased θ (q + 1) (shiftFreqQ 3 (q + 1) (by omega) ξ (p.1 + p.2 + 2)) =
        ‖syrHatPhased θ q (shiftFreqQ 3 (q + 1) (by omega) ξ (p.1 + p.2 + 2))‖ := fun _ => by
      unfold G_phased; simp
    rw [hL]; simp_rw [hR]
    exact norm_syrHatPhased_two_step_le θ q ξ

/-- Discrete root-of-unity orthogonality on `Finset.range N`:
    `(N : ℂ)⁻¹ * ∑_{j < N} eR (j * d / N)` equals `1` if `N ∣ d` and `0` otherwise! -/
private lemma discrete_fourier_ortho {N : ℕ} (hN : 1 ≤ N) (d : ℤ) :
    ((N : ℂ)⁻¹) * ∑ j ∈ Finset.range N, eR ((j : ℝ) * (d : ℝ) / (N : ℝ)) =
      if (N : ℤ) ∣ d then 1 else 0 := by
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set ζ : ℂ := eR ((d : ℝ) / (N : ℝ))
  have hpow : ∀ j : ℕ, eR ((j : ℝ) * (d : ℝ) / (N : ℝ)) = ζ ^ j := fun j => by
    dsimp only [ζ]; unfold eR Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hpow]
  by_cases hd : (N : ℤ) ∣ d
  · rw [ite_eq_left hd]
    obtain ⟨k, rfl⟩ := hd
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      have hdiv : (((N : ℤ) * k : ℤ) : ℝ) / (N : ℝ) = (k : ℝ) := by push_cast; field_simp [hNpos.ne']
      rw [hdiv, show (k : ℝ) = 0 + (k : ℤ) by simp]
      exact (eReal_add_int 0 k).trans eReal_zero
    simp [hζ1, hNne]
  · rw [ite_eq_right hd]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      dsimp only [ζ] at h1; unfold eR Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hre : 2 * Real.pi * ((d : ℝ) / (N : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have h2 : (((2 * Real.pi * ((d : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I) =
            ((((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
          push_cast at hk ⊢; linear_combination hk
        exact_mod_cast mul_right_cancel₀ hI h2
      have hdk : (d : ℝ) = (N : ℝ) * (k : ℝ) := by
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        have h1 : (d : ℝ) / (N : ℝ) = (k : ℝ) := mul_left_cancel₀ hpi (by linarith)
        linarith [(div_eq_iff hNpos.ne').mp h1]
      have hdk_int : d = (N : ℤ) * k := by exact_mod_cast hdk
      exact hd ⟨k, hdk_int⟩
    have hζN : ζ ^ N = 1 := by
      rw [← hpow N]
      have hdiv : (N : ℝ) * (d : ℝ) / (N : ℝ) = 0 + (d : ℤ) := by field_simp [hNpos.ne']; ring
      rw [hdiv]
      exact (eReal_add_int 0 d).trans eReal_zero
    rw [geom_sum_eq hζ_ne1, hζN, sub_self, zero_div, mul_zero]

/-- Elementary zero-Bochner-integral discrete Fourier inversion:
    if `∀ θ, ‖syrHatPhased θ q ξ‖ ≤ B`, then `∀ B₂, ‖syrSliceHat q B₂ ξ‖ ≤ B`! -/
lemma norm_syrSliceHat_le_of_phased_le {q : ℕ} {ξ : ZMod (3 ^ (q + 1))} {B : ℝ}
    (hB : ∀ θ : ℝ, ‖syrHatPhased θ q ξ‖ ≤ B) (B₂ : ℕ) :
    ‖syrSliceHat q B₂ ξ‖ ≤ B := by
  have hB_nn : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hbound_N : ∀ N : ℕ, B₂ + 1 ≤ N →
      ‖syrSliceHat q B₂ ξ‖ ≤ B + (3 : ℝ) ^ q * ((2 / 3 : ℝ) ^ N) := by
    intro N hN
    have hN1 : 1 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    let avg : ℂ := ((N : ℂ)⁻¹) * ∑ j ∈ Finset.range N,
      eR (-((j : ℝ) * (B₂ : ℝ) / (N : ℝ))) * syrHatPhased ((j : ℝ) / (N : ℝ)) q ξ
    have havg_le : ‖avg‖ ≤ B := by
      dsimp only [avg]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have h1 : ‖∑ j ∈ Finset.range N, eR (-((j : ℝ) * (B₂ : ℝ) / (N : ℝ))) *
          syrHatPhased ((j : ℝ) / (N : ℝ)) q ξ‖ ≤ ∑ _j ∈ Finset.range N, B := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, norm_eReal, one_mul]; exact hB _
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      calc (N : ℝ)⁻¹ * ‖_‖ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * B) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = B := by field_simp [hNpos.ne']
    have havg_eq : avg = ∑' w : Fin q → ℕ,
        if (N : ℤ) ∣ ((wordSum0 w : ℤ) - (B₂ : ℤ)) then
          ((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eQ 3 (q + 1) (ξ * wordRes3 (q + 1) w)
        else 0 := by
      dsimp only [avg, syrHatPhased]
      have hterm_s : ∀ j ∈ Finset.range N, Summable (fun w : Fin q → ℕ =>
          eR (-((j : ℝ) * (B₂ : ℝ) / (N : ℝ))) *
            (((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eR (((j : ℝ) / (N : ℝ)) * (wordSum0 w : ℝ)) *
              eQ 3 (q + 1) (ξ * wordRes3 (q + 1) w))) := fun j _ =>
        (summable_syrHatPhased_term ((j : ℝ) / (N : ℝ)) q ξ).mul_left _
      simp_rw [← tsum_mul_left]
      rw [← Summable.tsum_finsetSum hterm_s, ← tsum_mul_left]
      refine tsum_congr fun w => ?_
      have hfactor : (∑ j ∈ Finset.range N, eR (-((j : ℝ) * (B₂ : ℝ) / (N : ℝ))) *
            (((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eR (((j : ℝ) / (N : ℝ)) * (wordSum0 w : ℝ)) *
              eQ 3 (q + 1) (ξ * wordRes3 (q + 1) w))) =
          (∑ j ∈ Finset.range N, eR ((j : ℝ) * (((wordSum0 w : ℤ) - (B₂ : ℤ) : ℤ) : ℝ) / (N : ℝ))) *
            (((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eQ 3 (q + 1) (ξ * wordRes3 (q + 1) w)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
        have hph : eR (-((j : ℝ) * (B₂ : ℝ) / (N : ℝ))) * eR (((j : ℝ) / (N : ℝ)) * (wordSum0 w : ℝ)) =
            eR ((j : ℝ) * (((wordSum0 w : ℤ) - (B₂ : ℤ) : ℤ) : ℝ) / (N : ℝ)) := by
          rw [show eR (-((j : ℝ) * (B₂ : ℝ) / (N : ℝ))) * eR (((j : ℝ) / (N : ℝ)) * (wordSum0 w : ℝ)) =
                eR (-((j : ℝ) * (B₂ : ℝ) / (N : ℝ)) + ((j : ℝ) / (N : ℝ)) * (wordSum0 w : ℝ)) from (eReal_add _ _).symm]
          congr 1; push_cast; ring
        rw [← hph]; ring
      rw [hfactor, ← mul_assoc, discrete_fourier_ortho hN1]
      split_ifs <;> simp
    have hs_div : Summable (fun w : Fin q → ℕ =>
        if (N : ℤ) ∣ ((wordSum0 w : ℤ) - (B₂ : ℤ)) then
          ((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eQ 3 (q + 1) (ξ * wordRes3 (q + 1) w) else 0) :=
      Summable.of_norm_bounded (g := fun w : Fin q → ℕ => ((2 : ℝ) ^ wordSum0 w)⁻¹)
        (summable_and_tsum_inv_pow_wordSum0 (s := 2) (by norm_num) q).1 fun w => by
          split_ifs
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_eQ, mul_one]
          · simp
    have hs_sl : Summable (fun w : Fin q → ℕ =>
        if wordSum0 w = B₂ then ((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eQ 3 (q + 1) (ξ * wordRes3 (q + 1) w) else 0) :=
      Summable.of_norm_bounded (g := fun w : Fin q → ℕ => ((2 : ℝ) ^ wordSum0 w)⁻¹)
        (summable_and_tsum_inv_pow_wordSum0 (s := 2) (by norm_num) q).1 fun w => by
          split_ifs
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_eQ, mul_one]
          · simp
    have hdiff_le : ‖avg - syrSliceHat q B₂ ξ‖ ≤ (3 : ℝ) ^ q * ((2 / 3 : ℝ) ^ N) := by
      rw [havg_eq, syrSliceHat, ← hs_div.tsum_sub hs_sl]
      have hs43 := summable_and_tsum_inv_pow_wordSum0 (s := 4 / 3) (by norm_num) q
      have hterm_le : ∀ w : Fin q → ℕ,
          ‖(if (N : ℤ) ∣ ((wordSum0 w : ℤ) - (B₂ : ℤ)) then
              ((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eQ 3 (q + 1) (ξ * wordRes3 (q + 1) w) else 0) -
           (if wordSum0 w = B₂ then
              ((((2 : ℝ) ^ wordSum0 w)⁻¹ : ℝ) : ℂ) * eQ 3 (q + 1) (ξ * wordRes3 (q + 1) w) else 0)‖ ≤
          ((2 / 3 : ℝ) ^ N) * ((4 / 3 : ℝ) ^ wordSum0 w)⁻¹ := by
        intro w
        by_cases heq : wordSum0 w = B₂
        · have hd : (N : ℤ) ∣ ((wordSum0 w : ℤ) - (B₂ : ℤ)) := by rw [heq, sub_self]; exact dvd_zero _
          rw [ite_eq_left hd, ite_eq_left heq, sub_self, norm_zero]; positivity
        · rw [ite_eq_right heq, sub_zero]
          by_cases hd : (N : ℤ) ∣ ((wordSum0 w : ℤ) - (B₂ : ℤ))
          · rw [ite_eq_left hd, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_eQ, mul_one]
            have hgeN : N ≤ wordSum0 w := by
              obtain ⟨k, hk⟩ := hd
              have hk_pos : 1 ≤ k := by
                by_contra hlt; push Not at hlt
                have hk0 : k ≤ 0 := by omega
                rcases eq_or_lt_of_le hk0 with rfl | hneg
                · omega
                · have hk_neg1 : k ≤ -1 := by omega
                  have hN_int : (0 : ℤ) < (N : ℤ) := by omega
                  have hprod : (N : ℤ) * k ≤ -(N : ℤ) := by nlinarith
                  omega
              have hN_int : (0 : ℤ) < (N : ℤ) := by omega
              have hprod : (N : ℤ) ≤ (N : ℤ) * k := by nlinarith
              omega
            have hpow_le : (3 / 2 : ℝ) ^ N ≤ (3 / 2 : ℝ) ^ wordSum0 w := pow_le_pow_right₀ (by norm_num) hgeN
            have hinv : ((2 : ℝ) ^ wordSum0 w)⁻¹ = ((3 / 2 : ℝ) ^ wordSum0 w)⁻¹ * ((4 / 3 : ℝ) ^ wordSum0 w)⁻¹ := by
              rw [← mul_inv, ← mul_pow]; norm_num
            rw [hinv]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : (2 / 3 : ℝ) ^ N = ((3 / 2 : ℝ) ^ N)⁻¹ := by rw [← inv_pow]; norm_num
            rw [this]; exact inv_anti₀ (by positivity) hpow_le
          · rw [ite_eq_right hd, norm_zero]; positivity
      have h1 := norm_tsum_le_tsum_norm (hs_div.sub hs_sl).norm
      have h2 := Summable.tsum_le_tsum hterm_le (hs_div.sub hs_sl).norm (hs43.1.mul_left _)
      rw [tsum_mul_left, hs43.2] at h2
      have h3 : ((4 / 3 : ℝ) - 1)⁻¹ ^ q = (3 : ℝ) ^ q := by norm_num
      rw [h3] at h2
      linarith
    calc ‖syrSliceHat q B₂ ξ‖ = ‖avg - (avg - syrSliceHat q B₂ ξ)‖ := by congr 1; ring
      _ ≤ ‖avg‖ + ‖avg - syrSliceHat q B₂ ξ‖ := norm_sub_le _ _
      _ ≤ B + (3 : ℝ) ^ q * ((2 / 3 : ℝ) ^ N) := add_le_add havg_le hdiff_le
  have htend : Filter.Tendsto (fun N : ℕ => B + (3 : ℝ) ^ q * ((2 / 3 : ℝ) ^ N)) Filter.atTop (nhds (B + 0)) :=
    tendsto_const_nhds.add (by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)).const_mul ((3 : ℝ) ^ q))
  rw [add_zero] at htend
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨B₂ + 1, hbound_N⟩)

/-- **Pillar 2A (`theorem_shifted_slice_superpoly_fourier_decay`):**
    100% Unconditional super-polynomial decay of EVERY fixed-sum `q`-step Syracuse slice Fourier
    transform at modulus `3^(q + 1)` (uniform in `B₂ : ℕ` and primitive `3 ∤ ξ`)! -/
theorem theorem_shifted_slice_superpoly_fourier_decay (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ), 1 ≤ q → ∀ (B₂ : ℕ) (ξ : ZMod (3 ^ (q + 1))), ¬ 3 ∣ ξ.val →
        ‖syrSliceHat q B₂ ξ‖ ≤ C / (q : ℝ) ^ A := by
  obtain ⟨C, hC, hax⟩ := theorem_axiomatic_syr3_superpoly_decay A
  refine ⟨C, hC, fun q hq B₂ ξ hξ => ?_⟩
  refine norm_syrSliceHat_le_of_phased_le (fun θ => ?_) B₂
  have h1 := hax (G_phased θ) (isSyr3FK_G_phased θ) (q + 1) (by omega) ξ hξ
  have hG_eq : G_phased θ (q + 1) ξ = ‖syrHatPhased θ q ξ‖ := by unfold G_phased; simp
  rw [hG_eq] at h1
  refine h1.trans (div_le_div_of_nonneg_left hC.le (by positivity) ?_)
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ q) A

end Section3ShiftedPhasedFourierDecay

/-! ============================================================================================
## SECTION 4: Exact Syracuse-Product Factorization & Unconditional Fixed-`n = 1`
## Pair-Correlation Difference Bound (Wave 251B + Wave 255D Theorem 1A)
============================================================================================ -/

section Section4SyracuseProductAndFixedN1Bound

/-- Level-`m` pair correlation evaluated at an infinite non-pole state `x : PairState`. -/
noncomputable def F_pair (m : ℕ) (x : PairState) : ℝ :=
  syrPairCorr 3 (1 / 2) m (pairAMod x m) (pairBMod x m)

lemma F_pair_nonneg (m : ℕ) (x : PairState) : 0 ≤ F_pair m x := by
  obtain ⟨u, hu⟩ := pairAMod_unit x m
  unfold F_pair; rw [← hu]
  exact (theorem_pair_corr_cauchy_schwarz 3 half_pos_s3 half_lt_one_s3 m u (pairBMod x m)).1

lemma F_pair_le_syrL2Sq (m : ℕ) (x : PairState) : F_pair m x ≤ syrL2Sq 3 (1 / 2) m := by
  obtain ⟨u, hu⟩ := pairAMod_unit x m
  unfold F_pair; rw [← hu]
  exact (theorem_pair_corr_cauchy_schwarz 3 half_pos_s3 half_lt_one_s3 m u (pairBMod x m)).2

private lemma tsum_zero_of {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    {f : α → β} (h : ∀ a, f a = 0) : ∑' a, f a = 0 := by
  simp [h]

private lemma zmod_three_pow_zero_eq_zero (y : ZMod (3 ^ 0)) : y = 0 := by
  apply ZMod.val_injective
  have hlt : y.val < 1 := by simpa only [pow_zero] using ZMod.val_lt y
  have h0 : (0 : ZMod (3 ^ 0)).val = 0 := ZMod.val_zero
  omega

lemma syrDistBiased_three_half_zero : syrDistBiased 3 (1 / 2) 0 0 = 1 := by
  have h := sum_syrDistBiased_eq_one 3 half_pos_s3 half_lt_one_s3 0
  have hcard : (Finset.univ : Finset (ZMod (3 ^ 0))) = {0} := by
    ext y; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact zmod_three_pow_zero_eq_zero y
  rw [hcard, Finset.sum_singleton] at h
  exact h

lemma F_pair_zero (x : PairState) : F_pair 0 x = 1 := by
  unfold F_pair syrPairCorr
  have hcard : (Finset.univ : Finset (ZMod (3 ^ 0))) = {0} := by
    ext y; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact zmod_three_pow_zero_eq_zero y
  rw [hcard, Finset.sum_singleton, zmod_three_pow_zero_eq_zero (pairAMod x 0 * 0 + pairBMod x 0),
      syrDistBiased_three_half_zero]
  norm_num

lemma F_pair_succ (m : ℕ) (x : PairState) : F_pair (m + 1) x = pairOpA (F_pair m) x :=
  theorem_pairOpA_matches_syrPairCorr m x

/-- Exact values of `syrDistBiased 3 (1/2) 1` on `ZMod 3`: `p(0) = 0`, `p(1) = 1/3`, `p(2) = 2/3`. -/
private lemma syrDistBiased_three_half_one :
    syrDistBiased 3 (1 / 2) 1 0 = 0 ∧
    syrDistBiased 3 (1 / 2) 1 1 = 1 / 3 ∧
    syrDistBiased 3 (1 / 2) 1 2 = 2 / 3 := by
  have hstep : ∀ y : ZMod 3,
      syrDistBiased 3 (1 / 2) 1 y =
        ∑' a : ℕ, ((2 : ℝ) ^ (a + 1))⁻¹ * if (2 : ZMod 3) ^ (a + 1) = y then 1 else 0 := by
    intro y
    have hs := syrDistBiased_succ_eq_tsum (q := 3) odd_three half_pos_s3 half_lt_one_s3 0 y
    rw [hs]; refine tsum_congr fun a => ?_
    have hg : geomBiased (1 / 2) a = ((2 : ℝ) ^ (a + 1))⁻¹ := by
      unfold geomBiased; rw [pow_succ', mul_inv, ← inv_pow]; norm_num
    rw [hg]; congr 1
    unfold stepPushBiased
    have hcard : (Finset.univ : Finset (ZMod (3 ^ 0))) = {0} := by
      ext z; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact zmod_three_pow_zero_eq_zero z
    rw [hcard, Finset.sum_singleton, syrDistBiased_three_half_zero]
    have hmap : syrStepMap 3 0 ⟨a + 1, Nat.succ_pos a⟩ 0 = (2 : ZMod 3) ^ (a + 1) := by
      unfold syrStepMap
      have hinv2 : invTwo (3 ^ 1) = (2 : ZMod 3) := by decide
      simp only [PNat.mk_coe, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero, mul_one]
      exact congrArg (· ^ (a + 1)) hinv2
    rw [hmap]
  have h2pow_even : ∀ k : ℕ, (2 : ZMod 3) ^ (2 * k + 1) = 2 := fun k => by
    rw [pow_succ, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow, one_mul]
  have h2pow_odd : ∀ k : ℕ, (2 : ZMod 3) ^ (2 * k + 2) = 1 := fun k => by
    rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow]
  have hsum4 : ∑' k : ℕ, ((4 : ℝ) ^ k)⁻¹ = 4 / 3 := by
    have h := tsum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    have hrew : (fun k : ℕ => ((4 : ℝ) ^ k)⁻¹) = fun k => (1 / 4 : ℝ) ^ k := by
      ext k; simp only [one_div, inv_pow]
    rw [hrew, h]; norm_num
  have hs_geom : Summable (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹) := by
    have hrew : (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹) = fun a => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ a := by
      ext a; simp only [pow_succ', mul_inv, one_div, inv_pow]
    rw [hrew]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hs_split : ∀ f : ℕ → ℝ, Summable f →
      ∑' a : ℕ, f a = (∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) := by
    intro f hf
    let e : ℕ ⊕ ℕ ≃ ℕ :=
      { toFun := fun s => match s with | Sum.inl k => 2 * k | Sum.inr k => 2 * k + 1
        invFun := fun n => if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
        left_inv := fun s => by cases s with | inl k => simp | inr k => simp [Nat.add_mod]; omega
        right_inv := fun n => by by_cases h : n % 2 = 0 <;> simp [h] <;> omega }
    have hfe : Summable (f ∘ e) := (e.summable_iff).mpr hf
    rw [← e.tsum_eq]
    change (∑' c : ℕ ⊕ ℕ, (f ∘ e) c) = _
    rw [(hfe.comp_injective Sum.inl_injective).tsum_sum (hfe.comp_injective Sum.inr_injective)]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hstep 0]
    refine tsum_zero_of fun a => ?_
    have hne : (2 : ZMod 3) ^ (a + 1) ≠ 0 := by
      rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [show a + 1 = 2 * k + 1 by omega, h2pow_even]; decide
      · rw [show a + 1 = 2 * k + 2 by omega, h2pow_odd]; decide
    simp [hne]
  · rw [hstep 1, hs_split _ (Summable.of_nonneg_of_le (fun a => by split_ifs <;> positivity)
      (fun a => by split_ifs; simp; rw [mul_zero]; positivity) hs_geom)]
    have h0 : ∑' k : ℕ, ((2 : ℝ) ^ (2 * k + 1))⁻¹ * (if (2 : ZMod 3) ^ (2 * k + 1) = 1 then 1 else 0) = 0 :=
      tsum_zero_of fun k => by rw [h2pow_even]; simp [show (2 : ZMod 3) ≠ 1 by decide]
    have h1 : ∑' k : ℕ, ((2 : ℝ) ^ (2 * k + 1 + 1))⁻¹ * (if (2 : ZMod 3) ^ (2 * k + 1 + 1) = 1 then 1 else 0) =
        (1 / 4 : ℝ) * ∑' k : ℕ, ((4 : ℝ) ^ k)⁻¹ := by
      rw [← tsum_mul_left]; refine tsum_congr fun k => ?_
      rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, h2pow_odd, ite_eq_left rfl, mul_one,
          pow_add, pow_mul, mul_inv]; norm_num; ring
    rw [h0, h1, hsum4]; norm_num
  · rw [hstep 2, hs_split _ (Summable.of_nonneg_of_le (fun a => by split_ifs <;> positivity)
      (fun a => by split_ifs; simp; rw [mul_zero]; positivity) hs_geom)]
    have h0 : ∑' k : ℕ, ((2 : ℝ) ^ (2 * k + 1))⁻¹ * (if (2 : ZMod 3) ^ (2 * k + 1) = 2 then 1 else 0) =
        (1 / 2 : ℝ) * ∑' k : ℕ, ((4 : ℝ) ^ k)⁻¹ := by
      rw [← tsum_mul_left]; refine tsum_congr fun k => ?_
      rw [h2pow_even, ite_eq_left rfl, mul_one, pow_succ, pow_mul, mul_inv]; norm_num; ring
    have h1 : ∑' k : ℕ, ((2 : ℝ) ^ (2 * k + 1 + 1))⁻¹ * (if (2 : ZMod 3) ^ (2 * k + 1 + 1) = 2 then 1 else 0) = 0 :=
      tsum_zero_of fun k => by
        rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, h2pow_odd]; simp [show (1 : ZMod 3) ≠ 2 by decide]
    rw [h0, h1, hsum4]; norm_num

/-- Exact cube-root-of-unity sum `1 + eQ 3 1 1 + eQ 3 1 2 = 0`. -/
private lemma one_add_eQ3_1_add_eQ3_2 : (1 : ℂ) + eQ 3 1 1 + eQ 3 1 2 = 0 := by
  have h := discrete_fourier_ortho (N := 3) (by omega) 1
  rw [ite_eq_right (by decide : ¬ ((3 : ℕ) : ℤ) ∣ (1 : ℤ))] at h
  have h3ne : ((3 : ℕ) : ℂ)⁻¹ ≠ 0 := by norm_num
  have hsum := mul_left_cancel₀ h3ne (h.trans (mul_zero _).symm)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have h0 : eR ((0 : ℕ) * (1 : ℤ) / (3 : ℕ)) = 1 := by simp [eR, eReal_zero]
  have h1 : eR ((1 : ℕ) * (1 : ℤ) / (3 : ℕ)) = eQ 3 1 1 := by
    unfold eR eQ; push_cast; simp [ZMod.val_one]
  have h2 : eR ((2 : ℕ) * (1 : ℤ) / (3 : ℕ)) = eQ 3 1 2 := by
    unfold eR eQ; push_cast
    have hv : (2 : ZMod (3 ^ 1)).val = 2 := by decide
    simp [hv]
  rw [h0, h1, h2] at hsum
  exact hsum

/-- Exact mod-3 Fourier coefficients of `F_1(a, b) - 1` (`η ∈ {1, 2}`). -/
noncomputable def cF1 (a : ZMod 3) (η : ZMod 3) : ℂ :=
  if a = 1 then (1 / 3 : ℂ) else -(1 / 3 : ℂ) * eQ 3 1 η

lemma norm_cF1 (a η : ZMod 3) : ‖cF1 a η‖ = 1 / 3 := by
  unfold cF1; split_ifs
  · norm_num
  · rw [norm_mul, norm_neg, norm_eQ, mul_one]; norm_num

/-- Exact mod-3 Fourier expansion and `≤ 1` bound for `F_pair 1 x - 1` (zero DC mode!). -/
lemma F_pair_one_sub_one_fourier (x : PairState) :
    ((F_pair 1 x - 1 : ℝ) : ℂ) =
      cF1 (pairAMod x 1) 1 * eQ 3 1 (pairBMod x 1) +
      cF1 (pairAMod x 1) 2 * eQ 3 1 (2 * pairBMod x 1) ∧
    |F_pair 1 x - 1| ≤ 1 := by
  have : Nontrivial (ZMod (3 ^ 1)) := by change Nontrivial (ZMod 3); infer_instance
  have ha_ne : (pairAMod x 1 : ZMod 3) ≠ 0 := by
    obtain ⟨u, hu⟩ := pairAMod_unit x 1
    rw [← hu]; exact u.ne_zero
  obtain ⟨hp0, hp1, hp2⟩ := syrDistBiased_three_half_one
  have hsum3 : ∀ f : ZMod (3 ^ 1) → ℝ, ∑ y : ZMod (3 ^ 1), f y = f 0 + f 1 + f 2 := fun f => by
    rw [show (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]
  have hF_eval : F_pair 1 x = 3 * (syrDistBiased 3 (1 / 2) 1 0 * syrDistBiased 3 (1 / 2) 1 (pairAMod x 1 * 0 + pairBMod x 1) +
      syrDistBiased 3 (1 / 2) 1 1 * syrDistBiased 3 (1 / 2) 1 (pairAMod x 1 * 1 + pairBMod x 1) +
      syrDistBiased 3 (1 / 2) 1 2 * syrDistBiased 3 (1 / 2) 1 (pairAMod x 1 * 2 + pairBMod x 1)) := by
    unfold F_pair syrPairCorr; simp only [pow_one, Nat.cast_ofNat]; rw [hsum3]
  have hω := one_add_eQ3_1_add_eQ3_2
  have heQ0 : eQ 3 1 0 = 1 := by unfold eQ; simp [eReal_zero]
  have hpair_eq : ((F_pair 1 x - 1 : ℝ) : ℂ) =
      cF1 (pairAMod x 1) 1 * eQ 3 1 (pairBMod x 1) +
      cF1 (pairAMod x 1) 2 * eQ 3 1 (2 * pairBMod x 1) := by
    rw [hF_eval]
    generalize ha_eq : (pairAMod x 1 : ZMod 3) = a at ha_ne ⊢
    generalize hb_eq : (pairBMod x 1 : ZMod 3) = b
    have ha_cases : a = 1 ∨ a = 2 := by
      fin_cases a
      · exact absurd rfl ha_ne
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 := by
      fin_cases b
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases ha_cases with rfl | rfl
    · rcases hb_cases with rfl | rfl | rfl
      · rw [show (1 : ZMod 3) * 0 + 0 = 0 by decide, show (1 : ZMod 3) * 1 + 0 = 1 by decide,
            show (1 : ZMod 3) * 2 + 0 = 2 by decide, hp0, hp1, hp2]
        simp [cF1, heQ0]; norm_num
      · rw [show (1 : ZMod 3) * 0 + 1 = 1 by decide, show (1 : ZMod 3) * 1 + 1 = 2 by decide,
            show (1 : ZMod 3) * 2 + 1 = 0 by decide, hp0, hp1, hp2]
        simp only [cF1, ↓reduceIte, mul_one]
        push_cast; linear_combination -(1 / 3 : ℂ) * hω
      · rw [show (1 : ZMod 3) * 0 + 2 = 2 by decide, show (1 : ZMod 3) * 1 + 2 = 0 by decide,
            show (1 : ZMod 3) * 2 + 2 = 1 by decide, hp0, hp1, hp2]
        simp only [cF1, ↓reduceIte, show (2 : ZMod 3) * 2 = 1 by decide]
        push_cast; linear_combination -(1 / 3 : ℂ) * hω
    · rcases hb_cases with rfl | rfl | rfl
      · rw [show (2 : ZMod 3) * 0 + 0 = 0 by decide, show (2 : ZMod 3) * 1 + 0 = 2 by decide,
            show (2 : ZMod 3) * 2 + 0 = 1 by decide, hp0, hp1, hp2]
        simp only [cF1, show (2 : ZMod 3) ≠ 1 by decide, ↓reduceIte, mul_zero, heQ0, mul_one]
        push_cast; linear_combination (1 / 3 : ℂ) * hω
      · rw [show (2 : ZMod 3) * 0 + 1 = 1 by decide, show (2 : ZMod 3) * 1 + 1 = 0 by decide,
            show (2 : ZMod 3) * 2 + 1 = 2 by decide, hp0, hp1, hp2]
        simp only [cF1, show (2 : ZMod 3) ≠ 1 by decide, ↓reduceIte, mul_one]
        have h11 : eQ 3 1 1 * eQ 3 1 1 = eQ 3 1 2 := by rw [← eQ_add, show (1 : ZMod 3) + 1 = 2 by decide]
        have h22 : eQ 3 1 2 * eQ 3 1 2 = eQ 3 1 1 := by rw [← eQ_add, show (2 : ZMod 3) + 2 = 1 by decide]
        push_cast; linear_combination (1 / 3 : ℂ) * h11 + (1 / 3 : ℂ) * h22 + (1 / 3 : ℂ) * hω
      · rw [show (2 : ZMod 3) * 0 + 2 = 2 by decide, show (2 : ZMod 3) * 1 + 2 = 1 by decide,
            show (2 : ZMod 3) * 2 + 2 = 0 by decide, hp0, hp1, hp2]
        simp only [cF1, show (2 : ZMod 3) ≠ 1 by decide, ↓reduceIte, show (2 : ZMod 3) * 2 = 1 by decide]
        have h12 : eQ 3 1 1 * eQ 3 1 2 = 1 := by rw [← eQ_add, show (1 : ZMod 3) + 2 = 0 by decide, heQ0]
        have h21 : eQ 3 1 2 * eQ 3 1 1 = 1 := by rw [mul_comm, h12]
        push_cast; linear_combination (1 / 3 : ℂ) * h12 + (1 / 3 : ℂ) * h21
  refine ⟨hpair_eq, ?_⟩
  have hnorm : |F_pair 1 x - 1| = ‖((F_pair 1 x - 1 : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
  rw [hnorm, hpair_eq]
  calc ‖cF1 (pairAMod x 1) 1 * eQ 3 1 (pairBMod x 1) + cF1 (pairAMod x 1) 2 * eQ 3 1 (2 * pairBMod x 1)‖
      ≤ ‖cF1 (pairAMod x 1) 1 * eQ 3 1 (pairBMod x 1)‖ + ‖cF1 (pairAMod x 1) 2 * eQ 3 1 (2 * pairBMod x 1)‖ :=
        norm_add_le _ _
    _ = 1 / 3 + 1 / 3 := by rw [norm_mul, norm_mul, norm_cF1, norm_cF1, norm_eQ, norm_eQ]; norm_num
    _ ≤ 1 := by norm_num

/-- `Fin.cons` decomposition of `pairPathRel`: a `(t+1)`-step path starts with a 1-step transition
    `pairStepRel x z b₁ c₁` followed by a `t`-step path `pairPathRel z y u v`! -/
lemma pairPathRel_cons_iff {t : ℕ} {x y : PairState} {b₁ c₁ : ℕ} {u v : Fin t → ℕ} :
    pairPathRel x y (Fin.cons b₁ u) (Fin.cons c₁ v) ↔
      ∃ z : PairState, pairStepRel x z b₁ c₁ ∧ pairPathRel z y u v := by
  induction t generalizing y with
  | zero =>
    have hu : u = Fin.elim0 := funext fun i => i.elim0
    have hv : v = Fin.elim0 := funext fun i => i.elim0
    subst hu; subst hv
    simp only [pairPathRel]
    constructor
    · rintro ⟨z, rfl, hstep⟩; exact ⟨y, hstep, rfl⟩
    · rintro ⟨z, hstep, rfl⟩; exact ⟨x, rfl, hstep⟩
  | succ t ih =>
    have hinit_cons : ∀ (a : ℕ) (w : Fin (t + 1) → ℕ),
        Fin.init (Fin.cons (α := fun _ => ℕ) a w) = Fin.cons (α := fun _ => ℕ) a (Fin.init w) ∧
        Fin.cons (α := fun _ => ℕ) a w (Fin.last (t + 1)) = w (Fin.last t) := fun a w => by
      refine ⟨funext fun i => ?_, ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) i
        · simp [Fin.init]
        · simp only [Fin.init, Fin.cons_succ]; rfl
      · rw [show Fin.last (t + 1) = (Fin.last t).succ by rfl, Fin.cons_succ]
    simp only [pairPathRel, (hinit_cons b₁ u).1, (hinit_cons b₁ u).2,
      (hinit_cons c₁ v).1, (hinit_cons c₁ v).2]
    constructor
    · rintro ⟨w, hw, hlast⟩
      obtain ⟨z, hz, hzw⟩ := ih.mp hw
      exact ⟨z, hz, ⟨w, hzw, hlast⟩⟩
    · rintro ⟨z, hz, ⟨w, hzw, hlast⟩⟩
      exact ⟨w, ih.mpr ⟨z, hz, hzw⟩, hlast⟩

/-- `t`-step path operator applied to a function `g : PairState → ℝ`. -/
noncomputable def pairPathApply (t : ℕ) (g : PairState → ℝ) (x : PairState) : ℝ :=
  ∑' p : (Fin t → ℕ) × (Fin t → ℕ),
    if h : pairPathValid x p.1 p.2 then
      (3 : ℝ) ^ t * ((2 : ℝ) ^ wordSum0 p.1)⁻¹ * ((2 : ℝ) ^ wordSum0 p.2)⁻¹ * g h.choose
    else 0

private lemma summable_pairPathApply_term (t : ℕ) {g : PairState → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ y, |g y| ≤ M) (x : PairState) :
    Summable (fun p : (Fin t → ℕ) × (Fin t → ℕ) =>
      if h : pairPathValid x p.1 p.2 then
        (3 : ℝ) ^ t * ((2 : ℝ) ^ wordSum0 p.1)⁻¹ * ((2 : ℝ) ^ wordSum0 p.2)⁻¹ * g h.choose
      else 0) := by
  have hs2 := summable_and_tsum_inv_pow_wordSum0 (s := 2) (by norm_num) t
  have hs_dom : Summable (fun p : (Fin t → ℕ) × (Fin t → ℕ) =>
      ((3 : ℝ) ^ t * M) * (((2 : ℝ) ^ wordSum0 p.1)⁻¹ * ((2 : ℝ) ^ wordSum0 p.2)⁻¹)) :=
    (Summable.mul_of_nonneg hs2.1 hs2.1 (fun _ => by positivity) (fun _ => by positivity)).mul_left _
  refine Summable.of_norm_bounded hs_dom fun p => ?_
  split_ifs with h
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    calc (3 : ℝ) ^ t * ((2 : ℝ) ^ wordSum0 p.1)⁻¹ * ((2 : ℝ) ^ wordSum0 p.2)⁻¹ * |g h.choose|
        ≤ (3 : ℝ) ^ t * ((2 : ℝ) ^ wordSum0 p.1)⁻¹ * ((2 : ℝ) ^ wordSum0 p.2)⁻¹ * M :=
          mul_le_mul_of_nonneg_left (hg _) (by positivity)
      _ = _ := by ring
  · rw [norm_zero]; positivity

private lemma pairOpA_pairPathApply (t : ℕ) {g : PairState → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ y, |g y| ≤ M) (x : PairState) :
    pairOpA (pairPathApply t g) x = pairPathApply (t + 1) g x := by
  let e : (ℕ × ℕ) × ((Fin t → ℕ) × (Fin t → ℕ)) ≃ (Fin (t + 1) → ℕ) × (Fin (t + 1) → ℕ) :=
    { toFun := fun a => (Fin.cons a.1.1 a.2.1, Fin.cons a.1.2 a.2.2)
      invFun := fun p => ((p.1 0, p.2 0), (Fin.tail p.1, Fin.tail p.2))
      left_inv := fun ⟨⟨b₁, c₁⟩, ⟨u, v⟩⟩ => by simp
      right_inv := fun ⟨u, v⟩ => Prod.ext (Fin.cons_self_tail u) (Fin.cons_self_tail v) }
  unfold pairPathApply
  have hs := summable_pairPathApply_term (t + 1) hM hg x
  have hse : Summable (fun a : (ℕ × ℕ) × ((Fin t → ℕ) × (Fin t → ℕ)) =>
      if h : pairPathValid x (e a).1 (e a).2 then
        (3 : ℝ) ^ (t + 1) * ((2 : ℝ) ^ wordSum0 (e a).1)⁻¹ * ((2 : ℝ) ^ wordSum0 (e a).2)⁻¹ * g h.choose
      else 0) :=
    (e.summable_iff (f := fun p : (Fin (t + 1) → ℕ) × (Fin (t + 1) → ℕ) =>
      if h : pairPathValid x p.1 p.2 then
        (3 : ℝ) ^ (t + 1) * ((2 : ℝ) ^ wordSum0 p.1)⁻¹ * ((2 : ℝ) ^ wordSum0 p.2)⁻¹ * g h.choose
      else 0)).mpr hs
  rw [← e.tsum_eq, hse.tsum_prod]
  unfold pairOpA
  refine tsum_congr fun bc => ?_
  by_cases hv1 : pairValid x bc.1 bc.2
  · rw [dite_eq_left hv1, ← tsum_mul_left]
    refine tsum_congr fun uv => ?_
    have hv_iff : pairPathValid x (Fin.cons bc.1 uv.1) (Fin.cons bc.2 uv.2) ↔
        pairPathValid hv1.choose uv.1 uv.2 := by
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨z, hz, hzy⟩ := pairPathRel_cons_iff.mp hy
        have hzeq : z = hv1.choose := pairStepRel_unique_right hz hv1.choose_spec
        subst hzeq; exact ⟨y, hzy⟩
      · rintro ⟨y, hy⟩
        exact ⟨y, pairPathRel_cons_iff.mpr ⟨hv1.choose, hv1.choose_spec, hy⟩⟩
    by_cases hv2 : pairPathValid hv1.choose uv.1 uv.2
    · have hv12 : pairPathValid x (Fin.cons bc.1 uv.1) (Fin.cons bc.2 uv.2) := hv_iff.mpr hv2
      dsimp only [e, Equiv.coe_fn_mk]
      rw [dite_eq_left hv2, dite_eq_left hv12]
      have hch : hv12.choose = hv2.choose := by
        obtain ⟨z, hz, hzy⟩ := pairPathRel_cons_iff.mp hv12.choose_spec
        have hzeq : z = hv1.choose := pairStepRel_unique_right hz hv1.choose_spec
        subst hzeq; exact pairPathRel_unique_right hzy hv2.choose_spec
      have hs1 : wordSum0 (Fin.cons bc.1 uv.1) = (bc.1 + 1) + wordSum0 uv.1 := by
        unfold wordSum0; rw [Fin.sum_univ_succ]; simp
      have hs2 : wordSum0 (Fin.cons bc.2 uv.2) = (bc.2 + 1) + wordSum0 uv.2 := by
        unfold wordSum0; rw [Fin.sum_univ_succ]; simp
      rw [hch, hs1, hs2, show bc.1 + bc.2 + 2 = (bc.1 + 1) + (bc.2 + 1) by omega,
          pow_succ' (3 : ℝ) t, pow_add (2 : ℝ) (bc.1 + 1) (bc.2 + 1),
          pow_add (2 : ℝ) (bc.1 + 1) (wordSum0 uv.1), pow_add (2 : ℝ) (bc.2 + 1) (wordSum0 uv.2),
          mul_inv, mul_inv, mul_inv]
      ring
    · dsimp only [e, Equiv.coe_fn_mk]
      rw [dite_eq_right hv2, mul_zero, dite_eq_right (fun h => hv2 (hv_iff.mp h))]
  · rw [dite_eq_right hv1]
    symm; refine tsum_zero_of fun uv => dite_eq_right fun h => ?_
    obtain ⟨y, hy⟩ := h
    obtain ⟨z, hz, _⟩ := pairPathRel_cons_iff.mp hy
    exact hv1 ⟨z, hz⟩

/-- Exact `t`-step path unrolling of `F_pair (t + 1) x - F_pair t x`! -/
lemma F_pair_succ_sub_eq_pairPathApply (t : ℕ) (x : PairState) :
    F_pair (t + 1) x - F_pair t x = pairPathApply t (fun y => F_pair 1 y - 1) x := by
  induction t generalizing x with
  | zero =>
    rw [F_pair_zero]; unfold pairPathApply
    rw [tsum_fintype]
    have huniv : (Finset.univ : Finset ((Fin 0 → ℕ) × (Fin 0 → ℕ))) = {(Fin.elim0, Fin.elim0)} := by
      ext ⟨u, v⟩; simp [funext_iff]
    rw [huniv, Finset.sum_singleton]
    have hv : pairPathValid x Fin.elim0 Fin.elim0 := ⟨x, rfl⟩
    rw [dite_eq_left hv]
    have hch : hv.choose = x := hv.choose_spec.symm
    have h0 : wordSum0 (Fin.elim0 : Fin 0 → ℕ) = 0 := by unfold wordSum0; simp
    rw [hch, h0]; norm_num
  | succ t ih =>
    rw [F_pair_succ (t + 1) x, F_pair_succ t x]
    have hgeom : Summable (fun bc : ℕ × ℕ => ((2 : ℝ) ^ (bc.1 + bc.2 + 2))⁻¹) := by
      have hs1 : Summable (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹) := by
        have hrew : (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹) = fun a => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ a := by
          ext a; rw [pow_succ', mul_inv, one_div, inv_pow]
        rw [hrew]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hrew : (fun bc : ℕ × ℕ => ((2 : ℝ) ^ (bc.1 + bc.2 + 2))⁻¹) =
          fun bc => ((2 : ℝ) ^ (bc.1 + 1))⁻¹ * ((2 : ℝ) ^ (bc.2 + 1))⁻¹ := by
        ext bc; rw [show bc.1 + bc.2 + 2 = (bc.1 + 1) + (bc.2 + 1) by omega, pow_add, mul_inv]
      rw [hrew]; exact Summable.mul_of_nonneg hs1 hs1 (fun _ => by positivity) (fun _ => by positivity)
    have hs_F : ∀ m : ℕ, Summable (fun bc : ℕ × ℕ =>
        if h : pairValid x bc.1 bc.2 then 3 * ((2 : ℝ) ^ (bc.1 + bc.2 + 2))⁻¹ * F_pair m h.choose else 0) := by
      intro m
      have hK_nn : 0 ≤ syrL2Sq 3 (1 / 2) m := (F_pair_nonneg m x).trans (F_pair_le_syrL2Sq m x)
      refine Summable.of_nonneg_of_le (fun bc => by split_ifs <;> [exact mul_nonneg (by positivity) (F_pair_nonneg m _); exact le_rfl])
        (fun bc => by
          split_ifs
          · calc 3 * ((2 : ℝ) ^ (bc.1 + bc.2 + 2))⁻¹ * F_pair m _
                ≤ 3 * ((2 : ℝ) ^ (bc.1 + bc.2 + 2))⁻¹ * syrL2Sq 3 (1 / 2) m :=
                  mul_le_mul_of_nonneg_left (F_pair_le_syrL2Sq m _) (by positivity)
              _ = (3 * syrL2Sq 3 (1 / 2) m) * ((2 : ℝ) ^ (bc.1 + bc.2 + 2))⁻¹ := by ring
          · positivity)
        (hgeom.mul_left _)
    have hsub : pairOpA (F_pair (t + 1)) x - pairOpA (F_pair t) x =
        pairOpA (fun y => F_pair (t + 1) y - F_pair t y) x := by
      unfold pairOpA
      rw [← (hs_F (t + 1)).tsum_sub (hs_F t)]
      refine tsum_congr fun bc => by split_ifs <;> ring
    rw [hsub]
    have hfn : (fun y => F_pair (t + 1) y - F_pair t y) = pairPathApply t (fun z => F_pair 1 z - 1) :=
      funext ih
    rw [hfn]
    exact pairOpA_pairPathApply t (by norm_num : (0 : ℝ) ≤ 1)
      (fun y => (F_pair_one_sub_one_fourier y).2) x

/-- Exact `wordRes3` snoc identity: `wordRes3 M (Fin.snoc u a) = wordRes3 M u + 3^r * invTwo^{wordSum0 u + a + 1}`. -/
lemma wordRes3_snoc (M : ℕ) {r : ℕ} (u : Fin r → ℕ) (a : ℕ) :
    wordRes3 M (Fin.snoc u a) =
      wordRes3 M u + (3 : ZMod (3 ^ M)) ^ r * invTwo (3 ^ M) ^ (wordSum0 u + (a + 1)) := by
  unfold wordRes3
  rw [wordNum3_snoc, wordSum0_fin_snoc, pow_add (invTwo (3 ^ M))]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hc := pow_two_mul_pow_invTwo_qpow odd_three M (a + 1)
  calc ((2 : ZMod (3 ^ M)) ^ (a + 1) * (wordNum3 u : ZMod (3 ^ M)) + (3 : ZMod (3 ^ M)) ^ r) *
        (invTwo (3 ^ M) ^ wordSum0 u * invTwo (3 ^ M) ^ (a + 1))
      = ((2 : ZMod (3 ^ M)) ^ (a + 1) * invTwo (3 ^ M) ^ (a + 1)) *
          ((wordNum3 u : ZMod (3 ^ M)) * invTwo (3 ^ M) ^ wordSum0 u) +
        (3 : ZMod (3 ^ M)) ^ r * (invTwo (3 ^ M) ^ wordSum0 u * invTwo (3 ^ M) ^ (a + 1)) := by ring
    _ = _ := by rw [hc, one_mul]

/-- Exact `ZMod (3^M)` modular coordinate `pairPathZ_mod x₀ M u v`. -/
def pairPathZ_mod (x₀ : PairState) (M : ℕ) {t : ℕ} (u v : Fin t → ℕ) : ZMod (3 ^ M) :=
  pairBMod x₀ M + pairAMod x₀ M * wordRes3 M u - wordRes3 M v

private lemma projHom_pairAMod (x : PairState) {k m : ℕ} (h : k ≤ m) :
    projHom 3 h (pairAMod x m) = pairAMod x k := by
  cases x <;> simp [pairAMod, map_ofNat, projHom_invTwo odd_three]

private lemma projHom_pairBMod (x : PairState) {k m : ℕ} (h : k ≤ m) :
    projHom 3 h (pairBMod x m) = pairBMod x k := by
  cases x <;> simp [pairBMod, projHom_invTwo odd_three]

private lemma projHom_wordRes3 {k m r : ℕ} (h : k ≤ m) (u : Fin r → ℕ) :
    projHom 3 h (wordRes3 m u) = wordRes3 k u := by
  unfold wordRes3
  rw [map_mul, map_natCast, map_pow, projHom_invTwo odd_three]

private lemma projHom_pairPathZ_mod (x₀ : PairState) {k m t : ℕ} (h : k ≤ m) (u v : Fin t → ℕ) :
    projHom 3 h (pairPathZ_mod x₀ m u v) = pairPathZ_mod x₀ k u v := by
  unfold pairPathZ_mod
  rw [map_sub, map_add, map_mul, projHom_pairBMod, projHom_pairAMod, projHom_wordRes3, projHom_wordRes3]

/-- Exact `ZMod (3^M)` closed form along any `t`-step path `pairPathRel x₀ y u v` (`M ≥ 1`)! -/
lemma pairPathRel_mod_closed_form {t M : ℕ} (hM : 1 ≤ M) {x₀ y : PairState} {u v : Fin t → ℕ}
    (h : pairPathRel x₀ y u v) :
    pairAMod y M = pairAMod x₀ M * (2 : ZMod (3 ^ M)) ^ wordSum0 v * invTwo (3 ^ M) ^ wordSum0 u ∧
    (3 : ZMod (3 ^ M)) ^ t * invTwo (3 ^ M) ^ wordSum0 v * pairBMod y M = pairPathZ_mod x₀ M u v := by
  induction t generalizing y with
  | zero =>
    have hu : u = Fin.elim0 := funext fun i => i.elim0
    have hv : v = Fin.elim0 := funext fun i => i.elim0
    subst hu; subst hv
    have hy : x₀ = y := h
    subst hy
    have h0 : wordSum0 (Fin.elim0 : Fin 0 → ℕ) = 0 := by unfold wordSum0; simp
    simp [h0, pairPathZ_mod, wordRes3_zero]
  | succ t ih =>
    obtain ⟨z, hz, hstep⟩ := h
    obtain ⟨hzA, hzB⟩ := ih hz
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    have hsm1 := (pairStepRel_mod_eq hstep (M' + 1)).1
    have hsm2 := (pairStepRel_mod_eq hstep M').2
    set a := u (Fin.last t)
    set c := v (Fin.last t)
    have hu_eq : u = Fin.snoc (Fin.init u) a := (Fin.snoc_init_self u).symm
    have hv_eq : v = Fin.snoc (Fin.init v) c := (Fin.snoc_init_self v).symm
    have hsum_u : wordSum0 u = wordSum0 (Fin.init u) + (a + 1) := by
      conv_lhs => rw [hu_eq, wordSum0_fin_snoc]
    have hsum_v : wordSum0 v = wordSum0 (Fin.init v) + (c + 1) := by
      conv_lhs => rw [hv_eq, wordSum0_fin_snoc]
    have hyA : pairAMod y (M' + 1) =
        pairAMod x₀ (M' + 1) * (2 : ZMod (3 ^ (M' + 1))) ^ wordSum0 v * invTwo (3 ^ (M' + 1)) ^ wordSum0 u := by
      have hmul := congrArg (fun q => invTwo (3 ^ (M' + 1)) ^ (a + 1) * q) hsm1
      have hca : invTwo (3 ^ (M' + 1)) ^ (a + 1) * (2 : ZMod (3 ^ (M' + 1))) ^ (a + 1) = 1 := by
        rw [mul_comm, pow_two_mul_invTwo_three]
      rw [← mul_assoc, hca, one_mul, hzA] at hmul
      rw [hmul, hsum_u, hsum_v, pow_add (2 : ZMod (3 ^ (M' + 1))), pow_add (invTwo (3 ^ (M' + 1)))]; ring
    refine ⟨hyA, ?_⟩
    have hres_u : wordRes3 (M' + 1) u =
        wordRes3 (M' + 1) (Fin.init u) + (3 : ZMod (3 ^ (M' + 1))) ^ t * invTwo (3 ^ (M' + 1)) ^ (wordSum0 (Fin.init u) + (a + 1)) := by
      conv_lhs => rw [hu_eq, wordRes3_snoc]
    have hres_v : wordRes3 (M' + 1) v =
        wordRes3 (M' + 1) (Fin.init v) + (3 : ZMod (3 ^ (M' + 1))) ^ t * invTwo (3 ^ (M' + 1)) ^ (wordSum0 (Fin.init v) + (c + 1)) := by
      conv_lhs => rw [hv_eq, wordRes3_snoc]
    have hcv : (2 : ZMod (3 ^ (M' + 1))) ^ wordSum0 v * invTwo (3 ^ (M' + 1)) ^ wordSum0 v = 1 :=
      pow_two_mul_invTwo_three _ _
    have hcc : (2 : ZMod (3 ^ (M' + 1))) ^ (c + 1) * invTwo (3 ^ (M' + 1)) ^ (c + 1) = 1 :=
      pow_two_mul_invTwo_three _ _
    calc (3 : ZMod (3 ^ (M' + 1))) ^ (t + 1) * invTwo (3 ^ (M' + 1)) ^ wordSum0 v * pairBMod y (M' + 1)
        = (3 : ZMod (3 ^ (M' + 1))) ^ t * invTwo (3 ^ (M' + 1)) ^ wordSum0 v *
            ((3 : ZMod (3 ^ (M' + 1))) * pairBMod y (M' + 1)) := by rw [pow_succ (3 : ZMod (3 ^ (M' + 1)))]; ring
      _ = (3 : ZMod (3 ^ (M' + 1))) ^ t * invTwo (3 ^ (M' + 1)) ^ wordSum0 v *
            (pairAMod y (M' + 1) + (2 : ZMod (3 ^ (M' + 1))) ^ (c + 1) * pairBMod z (M' + 1) - 1) := by
          rw [hsm2]
      _ = (3 : ZMod (3 ^ (M' + 1))) ^ t * pairAMod x₀ (M' + 1) *
            ((2 : ZMod (3 ^ (M' + 1))) ^ wordSum0 v * invTwo (3 ^ (M' + 1)) ^ wordSum0 v) *
            invTwo (3 ^ (M' + 1)) ^ wordSum0 u +
          ((2 : ZMod (3 ^ (M' + 1))) ^ (c + 1) * invTwo (3 ^ (M' + 1)) ^ (c + 1)) *
            ((3 : ZMod (3 ^ (M' + 1))) ^ t * invTwo (3 ^ (M' + 1)) ^ wordSum0 (Fin.init v) * pairBMod z (M' + 1)) -
          (3 : ZMod (3 ^ (M' + 1))) ^ t * invTwo (3 ^ (M' + 1)) ^ wordSum0 v := by
          rw [hyA, hsum_v, pow_add (invTwo (3 ^ (M' + 1)))]; ring
      _ = pairAMod x₀ (M' + 1) * ((3 : ZMod (3 ^ (M' + 1))) ^ t * invTwo (3 ^ (M' + 1)) ^ wordSum0 u) +
          pairPathZ_mod x₀ (M' + 1) (Fin.init u) (Fin.init v) -
          (3 : ZMod (3 ^ (M' + 1))) ^ t * invTwo (3 ^ (M' + 1)) ^ wordSum0 v := by
          rw [hcv, hcc, mul_one, one_mul, hzB]; ring
      _ = pairPathZ_mod x₀ (M' + 1) u v := by
          unfold pairPathZ_mod; rw [hres_u, hres_v, hsum_u, hsum_v]; ring

/-- Exact equivalence: `pairPathValid x₀ u v ↔ pairPathZ_mod x₀ t u v = 0`! -/
lemma pairPathValid_iff_pairPathZ_zero {t : ℕ} (x₀ : PairState) (u v : Fin t → ℕ) :
    pairPathValid x₀ u v ↔ pairPathZ_mod x₀ t u v = 0 := by
  induction t with
  | zero =>
    have hu : u = Fin.elim0 := funext fun i => i.elim0
    have hv : v = Fin.elim0 := funext fun i => i.elim0
    subst hu; subst hv
    exact ⟨fun _ => zmod_three_pow_zero_eq_zero _, fun _ => ⟨x₀, rfl⟩⟩
  | succ t ih =>
    set a := u (Fin.last t)
    set c := v (Fin.last t)
    have hu_eq : u = Fin.snoc (Fin.init u) a := (Fin.snoc_init_self u).symm
    have hv_eq : v = Fin.snoc (Fin.init v) c := (Fin.snoc_init_self v).symm
    constructor
    · rintro ⟨y, hy⟩
      have h := (pairPathRel_mod_closed_form (by omega : 1 ≤ t + 1) hy).2
      have h0 : (3 : ZMod (3 ^ (t + 1))) ^ (t + 1) = 0 := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3 ^ (t + 1))
      rw [h0, zero_mul, zero_mul] at h
      exact h.symm
    · intro hZ0
      have hproj0 : pairPathZ_mod x₀ t (Fin.init u) (Fin.init v) = 0 := by
        have hp := congrArg (projHom 3 (Nat.le_succ t)) hZ0
        rw [map_zero, projHom_pairPathZ_mod] at hp
        have hru : wordRes3 t u = wordRes3 t (Fin.init u) := by
          conv_lhs => rw [hu_eq, wordRes3_snoc]
          have h0 : (3 : ZMod (3 ^ t)) ^ t = 0 := by
            simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3 ^ t)
          rw [h0, zero_mul, add_zero]
        have hrv : wordRes3 t v = wordRes3 t (Fin.init v) := by
          conv_lhs => rw [hv_eq, wordRes3_snoc]
          have h0 : (3 : ZMod (3 ^ t)) ^ t = 0 := by
            simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3 ^ t)
          rw [h0, zero_mul, add_zero]
        unfold pairPathZ_mod at hp ⊢
        rwa [hru, hrv] at hp
      obtain ⟨z, hz⟩ := ih (Fin.init u) (Fin.init v) |>.mpr hproj0
      obtain ⟨hzA, hzB⟩ := pairPathRel_mod_closed_form (by omega : 1 ≤ t + 1) hz
      -- Compute `pairPathZ_mod x₀ (t+1) u v = 3^t * invTwo^(sum v + c + 1) * (...)`!
      have hres_u : wordRes3 (t + 1) u =
          wordRes3 (t + 1) (Fin.init u) + (3 : ZMod (3 ^ (t + 1))) ^ t * invTwo (3 ^ (t + 1)) ^ (wordSum0 (Fin.init u) + (a + 1)) := by
        conv_lhs => rw [hu_eq, wordRes3_snoc]
      have hres_v : wordRes3 (t + 1) v =
          wordRes3 (t + 1) (Fin.init v) + (3 : ZMod (3 ^ (t + 1))) ^ t * invTwo (3 ^ (t + 1)) ^ (wordSum0 (Fin.init v) + (c + 1)) := by
        conv_lhs => rw [hv_eq, wordRes3_snoc]
      have hcc : (2 : ZMod (3 ^ (t + 1))) ^ (c + 1) * invTwo (3 ^ (t + 1)) ^ (c + 1) = 1 :=
        pow_two_mul_invTwo_three _ _
      have hca : (2 : ZMod (3 ^ (t + 1))) ^ (a + 1) * invTwo (3 ^ (t + 1)) ^ (a + 1) = 1 :=
        pow_two_mul_invTwo_three _ _
      have hcv : (2 : ZMod (3 ^ (t + 1))) ^ wordSum0 (Fin.init v) * invTwo (3 ^ (t + 1)) ^ wordSum0 (Fin.init v) = 1 :=
        pow_two_mul_invTwo_three _ _
      have h3t_eq : (3 : ZMod (3 ^ (t + 1))) ^ t *
          ((2 : ZMod (3 ^ (t + 1))) ^ (c + 1) * pairAMod z (t + 1) +
           (2 : ZMod (3 ^ (t + 1))) ^ (a + c + 2) * pairBMod z (t + 1) -
           (2 : ZMod (3 ^ (t + 1))) ^ (a + 1)) = 0 := by
        have hmul := congrArg (fun q => (2 : ZMod (3 ^ (t + 1))) ^ (wordSum0 (Fin.init v) + (a + 1) + (c + 1)) * q) hZ0
        rw [mul_zero] at hmul
        rw [← hmul]
        unfold pairPathZ_mod
        rw [hres_u, hres_v]
        have hsub_eq : pairBMod x₀ (t + 1) +
            pairAMod x₀ (t + 1) * (wordRes3 (t + 1) (Fin.init u) +
              (3 : ZMod (3 ^ (t + 1))) ^ t * invTwo (3 ^ (t + 1)) ^ (wordSum0 (Fin.init u) + (a + 1))) -
            (wordRes3 (t + 1) (Fin.init v) +
              (3 : ZMod (3 ^ (t + 1))) ^ t * invTwo (3 ^ (t + 1)) ^ (wordSum0 (Fin.init v) + (c + 1))) =
            pairPathZ_mod x₀ (t + 1) (Fin.init u) (Fin.init v) +
            (3 : ZMod (3 ^ (t + 1))) ^ t * pairAMod x₀ (t + 1) * invTwo (3 ^ (t + 1)) ^ (wordSum0 (Fin.init u) + (a + 1)) -
            (3 : ZMod (3 ^ (t + 1))) ^ t * invTwo (3 ^ (t + 1)) ^ (wordSum0 (Fin.init v) + (c + 1)) := by
          unfold pairPathZ_mod; ring
        rw [hsub_eq, ← hzB, hzA, show a + c + 2 = (a + 1) + (c + 1) by omega]
        rw [pow_add (2 : ZMod (3 ^ (t + 1))) (a + 1) (c + 1),
            pow_add (invTwo (3 ^ (t + 1))) (wordSum0 (Fin.init u)) (a + 1),
            pow_add (invTwo (3 ^ (t + 1))) (wordSum0 (Fin.init v)) (c + 1),
            pow_add (2 : ZMod (3 ^ (t + 1))) (wordSum0 (Fin.init v) + (a + 1)) (c + 1),
            pow_add (2 : ZMod (3 ^ (t + 1))) (wordSum0 (Fin.init v)) (a + 1)]
        calc (3 : ZMod (3 ^ (t + 1))) ^ t *
              ((2 : ZMod (3 ^ (t + 1))) ^ (c + 1) *
                (pairAMod x₀ (t + 1) * (2 : ZMod (3 ^ (t + 1))) ^ wordSum0 (Fin.init v) *
                  invTwo (3 ^ (t + 1)) ^ wordSum0 (Fin.init u)) +
               (2 : ZMod (3 ^ (t + 1))) ^ (a + 1) * (2 : ZMod (3 ^ (t + 1))) ^ (c + 1) * pairBMod z (t + 1) -
               (2 : ZMod (3 ^ (t + 1))) ^ (a + 1))
            = (3 : ZMod (3 ^ (t + 1))) ^ t * pairAMod x₀ (t + 1) *
                (2 : ZMod (3 ^ (t + 1))) ^ wordSum0 (Fin.init v) * (2 : ZMod (3 ^ (t + 1))) ^ (c + 1) *
                invTwo (3 ^ (t + 1)) ^ wordSum0 (Fin.init u) *
                ((2 : ZMod (3 ^ (t + 1))) ^ (a + 1) * invTwo (3 ^ (t + 1)) ^ (a + 1)) +
              ((2 : ZMod (3 ^ (t + 1))) ^ wordSum0 (Fin.init v) * invTwo (3 ^ (t + 1)) ^ wordSum0 (Fin.init v)) *
                ((3 : ZMod (3 ^ (t + 1))) ^ t * (2 : ZMod (3 ^ (t + 1))) ^ (a + 1) *
                  (2 : ZMod (3 ^ (t + 1))) ^ (c + 1) * pairBMod z (t + 1)) -
              ((2 : ZMod (3 ^ (t + 1))) ^ wordSum0 (Fin.init v) * invTwo (3 ^ (t + 1)) ^ wordSum0 (Fin.init v)) *
                ((2 : ZMod (3 ^ (t + 1))) ^ (c + 1) * invTwo (3 ^ (t + 1)) ^ (c + 1)) *
                ((3 : ZMod (3 ^ (t + 1))) ^ t * (2 : ZMod (3 ^ (t + 1))) ^ (a + 1)) := by
              rw [hca, hcv, hcc]; ring
          _ = _ := by ring
      -- `3^t * D = 0` in `ZMod (3^(t+1))` implies `projHom (1 ≤ t+1) D = 0` in `ZMod 3`!
      set D : ZMod (3 ^ (t + 1)) :=
        (2 : ZMod (3 ^ (t + 1))) ^ (c + 1) * pairAMod z (t + 1) +
        (2 : ZMod (3 ^ (t + 1))) ^ (a + c + 2) * pairBMod z (t + 1) -
        (2 : ZMod (3 ^ (t + 1))) ^ (a + 1)
      have hD3 : projHom 3 (by omega : 1 ≤ t + 1) D = 0 := by
        have hdvd : ((3 ^ (t + 1) : ℕ) : ℤ) ∣ ((3 ^ t * D.val : ℕ) : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; rwa [ZMod.natCast_zmod_val]
        have hdvd' : ((3 ^ t : ℕ) : ℤ) * 3 ∣ ((3 ^ t : ℕ) : ℤ) * (D.val : ℤ) := by
          have h1 : ((3 ^ (t + 1) : ℕ) : ℤ) = ((3 ^ t : ℕ) : ℤ) * 3 := by rw [pow_succ]; push_cast; rfl
          have h2 : ((3 ^ t * D.val : ℕ) : ℤ) = ((3 ^ t : ℕ) : ℤ) * (D.val : ℤ) := by push_cast; rfl
          rwa [h1, h2] at hdvd
        have h3d : (3 : ℤ) ∣ (D.val : ℤ) := (mul_dvd_mul_iff_left (by positivity)).mp hdvd'
        have h0 : (D.val : ZMod (3 ^ 1)) = 0 := by
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd (D.val : ℤ) (3 ^ 1)).mpr (by simpa using h3d)
          simpa using this
        conv_lhs => rw [← ZMod.natCast_zmod_val D, map_natCast]
        exact h0
      have hv_step : pairValid z a c := by
        rw [pairValid_iff_mod3]
        dsimp only [D] at hD3
        simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, projHom_pairAMod, projHom_pairBMod] at hD3
        exact sub_eq_zero.mp (by simpa using hD3)
      obtain ⟨y, hy⟩ := hv_step
      exact ⟨y, z, hz, hy⟩

/-- Exact character lift `eQ 3 (m + k) (3^k * w) = eQ 3 m (projHom 3 _ w)`. -/
private lemma eQ_three_pow_mul (m k : ℕ) (w : ZMod (3 ^ (m + k))) :
    eQ 3 (m + k) ((3 : ZMod (3 ^ (m + k))) ^ k * w) =
      eQ 3 m (projHom 3 (Nat.le_add_right m k) w) := by
  induction k with
  | zero => simp [projHom_rfl]
  | succ k ih =>
    have hsplit : (3 : ZMod (3 ^ (m + k + 1))) ^ (k + 1) * w =
        ((3 : ℕ) : ZMod (3 ^ (m + k + 1))) * ((3 : ZMod (3 ^ (m + k + 1))) ^ k * w) := by
      rw [pow_succ' (3 : ZMod (3 ^ (m + k + 1))), Nat.cast_ofNat, mul_assoc]
    change eQ 3 (m + k + 1) ((3 : ZMod (3 ^ (m + k + 1))) ^ (k + 1) * w) =
      eQ 3 m (projHom 3 (Nat.le_add_right m (k + 1)) w)
    rw [hsplit, eQ_q_mul, map_mul, map_pow, map_ofNat, ih, projHom_comp]

/-- Exact orthogonality of `eQ 3 t` on `ZMod (3^t)`. -/
private lemma sum_eQ_three_pow_eq (t : ℕ) (z : ZMod (3 ^ t)) :
    ∑ j : ZMod (3 ^ t), eQ 3 t (j * z) = if z = 0 then ((3 : ℂ) ^ t) else 0 := by
  have hN1 : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by omega)
  have h := discrete_fourier_ortho hN1 (z.val : ℤ)
  have hsum_eq : ∑ j : ZMod (3 ^ t), eQ 3 t (j * z) =
      ∑ j ∈ Finset.range (3 ^ t), eR ((j : ℝ) * ((z.val : ℤ) : ℝ) / ((3 ^ t : ℕ) : ℝ)) := by
    refine Finset.sum_bij (fun j _ => j.val) (fun j _ => Finset.mem_range.mpr (ZMod.val_lt j))
      (fun _ _ _ _ he => ZMod.val_injective _ he)
      (fun n hn => ⟨(n : ZMod (3 ^ t)), Finset.mem_univ _, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hn)]⟩)
      (fun j _ => ?_)
    have hmod : (j * z).val = (j.val * z.val) % 3 ^ t := ZMod.val_mul j z
    have hdiv : (j.val * z.val : ℕ) = (j * z).val + 3 ^ t * ((j.val * z.val) / 3 ^ t) := by
      rw [hmod]; exact (Nat.mod_add_div _ _).symm
    set q : ℕ := (j.val * z.val) / 3 ^ t
    have hdivR : ((j.val : ℝ) * ((z.val : ℤ) : ℝ)) / ((3 ^ t : ℕ) : ℝ) =
        (((j * z).val : ℝ) / (3 : ℝ) ^ t) + ((q : ℤ) : ℝ) := by
      have h3pos : ((3 ^ t : ℕ) : ℝ) ≠ 0 := by positivity
      have hdivR' : ((j.val : ℝ) * (z.val : ℝ)) = ((j * z).val : ℝ) + ((3 ^ t : ℕ) : ℝ) * (q : ℝ) := by
        exact_mod_cast hdiv
      rw [Int.cast_natCast, Int.cast_natCast]
      rw [Nat.cast_pow, Nat.cast_ofNat] at hdivR' h3pos ⊢
      field_simp [h3pos]
      linarith
    rw [hdivR, eR, eReal_add_int]
    unfold eQ Collatz.Wave251.AllRealMultifractalAndUniversalRajchman.eReal
      Collatz.Wave250.UnconditionalLowerNatDensityB1Pos.eReal
    simp only [Nat.cast_ofNat]
  rw [hsum_eq]
  have hmul := congrArg (fun c : ℂ => ((3 ^ t : ℕ) : ℂ) * c) h
  have h3ne : ((3 ^ t : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  rw [← mul_assoc, mul_inv_cancel₀ h3ne, one_mul] at hmul
  rw [hmul]
  have hdvd_iff : ((3 ^ t : ℕ) : ℤ) ∣ (z.val : ℤ) ↔ z = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_natCast, ZMod.natCast_zmod_val]
  by_cases hz : z = 0
  · rw [ite_eq_left (hdvd_iff.mpr hz), ite_eq_left hz, mul_one]; push_cast; rfl
  · rw [ite_eq_right (fun hd => hz (hdvd_iff.mp hd)), ite_eq_right hz, mul_zero]

/-- Exact character representation of `1_{pairPathValid x₀ u v} * eQ 3 1 (η * pairBMod y 1)`! -/
lemma indicator_pairPathValid_mul_eQ (t : ℕ) (x₀ : PairState) (u v : Fin t → ℕ) (η : ℕ) :
    (if h : pairPathValid x₀ u v then eQ 3 1 ((η : ZMod 3) * pairBMod h.choose 1) else 0) =
      ((3 : ℂ) ^ t)⁻¹ * ∑ j : ZMod (3 ^ t),
        eQ 3 (t + 1) (((2 : ZMod (3 ^ (t + 1))) ^ wordSum0 v * (η : ZMod (3 ^ (t + 1))) +
          3 * (j.val : ZMod (3 ^ (t + 1)))) * pairPathZ_mod x₀ (t + 1) u v) := by
  have hsplit : ∀ j : ZMod (3 ^ t),
      eQ 3 (t + 1) (((2 : ZMod (3 ^ (t + 1))) ^ wordSum0 v * (η : ZMod (3 ^ (t + 1))) +
          3 * (j.val : ZMod (3 ^ (t + 1)))) * pairPathZ_mod x₀ (t + 1) u v) =
      eQ 3 (t + 1) ((2 : ZMod (3 ^ (t + 1))) ^ wordSum0 v * (η : ZMod (3 ^ (t + 1))) *
          pairPathZ_mod x₀ (t + 1) u v) *
      eQ 3 t (j * pairPathZ_mod x₀ t u v) := by
    intro j
    rw [add_mul, eQ_add]
    congr 1
    have h3 : (3 : ZMod (3 ^ (t + 1))) * (j.val : ZMod (3 ^ (t + 1))) * pairPathZ_mod x₀ (t + 1) u v =
        ((3 : ℕ) : ZMod (3 ^ (t + 1))) * ((j.val : ZMod (3 ^ (t + 1))) * pairPathZ_mod x₀ (t + 1) u v) := by
      simp [Nat.cast_ofNat, mul_assoc]
    rw [h3, eQ_q_mul, map_mul, map_natCast, ZMod.natCast_zmod_val, projHom_pairPathZ_mod]
  simp_rw [hsplit, ← Finset.mul_sum, sum_eQ_three_pow_eq]
  have h3ne : (3 : ℂ) ^ t ≠ 0 := pow_ne_zero t (by norm_num : (3 : ℂ) ≠ 0)
  by_cases hv : pairPathValid x₀ u v
  · have hZ0 : pairPathZ_mod x₀ t u v = 0 := (pairPathValid_iff_pairPathZ_zero x₀ u v).mp hv
    rw [dite_eq_left hv, ite_eq_left hZ0, mul_left_comm, inv_mul_cancel₀ h3ne, mul_one]
    have hcf := (pairPathRel_mod_closed_form (by omega : 1 ≤ t + 1) hv.choose_spec).2
    have hmul : (2 : ZMod (3 ^ (t + 1))) ^ wordSum0 v * (η : ZMod (3 ^ (t + 1))) * pairPathZ_mod x₀ (t + 1) u v =
        (3 : ZMod (3 ^ (t + 1))) ^ t * ((η : ZMod (3 ^ (t + 1))) * pairBMod hv.choose (t + 1)) := by
      rw [← hcf]
      have hc : (2 : ZMod (3 ^ (t + 1))) ^ wordSum0 v * invTwo (3 ^ (t + 1)) ^ wordSum0 v = 1 :=
        pow_two_mul_invTwo_three _ _
      calc (2 : ZMod (3 ^ (t + 1))) ^ wordSum0 v * (η : ZMod (3 ^ (t + 1))) *
            ((3 : ZMod (3 ^ (t + 1))) ^ t * invTwo (3 ^ (t + 1)) ^ wordSum0 v * pairBMod hv.choose (t + 1))
          = ((2 : ZMod (3 ^ (t + 1))) ^ wordSum0 v * invTwo (3 ^ (t + 1)) ^ wordSum0 v) *
            ((3 : ZMod (3 ^ (t + 1))) ^ t * ((η : ZMod (3 ^ (t + 1))) * pairBMod hv.choose (t + 1))) := by ring
        _ = _ := by rw [hc, one_mul]
    rw [hmul, show t + 1 = 1 + t by omega, eQ_three_pow_mul 1 t]
    congr 1
    rw [map_mul, map_natCast, projHom_pairBMod]
  · have hZne : pairPathZ_mod x₀ t u v ≠ 0 := fun h0 => hv ((pairPathValid_iff_pairPathZ_zero x₀ u v).mpr h0)
    rw [dite_eq_right hv, ite_eq_right hZne, mul_zero, mul_zero]

/-- Finite slice `sliceFinset r A = {u : Fin r → ℕ | wordSum0 u = A}`. -/
def sliceFinset (r A : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r => Finset.range (A + 1)).filter (fun u => wordSum0 u = A)

lemma mem_sliceFinset_iff {r A : ℕ} {u : Fin r → ℕ} :
    u ∈ sliceFinset r A ↔ wordSum0 u = A := by
  unfold sliceFinset
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro hsum i
  have hle : u i + 1 ≤ wordSum0 u :=
    Finset.single_le_sum (f := fun j : Fin r => u j + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Slice probability `sliceProb q B = ∑_{u ∈ sliceFinset q B} 2^{-B}`. -/
noncomputable def sliceProb (q B : ℕ) : ℝ :=
  ∑ _u ∈ sliceFinset q B, ((2 : ℝ) ^ B)⁻¹

private lemma sliceProb_nonneg (q B : ℕ) : 0 ≤ sliceProb q B :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma sliceProb_summable_and_tsum_le_one (q : ℕ) :
    Summable (sliceProb q) ∧ ∑' B : ℕ, sliceProb q B ≤ 1 := by
  have hs2 := summable_and_tsum_inv_pow_wordSum0 (s := 2) (by norm_num) q
  have hts1 : ∑' u : Fin q → ℕ, ((2 : ℝ) ^ wordSum0 u)⁻¹ = 1 := by rw [hs2.2]; norm_num
  have hrange : ∀ N : ℕ, ∑ B ∈ Finset.range N, sliceProb q B ≤ 1 := by
    intro N
    have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) (sliceFinset q) := fun B₁ _ B₂ _ hne =>
      Finset.disjoint_left.mpr fun u h1 h2 => hne ((mem_sliceFinset_iff.mp h1).symm.trans (mem_sliceFinset_iff.mp h2))
    have heq : ∑ B ∈ Finset.range N, sliceProb q B =
        ∑ u ∈ (Finset.range N).biUnion (sliceFinset q), ((2 : ℝ) ^ wordSum0 u)⁻¹ := by
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun u hu => ?_
      rw [mem_sliceFinset_iff.mp hu]
    rw [heq, ← hts1]
    exact hs2.1.sum_le_tsum _ (fun _ _ => by positivity)
  have hs : Summable (sliceProb q) := summable_of_sum_range_le (sliceProb_nonneg q) hrange
  exact ⟨hs, hs.tsum_le_of_sum_range_le hrange⟩

private lemma sliceProb_upper_tail_le (q : ℕ) :
    Summable (fun B : ℕ => if 6 * q < B then sliceProb q B else 0) ∧
    ∑' B : ℕ, (if 6 * q < B then sliceProb q B else 0) ≤ (64 / 243 : ℝ) ^ q := by
  have hs2 := summable_and_tsum_inv_pow_wordSum0 (s := 2) (by norm_num) q
  have hs_u : Summable (fun u : Fin q → ℕ => if 6 * q < wordSum0 u then ((2 : ℝ) ^ wordSum0 u)⁻¹ else 0) :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> [exact le_rfl; positivity]) hs2.1
  have htail_u : ∑' u : Fin q → ℕ, (if 6 * q < wordSum0 u then ((2 : ℝ) ^ wordSum0 u)⁻¹ else 0) ≤ (64 / 243 : ℝ) ^ q := by
    have h := negbin_upper_tail_three_pow_le q
    have hdiv : (64 / 81 : ℝ) ^ q / (3 : ℝ) ^ q = (64 / 243 : ℝ) ^ q := by rw [← div_pow]; norm_num
    rw [← hdiv, le_div_iff₀' (by positivity : (0 : ℝ) < (3 : ℝ) ^ q)]
    exact h
  have hrange : ∀ N : ℕ, ∑ B ∈ Finset.range N, (if 6 * q < B then sliceProb q B else 0) ≤ (64 / 243 : ℝ) ^ q := by
    intro N
    set F := (Finset.range N).filter (fun B => 6 * q < B)
    have hdisj : Set.PairwiseDisjoint (F : Set ℕ) (sliceFinset q) := fun B₁ _ B₂ _ hne =>
      Finset.disjoint_left.mpr fun u h1 h2 => hne ((mem_sliceFinset_iff.mp h1).symm.trans (mem_sliceFinset_iff.mp h2))
    have heq : ∑ B ∈ Finset.range N, (if 6 * q < B then sliceProb q B else 0) =
        ∑ u ∈ F.biUnion (sliceFinset q),
          if 6 * q < wordSum0 u then ((2 : ℝ) ^ wordSum0 u)⁻¹ else 0 := by
      rw [← Finset.sum_filter, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun B hB => Finset.sum_congr rfl fun u hu => ?_
      have hsum : wordSum0 u = B := mem_sliceFinset_iff.mp hu
      rw [hsum, ite_eq_left (Finset.mem_filter.mp hB).2]
    rw [heq]
    exact (hs_u.sum_le_tsum _ (fun _ _ => by split_ifs <;> positivity)).trans htail_u
  have hs : Summable (fun B : ℕ => if 6 * q < B then sliceProb q B else 0) :=
    summable_of_sum_range_le (fun B => by split_ifs <;> [exact sliceProb_nonneg q B; exact le_rfl]) hrange
  exact ⟨hs, hs.tsum_le_of_sum_range_le hrange⟩

/-- `syrSliceHat q B₂ ξ` equals the finite sum over `sliceFinset q B₂`! -/
lemma syrSliceHat_eq_sum_sliceFinset (q B₂ : ℕ) (ξ : ZMod (3 ^ (q + 1))) :
    syrSliceHat q B₂ ξ =
      ∑ w ∈ sliceFinset q B₂, ((((2 : ℝ) ^ B₂)⁻¹ : ℝ) : ℂ) * eQ 3 (q + 1) (ξ * wordRes3 (q + 1) w) := by
  unfold syrSliceHat
  rw [tsum_eq_sum (s := sliceFinset q B₂) (fun w hw => ite_eq_right (fun heq => hw (mem_sliceFinset_iff.mpr heq)))]
  refine Finset.sum_congr rfl fun w hw => ?_
  have heq : wordSum0 w = B₂ := mem_sliceFinset_iff.mp hw
  rw [ite_eq_left heq, heq]

/-- `wordNum3` is odd for all `r ≥ 1`. -/
lemma wordNum3_odd {r : ℕ} (hr : 1 ≤ r) (u : Fin r → ℕ) : Odd (wordNum3 u) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [show u = Fin.snoc (Fin.init u) (u (Fin.last r')) from (Fin.snoc_init_self u).symm, wordNum3_snoc]
  have heven : Even (2 ^ (u (Fin.last r') + 1) * wordNum3 (Fin.init u)) := by
    rw [pow_succ', mul_assoc]; exact even_two_mul _
  have hodd : Odd (3 ^ r') := Odd.pow (by decide : Odd 3)
  exact heven.add_odd hodd

/-- Injectivity of `wordNum3` on fixed-sum words `{u : Fin r → ℕ | wordSum0 u = A}`! -/
lemma wordNum3_inj_of_wordSum0_eq {r : ℕ} {u v : Fin r → ℕ}
    (hsum : wordSum0 u = wordSum0 v) (hnum : wordNum3 u = wordNum3 v) : u = v := by
  induction r with
  | zero => exact funext fun i => i.elim0
  | succ r ih =>
    have hu : u = Fin.snoc (Fin.init u) (u (Fin.last r)) := (Fin.snoc_init_self u).symm
    have hv : v = Fin.snoc (Fin.init v) (v (Fin.last r)) := (Fin.snoc_init_self v).symm
    rw [hu, hv, wordSum0_fin_snoc, wordSum0_fin_snoc] at hsum
    rw [hu, hv, wordNum3_snoc, wordNum3_snoc] at hnum
    have hmul : 2 ^ (u (Fin.last r) + 1) * wordNum3 (Fin.init u) =
        2 ^ (v (Fin.last r) + 1) * wordNum3 (Fin.init v) := by omega
    cases r with
    | zero =>
      have hiu : Fin.init u = Fin.elim0 := funext fun i => i.elim0
      have hiv : Fin.init v = Fin.elim0 := funext fun i => i.elim0
      rw [hiu, hiv] at hsum
      have hlast : u (Fin.last 0) = v (Fin.last 0) := by omega
      rw [hu, hv, hiu, hiv, hlast]
    | succ r' =>
      have hodd_u : Odd (wordNum3 (Fin.init u)) := wordNum3_odd (by omega) _
      have hodd_v : Odd (wordNum3 (Fin.init v)) := wordNum3_odd (by omega) _
      have hlast : u (Fin.last (r' + 1)) = v (Fin.last (r' + 1)) := by
        rcases lt_trichotomy (u (Fin.last (r' + 1))) (v (Fin.last (r' + 1))) with hlt | heq | hgt
        · exfalso
          have hpow : 2 ^ (v (Fin.last (r' + 1)) + 1) =
              2 ^ (u (Fin.last (r' + 1)) + 1) * 2 ^ (v (Fin.last (r' + 1)) - u (Fin.last (r' + 1))) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow, mul_assoc] at hmul
          have hcancel := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (u (Fin.last (r' + 1)) + 1)) hmul
          have hev : Even (wordNum3 (Fin.init u)) := by
            rw [hcancel]
            have h1 : 1 ≤ v (Fin.last (r' + 1)) - u (Fin.last (r' + 1)) := by omega
            obtain ⟨d, hd⟩ : ∃ d, v (Fin.last (r' + 1)) - u (Fin.last (r' + 1)) = d + 1 :=
              ⟨v (Fin.last (r' + 1)) - u (Fin.last (r' + 1)) - 1, by omega⟩
            rw [hd, pow_succ', mul_assoc]; exact even_two_mul _
          exact Nat.not_even_iff_odd.mpr hodd_u hev
        · exact heq
        · exfalso
          have hpow : 2 ^ (u (Fin.last (r' + 1)) + 1) =
              2 ^ (v (Fin.last (r' + 1)) + 1) * 2 ^ (u (Fin.last (r' + 1)) - v (Fin.last (r' + 1))) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow, mul_assoc] at hmul
          have hcancel := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (v (Fin.last (r' + 1)) + 1)) hmul
          have hev : Even (wordNum3 (Fin.init v)) := by
            rw [← hcancel]
            have h1 : 1 ≤ u (Fin.last (r' + 1)) - v (Fin.last (r' + 1)) := by omega
            obtain ⟨d, hd⟩ : ∃ d, u (Fin.last (r' + 1)) - v (Fin.last (r' + 1)) = d + 1 :=
              ⟨u (Fin.last (r' + 1)) - v (Fin.last (r' + 1)) - 1, by omega⟩
            rw [hd, pow_succ', mul_assoc]; exact even_two_mul _
          exact Nat.not_even_iff_odd.mpr hodd_v hev
      rw [hlast] at hmul hsum
      have hnum' : wordNum3 (Fin.init u) = wordNum3 (Fin.init v) :=
        Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (v (Fin.last (r' + 1)) + 1)) hmul
      have hsum' : wordSum0 (Fin.init u) = wordSum0 (Fin.init v) := by omega
      rw [hu, hv, ih hsum' hnum', hlast]

/-- Exact Syracuse word-number expectation `∑'_w 2^{-S(w)} * (wordNum3 w / 2^{S(w)}) = r / 3`! -/
lemma summable_and_tsum_wordNum3_exp (r : ℕ) :
    Summable (fun w : Fin r → ℕ => ((2 : ℝ) ^ wordSum0 w)⁻¹ * ((wordNum3 w : ℝ) / (2 : ℝ) ^ wordSum0 w)) ∧
    ∑' w : Fin r → ℕ, ((2 : ℝ) ^ wordSum0 w)⁻¹ * ((wordNum3 w : ℝ) / (2 : ℝ) ^ wordSum0 w) = (r : ℝ) / 3 := by
  induction r with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    simpa using tsum_zero_of fun w : Fin 0 → ℕ => by simp [wordNum3_zero]
  | succ r ih =>
    let e : ℕ × (Fin r → ℕ) ≃ (Fin (r + 1) → ℕ) :=
      { toFun := fun p => Fin.snoc p.2 p.1
        invFun := fun w => (w (Fin.last r), Fin.init w)
        left_inv := fun ⟨a, w⟩ => by simp
        right_inv := fun w => Fin.snoc_init_self w }
    have hrew : ∀ p : ℕ × (Fin r → ℕ),
        ((2 : ℝ) ^ wordSum0 (e p))⁻¹ * ((wordNum3 (e p) : ℝ) / (2 : ℝ) ^ wordSum0 (e p)) =
        ((2 : ℝ) ^ (p.1 + 1))⁻¹ * (((2 : ℝ) ^ wordSum0 p.2)⁻¹ * ((wordNum3 p.2 : ℝ) / (2 : ℝ) ^ wordSum0 p.2)) +
        (3 : ℝ) ^ r * (((4 : ℝ) ^ (p.1 + 1))⁻¹ * ((4 : ℝ) ^ wordSum0 p.2)⁻¹) := by
      intro ⟨a, w⟩
      change ((2 : ℝ) ^ wordSum0 (Fin.snoc w a))⁻¹ * ((wordNum3 (Fin.snoc w a) : ℝ) / (2 : ℝ) ^ wordSum0 (Fin.snoc w a)) = _
      rw [wordSum0_fin_snoc, wordNum3_snoc]
      push_cast
      have h4w : (4 : ℝ) ^ wordSum0 w = ((2 : ℝ) ^ wordSum0 w) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h4a : (4 : ℝ) ^ (a + 1) = ((2 : ℝ) ^ (a + 1)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hY : (2 : ℝ) ^ (a + 1) * ((2 : ℝ) ^ (a + 1))⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      rw [pow_add (2 : ℝ), h4w, h4a]
      simp only [sq, div_eq_mul_inv, mul_inv]
      linear_combination ((2 : ℝ) ^ wordSum0 w)⁻¹ ^ 2 * ((2 : ℝ) ^ (a + 1))⁻¹ * (wordNum3 w : ℝ) * hY
    have hs2_1 : Summable (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹) := by
      have h1 : (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹) = fun a => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ a := by
        ext a; simp only [pow_succ', mul_inv, one_div, inv_pow]
      rw [h1]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have ht2_1 : ∑' a : ℕ, ((2 : ℝ) ^ (a + 1))⁻¹ = 1 := by
      have h1 : (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹) = fun a => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ a := by
        ext a; simp only [pow_succ', mul_inv, one_div, inv_pow]
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    have hs4_1 : Summable (fun a : ℕ => ((4 : ℝ) ^ (a + 1))⁻¹) := by
      have h1 : (fun a : ℕ => ((4 : ℝ) ^ (a + 1))⁻¹) = fun a => (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ a := by
        ext a; simp only [pow_succ', mul_inv, one_div, inv_pow]
      rw [h1]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have ht4_1 : ∑' a : ℕ, ((4 : ℝ) ^ (a + 1))⁻¹ = 1 / 3 := by
      have h1 : (fun a : ℕ => ((4 : ℝ) ^ (a + 1))⁻¹) = fun a => (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ a := by
        ext a; simp only [pow_succ', mul_inv, one_div, inv_pow]
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    have hs4_r := summable_and_tsum_inv_pow_wordSum0 (s := 4) (by norm_num) r
    have hsp1 : Summable (fun p : ℕ × (Fin r → ℕ) =>
        ((2 : ℝ) ^ (p.1 + 1))⁻¹ * (((2 : ℝ) ^ wordSum0 p.2)⁻¹ * ((wordNum3 p.2 : ℝ) / (2 : ℝ) ^ wordSum0 p.2))) := by
      let f : ℕ → ℝ := fun a => ((2 : ℝ) ^ (a + 1))⁻¹
      let g : (Fin r → ℕ) → ℝ := fun w => ((2 : ℝ) ^ wordSum0 w)⁻¹ * ((wordNum3 w : ℝ) / (2 : ℝ) ^ wordSum0 w)
      exact (summable_prod_of_nonneg (f := fun p : ℕ × (Fin r → ℕ) => f p.1 * g p.2)
        (fun p => mul_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) _))
          (mul_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) _))
            (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))))).2
        ⟨fun a => ih.1.mul_left (f a), by simpa only [tsum_mul_left] using hs2_1.mul_right (∑' w, g w)⟩
    have hsp2_base : Summable (fun p : ℕ × (Fin r → ℕ) =>
        ((4 : ℝ) ^ (p.1 + 1))⁻¹ * ((4 : ℝ) ^ wordSum0 p.2)⁻¹) := by
      let f : ℕ → ℝ := fun a => ((4 : ℝ) ^ (a + 1))⁻¹
      let g : (Fin r → ℕ) → ℝ := fun w => ((4 : ℝ) ^ wordSum0 w)⁻¹
      exact (summable_prod_of_nonneg (f := fun p : ℕ × (Fin r → ℕ) => f p.1 * g p.2)
        (fun p => mul_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) _))
          (inv_nonneg.mpr (pow_nonneg (by norm_num) _)))).2
        ⟨fun a => hs4_r.1.mul_left (f a), by simpa only [tsum_mul_left] using hs4_1.mul_right (∑' w, g w)⟩
    have hsp2 : Summable (fun p : ℕ × (Fin r → ℕ) =>
        (3 : ℝ) ^ r * (((4 : ℝ) ^ (p.1 + 1))⁻¹ * ((4 : ℝ) ^ wordSum0 p.2)⁻¹)) :=
      hsp2_base.mul_left _
    have hse : Summable (fun p : ℕ × (Fin r → ℕ) =>
        ((2 : ℝ) ^ wordSum0 (e p))⁻¹ * ((wordNum3 (e p) : ℝ) / (2 : ℝ) ^ wordSum0 (e p))) :=
      (hsp1.add hsp2).congr fun p => (hrew p).symm
    have hsr : Summable (fun w : Fin (r + 1) → ℕ =>
        ((2 : ℝ) ^ wordSum0 w)⁻¹ * ((wordNum3 w : ℝ) / (2 : ℝ) ^ wordSum0 w)) :=
      (e.summable_iff (f := fun w : Fin (r + 1) → ℕ =>
        ((2 : ℝ) ^ wordSum0 w)⁻¹ * ((wordNum3 w : ℝ) / (2 : ℝ) ^ wordSum0 w))).mp hse
    refine ⟨hsr, ?_⟩
    rw [← e.tsum_eq, tsum_congr hrew, hsp1.tsum_add hsp2]
    have ht1 : ∑' p : ℕ × (Fin r → ℕ),
        ((2 : ℝ) ^ (p.1 + 1))⁻¹ * (((2 : ℝ) ^ wordSum0 p.2)⁻¹ * ((wordNum3 p.2 : ℝ) / (2 : ℝ) ^ wordSum0 p.2)) =
        (r : ℝ) / 3 := by
      rw [← hs2_1.tsum_mul_tsum ih.1 hsp1, ht2_1, ih.2, one_mul]
    have ht2 : ∑' p : ℕ × (Fin r → ℕ),
        (3 : ℝ) ^ r * (((4 : ℝ) ^ (p.1 + 1))⁻¹ * ((4 : ℝ) ^ wordSum0 p.2)⁻¹) = 1 / 3 := by
      rw [tsum_mul_left, ← hs4_1.tsum_mul_tsum hs4_r.1 hsp2_base, ht4_1, hs4_r.2]
      have h3r : ((4 : ℝ) - 1)⁻¹ ^ r = ((3 : ℝ) ^ r)⁻¹ := by rw [← inv_pow]; norm_num
      rw [h3r, mul_left_comm, mul_inv_cancel₀ (by positivity : (3 : ℝ) ^ r ≠ 0), mul_one]
    rw [ht1, ht2]; push_cast; ring

/-- Key `L^2` slice-frequency energy bound: for any `r, t, A : ℕ`, any `c₀ : ZMod (3^(t+1))`,
    and any unit `a : (ZMod (3^(t+1)))ˣ`,
    `∑_{j : ZMod (3^t)} ‖∑_{u ∈ sliceFinset r A} 2^{-A} * eQ 3 (t+1) ((c₀ + 3 j.val) * a * wordRes3 (t+1) u)‖^2`
    is at most `2 * (3^t * 2^{-A}) * (∑_{u ∈ sliceFinset r A} 2^{-A}) + 2 * ∑_{u ∈ sliceFinset r A} 2^{-A} * (wordNum3 u / 2^A)`! -/
private lemma slice_frequency_L2_bound (r t A : ℕ) (c₀ : ZMod (3 ^ (t + 1))) (a : (ZMod (3 ^ (t + 1)))ˣ) :
    ∑ j : ZMod (3 ^ t),
      ‖∑ u ∈ sliceFinset r A, ((((2 : ℝ) ^ A)⁻¹ : ℝ) : ℂ) *
        eQ 3 (t + 1) ((c₀ + 3 * (j.val : ZMod (3 ^ (t + 1)))) * (a : ZMod (3 ^ (t + 1))) *
          wordRes3 (t + 1) u)‖ ^ 2 ≤
    2 * ((3 : ℝ) ^ t * ((2 : ℝ) ^ A)⁻¹) * (∑ _u ∈ sliceFinset r A, ((2 : ℝ) ^ A)⁻¹) +
    2 * ∑ u ∈ sliceFinset r A, ((2 : ℝ) ^ A)⁻¹ * ((wordNum3 u : ℝ) / (2 : ℝ) ^ A) := by
  -- Express `‖S j‖^2` as the real part of `S j * conj (S j)` and swap sums!
  let S : ZMod (3 ^ t) → ℂ := fun j =>
    ∑ u ∈ sliceFinset r A, ((((2 : ℝ) ^ A)⁻¹ : ℝ) : ℂ) *
      eQ 3 (t + 1) ((c₀ + 3 * (j.val : ZMod (3 ^ (t + 1)))) * (a : ZMod (3 ^ (t + 1))) * wordRes3 (t + 1) u)
  have hnorm_sq : ∀ j : ZMod (3 ^ t), (‖S j‖ : ℂ) ^ 2 = S j * starRingEnd ℂ (S j) := fun j => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hsum_C : ((∑ j : ZMod (3 ^ t), ‖S j‖ ^ 2 : ℝ) : ℂ) =
      ∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset r A,
        ((((2 : ℝ) ^ A)⁻¹ * ((2 : ℝ) ^ A)⁻¹ : ℝ) : ℂ) *
          eQ 3 (t + 1) (c₀ * (a : ZMod (3 ^ (t + 1))) * (wordRes3 (t + 1) u - wordRes3 (t + 1) v)) *
          (if (wordNum3 u : ZMod (3 ^ t)) = (wordNum3 v : ZMod (3 ^ t)) then ((3 : ℂ) ^ t) else 0) := by
    push_cast
    simp_rw [hnorm_sq]
    have hexp : ∀ j : ZMod (3 ^ t), S j * starRingEnd ℂ (S j) =
        ∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset r A,
          ((((2 : ℝ) ^ A)⁻¹ * ((2 : ℝ) ^ A)⁻¹ : ℝ) : ℂ) *
            eQ 3 (t + 1) (c₀ * (a : ZMod (3 ^ (t + 1))) * (wordRes3 (t + 1) u - wordRes3 (t + 1) v)) *
            eQ 3 t (j * (projHom 3 (Nat.le_succ t) (a : ZMod (3 ^ (t + 1))) * (wordRes3 t u - wordRes3 t v))) := by
      intro j
      dsimp only [S]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_mul, Complex.conj_ofReal]
      have hconj : starRingEnd ℂ (eQ 3 (t + 1) ((c₀ + 3 * (j.val : ZMod (3 ^ (t + 1)))) * (a : ZMod (3 ^ (t + 1))) * wordRes3 (t + 1) v)) =
          eQ 3 (t + 1) (-((c₀ + 3 * (j.val : ZMod (3 ^ (t + 1)))) * (a : ZMod (3 ^ (t + 1))) * wordRes3 (t + 1) v)) := by
        set z := (c₀ + 3 * (j.val : ZMod (3 ^ (t + 1)))) * (a : ZMod (3 ^ (t + 1))) * wordRes3 (t + 1) v
        have h1 : eQ 3 (t + 1) z * eQ 3 (t + 1) (-z) = 1 := by
          rw [← eQ_add, add_neg_cancel]
          unfold eQ; simp [eReal_zero]
        have h2 : eQ 3 (t + 1) z * starRingEnd ℂ (eQ 3 (t + 1) z) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eQ]; norm_num
        have hne : eQ 3 (t + 1) z ≠ 0 := by intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
        exact mul_left_cancel₀ hne (h2.trans h1.symm)
      rw [hconj]
      have hprod_e : eQ 3 (t + 1) ((c₀ + 3 * (j.val : ZMod (3 ^ (t + 1)))) * (a : ZMod (3 ^ (t + 1))) * wordRes3 (t + 1) u) *
            eQ 3 (t + 1) (-((c₀ + 3 * (j.val : ZMod (3 ^ (t + 1)))) * (a : ZMod (3 ^ (t + 1))) * wordRes3 (t + 1) v)) =
          eQ 3 (t + 1) (c₀ * (a : ZMod (3 ^ (t + 1))) * (wordRes3 (t + 1) u - wordRes3 (t + 1) v)) *
            eQ 3 t (j * (projHom 3 (Nat.le_succ t) (a : ZMod (3 ^ (t + 1))) * (wordRes3 t u - wordRes3 t v))) := by
        rw [← eQ_add]
        have halg : (c₀ + 3 * (j.val : ZMod (3 ^ (t + 1)))) * (a : ZMod (3 ^ (t + 1))) * wordRes3 (t + 1) u +
              -((c₀ + 3 * (j.val : ZMod (3 ^ (t + 1)))) * (a : ZMod (3 ^ (t + 1))) * wordRes3 (t + 1) v) =
            c₀ * (a : ZMod (3 ^ (t + 1))) * (wordRes3 (t + 1) u - wordRes3 (t + 1) v) +
            ((3 : ℕ) : ZMod (3 ^ (t + 1))) * ((j.val : ZMod (3 ^ (t + 1))) *
              ((a : ZMod (3 ^ (t + 1))) * (wordRes3 (t + 1) u - wordRes3 (t + 1) v))) := by
          simp only [Nat.cast_ofNat]; ring
        rw [halg, eQ_add, eQ_q_mul, map_mul, map_mul, map_sub, map_natCast, ZMod.natCast_zmod_val,
            projHom_wordRes3, projHom_wordRes3]
      have hcast2 : ((((2 : ℝ) ^ A)⁻¹ : ℝ) : ℂ) * ((((2 : ℝ) ^ A)⁻¹ : ℝ) : ℂ) =
          ((((2 : ℝ) ^ A)⁻¹ * ((2 : ℝ) ^ A)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [mul_mul_mul_comm, hcast2, hprod_e, ← mul_assoc]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← Finset.mul_sum, sum_eQ_three_pow_eq]
    -- Show `projHom a * (wordRes3 t u - wordRes3 t v) = 0 ↔ (wordNum3 u : ZMod (3^t)) = (wordNum3 v : ZMod (3^t))`!
    have hiff : projHom 3 (Nat.le_succ t) (a : ZMod (3 ^ (t + 1))) * (wordRes3 t u - wordRes3 t v) = 0 ↔
        (wordNum3 u : ZMod (3 ^ t)) = (wordNum3 v : ZMod (3 ^ t)) := by
      have huA : wordSum0 u = A := mem_sliceFinset_iff.mp hu
      have hvA : wordSum0 v = A := mem_sliceFinset_iff.mp hv
      have hau : IsUnit (projHom 3 (Nat.le_succ t) (a : ZMod (3 ^ (t + 1)))) :=
        (a.isUnit).map (projHom 3 (Nat.le_succ t))
      constructor
      · intro h0
        have hdiff0 : wordRes3 t u - wordRes3 t v = 0 := hau.mul_right_eq_zero.mp h0
        have heq : wordRes3 t u = wordRes3 t v := sub_eq_zero.mp hdiff0
        unfold wordRes3 at heq
        rw [huA, hvA] at heq
        have hmul := congrArg (fun q => q * (2 : ZMod (3 ^ t)) ^ A) heq
        have hc : invTwo (3 ^ t) ^ A * (2 : ZMod (3 ^ t)) ^ A = 1 := by
          rw [mul_comm, pow_two_mul_invTwo_three]
        simpa [mul_assoc, hc] using hmul
      · intro heq
        have hres : wordRes3 t u = wordRes3 t v := by
          unfold wordRes3; rw [huA, hvA, heq]
        rw [hres, sub_self, mul_zero]
    by_cases he : (wordNum3 u : ZMod (3 ^ t)) = (wordNum3 v : ZMod (3 ^ t))
    · rw [ite_eq_left (hiff.mpr he), ite_eq_left he]; push_cast; rfl
    · rw [ite_eq_right (fun h => he (hiff.mp h)), ite_eq_right he]; push_cast; rfl
  -- Take `‖·‖` of `hsum_C` and bound by pair-counting!
  have hnn : 0 ≤ ∑ j : ZMod (3 ^ t), ‖S j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle_count : ∑ j : ZMod (3 ^ t), ‖S j‖ ^ 2 ≤
      (3 : ℝ) ^ t * (((2 : ℝ) ^ A)⁻¹ * ((2 : ℝ) ^ A)⁻¹) *
        ∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset r A,
          if (wordNum3 u : ZMod (3 ^ t)) = (wordNum3 v : ZMod (3 ^ t)) then (1 : ℝ) else 0 := by
    calc ∑ j : ZMod (3 ^ t), ‖S j‖ ^ 2
        = ‖((∑ j : ZMod (3 ^ t), ‖S j‖ ^ 2 : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ ≤ ∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset r A,
            ‖((((2 : ℝ) ^ A)⁻¹ * ((2 : ℝ) ^ A)⁻¹ : ℝ) : ℂ) *
              eQ 3 (t + 1) (c₀ * (a : ZMod (3 ^ (t + 1))) * (wordRes3 (t + 1) u - wordRes3 (t + 1) v)) *
              (if (wordNum3 u : ZMod (3 ^ t)) = (wordNum3 v : ZMod (3 ^ t)) then ((3 : ℂ) ^ t) else 0)‖ := by
          rw [hsum_C]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => norm_sum_le _ _)
      _ = _ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs
          · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
                norm_eQ, mul_one, norm_pow, Complex.norm_ofNat]; ring
          · simp
  -- Pair symmetry + injectivity of `wordNum3` on `sliceFinset r A`:
  have hpair_le :
      (∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset r A,
        if (wordNum3 u : ZMod (3 ^ t)) = (wordNum3 v : ZMod (3 ^ t)) then (1 : ℝ) else 0) ≤
      2 * ∑ u ∈ sliceFinset r A, (1 + (wordNum3 u : ℝ) / (3 : ℝ) ^ t) := by
    -- Split `if cong then 1 else 0 ≤ (if cong ∧ num v ≤ num u then 1 else 0) + (if cong ∧ num u ≤ num v then 1 else 0)`!
    have hpt : ∀ u v : Fin r → ℕ,
        (if (wordNum3 u : ZMod (3 ^ t)) = (wordNum3 v : ZMod (3 ^ t)) then (1 : ℝ) else 0) ≤
        (if (wordNum3 u : ZMod (3 ^ t)) = (wordNum3 v : ZMod (3 ^ t)) ∧ wordNum3 v ≤ wordNum3 u then (1 : ℝ) else 0) +
        (if (wordNum3 u : ZMod (3 ^ t)) = (wordNum3 v : ZMod (3 ^ t)) ∧ wordNum3 u ≤ wordNum3 v then (1 : ℝ) else 0) := by
      intro u v
      by_cases hc : (wordNum3 u : ZMod (3 ^ t)) = (wordNum3 v : ZMod (3 ^ t))
      · rcases le_total (wordNum3 v) (wordNum3 u) with h1 | h2
        · rw [ite_eq_left hc, ite_eq_left ⟨hc, h1⟩]; split_ifs <;> linarith
        · have h2' : (if (wordNum3 u : ZMod (3 ^ t)) = (wordNum3 v : ZMod (3 ^ t)) ∧ wordNum3 u ≤ wordNum3 v then (1 : ℝ) else 0) = 1 :=
            ite_eq_left ⟨hc, h2⟩
          rw [ite_eq_left hc, h2']; split_ifs <;> linarith
      · simp [hc]
    have hsymm :
        (∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset r A,
          if (wordNum3 u : ZMod (3 ^ t)) = (wordNum3 v : ZMod (3 ^ t)) ∧ wordNum3 u ≤ wordNum3 v then (1 : ℝ) else 0) =
        ∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset r A,
          if (wordNum3 u : ZMod (3 ^ t)) = (wordNum3 v : ZMod (3 ^ t)) ∧ wordNum3 v ≤ wordNum3 u then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        by_cases h : (wordNum3 v : ZMod (3 ^ t)) = (wordNum3 u : ZMod (3 ^ t)) ∧ wordNum3 v ≤ wordNum3 u
        · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2⟩]
        · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.1.symm, h'.2⟩]
    have hinner : ∀ u ∈ sliceFinset r A,
        (∑ v ∈ sliceFinset r A,
          if (wordNum3 u : ZMod (3 ^ t)) = (wordNum3 v : ZMod (3 ^ t)) ∧ wordNum3 v ≤ wordNum3 u then (1 : ℝ) else 0) ≤
        1 + (wordNum3 u : ℝ) / (3 : ℝ) ^ t := by
      intro u hu
      set T := (sliceFinset r A).filter (fun v => (wordNum3 u : ZMod (3 ^ t)) = (wordNum3 v : ZMod (3 ^ t)) ∧ wordNum3 v ≤ wordNum3 u)
      have hsum_card : (∑ v ∈ sliceFinset r A,
          if (wordNum3 u : ZMod (3 ^ t)) = (wordNum3 v : ZMod (3 ^ t)) ∧ wordNum3 v ≤ wordNum3 u then (1 : ℝ) else 0) =
          (T.card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_card]
      -- Map `v ∈ T ↦ (wordNum3 u - wordNum3 v) / 3^t ∈ Finset.range (wordNum3 u / 3^t + 1)` injectively!
      have hcard_le : T.card ≤ wordNum3 u / 3 ^ t + 1 := by
        have hmaps : ∀ v ∈ T, (wordNum3 u - wordNum3 v) / 3 ^ t ∈ Finset.range (wordNum3 u / 3 ^ t + 1) := by
          intro v hv
          rw [Finset.mem_range]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le _ _))
        have hinj : Set.InjOn (fun v => (wordNum3 u - wordNum3 v) / 3 ^ t) (T : Set (Fin r → ℕ)) := by
          intro v₁ hv₁ v₂ hv₂ heq
          have hv₁' := Finset.mem_filter.mp hv₁
          have hv₂' := Finset.mem_filter.mp hv₂
          have hdvd1 : 3 ^ t ∣ (wordNum3 u - wordNum3 v₁) := by
            rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hv₁'.2.2, hv₁'.2.1, sub_self]
          have hdvd2 : 3 ^ t ∣ (wordNum3 u - wordNum3 v₂) := by
            rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hv₂'.2.2, hv₂'.2.1, sub_self]
          have hsub_eq : wordNum3 u - wordNum3 v₁ = wordNum3 u - wordNum3 v₂ := by
            dsimp only at heq
            rw [← Nat.mul_div_cancel' hdvd1, ← Nat.mul_div_cancel' hdvd2, heq]
          have hnum_eq : wordNum3 v₁ = wordNum3 v₂ := by omega
          exact wordNum3_inj_of_wordSum0_eq
            ((mem_sliceFinset_iff.mp hv₁'.1).trans (mem_sliceFinset_iff.mp hv₂'.1).symm) hnum_eq
        simpa using Finset.card_le_card_of_injOn _ hmaps hinj
      have hcast : (T.card : ℝ) ≤ (wordNum3 u / 3 ^ t : ℕ) + 1 := by exact_mod_cast hcard_le
      have hdiv_le : ((wordNum3 u / 3 ^ t : ℕ) : ℝ) ≤ (wordNum3 u : ℝ) / (3 : ℝ) ^ t := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ t)]
        exact_mod_cast Nat.div_mul_le_self (wordNum3 u) (3 ^ t)
      linarith
    have hsplit_sum :
        (∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset r A,
          if (wordNum3 u : ZMod (3 ^ t)) = (wordNum3 v : ZMod (3 ^ t)) then (1 : ℝ) else 0) ≤
        2 * ∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset r A,
          if (wordNum3 u : ZMod (3 ^ t)) = (wordNum3 v : ZMod (3 ^ t)) ∧ wordNum3 v ≤ wordNum3 u then (1 : ℝ) else 0 := by
      calc _ ≤ ∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset r A,
              ((if (wordNum3 u : ZMod (3 ^ t)) = (wordNum3 v : ZMod (3 ^ t)) ∧ wordNum3 v ≤ wordNum3 u then (1 : ℝ) else 0) +
               (if (wordNum3 u : ZMod (3 ^ t)) = (wordNum3 v : ZMod (3 ^ t)) ∧ wordNum3 u ≤ wordNum3 v then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpt u v
        _ = (∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset r A,
              if (wordNum3 u : ZMod (3 ^ t)) = (wordNum3 v : ZMod (3 ^ t)) ∧ wordNum3 v ≤ wordNum3 u then (1 : ℝ) else 0) +
            (∑ u ∈ sliceFinset r A, ∑ v ∈ sliceFinset r A,
              if (wordNum3 u : ZMod (3 ^ t)) = (wordNum3 v : ZMod (3 ^ t)) ∧ wordNum3 u ≤ wordNum3 v then (1 : ℝ) else 0) := by
            simp_rw [Finset.sum_add_distrib]
        _ = _ := by rw [hsymm]; ring
    exact hsplit_sum.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by norm_num))
  calc ∑ j : ZMod (3 ^ t), ‖S j‖ ^ 2
      ≤ (3 : ℝ) ^ t * (((2 : ℝ) ^ A)⁻¹ * ((2 : ℝ) ^ A)⁻¹) *
          (2 * ∑ u ∈ sliceFinset r A, (1 + (wordNum3 u : ℝ) / (3 : ℝ) ^ t)) :=
        hle_count.trans (mul_le_mul_of_nonneg_left hpair_le (by positivity))
    _ = 2 * ((3 : ℝ) ^ t * ((2 : ℝ) ^ A)⁻¹) * (∑ _u ∈ sliceFinset r A, ((2 : ℝ) ^ A)⁻¹) +
        2 * ∑ u ∈ sliceFinset r A, ((2 : ℝ) ^ A)⁻¹ * ((wordNum3 u : ℝ) / (2 : ℝ) ^ A) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        have h3ne : (3 : ℝ) ^ t ≠ 0 := by positivity
        field_simp [h3ne]

/-- Elementary exponential-vs-polynomial domination: for every `r ∈ (0, 1)` and `A : ℕ`,
    `∃ C > 0, ∀ n ≥ 1, r ^ n ≤ C / n ^ A`. -/
private lemma pow_le_const_div_pow {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → r ^ n ≤ C / (n : ℝ) ^ A := by
  have hlog : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
  set c : ℝ := -Real.log r
  set C : ℝ := (Nat.factorial A : ℝ) / c ^ A
  refine ⟨C, by positivity, fun n hn => ?_⟩
  have hr_eq : r ^ n = (Real.exp (c * (n : ℝ)))⁻¹ := by
    rw [← Real.exp_neg, show -(c * (n : ℝ)) = Real.log r * (n : ℝ) by dsimp only [c]; ring,
        ← Real.rpow_def_of_pos hr0, Real.rpow_natCast]
  have hexp_ge : (c * (n : ℝ)) ^ A / (Nat.factorial A : ℝ) ≤ Real.exp (c * (n : ℝ)) :=
    Real.pow_div_factorial_le_exp (c * (n : ℝ)) (by positivity) A
  rw [hr_eq, le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ A),
      inv_mul_le_iff₀ (Real.exp_pos _)]
  have h1 : (n : ℝ) ^ A = C * ((c * (n : ℝ)) ^ A / (Nat.factorial A : ℝ)) := by
    dsimp only [C]; rw [mul_pow]; field_simp [hlog.ne', (Nat.cast_pos.mpr (Nat.factorial_pos A)).ne']
  calc (n : ℝ) ^ A = C * ((c * (n : ℝ)) ^ A / (Nat.factorial A : ℝ)) := h1
    _ ≤ C * Real.exp (c * (n : ℝ)) := mul_le_mul_of_nonneg_left hexp_ge (by positivity)
    _ = Real.exp (c * (n : ℝ)) * C := mul_comm _ _

/-- **Pillar 2B (`theorem_fixed_n1_pair_difference_bound`):**
    100% Unconditional fixed-`n = 1` pair-correlation difference bound with EXACT `4^{-k}`
    cancellation (Wave 251B + Wave 252A + Wave 255D Theorem 1A):
    for EVERY `A : ℕ`, there exist `ρ_bad ∈ (0, 1)` and `C₁, C₂ > 0` such that for ALL `k ≥ 1`
    and ALL `t ≥ 2`:
    `4^{-k} * |F_{t+1}(4^k, t_k) - F_t(4^k, t_k)| ≤ C₁ * exp(2 θ k) * ρ_bad^t + C₂ * 4^{-k} / t^A`! -/
theorem theorem_fixed_n1_pair_difference_bound (A : ℕ) :
    ∃ (ρ_bad C₁ C₂ : ℝ),
      0 < ρ_bad ∧ ρ_bad < 1 ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (k : ℕ), 1 ≤ k → ∀ (t : ℕ), 2 ≤ t →
        ((4 : ℝ) ^ k)⁻¹ *
          |syrPairCorr 3 (1 / 2) (t + 1) ((4 : ZMod (3 ^ (t + 1))) ^ k) (tShift 3 k : ZMod (3 ^ (t + 1))) -
           syrPairCorr 3 (1 / 2) t ((4 : ZMod (3 ^ t)) ^ k) (tShift 3 k : ZMod (3 ^ t))| ≤
        C₁ * Real.exp (2 * thetaTilt * k) * ρ_bad ^ t + C₂ * ((4 : ℝ) ^ k)⁻¹ / (t : ℝ) ^ A := by
  obtain ⟨M_split, ρ_bad, C_bad, hM200, hρb0, hρb1, hCbad_pos, hbad_thm⟩ := theorem_bad_path_exp_decay
  obtain ⟨C_sl, hCsl_pos, hsl_thm⟩ := theorem_shifted_slice_superpoly_fourier_decay (A + 3)
  obtain ⟨C_tail, hCtail_pos, htail_pow⟩ := pow_le_const_div_pow (r := (64 / 243 : ℝ)) (by norm_num) (by norm_num) (A + 2)
  -- Finite-`t` (`2 ≤ t < M_split`) ceiling `M_fin` folded into `C₁`:
  set M_fin : ℝ := ∑ j ∈ Finset.range (M_split + 1), syrL2Sq 3 (1 / 2) j
  have hMfin_nn : 0 ≤ M_fin := Finset.sum_nonneg fun j _ =>
    (F_pair_nonneg j (collatzPairState 1 le_rfl)).trans (F_pair_le_syrL2Sq j _)
  set C₁ : ℝ := C_bad + (2 * M_fin + 1) / ρ_bad ^ M_split
  set C₂ : ℝ := 24 * (7 * C_sl + C_tail) * (2 * (M_split : ℝ)) ^ (A + 2)
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨ρ_bad, C₁, C₂, hρb0, hρb1, hC₁_pos, hC₂_pos, ?_⟩
  intro k hk t ht2
  set x₀ : PairState := collatzPairState k hk
  have hpair_eq :
      syrPairCorr 3 (1 / 2) (t + 1) ((4 : ZMod (3 ^ (t + 1))) ^ k) (tShift 3 k : ZMod (3 ^ (t + 1))) -
      syrPairCorr 3 (1 / 2) t ((4 : ZMod (3 ^ t)) ^ k) (tShift 3 k : ZMod (3 ^ t)) =
      F_pair (t + 1) x₀ - F_pair t x₀ := by
    unfold F_pair; rw [(collatzPairState_mod k hk (t + 1)).1, (collatzPairState_mod k hk (t + 1)).2,
      (collatzPairState_mod k hk t).1, (collatzPairState_mod k hk t).2]
  rw [hpair_eq]
  -- Case 1: small `t < M_split` handled trivially by `M_fin / ρ_bad^M_split * ρ_bad^t`!
  by_cases htM : t < M_split
  · have hK_le : ∀ j ≤ M_split, syrL2Sq 3 (1 / 2) j ≤ M_fin := fun j hj =>
      Finset.single_le_sum (f := fun i => syrL2Sq 3 (1 / 2) i)
        (fun i _ => (F_pair_nonneg i x₀).trans (F_pair_le_syrL2Sq i x₀))
        (Finset.mem_range.mpr (by omega))
    have habs_le : |F_pair (t + 1) x₀ - F_pair t x₀| ≤ 2 * M_fin := by
      have h1 : 0 ≤ F_pair (t + 1) x₀ := F_pair_nonneg _ _
      have h2 : 0 ≤ F_pair t x₀ := F_pair_nonneg _ _
      have h3 : F_pair (t + 1) x₀ ≤ M_fin := (F_pair_le_syrL2Sq _ _).trans (hK_le (t + 1) (by omega))
      have h4 : F_pair t x₀ ≤ M_fin := (F_pair_le_syrL2Sq _ _).trans (hK_le t (by omega))
      rw [abs_le]; constructor <;> linarith
    have h4k_le : ((4 : ℝ) ^ k)⁻¹ ≤ Real.exp (2 * thetaTilt * k) :=
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))).trans
        (Real.one_le_exp (by have := thetaTilt_pos; positivity))
    have hρ_le : ρ_bad ^ M_split ≤ ρ_bad ^ t := pow_le_pow_of_le_one hρb0.le hρb1.le (by omega)
    have h1 : (2 * M_fin) ≤ ((2 * M_fin + 1) / ρ_bad ^ M_split) * ρ_bad ^ t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hρb0 M_split)]
      nlinarith [pow_pos hρb0 M_split]
    calc ((4 : ℝ) ^ k)⁻¹ * |F_pair (t + 1) x₀ - F_pair t x₀|
        ≤ Real.exp (2 * thetaTilt * k) * (2 * M_fin) :=
          mul_le_mul h4k_le habs_le (abs_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp (2 * thetaTilt * k) * (((2 * M_fin + 1) / ρ_bad ^ M_split) * ρ_bad ^ t) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ C₁ * Real.exp (2 * thetaTilt * k) * ρ_bad ^ t := by
          have hpos : 0 < Real.exp (2 * thetaTilt * k) * ρ_bad ^ t := mul_pos (Real.exp_pos _) (pow_pos hρb0 t)
          dsimp only [C₁]; nlinarith
      _ ≤ C₁ * Real.exp (2 * thetaTilt * k) * ρ_bad ^ t + C₂ * ((4 : ℝ) ^ k)⁻¹ / (t : ℝ) ^ A := by
          linarith [show 0 ≤ C₂ * ((4 : ℝ) ^ k)⁻¹ / (t : ℝ) ^ A by positivity]
  -- Case 2: main regime `M_split ≤ t`! Split `t = r + q` with `q = t / M_split ≥ 1`!
  push Not at htM
  set q : ℕ := t / M_split
  set r : ℕ := t - q
  have hq1 : 1 ≤ q := Nat.div_pos htM (by omega)
  have hrq : r + q = t := Nat.sub_add_cancel (Nat.div_le_self t M_split)
  have ht_le_2Mq : (t : ℝ) ≤ 2 * (M_split : ℝ) * (q : ℝ) := by
    have h1 : t < M_split * (q + 1) := by
      have hdiv : t < q * M_split + M_split := Nat.lt_div_mul_add (a := t) (b := M_split) (by omega : 0 < M_split)
      nlinarith
    have h2 : q + 1 ≤ 2 * q := by omega
    have h3 : t ≤ M_split * (2 * q) := (le_of_lt h1).trans (Nat.mul_le_mul_left M_split h2)
    have h3R : (t : ℝ) ≤ (M_split : ℝ) * (2 * (q : ℝ)) := by exact_mod_cast h3
    linarith
  -- Unroll `F_{t+1}(x₀) - F_t(x₀)` via `pairPathApply (r + q)` and split into BAD + GOOD paths!
  have hunroll : F_pair (t + 1) x₀ - F_pair t x₀ = pairPathApply (r + q) (fun y => F_pair 1 y - 1) x₀ := by
    rw [hrq]; exact F_pair_succ_sub_eq_pairPathApply t x₀
  rw [hunroll]
  let termP : (Fin (r + q) → ℕ) × (Fin (r + q) → ℕ) → ℝ := fun p =>
    if h : pairPathValid x₀ p.1 p.2 then
      (3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ wordSum0 p.1)⁻¹ * ((2 : ℝ) ^ wordSum0 p.2)⁻¹ * (F_pair 1 h.choose - 1)
    else 0
  have hs_termP : Summable termP :=
    summable_pairPathApply_term (r + q) (by norm_num : (0 : ℝ) ≤ 1)
      (fun y => (F_pair_one_sub_one_fourier y).2) x₀
  have hs_good : Summable (fun p => if isGoodPairPath r q p.1 p.2 then termP p else 0) :=
    Summable.of_norm_bounded (g := fun p => ‖termP p‖) hs_termP.norm (fun p => by by_cases h : isGoodPairPath r q p.1 p.2 <;> simp [h])
  have hs_bad : Summable (fun p => if ¬ isGoodPairPath r q p.1 p.2 then termP p else 0) :=
    Summable.of_norm_bounded (g := fun p => ‖termP p‖) hs_termP.norm (fun p => by by_cases h : isGoodPairPath r q p.1 p.2 <;> simp [h])
  have hsplit_BG : pairPathApply (r + q) (fun y => F_pair 1 y - 1) x₀ =
      (∑' p, if ¬ isGoodPairPath r q p.1 p.2 then termP p else 0) +
      (∑' p, if isGoodPairPath r q p.1 p.2 then termP p else 0) := by
    rw [← hs_bad.tsum_add hs_good]
    exact tsum_congr fun p => by dsimp only [termP]; by_cases hg : isGoodPairPath r q p.1 p.2 <;> simp [hg]
  -- Bound the BAD part directly by `theorem_bad_path_exp_decay`!
  have hbad_bound : ((4 : ℝ) ^ k)⁻¹ * |∑' p, if ¬ isGoodPairPath r q p.1 p.2 then termP p else 0| ≤
      C₁ * Real.exp (2 * thetaTilt * k) * ρ_bad ^ t := by
    have hsum2_rq := summable_and_tsum_inv_pow_wordSum0 (s := 2) (by norm_num) (r + q)
    have hs_dom : Summable (fun p : (Fin (r + q) → ℕ) × (Fin (r + q) → ℕ) =>
        if pairPathValid x₀ p.1 p.2 ∧ ¬ isGoodPairPath r q p.1 p.2 then
          (3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ wordSum0 p.1)⁻¹ * ((2 : ℝ) ^ wordSum0 p.2)⁻¹ else 0) :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; positivity])
        (((Summable.mul_of_nonneg hsum2_rq.1 hsum2_rq.1 (fun _ => by positivity) (fun _ => by positivity)).mul_left ((3 : ℝ) ^ (r + q))).congr
          fun (p : (Fin (r + q) → ℕ) × (Fin (r + q) → ℕ)) => by ring)
    have h1 : |∑' p, if ¬ isGoodPairPath r q p.1 p.2 then termP p else 0| ≤
        ∑' p : (Fin (r + q) → ℕ) × (Fin (r + q) → ℕ), if pairPathValid x₀ p.1 p.2 ∧ ¬ isGoodPairPath r q p.1 p.2 then
          (3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ wordSum0 p.1)⁻¹ * ((2 : ℝ) ^ wordSum0 p.2)⁻¹ else 0 := by
      have hnorm := norm_tsum_le_tsum_norm hs_bad.norm
      rw [Real.norm_eq_abs] at hnorm
      refine hnorm.trans (Summable.tsum_le_tsum (fun (p : (Fin (r + q) → ℕ) × (Fin (r + q) → ℕ)) => ?_) hs_bad.norm hs_dom)
      by_cases hnb : ¬ isGoodPairPath r q p.1 p.2
      · rw [ite_eq_left hnb]; dsimp only [termP]
        by_cases hv : pairPathValid x₀ p.1 p.2
        · rw [dite_eq_left hv, ite_eq_left ⟨hv, hnb⟩, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (F_pair_one_sub_one_fourier _).2
        · rw [dite_eq_right hv, ite_eq_right (fun h => hv h.1), norm_zero]
      · rw [ite_eq_right hnb, ite_eq_right (fun h => hnb h.2), norm_zero]
    have h2 := hbad_thm k hk t htM
    dsimp only at h2
    have hCbad_le : C_bad ≤ C₁ := by dsimp only [C₁]; linarith [show 0 ≤ (2 * M_fin + 1) / ρ_bad ^ M_split by positivity]
    calc ((4 : ℝ) ^ k)⁻¹ * |∑' p, if ¬ isGoodPairPath r q p.1 p.2 then termP p else 0|
        ≤ ((4 : ℝ) ^ k)⁻¹ * _ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ C_bad * Real.exp (2 * thetaTilt * k) * ρ_bad ^ t := h2
      _ ≤ C₁ * Real.exp (2 * thetaTilt * k) * ρ_bad ^ t := by
          have := mul_le_mul_of_nonneg_right hCbad_le
            (mul_nonneg (Real.exp_pos (2 * thetaTilt * k)).le (pow_nonneg hρb0.le t))
          linarith
  -- Bound the GOOD part by `C₂ / t^A` via Syracuse-product factorization!
  have hgood_bound : |∑' p, if isGoodPairPath r q p.1 p.2 then termP p else 0| ≤ C₂ / (t : ℝ) ^ A := by
    -- Switch to `ℂ` via `|x| = ‖(x : ℂ)‖` and rewrite via `eSplit` (`Fin (r+q) ≃ Fin r × Fin q`)!
    let eSplit : ((Fin r → ℕ) × (Fin r → ℕ)) × ((Fin q → ℕ) × (Fin q → ℕ)) ≃
        (Fin (r + q) → ℕ) × (Fin (r + q) → ℕ) :=
      { toFun := fun a => (wordAppend a.1.1 a.2.1, wordAppend a.1.2 a.2.2)
        invFun := fun p => ((wordPrefix p.1, wordPrefix p.2), (wordSuffix p.1, wordSuffix p.2))
        left_inv := fun ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩ => by
          ext i <;> simp [wordPrefix, wordSuffix, wordAppend, Fin.append_left, Fin.append_right]
        right_inv := fun ⟨u, v⟩ => Prod.ext ((wordSplitEquiv r q).left_inv u) ((wordSplitEquiv r q).left_inv v) }
    set goodIdx : Finset ℕ := (Finset.Icc 0 (6 * r)).filter (fun B => (8 / 5 : ℝ) * ((r + q : ℕ) : ℝ) < (B : ℝ))
    have hgood_mem : ∀ u₁ : Fin r → ℕ,
        ((8 / 5 : ℝ) * ((r + q : ℕ) : ℝ) < (wordSum0 u₁ : ℝ) ∧ wordSum0 u₁ ≤ 6 * r) ↔ wordSum0 u₁ ∈ goodIdx := by
      intro u₁; simp [goodIdx, and_comm]
    -- Good-path sum as a finite sum over `B₁, C₁ ∈ goodIdx` and `tsum` over `B₂, C₂ : ℕ`!
    let termC : (Fin (r + q) → ℕ) × (Fin (r + q) → ℕ) → ℂ := fun p =>
      if isGoodPairPath r q p.1 p.2 then (termP p : ℂ) else 0
    have hs_termC : Summable termC := by
      have hrew : termC = fun p => ((if isGoodPairPath r q p.1 p.2 then termP p else 0 : ℝ) : ℂ) := by
        ext p; dsimp only [termC]; split_ifs <;> simp
      rw [hrew]; exact Complex.ofRealCLM.summable hs_good
    have hcast_good : ((∑' p, if isGoodPairPath r q p.1 p.2 then termP p else 0 : ℝ) : ℂ) = ∑' p, termC p := by
      have hmap := Complex.ofRealCLM.map_tsum hs_good
      exact hmap.trans (tsum_congr fun p => by dsimp only [termC]; split_ifs <;> simp)
    -- For each `B₁, C₁ ∈ goodIdx` and `B₂, C₂ : ℕ`, define the exact slice block `blockS B₁ C₁ B₂ C₂ : ℂ`!
    let blockS (B₁ C₁ B₂ C₂ : ℕ) : ℂ :=
      ∑ u₁ ∈ sliceFinset r B₁, ∑ v₁ ∈ sliceFinset r C₁,
        ∑ u₂ ∈ sliceFinset q B₂, ∑ v₂ ∈ sliceFinset q C₂,
          if h : pairPathValid x₀ (wordAppend u₁ u₂) (wordAppend v₁ v₂) then
            ((((3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ (B₁ + B₂))⁻¹ * ((2 : ℝ) ^ (C₁ + C₂))⁻¹) : ℝ) : ℂ) *
              ((F_pair 1 h.choose - 1 : ℝ) : ℂ)
          else 0
    -- Factor `∑' p, termC p` into `∑ B₁ ∈ goodIdx, ∑ C₁ ∈ goodIdx, ∑' bc2 : ℕ × ℕ, blockS B₁ C₁ bc2.1 bc2.2`!
    have hfactor_sum : ∑' p, termC p =
        ∑ B₁ ∈ goodIdx, ∑ C₁ ∈ goodIdx, ∑' bc2 : ℕ × ℕ, blockS B₁ C₁ bc2.1 bc2.2 := by
      have hse : Summable (fun a => termC (eSplit a)) := (eSplit.summable_iff (f := termC)).mpr hs_termC
      rw [← eSplit.tsum_eq, hse.tsum_prod]
      -- Outer `tsum` over `(u₁, v₁) : (Fin r → ℕ) × (Fin r → ℕ)` has finite support `goodIdx ×ˢ goodIdx` slices!
      set Ugood : Finset ((Fin r → ℕ) × (Fin r → ℕ)) :=
        (goodIdx.biUnion (sliceFinset r)) ×ˢ (goodIdx.biUnion (sliceFinset r))
      rw [tsum_eq_sum (s := Ugood) (fun uv huv => by
        refine tsum_zero_of fun sw => ?_
        dsimp only [termC, eSplit, Equiv.coe_fn_mk]
        refine ite_eq_right fun hg => huv ?_
        unfold isGoodPairPath at hg
        have hp1 : wordPrefix (wordAppend uv.1 sw.1) = uv.1 := by ext i; simp [wordPrefix, wordAppend, Fin.append_left]
        have hp2 : wordPrefix (wordAppend uv.2 sw.2) = uv.2 := by ext i; simp [wordPrefix, wordAppend, Fin.append_left]
        rw [hp1, hp2] at hg
        exact Finset.mem_product.mpr
          ⟨Finset.mem_biUnion.mpr ⟨wordSum0 uv.1, (hgood_mem uv.1).mp ⟨hg.1, hg.2.1⟩, mem_sliceFinset_iff.mpr rfl⟩,
           Finset.mem_biUnion.mpr ⟨wordSum0 uv.2, (hgood_mem uv.2).mp ⟨hg.2.2.1, hg.2.2.2⟩, mem_sliceFinset_iff.mpr rfl⟩⟩)]
      -- Rewrite finite sum over `Ugood` as `∑ B₁ ∈ goodIdx, ∑ C₁ ∈ goodIdx, ∑ u₁ ∈ sliceFinset r B₁, ∑ v₁ ∈ sliceFinset r C₁`!
      have hdisj : Set.PairwiseDisjoint (goodIdx : Set ℕ) (sliceFinset r) := fun B₁ _ B₂ _ hne =>
        Finset.disjoint_left.mpr fun u hu1 hu2 => hne ((mem_sliceFinset_iff.mp hu1).symm.trans (mem_sliceFinset_iff.mp hu2))
      rw [Finset.sum_product, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun B₁ hB₁ => ?_
      -- Swap `∑ u₁` and `∑ v₁ ∈ goodIdx.biUnion ...`
      have hswap : ∑ u₁ ∈ sliceFinset r B₁, ∑ v₁ ∈ goodIdx.biUnion (sliceFinset r),
            (∑' sw : (Fin q → ℕ) × (Fin q → ℕ), termC (eSplit ((u₁, v₁), sw))) =
          ∑ C₁ ∈ goodIdx, ∑ u₁ ∈ sliceFinset r B₁, ∑ v₁ ∈ sliceFinset r C₁,
            (∑' sw : (Fin q → ℕ) × (Fin q → ℕ), termC (eSplit ((u₁, v₁), sw))) := by
        trans (∑ u₁ ∈ sliceFinset r B₁, ∑ C₁ ∈ goodIdx, ∑ v₁ ∈ sliceFinset r C₁,
          ∑' sw : (Fin q → ℕ) × (Fin q → ℕ), termC (eSplit ((u₁, v₁), sw)))
        · refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_biUnion hdisj
        · rw [Finset.sum_comm]
      rw [hswap]
      refine Finset.sum_congr rfl fun C₁ hC₁ => ?_
      -- For fixed `B₁, C₁ ∈ goodIdx`, rewrite each `(u₁, v₁)`'s `tsum` over `(u₂, v₂)` as `tsum` over `(B₂, C₂)`!
      have hinner_slice : ∀ u₁ ∈ sliceFinset r B₁, ∀ v₁ ∈ sliceFinset r C₁,
          (∑' sw : (Fin q → ℕ) × (Fin q → ℕ), termC (eSplit ((u₁, v₁), sw))) =
          ∑' bc2 : ℕ × ℕ, ∑ u₂ ∈ sliceFinset q bc2.1, ∑ v₂ ∈ sliceFinset q bc2.2,
            if h : pairPathValid x₀ (wordAppend u₁ u₂) (wordAppend v₁ v₂) then
              ((((3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ (B₁ + bc2.1))⁻¹ * ((2 : ℝ) ^ (C₁ + bc2.2))⁻¹) : ℝ) : ℂ) *
                ((F_pair 1 h.choose - 1 : ℝ) : ℂ)
            else 0 := by
        intro u₁ hu₁ v₁ hv₁
        have hsu : wordSum0 u₁ = B₁ := mem_sliceFinset_iff.mp hu₁
        have hsv : wordSum0 v₁ = C₁ := mem_sliceFinset_iff.mp hv₁
        have hs_sw : Summable (fun sw : (Fin q → ℕ) × (Fin q → ℕ) => termC (eSplit ((u₁, v₁), sw))) :=
          hse.prod_factor (u₁, v₁)
        have hgood_uv : ∀ u₂ v₂ : Fin q → ℕ, isGoodPairPath r q (wordAppend u₁ u₂) (wordAppend v₁ v₂) := fun u₂ v₂ => by
          unfold isGoodPairPath
          have hp1 : wordPrefix (wordAppend u₁ u₂) = u₁ := by ext i; simp [wordPrefix, wordAppend, Fin.append_left]
          have hp2 : wordPrefix (wordAppend v₁ v₂) = v₁ := by ext i; simp [wordPrefix, wordAppend, Fin.append_left]
          rw [hp1, hp2]
          have hb1 := (hgood_mem u₁).mpr (hsu ▸ hB₁)
          have hc1 := (hgood_mem v₁).mpr (hsv ▸ hC₁)
          exact ⟨hb1.1, hb1.2, hc1.1, hc1.2⟩
        -- Group `(u₂, v₂)` by `(wordSum0 u₂, wordSum0 v₂) : ℕ × ℕ` via `tsum_sigma'`!
        let e2 : (Σ bc : ℕ × ℕ, {p : (Fin q → ℕ) × (Fin q → ℕ) // wordSum0 p.1 = bc.1 ∧ wordSum0 p.2 = bc.2}) ≃
            (Fin q → ℕ) × (Fin q → ℕ) :=
          { toFun := fun p => p.2.1
            invFun := fun sw => ⟨(wordSum0 sw.1, wordSum0 sw.2), sw, rfl, rfl⟩
            left_inv := fun ⟨⟨B₂, C₂⟩, ⟨⟨u₂, v₂⟩, ⟨h1, h2⟩⟩⟩ => by
              dsimp only at h1 h2 ⊢; subst h1; subst h2; rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        have hs_e2 : Summable (fun p => termC (eSplit ((u₁, v₁), e2 p))) :=
          (e2.summable_iff (f := fun sw => termC (eSplit ((u₁, v₁), sw)))).mpr hs_sw
        rw [← e2.tsum_eq, hs_e2.tsum_sigma' (fun _ => hs_e2.comp_injective sigma_mk_injective)]
        refine tsum_congr fun ⟨B₂, C₂⟩ => ?_
        dsimp only [e2, Equiv.coe_fn_mk]
        let eBC : {p : (Fin q → ℕ) × (Fin q → ℕ) // wordSum0 p.1 = B₂ ∧ wordSum0 p.2 = C₂} ≃
            {p // p ∈ sliceFinset q B₂ ×ˢ sliceFinset q C₂} :=
          { toFun := fun p => ⟨p.1, Finset.mem_product.mpr ⟨mem_sliceFinset_iff.mpr p.2.1, mem_sliceFinset_iff.mpr p.2.2⟩⟩
            invFun := fun p => ⟨p.1, mem_sliceFinset_iff.mp (Finset.mem_product.mp p.2).1,
              mem_sliceFinset_iff.mp (Finset.mem_product.mp p.2).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        change (∑' c : {p : (Fin q → ℕ) × (Fin q → ℕ) // wordSum0 p.1 = B₂ ∧ wordSum0 p.2 = C₂},
          termC (eSplit ((u₁, v₁), (eBC c).1))) = _
        rw [eBC.tsum_eq (fun p => termC (eSplit ((u₁, v₁), p.1))), tsum_fintype]
        change (∑ p ∈ (sliceFinset q B₂ ×ˢ sliceFinset q C₂).attach, termC (eSplit ((u₁, v₁), p.1))) = _
        rw [Finset.sum_attach (sliceFinset q B₂ ×ˢ sliceFinset q C₂) (fun sw => termC (eSplit ((u₁, v₁), sw))),
            Finset.sum_product]
        refine Finset.sum_congr rfl fun u₂ hu₂ => Finset.sum_congr rfl fun v₂ hv₂ => ?_
        dsimp only [termC, termP, eSplit, Equiv.coe_fn_mk]
        rw [ite_eq_left (hgood_uv u₂ v₂)]
        by_cases hv : pairPathValid x₀ (wordAppend u₁ u₂) (wordAppend v₁ v₂)
        · rw [dite_eq_left hv, dite_eq_left hv, wordSum0_wordAppend, wordSum0_wordAppend,
              hsu, hsv, mem_sliceFinset_iff.mp hu₂, mem_sliceFinset_iff.mp hv₂]
          push_cast; rfl
        · rw [dite_eq_right hv, dite_eq_right hv]; simp
      have hs_slq := (sliceProb_summable_and_tsum_le_one q).1
      have hs_uv_bc : ∀ u₁ ∈ sliceFinset r B₁, ∀ v₁ ∈ sliceFinset r C₁,
          Summable (fun bc2 : ℕ × ℕ => ∑ u₂ ∈ sliceFinset q bc2.1, ∑ v₂ ∈ sliceFinset q bc2.2,
            if h : pairPathValid x₀ (wordAppend u₁ u₂) (wordAppend v₁ v₂) then
              ((((3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ (B₁ + bc2.1))⁻¹ * ((2 : ℝ) ^ (C₁ + bc2.2))⁻¹) : ℝ) : ℂ) *
                ((F_pair 1 h.choose - 1 : ℝ) : ℂ)
            else 0) := by
        intro u₁ _ v₁ _
        have hs_dom : Summable (fun bc2 : ℕ × ℕ =>
            ((3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ B₁)⁻¹ * ((2 : ℝ) ^ C₁)⁻¹) * (sliceProb q bc2.1 * sliceProb q bc2.2)) :=
          (Summable.mul_of_nonneg hs_slq hs_slq (sliceProb_nonneg q) (sliceProb_nonneg q)).mul_left _
        refine Summable.of_norm_bounded hs_dom fun ⟨B₂, C₂⟩ => ?_
        calc ‖∑ u₂ ∈ sliceFinset q B₂, ∑ v₂ ∈ sliceFinset q C₂,
              if h : pairPathValid x₀ (wordAppend u₁ u₂) (wordAppend v₁ v₂) then
                ((((3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ (B₁ + B₂))⁻¹ * ((2 : ℝ) ^ (C₁ + C₂))⁻¹) : ℝ) : ℂ) *
                  ((F_pair 1 h.choose - 1 : ℝ) : ℂ)
              else 0‖
            ≤ ∑ u₂ ∈ sliceFinset q B₂, ∑ v₂ ∈ sliceFinset q C₂,
                ((3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ B₁)⁻¹ * ((2 : ℝ) ^ C₁)⁻¹) * (((2 : ℝ) ^ B₂)⁻¹ * ((2 : ℝ) ^ C₂)⁻¹) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u₂ _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun v₂ _ => ?_))
              split_ifs with hv
              · rw [norm_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
                calc (3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ (B₁ + B₂))⁻¹ * ((2 : ℝ) ^ (C₁ + C₂))⁻¹ * |F_pair 1 hv.choose - 1|
                    ≤ (3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ (B₁ + B₂))⁻¹ * ((2 : ℝ) ^ (C₁ + C₂))⁻¹ * 1 :=
                      mul_le_mul_of_nonneg_left (F_pair_one_sub_one_fourier _).2 (by positivity)
                  _ = _ := by rw [pow_add (2 : ℝ) B₁ B₂, pow_add (2 : ℝ) C₁ C₂, mul_inv, mul_inv]; ring
              · rw [norm_zero]; positivity
          _ = ((3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ B₁)⁻¹ * ((2 : ℝ) ^ C₁)⁻¹) * (sliceProb q B₂ * sliceProb q C₂) := by
              unfold sliceProb
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u₂ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
      have hswap_inner :
          ∑ u₁ ∈ sliceFinset r B₁, ∑ v₁ ∈ sliceFinset r C₁,
            (∑' sw : (Fin q → ℕ) × (Fin q → ℕ), termC (eSplit ((u₁, v₁), sw))) =
          ∑' bc2 : ℕ × ℕ, blockS B₁ C₁ bc2.1 bc2.2 := by
        have hstep1 :
            ∑ u₁ ∈ sliceFinset r B₁, ∑ v₁ ∈ sliceFinset r C₁,
              (∑' sw : (Fin q → ℕ) × (Fin q → ℕ), termC (eSplit ((u₁, v₁), sw))) =
            ∑ u₁ ∈ sliceFinset r B₁, ∑ v₁ ∈ sliceFinset r C₁,
              ∑' bc2 : ℕ × ℕ, ∑ u₂ ∈ sliceFinset q bc2.1, ∑ v₂ ∈ sliceFinset q bc2.2,
                if h : pairPathValid x₀ (wordAppend u₁ u₂) (wordAppend v₁ v₂) then
                  ((((3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ (B₁ + bc2.1))⁻¹ * ((2 : ℝ) ^ (C₁ + bc2.2))⁻¹) : ℝ) : ℂ) *
                    ((F_pair 1 h.choose - 1 : ℝ) : ℂ)
                else 0 :=
          Finset.sum_congr rfl fun u₁ hu₁ => Finset.sum_congr rfl fun v₁ hv₁ => hinner_slice u₁ hu₁ v₁ hv₁
        rw [hstep1]
        have hs_v : ∀ u₁ ∈ sliceFinset r B₁,
            Summable (fun bc2 : ℕ × ℕ => ∑ v₁ ∈ sliceFinset r C₁, ∑ u₂ ∈ sliceFinset q bc2.1, ∑ v₂ ∈ sliceFinset q bc2.2,
              if h : pairPathValid x₀ (wordAppend u₁ u₂) (wordAppend v₁ v₂) then
                ((((3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ (B₁ + bc2.1))⁻¹ * ((2 : ℝ) ^ (C₁ + bc2.2))⁻¹) : ℝ) : ℂ) *
                  ((F_pair 1 h.choose - 1 : ℝ) : ℂ)
              else 0) := fun u₁ hu₁ => summable_sum fun v₁ hv₁ => hs_uv_bc u₁ hu₁ v₁ hv₁
        have h1 : ∀ u₁ ∈ sliceFinset r B₁,
            (∑ v₁ ∈ sliceFinset r C₁, ∑' bc2 : ℕ × ℕ, ∑ u₂ ∈ sliceFinset q bc2.1, ∑ v₂ ∈ sliceFinset q bc2.2,
              if h : pairPathValid x₀ (wordAppend u₁ u₂) (wordAppend v₁ v₂) then
                ((((3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ (B₁ + bc2.1))⁻¹ * ((2 : ℝ) ^ (C₁ + bc2.2))⁻¹) : ℝ) : ℂ) *
                  ((F_pair 1 h.choose - 1 : ℝ) : ℂ)
              else 0) =
            ∑' bc2 : ℕ × ℕ, ∑ v₁ ∈ sliceFinset r C₁, ∑ u₂ ∈ sliceFinset q bc2.1, ∑ v₂ ∈ sliceFinset q bc2.2,
              if h : pairPathValid x₀ (wordAppend u₁ u₂) (wordAppend v₁ v₂) then
                ((((3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ (B₁ + bc2.1))⁻¹ * ((2 : ℝ) ^ (C₁ + bc2.2))⁻¹) : ℝ) : ℂ) *
                  ((F_pair 1 h.choose - 1 : ℝ) : ℂ)
              else 0 := fun u₁ hu₁ => (Summable.tsum_finsetSum fun v₁ hv₁ => hs_uv_bc u₁ hu₁ v₁ hv₁).symm
        rw [Finset.sum_congr rfl h1, ← Summable.tsum_finsetSum hs_v]
      exact hswap_inner
    -- Now prove the exact Syracuse-product + Cauchy-Schwarz bound on `‖blockS B₁ C₁ B₂ C₂‖`!
    let sliceExp (B : ℕ) : ℝ := ∑ u ∈ sliceFinset r B, ((2 : ℝ) ^ B)⁻¹ * ((wordNum3 u : ℝ) / (2 : ℝ) ^ B)
    let L_bd (B : ℕ) : ℝ := 2 * sliceProb r B + 2 * sliceExp B
    have hL_nn : ∀ B, 0 ≤ L_bd B := fun B =>
      add_nonneg (mul_nonneg (by norm_num) (sliceProb_nonneg r B))
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity))
    let wB2 (B₂ : ℕ) : ℝ := if B₂ ≤ 6 * q then C_sl / (q : ℝ) ^ (A + 3) else sliceProb q B₂
    have hwB2_nn : ∀ B₂, 0 ≤ wB2 B₂ := fun B₂ => by dsimp only [wB2]; split_ifs <;> [positivity; exact sliceProb_nonneg q B₂]
    have hblock_bound : ∀ B₁ ∈ goodIdx, ∀ C₁ ∈ goodIdx, ∀ B₂ C₂ : ℕ,
        ‖blockS B₁ C₁ B₂ C₂‖ ≤ (2 / 3 : ℝ) * wB2 B₂ * sliceProb q C₂ * Real.sqrt (L_bd B₁) * Real.sqrt (L_bd C₁) := by
      intro B₁ hB₁ C₁ hC₁ B₂ C₂
      -- Key `3^(r+q) * 2^{-B} ≤ 1` for `B ∈ goodIdx` (`(8/5) * (r+q) < B` → `3^(5(r+q)) = 243^(r+q) ≤ 256^(r+q) ≤ 2^(5 B)`)!
      have h32_le1 : ∀ B ∈ goodIdx, (3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ B)⁻¹ ≤ 1 := by
        intro B hB
        have hgt : (8 / 5 : ℝ) * ((r + q : ℕ) : ℝ) < (B : ℝ) := (Finset.mem_filter.mp hB).2
        have hnat : 8 * (r + q) < 5 * B := by
          have h1 : (8 : ℝ) * ((r + q : ℕ) : ℝ) < 5 * (B : ℝ) := by linarith
          exact_mod_cast h1
        have hpow5 : ((3 : ℝ) ^ (r + q)) ^ 5 ≤ ((2 : ℝ) ^ B) ^ 5 := by
          rw [← pow_mul, ← pow_mul, mul_comm (r + q) 5, pow_mul,
              show (3 : ℝ) ^ 5 = 243 by norm_num]
          calc (243 : ℝ) ^ (r + q) ≤ (256 : ℝ) ^ (r + q) :=
                pow_le_pow_left₀ (by norm_num) (by norm_num) (r + q)
            _ = (2 : ℝ) ^ (8 * (r + q)) := by rw [pow_mul]; norm_num
            _ ≤ (2 : ℝ) ^ (B * 5) := pow_le_pow_right₀ (by norm_num) (by omega)
        have h3le2 : (3 : ℝ) ^ (r + q) ≤ (2 : ℝ) ^ B := by
          by_contra hlt; push Not at hlt
          have := pow_lt_pow_left₀ hlt (by positivity) (by omega : 5 ≠ 0)
          linarith
        rw [mul_inv_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ B), one_mul]
        exact h3le2
      -- Fixed mod-3 endpoint multiplier `aEnd` on this `(B₁, C₁, B₂, C₂)` slice!
      set aEnd : ZMod 3 := pairAMod x₀ 1 * (2 : ZMod 3) ^ (C₁ + C₂) * invTwo 3 ^ (B₁ + B₂)
      let blockEta (η : ℕ) : ℂ :=
        ∑ u₁ ∈ sliceFinset r B₁, ∑ v₁ ∈ sliceFinset r C₁,
          ∑ u₂ ∈ sliceFinset q B₂, ∑ v₂ ∈ sliceFinset q C₂,
            ((((3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ (B₁ + B₂))⁻¹ * ((2 : ℝ) ^ (C₁ + C₂))⁻¹) : ℝ) : ℂ) *
              (if h : pairPathValid x₀ (wordAppend u₁ u₂) (wordAppend v₁ v₂) then
                eQ 3 1 ((η : ZMod 3) * pairBMod h.choose 1) else 0)
      have hblock_split : blockS B₁ C₁ B₂ C₂ = cF1 aEnd 1 * blockEta 1 + cF1 aEnd 2 * blockEta 2 := by
        dsimp only [blockS, blockEta]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v₁ hv₁ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u₂ hu₂ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v₂ hv₂ => ?_
        by_cases hv : pairPathValid x₀ (wordAppend u₁ u₂) (wordAppend v₁ v₂)
        · rw [dite_eq_left hv, dite_eq_left hv, dite_eq_left hv, (F_pair_one_sub_one_fourier hv.choose).1]
          have ha_eq : pairAMod hv.choose 1 = aEnd := by
            have hcf := (pairPathRel_mod_closed_form (by omega : 1 ≤ 1) hv.choose_spec).1
            rw [wordSum0_wordAppend, wordSum0_wordAppend, mem_sliceFinset_iff.mp hu₁, mem_sliceFinset_iff.mp hu₂,
                mem_sliceFinset_iff.mp hv₁, mem_sliceFinset_iff.mp hv₂] at hcf
            simpa [aEnd] using hcf
          rw [ha_eq]; simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]; ring
        · rw [dite_eq_right hv, dite_eq_right hv, dite_eq_right hv]; ring
      -- Bound `‖blockEta η‖ ≤ wB2 B₂ * sliceProb q C₂ * √(L_bd B₁) * √(L_bd C₁)` for `η ∈ {1, 2}`!
      have heta_bound : ∀ η : ℕ, (η = 1 ∨ η = 2) →
          ‖blockEta η‖ ≤ wB2 B₂ * sliceProb q C₂ * Real.sqrt (L_bd B₁) * Real.sqrt (L_bd C₁) := by
        intro η hη
        let ξj (j : ZMod (3 ^ (r + q))) : ZMod (3 ^ (r + q + 1)) :=
          (2 : ZMod (3 ^ (r + q + 1))) ^ (C₁ + C₂) * (η : ZMod (3 ^ (r + q + 1))) +
            3 * (j.val : ZMod (3 ^ (r + q + 1)))
        let Ur (j : ZMod (3 ^ (r + q))) : ℂ :=
          ∑ u₁ ∈ sliceFinset r B₁, ((((2 : ℝ) ^ B₁)⁻¹ : ℝ) : ℂ) *
            eQ 3 (r + q + 1) (ξj j * pairAMod x₀ (r + q + 1) * wordRes3 (r + q + 1) u₁)
        let Vr (j : ZMod (3 ^ (r + q))) : ℂ :=
          ∑ v₁ ∈ sliceFinset r C₁, ((((2 : ℝ) ^ C₁)⁻¹ : ℝ) : ℂ) *
            eQ 3 (r + q + 1) (ξj j * (-1 : ZMod (3 ^ (r + q + 1))) * wordRes3 (r + q + 1) v₁)
        let ξu (j : ZMod (3 ^ (r + q))) : ZMod (3 ^ (q + 1)) :=
          projHom 3 (by omega : q + 1 ≤ r + q + 1) (ξj j * pairAMod x₀ (r + q + 1) * invTwo (3 ^ (r + q + 1)) ^ B₁)
        let ξv (j : ZMod (3 ^ (r + q))) : ZMod (3 ^ (q + 1)) :=
          projHom 3 (by omega : q + 1 ≤ r + q + 1) (-(ξj j * invTwo (3 ^ (r + q + 1)) ^ C₁))
        -- Exact 4-factor Syracuse product factorization of `blockEta η`!
        have hfac_eta : blockEta η =
            ∑ j : ZMod (3 ^ (r + q)),
              eQ 3 (r + q + 1) (ξj j * pairBMod x₀ (r + q + 1)) *
                Ur j * Vr j * syrSliceHat q B₂ (ξu j) * syrSliceHat q C₂ (ξv j) := by
          dsimp only [blockEta]
          -- Replace each indicator using `indicator_pairPathValid_mul_eQ`!
          have hterm : ∀ u₁ ∈ sliceFinset r B₁, ∀ v₁ ∈ sliceFinset r C₁,
              ∀ u₂ ∈ sliceFinset q B₂, ∀ v₂ ∈ sliceFinset q C₂,
              ((((3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ (B₁ + B₂))⁻¹ * ((2 : ℝ) ^ (C₁ + C₂))⁻¹) : ℝ) : ℂ) *
                (if h : pairPathValid x₀ (wordAppend u₁ u₂) (wordAppend v₁ v₂) then
                  eQ 3 1 ((η : ZMod 3) * pairBMod h.choose 1) else 0) =
              ∑ j : ZMod (3 ^ (r + q)),
                eQ 3 (r + q + 1) (ξj j * pairBMod x₀ (r + q + 1)) *
                  (((((2 : ℝ) ^ B₁)⁻¹ : ℝ) : ℂ) * eQ 3 (r + q + 1) (ξj j * pairAMod x₀ (r + q + 1) * wordRes3 (r + q + 1) u₁)) *
                  (((((2 : ℝ) ^ C₁)⁻¹ : ℝ) : ℂ) * eQ 3 (r + q + 1) (ξj j * (-1 : ZMod (3 ^ (r + q + 1))) * wordRes3 (r + q + 1) v₁)) *
                  (((((2 : ℝ) ^ B₂)⁻¹ : ℝ) : ℂ) * eQ 3 (q + 1) (ξu j * wordRes3 (q + 1) u₂)) *
                  (((((2 : ℝ) ^ C₂)⁻¹ : ℝ) : ℂ) * eQ 3 (q + 1) (ξv j * wordRes3 (q + 1) v₂)) := by
            intro u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂
            rw [indicator_pairPathValid_mul_eQ, wordSum0_wordAppend, mem_sliceFinset_iff.mp hv₁, mem_sliceFinset_iff.mp hv₂]
            have h3cancel : ((((3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ (B₁ + B₂))⁻¹ * ((2 : ℝ) ^ (C₁ + C₂))⁻¹) : ℝ) : ℂ) *
                ((3 : ℂ) ^ (r + q))⁻¹ =
                ((((2 : ℝ) ^ B₁)⁻¹ : ℝ) : ℂ) * ((((2 : ℝ) ^ C₁)⁻¹ : ℝ) : ℂ) *
                ((((2 : ℝ) ^ B₂)⁻¹ : ℝ) : ℂ) * ((((2 : ℝ) ^ C₂)⁻¹ : ℝ) : ℂ) := by
              have h3ne : (3 : ℂ) ^ (r + q) ≠ 0 := pow_ne_zero (r + q) (by norm_num : (3 : ℂ) ≠ 0)
              rw [pow_add (2 : ℝ) B₁ B₂, pow_add (2 : ℝ) C₁ C₂, mul_inv, mul_inv]; push_cast
              field_simp [h3ne]
            rw [← mul_assoc, h3cancel, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hZ : ξj j * pairPathZ_mod x₀ (r + q + 1) (wordAppend u₁ u₂) (wordAppend v₁ v₂) =
                ξj j * pairBMod x₀ (r + q + 1) +
                ξj j * pairAMod x₀ (r + q + 1) * wordRes3 (r + q + 1) u₁ +
                ξj j * (-1 : ZMod (3 ^ (r + q + 1))) * wordRes3 (r + q + 1) v₁ +
                (3 : ZMod (3 ^ (r + q + 1))) ^ r *
                  (ξj j * pairAMod x₀ (r + q + 1) * invTwo (3 ^ (r + q + 1)) ^ B₁ * wordRes3 (r + q + 1) u₂) +
                (3 : ZMod (3 ^ (r + q + 1))) ^ r *
                  (-(ξj j * invTwo (3 ^ (r + q + 1)) ^ C₁) * wordRes3 (r + q + 1) v₂) := by
              unfold pairPathZ_mod
              rw [wordRes3_append, wordRes3_append, mem_sliceFinset_iff.mp hu₁, mem_sliceFinset_iff.mp hv₁]
              ring
            have heQ_split : eQ 3 (r + q + 1) (ξj j * pairPathZ_mod x₀ (r + q + 1) (wordAppend u₁ u₂) (wordAppend v₁ v₂)) =
                eQ 3 (r + q + 1) (ξj j * pairBMod x₀ (r + q + 1)) *
                eQ 3 (r + q + 1) (ξj j * pairAMod x₀ (r + q + 1) * wordRes3 (r + q + 1) u₁) *
                eQ 3 (r + q + 1) (ξj j * (-1 : ZMod (3 ^ (r + q + 1))) * wordRes3 (r + q + 1) v₁) *
                eQ 3 (q + 1) (ξu j * wordRes3 (q + 1) u₂) *
                eQ 3 (q + 1) (ξv j * wordRes3 (q + 1) v₂) := by
              rw [hZ, eQ_add, eQ_add, eQ_add, eQ_add]
              have hcast_eQ : ∀ {M₁ M₂ : ℕ} (hM : M₁ = M₂) (k : ℕ) (w : ZMod (3 ^ M₁)),
                  eQ 3 M₁ ((3 : ZMod (3 ^ M₁)) ^ k * w) =
                  eQ 3 M₂ ((3 : ZMod (3 ^ M₂)) ^ k * cast (congrArg (fun n => ZMod (3 ^ n)) hM) w) := by
                intro M₁ M₂ hM _ _; subst hM; rfl
              have hcast_proj : ∀ {M₁ M₂ : ℕ} (hM : M₁ = M₂) (h1 : q + 1 ≤ M₁) (h2 : q + 1 ≤ M₂) (w : ZMod (3 ^ M₁)),
                  projHom 3 h2 (cast (congrArg (fun n => ZMod (3 ^ n)) hM) w) = projHom 3 h1 w := by
                intro M₁ M₂ hM _ _ _; subst hM; rfl
              have hrq_eq : r + q + 1 = (q + 1) + r := by omega
              have hlift_u : eQ 3 (r + q + 1) ((3 : ZMod (3 ^ (r + q + 1))) ^ r *
                    (ξj j * pairAMod x₀ (r + q + 1) * invTwo (3 ^ (r + q + 1)) ^ B₁ * wordRes3 (r + q + 1) u₂)) =
                  eQ 3 (q + 1) (ξu j * wordRes3 (q + 1) u₂) := by
                rw [hcast_eQ hrq_eq r, eQ_three_pow_mul (q + 1) r,
                    hcast_proj hrq_eq (by omega) (Nat.le_add_right (q + 1) r), map_mul, projHom_wordRes3]
              have hlift_v : eQ 3 (r + q + 1) ((3 : ZMod (3 ^ (r + q + 1))) ^ r *
                    (-(ξj j * invTwo (3 ^ (r + q + 1)) ^ C₁) * wordRes3 (r + q + 1) v₂)) =
                  eQ 3 (q + 1) (ξv j * wordRes3 (q + 1) v₂) := by
                rw [hcast_eQ hrq_eq r, eQ_three_pow_mul (q + 1) r,
                    hcast_proj hrq_eq (by omega) (Nat.le_add_right (q + 1) r), map_mul, projHom_wordRes3]
              rw [hlift_u, hlift_v]
            change _ * eQ 3 (r + q + 1) (ξj j * pairPathZ_mod x₀ (r + q + 1) (wordAppend u₁ u₂) (wordAppend v₁ v₂)) = _
            rw [heQ_split]; ring
          -- Now swap `∑ j` outside the 4 finite slice sums and factor!
          rw [Finset.sum_congr rfl fun u₁ hu₁ => Finset.sum_congr rfl fun v₁ hv₁ =>
              Finset.sum_congr rfl fun u₂ hu₂ => Finset.sum_congr rfl fun v₂ hv₂ => hterm u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂]
          trans (∑ j : ZMod (3 ^ (r + q)),
              ∑ u₁ ∈ sliceFinset r B₁, ∑ v₁ ∈ sliceFinset r C₁,
                ∑ u₂ ∈ sliceFinset q B₂, ∑ v₂ ∈ sliceFinset q C₂,
                  eQ 3 (r + q + 1) (ξj j * pairBMod x₀ (r + q + 1)) *
                    (((((2 : ℝ) ^ B₁)⁻¹ : ℝ) : ℂ) * eQ 3 (r + q + 1) (ξj j * pairAMod x₀ (r + q + 1) * wordRes3 (r + q + 1) u₁)) *
                    (((((2 : ℝ) ^ C₁)⁻¹ : ℝ) : ℂ) * eQ 3 (r + q + 1) (ξj j * (-1 : ZMod (3 ^ (r + q + 1))) * wordRes3 (r + q + 1) v₁)) *
                    (((((2 : ℝ) ^ B₂)⁻¹ : ℝ) : ℂ) * eQ 3 (q + 1) (ξu j * wordRes3 (q + 1) u₂)) *
                    (((((2 : ℝ) ^ C₂)⁻¹ : ℝ) : ℂ) * eQ 3 (q + 1) (ξv j * wordRes3 (q + 1) v₂)))
          · calc _ = ∑ u₁ ∈ sliceFinset r B₁, ∑ v₁ ∈ sliceFinset r C₁, ∑ j : ZMod (3 ^ (r + q)),
                    ∑ u₂ ∈ sliceFinset q B₂, ∑ v₂ ∈ sliceFinset q C₂, _ :=
                  Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun v₁ _ => by
                    rw [Finset.sum_congr rfl fun u₂ _ => Finset.sum_comm, Finset.sum_comm]
              _ = ∑ u₁ ∈ sliceFinset r B₁, ∑ j : ZMod (3 ^ (r + q)), ∑ v₁ ∈ sliceFinset r C₁,
                    ∑ u₂ ∈ sliceFinset q B₂, ∑ v₂ ∈ sliceFinset q C₂, _ :=
                  Finset.sum_congr rfl fun u₁ _ => Finset.sum_comm
              _ = _ := Finset.sum_comm
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [Ur, Vr]
          rw [syrSliceHat_eq_sum_sliceFinset q B₂ (ξu j), syrSliceHat_eq_sum_sliceFinset q C₂ (ξv j)]
          have h4fac : ∀ (s₁ : Finset (Fin r → ℕ)) (s₂ : Finset (Fin r → ℕ))
              (s₃ : Finset (Fin q → ℕ)) (s₄ : Finset (Fin q → ℕ))
              (c : ℂ) (f₁ f₂ : (Fin r → ℕ) → ℂ) (f₃ f₄ : (Fin q → ℕ) → ℂ),
              ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, c * f₁ i₁ * f₂ i₂ * f₃ i₃ * f₄ i₄ =
              c * (∑ i₁ ∈ s₁, f₁ i₁) * (∑ i₂ ∈ s₂, f₂ i₂) * (∑ i₃ ∈ s₃, f₃ i₃) * (∑ i₄ ∈ s₄, f₄ i₄) := by
            intro s₁ s₂ s₃ s₄ c f₁ f₂ f₃ f₄
            simp only [← Finset.mul_sum, ← Finset.sum_mul]
          exact h4fac _ _ _ _ _ _ _ _ _
        -- Verify `¬ 3 ∣ (ξu j).val` for every `j : ZMod (3^(r+q))`!
        have hξu_prim : ∀ j : ZMod (3 ^ (r + q)), ¬ 3 ∣ (ξu j).val := by
          have : Nontrivial (ZMod (3 ^ 1)) := by change Nontrivial (ZMod 3); infer_instance
          intro j h3
          have hproj0 : projHom 3 (by omega : 1 ≤ q + 1) (ξu j) = 0 := by
            have h0 : ((ξu j).val : ZMod (3 ^ 1)) = 0 := by
              rw [pow_one, ZMod.natCast_eq_zero_iff]; exact h3
            conv_lhs => rw [← ZMod.natCast_zmod_val (ξu j), map_natCast]
            exact h0
          dsimp only [ξu, ξj] at hproj0
          rw [projHom_comp, map_mul, map_mul, map_add, map_mul, map_pow, map_natCast, map_mul,
              map_ofNat, map_ofNat, projHom_pairAMod, map_pow, projHom_invTwo odd_three] at hproj0
          have h30 : (3 : ZMod (3 ^ 1)) = 0 := rfl
          rw [h30, zero_mul, add_zero] at hproj0
          -- Every factor in `ZMod 3` is a unit!
          have hu2 : IsUnit (2 : ZMod (3 ^ 1)) := by
            rw [isUnit_iff_exists_inv]; exact ⟨2, by decide⟩
          have huη : IsUnit (η : ZMod (3 ^ 1)) := by
            rcases hη with rfl | rfl
            · exact isUnit_one
            · exact hu2
          have huA : IsUnit (pairAMod x₀ 1) := by
            obtain ⟨u, hu⟩ := pairAMod_unit x₀ 1; rw [← hu]; exact u.isUnit
          have huInv : IsUnit (invTwo (3 ^ 1)) :=
            isUnit_iff_exists_inv.mpr ⟨2, by rw [mul_comm]; exact two_mul_invTwo_qpow odd_three 1⟩
          exact (((hu2.pow _).mul huη).mul huA |>.mul (huInv.pow _)).ne_zero hproj0
        -- Bound `‖syrSliceHat q B₂ (ξu j)‖ ≤ wB2 B₂` and `‖syrSliceHat q C₂ (ξv j)‖ ≤ sliceProb q C₂`!
        have hhat_u : ∀ j : ZMod (3 ^ (r + q)), ‖syrSliceHat q B₂ (ξu j)‖ ≤ wB2 B₂ := by
          intro j; dsimp only [wB2]
          by_cases h6 : B₂ ≤ 6 * q
          · rw [ite_eq_left h6]; exact hsl_thm q hq1 B₂ (ξu j) (hξu_prim j)
          · rw [ite_eq_right h6, syrSliceHat_eq_sum_sliceFinset]
            refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun u₂ _ => ?_))
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_eQ, mul_one]
        have hhat_v : ∀ j : ZMod (3 ^ (r + q)), ‖syrSliceHat q C₂ (ξv j)‖ ≤ sliceProb q C₂ := by
          intro j; rw [syrSliceHat_eq_sum_sliceFinset]
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun v₂ _ => ?_))
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_eQ, mul_one]
        -- Apply Cauchy-Schwarz in `j` + `slice_frequency_L2_bound`!
        have hUr_L2 : ∑ j : ZMod (3 ^ (r + q)), ‖Ur j‖ ^ 2 ≤ L_bd B₁ := by
          obtain ⟨uA, huA⟩ := pairAMod_unit x₀ (r + q + 1)
          have h1 := slice_frequency_L2_bound r (r + q) B₁
            ((2 : ZMod (3 ^ (r + q + 1))) ^ (C₁ + C₂) * (η : ZMod (3 ^ (r + q + 1)))) uA
          have heq_U : ∑ j : ZMod (3 ^ (r + q)), ‖Ur j‖ ^ 2 =
              ∑ j : ZMod (3 ^ (r + q)),
                ‖∑ u ∈ sliceFinset r B₁, ((((2 : ℝ) ^ B₁)⁻¹ : ℝ) : ℂ) *
                  eQ 3 (r + q + 1) (((2 : ZMod (3 ^ (r + q + 1))) ^ (C₁ + C₂) * (η : ZMod (3 ^ (r + q + 1))) +
                    3 * (j.val : ZMod (3 ^ (r + q + 1)))) * (uA : ZMod (3 ^ (r + q + 1))) * wordRes3 (r + q + 1) u)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => by dsimp only [Ur, ξj]; rw [huA]
          rw [heq_U]
          refine h1.trans (add_le_add ?_ le_rfl)
          calc 2 * ((3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ B₁)⁻¹) * sliceProb r B₁
              ≤ 2 * 1 * sliceProb r B₁ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h32_le1 B₁ hB₁) (by norm_num)) (sliceProb_nonneg r B₁)
            _ = 2 * sliceProb r B₁ := by ring
        have hVr_L2 : ∑ j : ZMod (3 ^ (r + q)), ‖Vr j‖ ^ 2 ≤ L_bd C₁ := by
          have h1 := slice_frequency_L2_bound r (r + q) C₁
            ((2 : ZMod (3 ^ (r + q + 1))) ^ (C₁ + C₂) * (η : ZMod (3 ^ (r + q + 1)))) (-1 : (ZMod (3 ^ (r + q + 1)))ˣ)
          have heq_V : ∑ j : ZMod (3 ^ (r + q)), ‖Vr j‖ ^ 2 =
              ∑ j : ZMod (3 ^ (r + q)),
                ‖∑ v ∈ sliceFinset r C₁, ((((2 : ℝ) ^ C₁)⁻¹ : ℝ) : ℂ) *
                  eQ 3 (r + q + 1) (((2 : ZMod (3 ^ (r + q + 1))) ^ (C₁ + C₂) * (η : ZMod (3 ^ (r + q + 1))) +
                    3 * (j.val : ZMod (3 ^ (r + q + 1)))) * ((-1 : (ZMod (3 ^ (r + q + 1)))ˣ) : ZMod (3 ^ (r + q + 1))) * wordRes3 (r + q + 1) v)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => by dsimp only [Vr, ξj]; simp
          rw [heq_V]
          refine h1.trans (add_le_add ?_ le_rfl)
          calc 2 * ((3 : ℝ) ^ (r + q) * ((2 : ℝ) ^ C₁)⁻¹) * sliceProb r C₁
              ≤ 2 * 1 * sliceProb r C₁ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h32_le1 C₁ hC₁) (by norm_num)) (sliceProb_nonneg r C₁)
            _ = 2 * sliceProb r C₁ := by ring
        have hcs : ∑ j : ZMod (3 ^ (r + q)), ‖Ur j‖ * ‖Vr j‖ ≤ Real.sqrt (L_bd B₁) * Real.sqrt (L_bd C₁) := by
          have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod (3 ^ (r + q))))
            (fun j => ‖Ur j‖) (fun j => ‖Vr j‖)
          have hprod_le : (∑ j : ZMod (3 ^ (r + q)), ‖Ur j‖ * ‖Vr j‖) ^ 2 ≤ L_bd B₁ * L_bd C₁ :=
            hsq.trans (mul_le_mul hUr_L2 hVr_L2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hL_nn B₁))
          have hroot := Real.sqrt_le_sqrt hprod_le
          rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
              Real.sqrt_mul (hL_nn B₁)] at hroot
        rw [hfac_eta]
        calc ‖∑ j : ZMod (3 ^ (r + q)), eQ 3 (r + q + 1) (ξj j * pairBMod x₀ (r + q + 1)) *
                Ur j * Vr j * syrSliceHat q B₂ (ξu j) * syrSliceHat q C₂ (ξv j)‖
            ≤ ∑ j : ZMod (3 ^ (r + q)), (wB2 B₂ * sliceProb q C₂) * (‖Ur j‖ * ‖Vr j‖) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
              rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_eQ, one_mul]
              have h1 := mul_le_mul (hhat_u j) (hhat_v j) (norm_nonneg _) (hwB2_nn B₂)
              have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg (Ur j)) (norm_nonneg (Vr j)))
              linarith
          _ = (wB2 B₂ * sliceProb q C₂) * ∑ j : ZMod (3 ^ (r + q)), ‖Ur j‖ * ‖Vr j‖ := (Finset.mul_sum _ _ _).symm
          _ ≤ (wB2 B₂ * sliceProb q C₂) * (Real.sqrt (L_bd B₁) * Real.sqrt (L_bd C₁)) :=
              mul_le_mul_of_nonneg_left hcs (mul_nonneg (hwB2_nn B₂) (sliceProb_nonneg q C₂))
          _ = _ := by ring
      rw [hblock_split]
      calc ‖cF1 aEnd 1 * blockEta 1 + cF1 aEnd 2 * blockEta 2‖
          ≤ ‖cF1 aEnd 1‖ * ‖blockEta 1‖ + ‖cF1 aEnd 2‖ * ‖blockEta 2‖ :=
            (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
        _ ≤ (1 / 3 : ℝ) * (wB2 B₂ * sliceProb q C₂ * Real.sqrt (L_bd B₁) * Real.sqrt (L_bd C₁)) +
            (1 / 3 : ℝ) * (wB2 B₂ * sliceProb q C₂ * Real.sqrt (L_bd B₁) * Real.sqrt (L_bd C₁)) := by
            rw [norm_cF1, norm_cF1]
            exact add_le_add (mul_le_mul_of_nonneg_left (heta_bound 1 (Or.inl rfl)) (by norm_num))
              (mul_le_mul_of_nonneg_left (heta_bound 2 (Or.inr rfl)) (by norm_num))
        _ = _ := by ring
    -- Sum `wB2` over `B₂ : ℕ`!
    have hwB2_sum : Summable wB2 ∧ ∑' B₂ : ℕ, wB2 B₂ ≤ (7 * C_sl + C_tail) / (q : ℝ) ^ (A + 2) := by
      have htail := sliceProb_upper_tail_le q
      have hs_fin : Summable (fun B₂ : ℕ => if B₂ ≤ 6 * q then C_sl / (q : ℝ) ^ (A + 3) else 0) :=
        summable_of_ne_finset_zero (s := Finset.range (6 * q + 1))
          (fun B₂ hB₂ => ite_eq_right (by simp only [Finset.mem_range] at hB₂; omega))
      have hdecomp : wB2 = fun B₂ =>
          (if B₂ ≤ 6 * q then C_sl / (q : ℝ) ^ (A + 3) else 0) +
          (if 6 * q < B₂ then sliceProb q B₂ else 0) := by
        ext B₂; dsimp only [wB2]
        by_cases h6 : B₂ ≤ 6 * q
        · rw [ite_eq_left h6, ite_eq_left h6, ite_eq_right (by omega), add_zero]
        · rw [ite_eq_right h6, ite_eq_right h6, ite_eq_left (by omega), zero_add]
      have hs_w : Summable wB2 := hdecomp ▸ (hs_fin.add htail.1)
      refine ⟨hs_w, ?_⟩
      rw [hdecomp, hs_fin.tsum_add htail.1]
      have hfin_eq : ∑' B₂ : ℕ, (if B₂ ≤ 6 * q then C_sl / (q : ℝ) ^ (A + 3) else 0) =
          ((6 * q + 1 : ℕ) : ℝ) * (C_sl / (q : ℝ) ^ (A + 3)) := by
        rw [tsum_eq_sum (s := Finset.range (6 * q + 1))
          (fun B₂ hB₂ => ite_eq_right (by simp only [Finset.mem_range] at hB₂; omega))]
        rw [Finset.sum_congr rfl fun B₂ hB₂ => ite_eq_left (by simp only [Finset.mem_range] at hB₂; omega)]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hfin_le : ((6 * q + 1 : ℕ) : ℝ) * (C_sl / (q : ℝ) ^ (A + 3)) ≤ 7 * C_sl / (q : ℝ) ^ (A + 2) := by
        have h6q1 : ((6 * q + 1 : ℕ) : ℝ) ≤ 7 * (q : ℝ) := by
          have : 6 * q + 1 ≤ 7 * q := by omega
          exact_mod_cast this
        calc ((6 * q + 1 : ℕ) : ℝ) * (C_sl / (q : ℝ) ^ (A + 3))
            ≤ (7 * (q : ℝ)) * (C_sl / (q : ℝ) ^ (A + 3)) :=
              mul_le_mul_of_nonneg_right h6q1 (by positivity)
          _ = 7 * C_sl / (q : ℝ) ^ (A + 2) := by rw [pow_succ]; field_simp [hq_pos.ne']
      have htail_le : (∑' B₂ : ℕ, if 6 * q < B₂ then sliceProb q B₂ else 0) ≤ C_tail / (q : ℝ) ^ (A + 2) :=
        htail.2.trans (htail_pow q hq1)
      rw [hfin_eq]; linarith [add_div (7 * C_sl) C_tail ((q : ℝ) ^ (A + 2))]
    -- Sum `√(L_bd B₁)` over `B₁ ∈ goodIdx` via Cauchy-Schwarz (`≤ 6 * t`)!
    have hsqrt_sum : ∑ B₁ ∈ goodIdx, Real.sqrt (L_bd B₁) ≤ 6 * (t : ℝ) := by
      have hdisj : Set.PairwiseDisjoint (goodIdx : Set ℕ) (sliceFinset r) := fun B₁ _ B₂ _ hne =>
        Finset.disjoint_left.mpr fun u h1 h2 => hne ((mem_sliceFinset_iff.mp h1).symm.trans (mem_sliceFinset_iff.mp h2))
      have hprob_sum : ∑ B₁ ∈ goodIdx, sliceProb r B₁ ≤ 1 := by
        have hs2 := summable_and_tsum_inv_pow_wordSum0 (s := 2) (by norm_num) r
        have hts1 : ∑' u : Fin r → ℕ, ((2 : ℝ) ^ wordSum0 u)⁻¹ = 1 := by rw [hs2.2]; norm_num
        have heq : ∑ B₁ ∈ goodIdx, sliceProb r B₁ = ∑ u ∈ goodIdx.biUnion (sliceFinset r), ((2 : ℝ) ^ wordSum0 u)⁻¹ := by
          rw [Finset.sum_biUnion hdisj]
          exact Finset.sum_congr rfl fun B₁ _ => Finset.sum_congr rfl fun u hu => by rw [mem_sliceFinset_iff.mp hu]
        rw [heq, ← hts1]; exact hs2.1.sum_le_tsum _ (fun _ _ => by positivity)
      have hexp_sum : ∑ B₁ ∈ goodIdx, sliceExp B₁ ≤ (r : ℝ) / 3 := by
        have hse := summable_and_tsum_wordNum3_exp r
        have heq : ∑ B₁ ∈ goodIdx, sliceExp B₁ =
            ∑ u ∈ goodIdx.biUnion (sliceFinset r), ((2 : ℝ) ^ wordSum0 u)⁻¹ * ((wordNum3 u : ℝ) / (2 : ℝ) ^ wordSum0 u) := by
          rw [Finset.sum_biUnion hdisj]
          exact Finset.sum_congr rfl fun B₁ _ => Finset.sum_congr rfl fun u hu => by rw [mem_sliceFinset_iff.mp hu]
        rw [heq, ← hse.2]; exact hse.1.sum_le_tsum _ (fun _ _ => by positivity)
      have hL_sum : ∑ B₁ ∈ goodIdx, L_bd B₁ ≤ (t : ℝ) + 2 := by
        dsimp only [L_bd]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hr_le_t : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : r ≤ t)
        linarith
      have hcard_le : (goodIdx.card : ℝ) ≤ 6 * (t : ℝ) + 1 := by
        have h1 : goodIdx.card ≤ (Finset.Icc 0 (6 * r)).card := Finset.card_le_card (Finset.filter_subset _ _)
        rw [Nat.card_Icc, Nat.sub_zero] at h1
        have h2 : goodIdx.card ≤ 6 * t + 1 := h1.trans (by omega)
        exact_mod_cast h2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq goodIdx (fun _ => (1 : ℝ)) (fun B₁ => Real.sqrt (L_bd B₁))
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hsq_eq : ∑ B₁ ∈ goodIdx, Real.sqrt (L_bd B₁) ^ 2 = ∑ B₁ ∈ goodIdx, L_bd B₁ :=
        Finset.sum_congr rfl fun B₁ _ => Real.sq_sqrt (hL_nn B₁)
      rw [hsq_eq] at hcs
      have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
      have hsq_le : (∑ B₁ ∈ goodIdx, Real.sqrt (L_bd B₁)) ^ 2 ≤ (6 * (t : ℝ)) ^ 2 := by
        calc (∑ B₁ ∈ goodIdx, Real.sqrt (L_bd B₁)) ^ 2
            ≤ (goodIdx.card : ℝ) * ∑ B₁ ∈ goodIdx, L_bd B₁ := hcs
          _ ≤ (6 * (t : ℝ) + 1) * ((t : ℝ) + 2) :=
              mul_le_mul hcard_le hL_sum (Finset.sum_nonneg fun B₁ _ => hL_nn B₁) (by positivity)
          _ ≤ (6 * (t : ℝ)) ^ 2 := by nlinarith
      have hroot := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _),
          Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 6 * (t : ℝ))] at hroot
    -- Assemble the full good-path bound!
    have hs_slq := sliceProb_summable_and_tsum_le_one q
    have hprod_bc2 : Summable (fun bc2 : ℕ × ℕ => wB2 bc2.1 * sliceProb q bc2.2) ∧
        ∑' bc2 : ℕ × ℕ, wB2 bc2.1 * sliceProb q bc2.2 ≤ (7 * C_sl + C_tail) / (q : ℝ) ^ (A + 2) := by
      have hs := Summable.mul_of_nonneg hwB2_sum.1 hs_slq.1 hwB2_nn (sliceProb_nonneg q)
      refine ⟨hs, ?_⟩
      rw [← hwB2_sum.1.tsum_mul_tsum hs_slq.1 hs]
      exact (mul_le_of_le_one_right (tsum_nonneg hwB2_nn) hs_slq.2).trans hwB2_sum.2
    have hnorm_eq : |∑' p, if isGoodPairPath r q p.1 p.2 then termP p else 0| = ‖∑' p, termC p‖ := by
      rw [← hcast_good, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, hfactor_sum]
    calc ‖∑ B₁ ∈ goodIdx, ∑ C₁ ∈ goodIdx, ∑' bc2 : ℕ × ℕ, blockS B₁ C₁ bc2.1 bc2.2‖
        ≤ ∑ B₁ ∈ goodIdx, ∑ C₁ ∈ goodIdx,
            ((2 / 3 : ℝ) * Real.sqrt (L_bd B₁) * Real.sqrt (L_bd C₁) * ((7 * C_sl + C_tail) / (q : ℝ) ^ (A + 2))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun B₁ hB₁ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun C₁ hC₁ => ?_))
          have hs_blk : Summable (fun bc2 : ℕ × ℕ => ‖blockS B₁ C₁ bc2.1 bc2.2‖) :=
            Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
              (fun bc2 => by
                calc ‖blockS B₁ C₁ bc2.1 bc2.2‖
                    ≤ (2 / 3 : ℝ) * wB2 bc2.1 * sliceProb q bc2.2 * Real.sqrt (L_bd B₁) * Real.sqrt (L_bd C₁) :=
                      hblock_bound B₁ hB₁ C₁ hC₁ bc2.1 bc2.2
                  _ = ((2 / 3 : ℝ) * Real.sqrt (L_bd B₁) * Real.sqrt (L_bd C₁)) * (wB2 bc2.1 * sliceProb q bc2.2) := by ring)
              (hprod_bc2.1.mul_left _)
          calc ‖∑' bc2 : ℕ × ℕ, blockS B₁ C₁ bc2.1 bc2.2‖
              ≤ ∑' bc2 : ℕ × ℕ, ‖blockS B₁ C₁ bc2.1 bc2.2‖ := norm_tsum_le_tsum_norm hs_blk
            _ ≤ ∑' bc2 : ℕ × ℕ, ((2 / 3 : ℝ) * Real.sqrt (L_bd B₁) * Real.sqrt (L_bd C₁)) *
                  (wB2 bc2.1 * sliceProb q bc2.2) :=
                Summable.tsum_le_tsum (fun bc2 => by
                  have h := hblock_bound B₁ hB₁ C₁ hC₁ bc2.1 bc2.2; linarith) hs_blk (hprod_bc2.1.mul_left _)
            _ = ((2 / 3 : ℝ) * Real.sqrt (L_bd B₁) * Real.sqrt (L_bd C₁)) *
                  ∑' bc2 : ℕ × ℕ, wB2 bc2.1 * sliceProb q bc2.2 := tsum_mul_left
            _ ≤ _ := mul_le_mul_of_nonneg_left hprod_bc2.2 (by positivity)
      _ = (2 / 3 : ℝ) * ((7 * C_sl + C_tail) / (q : ℝ) ^ (A + 2)) *
            ((∑ B₁ ∈ goodIdx, Real.sqrt (L_bd B₁)) * (∑ C₁ ∈ goodIdx, Real.sqrt (L_bd C₁))) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun B₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun C₁ _ => by ring
      _ ≤ (2 / 3 : ℝ) * ((7 * C_sl + C_tail) / (q : ℝ) ^ (A + 2)) * ((6 * (t : ℝ)) * (6 * (t : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsqrt_sum hsqrt_sum (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity))
            (by positivity)
      _ = 24 * (7 * C_sl + C_tail) * ((t : ℝ) ^ 2 / (q : ℝ) ^ (A + 2)) := by ring
      _ ≤ C₂ / (t : ℝ) ^ A := by
          dsimp only [C₂]
          have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
          have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
          have hpow_le : (t : ℝ) ^ (A + 2) ≤ (2 * (M_split : ℝ)) ^ (A + 2) * (q : ℝ) ^ (A + 2) := by
            rw [← mul_pow]; exact pow_le_pow_left₀ ht_pos.le ht_le_2Mq (A + 2)
          have hfrac : (t : ℝ) ^ 2 / (q : ℝ) ^ (A + 2) ≤ (2 * (M_split : ℝ)) ^ (A + 2) / (t : ℝ) ^ A := by
            rw [div_le_div_iff₀ (pow_pos hq_pos _) (pow_pos ht_pos _)]
            have hmul : (t : ℝ) ^ 2 * (t : ℝ) ^ A = (t : ℝ) ^ (A + 2) := by rw [← pow_add, add_comm]
            rw [hmul]; exact hpow_le
          have := mul_le_mul_of_nonneg_left hfrac (by positivity : (0 : ℝ) ≤ 24 * (7 * C_sl + C_tail))
          linarith [mul_div_assoc (24 * (7 * C_sl + C_tail)) ((2 * (M_split : ℝ)) ^ (A + 2)) ((t : ℝ) ^ A)]
  -- Combine `hbad_bound` and `hgood_bound`!
  rw [hsplit_BG]
  have htri : |((∑' p, if ¬ isGoodPairPath r q p.1 p.2 then termP p else 0) +
      (∑' p, if isGoodPairPath r q p.1 p.2 then termP p else 0))| ≤
      |∑' p, if ¬ isGoodPairPath r q p.1 p.2 then termP p else 0| +
      |∑' p, if isGoodPairPath r q p.1 p.2 then termP p else 0| := abs_add_le _ _
  calc ((4 : ℝ) ^ k)⁻¹ * |((∑' p, if ¬ isGoodPairPath r q p.1 p.2 then termP p else 0) +
          (∑' p, if isGoodPairPath r q p.1 p.2 then termP p else 0))|
      ≤ ((4 : ℝ) ^ k)⁻¹ * |∑' p, if ¬ isGoodPairPath r q p.1 p.2 then termP p else 0| +
        ((4 : ℝ) ^ k)⁻¹ * |∑' p, if isGoodPairPath r q p.1 p.2 then termP p else 0| := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left htri (by positivity)
    _ ≤ C₁ * Real.exp (2 * thetaTilt * k) * ρ_bad ^ t + ((4 : ℝ) ^ k)⁻¹ * (C₂ / (t : ℝ) ^ A) :=
        add_le_add hbad_bound (mul_le_mul_of_nonneg_left hgood_bound (by positivity))
    _ = C₁ * Real.exp (2 * thetaTilt * k) * ρ_bad ^ t + C₂ * ((4 : ℝ) ^ k)⁻¹ / (t : ℝ) ^ A := by ring

end Section4SyracuseProductAndFixedN1Bound

/-! ============================================================================================
## SECTION 5: Delayed-Telescoping Bootstrap, Unconditional `pairExcess 3 2` Boundedness,
## Exact Linear `L^2` Growth `K_m = E_∞ m + C_∞ + O_A(m^{-A})` (`E_∞ > 0`), & Residue Floor
============================================================================================ -/

section Section5BootstrapAndUnconditionalLinearL2

private lemma syrL2Sq_three_half_zero : syrL2Sq 3 (1 / 2) 0 = 1 := by
  rw [← syrPairCorr_one_zero]
  have h := F_pair_zero (collatzPairState 1 le_rfl)
  unfold F_pair at h
  rw [zmod_three_pow_zero_eq_zero (pairAMod _ 0), zmod_three_pow_zero_eq_zero (pairBMod _ 0)] at h
  rw [zmod_three_pow_zero_eq_zero (1 : ZMod (3 ^ 0))]
  exact h

private lemma syrL2Sq_three_half_succ (m : ℕ) :
    syrL2Sq 3 (1 / 2) (m + 1) = syrL2Sq 3 (1 / 2) m + pairExcess 3 2 (m + 1) := by
  have h := theorem_pair_corr_recursion (q := 3) odd_three (by omega) (s := 2) (by norm_num) m
  have hα : pairAlpha 3 2 = 1 := by unfold pairAlpha; norm_num
  rw [hα, one_mul] at h
  exact h

private lemma syrL2Sq_three_half_mono : Monotone (syrL2Sq 3 (1 / 2)) := by
  refine monotone_nat_of_le_succ fun m => ?_
  rw [syrL2Sq_three_half_succ]
  linarith [pairExcess_nonneg 3 (by norm_num : (1 : ℝ) < 2) (m + 1)]

private lemma pairExcess_three_two_eq (m : ℕ) :
    pairExcess 3 2 (m + 1) =
      2 * ∑' k : ℕ, ((4 : ℝ) ^ (k + 1))⁻¹ * F_pair m (collatzPairState (k + 1) (Nat.succ_pos k)) := by
  unfold pairExcess
  have hα : pairAlpha 3 2 = 1 := by unfold pairAlpha; norm_num
  rw [hα, mul_one]
  refine congrArg (2 * ·) (tsum_congr fun k => ?_)
  rw [ordTwo_three]
  have hpow : (1 - 1 / (2 : ℝ)) ^ ((k + 1) * 2) = ((4 : ℝ) ^ (k + 1))⁻¹ := by
    rw [mul_comm, pow_mul]; norm_num; rw [one_div, inv_pow]
  have hmod : syrPairCorr 3 (1 / 2) m ((2 : ZMod (3 ^ m)) ^ ((k + 1) * 2)) (tShift 3 (k + 1) : ZMod (3 ^ m)) =
      F_pair m (collatzPairState (k + 1) (Nat.succ_pos k)) := by
    unfold F_pair
    rw [(collatzPairState_mod (k + 1) (Nat.succ_pos k) m).1, (collatzPairState_mod (k + 1) (Nat.succ_pos k) m).2,
        mul_comm, pow_mul]; norm_num
  rw [hpow, hmod]

/-- Elementary telescoping bound `∑_{t ∈ Ico a b} 1 / t^2 ≤ 1 / (a - 1)` for `2 ≤ a ≤ b`! -/
private lemma sum_Ico_inv_sq_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, ((t : ℝ) ^ 2)⁻¹ ≤ ((a - 1 : ℕ) : ℝ)⁻¹ := by
  have htel : ∑ t ∈ Finset.Ico a b, (((t - 1 : ℕ) : ℝ)⁻¹ - (t : ℝ)⁻¹) =
      ((a - 1 : ℕ) : ℝ)⁻¹ - ((b - 1 : ℕ) : ℝ)⁻¹ := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      rw [Finset.sum_Ico_succ_top hab, ih]
      cases b with
      | zero => omega
      | succ b' =>
        simp only [Nat.add_sub_cancel] at ih ⊢
        ring
  have hle : ∀ t ∈ Finset.Ico a b, ((t : ℝ) ^ 2)⁻¹ ≤ ((t - 1 : ℕ) : ℝ)⁻¹ - (t : ℝ)⁻¹ := by
    intro t ht
    have ht2 : 2 ≤ t := le_trans ha (Finset.mem_Ico.mp ht).1
    have ht1 : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t - 1)
    have ht0 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have hsub : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ t))
    rw [inv_sub_inv ht1.ne' ht0.ne', show (t : ℝ) - ((t - 1 : ℕ) : ℝ) = 1 by linarith, one_div]
    exact inv_anti₀ (mul_pos ht1 ht0) (by rw [sq]; nlinarith)
  calc ∑ t ∈ Finset.Ico a b, ((t : ℝ) ^ 2)⁻¹
      ≤ ∑ t ∈ Finset.Ico a b, (((t - 1 : ℕ) : ℝ)⁻¹ - (t : ℝ)⁻¹) := Finset.sum_le_sum hle
    _ = ((a - 1 : ℕ) : ℝ)⁻¹ - ((b - 1 : ℕ) : ℝ)⁻¹ := htel
    _ ≤ ((a - 1 : ℕ) : ℝ)⁻¹ := by linarith [show (0 : ℝ) ≤ ((b - 1 : ℕ) : ℝ)⁻¹ by positivity]

/-- Elementary telescoping tail bound `∑_{t ∈ Ico a b} 1 / t^(A + 2) ≤ 2 / a^(A + 1)` for `2 ≤ a ≤ b`! -/
private lemma sum_Ico_inv_pow_add_two_le (A : ℕ) {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, ((t : ℝ) ^ (A + 2))⁻¹ ≤ 2 / (a : ℝ) ^ (A + 1) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hle : ∀ t ∈ Finset.Ico a b, ((t : ℝ) ^ (A + 2))⁻¹ ≤ ((a : ℝ) ^ A)⁻¹ * ((t : ℝ) ^ 2)⁻¹ := by
    intro t ht
    have hat : (a : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp ht).1
    rw [pow_add, mul_inv]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos ha_pos A) (pow_le_pow_left₀ ha_pos.le hat A)) (by positivity)
  have ha1 : (a : ℝ) ≤ 2 * ((a - 1 : ℕ) : ℝ) := by
    have : a ≤ 2 * (a - 1) := by omega
    exact_mod_cast this
  have hinv_le : ((a - 1 : ℕ) : ℝ)⁻¹ ≤ 2 / (a : ℝ) := by
    rw [le_div_iff₀ ha_pos, inv_mul_le_iff₀ (by exact_mod_cast (by omega : 0 < a - 1) : (0 : ℝ) < ((a - 1 : ℕ) : ℝ))]
    linarith
  calc ∑ t ∈ Finset.Ico a b, ((t : ℝ) ^ (A + 2))⁻¹
      ≤ ∑ t ∈ Finset.Ico a b, ((a : ℝ) ^ A)⁻¹ * ((t : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hle
    _ = ((a : ℝ) ^ A)⁻¹ * ∑ t ∈ Finset.Ico a b, ((t : ℝ) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ ((a : ℝ) ^ A)⁻¹ * ((a - 1 : ℕ) : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (sum_Ico_inv_sq_le ha hab) (by positivity)
    _ ≤ ((a : ℝ) ^ A)⁻¹ * (2 / (a : ℝ)) := mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = 2 / (a : ℝ) ^ (A + 1) := by rw [pow_succ]; field_simp [ha_pos.ne']

/-- **Pillar 3A (`theorem_unconditional_pairExcess_bddAbove`):**
    100% UNCONDITIONAL Delayed-Telescoping Bootstrap (Wave 255D Theorem 1A):
    there exists `E_sup ≥ 0` such that `∀ k ≥ 1, pairExcess 3 2 k ≤ E_sup`
    AND `∀ m : ℕ, syrL2Sq 3 (1 / 2) m ≤ E_sup * (m + 1)` — with ZERO external hypotheses! -/
theorem theorem_unconditional_pairExcess_bddAbove :
    ∃ E_sup : ℝ, 0 ≤ E_sup ∧
      (∀ k : ℕ, 1 ≤ k → pairExcess 3 2 k ≤ E_sup) ∧
      (∀ m : ℕ, syrL2Sq 3 (1 / 2) m ≤ E_sup * ((m : ℝ) + 1)) := by
  obtain ⟨ρ_bad, C₁, C₂, hρ0, hρ1, hC₁, hC₂, hdiff⟩ := theorem_fixed_n1_pair_difference_bound 2
  -- Step 1: Pick `C₀ ≥ 2` so that `Real.exp (2 * thetaTilt) * ρ_bad ^ C₀ ≤ 1 / 2`!
  have hlim_ρ : Filter.Tendsto (fun n : ℕ => ρ_bad ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim_ρ) ((1 / 2 : ℝ) * Real.exp (-(2 * thetaTilt))) (by positivity)
  set C₀ : ℕ := max 2 N₀
  have hC₀_ge2 : 2 ≤ C₀ := le_max_left _ _
  have hC₀_half : Real.exp (2 * thetaTilt) * ρ_bad ^ C₀ ≤ 1 / 2 := by
    have hd := hN₀ C₀ (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hρ0.le _)] at hd
    have := mul_le_mul_of_nonneg_left hd.le (Real.exp_pos (2 * thetaTilt)).le
    rwa [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this
  -- Step 2: Delayed-telescoping bound for ALL `k ≥ 1` and ALL `T ≥ C₀ * k`!
  set D_tel : ℝ := C₁ / (1 - ρ_bad) + C₂
  have hD_pos : 0 < D_tel := add_pos (div_pos hC₁ (by linarith)) hC₂
  have htel : ∀ (k : ℕ) (hk : 1 ≤ k) (T : ℕ), C₀ * k ≤ T →
      ((4 : ℝ) ^ k)⁻¹ * |F_pair T (collatzPairState k hk) - F_pair (C₀ * k) (collatzPairState k hk)| ≤
      D_tel * (1 / 2 : ℝ) ^ k := by
    intro k hk T hT
    set xk := collatzPairState k hk
    have hsum_tel : F_pair T xk - F_pair (C₀ * k) xk =
        ∑ t ∈ Finset.Ico (C₀ * k) T, (F_pair (t + 1) xk - F_pair t xk) := by
      induction T, hT using Nat.le_induction with
      | base => simp
      | succ T hT ih => rw [Finset.sum_Ico_succ_top hT, ← ih]; ring
    have hCk2 : 2 ≤ C₀ * k := by nlinarith
    have hstep_le : ∀ t ∈ Finset.Ico (C₀ * k) T,
        ((4 : ℝ) ^ k)⁻¹ * |F_pair (t + 1) xk - F_pair t xk| ≤
        C₁ * Real.exp (2 * thetaTilt * k) * ρ_bad ^ t + C₂ * ((4 : ℝ) ^ k)⁻¹ * ((t : ℝ) ^ 2)⁻¹ := by
      intro t ht
      have ht2 : 2 ≤ t := le_trans hCk2 (Finset.mem_Ico.mp ht).1
      have hd := hdiff k hk t ht2
      have heq : F_pair (t + 1) xk - F_pair t xk =
          syrPairCorr 3 (1 / 2) (t + 1) ((4 : ZMod (3 ^ (t + 1))) ^ k) (tShift 3 k : ZMod (3 ^ (t + 1))) -
          syrPairCorr 3 (1 / 2) t ((4 : ZMod (3 ^ t)) ^ k) (tShift 3 k : ZMod (3 ^ t)) := by
        unfold F_pair; rw [(collatzPairState_mod k hk (t + 1)).1, (collatzPairState_mod k hk (t + 1)).2,
          (collatzPairState_mod k hk t).1, (collatzPairState_mod k hk t).2]
      rw [heq]; simpa only [div_eq_mul_inv] using hd
    have hgeom_sum : ∑ t ∈ Finset.Ico (C₀ * k) T, ρ_bad ^ t ≤ ρ_bad ^ (C₀ * k) / (1 - ρ_bad) := by
      have h1 : ∑ t ∈ Finset.Ico (C₀ * k) T, ρ_bad ^ t ≤ ∑' j : ℕ, ρ_bad ^ (C₀ * k + j) := by
        have hs : Summable (fun j : ℕ => ρ_bad ^ (C₀ * k + j)) := by
          have hrew : (fun j : ℕ => ρ_bad ^ (C₀ * k + j)) = fun j => ρ_bad ^ (C₀ * k) * ρ_bad ^ j := by
            ext j; rw [pow_add]
          rw [hrew]; exact (summable_geometric_of_lt_one hρ0.le hρ1).mul_left _
        have hbij : ∑ t ∈ Finset.Ico (C₀ * k) T, ρ_bad ^ t =
            ∑ j ∈ Finset.range (T - C₀ * k), ρ_bad ^ (C₀ * k + j) :=
          Finset.sum_bij (fun t _ => t - C₀ * k) (fun t ht => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp ht; omega))
            (fun t₁ ht₁ t₂ ht₂ h => by have := Finset.mem_Ico.mp ht₁; have := Finset.mem_Ico.mp ht₂; omega)
            (fun j hj => ⟨C₀ * k + j, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
            (fun t ht => by have := Finset.mem_Ico.mp ht; congr 1; omega)
        rw [hbij]; exact hs.sum_le_tsum _ (fun _ _ => pow_nonneg hρ0.le _)
      have hts : ∑' j : ℕ, ρ_bad ^ (C₀ * k + j) = ρ_bad ^ (C₀ * k) / (1 - ρ_bad) := by
        have hrew : (fun j : ℕ => ρ_bad ^ (C₀ * k + j)) = fun j => ρ_bad ^ (C₀ * k) * ρ_bad ^ j := by
          ext j; rw [pow_add]
        rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hρ0.le hρ1]; ring
      linarith
    have hexp_half : Real.exp (2 * thetaTilt * k) * ρ_bad ^ (C₀ * k) ≤ (1 / 2 : ℝ) ^ k := by
      have heq : Real.exp (2 * thetaTilt * k) * ρ_bad ^ (C₀ * k) = (Real.exp (2 * thetaTilt) * ρ_bad ^ C₀) ^ k := by
        rw [mul_pow, ← Real.exp_nat_mul, ← pow_mul]; congr 2; ring
      rw [heq]; exact pow_le_pow_left₀ (by positivity) hC₀_half k
    have h4le2 : ((4 : ℝ) ^ k)⁻¹ ≤ (1 / 2 : ℝ) ^ k := by
      rw [one_div, inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
    have hinv_Ck1 : ((C₀ * k - 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ C₀ * k - 1))
    calc ((4 : ℝ) ^ k)⁻¹ * |F_pair T xk - F_pair (C₀ * k) xk|
        ≤ ∑ t ∈ Finset.Ico (C₀ * k) T, ((4 : ℝ) ^ k)⁻¹ * |F_pair (t + 1) xk - F_pair t xk| := by
          rw [hsum_tel, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ∑ t ∈ Finset.Ico (C₀ * k) T,
            (C₁ * Real.exp (2 * thetaTilt * k) * ρ_bad ^ t + C₂ * ((4 : ℝ) ^ k)⁻¹ * ((t : ℝ) ^ 2)⁻¹) :=
          Finset.sum_le_sum hstep_le
      _ = C₁ * Real.exp (2 * thetaTilt * k) * (∑ t ∈ Finset.Ico (C₀ * k) T, ρ_bad ^ t) +
          C₂ * ((4 : ℝ) ^ k)⁻¹ * (∑ t ∈ Finset.Ico (C₀ * k) T, ((t : ℝ) ^ 2)⁻¹) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ C₁ * Real.exp (2 * thetaTilt * k) * (ρ_bad ^ (C₀ * k) / (1 - ρ_bad)) +
          C₂ * ((4 : ℝ) ^ k)⁻¹ * ((C₀ * k - 1 : ℕ) : ℝ)⁻¹ :=
          add_le_add (mul_le_mul_of_nonneg_left hgeom_sum (by positivity))
            (mul_le_mul_of_nonneg_left (sum_Ico_inv_sq_le hCk2 hT) (by positivity))
      _ ≤ (C₁ / (1 - ρ_bad)) * (1 / 2 : ℝ) ^ k + C₂ * (1 / 2 : ℝ) ^ k := by
          have h1 : C₁ * Real.exp (2 * thetaTilt * k) * (ρ_bad ^ (C₀ * k) / (1 - ρ_bad)) ≤
              (C₁ / (1 - ρ_bad)) * (1 / 2 : ℝ) ^ k := by
            rw [show C₁ * Real.exp (2 * thetaTilt * k) * (ρ_bad ^ (C₀ * k) / (1 - ρ_bad)) =
                  (C₁ / (1 - ρ_bad)) * (Real.exp (2 * thetaTilt * k) * ρ_bad ^ (C₀ * k)) by ring]
            exact mul_le_mul_of_nonneg_left hexp_half (div_nonneg hC₁.le (by linarith))
          have h2 : C₂ * ((4 : ℝ) ^ k)⁻¹ * ((C₀ * k - 1 : ℕ) : ℝ)⁻¹ ≤ C₂ * (1 / 2 : ℝ) ^ k :=
            (mul_le_of_le_one_right (by positivity) hinv_Ck1).trans (mul_le_mul_of_nonneg_left h4le2 hC₂.le)
          linarith
      _ = D_tel * (1 / 2 : ℝ) ^ k := by dsimp only [D_tel]; ring
  -- Step 3: Pick `K₀ : ℕ` so that `2 * ∑'_{k ≥ K₀} 4^{-(k+1)} * (C₀ * (k + 1) + 1) ≤ 1 / 2`!
  have hlim_half : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hlim_half) (1 / (2 * ((C₀ : ℝ) + 1))) (by positivity)
  have hK₀_tail : (1 / 2 : ℝ) ^ K₀ * ((C₀ : ℝ) + 1) ≤ 1 / 2 := by
    have hd := hK₀ K₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    have := mul_le_mul_of_nonneg_right hd.le (by positivity : (0 : ℝ) ≤ (C₀ : ℝ) + 1)
    have hrew : 1 / (2 * ((C₀ : ℝ) + 1)) * ((C₀ : ℝ) + 1) = 1 / 2 := by field_simp
    linarith
  have htail_half :
      2 * ∑' k : ℕ, (if K₀ ≤ k then ((4 : ℝ) ^ (k + 1))⁻¹ * ((C₀ * (k + 1) + 1 : ℕ) : ℝ) else 0) ≤ 1 / 2 := by
    have hk_le_pow : ∀ k : ℕ, ((C₀ * (k + 1) + 1 : ℕ) : ℝ) ≤ ((C₀ : ℝ) + 1) * (2 : ℝ) ^ k := by
      intro k
      have hk2 : k + 1 ≤ 2 ^ k := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ]; omega
      have h1 : C₀ * (k + 1) + 1 ≤ (C₀ + 1) * (k + 1) := by nlinarith
      have h2 : (C₀ + 1) * (k + 1) ≤ (C₀ + 1) * 2 ^ k := Nat.mul_le_mul_left _ hk2
      calc ((C₀ * (k + 1) + 1 : ℕ) : ℝ) ≤ (((C₀ + 1) * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast (h1.trans h2)
        _ = ((C₀ : ℝ) + 1) * (2 : ℝ) ^ k := by push_cast; ring
    have hterm_le : ∀ k : ℕ,
        (if K₀ ≤ k then ((4 : ℝ) ^ (k + 1))⁻¹ * ((C₀ * (k + 1) + 1 : ℕ) : ℝ) else 0) ≤
        if K₀ ≤ k then ((C₀ : ℝ) + 1) * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k else 0 := by
      intro k; split_ifs
      · calc ((4 : ℝ) ^ (k + 1))⁻¹ * ((C₀ * (k + 1) + 1 : ℕ) : ℝ)
            ≤ ((4 : ℝ) ^ (k + 1))⁻¹ * (((C₀ : ℝ) + 1) * (2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left (hk_le_pow k) (by positivity)
          _ = ((C₀ : ℝ) + 1) * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
              rw [pow_succ', mul_inv, show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num,
                  mul_inv]
              simp only [one_div, inv_pow]
              field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
      · exact le_rfl
    have hs_rhs : Summable (fun k : ℕ => if K₀ ≤ k then ((C₀ : ℝ) + 1) * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k else 0) :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; positivity])
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    have hs_lhs : Summable (fun k : ℕ => if K₀ ≤ k then ((4 : ℝ) ^ (k + 1))⁻¹ * ((C₀ * (k + 1) + 1 : ℕ) : ℝ) else 0) :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) hterm_le hs_rhs
    have hrhs_val : ∑' k : ℕ, (if K₀ ≤ k then ((C₀ : ℝ) + 1) * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k else 0) =
        ((C₀ : ℝ) + 1) * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ K₀ := by
      have hshift : ∑' k : ℕ, (if K₀ ≤ k then ((C₀ : ℝ) + 1) * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k else 0) =
          ∑' j : ℕ, ((C₀ : ℝ) + 1) * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (K₀ + j) := by
        let e : ℕ ⊕ Fin K₀ ≃ ℕ :=
          { toFun := fun s => match s with | Sum.inl j => K₀ + j | Sum.inr i => i.val
            invFun := fun k => if h : K₀ ≤ k then Sum.inl (k - K₀) else Sum.inr ⟨k, by omega⟩
            left_inv := fun s => by cases s with | inl j => simp | inr i => simp [Nat.not_le.mpr i.isLt]
            right_inv := fun k => by by_cases h : K₀ ≤ k <;> simp [h] }
        have hse := (e.summable_iff (f := fun k : ℕ => if K₀ ≤ k then ((C₀ : ℝ) + 1) * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k else 0)).mpr hs_rhs
        rw [← e.tsum_eq]
        change (∑' c : ℕ ⊕ Fin K₀, ((fun k : ℕ => if K₀ ≤ k then ((C₀ : ℝ) + 1) * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k else 0) ∘ e) c) = _
        rw [(hse.comp_injective Sum.inl_injective).tsum_sum (hse.comp_injective Sum.inr_injective)]
        have h0 : ∑' i : Fin K₀, (if K₀ ≤ i.val then ((C₀ : ℝ) + 1) * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ i.val else 0) = 0 :=
          tsum_zero_of fun i => ite_eq_right (Nat.not_le.mpr i.isLt)
        change (∑' j : ℕ, if K₀ ≤ K₀ + j then ((C₀ : ℝ) + 1) * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (K₀ + j) else 0) +
          (∑' i : Fin K₀, if K₀ ≤ i.val then ((C₀ : ℝ) + 1) * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ i.val else 0) = _
        rw [h0, add_zero]
        refine tsum_congr fun j => ite_eq_left (Nat.le_add_right K₀ j)
      rw [hshift]
      have hrew : (fun j : ℕ => ((C₀ : ℝ) + 1) * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (K₀ + j)) =
          fun j => (((C₀ : ℝ) + 1) * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ K₀) * (1 / 2 : ℝ) ^ j := by
        ext j; rw [pow_add]; ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    have h1 := Summable.tsum_le_tsum hterm_le hs_lhs hs_rhs
    rw [hrhs_val] at h1
    nlinarith [hK₀_tail]
  -- Step 4: Define finite ceiling `M₀` and `B := 2 * M₀ + 2`, then prove `K_m ≤ B * (m + 1)` by strong induction!
  set M₀ : ℝ := 2 * (∑ k ∈ Finset.range K₀, ((4 : ℝ) ^ (k + 1))⁻¹ * syrL2Sq 3 (1 / 2) (C₀ * (k + 1))) + 2 * D_tel
  have hM₀_nn : 0 ≤ M₀ := by
    refine add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) ?_)) (by positivity)
    exact (F_pair_nonneg _ (collatzPairState 1 le_rfl)).trans (F_pair_le_syrL2Sq _ _)
  set B : ℝ := 2 * M₀ + 2
  have hB_pos : 0 < B := by linarith
  have hB_ge1 : 1 ≤ B := by linarith
  have hK_lin : ∀ m : ℕ, syrL2Sq 3 (1 / 2) m ≤ B * ((m : ℝ) + 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero => rw [syrL2Sq_three_half_zero]; simp only [Nat.cast_zero, zero_add, mul_one]; exact hB_ge1
      | succ m =>
        rw [syrL2Sq_three_half_succ]
        have hKm : syrL2Sq 3 (1 / 2) m ≤ B * ((m : ℝ) + 1) := ih m (Nat.lt_succ_self m)
        -- Show `pairExcess 3 2 (m + 1) ≤ B`!
        have hEm : pairExcess 3 2 (m + 1) ≤ B := by
          rw [pairExcess_three_two_eq]
          let g1 (k : ℕ) : ℝ := if k < K₀ then ((4 : ℝ) ^ (k + 1))⁻¹ * syrL2Sq 3 (1 / 2) (C₀ * (k + 1)) else 0
          let g2 (k : ℕ) : ℝ := D_tel * (1 / 2 : ℝ) ^ (k + 1)
          let g3 (k : ℕ) : ℝ := if K₀ ≤ k then B * (((4 : ℝ) ^ (k + 1))⁻¹ * ((C₀ * (k + 1) + 1 : ℕ) : ℝ)) else 0
          have hpt : ∀ k : ℕ, ((4 : ℝ) ^ (k + 1))⁻¹ * F_pair m (collatzPairState (k + 1) (Nat.succ_pos k)) ≤
              g1 k + g2 k + g3 k := by
            intro k
            have hg1_nn : 0 ≤ g1 k := by
              dsimp only [g1]; split_ifs
              · exact mul_nonneg (by positivity) ((F_pair_nonneg _ (collatzPairState 1 le_rfl)).trans (F_pair_le_syrL2Sq _ _))
              · exact le_rfl
            have hg2_nn : 0 ≤ g2 k := by dsimp only [g2]; positivity
            have hg3_nn : 0 ≤ g3 k := by dsimp only [g3]; split_ifs <;> positivity
            by_cases hlt : m < C₀ * (k + 1)
            · have hle_Km : ((4 : ℝ) ^ (k + 1))⁻¹ * F_pair m (collatzPairState (k + 1) (Nat.succ_pos k)) ≤
                  ((4 : ℝ) ^ (k + 1))⁻¹ * syrL2Sq 3 (1 / 2) m :=
                mul_le_mul_of_nonneg_left (F_pair_le_syrL2Sq m _) (by positivity)
              by_cases hk : k < K₀
              · have hmono : syrL2Sq 3 (1 / 2) m ≤ syrL2Sq 3 (1 / 2) (C₀ * (k + 1)) :=
                  syrL2Sq_three_half_mono hlt.le
                have h1 : ((4 : ℝ) ^ (k + 1))⁻¹ * syrL2Sq 3 (1 / 2) m ≤ g1 k := by
                  dsimp only [g1]; rw [ite_eq_left hk]; exact mul_le_mul_of_nonneg_left hmono (by positivity)
                linarith
              · have hk' : K₀ ≤ k := by omega
                have hBm : syrL2Sq 3 (1 / 2) m ≤ B * ((C₀ * (k + 1) + 1 : ℕ) : ℝ) := by
                  have hmc : ((m : ℝ) + 1) ≤ ((C₀ * (k + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ C₀ * (k + 1) + 1)
                  exact hKm.trans (mul_le_mul_of_nonneg_left hmc hB_pos.le)
                have h3 : ((4 : ℝ) ^ (k + 1))⁻¹ * syrL2Sq 3 (1 / 2) m ≤ g3 k := by
                  dsimp only [g3]; rw [ite_eq_left hk']
                  calc ((4 : ℝ) ^ (k + 1))⁻¹ * syrL2Sq 3 (1 / 2) m
                      ≤ ((4 : ℝ) ^ (k + 1))⁻¹ * (B * ((C₀ * (k + 1) + 1 : ℕ) : ℝ)) :=
                        mul_le_mul_of_nonneg_left hBm (by positivity)
                    _ = B * (((4 : ℝ) ^ (k + 1))⁻¹ * ((C₀ * (k + 1) + 1 : ℕ) : ℝ)) := by ring
                linarith
            · push Not at hlt
              have ht := htel (k + 1) (Nat.succ_pos k) m hlt
              have hF_le : ((4 : ℝ) ^ (k + 1))⁻¹ * F_pair m (collatzPairState (k + 1) (Nat.succ_pos k)) ≤
                  ((4 : ℝ) ^ (k + 1))⁻¹ * syrL2Sq 3 (1 / 2) (C₀ * (k + 1)) + g2 k := by
                have h1 : F_pair m (collatzPairState (k + 1) (Nat.succ_pos k)) ≤
                    F_pair (C₀ * (k + 1)) (collatzPairState (k + 1) (Nat.succ_pos k)) +
                    |F_pair m (collatzPairState (k + 1) (Nat.succ_pos k)) -
                      F_pair (C₀ * (k + 1)) (collatzPairState (k + 1) (Nat.succ_pos k))| := by
                  linarith [le_abs_self (F_pair m (collatzPairState (k + 1) (Nat.succ_pos k)) -
                    F_pair (C₀ * (k + 1)) (collatzPairState (k + 1) (Nat.succ_pos k)))]
                have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((4 : ℝ) ^ (k + 1))⁻¹)
                have h3 : ((4 : ℝ) ^ (k + 1))⁻¹ * F_pair (C₀ * (k + 1)) (collatzPairState (k + 1) (Nat.succ_pos k)) ≤
                    ((4 : ℝ) ^ (k + 1))⁻¹ * syrL2Sq 3 (1 / 2) (C₀ * (k + 1)) :=
                  mul_le_mul_of_nonneg_left (F_pair_le_syrL2Sq _ _) (by positivity)
                dsimp only [g2]; linarith
              by_cases hk : k < K₀
              · have h1 : ((4 : ℝ) ^ (k + 1))⁻¹ * syrL2Sq 3 (1 / 2) (C₀ * (k + 1)) = g1 k := by
                  dsimp only [g1]; rw [ite_eq_left hk]
                linarith
              · have hk' : K₀ ≤ k := by omega
                have hIH : syrL2Sq 3 (1 / 2) (C₀ * (k + 1)) ≤ B * ((C₀ * (k + 1) + 1 : ℕ) : ℝ) := by
                  have hlt_succ : C₀ * (k + 1) < m + 1 := by omega
                  simpa only [Nat.cast_add, Nat.cast_one] using ih (C₀ * (k + 1)) hlt_succ
                have h3 : ((4 : ℝ) ^ (k + 1))⁻¹ * syrL2Sq 3 (1 / 2) (C₀ * (k + 1)) ≤ g3 k := by
                  dsimp only [g3]; rw [ite_eq_left hk']
                  calc ((4 : ℝ) ^ (k + 1))⁻¹ * syrL2Sq 3 (1 / 2) (C₀ * (k + 1))
                      ≤ ((4 : ℝ) ^ (k + 1))⁻¹ * (B * ((C₀ * (k + 1) + 1 : ℕ) : ℝ)) :=
                        mul_le_mul_of_nonneg_left hIH (by positivity)
                    _ = _ := by ring
                linarith
          have hs_g1 : Summable g1 := summable_of_ne_finset_zero (s := Finset.range K₀)
            (fun k hk => ite_eq_right (by simp only [Finset.mem_range] at hk; exact hk))
          have hs_g2 : Summable g2 := by
            have hrew : g2 = fun k => (D_tel * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ k := by
              ext k; dsimp only [g2]; rw [pow_succ']; ring
            rw [hrew]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
          have hs_g3 : Summable g3 := by
            have hrew : g3 = fun k => B * (if K₀ ≤ k then ((4 : ℝ) ^ (k + 1))⁻¹ * ((C₀ * (k + 1) + 1 : ℕ) : ℝ) else 0) := by
              ext k; dsimp only [g3]; split_ifs <;> ring
            rw [hrew]
            have h1 : Summable (fun k : ℕ => if K₀ ≤ k then ((4 : ℝ) ^ (k + 1))⁻¹ * ((C₀ * (k + 1) + 1 : ℕ) : ℝ) else 0) := by
              refine Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun k => ?_)
                ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (((C₀ : ℝ) + 1) * (1 / 4 : ℝ)))
              split_ifs
              · have hk2 : ∀ n : ℕ, n + 1 ≤ 2 ^ n := fun n => by induction n with | zero => simp | succ n ih => rw [pow_succ]; omega
                have hle : ((C₀ * (k + 1) + 1 : ℕ) : ℝ) ≤ ((C₀ : ℝ) + 1) * (2 : ℝ) ^ k := by
                  have h1 : C₀ * (k + 1) + 1 ≤ (C₀ + 1) * 2 ^ k := by have := hk2 k; nlinarith
                  calc ((C₀ * (k + 1) + 1 : ℕ) : ℝ) ≤ (((C₀ + 1) * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast h1
                    _ = ((C₀ : ℝ) + 1) * (2 : ℝ) ^ k := by push_cast; ring
                calc ((4 : ℝ) ^ (k + 1))⁻¹ * ((C₀ * (k + 1) + 1 : ℕ) : ℝ)
                    ≤ ((4 : ℝ) ^ (k + 1))⁻¹ * (((C₀ : ℝ) + 1) * (2 : ℝ) ^ k) :=
                      mul_le_mul_of_nonneg_left hle (by positivity)
                  _ = ((C₀ : ℝ) + 1) * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
                      rw [pow_succ', mul_inv, show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num,
                          mul_inv]
                      simp only [one_div, inv_pow]
                      field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
              · positivity
            exact h1.mul_left B
          have hs_lhs : Summable (fun k : ℕ => ((4 : ℝ) ^ (k + 1))⁻¹ * F_pair m (collatzPairState (k + 1) (Nat.succ_pos k))) :=
            Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (F_pair_nonneg m _)) hpt ((hs_g1.add hs_g2).add hs_g3)
          have hsum_g1 : ∑' k : ℕ, g1 k = ∑ k ∈ Finset.range K₀, ((4 : ℝ) ^ (k + 1))⁻¹ * syrL2Sq 3 (1 / 2) (C₀ * (k + 1)) := by
            rw [tsum_eq_sum (s := Finset.range K₀) (fun k hk => ite_eq_right (by simp only [Finset.mem_range] at hk; exact hk))]
            exact Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk)
          have hsum_g2 : ∑' k : ℕ, g2 k = D_tel := by
            have hrew : g2 = fun k => (D_tel * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ k := by
              ext k; dsimp only [g2]; rw [pow_succ']; ring
            rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
          have hsum_g3 : 2 * ∑' k : ℕ, g3 k ≤ B * (1 / 2 : ℝ) := by
            have hrew : g3 = fun k => B * (if K₀ ≤ k then ((4 : ℝ) ^ (k + 1))⁻¹ * ((C₀ * (k + 1) + 1 : ℕ) : ℝ) else 0) := by
              ext k; dsimp only [g3]; split_ifs <;> ring
            rw [hrew, tsum_mul_left, mul_left_comm]
            exact mul_le_mul_of_nonneg_left htail_half hB_pos.le
          have hsum_le := Summable.tsum_le_tsum hpt hs_lhs ((hs_g1.add hs_g2).add hs_g3)
          rw [Summable.tsum_add (hs_g1.add hs_g2) hs_g3, Summable.tsum_add hs_g1 hs_g2, hsum_g1, hsum_g2] at hsum_le
          dsimp only [M₀, B] at hsum_g3 ⊢
          linarith
        push_cast; linarith
  -- Deduce `∀ k ≥ 1, pairExcess 3 2 k ≤ B` immediately from the same step (since `E_{m+1} = K_{m+1} - K_m` isn't enough, reuse `hEm` via `pairExcess 3 2 (m + 1) ≤ B`)!
  -- Wait: extract `∀ m, pairExcess 3 2 (m + 1) ≤ B` cleanly from `hK_lin`!
  refine ⟨B, hB_pos.le, ?_, hK_lin⟩
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [pairExcess_three_two_eq]
  let g1 (j : ℕ) : ℝ := if j < K₀ then ((4 : ℝ) ^ (j + 1))⁻¹ * syrL2Sq 3 (1 / 2) (C₀ * (j + 1)) else 0
  let g2 (j : ℕ) : ℝ := D_tel * (1 / 2 : ℝ) ^ (j + 1)
  let g3 (j : ℕ) : ℝ := if K₀ ≤ j then B * (((4 : ℝ) ^ (j + 1))⁻¹ * ((C₀ * (j + 1) + 1 : ℕ) : ℝ)) else 0
  have hpt : ∀ j : ℕ, ((4 : ℝ) ^ (j + 1))⁻¹ * F_pair m (collatzPairState (j + 1) (Nat.succ_pos j)) ≤
      g1 j + g2 j + g3 j := by
    intro j
    have hg1_nn : 0 ≤ g1 j := by
      dsimp only [g1]; split_ifs
      · exact mul_nonneg (by positivity) ((F_pair_nonneg _ (collatzPairState 1 le_rfl)).trans (F_pair_le_syrL2Sq _ _))
      · exact le_rfl
    have hg2_nn : 0 ≤ g2 j := by dsimp only [g2]; positivity
    have hg3_nn : 0 ≤ g3 j := by dsimp only [g3]; split_ifs <;> positivity
    by_cases hlt : m < C₀ * (j + 1)
    · have hle_Km : ((4 : ℝ) ^ (j + 1))⁻¹ * F_pair m (collatzPairState (j + 1) (Nat.succ_pos j)) ≤
          ((4 : ℝ) ^ (j + 1))⁻¹ * syrL2Sq 3 (1 / 2) m :=
        mul_le_mul_of_nonneg_left (F_pair_le_syrL2Sq m _) (by positivity)
      by_cases hj : j < K₀
      · have h1 : ((4 : ℝ) ^ (j + 1))⁻¹ * syrL2Sq 3 (1 / 2) m ≤ g1 j := by
          dsimp only [g1]; rw [ite_eq_left hj]
          exact mul_le_mul_of_nonneg_left (syrL2Sq_three_half_mono hlt.le) (by positivity)
        linarith
      · have hj' : K₀ ≤ j := by omega
        have hBm : syrL2Sq 3 (1 / 2) m ≤ B * ((C₀ * (j + 1) + 1 : ℕ) : ℝ) :=
          (hK_lin m).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : m + 1 ≤ C₀ * (j + 1) + 1)) hB_pos.le)
        have h3 : ((4 : ℝ) ^ (j + 1))⁻¹ * syrL2Sq 3 (1 / 2) m ≤ g3 j := by
          dsimp only [g3]; rw [ite_eq_left hj']
          calc ((4 : ℝ) ^ (j + 1))⁻¹ * syrL2Sq 3 (1 / 2) m
              ≤ ((4 : ℝ) ^ (j + 1))⁻¹ * (B * ((C₀ * (j + 1) + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hBm (by positivity)
            _ = _ := by ring
        linarith
    · push Not at hlt
      have ht := htel (j + 1) (Nat.succ_pos j) m hlt
      have hF_le : ((4 : ℝ) ^ (j + 1))⁻¹ * F_pair m (collatzPairState (j + 1) (Nat.succ_pos j)) ≤
          ((4 : ℝ) ^ (j + 1))⁻¹ * syrL2Sq 3 (1 / 2) (C₀ * (j + 1)) + g2 j := by
        have h1 : F_pair m (collatzPairState (j + 1) (Nat.succ_pos j)) ≤
            F_pair (C₀ * (j + 1)) (collatzPairState (j + 1) (Nat.succ_pos j)) +
            |F_pair m (collatzPairState (j + 1) (Nat.succ_pos j)) -
              F_pair (C₀ * (j + 1)) (collatzPairState (j + 1) (Nat.succ_pos j))| := by
          linarith [le_abs_self (F_pair m (collatzPairState (j + 1) (Nat.succ_pos j)) -
            F_pair (C₀ * (j + 1)) (collatzPairState (j + 1) (Nat.succ_pos j)))]
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((4 : ℝ) ^ (j + 1))⁻¹)
        have h3 : ((4 : ℝ) ^ (j + 1))⁻¹ * F_pair (C₀ * (j + 1)) (collatzPairState (j + 1) (Nat.succ_pos j)) ≤
            ((4 : ℝ) ^ (j + 1))⁻¹ * syrL2Sq 3 (1 / 2) (C₀ * (j + 1)) :=
          mul_le_mul_of_nonneg_left (F_pair_le_syrL2Sq _ _) (by positivity)
        dsimp only [g2]; linarith
      by_cases hj : j < K₀
      · have h1 : ((4 : ℝ) ^ (j + 1))⁻¹ * syrL2Sq 3 (1 / 2) (C₀ * (j + 1)) = g1 j := by
          dsimp only [g1]; rw [ite_eq_left hj]
        linarith
      · have hj' : K₀ ≤ j := by omega
        have hIH : syrL2Sq 3 (1 / 2) (C₀ * (j + 1)) ≤ B * ((C₀ * (j + 1) + 1 : ℕ) : ℝ) := by
          simpa only [Nat.cast_add, Nat.cast_one] using hK_lin (C₀ * (j + 1))
        have h3 : ((4 : ℝ) ^ (j + 1))⁻¹ * syrL2Sq 3 (1 / 2) (C₀ * (j + 1)) ≤ g3 j := by
          dsimp only [g3]; rw [ite_eq_left hj']
          calc ((4 : ℝ) ^ (j + 1))⁻¹ * syrL2Sq 3 (1 / 2) (C₀ * (j + 1))
              ≤ ((4 : ℝ) ^ (j + 1))⁻¹ * (B * ((C₀ * (j + 1) + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hIH (by positivity)
            _ = _ := by ring
        linarith
  have hs_g1 : Summable g1 := summable_of_ne_finset_zero (s := Finset.range K₀)
    (fun j hj => ite_eq_right (by simp only [Finset.mem_range] at hj; exact hj))
  have hs_g2 : Summable g2 := by
    have hrew : g2 = fun j => (D_tel * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ j := by
      ext j; dsimp only [g2]; rw [pow_succ']; ring
    rw [hrew]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hs_g3 : Summable g3 := by
    have hrew : g3 = fun j => B * (if K₀ ≤ j then ((4 : ℝ) ^ (j + 1))⁻¹ * ((C₀ * (j + 1) + 1 : ℕ) : ℝ) else 0) := by
      ext j; dsimp only [g3]; split_ifs <;> ring
    rw [hrew]
    refine (Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun j => ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (((C₀ : ℝ) + 1) * (1 / 4 : ℝ)))).mul_left B
    split_ifs
    · have hj2 : ∀ n : ℕ, n + 1 ≤ 2 ^ n := fun n => by induction n with | zero => simp | succ n ih => rw [pow_succ]; omega
      have hle : ((C₀ * (j + 1) + 1 : ℕ) : ℝ) ≤ ((C₀ : ℝ) + 1) * (2 : ℝ) ^ j := by
        have h1 : C₀ * (j + 1) + 1 ≤ (C₀ + 1) * 2 ^ j := by have := hj2 j; nlinarith
        calc ((C₀ * (j + 1) + 1 : ℕ) : ℝ) ≤ (((C₀ + 1) * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast h1
          _ = ((C₀ : ℝ) + 1) * (2 : ℝ) ^ j := by push_cast; ring
      calc ((4 : ℝ) ^ (j + 1))⁻¹ * ((C₀ * (j + 1) + 1 : ℕ) : ℝ)
          ≤ ((4 : ℝ) ^ (j + 1))⁻¹ * (((C₀ : ℝ) + 1) * (2 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = ((C₀ : ℝ) + 1) * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by
            rw [pow_succ', mul_inv, show (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j by rw [← mul_pow]; norm_num,
                mul_inv]
            simp only [one_div, inv_pow]
            field_simp [show (2 : ℝ) ^ j ≠ 0 by positivity]
    · positivity
  have hs_lhs : Summable (fun j : ℕ => ((4 : ℝ) ^ (j + 1))⁻¹ * F_pair m (collatzPairState (j + 1) (Nat.succ_pos j))) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (F_pair_nonneg m _)) hpt ((hs_g1.add hs_g2).add hs_g3)
  have hsum_g1 : ∑' j : ℕ, g1 j = ∑ j ∈ Finset.range K₀, ((4 : ℝ) ^ (j + 1))⁻¹ * syrL2Sq 3 (1 / 2) (C₀ * (j + 1)) := by
    rw [tsum_eq_sum (s := Finset.range K₀) (fun j hj => ite_eq_right (by simp only [Finset.mem_range] at hj; exact hj))]
    exact Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_range.mp hj)
  have hsum_g2 : ∑' j : ℕ, g2 j = D_tel := by
    have hrew : g2 = fun j => (D_tel * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ j := by
      ext j; dsimp only [g2]; rw [pow_succ']; ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have hsum_g3 : 2 * ∑' j : ℕ, g3 j ≤ B * (1 / 2 : ℝ) := by
    have hrew : g3 = fun j => B * (if K₀ ≤ j then ((4 : ℝ) ^ (j + 1))⁻¹ * ((C₀ * (j + 1) + 1 : ℕ) : ℝ) else 0) := by
      ext j; dsimp only [g3]; split_ifs <;> ring
    rw [hrew, tsum_mul_left, mul_left_comm]
    exact mul_le_mul_of_nonneg_left htail_half hB_pos.le
  have hsum_le := Summable.tsum_le_tsum hpt hs_lhs ((hs_g1.add hs_g2).add hs_g3)
  rw [Summable.tsum_add (hs_g1.add hs_g2) hs_g3, Summable.tsum_add hs_g1 hs_g2, hsum_g1, hsum_g2] at hsum_le
  dsimp only [M₀, B] at hsum_g3 ⊢
  linarith

/-- Unconditional uniform positive lower floor on `pairExcess 3 2 (m + 1)` (`m ≥ 1`),
    directly from Wave 251's unconditional `theorem_unconditional_uniform_unit_atom_floor`! -/
private lemma pairExcess_three_two_pos_floor :
    ∃ c_floor : ℝ, 0 < c_floor ∧ ∀ m : ℕ, 1 ≤ m → c_floor ≤ pairExcess 3 2 (m + 1) := by
  obtain ⟨β, hβ, hfloor⟩ :=
    Collatz.Wave251.AllRealMultifractalAndUniversalRajchman.unconditional_syrDist_three_unit_floor
  refine ⟨β ^ 2 / 6, by positivity, fun m hm => ?_⟩
  -- For `y : ZMod (3^m)` with `y.val % 3 = 1`, BOTH `y` and `4 * y + 1` are units mod `3`!
  set S₁ : Finset (ZMod (3 ^ m)) := Finset.univ.filter (fun y => y.val % 3 = 1)
  have hcard_ge : 3 ^ (m - 1) ≤ S₁.card := by
    have h3m : 3 ^ m = 3 * 3 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    let f : Fin (3 ^ (m - 1)) → ZMod (3 ^ m) := fun j => ((3 * j.val + 1 : ℕ) : ZMod (3 ^ m))
    have hlt : ∀ j : Fin (3 ^ (m - 1)), 3 * j.val + 1 < 3 ^ m := fun j => by
      have := j.isLt; omega
    have hval : ∀ j : Fin (3 ^ (m - 1)), (f j).val = 3 * j.val + 1 := fun j => by
      dsimp only [f]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt j)]
    have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin (3 ^ (m - 1)))), f j ∈ S₁ := fun j _ => by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, hval j]; omega
    have hinj : Set.InjOn f (Finset.univ : Finset (Fin (3 ^ (m - 1)))) := fun j₁ _ j₂ _ heq => by
      have h1 := congrArg ZMod.val heq
      rw [hval j₁, hval j₂] at h1
      exact Fin.ext (by omega)
    simpa using Finset.card_le_card_of_injOn f hmaps hinj
  have hF1_ge : β ^ 2 / 3 ≤ F_pair m (collatzPairState 1 le_rfl) := by
    unfold F_pair
    rw [(collatzPairState_mod 1 le_rfl m).1, (collatzPairState_mod 1 le_rfl m).2, pow_one]
    have ht1 : tShift 3 1 = 1 := by
      have h := q_mul_tShift_add_one 3 1
      rw [ordTwo_three] at h; omega
    rw [ht1, Nat.cast_one]
    unfold syrPairCorr
    have hsum_ge : ∑ y ∈ S₁, (β * ((3 : ℝ) ^ m)⁻¹) * (β * ((3 : ℝ) ^ m)⁻¹) ≤
        ∑ y : ZMod (3 ^ m), syrDistBiased 3 (1 / 2) m y * syrDistBiased 3 (1 / 2) m ((4 : ZMod (3 ^ m)) * y + 1) := by
      refine (Finset.sum_le_sum fun y hy => ?_).trans
        (Finset.sum_le_univ_sum_of_nonneg fun y =>
          mul_nonneg (syrDistBiased_nonneg 3 half_pos_s3 half_lt_one_s3 m y)
            (syrDistBiased_nonneg 3 half_pos_s3 half_lt_one_s3 m _))
      have hy1 : y.val % 3 = 1 := (Finset.mem_filter.mp hy).2
      have hny : ¬ 3 ∣ y.val := by omega
      have h4y_mod : ((4 : ZMod (3 ^ m)) * y + 1).val % 3 = 2 := by
        have h3dvd : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
        have hval_eq : ((4 : ZMod (3 ^ m)) * y + 1).val = (4 * y.val + 1) % 3 ^ m := by
          have h1 : (4 : ZMod (3 ^ m)) * y + 1 = ((4 * y.val + 1 : ℕ) : ZMod (3 ^ m)) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          rw [h1, ZMod.val_natCast]
        rw [hval_eq, Nat.mod_mod_of_dvd _ h3dvd]; omega
      have hnz : ¬ 3 ∣ ((4 : ZMod (3 ^ m)) * y + 1).val := by omega
      have h1 : β * ((3 : ℝ) ^ m)⁻¹ ≤ syrDistBiased 3 (1 / 2) m y := by
        rw [syrDistBiased_half_eq_syrDist]; exact hfloor m hm y hny
      have h2 : β * ((3 : ℝ) ^ m)⁻¹ ≤ syrDistBiased 3 (1 / 2) m ((4 : ZMod (3 ^ m)) * y + 1) := by
        rw [syrDistBiased_half_eq_syrDist]; exact hfloor m hm _ hnz
      exact mul_le_mul h1 h2 (by positivity) (syrDistBiased_nonneg 3 half_pos_s3 half_lt_one_s3 m y)
    have hconst : ∑ _y ∈ S₁, (β * ((3 : ℝ) ^ m)⁻¹) * (β * ((3 : ℝ) ^ m)⁻¹) =
        (S₁.card : ℝ) * (β ^ 2 * (((3 : ℝ) ^ m)⁻¹) ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hcardR : (3 : ℝ) ^ (m - 1) ≤ (S₁.card : ℝ) := by exact_mod_cast hcard_ge
    have h3m_eq : (3 : ℝ) ^ m = 3 * (3 : ℝ) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    calc β ^ 2 / 3
        = (3 : ℝ) ^ m * ((3 : ℝ) ^ (m - 1) * (β ^ 2 * (((3 : ℝ) ^ m)⁻¹) ^ 2)) := by
          rw [h3m_eq]; field_simp [show (3 : ℝ) ^ (m - 1) ≠ 0 by positivity]
      _ ≤ (3 : ℝ) ^ m * ((S₁.card : ℝ) * (β ^ 2 * (((3 : ℝ) ^ m)⁻¹) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcardR (by positivity)) (by positivity)
      _ = (3 : ℝ) ^ m * ∑ _y ∈ S₁, (β * ((3 : ℝ) ^ m)⁻¹) * (β * ((3 : ℝ) ^ m)⁻¹) := by rw [hconst]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  rw [pairExcess_three_two_eq]
  have hs : Summable (fun k : ℕ => ((4 : ℝ) ^ (k + 1))⁻¹ * F_pair m (collatzPairState (k + 1) (Nat.succ_pos k))) := by
    have hK_nn : 0 ≤ syrL2Sq 3 (1 / 2) m := (F_pair_nonneg m (collatzPairState 1 le_rfl)).trans (F_pair_le_syrL2Sq m _)
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (F_pair_nonneg m _))
      (fun k => mul_le_mul_of_nonneg_left (F_pair_le_syrL2Sq m _) (by positivity)) ?_
    have hrew : (fun k : ℕ => ((4 : ℝ) ^ (k + 1))⁻¹ * syrL2Sq 3 (1 / 2) m) =
        fun k => ((1 / 4 : ℝ) * syrL2Sq 3 (1 / 2) m) * (1 / 4 : ℝ) ^ k := by
      ext k; simp only [pow_succ', mul_inv, one_div, inv_pow]; ring
    rw [hrew]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsingle := hs.le_tsum 0 (fun k _ => mul_nonneg (by positivity) (F_pair_nonneg m _))
  have h0 : ((4 : ℝ) ^ (0 + 1))⁻¹ * F_pair m (collatzPairState (0 + 1) (Nat.succ_pos 0)) =
      (1 / 4 : ℝ) * F_pair m (collatzPairState 1 le_rfl) := by norm_num
  rw [h0] at hsingle
  linarith

/-- **Pillar 3B (`theorem_unconditional_Km_linear_asymptotic`):**
    100% UNCONDITIONAL Exact Linear `L^2` Growth with Super-Polynomial Remainder (Wave 255D Thm 1A):
    there exist `E_inf > 0` and `C_inf : ℝ` such that:
    1. `∀ A : ℕ, ∃ C_A ≥ 0, ∀ m ≥ 1, |syrL2Sq 3 (1 / 2) m - (E_inf * m + C_inf)| ≤ C_A / m^A`;
    2. `Filter.Tendsto (pairExcess 3 2) Filter.atTop (nhds E_inf)`;
    3. `Filter.Tendsto (fun m : ℕ => syrL2Sq 3 (1 / 2) m / (m : ℝ)) Filter.atTop (nhds E_inf)`. -/
theorem theorem_unconditional_Km_linear_asymptotic :
    ∃ (E_inf C_inf : ℝ), 0 < E_inf ∧
      (∀ A : ℕ, ∃ C_A : ℝ, 0 ≤ C_A ∧ ∀ m : ℕ, 1 ≤ m →
        |syrL2Sq 3 (1 / 2) m - (E_inf * (m : ℝ) + C_inf)| ≤ C_A / (m : ℝ) ^ A) ∧
      Filter.Tendsto (pairExcess 3 2) Filter.atTop (nhds E_inf) ∧
      Filter.Tendsto (fun m : ℕ => syrL2Sq 3 (1 / 2) m / (m : ℝ)) Filter.atTop (nhds E_inf) := by
  obtain ⟨B, hB_nn, hE_bdd, hK_lin⟩ := theorem_unconditional_pairExcess_bddAbove
  -- Step 1: For each `k : ℕ`, `t ↦ F_pair t (collatzPairState (k + 1) _)` converges to a limit `F_inf k ≥ 0`!
  have hconv_k : ∀ k : ℕ, ∃ L : ℝ, 0 ≤ L ∧
      Filter.Tendsto (fun t : ℕ => F_pair t (collatzPairState (k + 1) (Nat.succ_pos k))) Filter.atTop (nhds L) := by
    intro k
    obtain ⟨ρ_bad, C₁, C₂, hρ0, hρ1, hC₁, hC₂, hdiff⟩ := theorem_fixed_n1_pair_difference_bound 2
    set xk := collatzPairState (k + 1) (Nat.succ_pos k)
    have hcauchy : CauchySeq (fun t : ℕ => F_pair t xk) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hlim_ρ : Filter.Tendsto (fun n : ℕ => ρ_bad ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
      have hlim_inv : Filter.Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        refine (h1.comp (Filter.tendsto_sub_atTop_nat 1)).congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn; rfl
      set M1 : ℝ := (4 : ℝ) ^ (k + 1) * C₁ * Real.exp (2 * thetaTilt * ((k + 1 : ℕ) : ℝ)) / (1 - ρ_bad)
      set M2 : ℝ := C₂
      have hlim_sum : Filter.Tendsto (fun n : ℕ => M1 * ρ_bad ^ n + M2 * ((n - 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) := by
        simpa only [mul_zero, add_zero] using (hlim_ρ.const_mul M1).add (hlim_inv.const_mul M2)
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim_sum) ε hε
      refine ⟨max 2 N₁, fun m hm n hn => ?_⟩
      wlog hmn : m ≤ n generalizing m n
      · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
      have hm2 : 2 ≤ m := (le_max_left 2 N₁).trans hm
      have hsum_tel : F_pair n xk - F_pair m xk = ∑ t ∈ Finset.Ico m n, (F_pair (t + 1) xk - F_pair t xk) := by
        clear hn
        induction n, hmn using Nat.le_induction with
        | base => simp
        | succ n hmn ih => rw [Finset.sum_Ico_succ_top hmn, ← ih]; ring
      have hstep : ∀ t ∈ Finset.Ico m n, |F_pair (t + 1) xk - F_pair t xk| ≤
          ((4 : ℝ) ^ (k + 1) * C₁ * Real.exp (2 * thetaTilt * ((k + 1 : ℕ) : ℝ))) * ρ_bad ^ t + C₂ * ((t : ℝ) ^ 2)⁻¹ := by
        intro t ht
        have ht2 : 2 ≤ t := le_trans hm2 (Finset.mem_Ico.mp ht).1
        have hd := hdiff (k + 1) (Nat.succ_pos k) t ht2
        have heq : F_pair (t + 1) xk - F_pair t xk =
            syrPairCorr 3 (1 / 2) (t + 1) ((4 : ZMod (3 ^ (t + 1))) ^ (k + 1)) (tShift 3 (k + 1) : ZMod (3 ^ (t + 1))) -
            syrPairCorr 3 (1 / 2) t ((4 : ZMod (3 ^ t)) ^ (k + 1)) (tShift 3 (k + 1) : ZMod (3 ^ t)) := by
          unfold F_pair; rw [(collatzPairState_mod (k + 1) (Nat.succ_pos k) (t + 1)).1,
            (collatzPairState_mod (k + 1) (Nat.succ_pos k) (t + 1)).2,
            (collatzPairState_mod (k + 1) (Nat.succ_pos k) t).1,
            (collatzPairState_mod (k + 1) (Nat.succ_pos k) t).2]
        rw [heq]
        have hmul := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ (k + 1))
        have h4ne : (4 : ℝ) ^ (k + 1) ≠ 0 := by positivity
        have hcancel : (4 : ℝ) ^ (k + 1) * ((4 : ℝ) ^ (k + 1))⁻¹ = 1 := mul_inv_cancel₀ h4ne
        calc |syrPairCorr 3 (1 / 2) (t + 1) ((4 : ZMod (3 ^ (t + 1))) ^ (k + 1)) (tShift 3 (k + 1) : ZMod (3 ^ (t + 1))) -
                syrPairCorr 3 (1 / 2) t ((4 : ZMod (3 ^ t)) ^ (k + 1)) (tShift 3 (k + 1) : ZMod (3 ^ t))|
            = (4 : ℝ) ^ (k + 1) * (((4 : ℝ) ^ (k + 1))⁻¹ *
                |syrPairCorr 3 (1 / 2) (t + 1) ((4 : ZMod (3 ^ (t + 1))) ^ (k + 1)) (tShift 3 (k + 1) : ZMod (3 ^ (t + 1))) -
                  syrPairCorr 3 (1 / 2) t ((4 : ZMod (3 ^ t)) ^ (k + 1)) (tShift 3 (k + 1) : ZMod (3 ^ t))|) := by
              rw [← mul_assoc, hcancel, one_mul]
          _ ≤ (4 : ℝ) ^ (k + 1) * (C₁ * Real.exp (2 * thetaTilt * ((k + 1 : ℕ) : ℝ)) * ρ_bad ^ t +
                C₂ * ((4 : ℝ) ^ (k + 1))⁻¹ / (t : ℝ) ^ 2) := hmul
          _ = ((4 : ℝ) ^ (k + 1) * C₁ * Real.exp (2 * thetaTilt * ((k + 1 : ℕ) : ℝ))) * ρ_bad ^ t +
                C₂ * ((t : ℝ) ^ 2)⁻¹ := by
              rw [mul_add, mul_div_assoc, mul_left_comm ((4 : ℝ) ^ (k + 1)) C₂, ← mul_div_assoc,
                  hcancel, one_div]; ring
      have hgeom : ∑ t ∈ Finset.Ico m n, ρ_bad ^ t ≤ ρ_bad ^ m / (1 - ρ_bad) := by
        have hs : Summable (fun j : ℕ => ρ_bad ^ (m + j)) := by
          have hrew : (fun j : ℕ => ρ_bad ^ (m + j)) = fun j => ρ_bad ^ m * ρ_bad ^ j := by ext j; rw [pow_add]
          rw [hrew]; exact (summable_geometric_of_lt_one hρ0.le hρ1).mul_left _
        have hbij : ∑ t ∈ Finset.Ico m n, ρ_bad ^ t = ∑ j ∈ Finset.range (n - m), ρ_bad ^ (m + j) :=
          Finset.sum_bij (fun t _ => t - m) (fun t ht => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp ht; omega))
            (fun t₁ ht₁ t₂ ht₂ h => by have := Finset.mem_Ico.mp ht₁; have := Finset.mem_Ico.mp ht₂; omega)
            (fun j hj => ⟨m + j, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
            (fun t ht => by have := Finset.mem_Ico.mp ht; congr 1; omega)
        rw [hbij]
        refine (hs.sum_le_tsum _ (fun _ _ => pow_nonneg hρ0.le _)).trans_eq ?_
        have hrew : (fun j : ℕ => ρ_bad ^ (m + j)) = fun j => ρ_bad ^ m * ρ_bad ^ j := by ext j; rw [pow_add]
        rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hρ0.le hρ1]; ring
      have hdist_le : dist (F_pair m xk) (F_pair n xk) ≤ M1 * ρ_bad ^ m + M2 * ((m - 1 : ℕ) : ℝ)⁻¹ := by
        rw [Real.dist_eq, abs_sub_comm, hsum_tel]
        calc |∑ t ∈ Finset.Ico m n, (F_pair (t + 1) xk - F_pair t xk)|
            ≤ ∑ t ∈ Finset.Ico m n, |F_pair (t + 1) xk - F_pair t xk| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ t ∈ Finset.Ico m n, (((4 : ℝ) ^ (k + 1) * C₁ * Real.exp (2 * thetaTilt * ((k + 1 : ℕ) : ℝ))) * ρ_bad ^ t +
                C₂ * ((t : ℝ) ^ 2)⁻¹) := Finset.sum_le_sum hstep
          _ = ((4 : ℝ) ^ (k + 1) * C₁ * Real.exp (2 * thetaTilt * ((k + 1 : ℕ) : ℝ))) * (∑ t ∈ Finset.Ico m n, ρ_bad ^ t) +
              C₂ * ∑ t ∈ Finset.Ico m n, ((t : ℝ) ^ 2)⁻¹ := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ ((4 : ℝ) ^ (k + 1) * C₁ * Real.exp (2 * thetaTilt * ((k + 1 : ℕ) : ℝ))) * (ρ_bad ^ m / (1 - ρ_bad)) +
              C₂ * ((m - 1 : ℕ) : ℝ)⁻¹ :=
              add_le_add (mul_le_mul_of_nonneg_left hgeom (by positivity))
                (mul_le_mul_of_nonneg_left (sum_Ico_inv_sq_le hm2 hmn) hC₂.le)
          _ = M1 * ρ_bad ^ m + M2 * ((m - 1 : ℕ) : ℝ)⁻¹ := by dsimp only [M1, M2]; ring
      have hlt_ε := hN₁ m ((le_max_right 2 N₁).trans hm)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt_ε
      exact hdist_le.trans_lt hlt_ε
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    exact ⟨L, ge_of_tendsto' hL (fun t => F_pair_nonneg t xk), hL⟩
  let F_inf (k : ℕ) : ℝ := (hconv_k k).choose
  have hFinf_nn : ∀ k, 0 ≤ F_inf k := fun k => (hconv_k k).choose_spec.1
  have hFinf_tend : ∀ k, Filter.Tendsto (fun t => F_pair t (collatzPairState (k + 1) (Nat.succ_pos k))) Filter.atTop (nhds (F_inf k)) :=
    fun k => (hconv_k k).choose_spec.2
  -- Step 2: Rate bound on `|F_pair T - F_inf k|` for EVERY `A : ℕ`!
  have hFinf_rate : ∀ A : ℕ, ∃ (ρ_bad C₁ C₂ : ℝ), 0 < ρ_bad ∧ ρ_bad < 1 ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (k : ℕ) (T : ℕ), 2 ≤ T →
        ((4 : ℝ) ^ (k + 1))⁻¹ * |F_pair T (collatzPairState (k + 1) (Nat.succ_pos k)) - F_inf k| ≤
        (C₁ / (1 - ρ_bad)) * Real.exp (2 * thetaTilt * ((k + 1 : ℕ) : ℝ)) * ρ_bad ^ T +
        2 * C₂ * ((4 : ℝ) ^ (k + 1))⁻¹ / (T : ℝ) ^ (A + 1) := by
    intro A
    obtain ⟨ρ_bad, C₁, C₂, hρ0, hρ1, hC₁, hC₂, hdiff⟩ := theorem_fixed_n1_pair_difference_bound (A + 2)
    refine ⟨ρ_bad, C₁, C₂, hρ0, hρ1, hC₁, hC₂, fun k T hT2 => ?_⟩
    set xk := collatzPairState (k + 1) (Nat.succ_pos k)
    have hfin : ∀ N : ℕ, T ≤ N →
        ((4 : ℝ) ^ (k + 1))⁻¹ * |F_pair T xk - F_pair N xk| ≤
        (C₁ / (1 - ρ_bad)) * Real.exp (2 * thetaTilt * ((k + 1 : ℕ) : ℝ)) * ρ_bad ^ T +
        2 * C₂ * ((4 : ℝ) ^ (k + 1))⁻¹ / (T : ℝ) ^ (A + 1) := by
      intro N hTN
      have hsum_tel : F_pair N xk - F_pair T xk = ∑ t ∈ Finset.Ico T N, (F_pair (t + 1) xk - F_pair t xk) := by
        induction N, hTN using Nat.le_induction with
        | base => simp
        | succ N hTN ih => rw [Finset.sum_Ico_succ_top hTN, ← ih]; ring
      have hstep : ∀ t ∈ Finset.Ico T N,
          ((4 : ℝ) ^ (k + 1))⁻¹ * |F_pair (t + 1) xk - F_pair t xk| ≤
          C₁ * Real.exp (2 * thetaTilt * ((k + 1 : ℕ) : ℝ)) * ρ_bad ^ t +
          C₂ * ((4 : ℝ) ^ (k + 1))⁻¹ * ((t : ℝ) ^ (A + 2))⁻¹ := by
        intro t ht
        have hd := hdiff (k + 1) (Nat.succ_pos k) t (le_trans hT2 (Finset.mem_Ico.mp ht).1)
        have heq : F_pair (t + 1) xk - F_pair t xk =
            syrPairCorr 3 (1 / 2) (t + 1) ((4 : ZMod (3 ^ (t + 1))) ^ (k + 1)) (tShift 3 (k + 1) : ZMod (3 ^ (t + 1))) -
            syrPairCorr 3 (1 / 2) t ((4 : ZMod (3 ^ t)) ^ (k + 1)) (tShift 3 (k + 1) : ZMod (3 ^ t)) := by
          unfold F_pair; rw [(collatzPairState_mod (k + 1) (Nat.succ_pos k) (t + 1)).1,
            (collatzPairState_mod (k + 1) (Nat.succ_pos k) (t + 1)).2,
            (collatzPairState_mod (k + 1) (Nat.succ_pos k) t).1,
            (collatzPairState_mod (k + 1) (Nat.succ_pos k) t).2]
        rw [heq]; simpa only [div_eq_mul_inv] using hd
      have hgeom : ∑ t ∈ Finset.Ico T N, ρ_bad ^ t ≤ ρ_bad ^ T / (1 - ρ_bad) := by
        have hs : Summable (fun j : ℕ => ρ_bad ^ (T + j)) := by
          have hrew : (fun j : ℕ => ρ_bad ^ (T + j)) = fun j => ρ_bad ^ T * ρ_bad ^ j := by ext j; rw [pow_add]
          rw [hrew]; exact (summable_geometric_of_lt_one hρ0.le hρ1).mul_left _
        have hbij : ∑ t ∈ Finset.Ico T N, ρ_bad ^ t = ∑ j ∈ Finset.range (N - T), ρ_bad ^ (T + j) :=
          Finset.sum_bij (fun t _ => t - T) (fun t ht => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp ht; omega))
            (fun t₁ ht₁ t₂ ht₂ h => by have := Finset.mem_Ico.mp ht₁; have := Finset.mem_Ico.mp ht₂; omega)
            (fun j hj => ⟨T + j, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
            (fun t ht => by have := Finset.mem_Ico.mp ht; congr 1; omega)
        rw [hbij]
        refine (hs.sum_le_tsum _ (fun _ _ => pow_nonneg hρ0.le _)).trans_eq ?_
        have hrew : (fun j : ℕ => ρ_bad ^ (T + j)) = fun j => ρ_bad ^ T * ρ_bad ^ j := by ext j; rw [pow_add]
        rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hρ0.le hρ1]; ring
      rw [abs_sub_comm, hsum_tel]
      calc ((4 : ℝ) ^ (k + 1))⁻¹ * |∑ t ∈ Finset.Ico T N, (F_pair (t + 1) xk - F_pair t xk)|
          ≤ ∑ t ∈ Finset.Ico T N, ((4 : ℝ) ^ (k + 1))⁻¹ * |F_pair (t + 1) xk - F_pair t xk| := by
            rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ ∑ t ∈ Finset.Ico T N, (C₁ * Real.exp (2 * thetaTilt * ((k + 1 : ℕ) : ℝ)) * ρ_bad ^ t +
              C₂ * ((4 : ℝ) ^ (k + 1))⁻¹ * ((t : ℝ) ^ (A + 2))⁻¹) := Finset.sum_le_sum hstep
        _ = C₁ * Real.exp (2 * thetaTilt * ((k + 1 : ℕ) : ℝ)) * (∑ t ∈ Finset.Ico T N, ρ_bad ^ t) +
            C₂ * ((4 : ℝ) ^ (k + 1))⁻¹ * ∑ t ∈ Finset.Ico T N, ((t : ℝ) ^ (A + 2))⁻¹ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ C₁ * Real.exp (2 * thetaTilt * ((k + 1 : ℕ) : ℝ)) * (ρ_bad ^ T / (1 - ρ_bad)) +
            C₂ * ((4 : ℝ) ^ (k + 1))⁻¹ * (2 / (T : ℝ) ^ (A + 1)) :=
            add_le_add (mul_le_mul_of_nonneg_left hgeom (by positivity))
              (mul_le_mul_of_nonneg_left (sum_Ico_inv_pow_add_two_le A hT2 hTN) (by positivity))
        _ = _ := by ring
    have htend : Filter.Tendsto (fun N : ℕ => ((4 : ℝ) ^ (k + 1))⁻¹ * |F_pair T xk - F_pair N xk|)
        Filter.atTop (nhds (((4 : ℝ) ^ (k + 1))⁻¹ * |F_pair T xk - F_inf k|)) :=
      ((tendsto_const_nhds.sub (hFinf_tend k)).abs).const_mul _
    exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨T, hfin⟩)
  -- Step 3: Summability of `4^{-(k+1)} * F_inf k` and definition of `E_inf`!
  have hFinf_ub : ∃ (C_f : ℝ), 0 < C_f ∧ ∀ k : ℕ, ((4 : ℝ) ^ (k + 1))⁻¹ * F_inf k ≤ C_f * (1 / 2 : ℝ) ^ k := by
    obtain ⟨ρ_bad, C₁, C₂, hρ0, hρ1, hC₁, hC₂, hrate⟩ := hFinf_rate 0
    have hlim_ρ : Filter.Tendsto (fun n : ℕ => ρ_bad ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim_ρ) ((1 / 2 : ℝ) * Real.exp (-(2 * thetaTilt))) (by positivity)
    set C₀ : ℕ := max 2 N₀
    have hC₀_half : Real.exp (2 * thetaTilt) * ρ_bad ^ C₀ ≤ 1 / 2 := by
      have hd := hN₀ C₀ (le_max_right _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hρ0.le _)] at hd
      have := mul_le_mul_of_nonneg_left hd.le (Real.exp_pos (2 * thetaTilt)).le
      rwa [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this
    set C_f : ℝ := B * ((C₀ : ℝ) + 1) + C₁ / (1 - ρ_bad) + C₂ + 1
    refine ⟨C_f, by positivity, fun k => ?_⟩
    have hr := hrate k (C₀ * (k + 1)) (by have : 2 ≤ C₀ := le_max_left _ _; nlinarith)
    have h1 : ((4 : ℝ) ^ (k + 1))⁻¹ * F_inf k ≤
        ((4 : ℝ) ^ (k + 1))⁻¹ * syrL2Sq 3 (1 / 2) (C₀ * (k + 1)) +
        ((4 : ℝ) ^ (k + 1))⁻¹ * |F_pair (C₀ * (k + 1)) (collatzPairState (k + 1) (Nat.succ_pos k)) - F_inf k| := by
      have ha : F_inf k ≤ F_pair (C₀ * (k + 1)) (collatzPairState (k + 1) (Nat.succ_pos k)) +
          |F_pair (C₀ * (k + 1)) (collatzPairState (k + 1) (Nat.succ_pos k)) - F_inf k| := by
        linarith [neg_abs_le (F_pair (C₀ * (k + 1)) (collatzPairState (k + 1) (Nat.succ_pos k)) - F_inf k)]
      have hm := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ ((4 : ℝ) ^ (k + 1))⁻¹)
      have hf := mul_le_mul_of_nonneg_left (F_pair_le_syrL2Sq (C₀ * (k + 1)) (collatzPairState (k + 1) (Nat.succ_pos k)))
        (by positivity : (0 : ℝ) ≤ ((4 : ℝ) ^ (k + 1))⁻¹)
      linarith
    have hk2 : ∀ n : ℕ, n + 1 ≤ 2 ^ n := fun n => by induction n with | zero => simp | succ n ih => rw [pow_succ]; omega
    have hlin_k : ((4 : ℝ) ^ (k + 1))⁻¹ * syrL2Sq 3 (1 / 2) (C₀ * (k + 1)) ≤ B * ((C₀ : ℝ) + 1) * (1 / 2 : ℝ) ^ k := by
      have hK := hK_lin (C₀ * (k + 1))
      have hle : ((C₀ * (k + 1) : ℕ) : ℝ) + 1 ≤ ((C₀ : ℝ) + 1) * (2 : ℝ) ^ k := by
        have h1 : C₀ * (k + 1) + 1 ≤ (C₀ + 1) * 2 ^ k := by have := hk2 k; nlinarith
        calc ((C₀ * (k + 1) : ℕ) : ℝ) + 1 = ((C₀ * (k + 1) + 1 : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (((C₀ + 1) * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast h1
          _ = ((C₀ : ℝ) + 1) * (2 : ℝ) ^ k := by push_cast; ring
      calc ((4 : ℝ) ^ (k + 1))⁻¹ * syrL2Sq 3 (1 / 2) (C₀ * (k + 1))
          ≤ ((4 : ℝ) ^ (k + 1))⁻¹ * (B * (((C₀ : ℝ) + 1) * (2 : ℝ) ^ k)) :=
            mul_le_mul_of_nonneg_left (hK.trans (mul_le_mul_of_nonneg_left hle hB_nn)) (by positivity)
        _ = (1 / 4 : ℝ) * (B * ((C₀ : ℝ) + 1) * (1 / 2 : ℝ) ^ k) := by
            rw [pow_succ', mul_inv, show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num,
                mul_inv]
            simp only [one_div, inv_pow]
            field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
        _ ≤ B * ((C₀ : ℝ) + 1) * (1 / 2 : ℝ) ^ k := by nlinarith [show 0 ≤ B * ((C₀ : ℝ) + 1) * (1 / 2 : ℝ) ^ k by positivity]
    have hexp_k : Real.exp (2 * thetaTilt * ((k + 1 : ℕ) : ℝ)) * ρ_bad ^ (C₀ * (k + 1)) ≤ (1 / 2 : ℝ) ^ k := by
      have heq : Real.exp (2 * thetaTilt * ((k + 1 : ℕ) : ℝ)) * ρ_bad ^ (C₀ * (k + 1)) =
          (Real.exp (2 * thetaTilt) * ρ_bad ^ C₀) ^ (k + 1) := by
        rw [mul_pow, ← Real.exp_nat_mul, ← pow_mul]; congr 2; ring
      rw [heq]
      exact (pow_le_pow_left₀ (by positivity) hC₀_half (k + 1)).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k))
    have h4k_le : 2 * C₂ * ((4 : ℝ) ^ (k + 1))⁻¹ / ((C₀ * (k + 1) : ℕ) : ℝ) ^ 1 ≤ C₂ * (1 / 2 : ℝ) ^ k := by
      have hge2 : (2 : ℝ) ≤ ((C₀ * (k + 1) : ℕ) : ℝ) := by
        have : 2 ≤ C₀ * (k + 1) := by have : 2 ≤ C₀ := le_max_left _ _; nlinarith
        exact_mod_cast this
      have h4_2 : ((4 : ℝ) ^ (k + 1))⁻¹ ≤ (1 / 2 : ℝ) ^ k := by
        simp only [pow_succ', mul_inv, one_div, inv_pow]
        calc (4 : ℝ)⁻¹ * ((4 : ℝ) ^ k)⁻¹ ≤ 1 * ((2 : ℝ) ^ k)⁻¹ :=
              mul_le_mul (by norm_num) (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) k)) (by positivity) (by norm_num)
          _ = ((2 : ℝ) ^ k)⁻¹ := one_mul _
      rw [pow_one, div_le_iff₀ (by linarith)]
      have : 2 * (C₂ * ((4 : ℝ) ^ (k + 1))⁻¹) ≤ ((C₀ * (k + 1) : ℕ) : ℝ) * (C₂ * (1 / 2 : ℝ) ^ k) :=
        mul_le_mul hge2 (mul_le_mul_of_nonneg_left h4_2 hC₂.le) (by positivity) (by linarith)
      linarith
    have hterm1 : (C₁ / (1 - ρ_bad)) * Real.exp (2 * thetaTilt * ((k + 1 : ℕ) : ℝ)) * ρ_bad ^ (C₀ * (k + 1)) ≤
        (C₁ / (1 - ρ_bad)) * (1 / 2 : ℝ) ^ k := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp_k (div_nonneg hC₁.le (by linarith))
    dsimp only [C_f]; nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]
  obtain ⟨C_f, hCf_pos, hFinf_le⟩ := hFinf_ub
  have hs_Finf : Summable (fun k : ℕ => ((4 : ℝ) ^ (k + 1))⁻¹ * F_inf k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (hFinf_nn k)) hFinf_le
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C_f)
  set E_inf : ℝ := 2 * ∑' k : ℕ, ((4 : ℝ) ^ (k + 1))⁻¹ * F_inf k
  -- Step 4: Super-polynomial convergence `|pairExcess 3 2 (T + 1) - E_inf| ≤ C_E / T^(A + 2)` for ALL `A : ℕ`!
  have hE_rate : ∀ A : ℕ, ∃ C_E : ℝ, 0 ≤ C_E ∧ ∀ T : ℕ, 1 ≤ T →
      |pairExcess 3 2 (T + 1) - E_inf| ≤ C_E / (T : ℝ) ^ (A + 2) := by
    intro A
    obtain ⟨ρ_bad, C₁, C₂, hρ0, hρ1, hC₁, hC₂, hrate⟩ := hFinf_rate (A + 1)
    have hlim_ρ : Filter.Tendsto (fun n : ℕ => ρ_bad ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim_ρ) ((1 / 2 : ℝ) * Real.exp (-(2 * thetaTilt))) (by positivity)
    set C₀ : ℕ := max 2 N₀
    have hC₀_ge2 : 2 ≤ C₀ := le_max_left _ _
    have hC₀_half : Real.exp (2 * thetaTilt) * ρ_bad ^ C₀ ≤ 1 / 2 := by
      have hd := hN₀ C₀ (le_max_right _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hρ0.le _)] at hd
      have := mul_le_mul_of_nonneg_left hd.le (Real.exp_pos (2 * thetaTilt)).le
      rwa [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this
    -- Pick exponential-to-polynomial dominance constants for `ρ_bad^{1/2}` and `(1/2)^{1/(2 C₀)}`!
    set r_a : ℝ := ρ_bad ^ ((1 : ℝ) / 2)
    have hra0 : 0 < r_a := Real.rpow_pos_of_pos hρ0 _
    have hra1 : r_a < 1 := Real.rpow_lt_one hρ0.le hρ1 (by norm_num)
    obtain ⟨C_a, hCa_pos, hCa⟩ := pow_le_const_div_pow hra0 hra1 (A + 2)
    set r_b : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / (2 * (C₀ : ℝ)))
    have hrb0 : 0 < r_b := Real.rpow_pos_of_pos (by norm_num) _
    have hrb1 : r_b < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
    obtain ⟨C_b, hCb_pos, hCb⟩ := pow_le_const_div_pow hrb0 hrb1 (A + 3)
    set C_E : ℝ := max (|pairExcess 3 2 2 - E_inf|)
      (2 * ((C₁ / (1 - ρ_bad)) * C_a + (2 / 3 : ℝ) * C₂ + (8 * B + 8 * C_f) * C_b))
    refine ⟨C_E, le_trans (abs_nonneg _) (le_max_left _ _), fun T hT1 => ?_⟩
    rcases eq_or_lt_of_le hT1 with rfl | hT2
    · simp only [Nat.cast_one, one_pow, div_one]; exact le_max_left _ _
    have hT_ge2 : 2 ≤ T := hT2
    -- Split `pairExcess 3 2 (T + 1) - E_inf = 2 * ∑' k, 4^{-(k+1)} * (F_pair T - F_inf k)` at `K_cut := T / (2 * C₀)`!
    set K_cut : ℕ := T / (2 * C₀)
    have hs_FT : Summable (fun k : ℕ => ((4 : ℝ) ^ (k + 1))⁻¹ * F_pair T (collatzPairState (k + 1) (Nat.succ_pos k))) := by
      have hK_nn : 0 ≤ syrL2Sq 3 (1 / 2) T := (F_pair_nonneg T (collatzPairState 1 le_rfl)).trans (F_pair_le_syrL2Sq T _)
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (F_pair_nonneg T _))
        (fun k => mul_le_mul_of_nonneg_left (F_pair_le_syrL2Sq T _) (by positivity)) ?_
      have hrew : (fun k : ℕ => ((4 : ℝ) ^ (k + 1))⁻¹ * syrL2Sq 3 (1 / 2) T) =
          fun k => ((1 / 4 : ℝ) * syrL2Sq 3 (1 / 2) T) * (1 / 4 : ℝ) ^ k := by
        ext k; simp only [pow_succ', mul_inv, one_div, inv_pow]; ring
      rw [hrew]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hdiff_eq : pairExcess 3 2 (T + 1) - E_inf =
        2 * ∑' k : ℕ, (((4 : ℝ) ^ (k + 1))⁻¹ * F_pair T (collatzPairState (k + 1) (Nat.succ_pos k)) -
          ((4 : ℝ) ^ (k + 1))⁻¹ * F_inf k) := by
      rw [pairExcess_three_two_eq, ← mul_sub, ← hs_FT.tsum_sub hs_Finf]
    have hterm_le : ∀ k : ℕ,
        |((4 : ℝ) ^ (k + 1))⁻¹ * F_pair T (collatzPairState (k + 1) (Nat.succ_pos k)) - ((4 : ℝ) ^ (k + 1))⁻¹ * F_inf k| ≤
        (if k < K_cut then
          (C₁ / (1 - ρ_bad)) * r_a ^ T * (1 / 2 : ℝ) ^ (k + 1) + 2 * C₂ * ((4 : ℝ) ^ (k + 1))⁻¹ / (T : ℝ) ^ (A + 2)
         else
          (B * ((T : ℝ) + 1) + C_f) * (1 / 2 : ℝ) ^ k) := by
      intro k
      by_cases hk : k < K_cut
      · rw [ite_eq_left hk]
        have h1 : |((4 : ℝ) ^ (k + 1))⁻¹ * F_pair T (collatzPairState (k + 1) (Nat.succ_pos k)) - ((4 : ℝ) ^ (k + 1))⁻¹ * F_inf k| =
            ((4 : ℝ) ^ (k + 1))⁻¹ * |F_pair T (collatzPairState (k + 1) (Nat.succ_pos k)) - F_inf k| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        rw [h1]
        have hr := hrate k T hT_ge2
        rw [show A + 1 + 1 = A + 2 by omega] at hr
        have h2Ck : 2 * C₀ * (k + 1) ≤ T := by
          have : k + 1 ≤ K_cut := hk
          calc 2 * C₀ * (k + 1) ≤ 2 * C₀ * K_cut := Nat.mul_le_mul_left _ this
            _ ≤ T := Nat.mul_div_le T (2 * C₀)
        have hsplit_ρ : Real.exp (2 * thetaTilt * ((k + 1 : ℕ) : ℝ)) * ρ_bad ^ T ≤ r_a ^ T * (1 / 2 : ℝ) ^ (k + 1) := by
          have h2Ck' : 2 * (C₀ * (k + 1)) ≤ T := by linarith
          have hrem : T ≤ 2 * (T - C₀ * (k + 1)) := by omega
          have hpow1 : ρ_bad ^ T = ρ_bad ^ (C₀ * (k + 1)) * ρ_bad ^ (T - C₀ * (k + 1)) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          have hexp1 : Real.exp (2 * thetaTilt * ((k + 1 : ℕ) : ℝ)) * ρ_bad ^ (C₀ * (k + 1)) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
            have heq : Real.exp (2 * thetaTilt * ((k + 1 : ℕ) : ℝ)) * ρ_bad ^ (C₀ * (k + 1)) =
                (Real.exp (2 * thetaTilt) * ρ_bad ^ C₀) ^ (k + 1) := by
              rw [mul_pow, ← Real.exp_nat_mul, ← pow_mul]; congr 2; ring
            rw [heq]; exact pow_le_pow_left₀ (by positivity) hC₀_half (k + 1)
          have hpow2 : ρ_bad ^ (T - C₀ * (k + 1)) ≤ r_a ^ T := by
            dsimp only [r_a]
            rw [← Real.rpow_natCast ρ_bad (T - C₀ * (k + 1)), ← Real.rpow_natCast (ρ_bad ^ ((1 : ℝ) / 2)) T,
                ← Real.rpow_mul hρ0.le]
            refine Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le ?_
            have hcast : (T : ℝ) ≤ 2 * ((T - C₀ * (k + 1) : ℕ) : ℝ) := by exact_mod_cast hrem
            linarith
          rw [hpow1, ← mul_assoc, mul_comm (r_a ^ T)]
          exact mul_le_mul hexp1 hpow2 (pow_nonneg hρ0.le _) (by positivity)
        have hterm1 : (C₁ / (1 - ρ_bad)) * Real.exp (2 * thetaTilt * ((k + 1 : ℕ) : ℝ)) * ρ_bad ^ T ≤
            (C₁ / (1 - ρ_bad)) * r_a ^ T * (1 / 2 : ℝ) ^ (k + 1) := by
          have h := mul_le_mul_of_nonneg_left hsplit_ρ (div_nonneg hC₁.le (show 0 ≤ 1 - ρ_bad by linarith))
          linarith
        linarith
      · rw [ite_eq_right hk]
        have hFT : ((4 : ℝ) ^ (k + 1))⁻¹ * F_pair T (collatzPairState (k + 1) (Nat.succ_pos k)) ≤
            B * ((T : ℝ) + 1) * (1 / 2 : ℝ) ^ k := by
          have h42 : ((4 : ℝ) ^ (k + 1))⁻¹ ≤ (1 / 2 : ℝ) ^ k := by
            simp only [pow_succ', mul_inv, one_div, inv_pow]
            calc (4 : ℝ)⁻¹ * ((4 : ℝ) ^ k)⁻¹ ≤ 1 * ((2 : ℝ) ^ k)⁻¹ :=
                  mul_le_mul (by norm_num) (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) k)) (by positivity) (by norm_num)
              _ = ((2 : ℝ) ^ k)⁻¹ := one_mul _
          calc ((4 : ℝ) ^ (k + 1))⁻¹ * F_pair T (collatzPairState (k + 1) (Nat.succ_pos k))
              ≤ (1 / 2 : ℝ) ^ k * (B * ((T : ℝ) + 1)) :=
                mul_le_mul h42 ((F_pair_le_syrL2Sq T _).trans (hK_lin T)) (F_pair_nonneg T _) (by positivity)
            _ = _ := mul_comm _ _
        have hFinf := hFinf_le k
        have hnn1 : 0 ≤ ((4 : ℝ) ^ (k + 1))⁻¹ * F_pair T (collatzPairState (k + 1) (Nat.succ_pos k)) :=
          mul_nonneg (by positivity) (F_pair_nonneg T _)
        have hnn2 : 0 ≤ ((4 : ℝ) ^ (k + 1))⁻¹ * F_inf k := mul_nonneg (by positivity) (hFinf_nn k)
        rw [abs_le]; constructor <;> linarith
    -- Bound the `tsum` of the RHS!
    let fA (k : ℕ) : ℝ := (C₁ / (1 - ρ_bad)) * r_a ^ T * (1 / 2 : ℝ) ^ (k + 1)
    let fB (k : ℕ) : ℝ := 2 * C₂ * ((4 : ℝ) ^ (k + 1))⁻¹ / (T : ℝ) ^ (A + 2)
    let fC (k : ℕ) : ℝ := if K_cut ≤ k then (B * ((T : ℝ) + 1) + C_f) * (1 / 2 : ℝ) ^ k else 0
    have hs_fA : Summable fA := by
      have hrew : fA = fun k => ((C₁ / (1 - ρ_bad)) * r_a ^ T * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ k := by
        ext k; dsimp only [fA]; rw [pow_succ']; ring
      rw [hrew]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hs_fB : Summable fB := by
      have hrew : fB = fun k => (2 * C₂ / (T : ℝ) ^ (A + 2) * (1 / 4 : ℝ)) * (1 / 4 : ℝ) ^ k := by
        ext k; dsimp only [fB]; simp only [pow_succ', mul_inv, one_div, inv_pow]; ring
      rw [hrew]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hs_fC : Summable fC :=
      Summable.of_nonneg_of_le (fun _ => by dsimp only [fC]; split_ifs <;> positivity)
        (fun _ => by dsimp only [fC]; split_ifs <;> [exact le_rfl; positivity])
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    have hpt2 : ∀ k : ℕ,
        |((4 : ℝ) ^ (k + 1))⁻¹ * F_pair T (collatzPairState (k + 1) (Nat.succ_pos k)) - ((4 : ℝ) ^ (k + 1))⁻¹ * F_inf k| ≤
        fA k + fB k + fC k := fun k => by
      have h := hterm_le k
      by_cases hk : k < K_cut
      · rw [ite_eq_left hk] at h
        have hCnn : 0 ≤ fC k := by dsimp only [fC]; split_ifs <;> positivity
        dsimp only [fA, fB]; linarith
      · rw [ite_eq_right hk] at h
        have hAnn : 0 ≤ fA k := by dsimp only [fA]; positivity
        have hBnn : 0 ≤ fB k := by dsimp only [fB]; positivity
        have hCeq : fC k = (B * ((T : ℝ) + 1) + C_f) * (1 / 2 : ℝ) ^ k := by dsimp only [fC]; rw [ite_eq_left (by omega)]
        linarith
    have hsum_fA : ∑' k : ℕ, fA k = (C₁ / (1 - ρ_bad)) * r_a ^ T := by
      have hrew : fA = fun k => ((C₁ / (1 - ρ_bad)) * r_a ^ T * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ k := by
        ext k; dsimp only [fA]; rw [pow_succ']; ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    have hsum_fB : ∑' k : ℕ, fB k = (2 / 3 : ℝ) * C₂ / (T : ℝ) ^ (A + 2) := by
      have hrew : fB = fun k => (2 * C₂ / (T : ℝ) ^ (A + 2) * (1 / 4 : ℝ)) * (1 / 4 : ℝ) ^ k := by
        ext k; dsimp only [fB]; simp only [pow_succ', mul_inv, one_div, inv_pow]; ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    have hsum_fC : ∑' k : ℕ, fC k ≤ (8 * B + 8 * C_f) * C_b / (T : ℝ) ^ (A + 2) := by
      have hshift : ∑' k : ℕ, fC k = 2 * (B * ((T : ℝ) + 1) + C_f) * (1 / 2 : ℝ) ^ K_cut := by
        let e : ℕ ⊕ Fin K_cut ≃ ℕ :=
          { toFun := fun s => match s with | Sum.inl j => K_cut + j | Sum.inr i => i.val
            invFun := fun k => if h : K_cut ≤ k then Sum.inl (k - K_cut) else Sum.inr ⟨k, by omega⟩
            left_inv := fun s => by cases s with | inl j => simp | inr i => simp [Nat.not_le.mpr i.isLt]
            right_inv := fun k => by by_cases h : K_cut ≤ k <;> simp [h] }
        have hse := (e.summable_iff (f := fC)).mpr hs_fC
        rw [← e.tsum_eq]
        change (∑' c : ℕ ⊕ Fin K_cut, (fC ∘ e) c) = _
        rw [(hse.comp_injective Sum.inl_injective).tsum_sum (hse.comp_injective Sum.inr_injective)]
        have h0 : ∑' i : Fin K_cut, fC i.val = 0 := tsum_zero_of fun i => by dsimp only [fC]; exact ite_eq_right (Nat.not_le.mpr i.isLt)
        change (∑' j : ℕ, fC (K_cut + j)) + (∑' i : Fin K_cut, fC i.val) = _
        rw [h0, add_zero]
        have hrew : (fun j : ℕ => fC (K_cut + j)) = fun j => ((B * ((T : ℝ) + 1) + C_f) * (1 / 2 : ℝ) ^ K_cut) * (1 / 2 : ℝ) ^ j := by
          ext j; dsimp only [fC]; rw [ite_eq_left (Nat.le_add_right K_cut j), pow_add]; ring
        rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
      rw [hshift]
      have hhalf_K : (1 / 2 : ℝ) ^ K_cut ≤ 2 * r_b ^ T := by
        have h1 : T ≤ 2 * C₀ * (K_cut + 1) := by
          have hdiv : T < K_cut * (2 * C₀) + 2 * C₀ := Nat.lt_div_mul_add (a := T) (b := 2 * C₀) (by omega : 0 < 2 * C₀)
          nlinarith
        have h1R : (T : ℝ) / (2 * (C₀ : ℝ)) ≤ (K_cut : ℝ) + 1 := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (C₀ : ℝ))]
          have : (T : ℝ) ≤ 2 * (C₀ : ℝ) * ((K_cut : ℝ) + 1) := by exact_mod_cast h1
          linarith
        have hpow : (1 / 2 : ℝ) ^ (K_cut + 1) ≤ r_b ^ T := by
          dsimp only [r_b]
          rw [← Real.rpow_natCast (1 / 2 : ℝ) (K_cut + 1), ← Real.rpow_natCast ((1 / 2 : ℝ) ^ _) T,
              ← Real.rpow_mul (by norm_num)]
          refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
          push_cast; linarith [show (1 : ℝ) / (2 * (C₀ : ℝ)) * (T : ℝ) = (T : ℝ) / (2 * (C₀ : ℝ)) by ring]
        rw [pow_succ] at hpow; linarith
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
      have hlin_T : B * ((T : ℝ) + 1) + C_f ≤ (2 * B + 2 * C_f) * (T : ℝ) := by
        have hT1' : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
        nlinarith
      calc 2 * (B * ((T : ℝ) + 1) + C_f) * (1 / 2 : ℝ) ^ K_cut
          ≤ 2 * ((2 * B + 2 * C_f) * (T : ℝ)) * (2 * r_b ^ T) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlin_T (by norm_num)) hhalf_K (by positivity) (by positivity)
        _ = (8 * B + 8 * C_f) * (T : ℝ) * r_b ^ T := by ring
        _ ≤ (8 * B + 8 * C_f) * (T : ℝ) * (C_b / (T : ℝ) ^ (A + 3)) :=
            mul_le_mul_of_nonneg_left (hCb T hT1) (by positivity)
        _ = (8 * B + 8 * C_f) * C_b / (T : ℝ) ^ (A + 2) := by rw [pow_succ]; field_simp [hT_pos.ne']
    have hnorm_sum := norm_tsum_le_tsum_norm (hs_FT.sub hs_Finf).norm
    rw [Real.norm_eq_abs] at hnorm_sum
    have hsum_le := hnorm_sum.trans
      (Summable.tsum_le_tsum (fun k => by simpa only [Real.norm_eq_abs] using hpt2 k)
        (hs_FT.sub hs_Finf).norm ((hs_fA.add hs_fB).add hs_fC))
    rw [Summable.tsum_add (hs_fA.add hs_fB) hs_fC, Summable.tsum_add hs_fA hs_fB, hsum_fA, hsum_fB] at hsum_le
    have hA_le : (C₁ / (1 - ρ_bad)) * r_a ^ T ≤ (C₁ / (1 - ρ_bad)) * C_a / (T : ℝ) ^ (A + 2) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hCa T hT1) (div_nonneg hC₁.le (by linarith))
    have htotal : |pairExcess 3 2 (T + 1) - E_inf| ≤
        (2 * ((C₁ / (1 - ρ_bad)) * C_a + (2 / 3 : ℝ) * C₂ + (8 * B + 8 * C_f) * C_b)) / (T : ℝ) ^ (A + 2) := by
      rw [hdiff_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 : (C₁ / (1 - ρ_bad)) * C_a / (T : ℝ) ^ (A + 2) + (2 / 3 : ℝ) * C₂ / (T : ℝ) ^ (A + 2) +
          (8 * B + 8 * C_f) * C_b / (T : ℝ) ^ (A + 2) =
          ((C₁ / (1 - ρ_bad)) * C_a + (2 / 3 : ℝ) * C₂ + (8 * B + 8 * C_f) * C_b) / (T : ℝ) ^ (A + 2) := by ring
      have h2 : 2 * (((C₁ / (1 - ρ_bad)) * C_a + (2 / 3 : ℝ) * C₂ + (8 * B + 8 * C_f) * C_b) / (T : ℝ) ^ (A + 2)) =
          (2 * ((C₁ / (1 - ρ_bad)) * C_a + (2 / 3 : ℝ) * C₂ + (8 * B + 8 * C_f) * C_b)) / (T : ℝ) ^ (A + 2) := by ring
      linarith
    exact htotal.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  -- Step 5: Deduce `Filter.Tendsto (pairExcess 3 2) atTop (nhds E_inf)` AND `0 < E_inf`!
  have hE_tend : Filter.Tendsto (pairExcess 3 2) Filter.atTop (nhds E_inf) := by
    obtain ⟨C_E, hCE_nn, hCE⟩ := hE_rate 0
    have hlim : Filter.Tendsto (fun m : ℕ => C_E / ((m - 1 : ℕ) : ℝ) ^ 2) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => C_E / (n : ℝ) ^ 2) Filter.atTop (nhds 0) := by
        simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
          ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : 2 ≠ 0))).comp tendsto_natCast_atTop_atTop).const_mul C_E
      exact h1.comp (Filter.tendsto_sub_atTop_nat 1)
    rw [Metric.tendsto_atTop] at hlim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    refine ⟨max 2 N, fun m hm => ?_⟩
    obtain ⟨T, rfl⟩ : ∃ T, m = T + 1 := ⟨m - 1, by omega⟩
    have hT1 : 1 ≤ T := by omega
    have h1 := hCE T hT1
    have h2 := hN (T + 1) ((le_max_right 2 N).trans hm)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), Nat.add_sub_cancel] at h2
    rw [Real.dist_eq]; exact h1.trans_lt h2
  have hE_pos : 0 < E_inf := by
    obtain ⟨c_fl, hc_pos, hfl⟩ := pairExcess_three_two_pos_floor
    have hge : c_fl ≤ E_inf := ge_of_tendsto (hE_tend.comp (Filter.tendsto_add_atTop_nat 1))
      (Filter.eventually_atTop.mpr ⟨1, hfl⟩)
    linarith
  -- Step 6: Define `C_inf := 1 + ∑' j : ℕ, (pairExcess 3 2 (j + 1) - E_inf)` and prove `K_m = E_inf * m + C_inf + O_A(m^{-A})`!
  let d (j : ℕ) : ℝ := pairExcess 3 2 (j + 1) - E_inf
  have hs_d : Summable d := by
    obtain ⟨C_E, hCE_nn, hCE⟩ := hE_rate 0
    have hs_inv2 : Summable (fun j : ℕ => if j = 0 then |d 0| else C_E * ((j : ℝ) ^ 2)⁻¹) := by
      have hs1 : Summable (fun j : ℕ => C_E * ((j : ℝ) ^ 2)⁻¹) :=
        (Real.summable_nat_pow_inv.mpr (by norm_num : (1 : ℕ) < 2)).mul_left C_E
      have hs0 : Summable (fun j : ℕ => if j = 0 then |d 0| else 0) :=
        summable_of_ne_finset_zero (s := {0}) (fun j hj => ite_eq_right (by simpa using hj))
      refine Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity) (fun j => ?_) (hs0.add hs1)
      split_ifs <;> [linarith [show 0 ≤ C_E * ((j : ℝ) ^ 2)⁻¹ by positivity]; linarith]
    refine (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_) hs_inv2).of_abs
    by_cases hj0 : j = 0
    · rw [ite_eq_left hj0, hj0]
    · rw [ite_eq_right hj0]; simpa only [div_eq_mul_inv] using hCE j (by omega)
  set C_inf : ℝ := 1 + ∑' j : ℕ, d j
  have hK_sum : ∀ m : ℕ, syrL2Sq 3 (1 / 2) m = E_inf * (m : ℝ) + 1 + ∑ j ∈ Finset.range m, d j := by
    intro m
    induction m with
    | zero => rw [syrL2Sq_three_half_zero]; simp
    | succ m ih =>
      rw [syrL2Sq_three_half_succ, ih, Finset.sum_range_succ]
      dsimp only [d]; push_cast; ring
  have hK_asymp : ∀ A : ℕ, ∃ C_A : ℝ, 0 ≤ C_A ∧ ∀ m : ℕ, 1 ≤ m →
      |syrL2Sq 3 (1 / 2) m - (E_inf * (m : ℝ) + C_inf)| ≤ C_A / (m : ℝ) ^ A := by
    intro A
    obtain ⟨C_E, hCE_nn, hCE⟩ := hE_rate A
    refine ⟨3 * C_E, by positivity, fun m hm => ?_⟩
    have hrem : syrL2Sq 3 (1 / 2) m - (E_inf * (m : ℝ) + C_inf) = - ∑' j : ℕ, d (j + m) := by
      have hsplit : ∑' j : ℕ, d j = (∑ j ∈ Finset.range m, d j) + ∑' j : ℕ, d (j + m) :=
        (hs_d.sum_add_tsum_nat_add m).symm
      rw [hK_sum m]; dsimp only [C_inf]; linarith
    rw [hrem, abs_neg]
    have hs_shift : Summable (fun j : ℕ => d (j + m)) := (summable_nat_add_iff m).mpr hs_d
    have htail_bd : ∀ N : ℕ, ∑ j ∈ Finset.range N, |d (j + m)| ≤ 3 * C_E / (m : ℝ) ^ A := by
      intro N
      cases N with
      | zero => simp; positivity
      | succ N =>
        rw [Finset.sum_range_succ']
        have h0 : |d (0 + m)| ≤ C_E / (m : ℝ) ^ A := by
          rw [zero_add]
          have h1 := hCE m hm
          have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm)
          have hpow : (m : ℝ) ^ A ≤ (m : ℝ) ^ (A + 2) := by rw [pow_add]; nlinarith [pow_pos (by exact_mod_cast (by omega : 0 < m) : (0 : ℝ) < (m : ℝ)) A]
          exact h1.trans (div_le_div_of_nonneg_left hCE_nn (by positivity) hpow)
        have hrest : ∑ j ∈ Finset.range N, |d (j + 1 + m)| ≤ 2 * C_E / (m : ℝ) ^ A := by
          have hbij : ∑ j ∈ Finset.range N, |d (j + 1 + m)| = ∑ t ∈ Finset.Ico (m + 1) (m + 1 + N), |d t| :=
            Finset.sum_bij (fun j _ => j + 1 + m) (fun j hj => Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
              (fun _ _ _ _ h => by omega)
              (fun t ht => ⟨t - (m + 1), Finset.mem_range.mpr (by have := Finset.mem_Ico.mp ht; omega), by have := Finset.mem_Ico.mp ht; omega⟩)
              (fun _ _ => rfl)
          rw [hbij]
          calc ∑ t ∈ Finset.Ico (m + 1) (m + 1 + N), |d t|
              ≤ ∑ t ∈ Finset.Ico (m + 1) (m + 1 + N), C_E * ((t : ℝ) ^ (A + 2))⁻¹ :=
                Finset.sum_le_sum fun t ht => by
                  simpa only [div_eq_mul_inv] using hCE t (by have := Finset.mem_Ico.mp ht; omega)
            _ = C_E * ∑ t ∈ Finset.Ico (m + 1) (m + 1 + N), ((t : ℝ) ^ (A + 2))⁻¹ := (Finset.mul_sum _ _ _).symm
            _ ≤ C_E * (2 / ((m + 1 : ℕ) : ℝ) ^ (A + 1)) :=
                mul_le_mul_of_nonneg_left (sum_Ico_inv_pow_add_two_le A (by omega) (by omega)) hCE_nn
            _ = 2 * C_E / ((m + 1 : ℕ) : ℝ) ^ (A + 1) := by ring
            _ ≤ 2 * C_E / (m : ℝ) ^ A := by
                have hpow : (m : ℝ) ^ A ≤ ((m + 1 : ℕ) : ℝ) ^ (A + 1) := by
                  have h1 : (m : ℝ) ^ A ≤ ((m + 1 : ℕ) : ℝ) ^ A :=
                    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ m) A
                  have h2 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
                  rw [pow_succ]; nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)) A]
                exact div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * C_E) (by positivity) hpow
        have hadd3 : C_E / (m : ℝ) ^ A + 2 * C_E / (m : ℝ) ^ A = 3 * C_E / (m : ℝ) ^ A := by ring
        linarith
    have hnorm := norm_tsum_le_tsum_norm hs_shift.norm
    rw [Real.norm_eq_abs] at hnorm
    have hts_le : ∑' j : ℕ, |d (j + m)| ≤ 3 * C_E / (m : ℝ) ^ A :=
      hs_shift.abs.tsum_le_of_sum_range_le htail_bd
    exact hnorm.trans (by simpa only [Real.norm_eq_abs] using hts_le)
  have hK_div_tend : Filter.Tendsto (fun m : ℕ => syrL2Sq 3 (1 / 2) m / (m : ℝ)) Filter.atTop (nhds E_inf) := by
    obtain ⟨C_0, hC0_nn, hC0⟩ := hK_asymp 0
    have hlim : Filter.Tendsto (fun m : ℕ => (|C_inf| + C_0) / (m : ℝ)) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (|C_inf| + C_0)
    rw [Metric.tendsto_atTop] at hlim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    refine ⟨max 1 N, fun m hm => ?_⟩
    have hm1 : 1 ≤ m := (le_max_left 1 N).trans hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h1 := hC0 m hm1
    rw [pow_zero, div_one] at h1
    have hdist : |syrL2Sq 3 (1 / 2) m / (m : ℝ) - E_inf| ≤ (|C_inf| + C_0) / (m : ℝ) := by
      have hrew : syrL2Sq 3 (1 / 2) m / (m : ℝ) - E_inf =
          ((syrL2Sq 3 (1 / 2) m - (E_inf * (m : ℝ) + C_inf)) + C_inf) / (m : ℝ) := by
        field_simp [hm_pos.ne']; ring
      rw [hrew, abs_div, abs_of_pos hm_pos]
      exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) hm_pos.le
    have h2 := hN m ((le_max_right 1 N).trans hm)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    rw [Real.dist_eq]; exact hdist.trans_lt h2
  exact ⟨E_inf, C_inf, hE_pos, hK_asymp, hE_tend, hK_div_tend⟩

/-- **Pillar 3C (`corollary_unconditional_residue_lower_bound` — Discharging Wave 256A with ZERO hypotheses!):**
    Unconditional `(4/9 - ε) * E_∞` finite-level and `ENNReal` `liminf` residue floor as `s ↓ 2⁺`! -/
theorem corollary_unconditional_residue_lower_bound :
    ∃ E_inf : ℝ, 0 < E_inf ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s : ℝ, 2 < s → s < 2 + δ₀ →
        ∃ m : ℕ, (4 / 9 - ε) * E_inf ≤ (s - 2) * syrL2Sq 3 (1 / 2 / (s / 2)) m) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s : ℝ, 2 < s → s < 2 + δ₀ →
        ∃ m : ℕ, (4 / 9 - ε) * E_inf ≤ (s - 2) * syrL2Sq 3 (1 / s) m) ∧
      ENNReal.ofReal ((4 / 9) * E_inf) ≤
        Filter.liminf
          (fun s : ℝ => ENNReal.ofReal (s - 2) * ⨆ m : ℕ, ENNReal.ofReal (syrL2Sq 3 (1 / s) m))
          (nhdsWithin 2 (Set.Ioi 2)) := by
  obtain ⟨E_inf, _, hE_pos, _, hE_tend, _⟩ := theorem_unconditional_Km_linear_asymptotic
  have h1 := corollary_convergent_excess_residue_lower_bound hE_pos hE_tend
  have hliminf : ENNReal.ofReal ((4 / 9) * E_inf) ≤
      Filter.liminf
        (fun s : ℝ => ENNReal.ofReal (s - 2) * ⨆ m : ℕ, ENNReal.ofReal (syrL2Sq 3 (1 / s) m))
        (nhdsWithin 2 (Set.Ioi 2)) := by
    have hstep : ∀ η : ℝ, 0 < η → η < 1 →
        ENNReal.ofReal ((4 / 9) * ((1 - η) * E_inf)) ≤
          Filter.liminf
            (fun s : ℝ => ENNReal.ofReal (s - 2) * ⨆ m : ℕ, ENNReal.ofReal (syrL2Sq 3 (1 / s) m))
            (nhdsWithin 2 (Set.Ioi 2)) := by
      intro η hη0 hη1
      have hE₀_pos : 0 < (1 - η) * E_inf := mul_pos (by linarith) hE_pos
      have hev := hE_tend.eventually (Ioi_mem_nhds (show (1 - η) * E_inf < E_inf by nlinarith))
      rw [Filter.eventually_atTop] at hev
      obtain ⟨M₀, hM₀⟩ := hev
      exact (corollary_residue_liminf_lower_bound (M₀ := M₀) hE₀_pos (fun j hj => (hM₀ (j + 1) (by omega)).le)).1
    have htend : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((4 / 9) * ((1 - (1 / ((n : ℝ) + 2))) * E_inf)))
        Filter.atTop (nhds (ENNReal.ofReal ((4 / 9) * E_inf))) := by
      have hreal : Filter.Tendsto (fun n : ℕ => (4 / 9 : ℝ) * ((1 - 1 / ((n : ℝ) + 2)) * E_inf))
          Filter.atTop (nhds ((4 / 9 : ℝ) * E_inf)) := by
        have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
          simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop).atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
        simpa only [sub_zero, one_mul] using
          (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const E_inf).const_mul (4 / 9 : ℝ)
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    exact le_of_tendsto htend (Filter.Eventually.of_forall fun n =>
      hstep (1 / ((n : ℝ) + 2)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]))
  refine ⟨E_inf, hE_pos, fun ε hε => ?_, h1, hliminf⟩
  obtain ⟨δ₀, hδ₀, hδ⟩ := h1 ε hε
  refine ⟨δ₀, hδ₀, fun s hs2 hsδ => ?_⟩
  obtain ⟨m, hm⟩ := hδ s hs2 hsδ
  refine ⟨m, ?_⟩
  rwa [show (1 / 2 : ℝ) / (s / 2) = 1 / s by field_simp [show s ≠ 0 by linarith]]

end Section5BootstrapAndUnconditionalLinearL2

/-! ============================================================================================
## SECTION 6: HISTORIC ZERO-HYPOTHESIS DISCHARGES DIRECTLY ON FROZEN `Collatz.Statement`
## (Discharging Wave 257A & Wave 258A with ZERO Tao, ZERO Blackwell, ZERO External Hypotheses!)
============================================================================================ -/

section Section6ZeroHypothesisDischargesOnCollatzStatement

/-- **Pillar 4A (`theorem_unconditional_syracuse_weakL2` — ZERO-HYPOTHESIS Discharge of Wave 257A!):**
    There exists `C > 0` such that the Syracuse limiting tail `syrLimitTail`, every finite-level tail
    `syrTail m`, and every finite-level Doob maximal tail `syrDoobMaxTail m` satisfy the uniform
    quantitative weak-`L^2` bound `t^2 * syrLimitTail t ≤ C` and `t^2 * syrTail m t ≤ t^2 * syrDoobMaxTail m t ≤ 4 * C`
    for ALL `m : ℕ` and ALL `t > 0` — with **ZERO** hypotheses! -/
theorem theorem_unconditional_syracuse_weakL2 :
    ∃ C : ℝ, 0 < C ∧
      (∀ t : ℝ, 0 < t → t ^ 2 * syrLimitTail t ≤ C) ∧
      (∀ (m : ℕ) (t : ℝ), 0 < t →
        t ^ 2 * syrTail m t ≤ t ^ 2 * syrDoobMaxTail m t ∧
        t ^ 2 * syrDoobMaxTail m t ≤ 4 * C) := by
  obtain ⟨E_sup, hE_nn, hE_sup, _⟩ := theorem_unconditional_pairExcess_bddAbove
  have h := corollary_syracuse_uniform_weakL2_of_bounded_Em hE_nn hE_sup
  refine ⟨303 * E_sup + 1, by positivity, fun t ht => ?_, fun m t ht => ?_⟩
  · linarith [(h.2.1 t ht).2]
  · refine ⟨(h.2.2 m t ht).1, ?_⟩
    linarith [(h.2.2 m t ht).2.2]

/-- **Pillar 4B (`theorem_unconditional_stopped_density_quantitative_weakL2` — ZERO-HYPOTHESIS Discharge of Wave 258A!):**
    There exists `C_stop > 0` such that for EVERY `L > 1`, EVERY `N ≥ 1`, and EVERY nonempty
    `E : Finset (ZMod (3^N))` (with `δ = |E| / 3^N > 0`),
    `3^{-N} ∑_{y ∈ E} H_stopped L N y ≤ C_stop * δ^{1/2} * (Real.log (20 / δ))^{3/2}` — with **ZERO** hypotheses! -/
theorem theorem_unconditional_stopped_density_quantitative_weakL2 :
    ∃ C_stop : ℝ, 0 < C_stop ∧
      ∀ (L : ℝ), 1 < L → ∀ (N : ℕ), 1 ≤ N →
        ∀ (E : Finset (ZMod (3 ^ N))), E.Nonempty →
          let δ : ℝ := (E.card : ℝ) / (3 : ℝ) ^ N
          ((3 : ℝ) ^ N)⁻¹ * ∑ y ∈ E, Syracuse3Adic.H_stopped L N y ≤
            C_stop * δ ^ (1 / 2 : ℝ) * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) := by
  obtain ⟨E_sup, hE_nn, hE_sup, _⟩ := theorem_unconditional_pairExcess_bddAbove
  exact theorem_stopped_density_quantitative_weakL2 hE_nn hE_sup

/-- **Pillar 4C (`theorem_unconditional_power_saving_natural_density_n_eps` — HISTORIC ZERO-HYPOTHESIS
    Power-Saving Natural Density Bound Directly on Frozen `Collatz.iter`!):**
    For EVERY `ε > 0`, there exist `α > 0` and `C > 0` such that for ALL `X ≥ 2`:
    `#{n ∈ [1, X] : ∀ t, (n : ℝ)^ε < Collatz.iter t n} / X ≤ C * X^(-α)` — with **ZERO** hypotheses! -/
theorem theorem_unconditional_power_saving_natural_density_n_eps :
    ∀ ε : ℝ, 0 < ε →
      ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
        ∀ X : ℕ, 2 ≤ X →
          (((Finset.Icc 1 X).filter (fun n : ℕ => ∀ t : ℕ, (n : ℝ) ^ ε < (Collatz.iter t n : ℝ))).card : ℝ) /
            (X : ℝ) ≤ C * (X : ℝ) ^ (-α) := by
  obtain ⟨E_sup, hE_nn, hE_sup, _⟩ := theorem_unconditional_pairExcess_bddAbove
  exact theorem_power_saving_natural_density_n_eps hE_nn hE_sup

/-- **Pillar 4D (`theorem_unconditional_subpower_natural_density_one` — HISTORIC ZERO-HYPOTHESIS
    Sub-Power Natural Density `1` Theorem Directly on Frozen `Collatz.iter`!):**
    For EVERY `β > betaStar` (`≈ 0.74880`), the natural density of positive integers `n` whose
    Collatz orbit drops below `exp((log n)^β)` equals **`1`** — with **ZERO** hypotheses! -/
theorem theorem_unconditional_subpower_natural_density_one :
    ∀ β : ℝ, betaStar < β →
      Filter.Tendsto
        (fun X : ℕ =>
          (((Finset.Icc 1 X).filter
            (fun n => ∃ t : ℕ, (Collatz.iter t n : ℝ) ≤ Real.exp ((Real.log (n : ℝ)) ^ β))).card : ℝ) /
            (X : ℝ))
        Filter.atTop (nhds 1) := by
  obtain ⟨E_sup, hE_nn, hE_sup, _⟩ := theorem_unconditional_pairExcess_bddAbove
  exact theorem_subpower_natural_density_one hE_nn hE_sup

end Section6ZeroHypothesisDischargesOnCollatzStatement

end Collatz.Wave259.UnconditionalLinearL2AndSubPowerNatDensity
