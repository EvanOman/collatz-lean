import Collatz.Statement
import Collatz.Wave242.DualDoobStoppedDensity
import Collatz.Wave242.NaturalDensityCliffCollapse
import Collatz.Wave243.ElementaryL2MomentBound
import Collatz.Wave257.GoldieRenewalWeakL2AndCarryMarkov

/-!
# Wave 258 — Exact `R_m = 3 E_m = 6 R_{syr}`, Supercritical `L^q` & Multifractal Goldie Constant Bridge,
# Exponential `occCount` Tail & Quantitative Weak-`L^2` Stopped Density, Unconditional Power-Saving `n^ε`
# & Sub-Power Natural Density 1 (`β > β_*`) on Frozen `Collatz.Statement`, and Algebraic Gems

This standalone module (`Collatz.Wave258.SubPowerNatDensityAndExactGoldieConstant`) proves four
100% unconditional, pure-algebraic / pure-analytic theorem pillars (zero Tao external hypotheses,
zero Blackwell Renewal Theorem black boxes, zero floating-point grid bins, zero numerical hacks,
standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` only).
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 800000

namespace Collatz.Wave258.SubPowerNatDensityAndExactGoldieConstant

open scoped BigOperators
open Classical
open Filter MeasureTheory
open Collatz.Theory
open Collatz.Wave246.QAdicSyracuseESC
open Collatz.Wave247.UltrametricSyracuseDimension
open Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier
open Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay
open Collatz.Wave255.ElementaryV2GapAndAllPNonLpBoundary
open Collatz.Wave256.DivergentCantorConcentrationAndTSFCConcavity
open Collatz.Wave257.GoldieRenewalWeakL2AndCarryMarkov

/-! ============================================================================================
## PILLAR 1: Exact `R_m = 3 E_m = 6 R_{syr}` Identity, Elementary Supercritical `L^q` Bound,
## & Multifractal Truncation / Exact Goldie Constant Bridge (Wave 257B Thms 2A–2B & 3A)
============================================================================================ -/

section Pillar1ExactGoldieAndRm

private lemma half_pos_w258 : (0 : ℝ) < 1 / 2 := by norm_num
private lemma half_lt_one_w258 : (1 : ℝ) / 2 < 1 := by norm_num

/-- Exact multiplicative order `ordTwo 3 = 2`. -/
lemma ordTwo_three : ordTwo 3 = 2 := by
  unfold ordTwo
  have h1 : (2 : ZMod 3) ^ 2 = 1 := by decide
  have hne : (2 : ZMod 3) ^ 1 ≠ 1 := by decide
  have hdvd : orderOf (2 : ZMod 3) ∣ 2 := orderOf_dvd_of_pow_eq_one h1
  have hpos : 0 < orderOf (2 : ZMod 3) := ordTwo_pos (by decide : Odd 3)
  have hne1 : orderOf (2 : ZMod 3) ≠ 1 := by
    intro h
    have := pow_orderOf_eq_one (2 : ZMod 3)
    rw [h] at this
    exact hne this
  have hle : orderOf (2 : ZMod 3) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Finite-level Syracuse resolvent increment
`R_{syr, m} = ∑'_{k ≥ 0} 4^{-(k+1)} F_m(4^{k+1}, (4^{k+1} - 1) / 3)`. -/
noncomputable def syrResolventInc (m : ℕ) : ℝ :=
  ∑' k : ℕ,
    ((1 / 4 : ℝ) ^ (k + 1)) *
      syrPairCorr 3 (1 / 2) m ((4 : ZMod (3 ^ m)) ^ (k + 1)) (tShift 3 (k + 1) : ZMod (3 ^ m))

/-- Finite-level 3-atom Syracuse renewal excess
`R_{m+1} = 3 * 3^{-(m+1)} ∑_{y ≡ 2 (mod 3)} h_{m+1}(4 y) * h_m((2 y - 1) / 3)`. -/
noncomputable def syrThreeAtomExcess (m : ℕ) : ℝ :=
  (3 : ℝ) * ((3 : ℝ) ^ (m + 1))⁻¹ *
    ∑ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ (m + 1)) => y.val % 3 = 2),
      syrDensity 3 (1 / 2) (m + 1) (4 * y) *
        syrDensity 3 (1 / 2) m (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ m))

private lemma two_mul_invTwo_three_pow (k : ℕ) :
    (2 : ZMod (3 ^ k)) * invTwo (3 ^ k) = 1 := by
  have hodd : Odd (3 ^ k) := (by decide : Odd 3).pow
  exact two_mul_invTwo hodd

private lemma syrStepMap_one_val_mod_three (m : ℕ) (z : ZMod (3 ^ m)) :
    (syrStepMap 3 m ⟨1, by decide⟩ z).val % 3 = 2 := by
  set y := syrStepMap 3 m ⟨1, by decide⟩ z
  have h2y : (2 : ZMod (3 ^ (m + 1))) * y = 1 + 3 * (z.val : ZMod (3 ^ (m + 1))) := by
    dsimp only [y, syrStepMap]
    simp only [PNat.mk_coe, pow_one, ← mul_assoc, two_mul_invTwo_three_pow, one_mul, Nat.cast_ofNat]
  have hcast : ((2 * y.val : ℕ) : ZMod (3 ^ (m + 1))) = ((1 + 3 * z.val : ℕ) : ZMod (3 ^ (m + 1))) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact h2y
  have hmod_pow : (2 * y.val) % (3 ^ (m + 1)) = (1 + 3 * z.val) % (3 ^ (m + 1)) := by
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast, ZMod.val_natCast] at hval
  have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
  have hmod3 : (2 * y.val) % 3 = (1 + 3 * z.val) % 3 := by
    rw [← Nat.mod_mod_of_dvd (2 * y.val) h3dvd, hmod_pow, Nat.mod_mod_of_dvd (1 + 3 * z.val) h3dvd]
  omega

private lemma syrStepMap_one_preimage_eq (m : ℕ) (z : ZMod (3 ^ m)) :
    (((2 * (syrStepMap 3 m ⟨1, by decide⟩ z).val - 1) / 3 : ℕ) : ZMod (3 ^ m)) = z := by
  set y := syrStepMap 3 m ⟨1, by decide⟩ z
  have h2y : (2 : ZMod (3 ^ (m + 1))) * y = 1 + 3 * (z.val : ZMod (3 ^ (m + 1))) := by
    dsimp only [y, syrStepMap]
    simp only [PNat.mk_coe, pow_one, ← mul_assoc, two_mul_invTwo_three_pow, one_mul, Nat.cast_ofNat]
  have hcast : ((2 * y.val : ℕ) : ZMod (3 ^ (m + 1))) = ((1 + 3 * z.val : ℕ) : ZMod (3 ^ (m + 1))) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact h2y
  have hmod_pow : (2 * y.val) % (3 ^ (m + 1)) = (1 + 3 * z.val) % (3 ^ (m + 1)) := by
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast, ZMod.val_natCast] at hval
  have hlt_rhs : 1 + 3 * z.val < 3 ^ (m + 1) := by
    have hz : z.val < 3 ^ m := ZMod.val_lt z
    rw [pow_succ']; omega
  have hmod_eq : (2 * y.val) % (3 ^ (m + 1)) = 1 + 3 * z.val := by
    rw [hmod_pow, Nat.mod_eq_of_lt hlt_rhs]
  have hy_mod3 : y.val % 3 = 2 := syrStepMap_one_val_mod_three m z
  have hy_pos : 1 ≤ 2 * y.val := by omega
  have hdiv3 : 3 * ((2 * y.val - 1) / 3) = 2 * y.val - 1 := by omega
  have hlt_2y : 2 * y.val < 2 * 3 ^ (m + 1) := by
    have hy : y.val < 3 ^ (m + 1) := ZMod.val_lt y
    omega
  have hcases : 2 * y.val = 1 + 3 * z.val ∨ 2 * y.val = 3 ^ (m + 1) + (1 + 3 * z.val) := by
    have hq := Nat.div_add_mod (2 * y.val) (3 ^ (m + 1))
    rw [hmod_eq] at hq
    have hdiv_lt : 2 * y.val / 3 ^ (m + 1) < 2 := Nat.div_lt_of_lt_mul (by linarith)
    by_cases h0 : 2 * y.val / 3 ^ (m + 1) = 0
    · rw [h0, mul_zero, zero_add] at hq; exact Or.inl hq.symm
    · have hone : 2 * y.val / 3 ^ (m + 1) = 1 :=
        le_antisymm (Nat.lt_succ_iff.mp hdiv_lt) (Nat.pos_of_ne_zero h0)
      rw [hone, mul_one] at hq; exact Or.inr hq.symm
  rcases hcases with h | h
  · have hq : (2 * y.val - 1) / 3 = z.val := by omega
    rw [hq, ZMod.natCast_zmod_val]
  · have h3m : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ']
    have hq : (2 * y.val - 1) / 3 = 3 ^ m + z.val := by omega
    rw [hq, Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]

private lemma syrStepMap_one_surj_mod_three (m : ℕ) (y : ZMod (3 ^ (m + 1))) (hy : y.val % 3 = 2) :
    syrStepMap 3 m ⟨1, by decide⟩ (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ m)) = y := by
  set z : ZMod (3 ^ m) := (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ m))
  have h2y : (2 : ZMod (3 ^ (m + 1))) * syrStepMap 3 m ⟨1, by decide⟩ z =
      (2 : ZMod (3 ^ (m + 1))) * y := by
    dsimp only [syrStepMap]
    simp only [PNat.mk_coe, pow_one, ← mul_assoc, two_mul_invTwo_three_pow, one_mul]
    have hz_val : z.val = ((2 * y.val - 1) / 3) % (3 ^ m) :=
      ZMod.val_natCast (n := 3 ^ m) ((2 * y.val - 1) / 3)
    have hmul3 : (3 : ZMod (3 ^ (m + 1))) * (z.val : ZMod (3 ^ (m + 1))) =
        (3 : ZMod (3 ^ (m + 1))) * (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ (m + 1))) := by
      rw [hz_val]
      have hdiv := Nat.div_add_mod ((2 * y.val - 1) / 3) (3 ^ m)
      have hpow3 : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
      have hnat : 3 * ((2 * y.val - 1) / 3) =
          3 ^ (m + 1) * ((2 * y.val - 1) / 3 / 3 ^ m) + 3 * (((2 * y.val - 1) / 3) % 3 ^ m) := by
        calc 3 * ((2 * y.val - 1) / 3)
            = 3 * (3 ^ m * ((2 * y.val - 1) / 3 / 3 ^ m) + ((2 * y.val - 1) / 3) % 3 ^ m) := by rw [hdiv]
          _ = (3 * 3 ^ m) * ((2 * y.val - 1) / 3 / 3 ^ m) + 3 * (((2 * y.val - 1) / 3) % 3 ^ m) := by ring
          _ = 3 ^ (m + 1) * ((2 * y.val - 1) / 3 / 3 ^ m) + 3 * (((2 * y.val - 1) / 3) % 3 ^ m) := by rw [← hpow3]
      have hcast := congrArg (fun t : ℕ => (t : ZMod (3 ^ (m + 1)))) hnat
      have hzero : ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 1))) = 0 := ZMod.natCast_self _
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, hzero, zero_mul, zero_add, Nat.cast_mul] at hcast
      simpa [Nat.cast_ofNat] using hcast.symm
    simp only [Nat.cast_ofNat]
    rw [hmul3]
    have h3eq : 1 + 3 * ((2 * y.val - 1) / 3) = 2 * y.val := by omega
    have hcast := congrArg (fun t : ℕ => (t : ZMod (3 ^ (m + 1)))) h3eq
    push_cast at hcast
    rw [ZMod.natCast_zmod_val] at hcast
    exact hcast
  have hinv := congrArg (fun t => invTwo (3 ^ (m + 1)) * t) h2y
  simpa [← mul_assoc, mul_comm (invTwo (3 ^ (m + 1))) (2 : ZMod (3 ^ (m + 1))),
    two_mul_invTwo_three_pow] using hinv

private lemma syrStepMap_eq_four_mul_iff (m a : ℕ) (z w : ZMod (3 ^ m)) :
    syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ w = 4 * syrStepMap 3 m ⟨1, by decide⟩ z ↔
      ∃ k : ℕ, a = 2 * k ∧
        w = (4 : ZMod (3 ^ m)) ^ (k + 1) * z + (tShift 3 (k + 1) : ZMod (3 ^ m)) := by
  have h2pow : (2 : ZMod (3 ^ (m + 1))) ^ (a + 1) * (invTwo (3 ^ (m + 1))) ^ (a + 1) = 1 := by
    rw [← mul_pow, two_mul_invTwo_three_pow, one_pow]
  have h4eq : (4 : ZMod (3 ^ (m + 1))) * syrStepMap 3 m ⟨1, by decide⟩ z =
      2 * (1 + 3 * (z.val : ZMod (3 ^ (m + 1)))) := by
    unfold syrStepMap
    simp only [PNat.mk_coe, pow_one, Nat.cast_ofNat]
    have h4 : (4 : ZMod (3 ^ (m + 1))) = 2 * 2 := by norm_num
    rw [h4, mul_assoc, ← mul_assoc (2 : ZMod (3 ^ (m + 1))) (invTwo (3 ^ (m + 1))),
        two_mul_invTwo_three_pow, one_mul]
  have hmul_iff : syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ w = 4 * syrStepMap 3 m ⟨1, by decide⟩ z ↔
      (1 : ZMod (3 ^ (m + 1))) + 3 * (w.val : ZMod (3 ^ (m + 1))) =
        (2 : ZMod (3 ^ (m + 1))) ^ (a + 2) * (1 + 3 * (z.val : ZMod (3 ^ (m + 1)))) := by
    rw [h4eq]
    constructor
    · intro h
      have hmul := congrArg (fun t => (2 : ZMod (3 ^ (m + 1))) ^ (a + 1) * t) h
      dsimp only [syrStepMap] at hmul
      simp only [PNat.mk_coe, Nat.cast_ofNat, ← mul_assoc] at hmul
      rw [h2pow, one_mul] at hmul
      rw [hmul, pow_succ]; ring
    · intro h
      have hmul := congrArg (fun t => (invTwo (3 ^ (m + 1))) ^ (a + 1) * t) h
      dsimp only [syrStepMap]
      simp only [PNat.mk_coe, Nat.cast_ofNat]
      rw [hmul, pow_succ (2 : ZMod (3 ^ (m + 1))) (a + 1)]
      have hcomm : (invTwo (3 ^ (m + 1))) ^ (a + 1) *
          ((2 : ZMod (3 ^ (m + 1))) ^ (a + 1) * 2 * (1 + 3 * (z.val : ZMod (3 ^ (m + 1))))) =
          ((2 : ZMod (3 ^ (m + 1))) ^ (a + 1) * (invTwo (3 ^ (m + 1))) ^ (a + 1)) *
            (2 * (1 + 3 * (z.val : ZMod (3 ^ (m + 1))))) := by ring
      rw [hcomm, h2pow, one_mul]
  rw [hmul_iff]
  constructor
  · intro heq
    -- First show `a` is even by reducing mod 3
    have hcast_eq : ((1 + 3 * w.val : ℕ) : ZMod (3 ^ (m + 1))) =
        ((2 ^ (a + 2) * (1 + 3 * z.val) : ℕ) : ZMod (3 ^ (m + 1))) := by
      push_cast; exact heq
    have hmod_pow : (1 + 3 * w.val) % (3 ^ (m + 1)) = (2 ^ (a + 2) * (1 + 3 * z.val)) % (3 ^ (m + 1)) := by
      have hval := congrArg ZMod.val hcast_eq
      rwa [ZMod.val_natCast, ZMod.val_natCast] at hval
    have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
    have hmod3 : (1 + 3 * w.val) % 3 = (2 ^ (a + 2) * (1 + 3 * z.val)) % 3 := by
      rw [← Nat.mod_mod_of_dvd _ h3dvd, hmod_pow, Nat.mod_mod_of_dvd _ h3dvd]
    have h2mod3 : 2 ^ (a + 2) % 3 = 1 := by
      have hl : (1 + 3 * w.val) % 3 = 1 := by omega
      have hr : (2 ^ (a + 2) * (1 + 3 * z.val)) % 3 = 2 ^ (a + 2) % 3 := by
        rw [Nat.mul_mod, show (1 + 3 * z.val) % 3 = 1 by omega, mul_one, Nat.mod_mod]
      omega
    have ha_even : Even a := by
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      rcases hodd with ⟨k, rfl⟩
      have h2k : 2 ^ (2 * k + 1 + 2) % 3 = 2 := by
        have h4k : ∀ j : ℕ, 4 ^ j % 3 = 1 := fun j => by
          induction j with
          | zero => rfl
          | succ j ih => rw [pow_succ, Nat.mul_mod, ih]
        have heq2 : 2 ^ (2 * k + 1 + 2) = 4 ^ (k + 1) * 2 := by
          rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega, pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by rfl]
        rw [heq2, Nat.mul_mod, h4k (k + 1)]
      omega
    rcases ha_even with ⟨k, rfl⟩
    refine ⟨k, by omega, ?_⟩
    have hshift : 1 + 3 * tShift 3 (k + 1) = 4 ^ (k + 1) := by
      have h := q_mul_tShift_add_one 3 (k + 1)
      rw [ordTwo_three, mul_comm (k + 1) 2, pow_mul] at h
      simpa using h
    have h2pow_eq : 2 ^ (k + k + 2) = 4 ^ (k + 1) := by
      rw [show k + k + 2 = 2 * (k + 1) by omega, pow_mul]; norm_num
    have hnat_rhs : 2 ^ (k + k + 2) * (1 + 3 * z.val) =
        1 + 3 * (4 ^ (k + 1) * z.val + tShift 3 (k + 1)) := by
      rw [h2pow_eq]; linarith [hshift]
    rw [hnat_rhs] at hmod_pow
    have h3eq_zmod : (3 : ZMod (3 ^ (m + 1))) * (w.val : ZMod (3 ^ (m + 1))) =
        (3 : ZMod (3 ^ (m + 1))) * ((4 ^ (k + 1) * z.val + tShift 3 (k + 1) : ℕ) : ZMod (3 ^ (m + 1))) := by
      have h1 : ((1 + 3 * w.val : ℕ) : ZMod (3 ^ (m + 1))) =
          ((1 + 3 * (4 ^ (k + 1) * z.val + tShift 3 (k + 1)) : ℕ) : ZMod (3 ^ (m + 1))) := by
        rw [ZMod.natCast_eq_natCast_iff']
        exact hmod_pow
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at h1
      exact add_left_cancel h1
    have hmod_m : w.val % (3 ^ m) = (4 ^ (k + 1) * z.val + tShift 3 (k + 1)) % (3 ^ m) := by
      have h3m_dvd : ((3 ^ (m + 1) : ℕ) : ℤ) ∣
          ((3 * w.val : ℕ) : ℤ) - ((3 * (4 ^ (k + 1) * z.val + tShift 3 (k + 1)) : ℕ) : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
        exact sub_eq_zero.mpr h3eq_zmod
      have hdvd' : (3 : ℤ) * ((3 ^ m : ℕ) : ℤ) ∣
          (3 : ℤ) * ((w.val : ℤ) - ((4 ^ (k + 1) * z.val + tShift 3 (k + 1) : ℕ) : ℤ)) := by
        have hpow : ((3 ^ (m + 1) : ℕ) : ℤ) = 3 * ((3 ^ m : ℕ) : ℤ) := by
          rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
        have hdiff : ((3 * w.val : ℕ) : ℤ) - ((3 * (4 ^ (k + 1) * z.val + tShift 3 (k + 1)) : ℕ) : ℤ) =
            3 * ((w.val : ℤ) - ((4 ^ (k + 1) * z.val + tShift 3 (k + 1) : ℕ) : ℤ)) := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
        rwa [hpow, hdiff] at h3m_dvd
      have hdvd_m : ((3 ^ m : ℕ) : ℤ) ∣ (w.val : ℤ) - ((4 ^ (k + 1) * z.val + tShift 3 (k + 1) : ℕ) : ℤ) :=
        (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp hdvd'
      have hz_eq : ((w.val : ℕ) : ZMod (3 ^ m)) = ((4 ^ (k + 1) * z.val + tShift 3 (k + 1) : ℕ) : ZMod (3 ^ m)) := by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ m)).mpr hdvd_m
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h0
        exact sub_eq_zero.mp h0
      have hval := congrArg ZMod.val hz_eq
      rwa [ZMod.val_natCast, ZMod.val_natCast] at hval
    have hfinal : ((w.val : ℕ) : ZMod (3 ^ m)) =
        ((4 ^ (k + 1) * z.val + tShift 3 (k + 1) : ℕ) : ZMod (3 ^ m)) := by
      rw [ZMod.natCast_eq_natCast_iff']
      exact hmod_m
    push_cast at hfinal
    simpa [ZMod.natCast_zmod_val] using hfinal
  · rintro ⟨k, rfl, rfl⟩
    have hshift : 1 + 3 * tShift 3 (k + 1) = 4 ^ (k + 1) := by
      have h := q_mul_tShift_add_one 3 (k + 1)
      rw [ordTwo_three, mul_comm (k + 1) 2, pow_mul] at h
      simpa using h
    have h2pow_eq : (2 : ZMod (3 ^ (m + 1))) ^ (2 * k + 2) = (4 : ZMod (3 ^ (m + 1))) ^ (k + 1) := by
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]; norm_num
    rw [h2pow_eq]
    have hw_val :
        ((4 : ZMod (3 ^ m)) ^ (k + 1) * z + (tShift 3 (k + 1) : ZMod (3 ^ m))).val =
          (4 ^ (k + 1) * z.val + tShift 3 (k + 1)) % (3 ^ m) := by
      have hcast : ((4 ^ (k + 1) * z.val + tShift 3 (k + 1) : ℕ) : ZMod (3 ^ m)) =
          (4 : ZMod (3 ^ m)) ^ (k + 1) * z + (tShift 3 (k + 1) : ZMod (3 ^ m)) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [← hcast, ZMod.val_natCast]
    rw [hw_val]
    have hmul3 : (3 : ZMod (3 ^ (m + 1))) * (((4 ^ (k + 1) * z.val + tShift 3 (k + 1)) % (3 ^ m) : ℕ) : ZMod (3 ^ (m + 1))) =
        (3 : ZMod (3 ^ (m + 1))) * ((4 ^ (k + 1) * z.val + tShift 3 (k + 1) : ℕ) : ZMod (3 ^ (m + 1))) := by
      have hdiv := Nat.div_add_mod (4 ^ (k + 1) * z.val + tShift 3 (k + 1)) (3 ^ m)
      have hpow3 : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
      have hnat : 3 * (4 ^ (k + 1) * z.val + tShift 3 (k + 1)) =
          3 ^ (m + 1) * ((4 ^ (k + 1) * z.val + tShift 3 (k + 1)) / 3 ^ m) +
            3 * ((4 ^ (k + 1) * z.val + tShift 3 (k + 1)) % 3 ^ m) := by
        calc 3 * (4 ^ (k + 1) * z.val + tShift 3 (k + 1))
            = 3 * (3 ^ m * ((4 ^ (k + 1) * z.val + tShift 3 (k + 1)) / 3 ^ m) +
                (4 ^ (k + 1) * z.val + tShift 3 (k + 1)) % 3 ^ m) := by rw [hdiv]
          _ = (3 * 3 ^ m) * ((4 ^ (k + 1) * z.val + tShift 3 (k + 1)) / 3 ^ m) +
                3 * ((4 ^ (k + 1) * z.val + tShift 3 (k + 1)) % 3 ^ m) := by ring
          _ = 3 ^ (m + 1) * ((4 ^ (k + 1) * z.val + tShift 3 (k + 1)) / 3 ^ m) +
                3 * ((4 ^ (k + 1) * z.val + tShift 3 (k + 1)) % 3 ^ m) := by rw [← hpow3]
      have hcast := congrArg (fun t : ℕ => (t : ZMod (3 ^ (m + 1)))) hnat
      have hzero : ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 1))) = 0 := ZMod.natCast_self _
      conv_lhs at hcast => rw [Nat.cast_mul, Nat.cast_ofNat]
      conv_rhs at hcast => rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hzero, zero_mul, zero_add, Nat.cast_ofNat]
      exact hcast.symm
    rw [hmul3]
    have hshift_zmod : (1 : ZMod (3 ^ (m + 1))) + 3 * (tShift 3 (k + 1) : ZMod (3 ^ (m + 1))) =
        (4 : ZMod (3 ^ (m + 1))) ^ (k + 1) := by
      have := congrArg (fun t : ℕ => (t : ZMod (3 ^ (m + 1)))) hshift
      push_cast at this; exact this
    push_cast
    linear_combination hshift_zmod

/-- Exact pointwise unrolling of `h_{m+1}(4 y)` at `y = syrStepMap 3 m 1 z`:
`h_{m+1}(4 y) = 6 * ∑'_{k ≥ 0} 4^{-(k+1)} h_m(4^{k+1} z + t_{k+1})`. -/
lemma syrDensity_four_mul_syrStepMap_one (m : ℕ) (z : ZMod (3 ^ m)) :
    syrDensity 3 (1 / 2) (m + 1) (4 * syrStepMap 3 m ⟨1, by decide⟩ z) =
      6 * ∑' k : ℕ, ((1 / 4 : ℝ) ^ (k + 1)) *
        syrDensity 3 (1 / 2) m ((4 : ZMod (3 ^ m)) ^ (k + 1) * z + (tShift 3 (k + 1) : ZMod (3 ^ m))) := by
  rw [syrDensity_succ_eq_tsum_syrBranch]
  have hodd_zero : ∀ a : ℕ, Odd a → syrBranch m a (4 * syrStepMap 3 m ⟨1, by decide⟩ z) = 0 := by
    intro a ha
    unfold syrBranch stepPushBiased
    have h0 : (∑ w : ZMod (3 ^ m),
        if syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ w = 4 * syrStepMap 3 m ⟨1, by decide⟩ z
        then syrDistBiased 3 (1 / 2) m w else 0) = 0 := by
      refine Finset.sum_eq_zero fun w _ => ite_eq_right fun heq => ?_
      obtain ⟨k, hk, _⟩ := (syrStepMap_eq_four_mul_iff m a z w).mp heq
      rcases ha with ⟨j, hj⟩; omega
    rw [h0, mul_zero, mul_zero]
  have heven_val : ∀ k : ℕ,
      syrBranch m (2 * k) (4 * syrStepMap 3 m ⟨1, by decide⟩ z) =
        6 * ((1 / 4 : ℝ) ^ (k + 1)) *
          syrDensity 3 (1 / 2) m ((4 : ZMod (3 ^ m)) ^ (k + 1) * z + (tShift 3 (k + 1) : ZMod (3 ^ m))) := by
    intro k
    set target : ZMod (3 ^ m) := (4 : ZMod (3 ^ m)) ^ (k + 1) * z + (tShift 3 (k + 1) : ZMod (3 ^ m))
    have hstep_eq : syrStepMap 3 m ⟨2 * k + 1, Nat.succ_pos _⟩ target =
        4 * syrStepMap 3 m ⟨1, by decide⟩ z :=
      (syrStepMap_eq_four_mul_iff m (2 * k) z target).mpr ⟨k, rfl, rfl⟩
    unfold syrBranch syrDensity
    rw [← hstep_eq, stepPushBiased_apply_stepMap (by decide : Odd 3) (1 / 2) m (2 * k) target,
        geomBiased_half]
    have hpow : ((2 : ℝ) ^ (2 * k + 1))⁻¹ = 2 * ((1 / 4 : ℝ) ^ (k + 1)) := by
      rw [pow_succ, pow_mul, show ((2 : ℝ) ^ 2) = 4 by norm_num, one_div, inv_pow, pow_succ]
      field_simp; ring
    rw [hpow]; ring
  -- Reindex `∑' a` onto even indices `a = 2 * k`
  let e : ℕ → ℕ := fun k => 2 * k
  have he_inj : Function.Injective e := fun k₁ k₂ h => by dsimp only [e] at h; omega
  have hsupp : Function.support (fun a : ℕ => syrBranch m a (4 * syrStepMap 3 m ⟨1, by decide⟩ z)) ⊆
      Set.range e := by
    intro a ha
    rw [Function.mem_support] at ha
    rcases Nat.even_or_odd a with ⟨k, rfl⟩ | hodd
    · exact ⟨k, by dsimp only [e]; omega⟩
    · exact absurd (hodd_zero a hodd) ha
  rw [← tsum_subtype_eq_of_support_subset hsupp, ← (Equiv.ofInjective e he_inj).tsum_eq]
  change (∑' k : ℕ, syrBranch m (2 * k) (4 * syrStepMap 3 m ⟨1, by decide⟩ z)) = _
  simp_rw [heven_val, mul_assoc]
  rw [tsum_mul_left]

/-- **Pillar 1, Theorem 1 (`theorem_Rm_eq_three_Em`):**
Exact finite-level identity directly on `syrDensity 3 (1 / 2)` for every `m : ℕ`:
1. `pairExcess 3 2 (m + 1) = 2 * syrResolventInc m`,
2. `syrThreeAtomExcess m = 3 * pairExcess 3 2 (m + 1)`,
3. `syrThreeAtomExcess m = 6 * syrResolventInc m`.
Closes the 5th Weak-`L^2` identity `R_∞ = 3 E_∞ = 6 R_∞^{Syr}` at every finite level! -/
theorem theorem_Rm_eq_three_Em (m : ℕ) :
    pairExcess 3 2 (m + 1) = 2 * syrResolventInc m ∧
    syrThreeAtomExcess m = 3 * pairExcess 3 2 (m + 1) ∧
    syrThreeAtomExcess m = 6 * syrResolventInc m := by
  have h1 : pairExcess 3 2 (m + 1) = 2 * syrResolventInc m := by
    simp only [pairExcess, pairAlpha, syrResolventInc, Nat.cast_ofNat]
    have hα : (3 : ℝ) / (2 * 2 - 1) = 1 := by norm_num
    rw [hα, mul_one]
    congr 1
    refine tsum_congr fun k => ?_
    rw [ordTwo_three, mul_comm (k + 1) 2, pow_mul, pow_mul]
    have h2 : (1 - (1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
    have h4 : (2 : ZMod (3 ^ m)) ^ 2 = 4 := by norm_num
    rw [h2, h4]
  have h3 : syrThreeAtomExcess m = 6 * syrResolventInc m := by
    unfold syrThreeAtomExcess
    have hcoef : (3 : ℝ) * ((3 : ℝ) ^ (m + 1))⁻¹ = ((3 : ℝ) ^ m)⁻¹ := by
      rw [pow_succ', mul_inv]; field_simp
    rw [hcoef]
    -- Reindex `y ∈ {y : y.val % 3 = 2}` bijectively by `z : ZMod (3^m) ↦ syrStepMap 3 m 1 z`
    have hsum_bij :
        (∑ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ (m + 1)) => y.val % 3 = 2),
          syrDensity 3 (1 / 2) (m + 1) (4 * y) *
            syrDensity 3 (1 / 2) m (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ m))) =
        ∑ z : ZMod (3 ^ m),
          syrDensity 3 (1 / 2) (m + 1) (4 * syrStepMap 3 m ⟨1, by decide⟩ z) *
            syrDensity 3 (1 / 2) m z := by
      symm
      refine Finset.sum_bij (fun z _ => syrStepMap 3 m ⟨1, by decide⟩ z) ?_ ?_ ?_ ?_
      · intro z _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, syrStepMap_one_val_mod_three m z⟩
      · intro z₁ _ z₂ _ heq
        exact syrStepMap_injective (by decide : Odd 3) m 0 heq
      · intro y hy
        refine ⟨(((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ m)), Finset.mem_univ _, ?_⟩
        exact syrStepMap_one_surj_mod_three m y (Finset.mem_filter.mp hy).2
      · intro z _
        rw [syrStepMap_one_preimage_eq m z]
    rw [hsum_bij]
    simp_rw [syrDensity_four_mul_syrStepMap_one, mul_assoc, ← Finset.mul_sum]
    rw [mul_left_comm]
    congr 1
    -- Exchange finite sum over `z` and `tsum` over `k`
    have hsumm : ∀ z : ZMod (3 ^ m),
        Summable (fun k : ℕ =>
          ((1 / 4 : ℝ) ^ (k + 1)) *
            syrDensity 3 (1 / 2) m ((4 : ZMod (3 ^ m)) ^ (k + 1) * z + (tShift 3 (k + 1) : ZMod (3 ^ m))) *
            syrDensity 3 (1 / 2) m z) := fun z => by
      have hgeom : Summable (fun k : ℕ => ((1 / 4 : ℝ) ^ (k + 1)) * ((3 : ℝ) ^ m * (3 : ℝ) ^ m)) :=
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).comp_injective
          Nat.succ_injective).mul_right _
      refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hgeom
      · exact mul_nonneg (mul_nonneg (by positivity) (syrDensity_three_half_nonneg m _))
          (syrDensity_three_half_nonneg m z)
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (syrDensity_three_half_le_three_pow m _)
            (syrDensity_three_half_le_three_pow m z)
            (syrDensity_three_half_nonneg m z) (by positivity))
          (by positivity)
    have hpull : ∀ z : ZMod (3 ^ m),
        (∑' k : ℕ, ((1 / 4 : ℝ) ^ (k + 1)) *
          syrDensity 3 (1 / 2) m ((4 : ZMod (3 ^ m)) ^ (k + 1) * z + (tShift 3 (k + 1) : ZMod (3 ^ m)))) *
          syrDensity 3 (1 / 2) m z =
        ∑' k : ℕ, ((1 / 4 : ℝ) ^ (k + 1)) *
          syrDensity 3 (1 / 2) m ((4 : ZMod (3 ^ m)) ^ (k + 1) * z + (tShift 3 (k + 1) : ZMod (3 ^ m))) *
          syrDensity 3 (1 / 2) m z := fun z => tsum_mul_right.symm
    simp_rw [hpull]
    rw [← Summable.tsum_finsetSum fun z _ => hsumm z, ← tsum_mul_left]
    unfold syrResolventInc
    refine tsum_congr fun k => ?_
    unfold syrPairCorr syrDensity
    simp only [Nat.cast_ofNat]
    have h3ne : (3 : ℝ) ^ m ≠ 0 := by positivity
    have hpull_z :
        (∑ z : ZMod (3 ^ m),
          ((1 / 4 : ℝ) ^ (k + 1)) *
            ((3 : ℝ) ^ m * syrDistBiased 3 (1 / 2) m ((4 : ZMod (3 ^ m)) ^ (k + 1) * z + (tShift 3 (k + 1) : ZMod (3 ^ m)))) *
            ((3 : ℝ) ^ m * syrDistBiased 3 (1 / 2) m z)) =
        ((1 / 4 : ℝ) ^ (k + 1)) * ((3 : ℝ) ^ m * (3 : ℝ) ^ m) *
          ∑ z : ZMod (3 ^ m),
            syrDistBiased 3 (1 / 2) m z *
              syrDistBiased 3 (1 / 2) m ((4 : ZMod (3 ^ m)) ^ (k + 1) * z + (tShift 3 (k + 1) : ZMod (3 ^ m))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [hpull_z]
    field_simp [h3ne]
  exact ⟨h1, by linarith, h3⟩

/-! ### Pillar 1, Theorem 2: Elementary Supercritical `L^q` Bound (`q ∈ (2, 3)`) -/

/-- Elementary distinct-integer `p`-th power sum lower bound (`p ≥ 1`):
for any finite set `K ⊆ ℕ` of cardinality `L`, `(L - 1)^{p + 1} / (p + 1) ≤ ∑_{k ∈ K} k^p`. -/
private lemma card_sub_one_rpow_le_sum_rpow (K : Finset ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ((K.card - 1 : ℕ) : ℝ) ^ (p + 1) / (p + 1) ≤ ∑ k ∈ K, (k : ℝ) ^ p := by
  have hp_pos : 0 < p + 1 := by linarith
  -- First prove for `Finset.range n`: `∑_{j < n} j^p ≥ (n - 1)^{p + 1} / (p + 1)`
  have hrange : ∀ n : ℕ, ((n - 1 : ℕ) : ℝ) ^ (p + 1) / (p + 1) ≤
      ∑ j ∈ Finset.range n, (j : ℝ) ^ p := by
    intro n
    cases n with
    | zero =>
      simp only [Nat.zero_sub, Nat.cast_zero, Finset.range_zero, Finset.sum_empty]
      rw [Real.zero_rpow hp_pos.ne', zero_div]
    | succ n =>
      simp only [Nat.add_sub_cancel]
      induction n with
      | zero =>
        simp only [Nat.cast_zero, Real.zero_rpow hp_pos.ne', zero_div]
        exact Finset.sum_nonneg fun j _ => Real.rpow_nonneg (Nat.cast_nonneg j) p
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hstep : (((n + 1 : ℕ) : ℝ) ^ (p + 1) - (n : ℝ) ^ (p + 1)) / (p + 1) ≤
            ((n + 1 : ℕ) : ℝ) ^ p := by
          have hderiv : ∀ x ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
              HasDerivAt (fun t : ℝ => t ^ (p + 1) / (p + 1)) (x ^ p) x := fun x hx => by
            have hd := Real.hasDerivAt_rpow_const (p := p + 1) (x := x) (Or.inr (by linarith))
            convert hd.div_const (p + 1) using 1
            field_simp [hp_pos.ne']
            ring
          have hcont : ContinuousOn (fun t : ℝ => t ^ p) (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
            Continuous.continuousOn (Real.continuous_rpow_const (by linarith))
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (hcont.intervalIntegrable)
          have hle : ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ p ≤
              ∫ _t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((n + 1 : ℕ) : ℝ) ^ p := by
            refine intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ n)
              hcont.intervalIntegrable intervalIntegrable_const fun t ht => ?_
            exact Real.rpow_le_rpow (le_trans (Nat.cast_nonneg n) ht.1) ht.2 (by linarith)
          rw [hftc, intervalIntegral.integral_const, smul_eq_mul] at hle
          have hdiff : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
          rw [hdiff, one_mul, ← sub_div] at hle
          exact hle
        have hsub : (((n + 1 : ℕ) : ℝ) ^ (p + 1) - (n : ℝ) ^ (p + 1)) / (p + 1) =
            ((n + 1 : ℕ) : ℝ) ^ (p + 1) / (p + 1) - (n : ℝ) ^ (p + 1) / (p + 1) :=
          sub_div _ _ _
        linarith
  -- Now compare `∑ k ∈ K, k^p` with `∑ j ∈ range K.card, j^p` by induction on `K.card`
  have hcomp : ∀ (m : ℕ) (S : Finset ℕ), S.card = m →
      ∑ j ∈ Finset.range m, (j : ℝ) ^ p ≤ ∑ k ∈ S, (k : ℝ) ^ p := by
    intro m
    induction m with
    | zero =>
      intro S hS
      rw [Finset.card_eq_zero.mp hS]; simp
    | succ m ih =>
      intro S hS
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      set M := S.max' hne
      have hM : M ∈ S := Finset.max'_mem S hne
      set S' := S.erase M
      have hS'_card : S'.card = m := by rw [Finset.card_erase_of_mem hM, hS]; omega
      have hsub : S' ⊆ Finset.range M := fun x hx => Finset.mem_range.mpr
        (lt_of_le_of_ne (Finset.le_max' S x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx))
      have hm_le_M : m ≤ M := by
        calc m = S'.card := hS'_card.symm
          _ ≤ (Finset.range M).card := Finset.card_le_card hsub
          _ = M := Finset.card_range M
      rw [Finset.sum_range_succ, ← Finset.add_sum_erase S (fun k : ℕ => (k : ℝ) ^ p) hM, add_comm]
      exact add_le_add (Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hm_le_M) (by linarith))
        (ih S' hS'_card)
  exact (hrange K.card).trans (hcomp K.card K rfl)

/-- Convexity inequality `(a + b)^q ≤ 2^{q - 1} * (a^q + b^q)` for `a, b ≥ 0` and `q ≥ 1`. -/
private lemma add_rpow_le_two_rpow {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    (a + b) ^ q ≤ (2 : ℝ) ^ (q - 1) * (a ^ q + b ^ q) := by
  let f : Bool → ℝ := fun t => if t then a else b
  have h := rpow_sum_le_card_rpow_mul_sum_rpow (s := (Finset.univ : Finset Bool))
    (by decide) (f := f) (fun t _ => by cases t <;> simpa [f]) hq
  simpa [f] using h

/-- General-`q` per-sum ordering inequality (Wave 242B Lemma 2.1(2), Wave 257B Thm 2A):
for every `q ≥ 2`, `m ≥ 1`, and `A ≥ m`,
`3^{-m} ∑_y (h_m^{(A)}(y))^q ≤ 2^{q-1} q E[1_{S=A} rbo_m^{q-1}] + 2^{q-1} (3^m 2^{-A})^{q-1} P(S=A)`. -/
lemma lemma_2_1_per_sum_ordering_Lq {m A : ℕ} {q : ℝ} (hq : 2 ≤ q) :
    ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (Syracuse3Adic.h_m_slice m A y) ^ q ≤
      (2 : ℝ) ^ (q - 1) * q *
        (∑' u : Fin m → ℕ, if Syracuse3Adic.wordSum u = A
          then Syracuse3Adic.wordWeight u * (Syracuse3Adic.wordRbo u) ^ (q - 1) else 0) +
      (2 : ℝ) ^ (q - 1) * ((3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A) ^ (q - 1) *
        (∑' u : Fin m → ℕ, if Syracuse3Adic.wordSum u = A then Syracuse3Adic.wordWeight u else 0) := by
  have hq1 : 1 ≤ q := by linarith
  have hq_pos : 0 < q := by linarith
  have hq1_le : 1 ≤ q - 1 := by linarith
  have hpt : ∀ y : ZMod (3 ^ m),
      (Syracuse3Adic.h_m_slice m A y) ^ q ≤
        (2 : ℝ) ^ (q - 1) * q * ((3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A) *
          (∑ u ∈ Syracuse3Adic.sliceWords m A y, (Syracuse3Adic.wordRbo u) ^ (q - 1)) +
        (2 : ℝ) ^ (q - 1) * ((3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A) ^ (q - 1) *
          Syracuse3Adic.h_m_slice m A y := by
    intro y
    set S := Syracuse3Adic.sliceWords m A y
    set L := S.card
    set c : ℝ := (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A
    have hc_nn : 0 ≤ c := by positivity
    rw [Syracuse3Adic.h_m_slice_eq_card m A y]
    change (c * (L : ℝ)) ^ q ≤ _
    cases hL : L with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, Real.zero_rpow hq_pos.ne']
      refine add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ =>
        Real.rpow_nonneg (by unfold Syracuse3Adic.wordRbo; positivity) _)) (by positivity)
    | succ l =>
      have hmod_eq : ∀ u ∈ S, Syracuse3Adic.wordC u % (3 ^ m) = ((2 : ZMod (3 ^ m)) ^ A * y).val := by
        intro u hu
        have ⟨_, hSA, hYa⟩ := Finset.mem_filter.mp hu
        have hzeq := (Syracuse3Adic.wordY_eq_iff m u y).mp hYa
        rw [hSA] at hzeq
        have hval := congrArg ZMod.val hzeq
        rwa [ZMod.val_natCast] at hval
      have hinj_div : Set.InjOn (fun u => Syracuse3Adic.wordC u / (3 ^ m)) (S : Set (Fin m → ℕ)) := by
        intro u hu v hv heq
        have h1 := Nat.div_add_mod (Syracuse3Adic.wordC u) (3 ^ m)
        have h2 := Nat.div_add_mod (Syracuse3Adic.wordC v) (3 ^ m)
        have hC : Syracuse3Adic.wordC u = Syracuse3Adic.wordC v := by
          dsimp only at heq
          rw [hmod_eq u hu] at h1
          rw [hmod_eq v hv] at h2
          rw [heq] at h1; omega
        exact Syracuse3Adic.wordC_injective
          ((Finset.mem_filter.mp hu).2.1.trans (Finset.mem_filter.mp hv).2.1.symm) hC
      let K : Finset ℕ := S.image (fun u => Syracuse3Adic.wordC u / (3 ^ m))
      have hK_card : K.card = l + 1 := (Finset.card_image_of_injOn hinj_div).trans hL
      have hsum_K : ∑ k ∈ K, (k : ℝ) ^ (q - 1) =
          ∑ u ∈ S, ((Syracuse3Adic.wordC u / (3 ^ m) : ℕ) : ℝ) ^ (q - 1) :=
        Finset.sum_image (fun u hu v hv heq => hinj_div hu hv heq)
      have hcard_ineq := card_sub_one_rpow_le_sum_rpow K hq1_le
      rw [hK_card, Nat.add_sub_cancel, show q - 1 + 1 = q by ring, hsum_K] at hcard_ineq
      have hdiv_le : ∀ u ∈ S,
          ((Syracuse3Adic.wordC u / (3 ^ m) : ℕ) : ℝ) ^ (q - 1) ≤
            ((Syracuse3Adic.wordC u : ℝ) / (3 : ℝ) ^ m) ^ (q - 1) := fun u _ => by
        refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by linarith)
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self (Syracuse3Adic.wordC u) (3 ^ m)
      have hL_rpow : ((l + 1 : ℕ) : ℝ) ^ q ≤
          (2 : ℝ) ^ (q - 1) * q * ∑ u ∈ S, ((Syracuse3Adic.wordC u : ℝ) / (3 : ℝ) ^ m) ^ (q - 1) +
          (2 : ℝ) ^ (q - 1) * ((l + 1 : ℕ) : ℝ) := by
        have hsplit : ((l + 1 : ℕ) : ℝ) ^ q ≤ (2 : ℝ) ^ (q - 1) * ((l : ℝ) ^ q + (1 : ℝ) ^ q) := by
          push_cast; exact add_rpow_le_two_rpow (Nat.cast_nonneg l) zero_le_one hq1
        rw [Real.one_rpow] at hsplit
        have hl_bound : (l : ℝ) ^ q ≤
            q * ∑ u ∈ S, ((Syracuse3Adic.wordC u : ℝ) / (3 : ℝ) ^ m) ^ (q - 1) := by
          have h1 := (div_le_iff₀ hq_pos).mp hcard_ineq
          have h2 : ∑ u ∈ S, ((Syracuse3Adic.wordC u / (3 ^ m) : ℕ) : ℝ) ^ (q - 1) ≤
              ∑ u ∈ S, ((Syracuse3Adic.wordC u : ℝ) / (3 : ℝ) ^ m) ^ (q - 1) :=
            Finset.sum_le_sum hdiv_le
          nlinarith
        have h1_le_L : (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos l
        nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (q - 1)]
      -- Multiply by `c ^ q`
      rw [Real.mul_rpow hc_nn (Nat.cast_nonneg _)]
      have hcq_split : c ^ q = c * c ^ (q - 1) := by
        have hc_pos : 0 < c := by dsimp only [c]; positivity
        conv_lhs => rw [show q = 1 + (q - 1) by ring, Real.rpow_add hc_pos, Real.rpow_one]
      have hmul := mul_le_mul_of_nonneg_left hL_rpow (Real.rpow_nonneg hc_nn q)
      have hterm1 : c ^ q * ∑ u ∈ S, ((Syracuse3Adic.wordC u : ℝ) / (3 : ℝ) ^ m) ^ (q - 1) =
          c * ∑ u ∈ S, (Syracuse3Adic.wordRbo u) ^ (q - 1) := by
        rw [hcq_split, mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [← Real.mul_rpow hc_nn (by positivity)]
        congr 1
        unfold Syracuse3Adic.wordRbo
        rw [(Finset.mem_filter.mp hu).2.1]
        dsimp only [c]
        have h3ne : (3 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [h3ne]
      have hcard_eq : ((Syracuse3Adic.sliceWords m A y).card : ℝ) = ((l + 1 : ℕ) : ℝ) := by
        exact_mod_cast hL
      rw [hcard_eq]
      calc c ^ q * ((l + 1 : ℕ) : ℝ) ^ q
          ≤ c ^ q * ((2 : ℝ) ^ (q - 1) * q *
              ∑ u ∈ S, ((Syracuse3Adic.wordC u : ℝ) / (3 : ℝ) ^ m) ^ (q - 1) +
              (2 : ℝ) ^ (q - 1) * ((l + 1 : ℕ) : ℝ)) := hmul
        _ = (2 : ℝ) ^ (q - 1) * q * (c ^ q * ∑ u ∈ S, ((Syracuse3Adic.wordC u : ℝ) / (3 : ℝ) ^ m) ^ (q - 1)) +
              (2 : ℝ) ^ (q - 1) * c ^ (q - 1) * (c * ((l + 1 : ℕ) : ℝ)) := by rw [hcq_split]; ring
        _ = (2 : ℝ) ^ (q - 1) * q * c * ∑ u ∈ S, (Syracuse3Adic.wordRbo u) ^ (q - 1) +
              (2 : ℝ) ^ (q - 1) * c ^ (q - 1) * (c * ((l + 1 : ℕ) : ℝ)) := by rw [hterm1]; ring
  have hfib_rbo :
      ∑ y : ZMod (3 ^ m), ∑ u ∈ Syracuse3Adic.sliceWords m A y, (Syracuse3Adic.wordRbo u) ^ (q - 1) =
        ∑ u ∈ Syracuse3Adic.sumWords m A, (Syracuse3Adic.wordRbo u) ^ (q - 1) := by
    have hpart : ∀ y : ZMod (3 ^ m),
        Syracuse3Adic.sliceWords m A y =
          (Syracuse3Adic.sumWords m A).filter (fun u => Syracuse3Adic.wordY m u = y) := by
      intro y; ext u; simp only [Syracuse3Adic.sliceWords, Syracuse3Adic.sumWords, Finset.mem_filter]; tauto
    simp_rw [hpart]
    exact Finset.sum_fiberwise_of_maps_to (s := Syracuse3Adic.sumWords m A) (t := Finset.univ)
      (g := Syracuse3Adic.wordY m) (f := fun u => (Syracuse3Adic.wordRbo u) ^ (q - 1))
      (fun _ _ => Finset.mem_univ _)
  have hrbo_tsum :
      (2 : ℝ)⁻¹ ^ A * ∑ u ∈ Syracuse3Adic.sumWords m A, (Syracuse3Adic.wordRbo u) ^ (q - 1) =
        ∑' u : Fin m → ℕ, if Syracuse3Adic.wordSum u = A
          then Syracuse3Adic.wordWeight u * (Syracuse3Adic.wordRbo u) ^ (q - 1) else 0 := by
    rw [tsum_eq_sum (s := Syracuse3Adic.sumWordBox m A) (fun u hu =>
      ite_eq_right (fun h => hu (Syracuse3Adic.mem_sumWordBox_of_wordSum_le h.le)))]
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    unfold Syracuse3Adic.wordWeight
    rw [(Finset.mem_filter.mp hu).2]
  have hsum_pt := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt y
  calc ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (Syracuse3Adic.h_m_slice m A y) ^ q
      ≤ ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m),
          ((2 : ℝ) ^ (q - 1) * q * ((3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A) *
            (∑ u ∈ Syracuse3Adic.sliceWords m A y, (Syracuse3Adic.wordRbo u) ^ (q - 1)) +
           (2 : ℝ) ^ (q - 1) * ((3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A) ^ (q - 1) *
            Syracuse3Adic.h_m_slice m A y) :=
        mul_le_mul_of_nonneg_left hsum_pt (by positivity)
    _ = (2 : ℝ) ^ (q - 1) * q *
          ((2 : ℝ)⁻¹ ^ A * ∑ u ∈ Syracuse3Adic.sumWords m A, (Syracuse3Adic.wordRbo u) ^ (q - 1)) +
        (2 : ℝ) ^ (q - 1) * ((3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A) ^ (q - 1) *
          (((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), Syracuse3Adic.h_m_slice m A y) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hfib_rbo]
        have h3ne : (3 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [h3ne]
    _ = _ := by rw [hrbo_tsum, Syracuse3Adic.h_m_slice_sum_eq m A]

/-- Finite Minkowski triangle inequality on a finite type `α` for `q ≥ 1`. -/
private lemma finset_lp_sum_le {α ι : Type*} [Fintype α] {q : ℝ} (hq : 1 ≤ q)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, ∀ y : α, 0 ≤ f i y) :
    (∑ y : α, (∑ i ∈ s, f i y) ^ q) ^ (1 / q) ≤
      ∑ i ∈ s, (∑ y : α, (f i y) ^ q) ^ (1 / q) := by
  have hq_pos : 0 < q := by linarith
  have hinv_pos : 0 < 1 / q := by positivity
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Real.zero_rpow hq_pos.ne', Finset.sum_const_zero,
      Real.zero_rpow hinv_pos.ne', le_rfl]
  | insert a s ha ih =>
    have hf_a : ∀ y : α, 0 ≤ f a y := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, ∀ y : α, 0 ≤ f i y := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_s_nn : ∀ y : α, 0 ≤ ∑ i ∈ s, f i y := fun y => Finset.sum_nonneg fun i hi => hf_s i hi y
    simp_rw [Finset.sum_insert ha]
    have hadd : (∑ y : α, (f a y + ∑ i ∈ s, f i y) ^ q) ^ (1 / q) ≤
        (∑ y : α, (f a y) ^ q) ^ (1 / q) + (∑ y : α, (∑ i ∈ s, f i y) ^ q) ^ (1 / q) := by
      have hlp := Real.Lp_add_le (s := (Finset.univ : Finset α))
        (f := fun y => f a y) (g := fun y => ∑ i ∈ s, f i y) hq
      have hnorm : ∀ g : α → ℝ, (∀ y, 0 ≤ g y) →
          (∑ y : α, |g y| ^ q) ^ (1 / q) = (∑ y : α, (g y) ^ q) ^ (1 / q) := fun g hg => by
        congr 1; refine Finset.sum_congr rfl fun y _ => by rw [abs_of_nonneg (hg y)]
      have h1 := hnorm (fun y => f a y) hf_a
      have h2 := hnorm (fun y => ∑ i ∈ s, f i y) hsum_s_nn
      have h3 := hnorm (fun y => f a y + ∑ i ∈ s, f i y) (fun y => add_nonneg (hf_a y) (hsum_s_nn y))
      rw [← h3, ← h1, ← h2]
      exact hlp
    exact hadd.trans (add_le_add le_rfl (ih hf_s))

/-- Exact closed form `alphaP 3 (1 / 2) q = 3^{q - 1} / (2^q - 1)`. -/
lemma alphaP_three_half_eq {q : ℝ} (hq : 0 < q) :
    alphaP 3 (1 / 2) q = (3 : ℝ) ^ (q - 1) / ((2 : ℝ) ^ q - 1) := by
  unfold alphaP
  simp only [Nat.cast_ofNat]
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
  have h2q : (2 : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) q).ne'
  have hden : (2 : ℝ) ^ q - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < (2 : ℝ) ^ q := Real.one_lt_rpow (by norm_num) hq
    linarith
  field_simp [h2q, hden]

lemma alphaP_three_half_gt_one {q : ℝ} (hq : 2 < q) : 1 < alphaP 3 (1 / 2) q := by
  rw [alphaP_three_half_eq (by linarith)]
  have hden : 0 < (2 : ℝ) ^ q - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ q := Real.one_lt_rpow (by norm_num) (by linarith)
    linarith
  rw [one_lt_div hden]
  have hratio : (1 : ℝ) < (3 / 2 : ℝ) ^ (q - 2) := Real.one_lt_rpow (by norm_num) (by linarith)
  have h2q : (2 : ℝ) ^ q = 4 * (2 : ℝ) ^ (q - 2) := by
    conv_lhs => rw [show q = 2 + (q - 2) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have h3q : (3 : ℝ) ^ (q - 1) = 3 * (3 : ℝ) ^ (q - 2) := by
    conv_lhs => rw [show q - 1 = 1 + (q - 2) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      Real.rpow_one]
  rw [Real.div_rpow (by norm_num) (by norm_num)] at hratio
  have hgt : (2 : ℝ) ^ (q - 2) < (3 : ℝ) ^ (q - 2) :=
    (one_lt_div (Real.rpow_pos_of_pos (by norm_num) _)).mp hratio
  have h3_gt : (1 : ℝ) < (3 : ℝ) ^ (q - 2) := Real.one_lt_rpow (by norm_num) (by linarith)
  have h4_lt : (2 : ℝ) ^ q < (3 : ℝ) ^ (q - 1) + 1 := by
    -- Wait: check `4 * 2^{q-2} < 3 * 3^{q-2} + 1`!
    -- Even better: `2^q - 1 < 3^{q-1} ↔ (2/3)^q * 3 - 3^{1-q} < 1`?
    -- Check `q ↦ 3^{q-1} - 2^q + 1`: at `q = 2`, equals `3 - 4 + 1 = 0`!
    -- For `q > 2`, `(3/2)^q > (3/2)^2 = 9/4`, so `3^{q-1} = (1/3)*3^q > (3/4)*2^q`? No, check `(2/3)^{q-2} < 1`!
    -- Actually `3^{q-1} - 2^q + 1 > 0` for `q > 2` because:
    -- `3^{q-1} = 3 * 3^{q-2}`, `2^q = 4 * 2^{q-2}`, and `(3/2)^q = (9/4) * (3/2)^{q-2}` doesn't beat `4/3` at `q=2` unless we include `+ 1`!
    -- Exact 2-line proof via derivative of `g(t) = 3^{t-1} - 2^t + 1` on `[2, ∞)`!
    let g : ℝ → ℝ := fun t => (3 : ℝ) ^ (t - 1) - (2 : ℝ) ^ t + 1
    have hg2 : g 2 = 0 := by dsimp only [g]; norm_num
    have hderiv : ∀ t ∈ Set.Icc (2 : ℝ) q,
        HasDerivAt g ((3 : ℝ) ^ (t - 1) * Real.log 3 - (2 : ℝ) ^ t * Real.log 2) t := fun t _ => by
      have hd1 : HasDerivAt (fun x : ℝ => (3 : ℝ) ^ (x - 1)) ((3 : ℝ) ^ (t - 1) * Real.log 3) t := by
        have h := ((hasDerivAt_id t).sub_const 1).const_rpow (by norm_num : (0 : ℝ) < 3)
        convert h using 1
        · ext x; rfl
        · simp [id]; ring
      have hd2 : HasDerivAt (fun x : ℝ => (2 : ℝ) ^ x) ((2 : ℝ) ^ t * Real.log 2) t := by
        have h := (hasDerivAt_id t).const_rpow (by norm_num : (0 : ℝ) < 2)
        convert h using 1
        · ext x; rfl
        · simp [id]; ring
      simpa [g] using (hd1.sub hd2).add_const 1
    have hlog : 4 * Real.log 2 < 3 * Real.log 3 := by
      have h16 : (16 : ℝ) < 27 := by norm_num
      have hl := Real.log_lt_log (by norm_num) h16
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num,
          Real.log_pow, Real.log_pow] at hl
      push_cast at hl; exact hl
    have hstrict : StrictMonoOn g (Set.Icc (2 : ℝ) q) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 2 q)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
      have h2t : (2 : ℝ) ^ t = 4 * (2 : ℝ) ^ (t - 2) := by
        conv_lhs => rw [show t = 2 + (t - 2) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
      have h3t : (3 : ℝ) ^ (t - 1) = 3 * (3 : ℝ) ^ (t - 2) := by
        conv_lhs => rw [show t - 1 = 1 + (t - 2) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 3),
          Real.rpow_one]
      rw [h2t, h3t]
      have h2lt3 : (2 : ℝ) ^ (t - 2) ≤ (3 : ℝ) ^ (t - 2) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith [ht.1])
      have h2pos : 0 < (2 : ℝ) ^ (t - 2) := Real.rpow_pos_of_pos (by norm_num) _
      have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      nlinarith
    have hlt := hstrict ⟨le_rfl, hq.le⟩ ⟨hq.le, le_rfl⟩ hq
    dsimp only [g] at hlt hg2
    linarith
  linarith

/-- **Pillar 1, Theorem 2 (`theorem_supercritical_Lq_polynomial_times_alpha`):**
Elementary non-asymptotic supercritical `L^q` bound for EVERY `q ∈ (2, 3)` (Wave 257B Thm 2A):
there exists `C_q > 0` such that for all `m : ℕ`,
`syrLpPow 3 (1 / 2) q m ≤ C_q * ((m + 1 : ℝ)) ^ (2 * (q - 1)) * (alphaP 3 (1 / 2) q) ^ m`. -/
theorem theorem_supercritical_Lq_polynomial_times_alpha {q : ℝ} (hq2 : 2 < q) (hq3 : q < 3) :
    ∃ C_q : ℝ, 0 < C_q ∧ ∀ m : ℕ,
      syrLpPow 3 (1 / 2) q m ≤
        C_q * ((m + 1 : ℝ)) ^ (2 * (q - 1)) * (alphaP 3 (1 / 2) q) ^ m := by
  have hq_pos : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hq2_le : 2 ≤ q := hq2.le
  have hq_sub1 : 1 < q - 1 := by linarith
  have hα_gt1 : 1 < alphaP 3 (1 / 2) q := alphaP_three_half_gt_one hq2
  have hα_pos : 0 < alphaP 3 (1 / 2) q := by linarith
  have hα_eq : alphaP 3 (1 / 2) q = (3 : ℝ) ^ (q - 1) / ((2 : ℝ) ^ q - 1) :=
    alphaP_three_half_eq hq_pos
  set lam : ℝ := 5 / 4
  have hlam_pos : 0 < lam := by norm_num
  have hlam_gt1 : 1 < lam := by norm_num
  have hlam_lt2 : lam < 2 := by norm_num
  set r_lam : ℝ := lam ^ (-(1 / q))
  have hr_lam_pos : 0 < r_lam := Real.rpow_pos_of_pos hlam_pos _
  have hr_lam_lt1 : r_lam < 1 := by
    dsimp only [r_lam]
    rw [Real.rpow_neg hlam_pos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hlam_gt1 (by positivity))
  set C_tail : ℝ := (1 - r_lam)⁻¹ ^ q
  have hC_tail_pos : 0 < C_tail := Real.rpow_pos_of_pos (inv_pos.mpr (by linarith)) q
  set C_main : ℝ := (25 : ℝ) ^ (q - 1) * ((2 : ℝ) ^ (q - 1) * q + (2 : ℝ) ^ (q - 1))
  set C_exp : ℝ := C_tail * ((2 : ℝ) ^ (q - 1) * q + (2 : ℝ) ^ (q - 1))
  set C_q : ℝ := max 1 ((2 : ℝ) ^ (q - 1) * (C_main + C_exp))
  refine ⟨C_q, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro m
  cases m with
  | zero =>
    rw [syrLpPow_zero 3 half_pos_w258 half_lt_one_w258 q]
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one, pow_zero]
    exact le_max_left _ _
  | succ m' =>
    set m : ℕ := m' + 1
    have hm1 : 1 ≤ m := Nat.succ_pos m'
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    -- Define `X A = 3^{-m} ∑_y (h_m_slice m A y)^q`
    let X : ℕ → ℝ := fun A => ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (Syracuse3Adic.h_m_slice m A y) ^ q
    have hX_nn : ∀ A, 0 ≤ X A := fun A => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun y _ => Real.rpow_nonneg (Syracuse3Adic.h_m_slice_nonneg m A y) q)
    -- Step 1: Bound `S_0 := ∑'_{A} X A ≤ (2^{q-1} * q + 2^{q-1}) * m^{q-1} * α(q)^m`
    -- and `S_lam := ∑'_{A} lam^A * X A ≤ (2^{q-1} * q + 2^{q-1}) * m^{q-1} * 5^m`
    -- Unified helper for any `t ∈ [1, 5/4]`!
    have hmgf_bound : ∀ (t : ℝ), 1 ≤ t → t ≤ 5 / 4 →
        ∃ (B : ℝ), 0 < B ∧
          (t = 1 → B = alphaP 3 (1 / 2) q) ∧
          (t = 5 / 4 → B = 5) ∧
          Summable (fun A : ℕ => t ^ A * X A) ∧
          (∑' A : ℕ, t ^ A * X A) ≤
            ((2 : ℝ) ^ (q - 1) * q + (2 : ℝ) ^ (q - 1)) * (m : ℝ) ^ (q - 1) * B ^ m := by
      intro t ht1 ht54
      set s : ℝ := t * (2 : ℝ) ^ (-(q - 1))
      have hs_pos : 0 < s := by positivity
      have h2q1_gt2 : (2 : ℝ) < (2 : ℝ) ^ (q - 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ < (2 : ℝ) ^ (q - 1) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hq_sub1
      have hs_lt2 : s < 2 := by
        dsimp only [s]
        rw [Real.rpow_neg (by norm_num)]
        have hinv : ((2 : ℝ) ^ (q - 1))⁻¹ < 1 / 2 := by
          rw [one_div]; exact inv_strictAnti₀ (by norm_num) h2q1_gt2
        nlinarith
      have ht_lt2 : t < 2 := by linarith
      have hs_div : s / (2 - s) = t / ((2 : ℝ) ^ q - t) := by
        dsimp only [s]
        have h2q : (2 : ℝ) ^ q = 2 * (2 : ℝ) ^ (q - 1) := by
          conv_lhs => rw [show q = 1 + (q - 1) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            Real.rpow_one]
        have h2q1_ne : (2 : ℝ) ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        have hden1 : 2 - t * (2 : ℝ) ^ (-(q - 1)) ≠ 0 := by linarith [hs_lt2]
        have hden2 : (2 : ℝ) ^ q - t ≠ 0 := by
          have : (4 : ℝ) < (2 : ℝ) ^ q := by
            calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
              _ < (2 : ℝ) ^ q := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hq2
          linarith
        have hden1' : 2 - t * ((2 : ℝ) ^ (q - 1))⁻¹ ≠ 0 := by
          rwa [Real.rpow_neg (by norm_num)] at hden1
        have hden2' : 2 * (2 : ℝ) ^ (q - 1) - t ≠ 0 := by rwa [← h2q]
        rw [Real.rpow_neg (by norm_num), h2q]
        field_simp [h2q1_ne, hden1', hden2']
      -- Bound `(wordRbo u)^{q-1}` by `m^{q-2} * ∑_{i : Fin m} 3^{(q-1)i} * (2^{-(q-1)})^{prefixSum u i}`
      have hrbo_pow_le : ∀ u : Fin m → ℕ,
          (Syracuse3Adic.wordRbo u) ^ (q - 1) ≤
            (m : ℝ) ^ (q - 2) * ∑ i : Fin m,
              (3 : ℝ) ^ ((q - 1) * (i.val : ℝ)) * ((2 : ℝ) ^ (-(q - 1))) ^ Syracuse3Adic.prefixSum u i := by
        intro u
        have hrbo_eq : Syracuse3Adic.wordRbo u =
            ∑ i : Fin m, (3 : ℝ) ^ i.val * (2 : ℝ)⁻¹ ^ Syracuse3Adic.prefixSum u i := by
          unfold Syracuse3Adic.wordRbo Syracuse3Adic.wordC
          rw [Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          push_cast
          have hps := Syracuse3Adic.prefixSum_add_suffixSum u i
          rw [← hps, pow_add, mul_assoc]
          have hcan : (2 : ℝ) ^ Syracuse3Adic.suffixSum u i *
              ((2 : ℝ)⁻¹ ^ Syracuse3Adic.prefixSum u i * (2 : ℝ)⁻¹ ^ Syracuse3Adic.suffixSum u i) =
              (2 : ℝ)⁻¹ ^ Syracuse3Adic.prefixSum u i := by
            calc _ = ((2 : ℝ) ^ Syracuse3Adic.suffixSum u i * (2 : ℝ)⁻¹ ^ Syracuse3Adic.suffixSum u i) *
                      (2 : ℝ)⁻¹ ^ Syracuse3Adic.prefixSum u i := by ring
              _ = 1 * (2 : ℝ)⁻¹ ^ Syracuse3Adic.prefixSum u i := by rw [← mul_pow]; norm_num
              _ = _ := one_mul _
          rw [hcan]
        rw [hrbo_eq]
        have hhol := rpow_sum_le_card_rpow_mul_sum_rpow (s := (Finset.univ : Finset (Fin m)))
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm1⟩⟩)
          (f := fun i : Fin m => (3 : ℝ) ^ i.val * (2 : ℝ)⁻¹ ^ Syracuse3Adic.prefixSum u i)
          (fun i _ => by positivity) hq_sub1.le
        simp only [Finset.card_univ, Fintype.card_fin] at hhol
        have hexp_sub : q - 1 - 1 = q - 2 := by ring
        rw [hexp_sub] at hhol
        refine hhol.trans_eq ?_
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (3 : ℝ) i.val, ← Real.rpow_mul (by norm_num),
            mul_comm (i.val : ℝ) (q - 1),
            ← Real.rpow_natCast (2 : ℝ)⁻¹ _, ← Real.rpow_mul (by norm_num),
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (-(q - 1))) _, ← Real.rpow_mul (by norm_num)]
        congr 1; congr 1; ring
      -- Choose `B := if t = 1 then alphaP 3 (1/2) q else 5`
      set B : ℝ := if t = 1 then alphaP 3 (1 / 2) q else 5
      have hB_pos : 0 < B := by dsimp only [B]; split_ifs <;> linarith
      have hB_t1 : t = 1 → B = alphaP 3 (1 / 2) q := fun h => by dsimp only [B]; rw [ite_eq_left h]
      have hB_t54 : t = 5 / 4 → B = 5 := fun h => by dsimp only [B]; rw [ite_eq_right (by linarith)]
      have hB_ge_s : (3 : ℝ) ^ (q - 1) * (s / (2 - s)) ≤ B := by
        rw [hs_div]
        dsimp only [B]
        split_ifs with ht_eq
        · rw [ht_eq, hα_eq]; ring_nf; exact le_rfl
        · have h3q1 : (3 : ℝ) ^ (q - 1) ≤ 9 := by
            calc (3 : ℝ) ^ (q - 1) ≤ (3 : ℝ) ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 9 := by norm_num
          have h2q_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ q := by
            calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
              _ ≤ (2 : ℝ) ^ q := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq2.le
          have hfrac : t / ((2 : ℝ) ^ q - t) ≤ 5 / 11 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (q - 1)]
      have hB_ge_t : t / (2 - t) ≤ B := by
        dsimp only [B]
        split_ifs with ht_eq
        · rw [ht_eq]; norm_num; exact hα_gt1.le
        · have : t / (2 - t) ≤ 5 / 3 := by rw [div_le_iff₀ (by linarith)]; linarith
          linarith
      have hs_le1 : s ≤ 1 := by
        dsimp only [s]
        rw [Real.rpow_neg (by norm_num)]
        have hinv : ((2 : ℝ) ^ (q - 1))⁻¹ ≤ 1 / 2 := by
          rw [one_div]; exact (inv_strictAnti₀ (by norm_num) h2q1_gt2).le
        nlinarith
      have hs_div_le1' : s / (2 - s) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      have hB_ge1 : 1 ≤ B := by dsimp only [B]; split_ifs <;> linarith
      -- First prove summability and bound for `∑'_u wordWeight u * t^{wordSum u} * (wordRbo u)^{q-1}`
      have hsum_rbo_i : ∀ i : Fin m,
          Summable (fun u : Fin m → ℕ =>
            Syracuse3Adic.wordWeight u * s ^ Syracuse3Adic.prefixSum u i * t ^ Syracuse3Adic.suffixSum u i) ∧
          (∑' u : Fin m → ℕ,
            Syracuse3Adic.wordWeight u * s ^ Syracuse3Adic.prefixSum u i * t ^ Syracuse3Adic.suffixSum u i) =
            (s / (2 - s)) ^ (i.val + 1) * (t / (2 - t)) ^ (m - 1 - i.val) :=
        fun i => Syracuse3Adic.tsum_wordWeight_pow_prefix_suffix i hs_pos.le hs_lt2 (by linarith) ht_lt2
      have hsum_rbo :
          Summable (fun u : Fin m → ℕ =>
            Syracuse3Adic.wordWeight u * t ^ Syracuse3Adic.wordSum u * (Syracuse3Adic.wordRbo u) ^ (q - 1)) ∧
          (∑' u : Fin m → ℕ,
            Syracuse3Adic.wordWeight u * t ^ Syracuse3Adic.wordSum u * (Syracuse3Adic.wordRbo u) ^ (q - 1)) ≤
            (m : ℝ) ^ (q - 1) * B ^ m := by
        let G : (Fin m → ℕ) → ℝ := fun u =>
          (m : ℝ) ^ (q - 2) * ∑ i : Fin m,
            (3 : ℝ) ^ ((q - 1) * (i.val : ℝ)) *
              (Syracuse3Adic.wordWeight u * s ^ Syracuse3Adic.prefixSum u i * t ^ Syracuse3Adic.suffixSum u i)
        have hdom : ∀ u : Fin m → ℕ,
            Syracuse3Adic.wordWeight u * t ^ Syracuse3Adic.wordSum u * (Syracuse3Adic.wordRbo u) ^ (q - 1) ≤ G u := by
          intro u
          have h1 := mul_le_mul_of_nonneg_left (hrbo_pow_le u)
            (mul_nonneg (Syracuse3Adic.wordWeight_nonneg u)
              (pow_nonneg (by linarith : (0 : ℝ) ≤ t) (Syracuse3Adic.wordSum u)))
          refine h1.trans_eq ?_
          dsimp only [G]
          rw [mul_left_comm]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hps := Syracuse3Adic.prefixSum_add_suffixSum u i
          have hs_p : s ^ Syracuse3Adic.prefixSum u i =
              t ^ Syracuse3Adic.prefixSum u i * ((2 : ℝ) ^ (-(q - 1))) ^ Syracuse3Adic.prefixSum u i := by
            dsimp only [s]; rw [mul_pow]
          rw [← hps, pow_add t, hs_p]
          ring
        have hG_sum : Summable G := by
          dsimp only [G]
          apply Summable.mul_left
          apply summable_sum
          intro i _
          exact (hsum_rbo_i i).1.mul_left _
        have hf_sum : Summable (fun u : Fin m → ℕ =>
            Syracuse3Adic.wordWeight u * t ^ Syracuse3Adic.wordSum u * (Syracuse3Adic.wordRbo u) ^ (q - 1)) :=
          Summable.of_nonneg_of_le
            (fun u => mul_nonneg (mul_nonneg (Syracuse3Adic.wordWeight_nonneg u) (pow_nonneg (by linarith) _))
              (Real.rpow_nonneg (by unfold Syracuse3Adic.wordRbo; positivity) _))
            hdom hG_sum
        refine ⟨hf_sum, ?_⟩
        calc (∑' u : Fin m → ℕ,
              Syracuse3Adic.wordWeight u * t ^ Syracuse3Adic.wordSum u * (Syracuse3Adic.wordRbo u) ^ (q - 1))
            ≤ ∑' u : Fin m → ℕ, G u := Summable.tsum_le_tsum hdom hf_sum hG_sum
          _ = (m : ℝ) ^ (q - 2) * ∑ i : Fin m,
                (3 : ℝ) ^ ((q - 1) * (i.val : ℝ)) *
                  ((s / (2 - s)) ^ (i.val + 1) * (t / (2 - t)) ^ (m - 1 - i.val)) := by
              dsimp only [G]
              rw [tsum_mul_left, Summable.tsum_finsetSum fun i _ => (hsum_rbo_i i).1.mul_left _]
              congr 1; refine Finset.sum_congr rfl fun i _ => ?_
              rw [tsum_mul_left, (hsum_rbo_i i).2]
          _ ≤ (m : ℝ) ^ (q - 2) * ∑ _i : Fin m, B ^ m := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
              have h3i : (3 : ℝ) ^ ((q - 1) * (i.val : ℝ)) = ((3 : ℝ) ^ (q - 1)) ^ i.val := by
                rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
              rw [h3i, pow_succ (s / (2 - s)) i.val]
              have hle1 : ((3 : ℝ) ^ (q - 1)) ^ i.val * ((s / (2 - s)) ^ i.val * (s / (2 - s))) ≤
                  B ^ i.val * 1 := by
                have hprod : ((3 : ℝ) ^ (q - 1)) ^ i.val * (s / (2 - s)) ^ i.val =
                    ((3 : ℝ) ^ (q - 1) * (s / (2 - s))) ^ i.val := (mul_pow _ _ _).symm
                calc ((3 : ℝ) ^ (q - 1)) ^ i.val * ((s / (2 - s)) ^ i.val * (s / (2 - s)))
                    = ((3 : ℝ) ^ (q - 1) * (s / (2 - s))) ^ i.val * (s / (2 - s)) := by rw [← hprod]; ring
                  _ ≤ B ^ i.val * 1 := mul_le_mul (pow_le_pow_left₀ (by positivity) hB_ge_s _) hs_div_le1'
                      (by positivity) (pow_nonneg hB_pos.le _)
              have hle2 : (t / (2 - t)) ^ (m - 1 - i.val) ≤ B ^ (m - 1 - i.val) :=
                pow_le_pow_left₀ (by positivity) hB_ge_t _
              have hexp_le : i.val + (m - 1 - i.val) ≤ m := by omega
              calc ((3 : ℝ) ^ (q - 1)) ^ i.val *
                    ((s / (2 - s)) ^ i.val * (s / (2 - s)) * (t / (2 - t)) ^ (m - 1 - i.val))
                  = (((3 : ℝ) ^ (q - 1)) ^ i.val * ((s / (2 - s)) ^ i.val * (s / (2 - s)))) *
                      (t / (2 - t)) ^ (m - 1 - i.val) := by ring
                _ ≤ (B ^ i.val * 1) * B ^ (m - 1 - i.val) :=
                    mul_le_mul hle1 hle2 (by positivity) (by positivity)
                _ = B ^ (i.val + (m - 1 - i.val)) := by rw [mul_one, ← pow_add]
                _ ≤ B ^ m := pow_le_pow_right₀ hB_ge1 hexp_le
          _ = (m : ℝ) ^ (q - 1) * B ^ m := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  ← mul_assoc]
              congr 1
              conv_rhs => rw [show q - 1 = (q - 2) + 1 by ring, Real.rpow_add hm_pos, Real.rpow_one]
      -- Second term: `3^{(q-1)m} * ∑'_u wordWeight u * s^{wordSum u} ≤ B^m`
      have hsum_diag :
          Summable (fun u : Fin m → ℕ =>
            (3 : ℝ) ^ ((q - 1) * (m : ℝ)) * (Syracuse3Adic.wordWeight u * s ^ Syracuse3Adic.wordSum u)) ∧
          (∑' u : Fin m → ℕ,
            (3 : ℝ) ^ ((q - 1) * (m : ℝ)) * (Syracuse3Adic.wordWeight u * s ^ Syracuse3Adic.wordSum u)) ≤
            B ^ m := by
        have hs_m := Syracuse3Adic.summable_wordWeight_mul_pow (d := m) hs_pos.le hs_lt2
        refine ⟨hs_m.mul_left _, ?_⟩
        rw [tsum_mul_left, Syracuse3Adic.wordWeight_mgf hs_pos.le hs_lt2]
        have h3m : (3 : ℝ) ^ ((q - 1) * (m : ℝ)) = ((3 : ℝ) ^ (q - 1)) ^ m := by
          rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
        rw [h3m, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hB_ge_s m
      -- Slice-by-slice sum via `lemma_2_1_per_sum_ordering_Lq`
      have hslice_le : ∀ A : ℕ, t ^ A * X A ≤
          (2 : ℝ) ^ (q - 1) * q *
            (∑' u : Fin m → ℕ, if Syracuse3Adic.wordSum u = A
              then Syracuse3Adic.wordWeight u * t ^ Syracuse3Adic.wordSum u * (Syracuse3Adic.wordRbo u) ^ (q - 1)
              else 0) +
          (2 : ℝ) ^ (q - 1) *
            (∑' u : Fin m → ℕ, if Syracuse3Adic.wordSum u = A
              then (3 : ℝ) ^ ((q - 1) * (m : ℝ)) * (Syracuse3Adic.wordWeight u * s ^ Syracuse3Adic.wordSum u)
              else 0) := by
        intro A
        have h1 := mul_le_mul_of_nonneg_left (lemma_2_1_per_sum_ordering_Lq (m := m) (A := A) hq2_le)
          (pow_nonneg (by linarith : (0 : ℝ) ≤ t) A)
        refine h1.trans_eq ?_
        rw [mul_add]
        congr 1
        · rw [mul_left_comm, ← tsum_mul_left]
          congr 1; refine tsum_congr fun u => ?_
          split_ifs with hA
          · rw [hA]; ring
          · ring
        · have hcoef : t ^ A * ((3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A) ^ (q - 1) =
              (3 : ℝ) ^ ((q - 1) * (m : ℝ)) * s ^ A := by
            rw [Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_natCast (3 : ℝ) m, ← Real.rpow_mul (by norm_num),
                mul_comm (m : ℝ) (q - 1),
                ← Real.rpow_natCast (2 : ℝ)⁻¹ A, ← Real.rpow_mul (by norm_num),
                Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
            have hsA : s ^ A = t ^ A * (2 : ℝ) ^ (-((A : ℝ) * (q - 1))) := by
              dsimp only [s]
              rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(q - 1))) A,
                  ← Real.rpow_mul (by norm_num)]
              congr 1; congr 1; ring
            rw [hsA]; ring
          rw [mul_left_comm (t ^ A), mul_assoc ((2 : ℝ) ^ (q - 1)), ← tsum_mul_left, ← tsum_mul_left]
          congr 1; refine tsum_congr fun u => ?_
          split_ifs with hA
          · rw [hA]
            calc ((3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A) ^ (q - 1) *
                  (t ^ A * Syracuse3Adic.wordWeight u)
                = (t ^ A * ((3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A) ^ (q - 1)) *
                    Syracuse3Adic.wordWeight u := by ring
              _ = ((3 : ℝ) ^ ((q - 1) * (m : ℝ)) * s ^ A) * Syracuse3Adic.wordWeight u := by
                  rw [hcoef]
              _ = _ := by ring
          · ring
      -- Fiber-sum bound `∑'_A ∑'_u (if wordSum u = A then g u else 0) ≤ ∑'_u g u`
      have hfiber_tsum : ∀ (g : (Fin m → ℕ) → ℝ), (∀ u, 0 ≤ g u) → Summable g →
          Summable (fun A : ℕ => ∑' u : Fin m → ℕ, if Syracuse3Adic.wordSum u = A then g u else 0) ∧
          (∑' A : ℕ, ∑' u : Fin m → ℕ, if Syracuse3Adic.wordSum u = A then g u else 0) ≤ ∑' u, g u := by
        intro g hg_nn hg_sum
        have hpart_le : ∀ sA : Finset ℕ,
            ∑ A ∈ sA, (∑' u : Fin m → ℕ, if Syracuse3Adic.wordSum u = A then g u else 0) ≤ ∑' u, g u := by
          intro sA
          have hfin : ∀ A ∈ sA,
              (∑' u : Fin m → ℕ, if Syracuse3Adic.wordSum u = A then g u else 0) =
                ∑ u ∈ Syracuse3Adic.sumWords m A, g u := fun A _ => by
            rw [tsum_eq_sum (s := Syracuse3Adic.sumWordBox m A) fun u hu =>
              ite_eq_right fun h => hu (Syracuse3Adic.mem_sumWordBox_of_wordSum_le h.le),
              ← Finset.sum_filter]
            rfl
          rw [Finset.sum_congr rfl hfin]
          have hdisj : Set.PairwiseDisjoint (↑sA : Set ℕ) (Syracuse3Adic.sumWords m) := by
            intro A₁ _ A₂ _ hne
            show Disjoint (Syracuse3Adic.sumWords m A₁) (Syracuse3Adic.sumWords m A₂)
            rw [Finset.disjoint_left]
            intro u h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          rw [← Finset.sum_biUnion hdisj]
          exact Summable.sum_le_tsum _ (fun u _ => hg_nn u) hg_sum
        have hsumm : Summable (fun A : ℕ => ∑' u : Fin m → ℕ, if Syracuse3Adic.wordSum u = A then g u else 0) :=
          summable_of_sum_le (fun A => tsum_nonneg fun u => by split_ifs <;> [exact hg_nn u; exact le_rfl]) hpart_le
        exact ⟨hsumm, hsumm.tsum_le_of_sum_le hpart_le⟩
      have hf1 := hfiber_tsum _ (fun u => mul_nonneg (mul_nonneg (Syracuse3Adic.wordWeight_nonneg u)
        (pow_nonneg (by linarith) _)) (Real.rpow_nonneg (by unfold Syracuse3Adic.wordRbo; positivity) _))
        hsum_rbo.1
      have hf2 := hfiber_tsum _ (fun u => mul_nonneg (by positivity)
        (mul_nonneg (Syracuse3Adic.wordWeight_nonneg u) (pow_nonneg hs_pos.le _))) hsum_diag.1
      have hdom_sum : Summable (fun A : ℕ =>
          (2 : ℝ) ^ (q - 1) * q *
            (∑' u : Fin m → ℕ, if Syracuse3Adic.wordSum u = A
              then Syracuse3Adic.wordWeight u * t ^ Syracuse3Adic.wordSum u * (Syracuse3Adic.wordRbo u) ^ (q - 1)
              else 0) +
          (2 : ℝ) ^ (q - 1) *
            (∑' u : Fin m → ℕ, if Syracuse3Adic.wordSum u = A
              then (3 : ℝ) ^ ((q - 1) * (m : ℝ)) * (Syracuse3Adic.wordWeight u * s ^ Syracuse3Adic.wordSum u)
              else 0)) :=
        (hf1.1.mul_left _).add (hf2.1.mul_left _)
      have htX_sum : Summable (fun A : ℕ => t ^ A * X A) :=
        Summable.of_nonneg_of_le (fun A => mul_nonneg (pow_nonneg (by linarith) A) (hX_nn A))
          hslice_le hdom_sum
      refine ⟨B, hB_pos, hB_t1, hB_t54, htX_sum, ?_⟩
      calc (∑' A : ℕ, t ^ A * X A)
          ≤ ∑' A : ℕ, ((2 : ℝ) ^ (q - 1) * q * _ + (2 : ℝ) ^ (q - 1) * _) :=
            Summable.tsum_le_tsum hslice_le htX_sum hdom_sum
        _ ≤ (2 : ℝ) ^ (q - 1) * q * (∑' u, Syracuse3Adic.wordWeight u * t ^ Syracuse3Adic.wordSum u *
              (Syracuse3Adic.wordRbo u) ^ (q - 1)) +
            (2 : ℝ) ^ (q - 1) * (∑' u, (3 : ℝ) ^ ((q - 1) * (m : ℝ)) *
              (Syracuse3Adic.wordWeight u * s ^ Syracuse3Adic.wordSum u)) := by
            rw [Summable.tsum_add (hf1.1.mul_left _) (hf2.1.mul_left _),
                tsum_mul_left, tsum_mul_left]
            exact add_le_add (mul_le_mul_of_nonneg_left hf1.2 (by positivity))
              (mul_le_mul_of_nonneg_left hf2.2 (by positivity))
        _ ≤ (2 : ℝ) ^ (q - 1) * q * ((m : ℝ) ^ (q - 1) * B ^ m) +
            (2 : ℝ) ^ (q - 1) * ((m : ℝ) ^ (q - 1) * B ^ m) := by
            have hm_ge1_rpow : (1 : ℝ) ≤ (m : ℝ) ^ (q - 1) := Real.one_le_rpow hm_ge1 (by linarith)
            have hB_le : B ^ m ≤ (m : ℝ) ^ (q - 1) * B ^ m := by
              nlinarith [pow_nonneg hB_pos.le m, hm_ge1_rpow]
            have h2 := hsum_diag.2.trans hB_le
            exact add_le_add (mul_le_mul_of_nonneg_left hsum_rbo.2 (by positivity))
              (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = ((2 : ℝ) ^ (q - 1) * q + (2 : ℝ) ^ (q - 1)) * (m : ℝ) ^ (q - 1) * B ^ m := by ring
    obtain ⟨B0, _, hB0_eq, _, hS0_sum, hS0_le⟩ := hmgf_bound 1 le_rfl (by norm_num)
    rw [hB0_eq rfl] at hS0_le
    simp only [one_pow, one_mul] at hS0_sum hS0_le
    obtain ⟨B1, _, _, hB1_eq, hS1_sum, hS1_le⟩ := hmgf_bound (5 / 4) (by norm_num) le_rfl
    rw [hB1_eq rfl] at hS1_le
    -- Step 2: Split `∑_{A ≤ N} (X A)^{1/q}` at `25 * m` into `I_1 + I_2`
    set S0 : ℝ := ∑' A : ℕ, X A
    set S1 : ℝ := ∑' A : ℕ, lam ^ A * X A
    have hS0_nn : 0 ≤ S0 := tsum_nonneg hX_nn
    have hS1_nn : 0 ≤ S1 := tsum_nonneg fun A => mul_nonneg (pow_nonneg hlam_pos.le A) (hX_nn A)
    set I1 : ℝ := ∑ A ∈ Finset.Icc m (25 * m), (X A) ^ (1 / q)
    set I2 : ℝ := S1 ^ (1 / q) * (r_lam ^ (25 * m) * (1 - r_lam)⁻¹)
    have hI1_nn : 0 ≤ I1 := Finset.sum_nonneg fun A _ => Real.rpow_nonneg (hX_nn A) _
    have hI2_nn : 0 ≤ I2 := mul_nonneg (Real.rpow_nonneg hS1_nn _)
      (mul_nonneg (pow_nonneg hr_lam_pos.le _) (inv_nonneg.mpr (by linarith)))
    -- Bound every partial sum `∑_{A < N} (X A)^{1/q} ≤ I1 + I2`
    have hpartial_le : ∀ N : ℕ, ∑ A ∈ Finset.range N, (X A) ^ (1 / q) ≤ I1 + I2 := by
      intro N
      have hX_zero : ∀ A < m, (X A) ^ (1 / q) = 0 := fun A hA => by
        have h0 : X A = 0 := by
          dsimp only [X]
          simp [Syracuse3Adic.h_m_slice_eq_zero_of_lt hA, Real.zero_rpow hq_pos.ne']
        rw [h0, Real.zero_rpow (by positivity)]
      have hsplit : ∑ A ∈ Finset.range N, (X A) ^ (1 / q) ≤
          (∑ A ∈ Finset.Icc m (25 * m), (X A) ^ (1 / q)) +
          (∑ A ∈ (Finset.range N).filter (fun A => 25 * m < A), (X A) ^ (1 / q)) := by
        have hsub : (Finset.range N).filter (fun A => m ≤ A) ⊆
            Finset.Icc m (25 * m) ∪ (Finset.range N).filter (fun A => 25 * m < A) := by
          intro A hA
          rw [Finset.mem_filter] at hA
          rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_filter]
          by_cases hle : A ≤ 25 * m
          · exact Or.inl ⟨hA.2, hle⟩
          · exact Or.inr ⟨hA.1, by omega⟩
        have hfilt : ∑ A ∈ Finset.range N, (X A) ^ (1 / q) =
            ∑ A ∈ (Finset.range N).filter (fun A => m ≤ A), (X A) ^ (1 / q) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun A _ => ?_
          by_cases hA : m ≤ A
          · rw [ite_eq_left hA]
          · rw [ite_eq_right hA]; exact hX_zero A (by omega)
        rw [hfilt]
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun A _ _ => Real.rpow_nonneg (hX_nn A) (1 / q))
        have hunion := Finset.sum_union_inter
          (s₁ := Finset.Icc m (25 * m))
          (s₂ := (Finset.range N).filter (fun A => 25 * m < A))
          (f := fun A => (X A) ^ (1 / q))
        have hinter : 0 ≤ ∑ A ∈ (Finset.Icc m (25 * m) ∩ (Finset.range N).filter (fun A => 25 * m < A)),
            (X A) ^ (1 / q) := Finset.sum_nonneg fun A _ => Real.rpow_nonneg (hX_nn A) _
        linarith
      refine hsplit.trans (add_le_add le_rfl ?_)
      -- Bound tail `A > 25 * m` using `X A ≤ lam^{-A} * S1`
      have hterm : ∀ A : ℕ, 25 * m < A → (X A) ^ (1 / q) ≤ S1 ^ (1 / q) * r_lam ^ A := by
        intro A _
        have hle : lam ^ A * X A ≤ S1 := hS1_sum.le_tsum A fun B _ =>
          mul_nonneg (pow_nonneg hlam_pos.le B) (hX_nn B)
        have hXA : X A ≤ S1 * (lam ^ A)⁻¹ := by
          have h1 := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (pow_nonneg hlam_pos.le A))
          have hcan : lam ^ A * X A * (lam ^ A)⁻¹ = X A := by
            have hne : lam ^ A ≠ 0 := (pow_pos hlam_pos A).ne'
            field_simp [hne]
          linarith
        have hrp := Real.rpow_le_rpow (hX_nn A) hXA (by positivity : (0 : ℝ) ≤ 1 / q)
        refine hrp.trans_eq ?_
        rw [Real.mul_rpow hS1_nn (inv_nonneg.mpr (pow_nonneg hlam_pos.le A)),
            Real.inv_rpow (pow_nonneg hlam_pos.le A), ← Real.rpow_neg (pow_nonneg hlam_pos.le A),
            ← Real.rpow_natCast lam A, ← Real.rpow_mul hlam_pos.le,
            mul_comm (A : ℝ) (-(1 / q)), Real.rpow_mul hlam_pos.le, Real.rpow_natCast]
      calc ∑ A ∈ (Finset.range N).filter (fun A => 25 * m < A), (X A) ^ (1 / q)
          ≤ ∑ A ∈ (Finset.range N).filter (fun A => 25 * m < A), S1 ^ (1 / q) * r_lam ^ A :=
            Finset.sum_le_sum fun A hA => hterm A (Finset.mem_filter.mp hA).2
        _ = S1 ^ (1 / q) * ∑ A ∈ (Finset.range N).filter (fun A => 25 * m < A), r_lam ^ A :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ S1 ^ (1 / q) * (r_lam ^ (25 * m) * (1 - r_lam)⁻¹) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hS1_nn _)
            have hgeom : ∑' k : ℕ, r_lam ^ (25 * m + k) = r_lam ^ (25 * m) * (1 - r_lam)⁻¹ := by
              simp_rw [pow_add]
              rw [tsum_mul_left, tsum_geometric_of_lt_one hr_lam_pos.le hr_lam_lt1]
            rw [← hgeom]
            have hsub_sum : ∑ A ∈ (Finset.range N).filter (fun A => 25 * m < A), r_lam ^ A ≤
                ∑ k ∈ Finset.range N, r_lam ^ (25 * m + k) := by
              have himg : ∑ A ∈ (Finset.range N).filter (fun A => 25 * m < A), r_lam ^ A =
                  ∑ k ∈ ((Finset.range N).filter (fun A => 25 * m < A)).image (fun A => A - 25 * m),
                    r_lam ^ (25 * m + k) := by
                rw [Finset.sum_image]
                · refine Finset.sum_congr rfl fun A hA => ?_
                  have hA' := (Finset.mem_filter.mp hA).2
                  congr 1; omega
                · intro A hA B hB heq
                  have hA' := (Finset.mem_filter.mp hA).2
                  have hB' := (Finset.mem_filter.mp hB).2
                  dsimp only at heq; omega
              rw [himg]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg hr_lam_pos.le _)
              intro k hk
              obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hk
              have hAN := Finset.mem_range.mp (Finset.mem_filter.mp hA).1
              exact Finset.mem_range.mpr (by omega)
            exact hsub_sum.trans (Summable.sum_le_tsum (Finset.range N)
              (fun k _ => pow_nonneg hr_lam_pos.le _)
              ((summable_geometric_of_lt_one hr_lam_pos.le hr_lam_lt1).mul_left _ |>.congr fun k => by
                rw [pow_add]))
    -- Step 3: Pass `N → ∞` on finite `ZMod (3^m)` to get `(syrLpPow 3 (1/2) q m)^{1/q} ≤ I1 + I2`
    have hnorm_le : (syrLpPow 3 (1 / 2) q m) ^ (1 / q) ≤ I1 + I2 := by
      rw [syrLpPow_eq_avg_density_rpow 3 half_pos_w258 half_lt_one_w258 m]
      simp_rw [syrDensity_three_half_eq_h_m]
      have htend_y : ∀ y : ZMod (3 ^ m),
          Tendsto (fun N : ℕ => ∑ A ∈ Finset.range N, Syracuse3Adic.h_m_slice m A y)
            atTop (nhds (Syracuse3Adic.h_m m y)) := fun y => by
        have h := Syracuse3Adic.summable_and_tsum_h_m_slice m y
        rw [← h.2]
        exact h.1.hasSum.tendsto_sum_nat
      have htend_sum : ∀ (S : Finset (ZMod (3 ^ m))),
          Tendsto (fun N : ℕ => ∑ y ∈ S, (∑ A ∈ Finset.range N, Syracuse3Adic.h_m_slice m A y) ^ q)
            atTop (nhds (∑ y ∈ S, (Syracuse3Adic.h_m m y) ^ q)) := fun S => by
        induction S using Finset.induction_on with
        | empty => simp
        | insert y S hy ih =>
          simp_rw [Finset.sum_insert hy]
          exact (((Real.continuous_rpow_const hq_pos.le).tendsto _).comp (htend_y y)).add ih
      have htend : Tendsto (fun N : ℕ =>
          (((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m),
            (∑ A ∈ Finset.range N, Syracuse3Adic.h_m_slice m A y) ^ q) ^ (1 / q))
          atTop (nhds ((((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (Syracuse3Adic.h_m m y) ^ q) ^ (1 / q))) :=
        ((Real.continuous_rpow_const (by positivity)).tendsto _).comp ((htend_sum Finset.univ).const_mul _)
      refine le_of_tendsto htend (Eventually.of_forall fun N => ?_)
      have hfactor : (((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m),
            (∑ A ∈ Finset.range N, Syracuse3Adic.h_m_slice m A y) ^ q) ^ (1 / q) =
          (((3 : ℝ) ^ m)⁻¹) ^ (1 / q) *
            (∑ y : ZMod (3 ^ m), (∑ A ∈ Finset.range N, Syracuse3Adic.h_m_slice m A y) ^ q) ^ (1 / q) :=
        Real.mul_rpow (by positivity) (Finset.sum_nonneg fun y _ =>
          Real.rpow_nonneg (Finset.sum_nonneg fun A _ => Syracuse3Adic.h_m_slice_nonneg m A y) q)
      rw [hfactor]
      have hmink := finset_lp_sum_le hq1 (Finset.range N) (fun A y => Syracuse3Adic.h_m_slice m A y)
        (fun A _ y => Syracuse3Adic.h_m_slice_nonneg m A y)
      calc (((3 : ℝ) ^ m)⁻¹) ^ (1 / q) *
              (∑ y : ZMod (3 ^ m), (∑ A ∈ Finset.range N, Syracuse3Adic.h_m_slice m A y) ^ q) ^ (1 / q)
          ≤ (((3 : ℝ) ^ m)⁻¹) ^ (1 / q) *
              ∑ A ∈ Finset.range N, (∑ y : ZMod (3 ^ m), (Syracuse3Adic.h_m_slice m A y) ^ q) ^ (1 / q) :=
            mul_le_mul_of_nonneg_left hmink (by positivity)
        _ = ∑ A ∈ Finset.range N, (X A) ^ (1 / q) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [← Real.mul_rpow (by positivity) (Finset.sum_nonneg fun y _ =>
              Real.rpow_nonneg (Syracuse3Adic.h_m_slice_nonneg m A y) q)]
        _ ≤ I1 + I2 := hpartial_le N
    -- Step 4: Raise to power `q` and bound `I1^q` and `I2^q`
    have hpow_le : syrLpPow 3 (1 / 2) q m ≤ (2 : ℝ) ^ (q - 1) * (I1 ^ q + I2 ^ q) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (syrLpPow_nonneg 3 half_pos_w258 half_lt_one_w258 q m) _)
        hnorm_le hq_pos.le
      rw [← Real.rpow_mul (syrLpPow_nonneg 3 half_pos_w258 half_lt_one_w258 q m),
          one_div_mul_cancel hq_pos.ne', Real.rpow_one] at h1
      exact h1.trans (add_rpow_le_two_rpow hI1_nn hI2_nn hq1)
    have hI1_pow : I1 ^ q ≤ C_main * (m : ℝ) ^ (2 * (q - 1)) * (alphaP 3 (1 / 2) q) ^ m := by
      have hcard : (Finset.Icc m (25 * m)).card ≤ 25 * m := by
        rw [Nat.card_Icc]; omega
      have hne : (Finset.Icc m (25 * m)).Nonempty := ⟨m, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      have hhol := rpow_sum_le_card_rpow_mul_sum_rpow hne (f := fun A => (X A) ^ (1 / q))
        (fun A _ => Real.rpow_nonneg (hX_nn A) _) hq1
      have hsimp : ∀ A ∈ Finset.Icc m (25 * m), ((X A) ^ (1 / q)) ^ q = X A := fun A _ => by
        rw [← Real.rpow_mul (hX_nn A), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      rw [Finset.sum_congr rfl hsimp] at hhol
      have hsum_le_S0 : ∑ A ∈ Finset.Icc m (25 * m), X A ≤ S0 :=
        Summable.sum_le_tsum _ (fun A _ => hX_nn A) hS0_sum
      have hcard_rpow : ((Finset.Icc m (25 * m)).card : ℝ) ^ (q - 1) ≤ (25 : ℝ) ^ (q - 1) * (m : ℝ) ^ (q - 1) := by
        rw [← Real.mul_rpow (by norm_num) hm_pos.le]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hcard) (by linarith)
      calc I1 ^ q
          ≤ ((Finset.Icc m (25 * m)).card : ℝ) ^ (q - 1) * ∑ A ∈ Finset.Icc m (25 * m), X A := hhol
        _ ≤ ((25 : ℝ) ^ (q - 1) * (m : ℝ) ^ (q - 1)) * S0 :=
            mul_le_mul hcard_rpow hsum_le_S0 (Finset.sum_nonneg fun A _ => hX_nn A) (by positivity)
        _ ≤ ((25 : ℝ) ^ (q - 1) * (m : ℝ) ^ (q - 1)) *
              (((2 : ℝ) ^ (q - 1) * q + (2 : ℝ) ^ (q - 1)) * (m : ℝ) ^ (q - 1) * (alphaP 3 (1 / 2) q) ^ m) :=
            mul_le_mul_of_nonneg_left hS0_le (by positivity)
        _ = C_main * ((m : ℝ) ^ (q - 1) * (m : ℝ) ^ (q - 1)) * (alphaP 3 (1 / 2) q) ^ m := by
            dsimp only [C_main]; ring
        _ = C_main * (m : ℝ) ^ (2 * (q - 1)) * (alphaP 3 (1 / 2) q) ^ m := by
            rw [← Real.rpow_add hm_pos, show (q - 1) + (q - 1) = 2 * (q - 1) by ring]
    have hI2_pow : I2 ^ q ≤ C_exp * (m : ℝ) ^ (2 * (q - 1)) * (alphaP 3 (1 / 2) q) ^ m := by
      have hr_pow : (r_lam ^ (25 * m)) ^ q = ((4 / 5 : ℝ) ^ 25) ^ m := by
        dsimp only [r_lam]
        rw [← Real.rpow_natCast _ (25 * m), ← Real.rpow_mul hlam_pos.le,
            ← Real.rpow_mul hlam_pos.le,
            show -(1 / q) * ((25 * m : ℕ) : ℝ) * q = -(((25 * m : ℕ) : ℝ)) by field_simp [hq_pos.ne'],
            Real.rpow_neg hlam_pos.le, Real.rpow_natCast, ← inv_pow,
            show lam⁻¹ = (4 / 5 : ℝ) by dsimp only [lam]; norm_num, pow_mul]
      have hdecay : ((4 / 5 : ℝ) ^ 25) * 5 ≤ 1 := by norm_num
      have hI2_eq : I2 ^ q = C_tail * (S1 * ((4 / 5 : ℝ) ^ 25) ^ m) := by
        dsimp only [I2, C_tail]
        rw [Real.mul_rpow (Real.rpow_nonneg hS1_nn _) (by positivity),
            Real.mul_rpow (pow_nonneg hr_lam_pos.le _) (inv_nonneg.mpr (by linarith)),
            ← Real.rpow_mul hS1_nn, one_div_mul_cancel hq_pos.ne', Real.rpow_one, hr_pow]
        ring
      rw [hI2_eq]
      have hprod_le : (((4 / 5 : ℝ) ^ 25) ^ m) * (5 : ℝ) ^ m ≤ (alphaP 3 (1 / 2) q) ^ m := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (hdecay.trans hα_gt1.le) m
      have hm_le : (m : ℝ) ^ (q - 1) ≤ (m : ℝ) ^ (2 * (q - 1)) :=
        Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
      calc C_tail * (S1 * ((4 / 5 : ℝ) ^ 25) ^ m)
          ≤ C_tail * ((((2 : ℝ) ^ (q - 1) * q + (2 : ℝ) ^ (q - 1)) * (m : ℝ) ^ (q - 1) * (5 : ℝ) ^ m) *
              ((4 / 5 : ℝ) ^ 25) ^ m) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS1_le (by positivity)) hC_tail_pos.le
        _ = C_exp * (m : ℝ) ^ (q - 1) * (((4 / 5 : ℝ) ^ 25) ^ m * (5 : ℝ) ^ m) := by
            dsimp only [C_exp]; ring
        _ ≤ C_exp * (m : ℝ) ^ (2 * (q - 1)) * (alphaP 3 (1 / 2) q) ^ m :=
            mul_le_mul (mul_le_mul_of_nonneg_left hm_le (by positivity)) hprod_le (by positivity) (by positivity)
    have hm_succ : (m : ℝ) ^ (2 * (q - 1)) ≤ ((m + 1 : ℝ)) ^ (2 * (q - 1)) :=
      Real.rpow_le_rpow hm_pos.le (by linarith) (by linarith)
    calc syrLpPow 3 (1 / 2) q m
        ≤ (2 : ℝ) ^ (q - 1) * (C_main * (m : ℝ) ^ (2 * (q - 1)) * (alphaP 3 (1 / 2) q) ^ m +
            C_exp * (m : ℝ) ^ (2 * (q - 1)) * (alphaP 3 (1 / 2) q) ^ m) :=
          hpow_le.trans (mul_le_mul_of_nonneg_left (add_le_add hI1_pow hI2_pow) (by positivity))
      _ = ((2 : ℝ) ^ (q - 1) * (C_main + C_exp)) * (m : ℝ) ^ (2 * (q - 1)) * (alphaP 3 (1 / 2) q) ^ m := by ring
      _ ≤ C_q * ((m + 1 : ℝ)) ^ (2 * (q - 1)) * (alphaP 3 (1 / 2) q) ^ m :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (le_max_right _ _) hm_succ (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le)
            (pow_nonneg hα_pos.le m)

/-! ### Pillar 1, Theorem 3: Multifractal Truncation & Exact Goldie Constant Lower Bound -/

/-- Goldie drift constant `μ = log 3 - (4 / 3) * log 2 > 0`. -/
noncomputable def goldieMu : ℝ :=
  Real.log 3 - (4 / 3 : ℝ) * Real.log 2

lemma goldieMu_pos : 0 < goldieMu := by
  unfold goldieMu
  have h : (16 : ℝ) < 27 := by norm_num
  have hl := Real.log_lt_log (by norm_num) h
  rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num,
      Real.log_pow, Real.log_pow] at hl
  push_cast at hl; linarith

/-- Convex truncation `φ_T(x) = min(x, T)^2 + 2 T (x - T)_+`. -/
noncomputable def convexTrunc (T x : ℝ) : ℝ :=
  (min x T) ^ 2 + 2 * T * max (x - T) 0

lemma convexTrunc_ge_sq_indicator {T x : ℝ} (hT : 0 ≤ T) (_hx : 0 ≤ x) :
    (if x ≤ T then x ^ 2 else 0) ≤ convexTrunc T x := by
  unfold convexTrunc
  by_cases h : x ≤ T
  · rw [ite_eq_left h, min_eq_left h, max_eq_right (by linarith), mul_zero, add_zero]
  · rw [ite_eq_right h]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (le_max_right _ _))

/-- Exact integral identity for the convex truncation:
for `x ≥ 0` and `T ≥ 0`, `φ_T(x) = ∫ c in (0 : ℝ)..T, 2 * max (x - c) 0`. -/
lemma convexTrunc_eq_intervalIntegral {T x : ℝ} (hT : 0 ≤ T) (hx : 0 ≤ x) :
    convexTrunc T x = ∫ c in (0 : ℝ)..T, 2 * max (x - c) 0 := by
  unfold convexTrunc
  by_cases hxT : x ≤ T
  · rw [min_eq_left hxT, max_eq_right (by linarith), mul_zero, add_zero]
    have hcont : Continuous (fun c : ℝ => 2 * max (x - c) 0) :=
      continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const)
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x T)]
    have h1 : ∫ c in (0 : ℝ)..x, 2 * max (x - c) 0 = x ^ 2 := by
      have hcongr : Set.EqOn (fun c : ℝ => 2 * max (x - c) 0) (fun c : ℝ => 2 * (x - c)) (Set.uIcc 0 x) := by
        intro c hc
        rw [Set.uIcc_of_le hx] at hc
        simp [max_eq_left (by linarith [hc.2] : 0 ≤ x - c)]
      rw [intervalIntegral.integral_congr hcongr]
      have hderiv : ∀ c ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (fun t : ℝ => -(x - t) ^ 2) (2 * (x - c)) c := fun c _ => by
        have hd1 : HasDerivAt (fun t : ℝ => x - t) (-1) c := by
          have h := (hasDerivAt_const c x).sub (hasDerivAt_id c)
          convert h using 1
          · ext t; rfl
          · simp
        convert (hd1.pow 2).neg using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 x)]
      ring
    have h2 : ∫ c in x..T, 2 * max (x - c) 0 = 0 := by
      have hcongr : Set.EqOn (fun c : ℝ => 2 * max (x - c) 0) (fun _ => (0 : ℝ)) (Set.uIcc x T) := by
        intro c hc
        rw [Set.uIcc_of_le hxT] at hc
        simp [max_eq_right (by linarith [hc.1] : x - c ≤ 0)]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    rw [h1, h2, add_zero]
  · push Not at hxT
    rw [min_eq_right hxT.le, max_eq_left (by linarith)]
    have hcongr : Set.EqOn (fun c : ℝ => 2 * max (x - c) 0) (fun c : ℝ => 2 * (x - c)) (Set.uIcc 0 T) := by
      intro c hc
      rw [Set.uIcc_of_le hT] at hc
      simp [max_eq_left (by linarith [hc.2] : 0 ≤ x - c)]
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ c ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun t : ℝ => 2 * x * t - t ^ 2) (2 * (x - c)) c := fun c _ => by
      have hd1 : HasDerivAt (fun t : ℝ => 2 * x * t) (2 * x) c := by
        simpa using (hasDerivAt_id c).const_mul (2 * x)
      have hd2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * c) c := by
        convert hasDerivAt_pow 2 c using 1; ring
      convert hd1.sub hd2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 T)]
    ring

/-- Quadratic Taylor upper bound on `log (alphaP 3 (1 / 2) (2 + η))` for `η ∈ (0, 1]`:
`log (alphaP 3 (1 / 2) (2 + η)) ≤ goldieMu * η + (11 / 100) * η^2`. -/
lemma log_alphaP_three_half_quadratic_bound {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Real.log (alphaP 3 (1 / 2) (2 + η)) ≤ goldieMu * η + (11 / 100 : ℝ) * η ^ 2 := by
  -- Define `f(t) = (1 + t) log 3 - log (2^{2+t} - 1)` on `[0, 1]`; `f(0) = 0`, `f'(0) = goldieMu`, `f''(t) ≤ 22/100`.
  let g : ℝ → ℝ := fun t =>
    goldieMu * t + (11 / 100 : ℝ) * t ^ 2 -
      ((1 + t) * Real.log 3 - Real.log ((2 : ℝ) ^ (2 + t) - 1))
  have hg_eq : g η = goldieMu * η + (11 / 100 : ℝ) * η ^ 2 - Real.log (alphaP 3 (1 / 2) (2 + η)) := by
    dsimp only [g]
    rw [alphaP_three_half_eq (by linarith),
        Real.log_div (Real.rpow_pos_of_pos (by norm_num) _).ne'
          (by have : (1 : ℝ) < (2 : ℝ) ^ (2 + η) := Real.one_lt_rpow (by norm_num) (by linarith); linarith),
        Real.log_rpow (by norm_num), show 2 + η - 1 = 1 + η by ring]
  suffices h : 0 ≤ g η by linarith [hg_eq]
  have hg0 : g 0 = 0 := by
    dsimp only [g]; norm_num
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g
        (goldieMu + (22 / 100 : ℝ) * t -
          (Real.log 3 - ((2 : ℝ) ^ (2 + t) * Real.log 2) / ((2 : ℝ) ^ (2 + t) - 1))) t := fun t ht => by
    have h2t_gt1 : (1 : ℝ) < (2 : ℝ) ^ (2 + t) := Real.one_lt_rpow (by norm_num) (by linarith [ht.1])
    have hd1 : HasDerivAt (fun x : ℝ => goldieMu * x + (11 / 100 : ℝ) * x ^ 2)
        (goldieMu + (22 / 100 : ℝ) * t) t := by
      have ha : HasDerivAt (fun x : ℝ => goldieMu * x) goldieMu t := by
        simpa using (hasDerivAt_id t).const_mul goldieMu
      have hb : HasDerivAt (fun x : ℝ => (11 / 100 : ℝ) * x ^ 2) ((22 / 100 : ℝ) * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul (11 / 100 : ℝ) using 1; ring
      exact ha.add hb
    have hd2 : HasDerivAt (fun x : ℝ => (1 + x) * Real.log 3) (Real.log 3) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).mul_const (Real.log 3)
    have hd_pow : HasDerivAt (fun x : ℝ => (2 : ℝ) ^ (2 + x) - 1) ((2 : ℝ) ^ (2 + t) * Real.log 2) t := by
      have h1 : HasDerivAt (fun x : ℝ => (2 : ℝ) ^ (2 + x)) ((2 : ℝ) ^ (2 + t) * Real.log 2) t := by
        have h := ((hasDerivAt_const t (2 : ℝ)).add (hasDerivAt_id t)).const_rpow (by norm_num : (0 : ℝ) < 2)
        convert h using 1
        · ext x; rfl
        · simp [id]; ring
      exact h1.sub_const 1
    have hd3 : HasDerivAt (fun x : ℝ => Real.log ((2 : ℝ) ^ (2 + x) - 1))
        (((2 : ℝ) ^ (2 + t) * Real.log 2) / ((2 : ℝ) ^ (2 + t) - 1)) t :=
      hd_pow.log (by linarith)
    exact hd1.sub (hd2.sub hd3)
  have hmono : MonotoneOn g (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (by rw [interior_Icc] at ht; exact Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
    -- Show `g'(t) = (22/100) t - (4/3 - 2^{2+t}/(2^{2+t}-1)) log 2 ≥ 0`
    -- Notice `4/3 - 2^{2+t}/(2^{2+t}-1) = (2^{2+t} - 4) / (3 (2^{2+t} - 1))`
    -- Since `2^{2+t} = 4 * 2^t` and `2^t - 1 ≤ t * 2^t * log 2`? Wait: check `(2^t - 1) / (4 * 2^t - 1) ≤ (t * log 2) / 3`!
    -- Indeed: `4 * 2^t - 1 ≥ 3 * 2^t`, so `(2^t - 1) / (4 * 2^t - 1) ≤ (1 - 2^{-t}) / 3 ≤ (t * log 2) / 3`!
    -- Multiplying by `(4/3) log 2` gives `4/3 * log 2 * (2^t - 1)/(4*2^t - 1) ≤ (4/9) (log 2)^2 * t`!
    -- And `(4/9) * (log 2)^2 ≤ (4/9) * (0.7)^2 = 1.96/9 = 0.2177 < 0.22`!!
    have h2t_pos : 0 < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) t
    have h2t_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ t := Real.one_le_rpow (by norm_num) ht.1.le
    have h2t_pow : (2 : ℝ) ^ (2 + t) = 4 * (2 : ℝ) ^ t := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
    have hden_pos : 0 < 4 * (2 : ℝ) ^ t - 1 := by linarith
    have h1sub : 1 - ((2 : ℝ) ^ t)⁻¹ ≤ t * Real.log 2 := by
      have h := Real.add_one_le_exp (-t * Real.log 2)
      have hexp : Real.exp (-t * Real.log 2) = ((2 : ℝ) ^ t)⁻¹ := by
        rw [neg_mul, Real.exp_neg, mul_comm t (Real.log 2), ← Real.rpow_def_of_pos (by norm_num)]
      linarith
    have hfrac : (4 * (2 : ℝ) ^ t - 4) / (3 * (4 * (2 : ℝ) ^ t - 1)) ≤ (4 / 9 : ℝ) * (t * Real.log 2) := by
      have hnum : (4 * (2 : ℝ) ^ t - 4) = 4 * (2 : ℝ) ^ t * (1 - ((2 : ℝ) ^ t)⁻¹) := by
        field_simp [h2t_pos.ne']
      have hden_ge : 3 * (2 : ℝ) ^ t ≤ 4 * (2 : ℝ) ^ t - 1 := by linarith
      rw [hnum, div_le_iff₀ (by positivity)]
      have h1 : 4 * (2 : ℝ) ^ t * (1 - ((2 : ℝ) ^ t)⁻¹) ≤ 4 * (2 : ℝ) ^ t * (t * Real.log 2) :=
        mul_le_mul_of_nonneg_left h1sub (by positivity)
      have h2 : 4 * (2 : ℝ) ^ t ≤ (4 / 9 : ℝ) * (3 * (4 * (2 : ℝ) ^ t - 1)) := by linarith
      have htlog_nn : 0 ≤ t * Real.log 2 := mul_nonneg ht.1.le (Real.log_pos (by norm_num)).le
      nlinarith
    have hlog2_le : Real.log 2 < 7 / 10 := by
      have := Real.log_two_lt_d9; linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsq : (4 / 9 : ℝ) * (Real.log 2) ^ 2 ≤ 22 / 100 := by nlinarith
    unfold goldieMu
    rw [h2t_pow]
    have hrew : (Real.log 3 - 4 / 3 * Real.log 2) + 22 / 100 * t -
        (Real.log 3 - 4 * (2 : ℝ) ^ t * Real.log 2 / (4 * (2 : ℝ) ^ t - 1)) =
        22 / 100 * t - ((4 * (2 : ℝ) ^ t - 4) / (3 * (4 * (2 : ℝ) ^ t - 1))) * Real.log 2 := by
      field_simp [hden_pos.ne']; ring
    rw [hrew]
    have ht0 : 0 ≤ t := ht.1.le
    have hmul_log := mul_le_mul_of_nonneg_right hfrac hlog2_pos.le
    nlinarith [mul_le_mul_of_nonneg_right hsq ht0]
  rw [← hg0]
  exact hmono ⟨le_rfl, zero_le_one⟩ ⟨hη0, hη1⟩ hη0

/-- **Pillar 1, Theorem 3 (`theorem_multifractal_truncation_goldie_lower_bound`):**
Unconditional 5-line Multifractal Truncation + Convex Jensen proof of the exact Goldie constant
lower bound (Wave 257B Thm 2B):
if `t^2 * syrLimitTail t → C_*` as `t → ∞` and `syrL2Sq 3 (1/2) m / m → E_∞` as `m → ∞`, then:
1. For EVERY `ε > 0`, `E_∞ ≤ 2 * (goldieMu + ε) * C_*`,
2. **`E_∞ / (2 * goldieMu) ≤ C_*`**,
3. If additionally `C_* ≤ E_∞ / (2 * goldieMu)`, then **`C_* = E_∞ / (2 * goldieMu)`**! -/
theorem theorem_multifractal_truncation_goldie_lower_bound
    {C_star E_inf : ℝ} (hC_nn : 0 ≤ C_star) (_hE_nn : 0 ≤ E_inf)
    (hTail : Tendsto (fun t : ℝ => t ^ 2 * syrLimitTail t) atTop (nhds C_star))
    (hL2 : Tendsto (fun m : ℕ => syrL2Sq 3 (1 / 2) m / (m : ℝ)) atTop (nhds E_inf)) :
    (∀ ε : ℝ, 0 < ε → E_inf ≤ 2 * (goldieMu + ε) * C_star) ∧
    E_inf / (2 * goldieMu) ≤ C_star ∧
    (C_star ≤ E_inf / (2 * goldieMu) → C_star = E_inf / (2 * goldieMu)) := by
  have hμ_pos : 0 < goldieMu := goldieMu_pos
  have hmain : ∀ ε : ℝ, 0 < ε → E_inf ≤ 2 * (goldieMu + ε) * C_star := by
    intro ε hε
    -- Prove `E_inf ≤ 2 * (goldieMu + ε) * (C_star + δ)` for every `δ > 0`, then let `δ → 0`
    suffices hδ : ∀ δ : ℝ, 0 < δ → E_inf ≤ 2 * (goldieMu + ε) * (C_star + δ) by
      by_contra hlt
      push Not at hlt
      set δ := (E_inf - 2 * (goldieMu + ε) * C_star) / (4 * (goldieMu + ε))
      have hδ_pos : 0 < δ := by positivity
      have := hδ δ hδ_pos
      have hcalc : 2 * (goldieMu + ε) * (C_star + δ) =
          (E_inf + 2 * (goldieMu + ε) * C_star) / 2 := by
        dsimp only [δ]; field_simp [show goldieMu + ε ≠ 0 by linarith]; ring
      linarith
    intro δ hδ
    -- Step 1: Pick `η ∈ (0, 1)` so `(11/100) * η ≤ ε / 2`
    set η : ℝ := min (1 / 2) (ε / 2)
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hη_eps : (11 / 100 : ℝ) * η ≤ ε / 2 := by
      have : η ≤ ε / 2 := min_le_right _ _
      linarith
    have hq2 : 2 < 2 + η := by linarith
    have hq3 : 2 + η < 3 := by linarith
    obtain ⟨Cq, hCq_pos, hLq⟩ := theorem_supercritical_Lq_polynomial_times_alpha hq2 hq3
    -- Step 2: Pick `R ≥ 1` so `∀ s ≥ R, s^2 * syrLimitTail s ≤ C_star + δ`
    have hEv := (Metric.tendsto_atTop.mp hTail) δ hδ
    obtain ⟨R₀, hR₀⟩ := hEv
    set R : ℝ := max 1 R₀
    have hR1 : 1 ≤ R := le_max_left 1 R₀
    have hR_pos : 0 < R := by linarith
    have hTail_R : ∀ s : ℝ, R ≤ s → syrLimitTail s ≤ (C_star + δ) / s ^ 2 := by
      intro s hs
      have h1 := hR₀ s ((le_max_right 1 R₀).trans hs)
      rw [Real.dist_eq] at h1
      have h2 : s ^ 2 * syrLimitTail s ≤ C_star + δ := by linarith [(abs_lt.mp h1).2]
      rw [le_div_iff₀ (sq_pos_of_pos (by linarith))]
      linarith
    -- Step 3: Bound `∫ s in Set.Ioi c, syrLimitTail s` for all `c > 0`
    have hlim_int_hi : ∀ c : ℝ, R ≤ c → ∫ s in Set.Ioi c, syrLimitTail s ≤ (C_star + δ) / c := by
      intro c hc
      have hc_pos : 0 < c := by linarith
      have hint_dom : IntegrableOn (fun s : ℝ => (C_star + δ) / s ^ 2) (Set.Ioi c) volume := by
        have h : IntegrableOn (fun s : ℝ => (C_star + δ) * s ^ (-2 : ℝ)) (Set.Ioi c) volume :=
          (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := c) (by norm_num) hc_pos).const_mul (C_star + δ)
        refine h.congr_fun (fun s hs => ?_) measurableSet_Ioi
        change c < s at hs
        dsimp only
        rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ s), Real.rpow_two, div_eq_mul_inv]
      have hmeas : AEStronglyMeasurable syrLimitTail (volume.restrict (Set.Ioi c)) :=
        syrLimitTail_antitone.measurable.aestronglyMeasurable
      have hint_lim : IntegrableOn syrLimitTail (Set.Ioi c) volume :=
        hint_dom.mono' hmeas (by
          filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
          change c < s at hs
          rw [Real.norm_of_nonneg (syrLimitTail_nonneg s)]
          exact hTail_R s (hc.trans hs.le))
      have hle := setIntegral_mono_on hint_lim hint_dom measurableSet_Ioi fun s hs =>
        hTail_R s (hc.trans (Set.mem_Ioi.mp hs).le)
      have hval : ∫ s in Set.Ioi c, (C_star + δ) / s ^ 2 = (C_star + δ) / c := by
        have hrew : Set.EqOn (fun s : ℝ => (C_star + δ) / s ^ 2)
            (fun s : ℝ => (C_star + δ) * s ^ (-2 : ℝ)) (Set.Ioi c) := fun s hs => by
          change c < s at hs
          dsimp only
          rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ s), Real.rpow_two, div_eq_mul_inv]
        rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul,
            integral_Ioi_rpow_of_lt (by norm_num) hc_pos]
        rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
        field_simp [hc_pos.ne']
      linarith
    have hlim_int_lo : ∀ c : ℝ, 0 < c → c < R →
        ∫ s in Set.Ioi c, syrLimitTail s ≤ R + (C_star + δ) / R := by
      intro c hc hcR
      have hsplit : Set.Ioi c = Set.Ioc c R ∪ Set.Ioi R := (Set.Ioc_union_Ioi_eq_Ioi hcR.le).symm
      have hint_Ioc : IntegrableOn syrLimitTail (Set.Ioc c R) volume :=
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
          syrLimitTail_antitone.measurable.aestronglyMeasurable
          (Eventually.of_forall fun s => by
            rw [Real.norm_of_nonneg (syrLimitTail_nonneg s)]; exact syrLimitTail_le_one s)
      have hint_Ioi : IntegrableOn syrLimitTail (Set.Ioi R) volume := by
        have hdom : IntegrableOn (fun s : ℝ => (C_star + δ) / s ^ 2) (Set.Ioi R) volume := by
          have h : IntegrableOn (fun s : ℝ => (C_star + δ) * s ^ (-2 : ℝ)) (Set.Ioi R) volume :=
            (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := R) (by norm_num) hR_pos).const_mul (C_star + δ)
          refine h.congr_fun (fun s hs => ?_) measurableSet_Ioi
          change R < s at hs
          dsimp only
          rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ s), Real.rpow_two, div_eq_mul_inv]
        exact hdom.mono' syrLimitTail_antitone.measurable.aestronglyMeasurable (by
          filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
          rw [Real.norm_of_nonneg (syrLimitTail_nonneg s)]
          exact hTail_R s (Set.mem_Ioi.mp hs).le)
      rw [hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi]
      have h1 : ∫ s in Set.Ioc c R, syrLimitTail s ≤ R := by
        calc ∫ s in Set.Ioc c R, syrLimitTail s
            ≤ ∫ _s in Set.Ioc c R, (1 : ℝ) :=
              setIntegral_mono_on hint_Ioc (integrableOn_const (hs := measure_Ioc_lt_top.ne))
                measurableSet_Ioc fun s _ => syrLimitTail_le_one s
          _ = R - c := by
              rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
                  ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one]
          _ ≤ R := by linarith
      linarith [hlim_int_hi R le_rfl]
    -- Step 4: For each `m ≥ 1` with `T_m = exp ((goldieMu + ε) * m) ≥ R`, bound `syrL2Sq 3 (1/2) m`
    set T : ℕ → ℝ := fun m => Real.exp ((goldieMu + ε) * (m : ℝ))
    have hbody_bound : ∀ m : ℕ, R ≤ T m →
        ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m),
          convexTrunc (T m) (syrDensity 3 (1 / 2) m y) ≤
        2 * R * (R + (C_star + δ) / R) + 2 * (C_star + δ) * ((goldieMu + ε) * (m : ℝ)) := by
      intro m hRT
      have hT_pos : 0 < T m := Real.exp_pos _
      -- Express average of `convexTrunc (T m)` as `∫ c in 0..(T m), 2 * avg max(h_m - c, 0)`
      have hcont_y : ∀ y : ZMod (3 ^ m), Continuous (fun c : ℝ => 2 * max (syrDensity 3 (1 / 2) m y - c) 0) :=
        fun y => continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const)
      have havg_eq :
          ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), convexTrunc (T m) (syrDensity 3 (1 / 2) m y) =
            ∫ c in (0 : ℝ)..(T m),
              2 * (((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), max (syrDensity 3 (1 / 2) m y - c) 0) := by
        simp_rw [fun y => convexTrunc_eq_intervalIntegral hT_pos.le (syrDensity_three_half_nonneg m y),
          intervalIntegral.integral_of_le hT_pos.le]
        rw [← integral_finsetSum Finset.univ fun y _ => (hcont_y y).integrableOn_Ioc,
            ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun c _ => ?_
        rw [← Finset.mul_sum]; ring
      rw [havg_eq]
      let f_avg : ℝ → ℝ := fun c =>
        2 * (((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), max (syrDensity 3 (1 / 2) m y - c) 0)
      have hf_cont : Continuous f_avg := by
        dsimp only [f_avg]
        fun_prop
      -- Split integral `[0, T m]` at `R`
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable 0 R) (hf_cont.intervalIntegrable R (T m))]
      -- On every `c > 0`, `f_avg c = 2 * ∫ s in Ioi c, syrTail m s ≤ 2 * ∫ s in Ioi c, syrLimitTail s`
      have hf_le_lim : ∀ c : ℝ, 0 < c → f_avg c ≤ 2 * ∫ s in Set.Ioi c, syrLimitTail s := by
        intro c hc
        -- Use layer-cake on `Ioi c` and `theorem_finite_doob_weakL2_lift` at `t = 2 * c`
        have hlc : ∫ s in Set.Ioi c, syrTail m s =
            ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), max (syrDensity 3 (1 / 2) m y - c) 0 := by
          have hpt : ∀ a : ℝ,
              IntegrableOn (fun s : ℝ => if s < a then (1 : ℝ) else 0) (Set.Ioi c) volume ∧
              ∫ s in Set.Ioi c, (if s < a then (1 : ℝ) else 0) = max (a - c) 0 := by
            intro a
            by_cases hca : c < a
            · have hrew : Set.EqOn (fun s : ℝ => if s < a then (1 : ℝ) else 0)
                  ((Set.Ioo c a).indicator (fun _ => (1 : ℝ))) (Set.Ioi c) := by
                intro s hs; change c < s at hs; dsimp only
                by_cases hsa : s < a
                · rw [ite_eq_left hsa, Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hs, hsa⟩)]
                · rw [ite_eq_right hsa, Set.indicator_of_notMem fun h => hsa (Set.mem_Ioo.mp h).2]
              have hint_ind : IntegrableOn ((Set.Ioo c a).indicator (fun _ => (1 : ℝ))) (Set.Ioi c) volume :=
                ((integrable_indicator_iff measurableSet_Ioo).mpr
                  (integrableOn_const (hs := measure_Ioo_lt_top.ne))).integrableOn
              refine ⟨hint_ind.congr_fun hrew.symm measurableSet_Ioi, ?_⟩
              rw [setIntegral_congr_fun measurableSet_Ioi hrew, setIntegral_indicator measurableSet_Ioo,
                  Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self, setIntegral_const,
                  Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
                  smul_eq_mul, mul_one, max_eq_left (by linarith)]
            · have hzero : Set.EqOn (fun s : ℝ => if s < a then (1 : ℝ) else 0)
                  (fun _ => (0 : ℝ)) (Set.Ioi c) := fun s hs => ite_eq_right (by linarith [Set.mem_Ioi.mp hs])
              refine ⟨(integrableOn_zero (μ := volume) (s := Set.Ioi c)).congr_fun hzero.symm measurableSet_Ioi, ?_⟩
              rw [setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero, max_eq_right (by linarith)]
          have hfun : syrTail m = fun s => ((3 : ℝ) ^ m)⁻¹ *
              ∑ y : ZMod (3 ^ m), if s < syrDensity 3 (1 / 2) m y then (1 : ℝ) else 0 := by
            ext s; unfold syrTail; congr 1
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hfun, integral_const_mul,
              integral_finsetSum Finset.univ fun y _ => (hpt (syrDensity 3 (1 / 2) m y)).1]
          congr 1; exact Finset.sum_congr rfl fun y _ => (hpt (syrDensity 3 (1 / 2) m y)).2
        have hlift := (theorem_finite_doob_weakL2_lift.1 m (2 * c) (by linarith)).2.2
        rw [show (2 * c) / 2 = c by ring] at hlift
        dsimp only [f_avg]; rw [← hlc]; linarith
      have hint1 : ∫ c in (0 : ℝ)..R, f_avg c ≤ 2 * R * (R + (C_star + δ) / R) := by
        have hmono : ∫ c in (0 : ℝ)..R, f_avg c ≤ ∫ _c in (0 : ℝ)..R, 2 * (R + (C_star + δ) / R) := by
          rw [intervalIntegral.integral_of_le hR_pos.le, intervalIntegral.integral_of_le hR_pos.le]
          refine setIntegral_mono_ae_restrict (hf_cont.integrableOn_Ioc)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
          have hneR : ({R} : Set ℝ)ᶜ ∈ ae (volume.restrict (Set.Ioc 0 R)) := by
            rw [mem_ae_iff, compl_compl, Measure.restrict_apply (measurableSet_singleton R)]
            exact measure_mono_null Set.inter_subset_left Real.volume_singleton
          filter_upwards [self_mem_ae_restrict measurableSet_Ioc, hneR] with c hc hcR
          have hc_pos : 0 < c := hc.1
          have hc_lt : c < R := lt_of_le_of_ne hc.2 hcR
          exact (hf_le_lim c hc_pos).trans (mul_le_mul_of_nonneg_left (hlim_int_lo c hc_pos hc_lt) (by norm_num))
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
        linarith
      have hint2 : ∫ c in R..(T m), f_avg c ≤ 2 * (C_star + δ) * ((goldieMu + ε) * (m : ℝ)) := by
        have hcont_inv : ContinuousOn (fun c : ℝ => 2 * ((C_star + δ) / c)) (Set.uIcc R (T m)) := by
          refine ContinuousOn.mul continuousOn_const (ContinuousOn.div continuousOn_const continuousOn_id ?_)
          intro c hc
          rw [Set.uIcc_of_le hRT] at hc; linarith [hc.1]
        have hmono : ∫ c in R..(T m), f_avg c ≤ ∫ c in R..(T m), 2 * ((C_star + δ) / c) :=
          intervalIntegral.integral_mono_on hRT (hf_cont.intervalIntegrable R (T m))
            hcont_inv.intervalIntegrable fun c hc =>
              (hf_le_lim c (by linarith [hc.1])).trans
                (mul_le_mul_of_nonneg_left (hlim_int_hi c hc.1) (by norm_num))
        have hval : ∫ c in R..(T m), 2 * ((C_star + δ) / c) =
            2 * (C_star + δ) * (Real.log (T m) - Real.log R) := by
          have hrew : Set.EqOn (fun c : ℝ => 2 * ((C_star + δ) / c))
              (fun c : ℝ => (2 * (C_star + δ)) * c⁻¹) (Set.uIcc R (T m)) := fun c _ => by
            dsimp only; rw [div_eq_mul_inv]; ring
          rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_const_mul,
              integral_inv_of_pos hR_pos hT_pos, Real.log_div hT_pos.ne' hR_pos.ne']
        rw [hval, Real.log_exp] at hmono
        have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg hR1
        nlinarith [show 0 ≤ 2 * (C_star + δ) by linarith]
      linarith
    -- Step 5: Combine body + supercritical upper tail and take `m → ∞`
    let rhs : ℕ → ℝ := fun m =>
      (2 * R * (R + (C_star + δ) / R)) / (m : ℝ) +
      2 * (C_star + δ) * (goldieMu + ε) +
      (Cq * ((m + 1 : ℝ)) ^ (2 * (1 + η)) * Real.exp (-(ε * η / 2) * (m : ℝ))) / (m : ℝ)
    have hrhs_tendsto : Tendsto rhs atTop (nhds (2 * (goldieMu + ε) * (C_star + δ))) := by
      have ht1 : Tendsto (fun m : ℕ => (2 * R * (R + (C_star + δ) / R)) / (m : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      -- Show `Cq * (m + 1)^{2(1+η)} * exp(-(ε*η/2) * m) / m → 0`
      have hrate_pos : 0 < ε * η / 2 := by positivity
      have ht3 : Tendsto (fun m : ℕ =>
          (Cq * ((m + 1 : ℝ)) ^ (2 * (1 + η)) * Real.exp (-(ε * η / 2) * (m : ℝ))) / (m : ℝ))
          atTop (nhds 0) := by
        -- Compare `(m + 1)^{2(1+η)} ≤ (m + 1)^4` and use `tendsto_pow_mul_exp_neg_atTop_nhds_zero`
        have hexp_le : ∀ m : ℕ, 1 ≤ m →
            0 ≤ (Cq * ((m + 1 : ℝ)) ^ (2 * (1 + η)) * Real.exp (-(ε * η / 2) * (m : ℝ))) / (m : ℝ) ∧
            (Cq * ((m + 1 : ℝ)) ^ (2 * (1 + η)) * Real.exp (-(ε * η / 2) * (m : ℝ))) / (m : ℝ) ≤
              Cq * (16 * ((m : ℝ) ^ (4 : ℕ) * Real.exp (-(ε * η / 2) * (m : ℝ)))) := by
          intro m hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          refine ⟨by positivity, ?_⟩
          have hpow : ((m + 1 : ℝ)) ^ (2 * (1 + η)) ≤ 16 * (m : ℝ) ^ (4 : ℕ) := by
            calc ((m + 1 : ℝ)) ^ (2 * (1 + η))
                ≤ ((m + 1 : ℝ)) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              _ = ((m + 1 : ℝ)) ^ (4 : ℕ) := Real.rpow_natCast _ 4
              _ ≤ (2 * (m : ℝ)) ^ (4 : ℕ) := pow_le_pow_left₀ (by linarith) (by linarith) 4
              _ = 16 * (m : ℝ) ^ (4 : ℕ) := by ring
          have hdiv : ((Cq * ((m + 1 : ℝ)) ^ (2 * (1 + η)) * Real.exp (-(ε * η / 2) * (m : ℝ))) / (m : ℝ)) ≤
              Cq * ((m + 1 : ℝ)) ^ (2 * (1 + η)) * Real.exp (-(ε * η / 2) * (m : ℝ)) :=
            div_le_self (by positivity) hm_ge1
          have hmul : Cq * ((m + 1 : ℝ)) ^ (2 * (1 + η)) * Real.exp (-(ε * η / 2) * (m : ℝ)) ≤
              Cq * (16 * ((m : ℝ) ^ (4 : ℕ) * Real.exp (-(ε * η / 2) * (m : ℝ)))) := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCq_pos.le)
              (Real.exp_pos (-(ε * η / 2) * (m : ℝ))).le
            linarith
          linarith
        have hbase : Tendsto (fun x : ℝ => x ^ (4 : ℕ) * Real.exp (-x)) atTop (nhds 0) := by
          simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
        have hscale : Tendsto (fun m : ℕ => ((ε * η / 2) * (m : ℝ)) ^ (4 : ℕ) *
            Real.exp (-((ε * η / 2) * (m : ℝ)))) atTop (nhds 0) :=
          hbase.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hrate_pos)
        have hdom_tend : Tendsto (fun m : ℕ =>
            Cq * (16 * ((m : ℝ) ^ (4 : ℕ) * Real.exp (-(ε * η / 2) * (m : ℝ))))) atTop (nhds 0) := by
          have hrew : (fun m : ℕ => Cq * (16 * ((m : ℝ) ^ (4 : ℕ) * Real.exp (-(ε * η / 2) * (m : ℝ))))) =
              fun m : ℕ => (Cq * 16 / (ε * η / 2) ^ (4 : ℕ)) *
                (((ε * η / 2) * (m : ℝ)) ^ (4 : ℕ) * Real.exp (-((ε * η / 2) * (m : ℝ)))) := by
            ext m; rw [mul_pow, neg_mul]; field_simp [hrate_pos.ne']
          rw [hrew]
          simpa using hscale.const_mul (Cq * 16 / (ε * η / 2) ^ (4 : ℕ))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom_tend ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with m hm; exact (hexp_le m hm).1
        · filter_upwards [eventually_ge_atTop 1] with m hm; exact (hexp_le m hm).2
      have hsum := (ht1.add (tendsto_const_nhds (x := 2 * (C_star + δ) * (goldieMu + ε)))).add ht3
      simpa [rhs, zero_add, add_zero, mul_comm, mul_left_comm, mul_assoc] using hsum
    -- Eventually `syrL2Sq 3 (1/2) m / m ≤ rhs m`
    have hev_le : ∀ᶠ m : ℕ in atTop, syrL2Sq 3 (1 / 2) m / (m : ℝ) ≤ rhs m := by
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt (Real.log R / (goldieMu + ε))
      filter_upwards [eventually_ge_atTop (max 1 M₀)] with m hm
      have hm1 : 1 ≤ m := (le_max_left 1 M₀).trans hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hRT : R ≤ T m := by
        have h1 : Real.log R / (goldieMu + ε) < (m : ℝ) :=
          lt_of_lt_of_le hM₀ (by exact_mod_cast (le_max_right 1 M₀).trans hm)
        have h2 : Real.log R < (goldieMu + ε) * (m : ℝ) := by
          have := (div_lt_iff₀ (by linarith)).mp h1; linarith
        have h3 := Real.exp_le_exp.mpr h2.le
        rwa [Real.exp_log hR_pos] at h3
      have hT_pos : 0 < T m := Real.exp_pos _
      -- Split `h_m(y)^2 ≤ convexTrunc (T m) (h_m(y)) + (T m)^{-η} * (h_m(y))^{2 + η}`
      have hpt_split : ∀ y : ZMod (3 ^ m),
          (syrDensity 3 (1 / 2) m y) ^ 2 ≤
            convexTrunc (T m) (syrDensity 3 (1 / 2) m y) +
            (T m) ^ (-η) * (syrDensity 3 (1 / 2) m y) ^ (2 + η) := by
        intro y
        set x := syrDensity 3 (1 / 2) m y
        have hx0 : 0 ≤ x := syrDensity_three_half_nonneg m y
        by_cases hxT : x ≤ T m
        · have h1 := convexTrunc_ge_sq_indicator hT_pos.le hx0
          rw [ite_eq_left hxT] at h1
          have h2 : 0 ≤ (T m) ^ (-η) * x ^ (2 + η) :=
            mul_nonneg (Real.rpow_nonneg hT_pos.le _) (Real.rpow_nonneg hx0 _)
          linarith
        · push Not at hxT
          have h1 : 0 ≤ convexTrunc (T m) x := by
            have := convexTrunc_ge_sq_indicator hT_pos.le hx0
            rw [ite_eq_right (not_le.mpr hxT)] at this; exact this
          have h2 : x ^ 2 ≤ (T m) ^ (-η) * x ^ (2 + η) := by
            have hTη : (T m) ^ η ≤ x ^ η := Real.rpow_le_rpow hT_pos.le hxT.le hη_pos.le
            have hmul := mul_le_mul_of_nonneg_left hTη (sq_nonneg x)
            have hmul2 := mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hT_pos.le (-η))
            have hcan : (T m) ^ (-η) * (x ^ 2 * (T m) ^ η) = x ^ 2 := by
              rw [mul_left_comm, ← Real.rpow_add hT_pos, neg_add_cancel, Real.rpow_zero, mul_one]
            have hrhs : (T m) ^ (-η) * (x ^ 2 * x ^ η) = (T m) ^ (-η) * x ^ (2 + η) := by
              rw [← Real.rpow_two x, ← Real.rpow_add (lt_trans hT_pos hxT)]
            linarith
          linarith
      -- Average over `y : ZMod (3^m)`
      have hL2_le : syrL2Sq 3 (1 / 2) m ≤
          2 * R * (R + (C_star + δ) / R) + 2 * (C_star + δ) * ((goldieMu + ε) * (m : ℝ)) +
          (T m) ^ (-η) * syrLpPow 3 (1 / 2) (2 + η) m := by
        rw [← avg_sq_syrDensity_eq_syrL2Sq m]
        calc ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (syrDensity 3 (1 / 2) m y) ^ 2
            ≤ ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m),
                (convexTrunc (T m) (syrDensity 3 (1 / 2) m y) +
                 (T m) ^ (-η) * (syrDensity 3 (1 / 2) m y) ^ (2 + η)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hpt_split y) (by positivity)
          _ = (((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), convexTrunc (T m) (syrDensity 3 (1 / 2) m y)) +
              (T m) ^ (-η) * (((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (syrDensity 3 (1 / 2) m y) ^ (2 + η)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
          _ ≤ (2 * R * (R + (C_star + δ) / R) + 2 * (C_star + δ) * ((goldieMu + ε) * (m : ℝ))) +
              (T m) ^ (-η) * syrLpPow 3 (1 / 2) (2 + η) m := by
              have hlp_eq : ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (syrDensity 3 (1 / 2) m y) ^ (2 + η) =
                  syrLpPow 3 (1 / 2) (2 + η) m := by
                simpa [Nat.cast_ofNat] using (syrLpPow_eq_avg_density_rpow 3 half_pos_w258 half_lt_one_w258 m (p := 2 + η)).symm
              rw [hlp_eq]
              exact add_le_add (hbody_bound m hRT) le_rfl
      -- Bound `(T m)^{-η} * syrLpPow 3 (1/2) (2 + η) m` using `hLq` and `log_alphaP_three_half_quadratic_bound`
      have htail_le : (T m) ^ (-η) * syrLpPow 3 (1 / 2) (2 + η) m ≤
          Cq * ((m + 1 : ℝ)) ^ (2 * (1 + η)) * Real.exp (-(ε * η / 2) * (m : ℝ)) := by
        have hα_pos : 0 < alphaP 3 (1 / 2) (2 + η) := alphaP_pos (by decide) half_pos_w258 half_lt_one_w258 (by linarith)
        have hlog_α := log_alphaP_three_half_quadratic_bound hη_pos.le hη_lt1.le
        have hα_le : (T m) ^ (-η) * (alphaP 3 (1 / 2) (2 + η)) ^ m ≤ Real.exp (-(ε * η / 2) * (m : ℝ)) := by
          have hT_rpow : (T m) ^ (-η) = Real.exp ((-η) * ((goldieMu + ε) * (m : ℝ))) := by
            dsimp only [T]; rw [← Real.exp_mul]; ring_nf
          have hα_exp : (alphaP 3 (1 / 2) (2 + η)) ^ m = Real.exp ((m : ℝ) * Real.log (alphaP 3 (1 / 2) (2 + η))) := by
            rw [Real.exp_nat_mul, Real.exp_log hα_pos]
          rw [hT_rpow, hα_exp, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have h1 : Real.log (alphaP 3 (1 / 2) (2 + η)) - η * (goldieMu + ε) ≤ -(ε * η / 2) := by
            nlinarith [hlog_α, hη_eps]
          nlinarith [mul_le_mul_of_nonneg_left h1 hm_pos.le]
        have hLq_m := hLq m
        rw [show 2 * (2 + η - 1) = 2 * (1 + η) by ring] at hLq_m
        calc (T m) ^ (-η) * syrLpPow 3 (1 / 2) (2 + η) m
            ≤ (T m) ^ (-η) * (Cq * ((m + 1 : ℝ)) ^ (2 * (1 + η)) * (alphaP 3 (1 / 2) (2 + η)) ^ m) :=
              mul_le_mul_of_nonneg_left hLq_m (Real.rpow_nonneg hT_pos.le _)
          _ = Cq * ((m + 1 : ℝ)) ^ (2 * (1 + η)) * ((T m) ^ (-η) * (alphaP 3 (1 / 2) (2 + η)) ^ m) := by ring
          _ ≤ Cq * ((m + 1 : ℝ)) ^ (2 * (1 + η)) * Real.exp (-(ε * η / 2) * (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hα_le (by positivity)
      have hdiv := div_le_div_of_nonneg_right (hL2_le.trans (add_le_add le_rfl htail_le)) hm_pos.le
      refine hdiv.trans_eq ?_
      dsimp only [rhs]
      field_simp [hm_pos.ne']
    exact le_of_tendsto_of_tendsto hL2 hrhs_tendsto hev_le
  have hfloor : E_inf / (2 * goldieMu) ≤ C_star := by
    rw [div_le_iff₀ (by linarith)]
    by_contra hlt
    push Not at hlt
    by_cases hC0 : C_star = 0
    · have := hmain 1 one_pos
      rw [hC0, mul_zero] at this
      rw [hC0, zero_mul] at hlt
      linarith
    · have hC_pos : 0 < C_star := lt_of_le_of_ne hC_nn (Ne.symm hC0)
      set ε := (E_inf - C_star * (2 * goldieMu)) / (4 * C_star)
      have hε_pos : 0 < ε := by positivity
      have := hmain ε hε_pos
      have hcalc : 2 * (goldieMu + ε) * C_star = (E_inf + C_star * (2 * goldieMu)) / 2 := by
        dsimp only [ε]; field_simp [hC_pos.ne']; ring
      linarith
  exact ⟨hmain, hfloor, fun hup => le_antisymm hup hfloor⟩

end Pillar1ExactGoldieAndRm

/-! ============================================================================================
## PILLAR 2: 4-Line `occCount` Exponential Tail & Quantitative Stopped-Density Bound (Wave 257B Thm 1A)
============================================================================================ -/

section Pillar2OccCountAndStoppedDensity

lemma tsum_cons_split_w258 {M : ℕ} (F : (Fin (M + 1) → ℕ) → ℝ)
    (hF0 : ∀ w, 0 ≤ F w) (C : ℝ) (hFC : ∀ w, F w ≤ C) :
    (∑' w : Fin (M + 1) → ℕ, Syracuse3Adic.wordWeight w * F w) =
      ∑' a : ℕ, Syracuse3Adic.geomWeight a *
        ∑' v : Fin M → ℕ, Syracuse3Adic.wordWeight v * F (Fin.cons a v) := by
  let e : ℕ × (Fin M → ℕ) ≃ (Fin (M + 1) → ℕ) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun w => (w 0, Fin.tail w)
      left_inv := fun ⟨a, v⟩ => Prod.ext (by simp) (by ext i; simp)
      right_inv := fun w => Fin.cons_self_tail w }
  rw [← e.tsum_eq]
  let g : ℕ → (Fin M → ℕ) → ℝ := fun a v =>
    Syracuse3Adic.geomWeight a * (Syracuse3Adic.wordWeight v * F (Fin.cons a v))
  have hrew : (fun p : ℕ × (Fin M → ℕ) => Syracuse3Adic.wordWeight (e p) * F (e p)) =
      fun p => g p.1 p.2 := by
    ext ⟨a, v⟩
    change Syracuse3Adic.wordWeight (Fin.cons a v) * F (Fin.cons a v) = _
    dsimp only [g]; rw [Syracuse3Adic.wordWeight_cons]; ring
  rw [hrew]
  have hprod : Summable (fun p : ℕ × (Fin M → ℕ) => g p.1 p.2) :=
    Summable.of_nonneg_of_le
      (fun p => mul_nonneg (Syracuse3Adic.geomWeight_nonneg p.1)
        (mul_nonneg (Syracuse3Adic.wordWeight_nonneg p.2) (hF0 _)))
      (fun p => by
        dsimp only [g]
        have h1 := mul_le_mul_of_nonneg_left (hFC (Fin.cons p.1 p.2)) (Syracuse3Adic.wordWeight_nonneg p.2)
        have h2 := mul_le_mul_of_nonneg_left h1 (Syracuse3Adic.geomWeight_nonneg p.1)
        linarith)
      ((Summable.mul_of_nonneg Syracuse3Adic.summable_geomWeight (Syracuse3Adic.summable_wordWeight M)
        Syracuse3Adic.geomWeight_nonneg Syracuse3Adic.wordWeight_nonneg).mul_right C)
  have hrow : ∀ a : ℕ, Summable (g a) := fun a =>
    (Summable.of_nonneg_of_le
      (fun v => mul_nonneg (Syracuse3Adic.wordWeight_nonneg v) (hF0 _))
      (fun v => mul_le_mul_of_nonneg_left (hFC _) (Syracuse3Adic.wordWeight_nonneg v))
      ((Syracuse3Adic.summable_wordWeight M).mul_right C)).mul_left _
  have hts : (∑' p : ℕ × (Fin M → ℕ), g p.1 p.2) = ∑' a : ℕ, ∑' v : Fin M → ℕ, g a v :=
    hprod.tsum_prod' hrow
  rw [hts]
  refine tsum_congr fun a => ?_
  exact tsum_mul_left

/-- **Pillar 2, Theorem 1 (`theorem_occCount_exponential_tail`):**
4-line exponential tail bound on the discrete stopped Syracuse walk `occCount` (Wave 257B Thm 1A):
for every `L > 1`, `N ≥ 1`, and `M ≥ 1`,
`P(occCount L N w ≥ M) ≤ 27 * (977 / 1000) ^ (M - 1)`. -/
theorem theorem_occCount_exponential_tail {L : ℝ} (hL : 1 < L) {N : ℕ} (hN : 1 ≤ N)
    {M : ℕ} (hM : 1 ≤ M) :
    (∑' w : Fin N → ℕ,
      if (M : ℝ) ≤ Syracuse3Adic.occCount L N w then Syracuse3Adic.wordWeight w else 0) ≤
      27 * ((977 / 1000 : ℝ) ^ (M - 1)) := by
  by_cases hM1 : M = 1
  · subst hM1
    simp only [Nat.sub_self, pow_zero, mul_one]
    calc (∑' w : Fin N → ℕ,
            if (1 : ℝ) ≤ Syracuse3Adic.occCount L N w then Syracuse3Adic.wordWeight w else 0)
        ≤ ∑' w : Fin N → ℕ, Syracuse3Adic.wordWeight w :=
          Summable.tsum_le_tsum (fun w => by split_ifs <;> [exact le_rfl; exact Syracuse3Adic.wordWeight_nonneg w])
            (Syracuse3Adic.summable_wordWeight_ite N _) (Syracuse3Adic.summable_wordWeight N)
      _ = 1 := Syracuse3Adic.tsum_wordWeight N
      _ ≤ 27 := by norm_num
  have hM2 : 2 ≤ M := by omega
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  -- Marginalize over `w 0 = a` and `Fin.tail w = v : Fin K → ℕ`
  have hrew : (fun w : Fin (K + 1) → ℕ =>
      if (M : ℝ) ≤ Syracuse3Adic.occCount L (K + 1) w then Syracuse3Adic.wordWeight w else 0) =
      fun w => Syracuse3Adic.wordWeight w *
        (if (M : ℝ) ≤ Syracuse3Adic.occCount L (K + 1) w then (1 : ℝ) else 0) := by
    ext w; split_ifs <;> ring
  rw [hrew, tsum_cons_split_w258 _ (fun w => by split_ifs <;> norm_num) 1 (fun w => by split_ifs <;> norm_num)]
  -- Conditional bound given `w 0 = a`:
  -- `P_v(occCount (cons a v) ≥ M) ≤ 25 * q4^{a+1} * (24/25)^{M-1}` AND `≤ 1`
  have hcond_le1 : ∀ a : ℕ,
      (∑' v : Fin K → ℕ, Syracuse3Adic.wordWeight v *
        if (M : ℝ) ≤ Syracuse3Adic.occCount L (K + 1) (Fin.cons a v) then (1 : ℝ) else 0) ≤ 1 := by
    intro a
    calc _ ≤ ∑' v : Fin K → ℕ, Syracuse3Adic.wordWeight v :=
          Summable.tsum_le_tsum
            (fun v => by split_ifs <;> simp [Syracuse3Adic.wordWeight_nonneg v])
            (Summable.of_nonneg_of_le (fun v => by split_ifs <;> simp [Syracuse3Adic.wordWeight_nonneg v])
              (fun v => by split_ifs <;> simp [Syracuse3Adic.wordWeight_nonneg v])
              (Syracuse3Adic.summable_wordWeight K))
            (Syracuse3Adic.summable_wordWeight K)
      _ = 1 := Syracuse3Adic.tsum_wordWeight K
  have hcond_exp : ∀ a : ℕ,
      (∑' v : Fin K → ℕ, Syracuse3Adic.wordWeight v *
        if (M : ℝ) ≤ Syracuse3Adic.occCount L (K + 1) (Fin.cons a v) then (1 : ℝ) else 0) ≤
      25 * Syracuse3Adic.q4 ^ (a + 1) * (24 / 25 : ℝ) ^ (M - 1) := by
    intro a
    let FirstHit (k : ℕ) (u : Fin k → ℕ) : Prop :=
      Syracuse3Adic.HitWin L a k u ∧
      ∀ j : ℕ, ∀ hj : j < k, ¬ Syracuse3Adic.HitWin L a j (Syracuse3Adic.prefixWord j hj.le u)
    -- If `occCount L (K + 1) (Fin.cons a v) ≥ M`, there exist `k₁, k₂ ≤ K` with `k₁ + (M - 1) ≤ k₂`,
    -- `FirstHit k₁`, and `HitWin L a k₂`!
    have hex_pair : ∀ v : Fin K → ℕ,
        (M : ℝ) ≤ Syracuse3Adic.occCount L (K + 1) (Fin.cons a v) →
        ∃ k₁ ∈ Finset.range (K + 1), ∃ k₂ ∈ Finset.Icc (k₁ + (M - 1)) K,
          ∃ hk₁ : k₁ ≤ K, ∃ hk₂ : k₂ ≤ K,
            FirstHit k₁ (Syracuse3Adic.prefixWord k₁ hk₁ v) ∧
            Syracuse3Adic.HitWin L a k₂ (Syracuse3Adic.prefixWord k₂ hk₂ v) := by
      intro v hocc
      let S : Finset ℕ := (Finset.range (K + 1)).filter fun k =>
        ∃ hk : k ≤ K, Syracuse3Adic.HitWin L a k (Syracuse3Adic.prefixWord k hk v)
      have hcard_ge : M ≤ S.card := by
        have hle : Syracuse3Adic.occCount L (K + 1) (Fin.cons a v) ≤ (S.card : ℝ) := by
          unfold Syracuse3Adic.occCount
          have hbij : (S.card : ℝ) = ∑ n ∈ Finset.Icc 1 (K + 1),
              if n - 1 ∈ S then (1 : ℝ) else 0 := by
            rw [← Finset.sum_filter]
            have himg : Finset.image (fun k => k + 1) S = (Finset.Icc 1 (K + 1)).filter (fun n => n - 1 ∈ S) := by
              ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
              constructor
              · rintro ⟨k, hk, rfl⟩
                have hkK : k < K + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
                exact ⟨⟨by omega, by omega⟩, by simpa using hk⟩
              · rintro ⟨⟨h1, h2⟩, hm⟩
                exact ⟨n - 1, hm, by omega⟩
            rw [← himg, Finset.sum_const, nsmul_eq_mul, mul_one,
                Finset.card_image_of_injective _ (fun _ _ h => by omega)]
          rw [hbij]
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hnK : n ≤ K + 1 := (Finset.mem_Icc.mp hn).2
          rw [dite_eq_left hnK]
          split_ifs with hrfp hmem
          · exact le_rfl
          · exfalso
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
            have hpre_eq : Syracuse3Adic.prefixWord (k + 1) hnK (Fin.cons a v) =
                Fin.cons a (Syracuse3Adic.prefixWord k (by omega) v) := by
              ext i; refine Fin.cases rfl (fun _ => rfl) i
            rw [hpre_eq] at hrfp
            have hhit := Syracuse3Adic.revFirstPassage_cons_imp_hitWin a _ hrfp
            exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hhit⟩)
          · norm_num
          · exact le_rfl
        exact_mod_cast (hocc.trans hle)
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      set k₁ := S.min' hS_ne
      set k₂ := S.max' hS_ne
      have hk₁_mem : k₁ ∈ S := Finset.min'_mem S hS_ne
      have hk₂_mem : k₂ ∈ S := Finset.max'_mem S hS_ne
      have hsub : S ⊆ Finset.Icc k₁ k₂ := fun k hk =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩
      have hdiff : k₁ + (M - 1) ≤ k₂ := by
        have h1 : S.card ≤ (Finset.Icc k₁ k₂).card := Finset.card_le_card hsub
        rw [Nat.card_Icc] at h1
        have h12 : k₁ ≤ k₂ := Finset.min'_le S k₂ hk₂_mem
        omega
      have hk₁_K : k₁ ≤ K := by have := Finset.mem_range.mp (Finset.mem_filter.mp hk₁_mem).1; omega
      have hk₂_K : k₂ ≤ K := by have := Finset.mem_range.mp (Finset.mem_filter.mp hk₂_mem).1; omega
      have hhit₁ : Syracuse3Adic.HitWin L a k₁ (Syracuse3Adic.prefixWord k₁ hk₁_K v) := by
        obtain ⟨_, h⟩ := (Finset.mem_filter.mp hk₁_mem).2; exact h
      have hhit₂ : Syracuse3Adic.HitWin L a k₂ (Syracuse3Adic.prefixWord k₂ hk₂_K v) := by
        obtain ⟨_, h⟩ := (Finset.mem_filter.mp hk₂_mem).2; exact h
      have hfirst₁ : FirstHit k₁ (Syracuse3Adic.prefixWord k₁ hk₁_K v) := by
        refine ⟨hhit₁, fun j hj hcontra => ?_⟩
        rw [Syracuse3Adic.prefixWord_prefixWord hj.le hk₁_K v] at hcontra
        have hj_mem : j ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hj.le.trans hk₁_K, hcontra⟩
        have := Finset.min'_le S j hj_mem
        omega
      exact ⟨k₁, Finset.mem_range.mpr (by omega), k₂, Finset.mem_Icc.mpr ⟨hdiff, hk₂_K⟩,
        hk₁_K, hk₂_K, hfirst₁, hhit₂⟩
    -- Union-bound over `(k₁, k₂)`
    let pairTerm (k₁ k₂ : ℕ) (v : Fin K → ℕ) : ℝ :=
      if hk₁ : k₁ ≤ K then if hk₂ : k₂ ≤ K then
        if FirstHit k₁ (Syracuse3Adic.prefixWord k₁ hk₁ v) ∧
           Syracuse3Adic.HitWin L a k₂ (Syracuse3Adic.prefixWord k₂ hk₂ v)
        then Syracuse3Adic.wordWeight v else 0 else 0 else 0
    have hsum_pt : ∀ v : Fin K → ℕ,
        (Syracuse3Adic.wordWeight v *
          if (M : ℝ) ≤ Syracuse3Adic.occCount L (K + 1) (Fin.cons a v) then (1 : ℝ) else 0) ≤
        ∑ k₁ ∈ Finset.range (K + 1), ∑ k₂ ∈ Finset.Icc (k₁ + (M - 1)) K, pairTerm k₁ k₂ v := by
      intro v
      have hnn : ∀ k₁ k₂, 0 ≤ pairTerm k₁ k₂ v := fun k₁ k₂ => by
        dsimp only [pairTerm]; split_ifs <;> [exact Syracuse3Adic.wordWeight_nonneg v; exact le_rfl; exact le_rfl; exact le_rfl]
      by_cases hocc : (M : ℝ) ≤ Syracuse3Adic.occCount L (K + 1) (Fin.cons a v)
      · rw [ite_eq_left hocc, mul_one]
        obtain ⟨k₁, hk₁_mem, k₂, hk₂_mem, hk₁, hk₂, hf₁, hh₂⟩ := hex_pair v hocc
        calc Syracuse3Adic.wordWeight v
            = pairTerm k₁ k₂ v := by dsimp only [pairTerm]; rw [dite_eq_left hk₁, dite_eq_left hk₂, ite_eq_left ⟨hf₁, hh₂⟩]
          _ ≤ ∑ k₂' ∈ Finset.Icc (k₁ + (M - 1)) K, pairTerm k₁ k₂' v :=
              Finset.single_le_sum (fun _ _ => hnn k₁ _) hk₂_mem
          _ ≤ ∑ k₁' ∈ Finset.range (K + 1), ∑ k₂' ∈ Finset.Icc (k₁' + (M - 1)) K, pairTerm k₁' k₂' v :=
              Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _) hk₁_mem
      · rw [ite_eq_right hocc, mul_zero]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _
    have hsumm_pair : ∀ k₁ k₂, Summable (pairTerm k₁ k₂) := fun k₁ k₂ => by
      dsimp only [pairTerm]
      by_cases hk₁ : k₁ ≤ K
      · simp_rw [dite_eq_left hk₁]
        by_cases hk₂ : k₂ ≤ K
        · simp_rw [dite_eq_left hk₂]; exact Syracuse3Adic.summable_wordWeight_ite K _
        · simp_rw [dite_eq_right hk₂]; exact summable_zero
      · simp_rw [dite_eq_right hk₁]; exact summable_zero
    have htsum_pair_le : ∀ k₁ ∈ Finset.range (K + 1), ∀ k₂ ∈ Finset.Icc (k₁ + (M - 1)) K,
        (∑' v : Fin K → ℕ, pairTerm k₁ k₂ v) ≤
          (∑' u : Fin k₁ → ℕ, if FirstHit k₁ u then Syracuse3Adic.wordWeight u else 0) *
          (Syracuse3Adic.q4 ^ (a + 1) * Syracuse3Adic.r4 ^ (k₂ - k₁)) := by
      intro k₁ hk₁_mem k₂ hk₂_mem
      have hk₁ : k₁ ≤ K := by have := Finset.mem_range.mp hk₁_mem; omega
      have hk₂ : k₂ ≤ K := (Finset.mem_Icc.mp hk₂_mem).2
      have hk₁₂ : k₁ ≤ k₂ := by have := (Finset.mem_Icc.mp hk₂_mem).1; omega
      dsimp only [pairTerm]
      simp_rw [dite_eq_left hk₁, dite_eq_left hk₂]
      have h := Syracuse3Adic.tsum_prefix_and_tail_le (M := K) (k := k₁) (m := k₂) hk₁₂ hk₂
        (FirstHit k₁)
        (fun t => (2 : ℝ) ^ Syracuse3Adic.wordSum t < (3 : ℝ) ^ (k₂ - k₁) * (2 : ℝ) ^ (a + 1))
        (fun v => FirstHit k₁ (Syracuse3Adic.prefixWord k₁ hk₁ v) ∧
          Syracuse3Adic.HitWin L a k₂ (Syracuse3Adic.prefixWord k₂ hk₂ v))
        (fun v ⟨hf₁, hh₂⟩ => by
          refine ⟨hf₁, ?_⟩
          have hsum_eq := Syracuse3Adic.wordSum_prefix_add_suffix hk₁₂ (Syracuse3Adic.prefixWord k₂ hk₂ v)
          rw [Syracuse3Adic.prefixWord_prefixWord hk₁₂ hk₂ v] at hsum_eq
          exact Syracuse3Adic.hitWin_tail_bound hL hk₁₂ hsum_eq hf₁.1 hh₂)
      exact h.trans (mul_le_mul_of_nonneg_left (Syracuse3Adic.prob_walk_below_pow_two (k₂ - k₁) a)
        (tsum_nonneg fun u => by split_ifs <;> [exact Syracuse3Adic.wordWeight_nonneg u; exact le_rfl]))
    -- FirstHit probabilities sum to `≤ 1`
    have hfirst_sum_le : ∑ k₁ ∈ Finset.range (K + 1),
        (∑' u : Fin k₁ → ℕ, if FirstHit k₁ u then Syracuse3Adic.wordWeight u else 0) ≤ 1 := by
      have hlift : ∀ k₁ ∈ Finset.range (K + 1),
          (∑' u : Fin k₁ → ℕ, if FirstHit k₁ u then Syracuse3Adic.wordWeight u else 0) =
            ∑' v : Fin K → ℕ, if hk₁ : k₁ ≤ K then
              if FirstHit k₁ (Syracuse3Adic.prefixWord k₁ hk₁ v) then Syracuse3Adic.wordWeight v else 0 else 0 := by
        intro k₁ hk₁_mem
        have hk₁ : k₁ ≤ K := by have := Finset.mem_range.mp hk₁_mem; omega
        simp_rw [dite_eq_left hk₁]
        exact (Syracuse3Adic.tsum_lift_prefix_ite hk₁ (FirstHit k₁)).symm
      rw [Finset.sum_congr rfl hlift]
      have hsum_k : ∀ k₁ ∈ Finset.range (K + 1), Summable (fun v : Fin K → ℕ =>
          if hk₁ : k₁ ≤ K then if FirstHit k₁ (Syracuse3Adic.prefixWord k₁ hk₁ v)
          then Syracuse3Adic.wordWeight v else 0 else 0) := by
        intro k₁ _
        by_cases hk₁ : k₁ ≤ K
        · simp_rw [dite_eq_left hk₁]; exact Syracuse3Adic.summable_wordWeight_ite K _
        · simp_rw [dite_eq_right hk₁]; exact summable_zero
      rw [← Summable.tsum_finsetSum hsum_k]
      calc _ ≤ ∑' v : Fin K → ℕ, Syracuse3Adic.wordWeight v := by
            refine Summable.tsum_le_tsum (fun v => ?_) (summable_sum hsum_k) (Syracuse3Adic.summable_wordWeight K)
            by_cases hex : ∃ k₁ ∈ Finset.range (K + 1), ∃ hk₁ : k₁ ≤ K,
                FirstHit k₁ (Syracuse3Adic.prefixWord k₁ hk₁ v)
            · obtain ⟨k₀, hk₀_mem, hk₀, hf₀⟩ := hex
              rw [Finset.sum_eq_single k₀ _ (fun h => absurd hk₀_mem h), dite_eq_left hk₀, ite_eq_left hf₀]
              intro k₁ hk₁_mem hne
              have hk₁ : k₁ ≤ K := by have := Finset.mem_range.mp hk₁_mem; omega
              rw [dite_eq_left hk₁, ite_eq_right]
              intro hf₁
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have := hf₀.2 k₁ hlt; rw [Syracuse3Adic.prefixWord_prefixWord hlt.le hk₀ v] at this; exact this hf₁.1
              · have := hf₁.2 k₀ hgt; rw [Syracuse3Adic.prefixWord_prefixWord hgt.le hk₁ v] at this; exact this hf₀.1
            · push Not at hex
              rw [Finset.sum_eq_zero fun k₁ hk₁_mem => by
                have hk₁ : k₁ ≤ K := by have := Finset.mem_range.mp hk₁_mem; omega
                rw [dite_eq_left hk₁, ite_eq_right (hex k₁ hk₁_mem hk₁)]]
              exact Syracuse3Adic.wordWeight_nonneg v
        _ = 1 := Syracuse3Adic.tsum_wordWeight K
    -- Tail geometric sum `∑_{d ≥ M-1} r4^d ≤ 25 * (24/25)^{M-1}`
    have hgeom_tail : ∀ k₁ : ℕ,
        ∑ k₂ ∈ Finset.Icc (k₁ + (M - 1)) K, Syracuse3Adic.r4 ^ (k₂ - k₁) ≤
          25 * (24 / 25 : ℝ) ^ (M - 1) := by
      intro k₁
      calc ∑ k₂ ∈ Finset.Icc (k₁ + (M - 1)) K, Syracuse3Adic.r4 ^ (k₂ - k₁)
          ≤ ∑ k₂ ∈ Finset.Icc (k₁ + (M - 1)) K, (24 / 25 : ℝ) ^ (k₂ - k₁) :=
            Finset.sum_le_sum fun k₂ _ => pow_le_pow_left₀ Syracuse3Adic.r4_nonneg Syracuse3Adic.r4_le_bound _
        _ ≤ ∑' j : ℕ, (24 / 25 : ℝ) ^ ((M - 1) + j) := by
            have hshift : ∑ k₂ ∈ Finset.Icc (k₁ + (M - 1)) K, (24 / 25 : ℝ) ^ (k₂ - k₁) =
                ∑ j ∈ Finset.range (K + 1 - (k₁ + (M - 1))), (24 / 25 : ℝ) ^ ((M - 1) + j) := by
              refine Finset.sum_nbij (fun k₂ => k₂ - (k₁ + (M - 1))) ?_ ?_ ?_ ?_
              · intro k₂ hk₂; simp only [Finset.mem_Icc, Finset.mem_range] at hk₂ ⊢; omega
              · intro x hx y hy heq
                simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy; dsimp only at heq; omega
              · intro j hj
                simp only [Finset.coe_range, Set.mem_Iio] at hj
                exact ⟨k₁ + (M - 1) + j, by simp only [Finset.coe_Icc, Set.mem_Icc]; omega, by dsimp only; omega⟩
              · intro k₂ hk₂
                simp only [Finset.mem_Icc] at hk₂
                congr 1; omega
            rw [hshift]
            exact Summable.sum_le_tsum _ (fun _ _ => by positivity)
              (((summable_geometric_of_lt_one (by norm_num) (by norm_num : (24 / 25 : ℝ) < 1)).mul_left
                ((24 / 25 : ℝ) ^ (M - 1))).congr fun j => by rw [pow_add])
        _ = 25 * (24 / 25 : ℝ) ^ (M - 1) := by
            simp_rw [pow_add]
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 24 / 25) (by norm_num : (24 / 25 : ℝ) < 1)]
            ring
    have hsum_lhs : Summable (fun v : Fin K → ℕ => Syracuse3Adic.wordWeight v *
        if (M : ℝ) ≤ Syracuse3Adic.occCount L (K + 1) (Fin.cons a v) then (1 : ℝ) else 0) :=
      Summable.of_nonneg_of_le (fun v => by split_ifs <;> simp [Syracuse3Adic.wordWeight_nonneg v])
        (fun v => by split_ifs <;> simp [Syracuse3Adic.wordWeight_nonneg v])
        (Syracuse3Adic.summable_wordWeight K)
    calc (∑' v : Fin K → ℕ, Syracuse3Adic.wordWeight v *
            if (M : ℝ) ≤ Syracuse3Adic.occCount L (K + 1) (Fin.cons a v) then (1 : ℝ) else 0)
        ≤ ∑' v : Fin K → ℕ, ∑ k₁ ∈ Finset.range (K + 1), ∑ k₂ ∈ Finset.Icc (k₁ + (M - 1)) K, pairTerm k₁ k₂ v :=
          Summable.tsum_le_tsum hsum_pt hsum_lhs
            (summable_sum fun k₁ _ => summable_sum fun k₂ _ => hsumm_pair k₁ k₂)
      _ = ∑ k₁ ∈ Finset.range (K + 1), ∑ k₂ ∈ Finset.Icc (k₁ + (M - 1)) K, ∑' v : Fin K → ℕ, pairTerm k₁ k₂ v := by
          rw [Summable.tsum_finsetSum fun k₁ _ => summable_sum fun k₂ _ => hsumm_pair k₁ k₂]
          refine Finset.sum_congr rfl fun k₁ _ => Summable.tsum_finsetSum fun k₂ _ => hsumm_pair k₁ k₂
      _ ≤ ∑ k₁ ∈ Finset.range (K + 1),
            (∑' u : Fin k₁ → ℕ, if FirstHit k₁ u then Syracuse3Adic.wordWeight u else 0) *
              (25 * Syracuse3Adic.q4 ^ (a + 1) * (24 / 25 : ℝ) ^ (M - 1)) := by
          refine Finset.sum_le_sum fun k₁ hk₁ => ?_
          calc ∑ k₂ ∈ Finset.Icc (k₁ + (M - 1)) K, ∑' v : Fin K → ℕ, pairTerm k₁ k₂ v
              ≤ ∑ k₂ ∈ Finset.Icc (k₁ + (M - 1)) K,
                  (∑' u : Fin k₁ → ℕ, if FirstHit k₁ u then Syracuse3Adic.wordWeight u else 0) *
                    (Syracuse3Adic.q4 ^ (a + 1) * Syracuse3Adic.r4 ^ (k₂ - k₁)) :=
                Finset.sum_le_sum fun k₂ hk₂ => htsum_pair_le k₁ hk₁ k₂ hk₂
            _ = (∑' u : Fin k₁ → ℕ, if FirstHit k₁ u then Syracuse3Adic.wordWeight u else 0) *
                  (Syracuse3Adic.q4 ^ (a + 1) * ∑ k₂ ∈ Finset.Icc (k₁ + (M - 1)) K, Syracuse3Adic.r4 ^ (k₂ - k₁)) := by
                rw [← Finset.mul_sum, ← Finset.mul_sum]
            _ ≤ _ := by
                refine mul_le_mul_of_nonneg_left ?_
                  (tsum_nonneg fun u => by split_ifs <;> [exact Syracuse3Adic.wordWeight_nonneg u; exact le_rfl])
                have := mul_le_mul_of_nonneg_left (hgeom_tail k₁) (pow_nonneg Syracuse3Adic.q4_pos.le (a + 1))
                linarith
      _ = (∑ k₁ ∈ Finset.range (K + 1),
            ∑' u : Fin k₁ → ℕ, if FirstHit k₁ u then Syracuse3Adic.wordWeight u else 0) *
            (25 * Syracuse3Adic.q4 ^ (a + 1) * (24 / 25 : ℝ) ^ (M - 1)) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (25 * Syracuse3Adic.q4 ^ (a + 1) * (24 / 25 : ℝ) ^ (M - 1)) :=
          mul_le_mul_of_nonneg_right hfirst_sum_le
            (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg Syracuse3Adic.q4_pos.le _)) (by positivity))
      _ = 25 * Syracuse3Adic.q4 ^ (a + 1) * (24 / 25 : ℝ) ^ (M - 1) := one_mul _
  -- Split `a` at `10 * (a + 1) < M - 1` vs `M - 1 ≤ 10 * (a + 1)`
  have hpow40 : (2 : ℝ) * (24 / 25 : ℝ) ^ 40 ≤ (977 / 1000 : ℝ) ^ 40 := by norm_num
  have hpow10 : (1 / 2 : ℝ) ≤ (977 / 1000 : ℝ) ^ 10 := by norm_num
  have hlo_bound : ∀ a : ℕ, 10 * (a + 1) < M - 1 →
      Syracuse3Adic.q4 ^ (a + 1) * (24 / 25 : ℝ) ^ (M - 1) ≤ (977 / 1000 : ℝ) ^ (M - 1) := by
    intro a ha
    have h40 : (Syracuse3Adic.q4 ^ (a + 1) * (24 / 25 : ℝ) ^ (M - 1)) ^ 40 ≤
        ((977 / 1000 : ℝ) ^ (M - 1)) ^ 40 := by
      have hq4_40 : (Syracuse3Adic.q4 ^ (a + 1)) ^ 40 = (2 : ℝ) ^ (10 * (a + 1)) := by
        rw [← pow_mul, show (a + 1) * 40 = 4 * (10 * (a + 1)) by ring, pow_mul, Syracuse3Adic.q4_pow_four]
      rw [mul_pow, hq4_40]
      have h2le : (2 : ℝ) ^ (10 * (a + 1)) ≤ (2 : ℝ) ^ (M - 1) :=
        pow_le_pow_right₀ (by norm_num) ha.le
      calc (2 : ℝ) ^ (10 * (a + 1)) * ((24 / 25 : ℝ) ^ (M - 1)) ^ 40
          = (2 : ℝ) ^ (10 * (a + 1)) * ((24 / 25 : ℝ) ^ 40) ^ (M - 1) := by
            congr 1; rw [← pow_mul, mul_comm (M - 1) 40, pow_mul]
        _ ≤ (2 : ℝ) ^ (M - 1) * ((24 / 25 : ℝ) ^ 40) ^ (M - 1) :=
            mul_le_mul_of_nonneg_right h2le (by positivity)
        _ = (2 * (24 / 25 : ℝ) ^ 40) ^ (M - 1) := (mul_pow _ _ _).symm
        _ ≤ ((977 / 1000 : ℝ) ^ 40) ^ (M - 1) := pow_le_pow_left₀ (by positivity) hpow40 _
        _ = ((977 / 1000 : ℝ) ^ (M - 1)) ^ 40 := by
            rw [← pow_mul (977 / 1000 : ℝ) 40 (M - 1), mul_comm 40 (M - 1), pow_mul]
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity : (0 : ℝ) ≤ (977 / 1000 : ℝ) ^ (M - 1)) (by decide : 40 ≠ 0)
    linarith
  have hsum_outer : Summable (fun a : ℕ =>
      Syracuse3Adic.geomWeight a * ∑' v : Fin K → ℕ, Syracuse3Adic.wordWeight v *
        if (M : ℝ) ≤ Syracuse3Adic.occCount L (K + 1) (Fin.cons a v) then (1 : ℝ) else 0) :=
    Summable.of_nonneg_of_le
      (fun a => mul_nonneg (Syracuse3Adic.geomWeight_nonneg a)
        (tsum_nonneg fun v => by split_ifs <;> simp [Syracuse3Adic.wordWeight_nonneg v]))
      (fun a => by simpa using mul_le_mul_of_nonneg_left (hcond_le1 a) (Syracuse3Adic.geomWeight_nonneg a))
      Syracuse3Adic.summable_geomWeight
  -- Bound pointwise by `(if 10 * (a + 1) < M - 1 then geomWeight a * (25 * 0.977^{M-1}) else geomWeight a)`
  let g_dom : ℕ → ℝ := fun a =>
    (if 10 * (a + 1) < M - 1 then Syracuse3Adic.geomWeight a * (25 * (977 / 1000 : ℝ) ^ (M - 1)) else 0) +
    (if M - 1 ≤ 10 * (a + 1) then Syracuse3Adic.geomWeight a else 0)
  have hg1 : Summable (fun a : ℕ =>
      if 10 * (a + 1) < M - 1 then Syracuse3Adic.geomWeight a * (25 * (977 / 1000 : ℝ) ^ (M - 1)) else 0) :=
    Summable.of_nonneg_of_le
      (fun a => by split_ifs <;> [exact mul_nonneg (Syracuse3Adic.geomWeight_nonneg a) (by positivity); exact le_rfl])
      (fun a => by split_ifs <;> [exact le_rfl; exact mul_nonneg (Syracuse3Adic.geomWeight_nonneg a) (by positivity)])
      (Syracuse3Adic.summable_geomWeight.mul_right _)
  have hg2 : Summable (fun a : ℕ =>
      if M - 1 ≤ 10 * (a + 1) then Syracuse3Adic.geomWeight a else 0) :=
    Summable.of_nonneg_of_le (fun a => by split_ifs <;> [exact Syracuse3Adic.geomWeight_nonneg a; exact le_rfl])
      (fun a => by split_ifs <;> [exact le_rfl; exact Syracuse3Adic.geomWeight_nonneg a])
      Syracuse3Adic.summable_geomWeight
  have hpt_dom : ∀ a : ℕ,
      Syracuse3Adic.geomWeight a * (∑' v : Fin K → ℕ, Syracuse3Adic.wordWeight v *
        if (M : ℝ) ≤ Syracuse3Adic.occCount L (K + 1) (Fin.cons a v) then (1 : ℝ) else 0) ≤ g_dom a := by
    intro a
    dsimp only [g_dom]
    by_cases hlt : 10 * (a + 1) < M - 1
    · rw [ite_eq_left hlt, ite_eq_right (by omega), add_zero]
      refine mul_le_mul_of_nonneg_left ((hcond_exp a).trans ?_) (Syracuse3Adic.geomWeight_nonneg a)
      have := hlo_bound a hlt; linarith
    · rw [ite_eq_right hlt, ite_eq_left (by omega), zero_add]
      simpa using mul_le_mul_of_nonneg_left (hcond_le1 a) (Syracuse3Adic.geomWeight_nonneg a)
  have hpart1 : (∑' a : ℕ, if 10 * (a + 1) < M - 1
      then Syracuse3Adic.geomWeight a * (25 * (977 / 1000 : ℝ) ^ (M - 1)) else 0) ≤
      25 * (977 / 1000 : ℝ) ^ (M - 1) := by
    calc _ ≤ ∑' a : ℕ, Syracuse3Adic.geomWeight a * (25 * (977 / 1000 : ℝ) ^ (M - 1)) :=
          Summable.tsum_le_tsum
            (fun a => by split_ifs <;> [exact le_rfl; exact mul_nonneg (Syracuse3Adic.geomWeight_nonneg a) (by positivity)])
            hg1 (Syracuse3Adic.summable_geomWeight.mul_right _)
      _ = (∑' a : ℕ, Syracuse3Adic.geomWeight a) * (25 * (977 / 1000 : ℝ) ^ (M - 1)) := tsum_mul_right
      _ = 25 * (977 / 1000 : ℝ) ^ (M - 1) := by rw [Syracuse3Adic.tsum_geomWeight, one_mul]
  have hpart2 : (∑' a : ℕ, if M - 1 ≤ 10 * (a + 1) then Syracuse3Adic.geomWeight a else 0) ≤
      2 * (977 / 1000 : ℝ) ^ (M - 1) := by
    set a₀ : ℕ := (M - 2) / 10
    have hiff : ∀ a : ℕ, M - 1 ≤ 10 * (a + 1) ↔ a₀ ≤ a := fun a => by dsimp only [a₀]; omega
    have hge10 : M - 1 ≤ 10 * (a₀ + 1) := (hiff a₀).mpr le_rfl
    have hrew2 : (∑' a : ℕ, if M - 1 ≤ 10 * (a + 1) then Syracuse3Adic.geomWeight a else 0) =
        (1 / 2 : ℝ) ^ a₀ := by
      let f_hi : ℕ → ℕ := fun j => a₀ + j
      have hf_inj : Function.Injective f_hi := fun j₁ j₂ h => by dsimp only [f_hi] at h; omega
      have hsupp : Function.support (fun a : ℕ =>
          if M - 1 ≤ 10 * (a + 1) then Syracuse3Adic.geomWeight a else 0) ⊆
          Set.range f_hi := by
        intro a ha
        rw [Function.mem_support] at ha
        by_cases h : M - 1 ≤ 10 * (a + 1)
        · have ha_ge : a₀ ≤ a := (hiff a).mp h
          exact ⟨a - a₀, by dsimp only [f_hi]; omega⟩
        · exact absurd (ite_eq_right h) ha
      rw [← tsum_subtype_eq_of_support_subset hsupp, ← (Equiv.ofInjective f_hi hf_inj).tsum_eq]
      change (∑' j : ℕ, if M - 1 ≤ 10 * (a₀ + j + 1) then Syracuse3Adic.geomWeight (a₀ + j) else 0) = _
      have hall : ∀ j : ℕ, (if M - 1 ≤ 10 * (a₀ + j + 1) then Syracuse3Adic.geomWeight (a₀ + j) else 0) =
          (1 / 2 : ℝ) ^ a₀ * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j) := fun j => by
        rw [ite_eq_left (by omega)]
        unfold Syracuse3Adic.geomWeight
        rw [one_div, ← pow_succ' (2 : ℝ)⁻¹ j, ← pow_add, add_assoc, inv_pow]
      simp_rw [hall]
      rw [tsum_mul_left, tsum_mul_left,
          tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      ring
    rw [hrew2]
    -- Show `(1/2)^{a₀} = 2 * (1/2)^{a₀ + 1} ≤ 2 * (977/1000)^{M - 1}`
    have h10 : ((1 / 2 : ℝ) ^ (a₀ + 1)) ^ 10 ≤ ((977 / 1000 : ℝ) ^ (M - 1)) ^ 10 := by
      calc ((1 / 2 : ℝ) ^ (a₀ + 1)) ^ 10
          = (1 / 2 : ℝ) ^ (10 * (a₀ + 1)) := by rw [← pow_mul, mul_comm]
        _ ≤ (1 / 2 : ℝ) ^ (M - 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hge10
        _ ≤ ((977 / 1000 : ℝ) ^ 10) ^ (M - 1) := pow_le_pow_left₀ (by norm_num) hpow10 _
        _ = ((977 / 1000 : ℝ) ^ (M - 1)) ^ 10 := by rw [← pow_mul, mul_comm 10 (M - 1), pow_mul]
    have hle : (1 / 2 : ℝ) ^ (a₀ + 1) ≤ (977 / 1000 : ℝ) ^ (M - 1) := by
      by_contra hgt; push Not at hgt
      have := pow_lt_pow_left₀ hgt (by positivity) (by decide : 10 ≠ 0); linarith
    rw [pow_succ'] at hle; linarith
  calc (∑' a : ℕ, Syracuse3Adic.geomWeight a *
          ∑' v : Fin K → ℕ, Syracuse3Adic.wordWeight v *
            if (M : ℝ) ≤ Syracuse3Adic.occCount L (K + 1) (Fin.cons a v) then (1 : ℝ) else 0)
      ≤ ∑' a : ℕ, g_dom a := Summable.tsum_le_tsum hpt_dom hsum_outer (hg1.add hg2)
    _ = (∑' a : ℕ, if 10 * (a + 1) < M - 1
            then Syracuse3Adic.geomWeight a * (25 * (977 / 1000 : ℝ) ^ (M - 1)) else 0) +
        (∑' a : ℕ, if M - 1 ≤ 10 * (a + 1) then Syracuse3Adic.geomWeight a else 0) :=
        Summable.tsum_add hg1 hg2
    _ ≤ 25 * (977 / 1000 : ℝ) ^ (M - 1) + 2 * (977 / 1000 : ℝ) ^ (M - 1) := add_le_add hpart1 hpart2
    _ = 27 * (977 / 1000 : ℝ) ^ (M - 1) := by ring

/-- Layer-cake weak-(1,1) average bound on an opaque function `g : ZMod Q → [0, 1]`. -/
private lemma avg_le_of_weak11_w258 {Q : ℕ} [NeZero Q] {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (g : ZMod Q → ℝ) (hg_nn : ∀ y, 0 ≤ g y) (hg_le1 : ∀ y, g y ≤ 1)
    (hweak : ∀ lam : ℝ, 0 < lam →
      ((Q : ℝ)⁻¹ * ((Finset.univ.filter (fun y : ZMod Q => lam < g y)).card : ℝ)) ≤ δ / lam) :
    ((Q : ℝ)⁻¹ * ∑ y : ZMod Q, g y) ≤ δ * (1 + Real.log (1 / δ)) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
  have hpt_g : ∀ y : ZMod Q, g y = ∫ lam in (0 : ℝ)..1, if lam < g y then (1 : ℝ) else 0 := by
    intro y
    have hae : (fun lam : ℝ => if lam < g y then (1 : ℝ) else 0) =ᵐ[volume.restrict (Set.Ioc 0 1)]
        (Set.Ioc 0 (g y)).indicator (fun _ => (1 : ℝ)) := by
      have hne : ({g y} : Set ℝ)ᶜ ∈ ae (volume.restrict (Set.Ioc 0 1)) := by
        rw [mem_ae_iff, compl_compl, Measure.restrict_apply (measurableSet_singleton (g y))]
        exact measure_mono_null Set.inter_subset_left Real.volume_singleton
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc, hne] with lam hlam hneq
      change lam ∈ Set.Ioc 0 1 at hlam
      change lam ≠ g y at hneq
      by_cases hlt : lam < g y
      · rw [ite_eq_left hlt, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hlam.1, hlt.le⟩)]
      · rw [ite_eq_right hlt, Set.indicator_of_notMem fun h => hlt (lt_of_le_of_ne (Set.mem_Ioc.mp h).2 hneq)]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae hae,
        integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right (hg_le1 y)),
        setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith [hg_nn y]), smul_eq_mul, mul_one, sub_zero]
  have hint_y : ∀ y : ZMod Q,
      IntegrableOn (fun lam : ℝ => if lam < g y then (1 : ℝ) else 0) (Set.Ioc 0 1) volume := fun y => by
    have hae : (fun lam : ℝ => if lam < g y then (1 : ℝ) else 0) =ᵐ[volume.restrict (Set.Ioc 0 1)]
        (Set.Ioc 0 (g y)).indicator (fun _ => (1 : ℝ)) := by
      have hne : ({g y} : Set ℝ)ᶜ ∈ ae (volume.restrict (Set.Ioc 0 1)) := by
        rw [mem_ae_iff, compl_compl, Measure.restrict_apply (measurableSet_singleton (g y))]
        exact measure_mono_null Set.inter_subset_left Real.volume_singleton
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc, hne] with lam hlam hneq
      change lam ∈ Set.Ioc 0 1 at hlam
      change lam ≠ g y at hneq
      by_cases hlt : lam < g y
      · rw [ite_eq_left hlt, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hlam.1, hlt.le⟩)]
      · rw [ite_eq_right hlt, Set.indicator_of_notMem fun h => hlt (lt_of_le_of_ne (Set.mem_Ioc.mp h).2 hneq)]
    have hind : IntegrableOn ((Set.Ioc 0 (g y)).indicator (fun _ => (1 : ℝ))) (Set.Ioc 0 1) volume :=
      ((integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))).integrableOn
    exact hind.congr hae.symm
  let tailG : ℝ → ℝ := fun lam =>
    (Q : ℝ)⁻¹ * ((Finset.univ.filter (fun y : ZMod Q => lam < g y)).card : ℝ)
  have hsum_int : ((Q : ℝ)⁻¹ * ∑ y : ZMod Q, g y) = ∫ lam in (0 : ℝ)..1, tailG lam := by
    have h1 : ∑ y : ZMod Q, g y =
        ∑ y : ZMod Q, ∫ lam in Set.Ioc (0 : ℝ) 1, if lam < g y then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun y _ => (hpt_g y).trans (intervalIntegral.integral_of_le zero_le_one)
    rw [h1, intervalIntegral.integral_of_le zero_le_one,
        ← integral_finsetSum Finset.univ fun y _ => hint_y y,
        ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun lam _ => ?_
    dsimp only [tailG]
    rw [Finset.sum_boole]
  have htailG_int : IntervalIntegrable tailG volume 0 1 := by
    have hrew : tailG = fun lam => (Q : ℝ)⁻¹ * ∑ y : ZMod Q, if lam < g y then (1 : ℝ) else 0 := by
      ext lam; dsimp only [tailG]; rw [Finset.sum_boole]
    rw [hrew, intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (integrable_finsetSum Finset.univ fun y _ => hint_y y).const_mul _
  rw [hsum_int, ← intervalIntegral.integral_add_adjacent_intervals
      (htailG_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hδ_pos.le, hδ_le1⟩))))
      (htailG_int.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hδ_pos.le, hδ_le1⟩))))]
  have h1 : ∫ lam in (0 : ℝ)..δ, tailG lam ≤ δ := by
    have hle1 : ∀ lam, tailG lam ≤ 1 := fun lam => by
      dsimp only [tailG]
      have hcard : (Finset.univ.filter (fun y : ZMod Q => lam < g y)).card ≤ Q := by
        calc _ ≤ Fintype.card (ZMod Q) := Finset.card_le_univ _
          _ = Q := ZMod.card Q
      rw [inv_mul_le_iff₀ hQ_pos, mul_one]; exact_mod_cast hcard
    calc ∫ lam in (0 : ℝ)..δ, tailG lam
        ≤ ∫ _lam in (0 : ℝ)..δ, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hδ_pos.le
            (htailG_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hδ_pos.le, hδ_le1⟩))))
            intervalIntegrable_const fun lam _ => hle1 lam
      _ = δ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  have h2 : ∫ lam in δ..1, tailG lam ≤ δ * Real.log (1 / δ) := by
    have hcont : ContinuousOn (fun lam : ℝ => δ / lam) (Set.uIcc δ 1) :=
      ContinuousOn.div continuousOn_const continuousOn_id fun lam hlam => by
        rw [Set.uIcc_of_le hδ_le1] at hlam; linarith [hlam.1]
    calc ∫ lam in δ..1, tailG lam
        ≤ ∫ lam in δ..1, δ / lam :=
          intervalIntegral.integral_mono_on hδ_le1
            (htailG_int.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hδ_pos.le, hδ_le1⟩))))
            hcont.intervalIntegrable fun lam hlam => hweak lam (lt_of_lt_of_le hδ_pos hlam.1)
      _ = δ * Real.log (1 / δ) := by
          have hrew : Set.EqOn (fun lam : ℝ => δ / lam) (fun lam : ℝ => δ * lam⁻¹) (Set.uIcc δ 1) :=
            fun lam _ => div_eq_mul_inv δ lam
          rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_const_mul,
              integral_inv_of_pos hδ_pos one_pos]
  linarith

/-- **Pillar 2, Theorem 2 (`theorem_stopped_density_quantitative_weakL2`):**
Combining `theorem_occCount_exponential_tail` with Wave 257A's `corollary_syracuse_uniform_weakL2_of_bounded_Em`,
proves the uniform quantitative stopped-density set-measure bound (Wave 257B Thm 1A):
under `∀ k ≥ 1, pairExcess 3 2 k ≤ E_sup` (`0 ≤ E_sup`), there exists `C_stop > 0` such that
for EVERY `L > 1`, EVERY `N ≥ 1`, and EVERY nonempty `E : Finset (ZMod (3^N))` (with `δ = |E| / 3^N > 0`),
`3^{-N} ∑_{y ∈ E} H_stopped L N y ≤ C_stop * δ^{1/2} * (Real.log (20 / δ))^{3/2}`. -/
theorem theorem_stopped_density_quantitative_weakL2
    {E_sup : ℝ} (hE_nn : 0 ≤ E_sup)
    (hE_sup : ∀ k : ℕ, 1 ≤ k → pairExcess 3 2 k ≤ E_sup) :
    ∃ C_stop : ℝ, 0 < C_stop ∧
      ∀ (L : ℝ), 1 < L → ∀ (N : ℕ), 1 ≤ N →
        ∀ (E : Finset (ZMod (3 ^ N))), E.Nonempty →
          let δ : ℝ := (E.card : ℝ) / (3 : ℝ) ^ N
          ((3 : ℝ) ^ N)⁻¹ * ∑ y ∈ E, Syracuse3Adic.H_stopped L N y ≤
            C_stop * δ ^ (1 / 2 : ℝ) * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) := by
  have hWL2 := (corollary_syracuse_uniform_weakL2_of_bounded_Em hE_nn hE_sup).2.2
  set B2 : ℝ := 1212 * E_sup
  have hB2_nn : 0 ≤ B2 := by positivity
  have htail_WL2 : ∀ (N : ℕ) (t : ℝ), 0 < t → t ^ 2 * syrTail N t ≤ B2 := fun N t ht =>
    (hWL2 N t ht).1.trans (hWL2 N t ht).2.2
  -- Explicit constant `C_stop = 27 * (50 + 100) + 50 * (1 + 2 * B2)`
  set C_stop : ℝ := 4050 + 50 * (1 + 2 * B2)
  refine ⟨C_stop, by positivity, ?_⟩
  intro L hL N hN E hE_ne δ
  have h3N_pos : (0 : ℝ) < (3 : ℝ) ^ N := by positivity
  have hδ_pos : 0 < δ := div_pos (by exact_mod_cast hE_ne.card_pos) h3N_pos
  have hδ_le1 : δ ≤ 1 := by
    dsimp only [δ]; rw [div_le_one h3N_pos]
    have hcard : E.card ≤ Fintype.card (ZMod (3 ^ N)) := Finset.card_le_univ E
    rw [ZMod.card] at hcard; exact_mod_cast hcard
  have hlog20_gt2 : 2 < Real.log (20 / δ) := by
    have h1 : Real.exp 2 < 20 / δ := by
      have he2 : Real.exp 2 < 8 := by
        have h1 := Real.exp_one_lt_d9
        have hpos := Real.exp_pos 1
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      have h20 : (20 : ℝ) ≤ 20 / δ := le_div_iff₀ hδ_pos |>.mpr (by nlinarith)
      linarith
    have h2 := Real.log_lt_log (Real.exp_pos 2) h1
    rwa [Real.log_exp] at h2
  have hlog20_pos : 0 < Real.log (20 / δ) := by linarith
  -- Define `f = 1_E` and discrete Doob maximal function `g(y) = max_{1 ≤ n ≤ N} condExp3 _ f (proj3 _ y)`
  let f : ZMod (3 ^ N) → ℝ := fun y => if y ∈ E then 1 else 0
  have hf_nn : ∀ y, 0 ≤ f y := fun y => by dsimp only [f]; split_ifs <;> norm_num
  have hf_le1 : ∀ y, f y ≤ 1 := fun y => by dsimp only [f]; split_ifs <;> norm_num
  have hIcc_ne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  let g : ZMod (3 ^ N) → ℝ := fun y =>
    (Finset.Icc 1 N).sup' hIcc_ne fun n =>
      if hn : n ≤ N then Syracuse3Adic.condExp3 hn f (Syracuse3Adic.proj3 hn y) else 0
  have hg_nn : ∀ y, 0 ≤ g y := fun y => by
    have h1 := Finset.le_sup' (f := fun n =>
      if hn : n ≤ N then Syracuse3Adic.condExp3 hn f (Syracuse3Adic.proj3 hn y) else 0)
      (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
    rw [dite_eq_left hN] at h1
    exact (Syracuse3Adic.condExp3_nonneg hN hf_nn _).trans h1
  have hg_le1 : ∀ y, g y ≤ 1 := fun y => Finset.sup'_le hIcc_ne _ fun n hn => by
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    rw [dite_eq_left hnN]
    exact Syracuse3Adic.condExp3_le_one hnN hf_le1 _
  -- Step 1: Self-adjointness bound `3^{-N} ∑_{y ∈ E} H_stopped L N y ≤ E_w[occCount(w) * g(Y_N(w))]`
  have hSA_le : ((3 : ℝ) ^ N)⁻¹ * ∑ y ∈ E, Syracuse3Adic.H_stopped L N y ≤
      ∑' w : Fin N → ℕ, Syracuse3Adic.wordWeight w * (Syracuse3Adic.occCount L N w * g (Syracuse3Adic.wordY N w)) := by
    have hsumE : ∑ y ∈ E, Syracuse3Adic.H_stopped L N y =
        ∑ y : ZMod (3 ^ N), Syracuse3Adic.H_stopped L N y * f y := by
      have hfilt : Finset.univ.filter (fun y : ZMod (3 ^ N) => y ∈ E) = E := by ext y; simp
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => by dsimp only [f]; split_ifs <;> ring
    rw [hsumE, Syracuse3Adic.H_stopped_self_adjoint L N f]
    have hterm_le : ∀ n ∈ Finset.Icc 1 N,
        (if hn : n ≤ N then
          ∑' w : Fin N → ℕ,
            if Syracuse3Adic.RevFirstPassage L n (Syracuse3Adic.prefixWord n hn w) then
              Syracuse3Adic.wordWeight w * Syracuse3Adic.condExp3 hn f (Syracuse3Adic.proj3 hn (Syracuse3Adic.wordY N w))
            else 0 else 0) ≤
        ∑' w : Fin N → ℕ,
          if hn : n ≤ N then
            if Syracuse3Adic.RevFirstPassage L n (Syracuse3Adic.prefixWord n hn w) then
              Syracuse3Adic.wordWeight w * g (Syracuse3Adic.wordY N w)
            else 0 else 0 := by
      intro n hn_mem
      have hn : n ≤ N := (Finset.mem_Icc.mp hn_mem).2
      simp_rw [dite_eq_left hn]
      refine Summable.tsum_le_tsum (fun w => ?_) ?_ ?_
      · split_ifs with hrfp
        · refine mul_le_mul_of_nonneg_left ?_ (Syracuse3Adic.wordWeight_nonneg w)
          have hsup := Finset.le_sup' (f := fun k =>
            if hk : k ≤ N then Syracuse3Adic.condExp3 hk f (Syracuse3Adic.proj3 hk (Syracuse3Adic.wordY N w)) else 0)
            hn_mem
          rwa [dite_eq_left hn] at hsup
        · exact le_rfl
      · exact Summable.of_nonneg_of_le
          (fun w => by
            split_ifs
            · exact mul_nonneg (Syracuse3Adic.wordWeight_nonneg w) (Syracuse3Adic.condExp3_nonneg hn hf_nn _)
            · exact le_rfl)
          (fun w => by
            split_ifs
            · simpa using mul_le_mul_of_nonneg_left (Syracuse3Adic.condExp3_le_one hn hf_le1 _)
                (Syracuse3Adic.wordWeight_nonneg w)
            · exact Syracuse3Adic.wordWeight_nonneg w)
          (Syracuse3Adic.summable_wordWeight N)
      · exact Summable.of_nonneg_of_le
          (fun w => by
            split_ifs
            · exact mul_nonneg (Syracuse3Adic.wordWeight_nonneg w) (hg_nn _)
            · exact le_rfl)
          (fun w => by
            split_ifs
            · simpa using mul_le_mul_of_nonneg_left (hg_le1 _) (Syracuse3Adic.wordWeight_nonneg w)
            · exact Syracuse3Adic.wordWeight_nonneg w)
          (Syracuse3Adic.summable_wordWeight N)
    calc _ ≤ ∑ n ∈ Finset.Icc 1 N, ∑' w : Fin N → ℕ,
            if hn : n ≤ N then
              if Syracuse3Adic.RevFirstPassage L n (Syracuse3Adic.prefixWord n hn w) then
                Syracuse3Adic.wordWeight w * g (Syracuse3Adic.wordY N w)
              else 0 else 0 := Finset.sum_le_sum hterm_le
      _ = ∑' w : Fin N → ℕ, ∑ n ∈ Finset.Icc 1 N,
            if hn : n ≤ N then
              if Syracuse3Adic.RevFirstPassage L n (Syracuse3Adic.prefixWord n hn w) then
                Syracuse3Adic.wordWeight w * g (Syracuse3Adic.wordY N w)
              else 0 else 0 := by
          rw [← Summable.tsum_finsetSum fun n hn_mem => by
            have hn : n ≤ N := (Finset.mem_Icc.mp hn_mem).2
            simp_rw [dite_eq_left hn]
            exact Summable.of_nonneg_of_le
              (fun w => by
                split_ifs
                · exact mul_nonneg (Syracuse3Adic.wordWeight_nonneg w) (hg_nn _)
                · exact le_rfl)
              (fun w => by
                split_ifs
                · simpa using mul_le_mul_of_nonneg_left (hg_le1 _) (Syracuse3Adic.wordWeight_nonneg w)
                · exact Syracuse3Adic.wordWeight_nonneg w)
              (Syracuse3Adic.summable_wordWeight N)]
      _ = ∑' w : Fin N → ℕ, Syracuse3Adic.wordWeight w * (Syracuse3Adic.occCount L N w * g (Syracuse3Adic.wordY N w)) := by
          refine tsum_congr fun w => ?_
          unfold Syracuse3Adic.occCount
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
  -- Step 2: Choose cutoff `K0 = Nat.ceil (Real.log (20 / δ) / (2 * Real.log (1000 / 977))) + 1`
  have hlog_r_pos : 0 < Real.log (1000 / 977 : ℝ) := Real.log_pos (by norm_num)
  have hlog_r_ge : (23 / 1000 : ℝ) ≤ Real.log (1000 / 977 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 977 / 1000 by norm_num)
    have hneg : Real.log (977 / 1000 : ℝ) = -Real.log (1000 / 977 : ℝ) := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
    linarith
  set K0 : ℕ := Nat.ceil (Real.log (20 / δ) / (2 * Real.log (1000 / 977 : ℝ))) + 1
  have hK0_ge1 : 1 ≤ K0 := by omega
  have hK0_le : (K0 : ℝ) ≤ 25 * Real.log (20 / δ) := by
    have h1 : (Nat.ceil (Real.log (20 / δ) / (2 * Real.log (1000 / 977 : ℝ))) : ℝ) <
        Real.log (20 / δ) / (2 * Real.log (1000 / 977 : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hlog20_pos.le (by positivity))
    have h2 : Real.log (20 / δ) / (2 * Real.log (1000 / 977 : ℝ)) ≤ 22 * Real.log (20 / δ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hlog_r_ge, hlog20_pos]
    have hK0_eq : (K0 : ℝ) = (Nat.ceil (Real.log (20 / δ) / (2 * Real.log (1000 / 977 : ℝ))) : ℝ) + 1 := by
      dsimp only [K0]; push_cast; ring
    linarith
  have hdecay_K0 : ((977 / 1000 : ℝ) ^ (K0 - 1)) ≤ δ ^ (1 / 2 : ℝ) := by
    have h1 : Real.log (20 / δ) / (2 * Real.log (1000 / 977 : ℝ)) ≤ ((K0 - 1 : ℕ) : ℝ) := by
      dsimp only [K0]; rw [Nat.add_sub_cancel]; exact Nat.le_ceil _
    have h2 : Real.log (20 / δ) / 2 ≤ ((K0 - 1 : ℕ) : ℝ) * Real.log (1000 / 977 : ℝ) := by
      have := (div_le_iff₀ (by positivity : 0 < 2 * Real.log (1000 / 977 : ℝ))).mp h1
      linarith
    have h3 : ((K0 - 1 : ℕ) : ℝ) * Real.log (977 / 1000 : ℝ) ≤ (1 / 2 : ℝ) * Real.log δ := by
      have hneg : Real.log (977 / 1000 : ℝ) = -Real.log (1000 / 977 : ℝ) := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
      have hlog_div : Real.log (20 / δ) = Real.log 20 - Real.log δ := Real.log_div (by norm_num) hδ_pos.ne'
      have hlog20_0 : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
      rw [hneg]; linarith
    have hexp := Real.exp_le_exp.mpr h3
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num),
        mul_comm (1 / 2 : ℝ) (Real.log δ), ← Real.rpow_def_of_pos hδ_pos] at hexp
    exact hexp
  -- Step 3: Split `occCount(w) * g(Y_N(w))` into `occCount < K0` and `occCount ≥ K0`
  have hpt_split : ∀ w : Fin N → ℕ,
      Syracuse3Adic.wordWeight w * (Syracuse3Adic.occCount L N w * g (Syracuse3Adic.wordY N w)) ≤
        Syracuse3Adic.wordWeight w * ((K0 : ℝ) * g (Syracuse3Adic.wordY N w)) +
        (if (K0 : ℝ) ≤ Syracuse3Adic.occCount L N w then Syracuse3Adic.wordWeight w * (K0 : ℝ) else 0) +
        ∑ M ∈ Finset.Icc (K0 + 1) N,
          if (M : ℝ) ≤ Syracuse3Adic.occCount L N w then Syracuse3Adic.wordWeight w else 0 := by
    intro w
    have hw_nn := Syracuse3Adic.wordWeight_nonneg w
    have hg0 := hg_nn (Syracuse3Adic.wordY N w)
    have hg1 := hg_le1 (Syracuse3Adic.wordY N w)
    by_cases hlt : Syracuse3Adic.occCount L N w < (K0 : ℝ)
    · rw [ite_eq_right (not_le.mpr hlt), add_zero]
      have hsum_nn : 0 ≤ ∑ M ∈ Finset.Icc (K0 + 1) N,
          if (M : ℝ) ≤ Syracuse3Adic.occCount L N w then Syracuse3Adic.wordWeight w else 0 :=
        Finset.sum_nonneg fun M _ => by split_ifs <;> [exact hw_nn; exact le_rfl]
      have h1 : Syracuse3Adic.occCount L N w * g (Syracuse3Adic.wordY N w) ≤ (K0 : ℝ) * g (Syracuse3Adic.wordY N w) :=
        mul_le_mul_of_nonneg_right hlt.le hg0
      nlinarith
    · push Not at hlt
      rw [ite_eq_left hlt]
      -- `occCount L N w` is a natural number `c ≤ N` with `K0 ≤ c`!
      set c : ℕ := ((Finset.Icc 1 N).filter (fun n =>
        if hn : n ≤ N then Syracuse3Adic.RevFirstPassage L n (Syracuse3Adic.prefixWord n hn w) else False)).card
      have hocc_eq : Syracuse3Adic.occCount L N w = (c : ℝ) := by
        unfold Syracuse3Adic.occCount
        dsimp only [c]
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
        rw [dite_eq_left hnN]
        split_ifs <;> simp
      have hc_le_N : c ≤ N := by
        dsimp only [c]
        calc _ ≤ (Finset.Icc 1 N).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = N := by rw [Nat.card_Icc]; simp
      have hK0_le_c : K0 ≤ c := by rw [hocc_eq] at hlt; exact_mod_cast hlt
      have htail_eq : (∑ M ∈ Finset.Icc (K0 + 1) N,
          if (M : ℝ) ≤ Syracuse3Adic.occCount L N w then Syracuse3Adic.wordWeight w else 0) =
          ((c - K0 : ℕ) : ℝ) * Syracuse3Adic.wordWeight w := by
        rw [← Finset.sum_filter]
        have hfilt : (Finset.Icc (K0 + 1) N).filter (fun M : ℕ => (M : ℝ) ≤ Syracuse3Adic.occCount L N w) =
            Finset.Icc (K0 + 1) c := by
          ext M
          simp only [Finset.mem_filter, Finset.mem_Icc, hocc_eq, Nat.cast_le]
          omega
        rw [hfilt, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
        congr 1; exact_mod_cast (by omega : c + 1 - (K0 + 1) = c - K0)
      rw [htail_eq]
      have hnat_c : (c : ℝ) = (K0 : ℝ) + ((c - K0 : ℕ) : ℝ) := by exact_mod_cast (Nat.add_sub_of_le hK0_le_c).symm
      have h1 : Syracuse3Adic.occCount L N w * g (Syracuse3Adic.wordY N w) ≤ (c : ℝ) := by
        rw [hocc_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) c]
      have h2 : 0 ≤ Syracuse3Adic.wordWeight w * ((K0 : ℝ) * g (Syracuse3Adic.wordY N w)) :=
        mul_nonneg hw_nn (mul_nonneg (Nat.cast_nonneg _) hg0)
      nlinarith
  -- Step 4: Bound the `occCount ≥ K0` tail sum via `theorem_occCount_exponential_tail`
  have htail_bound :
      (∑' w : Fin N → ℕ, if (K0 : ℝ) ≤ Syracuse3Adic.occCount L N w then Syracuse3Adic.wordWeight w * (K0 : ℝ) else 0) +
      (∑ M ∈ Finset.Icc (K0 + 1) N, ∑' w : Fin N → ℕ,
        if (M : ℝ) ≤ Syracuse3Adic.occCount L N w then Syracuse3Adic.wordWeight w else 0) ≤
      4050 * δ ^ (1 / 2 : ℝ) * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) := by
    have ht1 : (∑' w : Fin N → ℕ, if (K0 : ℝ) ≤ Syracuse3Adic.occCount L N w
        then Syracuse3Adic.wordWeight w * (K0 : ℝ) else 0) ≤
        (K0 : ℝ) * (27 * ((977 / 1000 : ℝ) ^ (K0 - 1))) := by
      have hrew : (fun w : Fin N → ℕ => if (K0 : ℝ) ≤ Syracuse3Adic.occCount L N w
          then Syracuse3Adic.wordWeight w * (K0 : ℝ) else 0) =
          fun w => (K0 : ℝ) * (if (K0 : ℝ) ≤ Syracuse3Adic.occCount L N w then Syracuse3Adic.wordWeight w else 0) := by
        ext w; split_ifs <;> ring
      rw [hrew, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (theorem_occCount_exponential_tail hL hN hK0_ge1) (Nat.cast_nonneg _)
    have ht2 : (∑ M ∈ Finset.Icc (K0 + 1) N, ∑' w : Fin N → ℕ,
        if (M : ℝ) ≤ Syracuse3Adic.occCount L N w then Syracuse3Adic.wordWeight w else 0) ≤
        27 * (50 * ((977 / 1000 : ℝ) ^ (K0 - 1))) := by
      calc _ ≤ ∑ M ∈ Finset.Icc (K0 + 1) N, 27 * ((977 / 1000 : ℝ) ^ (M - 1)) :=
            Finset.sum_le_sum fun M hM => theorem_occCount_exponential_tail hL hN
              (by have := (Finset.mem_Icc.mp hM).1; omega)
        _ = 27 * ∑ M ∈ Finset.Icc (K0 + 1) N, (977 / 1000 : ℝ) ^ (M - 1) := (Finset.mul_sum _ _ _).symm
        _ ≤ 27 * ∑' j : ℕ, (977 / 1000 : ℝ) ^ ((K0 - 1) + j) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have hshift : ∑ M ∈ Finset.Icc (K0 + 1) N, (977 / 1000 : ℝ) ^ (M - 1) ≤
                ∑ j ∈ Finset.range (N + 1), (977 / 1000 : ℝ) ^ ((K0 - 1) + j) := by
              have hbij : ∑ M ∈ Finset.Icc (K0 + 1) N, (977 / 1000 : ℝ) ^ (M - 1) =
                  ∑ j ∈ Finset.Icc 1 (N - K0), (977 / 1000 : ℝ) ^ ((K0 - 1) + j) := by
                refine Finset.sum_nbij (fun M => M - K0) ?_ ?_ ?_ ?_
                · intro M hM; simp only [Finset.mem_Icc] at hM ⊢; omega
                · intro x hx y hy heq; simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy; dsimp only at heq; omega
                · intro j hj; simp only [Finset.coe_Icc, Set.mem_Icc] at hj
                  exact ⟨K0 + j, by simp only [Finset.coe_Icc, Set.mem_Icc]; omega, by dsimp only; omega⟩
                · intro M hM; simp only [Finset.mem_Icc] at hM; congr 1; omega
              rw [hbij]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
            exact hshift.trans (Summable.sum_le_tsum _ (fun _ _ => by positivity)
              (((summable_geometric_of_lt_one (by norm_num) (by norm_num : (977 / 1000 : ℝ) < 1)).mul_left _).congr
                fun j => by rw [pow_add]))
        _ = 27 * ((1000 / 23 : ℝ) * (977 / 1000 : ℝ) ^ (K0 - 1)) := by
            simp_rw [pow_add]
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 977 / 1000)
              (by norm_num : (977 / 1000 : ℝ) < 1)]
            ring
        _ ≤ 27 * (50 * (977 / 1000 : ℝ) ^ (K0 - 1)) := by
            have hnn : 0 ≤ (977 / 1000 : ℝ) ^ (K0 - 1) := by positivity
            linarith
    have hlog_le_rpow : Real.log (20 / δ) ≤ (Real.log (20 / δ)) ^ (3 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (Real.log (20 / δ))]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h1_le_log : (1 : ℝ) ≤ Real.log (20 / δ) := by linarith
    have hsum_le : (K0 : ℝ) * (27 * ((977 / 1000 : ℝ) ^ (K0 - 1))) +
        27 * (50 * ((977 / 1000 : ℝ) ^ (K0 - 1))) ≤
        27 * (75 * Real.log (20 / δ)) * δ ^ (1 / 2 : ℝ) := by
      have hK50 : (K0 : ℝ) + 50 ≤ 75 * Real.log (20 / δ) := by linarith
      have hmul := mul_le_mul hK50 hdecay_K0 (by positivity) (by positivity)
      nlinarith
    have h4050 : 27 * (75 * Real.log (20 / δ)) * δ ^ (1 / 2 : ℝ) ≤
        4050 * δ ^ (1 / 2 : ℝ) * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) := by
      have hδh : 0 ≤ δ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hδ_pos.le _
      nlinarith [mul_le_mul_of_nonneg_left hlog_le_rpow hδh]
    linarith
  -- Step 5: Bound the body `E_w[g(Y_N(w))] = 3^{-N} ∑_y g(y) h_m(N, y)` using Doob weak-(1,1) + Weak-L^2!
  -- First prove `3^{-N} ∑_y g(y) ≤ δ * (1 + Real.log (1 / δ))`
  have hg_avg_le : ((3 : ℝ) ^ N)⁻¹ * ∑ y : ZMod (3 ^ N), g y ≤ δ * (1 + Real.log (1 / δ)) := by
    have hweak : ∀ lam : ℝ, 0 < lam →
        (((3 ^ N : ℕ) : ℝ)⁻¹ * ((Finset.univ.filter (fun y : ZMod (3 ^ N) => lam < g y)).card : ℝ)) ≤
          δ / lam := by
      intro lam hlam
      have hfilt_eq : Finset.univ.filter (fun y : ZMod (3 ^ N) => lam < g y) =
          Finset.univ.filter (Syracuse3Adic.ExceedsMax N f lam) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Finset.lt_sup'_iff,
          Syracuse3Adic.ExceedsMax]
        constructor
        · rintro ⟨n, hn_mem, hlt⟩
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_mem).1
          have hnN : n ≤ N := (Finset.mem_Icc.mp hn_mem).2
          rw [dite_eq_left hnN] at hlt
          exact ⟨n, hnN, hn1, hlt⟩
        · rintro ⟨n, hnN, hn1, hlt⟩
          refine ⟨n, Finset.mem_Icc.mpr ⟨hn1, hnN⟩, ?_⟩
          rwa [dite_eq_left hnN]
      rw [hfilt_eq]
      have hd := Syracuse3Adic.discrete_doob_weak_one_one f hf_nn hlam
      have hsum_f : ∑ y : ZMod (3 ^ N), f y = (E.card : ℝ) := by
        dsimp only [f]; rw [Finset.sum_boole]
        congr 1; congr 1; ext y; simp
      rw [hsum_f] at hd
      have hcard_le : ((Finset.univ.filter (Syracuse3Adic.ExceedsMax N f lam)).card : ℝ) ≤ (E.card : ℝ) / lam :=
        (le_div_iff₀ hlam).mpr (by linarith)
      push_cast
      calc ((3 : ℝ) ^ N)⁻¹ * ((Finset.univ.filter (Syracuse3Adic.ExceedsMax N f lam)).card : ℝ)
          ≤ ((3 : ℝ) ^ N)⁻¹ * ((E.card : ℝ) / lam) := mul_le_mul_of_nonneg_left hcard_le (by positivity)
        _ = δ / lam := by dsimp only [δ]; field_simp [h3N_pos.ne', hlam.ne']
    have havg := avg_le_of_weak11_w258 (Q := 3 ^ N) hδ_pos hδ_le1 g hg_nn hg_le1 hweak
    simpa [Nat.cast_pow] using havg
  -- Now bound `3^{-N} ∑_y g(y) h_m(N, y)` using `T = (δ * (1 + log(1/δ)))^{-1/2}`
  have h1log_pos : 0 < 1 + Real.log (1 / δ) := by
    have : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ_pos).mpr hδ_le1)
    linarith
  set T : ℝ := (δ * (1 + Real.log (1 / δ))) ^ (-(1 / 2 : ℝ))
  have hT_pos : 0 < T := Real.rpow_pos_of_pos (mul_pos hδ_pos h1log_pos) _
  have hgh_bound : ((3 : ℝ) ^ N)⁻¹ * ∑ y : ZMod (3 ^ N), g y * Syracuse3Adic.h_m N y ≤
      (1 + 2 * B2) * δ ^ (1 / 2 : ℝ) * (Real.log (20 / δ)) ^ (1 / 2 : ℝ) := by
    have hpt : ∀ y : ZMod (3 ^ N),
        g y * Syracuse3Adic.h_m N y ≤
          T * g y + (if T < syrDensity 3 (1 / 2) N y then T else 0) +
            max (syrDensity 3 (1 / 2) N y - T) 0 := by
      intro y
      rw [← syrDensity_three_half_eq_h_m N y]
      set x := syrDensity 3 (1 / 2) N y
      by_cases hx : T < x
      · rw [ite_eq_left hx, max_eq_left (by linarith)]
        have h1 : g y * x ≤ x := by nlinarith [hg_le1 y, syrDensity_three_half_nonneg N y]
        have h2 : 0 ≤ T * g y := mul_nonneg hT_pos.le (hg_nn y)
        linarith
      · push Not at hx
        rw [ite_eq_right (not_lt.mpr hx), max_eq_right (by linarith), add_zero, add_zero]
        exact (mul_le_mul_of_nonneg_left hx (hg_nn y)).trans_eq (mul_comm _ _)
    have htail_part : ((3 : ℝ) ^ N)⁻¹ * ∑ y : ZMod (3 ^ N),
        (if T < syrDensity 3 (1 / 2) N y then T else 0) ≤ B2 / T := by
      have hrew : ((3 : ℝ) ^ N)⁻¹ * ∑ y : ZMod (3 ^ N),
          (if T < syrDensity 3 (1 / 2) N y then T else 0) = T * syrTail N T := by
        unfold syrTail
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hrew]
      have h1 := htail_WL2 N T hT_pos
      rw [le_div_iff₀ hT_pos]; nlinarith
    have hexcess_part : ((3 : ℝ) ^ N)⁻¹ * ∑ y : ZMod (3 ^ N),
        max (syrDensity 3 (1 / 2) N y - T) 0 ≤ B2 / T := by
      -- Express via layer-cake `∫ s in Set.Ioi T, syrTail N s ≤ ∫ s in Set.Ioi T, B2 / s^2 = B2 / T`
      have hlc : ((3 : ℝ) ^ N)⁻¹ * ∑ y : ZMod (3 ^ N), max (syrDensity 3 (1 / 2) N y - T) 0 =
          ∫ s in Set.Ioi T, syrTail N s := by
        symm
        have hpt_s : ∀ a : ℝ,
            IntegrableOn (fun s : ℝ => if s < a then (1 : ℝ) else 0) (Set.Ioi T) volume ∧
            ∫ s in Set.Ioi T, (if s < a then (1 : ℝ) else 0) = max (a - T) 0 := by
          intro a
          by_cases hca : T < a
          · have hrew : Set.EqOn (fun s : ℝ => if s < a then (1 : ℝ) else 0)
                ((Set.Ioo T a).indicator (fun _ => (1 : ℝ))) (Set.Ioi T) := by
              intro s hs; change T < s at hs; dsimp only
              by_cases hsa : s < a
              · rw [ite_eq_left hsa, Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hs, hsa⟩)]
              · rw [ite_eq_right hsa, Set.indicator_of_notMem fun h => hsa (Set.mem_Ioo.mp h).2]
            have hint_ind : IntegrableOn ((Set.Ioo T a).indicator (fun _ => (1 : ℝ))) (Set.Ioi T) volume :=
              ((integrable_indicator_iff measurableSet_Ioo).mpr
                (integrableOn_const (hs := measure_Ioo_lt_top.ne))).integrableOn
            refine ⟨hint_ind.congr_fun hrew.symm measurableSet_Ioi, ?_⟩
            rw [setIntegral_congr_fun measurableSet_Ioi hrew, setIntegral_indicator measurableSet_Ioo,
                Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self, setIntegral_const,
                Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
                smul_eq_mul, mul_one, max_eq_left (by linarith)]
          · have hzero : Set.EqOn (fun s : ℝ => if s < a then (1 : ℝ) else 0)
                (fun _ => (0 : ℝ)) (Set.Ioi T) := fun s hs => ite_eq_right (by linarith [Set.mem_Ioi.mp hs])
            refine ⟨(integrableOn_zero (μ := volume) (s := Set.Ioi T)).congr_fun hzero.symm measurableSet_Ioi, ?_⟩
            rw [setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero, max_eq_right (by linarith)]
        have hfun : syrTail N = fun s => ((3 : ℝ) ^ N)⁻¹ *
            ∑ y : ZMod (3 ^ N), if s < syrDensity 3 (1 / 2) N y then (1 : ℝ) else 0 := by
          ext s; unfold syrTail; congr 1
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hfun, integral_const_mul,
            integral_finsetSum Finset.univ fun y _ => (hpt_s (syrDensity 3 (1 / 2) N y)).1]
        congr 1; exact Finset.sum_congr rfl fun y _ => (hpt_s (syrDensity 3 (1 / 2) N y)).2
      rw [hlc]
      have hdom : IntegrableOn (fun s : ℝ => B2 / s ^ 2) (Set.Ioi T) volume := by
        have h : IntegrableOn (fun s : ℝ => B2 * s ^ (-2 : ℝ)) (Set.Ioi T) volume :=
          (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := T) (by norm_num) hT_pos).const_mul B2
        refine h.congr_fun (fun s hs => ?_) measurableSet_Ioi
        change T < s at hs
        dsimp only
        rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ s), Real.rpow_two, div_eq_mul_inv]
      have hint_tail : IntegrableOn (syrTail N) (Set.Ioi T) volume :=
        hdom.mono' (syrTail_antitone N).measurable.aestronglyMeasurable (by
          filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
          change T < s at hs
          rw [Real.norm_of_nonneg (syrTail_nonneg N s), le_div_iff₀ (sq_pos_of_pos (by linarith))]
          linarith [htail_WL2 N s (by linarith)])
      have hle := setIntegral_mono_on hint_tail hdom measurableSet_Ioi fun s hs => by
        change T < s at hs
        rw [le_div_iff₀ (sq_pos_of_pos (by linarith))]
        linarith [htail_WL2 N s (by linarith)]
      have hval : ∫ s in Set.Ioi T, B2 / s ^ 2 = B2 / T := by
        have hrew : Set.EqOn (fun s : ℝ => B2 / s ^ 2) (fun s : ℝ => B2 * s ^ (-2 : ℝ)) (Set.Ioi T) :=
          fun s hs => by
            change T < s at hs
            dsimp only
            rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ s), Real.rpow_two, div_eq_mul_inv]
        rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul,
            integral_Ioi_rpow_of_lt (by norm_num) hT_pos, show (-2 : ℝ) + 1 = -1 by norm_num,
            Real.rpow_neg_one]
        field_simp [hT_pos.ne']
      linarith
    have hcomb : ((3 : ℝ) ^ N)⁻¹ * ∑ y : ZMod (3 ^ N), g y * Syracuse3Adic.h_m N y ≤
        T * (δ * (1 + Real.log (1 / δ))) + 2 * B2 / T := by
      have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt y
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ((3 : ℝ) ^ N)⁻¹)
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add] at hmul
      have h1 : ((3 : ℝ) ^ N)⁻¹ * (T * ∑ y : ZMod (3 ^ N), g y) ≤ T * (δ * (1 + Real.log (1 / δ))) := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left hg_avg_le hT_pos.le
      linarith [show B2 / T + B2 / T = 2 * B2 / T by ring]
    have hT_simp1 : T * (δ * (1 + Real.log (1 / δ))) = (δ * (1 + Real.log (1 / δ))) ^ (1 / 2 : ℝ) := by
      dsimp only [T]
      conv_lhs => arg 2; rw [← Real.rpow_one (δ * (1 + Real.log (1 / δ)))]
      rw [← Real.rpow_add (mul_pos hδ_pos h1log_pos)]
      congr 1; norm_num
    have hT_simp2 : T⁻¹ = (δ * (1 + Real.log (1 / δ))) ^ (1 / 2 : ℝ) := by
      dsimp only [T]
      rw [← Real.rpow_neg (mul_pos hδ_pos h1log_pos).le, neg_neg]
    have hlog_cmp : 1 + Real.log (1 / δ) ≤ Real.log (20 / δ) := by
      have h1 : Real.log (20 / δ) - Real.log (1 / δ) = Real.log 20 := by
        rw [Real.log_div (by norm_num) hδ_pos.ne', Real.log_div one_ne_zero hδ_pos.ne', Real.log_one]; ring
      have h2 : (1 : ℝ) ≤ Real.log 20 := by
        have he : Real.exp 1 < 20 := by linarith [Real.exp_one_lt_d9]
        have hlt := Real.log_lt_log (Real.exp_pos 1) he
        rw [Real.log_exp] at hlt
        exact hlt.le
      linarith
    rw [hT_simp1, div_eq_mul_inv (2 * B2) T, hT_simp2] at hcomb
    have hrpow_le : (δ * (1 + Real.log (1 / δ))) ^ (1 / 2 : ℝ) ≤
        δ ^ (1 / 2 : ℝ) * (Real.log (20 / δ)) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow hδ_pos.le h1log_pos.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h1log_pos.le hlog_cmp (by norm_num))
        (Real.rpow_nonneg hδ_pos.le _)
    have h12B : 0 ≤ 1 + 2 * B2 := by linarith
    nlinarith
  -- Step 6: Pushforward `E_w[g(Y_N(w))] = 3^{-N} ∑_y g(y) h_m(N, y)` and combine!
  have hpush : ∑' w : Fin N → ℕ, Syracuse3Adic.wordWeight w * g (Syracuse3Adic.wordY N w) =
      ((3 : ℝ) ^ N)⁻¹ * ∑ y : ZMod (3 ^ N), g y * Syracuse3Adic.h_m N y := by
    have hsplit : ∀ w : Fin N → ℕ,
        Syracuse3Adic.wordWeight w * g (Syracuse3Adic.wordY N w) =
          ∑ y : ZMod (3 ^ N), if Syracuse3Adic.wordY N w = y then Syracuse3Adic.wordWeight w * g y else 0 := by
      intro w
      rw [Finset.sum_eq_single (Syracuse3Adic.wordY N w)]
      · simp
      · intro y _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsplit]
    rw [Summable.tsum_finsetSum fun y _ => by
      have hrew : (fun w : Fin N → ℕ =>
          if Syracuse3Adic.wordY N w = y then Syracuse3Adic.wordWeight w * g y else 0) =
          fun w => (if Syracuse3Adic.wordY N w = y then Syracuse3Adic.wordWeight w else 0) * g y := by
        ext w; split_ifs <;> ring
      rw [hrew]; exact (Syracuse3Adic.summable_wordWeight_ite N _).mul_right _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hrew : (fun w : Fin N → ℕ =>
        if Syracuse3Adic.wordY N w = y then Syracuse3Adic.wordWeight w * g y else 0) =
        fun w => (if Syracuse3Adic.wordY N w = y then Syracuse3Adic.wordWeight w else 0) * g y := by
      ext w; split_ifs <;> ring
    rw [hrew, tsum_mul_right]
    unfold Syracuse3Adic.h_m
    field_simp [h3N_pos.ne']
  have hbody_bound :
      (∑' w : Fin N → ℕ, Syracuse3Adic.wordWeight w * ((K0 : ℝ) * g (Syracuse3Adic.wordY N w))) ≤
        50 * (1 + 2 * B2) * δ ^ (1 / 2 : ℝ) * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) := by
    have hrew : (fun w : Fin N → ℕ => Syracuse3Adic.wordWeight w * ((K0 : ℝ) * g (Syracuse3Adic.wordY N w))) =
        fun w => (K0 : ℝ) * (Syracuse3Adic.wordWeight w * g (Syracuse3Adic.wordY N w)) := by
      ext w; ring
    rw [hrew, tsum_mul_left, hpush]
    have hlog32 : Real.log (20 / δ) * (Real.log (20 / δ)) ^ (1 / 2 : ℝ) = (Real.log (20 / δ)) ^ (3 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (Real.log (20 / δ))]
      rw [← Real.rpow_add hlog20_pos]
      congr 1; norm_num
    calc (K0 : ℝ) * (((3 : ℝ) ^ N)⁻¹ * ∑ y : ZMod (3 ^ N), g y * Syracuse3Adic.h_m N y)
        ≤ (25 * Real.log (20 / δ)) * ((1 + 2 * B2) * δ ^ (1 / 2 : ℝ) * (Real.log (20 / δ)) ^ (1 / 2 : ℝ)) :=
          mul_le_mul hK0_le hgh_bound
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => mul_nonneg (hg_nn y) (Syracuse3Adic.h_m_nonneg N y)))
            (by positivity)
      _ = 25 * (1 + 2 * B2) * δ ^ (1 / 2 : ℝ) * (Real.log (20 / δ) * (Real.log (20 / δ)) ^ (1 / 2 : ℝ)) := by ring
      _ = 25 * (1 + 2 * B2) * δ ^ (1 / 2 : ℝ) * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) := by rw [hlog32]
      _ ≤ 50 * (1 + 2 * B2) * δ ^ (1 / 2 : ℝ) * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) := by
          have hnn : 0 ≤ (1 + 2 * B2) * δ ^ (1 / 2 : ℝ) * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) := by positivity
          linarith
  -- Final assembly
  have hsum_lhs : Summable (fun w : Fin N → ℕ =>
      Syracuse3Adic.wordWeight w * (Syracuse3Adic.occCount L N w * g (Syracuse3Adic.wordY N w))) :=
    Summable.of_nonneg_of_le
      (fun w => mul_nonneg (Syracuse3Adic.wordWeight_nonneg w)
        (mul_nonneg (Syracuse3Adic.occCount_nonneg L N w) (hg_nn _)))
      (fun w => mul_le_mul_of_nonneg_left
        (by nlinarith [Syracuse3Adic.occCount_le_N L N w, hg_le1 (Syracuse3Adic.wordY N w),
          Syracuse3Adic.occCount_nonneg L N w]) (Syracuse3Adic.wordWeight_nonneg w))
      ((Syracuse3Adic.summable_wordWeight N).mul_right (N : ℝ))
  have hsum_b1 : Summable (fun w : Fin N → ℕ =>
      Syracuse3Adic.wordWeight w * ((K0 : ℝ) * g (Syracuse3Adic.wordY N w))) :=
    Summable.of_nonneg_of_le
      (fun w => mul_nonneg (Syracuse3Adic.wordWeight_nonneg w) (mul_nonneg (Nat.cast_nonneg _) (hg_nn _)))
      (fun w => mul_le_mul_of_nonneg_left (by nlinarith [hg_le1 (Syracuse3Adic.wordY N w)])
        (Syracuse3Adic.wordWeight_nonneg w))
      ((Syracuse3Adic.summable_wordWeight N).mul_right (K0 : ℝ))
  have hsum_b2 : Summable (fun w : Fin N → ℕ =>
      if (K0 : ℝ) ≤ Syracuse3Adic.occCount L N w then Syracuse3Adic.wordWeight w * (K0 : ℝ) else 0) :=
    Summable.of_nonneg_of_le
      (fun w => by split_ifs <;> [exact mul_nonneg (Syracuse3Adic.wordWeight_nonneg w) (Nat.cast_nonneg _); exact le_rfl])
      (fun w => by split_ifs <;> [exact le_rfl; exact mul_nonneg (Syracuse3Adic.wordWeight_nonneg w) (Nat.cast_nonneg _)])
      ((Syracuse3Adic.summable_wordWeight N).mul_right (K0 : ℝ))
  have hsum_b3 : Summable (fun w : Fin N → ℕ =>
      ∑ M ∈ Finset.Icc (K0 + 1) N,
        if (M : ℝ) ≤ Syracuse3Adic.occCount L N w then Syracuse3Adic.wordWeight w else 0) :=
    summable_sum fun M _ => Syracuse3Adic.summable_wordWeight_ite N _
  have htsum_split := Summable.tsum_le_tsum hpt_split hsum_lhs ((hsum_b1.add hsum_b2).add hsum_b3)
  rw [Summable.tsum_add (hsum_b1.add hsum_b2) hsum_b3, Summable.tsum_add hsum_b1 hsum_b2,
      Summable.tsum_finsetSum fun M _ => Syracuse3Adic.summable_wordWeight_ite N _] at htsum_split
  calc ((3 : ℝ) ^ N)⁻¹ * ∑ y ∈ E, Syracuse3Adic.H_stopped L N y
      ≤ _ := hSA_le.trans htsum_split
    _ ≤ 50 * (1 + 2 * B2) * δ ^ (1 / 2 : ℝ) * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) +
        4050 * δ ^ (1 / 2 : ℝ) * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) := by linarith
    _ = C_stop * δ ^ (1 / 2 : ℝ) * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) := by dsimp only [C_stop]; ring

end Pillar2OccCountAndStoppedDensity

/-! ============================================================================================
## PILLAR 4: Compact Algebraic Gems from Wave 257C & 257D
============================================================================================ -/

section Pillar4AlgebraicGems

/-- **Pillar 4, Theorem 1 (`theorem_sol_L4_gershgorin_pos`):**
Strict diagonal dominance of the `L = 4` Haar Toeplitz operator `D_1^{(4)}(u)` for all `|u| ≥ 1`
(Wave 257C Thm 1A): `2 u^6 - 2 u^5 + 8 u^4 - 6 u^3 + 4 u^2 - 2 u > 0` for every real `u ≥ 1`. -/
theorem theorem_sol_L4_gershgorin_pos {u : ℝ} (hu : 1 ≤ u) :
    0 < 2 * u ^ 6 - 2 * u ^ 5 + 8 * u ^ 4 - 6 * u ^ 3 + 4 * u ^ 2 - 2 * u := by
  set t : ℝ := u - 1
  have ht : 0 ≤ t := by linarith
  have hrew : 2 * u ^ 6 - 2 * u ^ 5 + 8 * u ^ 4 - 6 * u ^ 3 + 4 * u ^ 2 - 2 * u =
      4 + 22 * t + 44 * t ^ 2 + 46 * t ^ 3 + 28 * t ^ 4 + 10 * t ^ 5 + 2 * t ^ 6 := by
    dsimp only [t]; ring
  rw [hrew]
  positivity

/-- Tight rational bounds `84 / 53 < Real.log 3 / Real.log 2 < 65 / 41`
(proved purely from `2^84 < 3^53` and `3^41 < 2^65`). -/
lemma log3_div_log2_bounds :
    (84 / 53 : ℝ) < Real.log 3 / Real.log 2 ∧ Real.log 3 / Real.log 2 < (65 / 41 : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hlog2]
    have hpow : (2 : ℝ) ^ (84 : ℕ) < (3 : ℝ) ^ (53 : ℕ) := by norm_num
    have hl := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hl
    push_cast at hl; linarith
  · rw [div_lt_div_iff₀ hlog2 (by norm_num)]
    have hpow : (3 : ℝ) ^ (41 : ℕ) < (2 : ℝ) ^ (65 : ℕ) := by norm_num
    have hl := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hl
    push_cast at hl; linarith

/-- **Pillar 4, Theorem 2 (`theorem_universal_self_avalanche_ceiling`):**
Exact universal self-avalanche ceiling for any discrete probability distribution `p : ℕ → ℝ`
supported on `a ≥ 1` with mean `≤ log 3 / log 2` (Wave 257D Thm 2B):
`1 - ∑' a, (p a)^2 ≤ 2 / 3 - 2 * (1 - (Real.log 3 / Real.log 2) / 2)^2 < 2 / 3`. -/
theorem theorem_universal_self_avalanche_ceiling (p : ℕ → ℝ)
    (hp_nn : ∀ a : ℕ, 0 ≤ p a)
    (hp_zero : p 0 = 0)
    (hp_sum : Summable p)
    (hp_one : ∑' a : ℕ, p a = 1)
    (hp_mean_sum : Summable fun a : ℕ => (a : ℝ) * p a)
    (hp_mean : ∑' a : ℕ, (a : ℝ) * p a ≤ Real.log 3 / Real.log 2) :
    Summable (fun a : ℕ => (p a) ^ 2) ∧
    1 - ∑' a : ℕ, (p a) ^ 2 ≤ (2 : ℝ) / 3 - 2 * (1 - (Real.log 3 / Real.log 2) / 2) ^ 2 ∧
    (2 : ℝ) / 3 - 2 * (1 - (Real.log 3 / Real.log 2) / 2) ^ 2 < (2 : ℝ) / 3 := by
  set μ : ℝ := Real.log 3 / Real.log 2
  set lam : ℝ := 1 - μ / 2
  have hμ_b := log3_div_log2_bounds
  have hlam_gt : (1 / 5 : ℝ) < lam := by dsimp only [lam, μ]; linarith [hμ_b.2]
  have hlam_lt : lam < (1 / 4 : ℝ) := by dsimp only [lam, μ]; linarith [hμ_b.1]
  have hlam_pos : 0 < lam := by linarith
  -- Every `p a ≤ 1`, hence `p a ^ 2 ≤ p a` is summable
  have hp_le1 : ∀ a : ℕ, p a ≤ 1 := fun a => by
    rw [← hp_one]; exact hp_sum.le_tsum a fun b _ => hp_nn b
  have hp_sq_sum : Summable fun a : ℕ => (p a) ^ 2 :=
    Summable.of_nonneg_of_le (fun a => sq_nonneg _)
      (fun a => by nlinarith [hp_nn a, hp_le1 a]) hp_sum
  -- Optimal 3-point distribution `p*`: supported on `{1, 2, 3}`
  let pstar : ℕ → ℝ
    | 1 => 1 / 3 + lam
    | 2 => 1 / 3
    | 3 => 1 / 3 - lam
    | _ => 0
  have hpstar_fin : ∀ a : ℕ, a ∉ ({1, 2, 3} : Finset ℕ) → pstar a = 0 := by
    intro a ha
    match a with
    | 0 => rfl
    | 1 => simp at ha
    | 2 => simp at ha
    | 3 => simp at ha
    | _ + 4 => rfl
  -- Linear dual multiplier `L a = 2 * (1 / 3 + (2 - a) * lam)`
  let L : ℕ → ℝ := fun a => 2 * (1 / 3 + (2 - (a : ℝ)) * lam)
  -- Pointwise duality inequality for ALL `a : ℕ`: `(p a)^2 - (pstar a)^2 ≥ L a * (p a - pstar a)`
  have hpt_dual : ∀ a : ℕ, L a * (p a - pstar a) ≤ (p a) ^ 2 - (pstar a) ^ 2 := by
    intro a
    match a with
    | 0 => simp [hp_zero, pstar]
    | 1 =>
      have hL1 : L 1 = 2 * pstar 1 := by dsimp only [L, pstar]; push_cast; ring
      rw [hL1]; nlinarith [sq_nonneg (p 1 - pstar 1)]
    | 2 =>
      have hL2 : L 2 = 2 * pstar 2 := by dsimp only [L, pstar]; push_cast; ring
      rw [hL2]; nlinarith [sq_nonneg (p 2 - pstar 2)]
    | 3 =>
      have hL3 : L 3 = 2 * pstar 3 := by dsimp only [L, pstar]; push_cast; ring
      rw [hL3]; nlinarith [sq_nonneg (p 3 - pstar 3)]
    | n + 4 =>
      have hps0 : pstar (n + 4) = 0 := rfl
      have hL_neg : L (n + 4) ≤ 0 := by
        dsimp only [L]
        have hn : (4 : ℝ) ≤ ((n + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n + 4)
        nlinarith [hlam_gt]
      rw [hps0, sub_zero, zero_pow two_ne_zero, sub_zero]
      have h1 : L (n + 4) * p (n + 4) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hL_neg (hp_nn _)
      nlinarith [sq_nonneg (p (n + 4))]
  -- Summability of `L a * (p a - pstar a)` and `(p a)^2 - (pstar a)^2`
  have hpstar_sum : Summable pstar := summable_of_ne_finset_zero (s := {1, 2, 3}) hpstar_fin
  have hpstar_sq_sum : Summable (fun a => (pstar a) ^ 2) :=
    summable_of_ne_finset_zero (s := {1, 2, 3}) fun a ha => by rw [hpstar_fin a ha]; norm_num
  have hpstar_mean_sum : Summable (fun a : ℕ => (a : ℝ) * pstar a) :=
    summable_of_ne_finset_zero (s := {1, 2, 3}) fun a ha => by rw [hpstar_fin a ha, mul_zero]
  have hLp_sum : Summable (fun a : ℕ => L a * (p a - pstar a)) := by
    have hrew : (fun a : ℕ => L a * (p a - pstar a)) =
        fun a => (2 * (1 / 3 + 2 * lam)) * (p a - pstar a) - (2 * lam) * ((a : ℝ) * p a - (a : ℝ) * pstar a) := by
      ext a; dsimp only [L]; ring
    rw [hrew]
    exact ((hp_sum.sub hpstar_sum).mul_left _).sub ((hp_mean_sum.sub hpstar_mean_sum).mul_left _)
  have htsum_ineq := Summable.tsum_le_tsum hpt_dual hLp_sum (hp_sq_sum.sub hpstar_sq_sum)
  -- Evaluate the finite sums for `pstar`
  have hpstar_one : ∑' a : ℕ, pstar a = 1 := by
    rw [tsum_eq_sum (s := {1, 2, 3}) hpstar_fin]
    simp [pstar]; ring
  have hpstar_mean : ∑' a : ℕ, (a : ℝ) * pstar a = μ := by
    rw [tsum_eq_sum (s := {1, 2, 3}) fun a ha => by rw [hpstar_fin a ha, mul_zero]]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, pstar]
    dsimp only [lam]; push_cast; ring
  have hpstar_sq : ∑' a : ℕ, (pstar a) ^ 2 = 1 / 3 + 2 * lam ^ 2 := by
    rw [tsum_eq_sum (s := {1, 2, 3}) fun a ha => by rw [hpstar_fin a ha]; norm_num]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, pstar]
    ring
  have hL_tsum : (∑' a : ℕ, L a * (p a - pstar a)) =
      2 * lam * (μ - ∑' a : ℕ, (a : ℝ) * p a) := by
    have hrew : (fun a : ℕ => L a * (p a - pstar a)) =
        fun a => (2 * (1 / 3 + 2 * lam)) * (p a - pstar a) - (2 * lam) * ((a : ℝ) * p a - (a : ℝ) * pstar a) := by
      ext a; dsimp only [L]; ring
    rw [hrew, Summable.tsum_sub ((hp_sum.sub hpstar_sum).mul_left _) ((hp_mean_sum.sub hpstar_mean_sum).mul_left _),
        tsum_mul_left, tsum_mul_left, Summable.tsum_sub hp_sum hpstar_sum,
        Summable.tsum_sub hp_mean_sum hpstar_mean_sum, hp_one, hpstar_one, hpstar_mean]
    ring
  rw [hL_tsum, Summable.tsum_sub hp_sq_sum hpstar_sq_sum, hpstar_sq] at htsum_ineq
  have hL_nn : 0 ≤ 2 * lam * (μ - ∑' a : ℕ, (a : ℝ) * p a) :=
    mul_nonneg (by linarith) (by linarith [hp_mean])
  refine ⟨hp_sq_sum, by linarith, ?_⟩
  have hlam_sq_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam_pos
  linarith

end Pillar4AlgebraicGems

/-! ============================================================================================
## PILLAR 3: Unconditional Power-Saving `n^ε` & Sub-Power Natural Density 1 on Frozen `Collatz.iter`
============================================================================================ -/

section Pillar3PowerSavingAndSubPowerNatDensity

/-- Critical Syracuse exponent `θ₀ = (1/2) log₂ 3 ≈ 0.792481`. -/
noncomputable def theta0 : ℝ := (Real.log 3 / Real.log 2) / 2

/-- Critical sub-power exponent `β_* = log 2 / log(4 / log₂ 3) = log 2 / log(2 / θ₀) ≈ 0.74880`. -/
noncomputable def betaStar : ℝ := Real.log 2 / Real.log (4 / (Real.log 3 / Real.log 2))

private lemma theta0_bounds_w258 : (42 / 53 : ℝ) < theta0 ∧ theta0 < (149 / 188 : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : (84 / 53 : ℝ) < Real.log 3 / Real.log 2 := log3_div_log2_bounds.1
  have hhi : Real.log 3 / Real.log 2 < (149 / 94 : ℝ) := by
    rw [div_lt_div_iff₀ hlog2 (by norm_num)]
    have hpow : (3 : ℝ) ^ (94 : ℕ) < (2 : ℝ) ^ (149 : ℕ) := by norm_num
    have hl := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hl
    push_cast at hl; linarith
  unfold theta0
  constructor <;> linarith

/-- Elementary lower bound `1 - y⁻¹ ≤ Real.log y` for `y > 0` (from `Real.add_one_le_exp`). -/
private lemma one_sub_inv_le_log_w258 {y : ℝ} (hy : 0 < y) : 1 - y⁻¹ ≤ Real.log y := by
  have h1 : y⁻¹ ≤ Real.exp (y⁻¹ - 1) := by linarith [Real.add_one_le_exp (y⁻¹ - 1)]
  have h2 := Real.log_le_log (inv_pos.mpr hy) h1
  rw [Real.log_inv, Real.log_exp] at h2
  linarith

/-- **Pillar 3, Exponent Bounds (`theorem_betaStar_bounds`):**
Pure rational certificate `0.748 < betaStar < 0.749` (using `2^84 < 3^53`, `3^94 < 2^149`,
and `log(r) = (4/3) log 2 + (1/3) log(r^3 / 16)`). -/
theorem theorem_betaStar_bounds : (748 / 1000 : ℝ) < betaStar ∧ betaStar < (749 / 1000 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hth := theta0_bounds_w258
  have hmu_lo : (84 / 53 : ℝ) < Real.log 3 / Real.log 2 := by unfold theta0 at hth; linarith [hth.1]
  have hmu_hi : Real.log 3 / Real.log 2 < (149 / 94 : ℝ) := by unfold theta0 at hth; linarith [hth.2]
  have hmu_pos : 0 < Real.log 3 / Real.log 2 := by linarith
  have hratio_lo : (376 / 149 : ℝ) < 4 / (Real.log 3 / Real.log 2) := by
    rw [div_lt_div_iff₀ (by norm_num) hmu_pos]; linarith
  have hratio_hi : 4 / (Real.log 3 / Real.log 2) < (53 / 21 : ℝ) := by
    rw [div_lt_div_iff₀ hmu_pos (by norm_num)]; linarith
  have hlog_lo_id : 3 * Real.log (376 / 149 : ℝ) = 4 * Real.log 2 + Real.log (53157376 / 52927184 : ℝ) := by
    have hmul : (376 / 149 : ℝ) ^ (3 : ℕ) = (2 : ℝ) ^ (4 : ℕ) * (53157376 / 52927184 : ℝ) := by norm_num
    have h1 := congrArg Real.log hmul
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    push_cast at h1; linarith
  have hlog_hi_id : 3 * Real.log (53 / 21 : ℝ) = 4 * Real.log 2 + Real.log (148877 / 148176 : ℝ) := by
    have hmul : (53 / 21 : ℝ) ^ (3 : ℕ) = (2 : ℝ) ^ (4 : ℕ) * (148877 / 148176 : ℝ) := by norm_num
    have h1 := congrArg Real.log hmul
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    push_cast at h1; linarith
  have hlog_small_lo : (230192 / 53157376 : ℝ) ≤ Real.log (53157376 / 52927184 : ℝ) := by
    have h := one_sub_inv_le_log_w258 (y := (53157376 / 52927184 : ℝ)) (by norm_num)
    linarith [show (1 : ℝ) - (53157376 / 52927184 : ℝ)⁻¹ = 230192 / 53157376 by norm_num]
  have hlog_small_hi : Real.log (148877 / 148176 : ℝ) ≤ (701 / 148176 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (x := (148877 / 148176 : ℝ)) (by norm_num)
    linarith [show (148877 / 148176 : ℝ) - 1 = 701 / 148176 by norm_num]
  have hlog_den_gt : Real.log (376 / 149 : ℝ) < Real.log (4 / (Real.log 3 / Real.log 2)) :=
    Real.log_lt_log (by norm_num) hratio_lo
  have hlog_den_lt : Real.log (4 / (Real.log 3 / Real.log 2)) < Real.log (53 / 21 : ℝ) :=
    Real.log_lt_log (by positivity) hratio_hi
  have hlog_den_pos : 0 < Real.log (4 / (Real.log 3 / Real.log 2)) :=
    Real.log_pos (by linarith)
  unfold betaStar
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hlog_den_pos]
    nlinarith
  · rw [div_lt_div_iff₀ hlog_den_pos (by norm_num)]
    nlinarith

private lemma collatz_iter_add_w258 (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih =>
    rw [Nat.succ_add, Collatz.iter, Collatz.iter]
    exact ih (Collatz.step n)

private lemma collatz_iter_two_pow_mul_w258 (e m : ℕ) :
    Collatz.iter e (2 ^ e * m) = m := by
  induction e with
  | zero => simp [Collatz.iter]
  | succ e ih =>
    rw [Collatz.iter]
    have heven : (2 ^ (e + 1) * m) % 2 = 0 := by
      rw [pow_succ, mul_assoc, mul_comm 2 m, ← mul_assoc]; omega
    have hstep : Collatz.step (2 ^ (e + 1) * m) = 2 ^ e * m := by
      unfold Collatz.step
      rw [ite_eq_left heven, pow_succ, mul_assoc, mul_comm 2 m, ← mul_assoc, Nat.mul_div_cancel _ (by decide)]
    rw [hstep, ih]

/-- Staying strictly above any threshold `g₀` along `Collatz.iter` is downward-forward-invariant
under `syrIter`. -/
private lemma downwardForwardInvariant_staysAbove_w258 (g₀ : ℝ) :
    Syracuse3Adic.DownwardForwardInvariant (fun n => ∀ t : ℕ, g₀ < (Collatz.iter t n : ℝ)) := by
  intro n k hOdd hB _ t
  rw [Collatz.Theory.syrIter_eq_iter k n (Nat.odd_iff.mp hOdd), ← collatz_iter_add_w258]
  exact hB _

/-- Dyadic-to-prefix density lift on `[1, Z]` (strong induction on `Z`). -/
private lemma dyadic_to_prefix_w258 (P : ℕ → Prop) {δ : ℝ} (_hδ : 0 ≤ δ) :
    ∀ Z : ℕ,
      (∀ W : ℕ, 1 ≤ W → W ≤ Z →
        (((Finset.Ico W (2 * W)).filter P).card : ℝ) ≤ δ * (W : ℝ)) →
      (((Finset.Icc 1 Z).filter P).card : ℝ) ≤ 2 * δ * (Z : ℝ) := by
  intro Z
  induction Z using Nat.strongRecOn with
  | ind Z ih =>
    intro hdy
    by_cases hZ0 : Z = 0
    · subst hZ0; simp
    · have hZ1 : 1 ≤ Z := by omega
      set m : ℕ := Z / 2
      have hm_lt : m < Z := Nat.div_lt_self hZ1 (by decide)
      have hm1_le : m + 1 ≤ Z := by omega
      have hsub : (Finset.Icc 1 Z).filter P ⊆
          (Finset.Icc 1 m).filter P ∪ (Finset.Ico (m + 1) (2 * (m + 1))).filter P := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico] at hn ⊢
        by_cases hnm : n ≤ m
        · exact Or.inl ⟨⟨hn.1.1, hnm⟩, hn.2⟩
        · exact Or.inr ⟨⟨by omega, by dsimp only [m]; omega⟩, hn.2⟩
      have hcard_nat : ((Finset.Icc 1 Z).filter P).card ≤
          ((Finset.Icc 1 m).filter P).card + ((Finset.Ico (m + 1) (2 * (m + 1))).filter P).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hcard_real : (((Finset.Icc 1 Z).filter P).card : ℝ) ≤
          (((Finset.Icc 1 m).filter P).card : ℝ) +
            (((Finset.Ico (m + 1) (2 * (m + 1))).filter P).card : ℝ) := by
        exact_mod_cast hcard_nat
      have h1 := ih m hm_lt fun W hW1 hWm => hdy W hW1 (hWm.trans hm_lt.le)
      have h2 := hdy (m + 1) (by omega) hm1_le
      have h3m : (3 * (m : ℝ) + 1) ≤ 2 * (Z : ℝ) := by
        have hnat : 3 * m + 1 ≤ 2 * Z := by dsimp only [m]; omega
        exact_mod_cast hnat
      push_cast at h2
      nlinarith [_hδ]

/-- Even-and-odd lift on `[1, X]` for the threshold predicate `B_{g₀}(n) := ∀ t, g₀ < Collatz.iter t n`. -/
private lemma odd_prefix_to_all_w258 (g₀ : ℝ) {X : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hodd : ∀ Z : ℕ, 1 ≤ Z → Z ≤ X →
      (((Finset.Icc 1 Z).filter (fun m => Odd m ∧ ∀ t : ℕ, g₀ < (Collatz.iter t m : ℝ))).card : ℝ) ≤
        η * (Z : ℝ)) :
    (((Finset.Icc 1 X).filter (fun n => ∀ t : ℕ, g₀ < (Collatz.iter t n : ℝ))).card : ℝ) ≤
      2 * η * (X : ℝ) := by
  let B : ℕ → Prop := fun n => ∀ t : ℕ, g₀ < (Collatz.iter t n : ℝ)
  let fib (e : ℕ) : Finset ℕ :=
    ((Finset.Icc 1 (X / 2 ^ e)).filter (fun m => Odd m ∧ B m)).image (fun m => 2 ^ e * m)
  have hsub : (Finset.Icc 1 X).filter B ⊆ (Finset.range (Nat.log 2 X + 1)).biUnion fib := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnX⟩, hBn⟩ := hn
    have hn_ne : n ≠ 0 := by omega
    set e : ℕ := n.factorization 2
    have hdvd : 2 ^ e ∣ n := Nat.ordProj_dvd n 2
    set m : ℕ := n / 2 ^ e
    have hmul : 2 ^ e * m = n := Nat.mul_div_cancel' hdvd
    have hm_odd : Odd m := by
      rw [Nat.odd_iff]
      by_contra hne
      have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
      have h2e1 : 2 ^ (e + 1) ∣ n := by
        obtain ⟨k, hk⟩ := h2m
        exact ⟨k, by rw [← hmul, hk, pow_succ]; ring⟩
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn_ne).mp h2e1
      omega
    have hm1 : 1 ≤ m :=
      Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at hmul; omega
    have h2e_le : 2 ^ e ≤ X := by
      calc 2 ^ e = 2 ^ e * 1 := (mul_one _).symm
        _ ≤ 2 ^ e * m := Nat.mul_le_mul_left _ hm1
        _ = n := hmul
        _ ≤ X := hnX
    have he_lt : e < Nat.log 2 X + 1 := by
      have hle : e ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) h2e_le
      omega
    have hm_le : m ≤ X / 2 ^ e := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos e), mul_comm, hmul]; exact hnX
    have hBm : B m := fun t => by
      have hiter : Collatz.iter t m = Collatz.iter (e + t) n := by
        rw [collatz_iter_add_w258, ← hmul, collatz_iter_two_pow_mul_w258]
      rw [hiter]; exact hBn (e + t)
    rw [Finset.mem_biUnion]
    exact ⟨e, Finset.mem_range.mpr he_lt,
      Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, hm_odd, hBm⟩, hmul⟩⟩
  have hcard_le : (((Finset.Icc 1 X).filter B).card : ℝ) ≤
      ∑ e ∈ Finset.range (Nat.log 2 X + 1), ((fib e).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hfib_le : ∀ e ∈ Finset.range (Nat.log 2 X + 1),
      ((fib e).card : ℝ) ≤ η * (X : ℝ) * (2 : ℝ)⁻¹ ^ e := by
    intro e _
    have h1 : (fib e).card ≤ ((Finset.Icc 1 (X / 2 ^ e)).filter (fun m => Odd m ∧ B m)).card :=
      Finset.card_image_le
    by_cases hZ0 : X / 2 ^ e = 0
    · have hemp : (Finset.Icc 1 (X / 2 ^ e)).filter (fun m => Odd m ∧ B m) = ∅ := by
        rw [hZ0]; simp
      have hcard0 : (fib e).card = 0 := Nat.eq_zero_of_le_zero (by rwa [hemp, Finset.card_empty] at h1)
      rw [hcard0]; simp; positivity
    · have hZ1 : 1 ≤ X / 2 ^ e := Nat.pos_of_ne_zero hZ0
      have hZX : X / 2 ^ e ≤ X := Nat.div_le_self X (2 ^ e)
      have h2 := hodd (X / 2 ^ e) hZ1 hZX
      have hdiv : ((X / 2 ^ e : ℕ) : ℝ) ≤ (X : ℝ) / ((2 ^ e : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self X (2 ^ e)
      have h1r : ((fib e).card : ℝ) ≤
          (((Finset.Icc 1 (X / 2 ^ e)).filter (fun m => Odd m ∧ B m)).card : ℝ) := by
        exact_mod_cast h1
      calc ((fib e).card : ℝ)
          ≤ η * ((X / 2 ^ e : ℕ) : ℝ) := h1r.trans h2
        _ ≤ η * ((X : ℝ) / ((2 ^ e : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hdiv hη
        _ = η * (X : ℝ) * (2 : ℝ)⁻¹ ^ e := by push_cast; rw [inv_pow, div_eq_mul_inv]; ring
  have hgeom : ∑ e ∈ Finset.range (Nat.log 2 X + 1), (2 : ℝ)⁻¹ ^ e ≤ 2 := by
    calc ∑ e ∈ Finset.range (Nat.log 2 X + 1), (2 : ℝ)⁻¹ ^ e
        ≤ ∑' e : ℕ, (2 : ℝ)⁻¹ ^ e :=
          Summable.sum_le_tsum _ (fun _ _ => by positivity)
            (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))
      _ = 2 := by
          rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)]
          norm_num
  calc (((Finset.Icc 1 X).filter B).card : ℝ)
      ≤ ∑ e ∈ Finset.range (Nat.log 2 X + 1), (η * (X : ℝ) * (2 : ℝ)⁻¹ ^ e) :=
        hcard_le.trans (Finset.sum_le_sum hfib_le)
    _ = η * (X : ℝ) * ∑ e ∈ Finset.range (Nat.log 2 X + 1), (2 : ℝ)⁻¹ ^ e := (Finset.mul_sum _ _ _).symm
    _ ≤ η * (X : ℝ) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 2 * η * (X : ℝ) := by ring

/-- General-`t` slow-stopping exponential Markov bound (`t ∈ (0, 1)`). -/
private lemma prob_slow_stop_le_general_w258 {L t : ℝ} (hL : 1 < L) (ht0 : 0 < t) (ht1 : t < 1)
    (n_max : ℕ) :
    (∑' a : Fin n_max → ℕ,
      if (2 : ℝ) ^ Syracuse3Adic.wordSum a < L * (3 : ℝ) ^ n_max then Syracuse3Adic.wordWeight a else 0) ≤
      L ^ t * ((3 : ℝ) ^ t / ((2 : ℝ) ^ (t + 1) - 1)) ^ n_max := by
  have hLpos : 0 < L := by linarith
  set s : ℝ := (2 : ℝ) ^ (-t)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (by norm_num) _
  have hs_lt1 : s < 1 := by
    dsimp only [s]
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : -t < 0)
    rwa [Real.rpow_zero] at this
  have hs_lt2 : s < 2 := by linarith
  have h2t1_gt1 : (1 : ℝ) < (2 : ℝ) ^ (t + 1) := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : (0 : ℝ) < t + 1)
    rwa [Real.rpow_zero] at this
  have hden_pos : 0 < (2 : ℝ) ^ (t + 1) - 1 := by linarith
  have hmarkov : ∀ a : Fin n_max → ℕ,
      (if (2 : ℝ) ^ Syracuse3Adic.wordSum a < L * (3 : ℝ) ^ n_max then Syracuse3Adic.wordWeight a else 0) ≤
        L ^ t * ((3 : ℝ) ^ t) ^ n_max * (Syracuse3Adic.wordWeight a * s ^ Syracuse3Adic.wordSum a) := by
    intro a
    split_ifs with hlt
    · have hpow_le : ((2 : ℝ) ^ Syracuse3Adic.wordSum a) ^ t ≤ (L * (3 : ℝ) ^ n_max) ^ t :=
        Real.rpow_le_rpow (by positivity) hlt.le ht0.le
      have h2eq : ((2 : ℝ) ^ Syracuse3Adic.wordSum a) ^ t = (2 : ℝ) ^ ((Syracuse3Adic.wordSum a : ℝ) * t) := by
        rw [← Real.rpow_natCast (2 : ℝ) (Syracuse3Adic.wordSum a), ← Real.rpow_mul (by norm_num)]
      have h3eq : ((3 : ℝ) ^ n_max) ^ t = ((3 : ℝ) ^ t) ^ n_max := by
        rw [← Real.rpow_natCast (3 : ℝ) n_max, ← Real.rpow_mul (by norm_num), mul_comm,
            Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rw [Real.mul_rpow hLpos.le (by positivity), h2eq, h3eq] at hpow_le
      have hs_pow : s ^ Syracuse3Adic.wordSum a = (2 : ℝ) ^ (-((Syracuse3Adic.wordSum a : ℝ) * t)) := by
        dsimp only [s]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-t)) (Syracuse3Adic.wordSum a),
            ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      have hmul1 : (1 : ℝ) ≤ L ^ t * ((3 : ℝ) ^ t) ^ n_max * s ^ Syracuse3Adic.wordSum a := by
        rw [hs_pow]
        have h2pos : 0 < (2 : ℝ) ^ (-((Syracuse3Adic.wordSum a : ℝ) * t)) :=
          Real.rpow_pos_of_pos (by norm_num) _
        have h2mul := mul_le_mul_of_nonneg_right hpow_le h2pos.le
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero] at h2mul
        exact h2mul
      calc Syracuse3Adic.wordWeight a
          = 1 * Syracuse3Adic.wordWeight a := (one_mul _).symm
        _ ≤ (L ^ t * ((3 : ℝ) ^ t) ^ n_max * s ^ Syracuse3Adic.wordSum a) * Syracuse3Adic.wordWeight a :=
            mul_le_mul_of_nonneg_right hmul1 (Syracuse3Adic.wordWeight_nonneg a)
        _ = _ := by ring
    · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hLpos.le _) (by positivity))
        (mul_nonneg (Syracuse3Adic.wordWeight_nonneg a) (pow_nonneg hs_pos.le _))
  have hsum := Syracuse3Adic.summable_wordWeight_mul_pow (d := n_max) hs_pos.le hs_lt2
  have hmgf := Syracuse3Adic.wordWeight_mgf (d := n_max) hs_pos.le hs_lt2
  have hs_div : s / (2 - s) = ((2 : ℝ) ^ (t + 1) - 1)⁻¹ := by
    have h2s : (2 - s) * (2 : ℝ) ^ t = (2 : ℝ) ^ (t + 1) - 1 := by
      dsimp only [s]
      rw [sub_mul, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero,
          mul_comm (2 : ℝ), Real.rpow_add (by norm_num), Real.rpow_one]
    have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) _
    have hs_inv : s * (2 : ℝ) ^ t = 1 := by
      dsimp only [s]; rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
    rw [div_eq_iff (by linarith : 2 - s ≠ 0)]
    have : ((2 : ℝ) ^ (t + 1) - 1)⁻¹ * (2 - s) * (2 : ℝ) ^ t = s * (2 : ℝ) ^ t := by
      rw [mul_assoc, h2s, inv_mul_cancel₀ hden_pos.ne', hs_inv]
    exact (mul_right_cancel₀ h2t_pos.ne' this).symm
  rw [hs_div] at hmgf
  calc (∑' a : Fin n_max → ℕ,
        if (2 : ℝ) ^ Syracuse3Adic.wordSum a < L * (3 : ℝ) ^ n_max then Syracuse3Adic.wordWeight a else 0)
      ≤ ∑' a : Fin n_max → ℕ,
          L ^ t * ((3 : ℝ) ^ t) ^ n_max * (Syracuse3Adic.wordWeight a * s ^ Syracuse3Adic.wordSum a) :=
        Summable.tsum_le_tsum hmarkov (Syracuse3Adic.summable_wordWeight_ite n_max _) (hsum.mul_left _)
    _ = L ^ t * ((3 : ℝ) ^ t) ^ n_max * ∑' a : Fin n_max → ℕ,
          Syracuse3Adic.wordWeight a * s ^ Syracuse3Adic.wordSum a := tsum_mul_left
    _ = L ^ t * ((3 : ℝ) ^ t) ^ n_max * (((2 : ℝ) ^ (t + 1) - 1)⁻¹) ^ n_max := by rw [hmgf]
    _ = L ^ t * ((3 : ℝ) ^ t / ((2 : ℝ) ^ (t + 1) - 1)) ^ n_max := by
        rw [mul_assoc, ← mul_pow, div_eq_mul_inv]

/-- General-`t` version of `Syracuse3Adic.card_badStart_le` for arbitrary `t ∈ (0, 1)`. -/
private lemma card_badStart_le_general_w258 {L t : ℝ} (hL : 1 < L) (ht0 : 0 < t) (ht1 : t < 1)
    {n_max A_max K X : ℕ} (hn_max : 1 ≤ n_max)
    (hA_ge : L * (3 : ℝ) ^ n_max ≤ (2 : ℝ) ^ A_max) :
    (((Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ ¬ Syracuse3Adic.GoodStart L n_max A_max K N)).card : ℝ) ≤
      (X : ℝ) / 2 * (L ^ t * ((3 : ℝ) ^ t / ((2 : ℝ) ^ (t + 1) - 1)) ^ n_max + (2 : ℝ)⁻¹ ^ K) +
      L * (3 : ℝ) ^ n_max +
      (n_max : ℝ) * (L * (3 : ℝ) ^ n_max) * ((X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1) +
      (n_max : ℝ) * (2 : ℝ) ^ A_max := by
  have hLpos : 0 < L := by linarith
  let Bad := (Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ ¬ Syracuse3Adic.GoodStart L n_max A_max K N)
  let Bad1 := (Finset.Ico X (2 * X)).filter (fun N =>
    Odd N ∧ (2 : ℝ) ^ Syracuse3Adic.wordSum (Syracuse3Adic.syrWord n_max N) < L * (3 : ℝ) ^ n_max)
  let Bad2 := (Finset.Ico X (2 * X)).filter (fun N =>
    Odd N ∧ ∃ n ∈ Finset.Icc 1 n_max,
      Syracuse3Adic.FirstPassage L n (Syracuse3Adic.syrWord n N) ∧
      A_max < Syracuse3Adic.wordSum (Syracuse3Adic.syrWord n N))
  let Bad3 := (Finset.Ico X (2 * X)).filter (fun N =>
    Odd N ∧ ∃ n ∈ Finset.Icc 1 n_max,
      Syracuse3Adic.FirstPassage L n (Syracuse3Adic.syrWord n N) ∧
      Syracuse3Adic.wordSum (Syracuse3Adic.syrWord n N) ≤ A_max ∧
      L * (3 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ Syracuse3Adic.wordSum (Syracuse3Adic.syrWord n N) < (2 : ℝ)⁻¹ ^ K)
  have hsub : Bad ⊆ (Bad1 ∪ Bad2) ∪ Bad3 := by
    intro N hN
    simp only [Bad, Finset.mem_filter] at hN
    obtain ⟨hIco, hOdd, hNotGood⟩ := hN
    by_cases hstop : ∃ n : ℕ, 1 ≤ n ∧ n ≤ n_max ∧
        (3 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ Syracuse3Adic.wordSum (Syracuse3Adic.syrWord n N) ≤ L⁻¹
    · let n₀ := Nat.find hstop
      have hn₀_spec := Nat.find_spec hstop
      have hfp : Syracuse3Adic.FirstPassage L n₀ (Syracuse3Adic.syrWord n₀ N) := by
        refine ⟨hn₀_spec.1, ?_, hn₀_spec.2.2⟩
        intro j hj
        rw [Syracuse3Adic.prefixWord_syrWord hj.le]
        by_cases hj0 : j = 0
        · subst hj0; simp only [pow_zero, Syracuse3Adic.wordSum_zero, mul_one]; exact inv_lt_one_of_one_lt₀ hL
        · by_contra hle
          push Not at hle
          exact Nat.find_min hstop hj ⟨by omega, hj.le.trans hn₀_spec.2.1, hle⟩
      by_cases hA : Syracuse3Adic.wordSum (Syracuse3Adic.syrWord n₀ N) ≤ A_max
      · apply Finset.mem_union_right
        simp only [Bad3, Finset.mem_filter]
        refine ⟨hIco, hOdd, n₀, Finset.mem_Icc.mpr ⟨hn₀_spec.1, hn₀_spec.2.1⟩, hfp, hA, ?_⟩
        by_contra hge
        push Not at hge
        exact hNotGood ⟨n₀, hn₀_spec.1, hn₀_spec.2.1, hfp, hA, hge⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        simp only [Bad2, Finset.mem_filter]
        exact ⟨hIco, hOdd, n₀, Finset.mem_Icc.mpr ⟨hn₀_spec.1, hn₀_spec.2.1⟩, hfp, by omega⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      simp only [Bad1, Finset.mem_filter]
      refine ⟨hIco, hOdd, ?_⟩
      push Not at hstop
      have hgt := hstop n_max hn_max le_rfl
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ Syracuse3Adic.wordSum (Syracuse3Adic.syrWord n_max N) := by positivity
      have hmul := mul_lt_mul_of_pos_left hgt hLpos
      rw [mul_inv_cancel₀ hLpos.ne'] at hmul
      have hmul2 := mul_lt_mul_of_pos_right hmul h2pos
      have hcancel : (2 : ℝ)⁻¹ ^ Syracuse3Adic.wordSum (Syracuse3Adic.syrWord n_max N) *
          (2 : ℝ) ^ Syracuse3Adic.wordSum (Syracuse3Adic.syrWord n_max N) = 1 := by
        rw [← mul_pow]; norm_num
      have hrhs : L * ((3 : ℝ) ^ n_max * (2 : ℝ)⁻¹ ^ Syracuse3Adic.wordSum (Syracuse3Adic.syrWord n_max N)) *
            (2 : ℝ) ^ Syracuse3Adic.wordSum (Syracuse3Adic.syrWord n_max N) = L * (3 : ℝ) ^ n_max := by
        calc _ = L * (3 : ℝ) ^ n_max * ((2 : ℝ)⁻¹ ^ Syracuse3Adic.wordSum (Syracuse3Adic.syrWord n_max N) *
                  (2 : ℝ) ^ Syracuse3Adic.wordSum (Syracuse3Adic.syrWord n_max N)) := by ring
          _ = L * (3 : ℝ) ^ n_max * 1 := by rw [hcancel]
          _ = L * (3 : ℝ) ^ n_max := mul_one _
      linarith
  have hBad1 : (Bad1.card : ℝ) ≤
      (X : ℝ) / 2 * (L ^ t * ((3 : ℝ) ^ t / ((2 : ℝ) ^ (t + 1) - 1)) ^ n_max) + L * (3 : ℝ) ^ n_max := by
    let S₁ : Finset (Fin n_max → ℕ) :=
      (Syracuse3Adic.wordBox n_max A_max).filter (fun a => (2 : ℝ) ^ Syracuse3Adic.wordSum a < L * (3 : ℝ) ^ n_max)
    have hBad1_part : Bad1 ⊆ S₁.biUnion (fun a =>
        (Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ Syracuse3Adic.HasSyrWord n_max a N)) := by
      intro N hN
      simp only [Bad1, Finset.mem_filter] at hN
      rw [Finset.mem_biUnion]
      refine ⟨Syracuse3Adic.syrWord n_max N, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Syracuse3Adic.mem_wordBox_of_wordSum_le ?_, hN.2.2⟩
        have h2le : (2 : ℝ) ^ Syracuse3Adic.wordSum (Syracuse3Adic.syrWord n_max N) ≤ (2 : ℝ) ^ A_max :=
          hN.2.2.le.trans hA_ge
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hgt; linarith
      · exact Finset.mem_filter.mpr ⟨hN.1, hN.2.1, Syracuse3Adic.hasSyrWord_syrWord hN.2.1⟩
    have hcard_le : (Bad1.card : ℝ) ≤
        ∑ a ∈ S₁, (((Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ Syracuse3Adic.HasSyrWord n_max a N)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hBad1_part).trans Finset.card_biUnion_le
    have heach : ∀ a ∈ S₁,
        (((Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ Syracuse3Adic.HasSyrWord n_max a N)).card : ℝ) ≤
          (X : ℝ) / 2 * Syracuse3Adic.wordWeight a + 1 := by
      intro a _
      have hmod := Syracuse3Adic.card_Ico_unique_mod_le (X := X) (m := 2 ^ (Syracuse3Adic.wordSum a + 1))
        (Nat.one_le_pow _ 2 (by decide))
        (S := (Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ Syracuse3Adic.HasSyrWord n_max a N))
        (Finset.filter_subset _ _)
        (fun N₁ h1 N₂ h2 =>
          Syracuse3Adic.syrWord_mod_pow_two_unique (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
            (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2)
      have hrew : (X : ℝ) / ((2 ^ (Syracuse3Adic.wordSum a + 1) : ℕ) : ℝ) =
          (X : ℝ) / 2 * Syracuse3Adic.wordWeight a := by
        unfold Syracuse3Adic.wordWeight; push_cast; rw [pow_succ, inv_pow]; ring
      rwa [hrew] at hmod
    have hS1_sum : ∑ a ∈ S₁, Syracuse3Adic.wordWeight a ≤
        L ^ t * ((3 : ℝ) ^ t / ((2 : ℝ) ^ (t + 1) - 1)) ^ n_max := by
      calc ∑ a ∈ S₁, Syracuse3Adic.wordWeight a
          = ∑ a ∈ S₁, if (2 : ℝ) ^ Syracuse3Adic.wordSum a < L * (3 : ℝ) ^ n_max
              then Syracuse3Adic.wordWeight a else 0 :=
            Finset.sum_congr rfl fun a ha => (ite_eq_left (Finset.mem_filter.mp ha).2).symm
        _ ≤ ∑' a : Fin n_max → ℕ, if (2 : ℝ) ^ Syracuse3Adic.wordSum a < L * (3 : ℝ) ^ n_max
              then Syracuse3Adic.wordWeight a else 0 :=
            Summable.sum_le_tsum S₁
              (fun a _ => by split_ifs <;> [exact Syracuse3Adic.wordWeight_nonneg a; exact le_rfl])
              (Syracuse3Adic.summable_wordWeight_ite n_max _)
        _ ≤ L ^ t * ((3 : ℝ) ^ t / ((2 : ℝ) ^ (t + 1) - 1)) ^ n_max :=
            prob_slow_stop_le_general_w258 hL ht0 ht1 n_max
    have hS1_card : (S₁.card : ℝ) ≤ L * (3 : ℝ) ^ n_max :=
      Syracuse3Adic.card_words_bounded_sum (by positivity) S₁ (fun a ha => (Finset.mem_filter.mp ha).2.le)
    calc (Bad1.card : ℝ)
        ≤ ∑ a ∈ S₁, ((X : ℝ) / 2 * Syracuse3Adic.wordWeight a + 1) := hcard_le.trans (Finset.sum_le_sum heach)
      _ = (X : ℝ) / 2 * (∑ a ∈ S₁, Syracuse3Adic.wordWeight a) + (S₁.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := by
          have hX0 : (0 : ℝ) ≤ (X : ℝ) / 2 := by positivity
          nlinarith
  have hBad2 : (Bad2.card : ℝ) ≤
      (n_max : ℝ) * (L * (3 : ℝ) ^ n_max) * ((X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1) := by
    let Bad2_n (n : ℕ) : Finset ℕ := (Finset.Ico X (2 * X)).filter (fun N =>
      Odd N ∧ Syracuse3Adic.FirstPassage L n (Syracuse3Adic.syrWord n N) ∧
      A_max < Syracuse3Adic.wordSum (Syracuse3Adic.syrWord n N))
    have hpart2 : Bad2 ⊆ (Finset.Icc 1 n_max).biUnion Bad2_n := by
      intro N hN
      simp only [Bad2, Finset.mem_filter] at hN
      obtain ⟨hIco, hOdd, n, hn_mem, hfp, hA⟩ := hN
      exact Finset.mem_biUnion.mpr ⟨n, hn_mem, Finset.mem_filter.mpr ⟨hIco, hOdd, hfp, hA⟩⟩
    have hle_sum : (Bad2.card : ℝ) ≤ ∑ n ∈ Finset.Icc 1 n_max, ((Bad2_n n).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hpart2).trans Finset.card_biUnion_le
    have heach_n : ∀ n ∈ Finset.Icc 1 n_max,
        ((Bad2_n n).card : ℝ) ≤ (L * (3 : ℝ) ^ n_max) * ((X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1) := by
      intro n hn_mem
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_mem).1
      have hn_le : n ≤ n_max := (Finset.mem_Icc.mp hn_mem).2
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      let U : Finset (Fin k → ℕ) :=
        (Syracuse3Adic.wordBox k A_max).filter (fun u => (2 : ℝ) ^ Syracuse3Adic.wordSum u < L * (3 : ℝ) ^ k)
      have hpart_u : Bad2_n (k + 1) ⊆ U.biUnion (fun u =>
          (Finset.Ico X (2 * X)).filter (fun N =>
            Odd N ∧ Syracuse3Adic.HasSyrWord k u N ∧
            A_max < Syracuse3Adic.wordSum u + Collatz.Theory.syrExp (Collatz.Theory.syrIter k N))) := by
        intro N hN
        simp only [Bad2_n, Finset.mem_filter] at hN
        obtain ⟨hIco, hOdd, hfp, hA⟩ := hN
        let u := Syracuse3Adic.syrWord k N
        have hu_lt : (2 : ℝ) ^ Syracuse3Adic.wordSum u < L * (3 : ℝ) ^ k := by
          have hprev := hfp.2.1 k (Nat.lt_succ_self k)
          rw [Syracuse3Adic.prefixWord_syrWord (Nat.le_succ k)] at hprev
          have hmul := mul_lt_mul_of_pos_left hprev hLpos
          rw [mul_inv_cancel₀ hLpos.ne'] at hmul
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ Syracuse3Adic.wordSum u := by positivity
          have hmul2 := mul_lt_mul_of_pos_right hmul h2pos
          have hcancel : (2 : ℝ)⁻¹ ^ Syracuse3Adic.wordSum u * (2 : ℝ) ^ Syracuse3Adic.wordSum u = 1 := by
            rw [← mul_pow]; norm_num
          have hrhs : L * ((3 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ Syracuse3Adic.wordSum u) *
                (2 : ℝ) ^ Syracuse3Adic.wordSum u = L * (3 : ℝ) ^ k := by
            calc _ = L * (3 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ Syracuse3Adic.wordSum u * (2 : ℝ) ^ Syracuse3Adic.wordSum u) := by ring
              _ = L * (3 : ℝ) ^ k * 1 := by rw [hcancel]
              _ = L * (3 : ℝ) ^ k := mul_one _
          linarith
        have hu_le_A : Syracuse3Adic.wordSum u ≤ A_max := by
          have h3le : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ n_max := pow_le_pow_right₀ (by norm_num) (by omega)
          have h2le : (2 : ℝ) ^ Syracuse3Adic.wordSum u ≤ (2 : ℝ) ^ A_max := by nlinarith
          by_contra hgt; push Not at hgt
          have := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hgt; linarith
        have hsum_k1 : Syracuse3Adic.wordSum (Syracuse3Adic.syrWord (k + 1) N) =
            Syracuse3Adic.wordSum u + Collatz.Theory.syrExp (Collatz.Theory.syrIter k N) := by
          have hsnoc : Syracuse3Adic.syrWord (k + 1) N =
              Fin.snoc u (Collatz.Theory.syrExp (Collatz.Theory.syrIter k N) - 1) := by
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp [Syracuse3Adic.syrWord]
            · intro j; simp [u, Syracuse3Adic.syrWord, Fin.snoc_castSucc]
          have hexp_pos : 0 < Collatz.Theory.syrExp (Collatz.Theory.syrIter k N) :=
            Collatz.Theory.syrExp_pos (Collatz.Theory.syrIter_odd k N (Nat.odd_iff.mp hOdd))
          rw [hsnoc, Syracuse3Adic.wordSum_snoc]; omega
        rw [Finset.mem_biUnion]
        refine ⟨u, Finset.mem_filter.mpr ⟨Syracuse3Adic.mem_wordBox_of_wordSum_le hu_le_A, hu_lt⟩,
          Finset.mem_filter.mpr ⟨hIco, hOdd, Syracuse3Adic.hasSyrWord_syrWord hOdd, by omega⟩⟩
      have hcard_u : ((Bad2_n (k + 1)).card : ℝ) ≤
          ∑ u ∈ U, (((Finset.Ico X (2 * X)).filter (fun N =>
            Odd N ∧ Syracuse3Adic.HasSyrWord k u N ∧
            A_max < Syracuse3Adic.wordSum u + Collatz.Theory.syrExp (Collatz.Theory.syrIter k N))).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hpart_u).trans Finset.card_biUnion_le
      have heach_u : ∀ u ∈ U,
          (((Finset.Ico X (2 * X)).filter (fun N =>
            Odd N ∧ Syracuse3Adic.HasSyrWord k u N ∧
            A_max < Syracuse3Adic.wordSum u + Collatz.Theory.syrExp (Collatz.Theory.syrIter k N))).card : ℝ) ≤
          (X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1 := by
        intro u hu
        have hu_le_A : Syracuse3Adic.wordSum u ≤ A_max := by
          have hlt := (Finset.mem_filter.mp hu).2
          have h3le : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ n_max := pow_le_pow_right₀ (by norm_num) (by omega)
          have h2le : (2 : ℝ) ^ Syracuse3Adic.wordSum u ≤ (2 : ℝ) ^ A_max := by nlinarith
          by_contra hgt; push Not at hgt
          have := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hgt; linarith
        have hmod := Syracuse3Adic.card_Ico_unique_mod_le (X := X) (m := 2 ^ (A_max + 1))
          (Nat.one_le_pow _ 2 (by decide))
          (S := (Finset.Ico X (2 * X)).filter (fun N =>
            Odd N ∧ Syracuse3Adic.HasSyrWord k u N ∧
            A_max < Syracuse3Adic.wordSum u + Collatz.Theory.syrExp (Collatz.Theory.syrIter k N)))
          (Finset.filter_subset _ _)
          (fun N₁ h1 N₂ h2 =>
            Syracuse3Adic.syrWord_prefix_high_exp_unique hu_le_A
              (Finset.mem_filter.mp h1).2.2.1 (Finset.mem_filter.mp h2).2.2.1
              (Finset.mem_filter.mp h1).2.2.2 (Finset.mem_filter.mp h2).2.2.2)
        simpa [Nat.cast_pow] using hmod
      have hU_card : (U.card : ℝ) ≤ L * (3 : ℝ) ^ n_max := by
        have h3le : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ n_max := pow_le_pow_right₀ (by norm_num) (by omega)
        exact Syracuse3Adic.card_words_bounded_sum (by positivity) U (fun u hu => by
          have hlt := (Finset.mem_filter.mp hu).2; nlinarith)
      calc ((Bad2_n (k + 1)).card : ℝ)
          ≤ ∑ _u ∈ U, ((X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1) := hcard_u.trans (Finset.sum_le_sum heach_u)
        _ = (U.card : ℝ) * ((X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L * (3 : ℝ) ^ n_max) * ((X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1) :=
            mul_le_mul_of_nonneg_right hU_card (by positivity)
    calc (Bad2.card : ℝ)
        ≤ ∑ _n ∈ Finset.Icc 1 n_max,
            (L * (3 : ℝ) ^ n_max) * ((X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1) :=
          hle_sum.trans (Finset.sum_le_sum heach_n)
      _ = ((Finset.Icc 1 n_max).card : ℝ) * ((L * (3 : ℝ) ^ n_max) * ((X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (n_max : ℝ) * (L * (3 : ℝ) ^ n_max) * ((X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1) := by
          rw [Nat.card_Icc]; simp [mul_assoc]
  have hBad3 : (Bad3.card : ℝ) ≤ (X : ℝ) / 2 * (2 : ℝ)⁻¹ ^ K + (n_max : ℝ) * (2 : ℝ) ^ A_max := by
    let Bad3_n (n : ℕ) : Finset ℕ := (Finset.Ico X (2 * X)).filter (fun N =>
      Odd N ∧ Syracuse3Adic.FirstPassage L n (Syracuse3Adic.syrWord n N) ∧
      Syracuse3Adic.wordSum (Syracuse3Adic.syrWord n N) ≤ A_max ∧
      L * (3 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ Syracuse3Adic.wordSum (Syracuse3Adic.syrWord n N) < (2 : ℝ)⁻¹ ^ K)
    have hpart3 : Bad3 ⊆ (Finset.Icc 1 n_max).biUnion Bad3_n := by
      intro N hN
      simp only [Bad3, Finset.mem_filter] at hN
      obtain ⟨hIco, hOdd, n, hn_mem, hfp, hA, hov⟩ := hN
      exact Finset.mem_biUnion.mpr ⟨n, hn_mem, Finset.mem_filter.mpr ⟨hIco, hOdd, hfp, hA, hov⟩⟩
    have hle_sum : (Bad3.card : ℝ) ≤ ∑ n ∈ Finset.Icc 1 n_max, ((Bad3_n n).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hpart3).trans Finset.card_biUnion_le
    have heach_n : ∀ n ∈ Finset.Icc 1 n_max,
        ((Bad3_n n).card : ℝ) ≤
          (X : ℝ) / 2 * (∑' a : Fin n → ℕ,
            if Syracuse3Adic.FirstPassage L n a ∧
              L * (3 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ Syracuse3Adic.wordSum a < (2 : ℝ)⁻¹ ^ K
            then Syracuse3Adic.wordWeight a else 0) + (2 : ℝ) ^ A_max := by
      intro n _
      let S₃ : Finset (Fin n → ℕ) := (Syracuse3Adic.wordBox n A_max).filter (fun a =>
        Syracuse3Adic.FirstPassage L n a ∧ Syracuse3Adic.wordSum a ≤ A_max ∧
        L * (3 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ Syracuse3Adic.wordSum a < (2 : ℝ)⁻¹ ^ K)
      have hpart_a : Bad3_n n ⊆ S₃.biUnion (fun a =>
          (Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ Syracuse3Adic.HasSyrWord n a N)) := by
        intro N hN
        simp only [Bad3_n, Finset.mem_filter] at hN
        obtain ⟨hIco, hOdd, hfp, hA, hov⟩ := hN
        exact Finset.mem_biUnion.mpr ⟨Syracuse3Adic.syrWord n N,
          Finset.mem_filter.mpr ⟨Syracuse3Adic.mem_wordBox_of_wordSum_le hA, hfp, hA, hov⟩,
          Finset.mem_filter.mpr ⟨hIco, hOdd, Syracuse3Adic.hasSyrWord_syrWord hOdd⟩⟩
      have hcard_a : ((Bad3_n n).card : ℝ) ≤
          ∑ a ∈ S₃, (((Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ Syracuse3Adic.HasSyrWord n a N)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hpart_a).trans Finset.card_biUnion_le
      have heach_a : ∀ a ∈ S₃,
          (((Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ Syracuse3Adic.HasSyrWord n a N)).card : ℝ) ≤
            (X : ℝ) / 2 * Syracuse3Adic.wordWeight a + 1 := by
        intro a _
        have hmod := Syracuse3Adic.card_Ico_unique_mod_le (X := X) (m := 2 ^ (Syracuse3Adic.wordSum a + 1))
          (Nat.one_le_pow _ 2 (by decide))
          (S := (Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ Syracuse3Adic.HasSyrWord n a N))
          (Finset.filter_subset _ _)
          (fun N₁ h1 N₂ h2 =>
            Syracuse3Adic.syrWord_mod_pow_two_unique (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
              (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2)
        have hrew : (X : ℝ) / ((2 ^ (Syracuse3Adic.wordSum a + 1) : ℕ) : ℝ) =
            (X : ℝ) / 2 * Syracuse3Adic.wordWeight a := by
          unfold Syracuse3Adic.wordWeight; push_cast; rw [pow_succ, inv_pow]; ring
        rwa [hrew] at hmod
      have hS3_sum : ∑ a ∈ S₃, Syracuse3Adic.wordWeight a ≤
          ∑' a : Fin n → ℕ,
            if Syracuse3Adic.FirstPassage L n a ∧
              L * (3 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ Syracuse3Adic.wordSum a < (2 : ℝ)⁻¹ ^ K
            then Syracuse3Adic.wordWeight a else 0 := by
        calc ∑ a ∈ S₃, Syracuse3Adic.wordWeight a
            = ∑ a ∈ S₃,
                if Syracuse3Adic.FirstPassage L n a ∧
                  L * (3 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ Syracuse3Adic.wordSum a < (2 : ℝ)⁻¹ ^ K
                then Syracuse3Adic.wordWeight a else 0 := by
              refine Finset.sum_congr rfl fun a ha => ?_
              have hm := (Finset.mem_filter.mp ha).2
              exact (ite_eq_left ⟨hm.1, hm.2.2⟩).symm
          _ ≤ _ := Summable.sum_le_tsum S₃
              (fun a _ => by split_ifs <;> [exact Syracuse3Adic.wordWeight_nonneg a; exact le_rfl])
              (Syracuse3Adic.summable_wordWeight_ite n _)
      have hS3_card : (S₃.card : ℝ) ≤ (2 : ℝ) ^ A_max :=
        Syracuse3Adic.card_words_bounded_sum (by positivity) S₃ (fun a ha =>
          pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp ha).2.2.1)
      calc ((Bad3_n n).card : ℝ)
          ≤ ∑ a ∈ S₃, ((X : ℝ) / 2 * Syracuse3Adic.wordWeight a + 1) := hcard_a.trans (Finset.sum_le_sum heach_a)
        _ = (X : ℝ) / 2 * (∑ a ∈ S₃, Syracuse3Adic.wordWeight a) + (S₃.card : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ _ := by
            have hX0 : (0 : ℝ) ≤ (X : ℝ) / 2 := by positivity
            nlinarith
    calc (Bad3.card : ℝ)
        ≤ ∑ n ∈ Finset.Icc 1 n_max,
            ((X : ℝ) / 2 * (∑' a : Fin n → ℕ,
              if Syracuse3Adic.FirstPassage L n a ∧
                L * (3 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ Syracuse3Adic.wordSum a < (2 : ℝ)⁻¹ ^ K
              then Syracuse3Adic.wordWeight a else 0) + (2 : ℝ) ^ A_max) :=
          hle_sum.trans (Finset.sum_le_sum heach_n)
      _ = (X : ℝ) / 2 * (∑ n ∈ Finset.Icc 1 n_max,
            ∑' a : Fin n → ℕ,
              if Syracuse3Adic.FirstPassage L n a ∧
                L * (3 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ Syracuse3Adic.wordSum a < (2 : ℝ)⁻¹ ^ K
              then Syracuse3Adic.wordWeight a else 0) + ((Finset.Icc 1 n_max).card : ℝ) * (2 : ℝ) ^ A_max := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (X : ℝ) / 2 * (2 : ℝ)⁻¹ ^ K + (n_max : ℝ) * (2 : ℝ) ^ A_max := by
          rw [Nat.card_Icc]; simp only [Nat.add_sub_cancel]
          have hov := Syracuse3Adic.sum_prob_overshoot_le hL n_max K
          have hX0 : (0 : ℝ) ≤ (X : ℝ) / 2 := by positivity
          nlinarith
  have hunion_nat : Bad.card ≤ Bad1.card + Bad2.card + Bad3.card := by
    calc Bad.card ≤ ((Bad1 ∪ Bad2) ∪ Bad3).card := Finset.card_le_card hsub
      _ ≤ (Bad1 ∪ Bad2).card + Bad3.card := Finset.card_union_le _ _
      _ ≤ Bad1.card + Bad2.card + Bad3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hunion_real : (Bad.card : ℝ) ≤ (Bad1.card : ℝ) + (Bad2.card : ℝ) + (Bad3.card : ℝ) := by
    exact_mod_cast hunion_nat
  linarith

/-- For every `θ ∈ (theta0, 1)`, there exists a tilt `t ∈ (0, 1)` making the Chernoff rate strictly negative. -/
private lemma exists_tilt_rate_neg_w258 {θ : ℝ} (hθ_lo : theta0 < θ) (_hθ_hi : θ < 1) :
    let δ₁ := (θ - theta0) / 4
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      (1 - 2 * δ₁) * t - ((θ - 2 * δ₁) / Real.log 3) * Real.log ((2 : ℝ) ^ (t + 1) - 1) < 0 := by
  intro δ₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hth_pos : 0 < theta0 := by unfold theta0; positivity
  have hδ₁_pos : 0 < δ₁ := by dsimp only [δ₁]; linarith
  let f : ℝ → ℝ := fun t =>
    (1 - 2 * δ₁) * t - ((θ - 2 * δ₁) / Real.log 3) * Real.log ((2 : ℝ) ^ (t + 1) - 1)
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    norm_num [Real.rpow_one, Real.log_one]
  have hd_pow : HasDerivAt (fun t : ℝ => (2 : ℝ) ^ (t + 1) - 1) (Real.log 2 * 2) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t + 1) 1 0 := (hasDerivAt_id (0 : ℝ)).add_const 1
    have h2 : HasDerivAt (fun t : ℝ => (2 : ℝ) ^ (t + 1)) (Real.log 2 * 1 * (2 : ℝ) ^ ((0 : ℝ) + 1)) 0 :=
      HasDerivAt.const_rpow (by norm_num : (0 : ℝ) < 2) h1
    have h3 := h2.sub_const (1 : ℝ)
    convert h3 using 1
    norm_num [Real.rpow_one]
  have hd_log : HasDerivAt (fun t : ℝ => Real.log ((2 : ℝ) ^ (t + 1) - 1)) (2 * Real.log 2) 0 := by
    have hne : (2 : ℝ) ^ ((0 : ℝ) + 1) - 1 ≠ 0 := by norm_num [Real.rpow_one]
    have h := hd_pow.log hne
    convert h using 1
    norm_num [Real.rpow_one]; ring
  have hd_f : HasDerivAt f ((1 - 2 * δ₁) - ((θ - 2 * δ₁) / Real.log 3) * (2 * Real.log 2)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (1 - 2 * δ₁) * t) ((1 - 2 * δ₁) * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_mul (1 - 2 * δ₁)
    have h2 := hd_log.const_mul ((θ - 2 * δ₁) / Real.log 3)
    have hsub : HasDerivAt f ((1 - 2 * δ₁) * 1 - (θ - 2 * δ₁) / Real.log 3 * (2 * Real.log 2)) 0 :=
      h1.sub h2
    exact hsub.congr_deriv (by ring)
  have hderiv_neg : (1 - 2 * δ₁) - ((θ - 2 * δ₁) / Real.log 3) * (2 * Real.log 2) < 0 := by
    have hrew : ((θ - 2 * δ₁) / Real.log 3) * (2 * Real.log 2) = (θ - 2 * δ₁) / theta0 := by
      unfold theta0; field_simp [hlog2.ne', hlog3.ne']
    rw [hrew]
    have hgt1 : 1 < (θ - 2 * δ₁) / theta0 := by
      rw [one_lt_div hth_pos]; dsimp only [δ₁]; linarith
    linarith
  have hslope := hd_f.tendsto_slope_zero_right
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t⁻¹ • (f (0 + t) - f 0) < 0 :=
    hslope.eventually (gt_mem_nhds hderiv_neg)
  have hev1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < (1 : ℝ) :=
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨t, ht_neg, ht_lt1, ht_pos⟩ := (hev.and (hev1.and self_mem_nhdsWithin)).exists
  change 0 < t at ht_pos
  rw [zero_add, hf0, sub_zero, smul_eq_mul] at ht_neg
  have hft : f t < 0 := by
    by_contra hge
    push Not at hge
    have : 0 ≤ t⁻¹ * f t := mul_nonneg (inv_nonneg.mpr ht_pos.le) hge
    linarith
  exact ⟨t, ht_pos, ht_lt1, hft⟩

/-- 5-line Cauchy–Schwarz split eliminating `ConcaveOn`:
for every `x ∈ (0, 1]` and `δ ∈ (0, 1]`,
`x^{1/2} (log(20 / x))^{3/2} ≤ 40 * δ^{1/2} + 3 * (log(20 / δ))^{3/2} * x^{1/2}`. -/
private lemma psi_le_linear_sqrt_w258 {x δ : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    x ^ (1 / 2 : ℝ) * (Real.log (20 / x)) ^ (3 / 2 : ℝ) ≤
      40 * δ ^ (1 / 2 : ℝ) + 3 * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by
  have hlogδ_pos : 0 < Real.log (20 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hlogx_pos : 0 < Real.log (20 / x) := Real.log_pos (by rw [one_lt_div hx0]; linarith)
  by_cases hcase : δ ^ 2 ≤ x
  · have h20 : 20 / x ≤ (20 / δ) ^ 2 := by
      have h1 : 20 / x ≤ 20 / δ ^ 2 := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hδ0) hcase
      have h2 : 20 / δ ^ 2 ≤ (20 / δ) ^ 2 := by
        rw [div_pow]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg δ)
      exact h1.trans h2
    have hlog_le : Real.log (20 / x) ≤ 2 * Real.log (20 / δ) := by
      have h := Real.log_le_log (by positivity) h20
      rw [Real.log_pow] at h; push_cast at h; exact h
    have hrpow_le : (Real.log (20 / x)) ^ (3 / 2 : ℝ) ≤ 3 * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) := by
      have h1 : (Real.log (20 / x)) ^ (3 / 2 : ℝ) ≤ (2 * Real.log (20 / δ)) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow hlogx_pos.le hlog_le (by norm_num)
      rw [Real.mul_rpow (by norm_num) hlogδ_pos.le] at h1
      have h23 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
        have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (3 : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
          norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
      have h3 := mul_le_mul_of_nonneg_right h23 (Real.rpow_nonneg hlogδ_pos.le (3 / 2 : ℝ))
      exact h1.trans h3
    have hterm2 := mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg hx0.le (1 / 2 : ℝ))
    have hterm1 : 0 ≤ 40 * δ ^ (1 / 2 : ℝ) := by positivity
    linarith
  · push Not at hcase
    have hlog6 : Real.log (20 / x) ≤ 6 * (20 / x) ^ (1 / 6 : ℝ) := by
      have hu : 0 < (20 / x) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      have h1 : Real.log ((20 / x) ^ (1 / 6 : ℝ)) ≤ (20 / x) ^ (1 / 6 : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hu]
      rw [Real.log_rpow (by positivity)] at h1
      linarith
    have hpow32 : (Real.log (20 / x)) ^ (3 / 2 : ℝ) ≤
        (6 : ℝ) ^ (3 / 2 : ℝ) * (20 / x) ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow hlogx_pos.le hlog6 (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rw [Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_mul (by positivity)] at h1
      convert h1 using 2; norm_num
    have hconst : (6 : ℝ) ^ (3 / 2 : ℝ) * (20 : ℝ) ^ (1 / 4 : ℝ) ≤ 40 := by
      have h4 : ((6 : ℝ) ^ (3 / 2 : ℝ) * (20 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ (40 : ℝ) ^ 4 := by
        rw [mul_pow, ← Real.rpow_natCast ((6 : ℝ) ^ (3 / 2 : ℝ)) 4, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((20 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      by_contra hgt; push Not at hgt
      have := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 40) (by decide : 4 ≠ 0)
      linarith
    have hx14 : x ^ (1 / 4 : ℝ) ≤ δ ^ (1 / 2 : ℝ) := by
      calc x ^ (1 / 4 : ℝ) ≤ (δ ^ 2) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hx0.le hcase.le (by norm_num)
        _ = δ ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ0.le]; congr 1; norm_num
    have hsimp : x ^ (1 / 2 : ℝ) * (20 / x) ^ (1 / 4 : ℝ) = (20 : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
      rw [Real.div_rpow (by norm_num) hx0.le, div_eq_mul_inv ((20 : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_neg hx0.le]
      calc x ^ (1 / 2 : ℝ) * ((20 : ℝ) ^ (1 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ)))
          = (20 : ℝ) ^ (1 / 4 : ℝ) * (x ^ (1 / 2 : ℝ) * x ^ (-(1 / 4 : ℝ))) := by ring
        _ = (20 : ℝ) ^ (1 / 4 : ℝ) * x ^ ((1 / 2 : ℝ) + -(1 / 4 : ℝ)) := by rw [← Real.rpow_add hx0]
        _ = (20 : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by congr 2; norm_num
    have hbound : x ^ (1 / 2 : ℝ) * (Real.log (20 / x)) ^ (3 / 2 : ℝ) ≤ 40 * δ ^ (1 / 2 : ℝ) := by
      calc x ^ (1 / 2 : ℝ) * (Real.log (20 / x)) ^ (3 / 2 : ℝ)
          ≤ x ^ (1 / 2 : ℝ) * ((6 : ℝ) ^ (3 / 2 : ℝ) * (20 / x) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow32 (by positivity)
        _ = (6 : ℝ) ^ (3 / 2 : ℝ) * (x ^ (1 / 2 : ℝ) * (20 / x) ^ (1 / 4 : ℝ)) := by ring
        _ = ((6 : ℝ) ^ (3 / 2 : ℝ) * (20 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 : ℝ) := by rw [hsimp]; ring
        _ ≤ 40 * δ ^ (1 / 2 : ℝ) :=
            mul_le_mul hconst hx14 (by positivity) (by norm_num)
    have hterm2 : 0 ≤ 3 * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by positivity
    linarith

/-- Abel summation on `[a₀, M]`: uniform prefix density `≤ δ` implies harmonic density `≤ δ * (1 + log(M / a₀))`. -/
private lemma abel_harmonic_sum_le_w258 (P : ℕ → Prop) {a₀ M : ℕ} (ha₀ : 1 ≤ a₀) (hM : a₀ ≤ M)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hpref : ∀ m : ℕ, a₀ ≤ m → m ≤ M → (((Finset.Icc 1 m).filter P).card : ℝ) ≤ δ * (m : ℝ)) :
    (∑ n ∈ (Finset.Icc a₀ M).filter P, (1 : ℝ) / (n : ℝ)) ≤
      δ * (1 + Real.log ((M : ℝ) / (a₀ : ℝ))) := by
  let F : ℕ → ℝ := fun m => (((Finset.Icc 1 m).filter P).card : ℝ)
  have hF_nn : ∀ m, 0 ≤ F m := fun m => Nat.cast_nonneg _
  have hF_diff : ∀ m : ℕ, 1 ≤ m →
      (if P m then (1 : ℝ) else 0) = F m - F (m - 1) := by
    intro m hm
    have hsplit : (Finset.Icc 1 m).filter P =
        (Finset.Icc 1 (m - 1)).filter P ∪ (if P m then ({m} : Finset ℕ) else ∅) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
      split_ifs with hPm
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, hPx⟩
          by_cases hxm : x = m
          · exact Or.inr hxm
          · exact Or.inl ⟨⟨h1, by omega⟩, hPx⟩
        · rintro (⟨⟨h1, h2⟩, hPx⟩ | rfl)
          · exact ⟨⟨h1, by omega⟩, hPx⟩
          · exact ⟨⟨hm, le_rfl⟩, hPm⟩
      · simp only [Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨⟨h1, h2⟩, hPx⟩
          have hxm : x ≠ m := fun h => hPm (h ▸ hPx)
          exact ⟨⟨h1, by omega⟩, hPx⟩
        · rintro ⟨⟨h1, h2⟩, hPx⟩
          exact ⟨⟨h1, by omega⟩, hPx⟩
    have hdisj : Disjoint ((Finset.Icc 1 (m - 1)).filter P)
        (if P m then ({m} : Finset ℕ) else ∅) := by
      split_ifs
      · rw [Finset.disjoint_singleton_right]; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      · exact Finset.disjoint_empty_right _
    have hcard := congrArg Finset.card hsplit
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    dsimp only [F]
    split_ifs at hcard ⊢
    · rw [Finset.card_singleton] at hcard
      have hreal : (((Finset.Icc 1 m).filter P).card : ℝ) =
          (((Finset.Icc 1 (m - 1)).filter P).card : ℝ) + 1 := by exact_mod_cast hcard
      linarith
    · rw [Finset.card_empty, add_zero] at hcard
      have hreal : (((Finset.Icc 1 m).filter P).card : ℝ) =
          (((Finset.Icc 1 (m - 1)).filter P).card : ℝ) := by exact_mod_cast hcard
      linarith
  have hsum_eq : (∑ n ∈ (Finset.Icc a₀ M).filter P, (1 : ℝ) / (n : ℝ)) =
      ∑ n ∈ Finset.Icc a₀ M, (F n - F (n - 1)) / (n : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := ha₀.trans (Finset.mem_Icc.mp hn).1
    rw [← hF_diff n hn1]
    split_ifs <;> ring
  have habel : ∀ k : ℕ,
      ∑ n ∈ Finset.Icc a₀ (a₀ + k), (F n - F (n - 1)) / (n : ℝ) =
        F (a₀ + k) / ((a₀ + k : ℕ) : ℝ) - F (a₀ - 1) / (a₀ : ℝ) +
          ∑ j ∈ Finset.range k, F (a₀ + j) * ((1 : ℝ) / ((a₀ + j : ℕ) : ℝ) - 1 / ((a₀ + j + 1 : ℕ) : ℝ)) := by
    intro k
    induction k with
    | zero =>
      simp only [add_zero, Finset.Icc_self, Finset.sum_singleton, Finset.range_zero, Finset.sum_empty]
      ring
    | succ k ih =>
      have hIcc : Finset.Icc a₀ (a₀ + (k + 1)) = insert (a₀ + (k + 1)) (Finset.Icc a₀ (a₀ + k)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : a₀ + (k + 1) ∉ Finset.Icc a₀ (a₀ + k) := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnotmem, ih, Finset.sum_range_succ,
          show a₀ + (k + 1) - 1 = a₀ + k by omega,
          show a₀ + (k + 1) = a₀ + k + 1 by omega]
      ring
  have hrewM : M = a₀ + (M - a₀) := (Nat.add_sub_of_le hM).symm
  rw [hsum_eq, hrewM, habel (M - a₀)]
  have hterm1 : F (a₀ + (M - a₀)) / ((a₀ + (M - a₀) : ℕ) : ℝ) ≤ δ := by
    have hpos : (0 : ℝ) < ((a₀ + (M - a₀) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a₀ + (M - a₀))
    rw [div_le_iff₀ hpos]
    exact hpref (a₀ + (M - a₀)) (by omega) (by omega)
  have hterm2 : 0 ≤ F (a₀ - 1) / (a₀ : ℝ) := div_nonneg (hF_nn _) (Nat.cast_nonneg _)
  have hterm3 : (∑ j ∈ Finset.range (M - a₀),
      F (a₀ + j) * ((1 : ℝ) / ((a₀ + j : ℕ) : ℝ) - 1 / ((a₀ + j + 1 : ℕ) : ℝ))) ≤
      δ * Real.log (((a₀ + (M - a₀) : ℕ) : ℝ) / (a₀ : ℝ)) := by
    have hlog_step : ∀ j : ℕ,
        (1 : ℝ) / ((a₀ + j + 1 : ℕ) : ℝ) ≤
          Real.log (((a₀ + (j + 1) : ℕ) : ℝ) / (a₀ : ℝ)) -
          Real.log (((a₀ + j : ℕ) : ℝ) / (a₀ : ℝ)) := by
      intro j
      have hpos1 : (0 : ℝ) < ((a₀ + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a₀ + j)
      have hpos2 : (0 : ℝ) < ((a₀ + (j + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a₀ + (j + 1))
      have ha₀_pos : (0 : ℝ) < (a₀ : ℝ) := by exact_mod_cast (by omega : 0 < a₀)
      rw [← Real.log_div (div_pos hpos2 ha₀_pos).ne' (div_pos hpos1 ha₀_pos).ne']
      have hrat : (((a₀ + (j + 1) : ℕ) : ℝ) / (a₀ : ℝ)) / (((a₀ + j : ℕ) : ℝ) / (a₀ : ℝ)) =
          ((a₀ + j + 1 : ℕ) : ℝ) / ((a₀ + j : ℕ) : ℝ) := by
        rw [show a₀ + (j + 1) = a₀ + j + 1 by omega]; field_simp [ha₀_pos.ne']
      rw [hrat]
      have h := one_sub_inv_le_log_w258 (y := ((a₀ + j + 1 : ℕ) : ℝ) / ((a₀ + j : ℕ) : ℝ)) (by positivity)
      have hsub : 1 - (((a₀ + j + 1 : ℕ) : ℝ) / ((a₀ + j : ℕ) : ℝ))⁻¹ =
          1 / ((a₀ + j + 1 : ℕ) : ℝ) := by
        rw [inv_div]
        have hsucc : ((a₀ + j + 1 : ℕ) : ℝ) = ((a₀ + j : ℕ) : ℝ) + 1 := by push_cast; ring
        have hpos2' : (0 : ℝ) < ((a₀ + j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a₀ + j + 1)
        field_simp [hpos2'.ne']; linarith
      linarith
    have htele : ∀ k : ℕ,
        ∑ j ∈ Finset.range k, (1 : ℝ) / ((a₀ + j + 1 : ℕ) : ℝ) ≤
          Real.log (((a₀ + k : ℕ) : ℝ) / (a₀ : ℝ)) := by
      intro k
      induction k with
      | zero =>
        have ha₀_pos : (0 : ℝ) < (a₀ : ℝ) := by exact_mod_cast (by omega : 0 < a₀)
        simp [div_self ha₀_pos.ne', Real.log_one]
      | succ k ih =>
        rw [Finset.sum_range_succ]
        linarith [hlog_step k]
    calc ∑ j ∈ Finset.range (M - a₀),
            F (a₀ + j) * ((1 : ℝ) / ((a₀ + j : ℕ) : ℝ) - 1 / ((a₀ + j + 1 : ℕ) : ℝ))
        ≤ ∑ j ∈ Finset.range (M - a₀), δ * ((1 : ℝ) / ((a₀ + j + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_lt : j < M - a₀ := Finset.mem_range.mp hj
          have hpos1 : (0 : ℝ) < ((a₀ + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a₀ + j)
          have hpos2 : (0 : ℝ) < ((a₀ + j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a₀ + j + 1)
          have hdiff : (1 : ℝ) / ((a₀ + j : ℕ) : ℝ) - 1 / ((a₀ + j + 1 : ℕ) : ℝ) =
              1 / (((a₀ + j : ℕ) : ℝ) * ((a₀ + j + 1 : ℕ) : ℝ)) := by
            have hsucc : ((a₀ + j + 1 : ℕ) : ℝ) = ((a₀ + j : ℕ) : ℝ) + 1 := by push_cast; ring
            field_simp [hpos1.ne', hpos2.ne']; linarith
          rw [hdiff]
          have hF_le := hpref (a₀ + j) (by omega) (by omega)
          calc F (a₀ + j) * (1 / (((a₀ + j : ℕ) : ℝ) * ((a₀ + j + 1 : ℕ) : ℝ)))
              ≤ (δ * ((a₀ + j : ℕ) : ℝ)) * (1 / (((a₀ + j : ℕ) : ℝ) * ((a₀ + j + 1 : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_right hF_le (by positivity)
            _ = δ * (1 / ((a₀ + j + 1 : ℕ) : ℝ)) := by field_simp [hpos1.ne', hpos2.ne']
      _ = δ * ∑ j ∈ Finset.range (M - a₀), (1 : ℝ) / ((a₀ + j + 1 : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ δ * Real.log (((a₀ + (M - a₀) : ℕ) : ℝ) / (a₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left (htele (M - a₀)) hδ
  have hMcast : ((a₀ + (M - a₀) : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast hrewM.symm
  rw [hMcast] at hterm1 hterm3 ⊢
  linarith

/-- Block summation of `(4 / N') * H_stopped` over `(Icc a₀ (3*Y)).filter (Odd ∧ B)` using
`theorem_stopped_density_quantitative_weakL2` + `psi_le_linear_sqrt_w258` + Cauchy–Schwarz + Abel summation! -/
private lemma block_stopped_sum_le_w258 {C_stop L δ : ℝ} (hC : 0 < C_stop) (_hL : 1 < L)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstop : ∀ (N : ℕ), 1 ≤ N → ∀ (E : Finset (ZMod (3 ^ N))), E.Nonempty →
      let d : ℝ := (E.card : ℝ) / (3 : ℝ) ^ N
      ((3 : ℝ) ^ N)⁻¹ * ∑ y ∈ E, Syracuse3Adic.H_stopped L N y ≤
        C_stop * d ^ (1 / 2 : ℝ) * (Real.log (20 / d)) ^ (3 / 2 : ℝ))
    {n_max a₀ M : ℕ} (hn_max : 1 ≤ n_max) (ha₀ : 1 ≤ a₀)
    (hQ_le : 3 ^ n_max ≤ a₀) (hM : a₀ ≤ M)
    (B : ℕ → Prop)
    (hpref : ∀ m : ℕ, a₀ ≤ m → m ≤ M →
      (((Finset.Icc 1 m).filter (fun n => Odd n ∧ B n)).card : ℝ) ≤ δ * (m : ℝ)) :
    (∑ N' ∈ (Finset.Icc a₀ M).filter (fun m => Odd m ∧ B m),
      (4 / (N' : ℝ)) * Syracuse3Adic.H_stopped L n_max (N' : ZMod (3 ^ n_max))) ≤
      184 * C_stop * (1 + Real.log ((M : ℝ) / (a₀ : ℝ))) *
        δ ^ (1 / 2 : ℝ) * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) := by
  set Q : ℕ := 3 ^ n_max
  have hQ_pos_nat : 0 < Q := Nat.pow_pos (by decide)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos_nat
  have ha₀_pos : (0 : ℝ) < (a₀ : ℝ) := by exact_mod_cast (by omega : 0 < a₀)
  have hlog20_ge1 : (1 : ℝ) ≤ Real.log (20 / δ) := by
    have h20 : Real.exp 1 ≤ 20 / δ := by
      have he : Real.exp 1 < 20 := by linarith [Real.exp_one_lt_d9]
      have h1 : (20 : ℝ) ≤ 20 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h20
    rwa [Real.log_exp] at this
  set K_blk : ℕ := (M - a₀) / Q
  let blk (k : ℕ) : Finset ℕ := Finset.Ico (a₀ + k * Q) (a₀ + (k + 1) * Q)
  let Ek (k : ℕ) : Finset ℕ := ((blk k) ∩ Finset.Icc a₀ M).filter (fun m => Odd m ∧ B m)
  let w (k : ℕ) : ℝ := (Q : ℝ) / ((a₀ + k * Q : ℕ) : ℝ)
  let xk (k : ℕ) : ℝ := ((Ek k).card : ℝ) / (Q : ℝ)
  have hw_nn : ∀ k, 0 ≤ w k := fun k => by dsimp only [w]; positivity
  have hxk_nn : ∀ k, 0 ≤ xk k := fun k => by dsimp only [xk]; positivity
  -- Covering `(Icc a₀ M).filter (Odd ∧ B)` by disjoint `Ek k`
  have hcov : (Finset.Icc a₀ M).filter (fun m => Odd m ∧ B m) ⊆
      (Finset.range (K_blk + 1)).biUnion Ek := by
    intro N' hN'
    simp only [Finset.mem_filter, Finset.mem_Icc] at hN'
    rw [Finset.mem_biUnion]
    refine ⟨(N' - a₀) / Q, Finset.mem_range.mpr ?_, ?_⟩
    · have : (N' - a₀) / Q ≤ (M - a₀) / Q := Nat.div_le_div_right (by omega)
      omega
    · simp only [Ek, blk, Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico, Finset.mem_Icc]
      refine ⟨⟨⟨?_, ?_⟩, hN'.1⟩, hN'.2⟩
      · have := Nat.div_mul_le_self (N' - a₀) Q; omega
      · have hmod : (N' - a₀) % Q < Q := Nat.mod_lt _ hQ_pos_nat
        have hdiv := Nat.mod_add_div (N' - a₀) Q
        have hsub_add := Nat.sub_add_cancel hN'.1.1
        nlinarith
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (K_blk + 1)) : Set ℕ) Ek := by
    intro k₁ _ k₂ _ hne
    show Disjoint (Ek k₁) (Ek k₂)
    rw [Finset.disjoint_left]
    intro N' h1 h2
    simp only [Ek, blk, Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k₁ + 1) * Q ≤ k₂ * Q := Nat.mul_le_mul_right Q (by omega); omega
    · have : (k₂ + 1) * Q ≤ k₁ * Q := Nat.mul_le_mul_right Q (by omega); omega
  -- Bound each block `k` via `hstop` and `psi_le_linear_sqrt_w258`
  have hblk_bound : ∀ k : ℕ,
      (∑ N' ∈ Ek k, (4 / (N' : ℝ)) * Syracuse3Adic.H_stopped L n_max (N' : ZMod (3 ^ n_max))) ≤
        4 * C_stop * (40 * δ ^ (1 / 2 : ℝ) * w k +
          3 * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) * (w k * (xk k) ^ (1 / 2 : ℝ))) := by
    intro k
    have hstart_pos : (0 : ℝ) < ((a₀ + k * Q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a₀ + k * Q)
    have h1 : (∑ N' ∈ Ek k, (4 / (N' : ℝ)) * Syracuse3Adic.H_stopped L n_max (N' : ZMod (3 ^ n_max))) ≤
        (4 / ((a₀ + k * Q : ℕ) : ℝ)) * ∑ N' ∈ Ek k, Syracuse3Adic.H_stopped L n_max (N' : ZMod (3 ^ n_max)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun N' hN' => ?_
      have hge : a₀ + k * Q ≤ N' := (Finset.mem_Ico.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hN').1).1).1
      have hdiv : 4 / (N' : ℝ) ≤ 4 / ((a₀ + k * Q : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hstart_pos (by exact_mod_cast hge)
      exact mul_le_mul_of_nonneg_right hdiv (Syracuse3Adic.H_stopped_nonneg L n_max _)
    by_cases hemp : (Ek k).Nonempty
    · have hinj : Set.InjOn (fun N' : ℕ => (N' : ZMod (3 ^ n_max))) (Ek k : Set ℕ) := by
        intro N₁ h1 N₂ h2 heq
        have h1' := Finset.mem_Ico.mp (Finset.mem_inter.mp (Finset.mem_filter.mp h1).1).1
        have h2' := Finset.mem_Ico.mp (Finset.mem_inter.mp (Finset.mem_filter.mp h2).1).1
        have hmod : N₁ % Q = N₂ % Q := by
          have := congrArg ZMod.val heq
          rwa [ZMod.val_natCast, ZMod.val_natCast] at this
        have hsub : (N₁ - (a₀ + k * Q)) % Q = (N₂ - (a₀ + k * Q)) % Q := by
          have hadd : (N₁ - (a₀ + k * Q)) + (a₀ + k * Q) ≡ (N₂ - (a₀ + k * Q)) + (a₀ + k * Q) [MOD Q] := by
            rwa [Nat.sub_add_cancel h1'.1, Nat.sub_add_cancel h2'.1]
          exact Nat.ModEq.add_right_cancel' (a₀ + k * Q) hadd
        have h1s := Nat.sub_add_cancel h1'.1
        have h2s := Nat.sub_add_cancel h2'.1
        rw [Nat.mod_eq_of_lt (by nlinarith), Nat.mod_eq_of_lt (by nlinarith)] at hsub
        omega
      let Eimg : Finset (ZMod (3 ^ n_max)) := (Ek k).image (fun N' : ℕ => (N' : ZMod (3 ^ n_max)))
      have hEimg_ne : Eimg.Nonempty := hemp.image _
      have hEimg_card : Eimg.card = (Ek k).card := Finset.card_image_of_injOn hinj
      have hsum_img : ∑ N' ∈ Ek k, Syracuse3Adic.H_stopped L n_max (N' : ZMod (3 ^ n_max)) =
          ∑ y ∈ Eimg, Syracuse3Adic.H_stopped L n_max y :=
        (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
      have hst := hstop n_max hn_max Eimg hEimg_ne
      dsimp only at hst
      rw [hEimg_card] at hst
      have hxk_eq : ((Ek k).card : ℝ) / (3 : ℝ) ^ n_max = xk k := by
        dsimp only [xk, Q]; push_cast; rfl
      rw [hxk_eq] at hst
      have hxk_pos : 0 < xk k := div_pos (Nat.cast_pos.mpr hemp.card_pos) hQ_pos
      have hxk_le1 : xk k ≤ 1 := by
        dsimp only [xk]
        rw [div_le_one hQ_pos]
        have hle : (Ek k).card ≤ (blk k).card := Finset.card_le_card (Finset.filter_subset _ _ |>.trans Finset.inter_subset_left)
        have hblk_card : (blk k).card = Q := by
          dsimp only [blk]; rw [Nat.card_Ico, add_mul, one_mul]; omega
        exact_mod_cast (hle.trans_eq hblk_card)
      have hpsi := psi_le_linear_sqrt_w258 hxk_pos hxk_le1 hδ0 hδ1
      have hsum_le : ∑ N' ∈ Ek k, Syracuse3Adic.H_stopped L n_max (N' : ZMod (3 ^ n_max)) ≤
          (Q : ℝ) * (C_stop * (40 * δ ^ (1 / 2 : ℝ) + 3 * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) * (xk k) ^ (1 / 2 : ℝ))) := by
        rw [hsum_img]
        have hQ3 : (Q : ℝ) = (3 : ℝ) ^ n_max := by dsimp only [Q]; push_cast; rfl
        rw [hQ3]
        have hmul := mul_le_mul_of_nonneg_left hst (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ n_max)
        rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
        have hmul2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpsi hC.le) (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ n_max)
        linarith
      calc ∑ N' ∈ Ek k, (4 / (N' : ℝ)) * Syracuse3Adic.H_stopped L n_max (N' : ZMod (3 ^ n_max))
          ≤ (4 / ((a₀ + k * Q : ℕ) : ℝ)) *
              ((Q : ℝ) * (C_stop * (40 * δ ^ (1 / 2 : ℝ) +
                3 * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) * (xk k) ^ (1 / 2 : ℝ)))) :=
            h1.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
        _ = 4 * C_stop * (40 * δ ^ (1 / 2 : ℝ) * w k +
              3 * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) * (w k * (xk k) ^ (1 / 2 : ℝ))) := by
            dsimp only [w]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty]
      exact mul_nonneg (by positivity)
        (add_nonneg (mul_nonneg (by positivity) (hw_nn k))
          (mul_nonneg (by positivity) (mul_nonneg (hw_nn k) (Real.rpow_nonneg (hxk_nn k) _))))
  -- Harmonic weight sum `∑ w k ≤ 1 + log(M / a₀)`
  have hw_sum : ∑ k ∈ Finset.range (K_blk + 1), w k ≤ 1 + Real.log ((M : ℝ) / (a₀ : ℝ)) := by
    have htele : ∀ m : ℕ,
        ∑ k ∈ Finset.range (m + 1), w k ≤
          (Q : ℝ) / (a₀ : ℝ) + Real.log (((a₀ + m * Q : ℕ) : ℝ) / (a₀ : ℝ)) := by
      intro m
      induction m with
      | zero =>
        simp [w, div_self ha₀_pos.ne', Real.log_one]
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hx1 : (0 : ℝ) < ((a₀ + m * Q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a₀ + m * Q)
        have hx2 : (0 : ℝ) < ((a₀ + (m + 1) * Q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a₀ + (m + 1) * Q)
        have hstep : w (m + 1) ≤
            Real.log (((a₀ + (m + 1) * Q : ℕ) : ℝ) / (a₀ : ℝ)) -
            Real.log (((a₀ + m * Q : ℕ) : ℝ) / (a₀ : ℝ)) := by
          rw [← Real.log_div (div_pos hx2 ha₀_pos).ne' (div_pos hx1 ha₀_pos).ne']
          have hrat : (((a₀ + (m + 1) * Q : ℕ) : ℝ) / (a₀ : ℝ)) / (((a₀ + m * Q : ℕ) : ℝ) / (a₀ : ℝ)) =
              ((a₀ + (m + 1) * Q : ℕ) : ℝ) / ((a₀ + m * Q : ℕ) : ℝ) := by
            field_simp [ha₀_pos.ne']
          rw [hrat]
          have h := one_sub_inv_le_log_w258 (y := ((a₀ + (m + 1) * Q : ℕ) : ℝ) / ((a₀ + m * Q : ℕ) : ℝ)) (by positivity)
          have hsub : 1 - (((a₀ + (m + 1) * Q : ℕ) : ℝ) / ((a₀ + m * Q : ℕ) : ℝ))⁻¹ = w (m + 1) := by
            dsimp only [w]; rw [inv_div]
            have hadd : ((a₀ + (m + 1) * Q : ℕ) : ℝ) = ((a₀ + m * Q : ℕ) : ℝ) + (Q : ℝ) := by
              push_cast; ring
            field_simp [hx2.ne']; linarith
          linarith
        linarith
    have hQa_le1 : (Q : ℝ) / (a₀ : ℝ) ≤ 1 := (div_le_one ha₀_pos).mpr (by exact_mod_cast hQ_le)
    have hK_le : a₀ + K_blk * Q ≤ M := by
      dsimp only [K_blk]; have := Nat.div_mul_le_self (M - a₀) Q; omega
    have hlog_le : Real.log (((a₀ + K_blk * Q : ℕ) : ℝ) / (a₀ : ℝ)) ≤ Real.log ((M : ℝ) / (a₀ : ℝ)) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hK_le) ha₀_pos.le)
    linarith [htele K_blk]
  -- Weighted density sum `∑ w k * xk k ≤ 2 * δ * (1 + log(M / a₀))`
  have hwx_sum : ∑ k ∈ Finset.range (K_blk + 1), w k * xk k ≤
      2 * δ * (1 + Real.log ((M : ℝ) / (a₀ : ℝ))) := by
    have heach_k : ∀ k ∈ Finset.range (K_blk + 1),
        w k * xk k ≤ 2 * ∑ N' ∈ Ek k, (1 : ℝ) / (N' : ℝ) := by
      intro k _
      have hstart_pos : (0 : ℝ) < ((a₀ + k * Q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a₀ + k * Q)
      have hwx_eq : w k * xk k = ((Ek k).card : ℝ) / ((a₀ + k * Q : ℕ) : ℝ) := by
        dsimp only [w, xk]; field_simp [hQ_pos.ne', hstart_pos.ne']
      rw [hwx_eq, Finset.mul_sum]
      calc ((Ek k).card : ℝ) / ((a₀ + k * Q : ℕ) : ℝ)
          = ∑ _N' ∈ Ek k, (1 : ℝ) / ((a₀ + k * Q : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ N' ∈ Ek k, 2 * ((1 : ℝ) / (N' : ℝ)) := by
            refine Finset.sum_le_sum fun N' hN' => ?_
            have hlt : N' < a₀ + (k + 1) * Q :=
              (Finset.mem_Ico.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hN').1).1).2
            have hN'pos : (0 : ℝ) < (N' : ℝ) := by
              have hge := (Finset.mem_Ico.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hN').1).1).1
              exact_mod_cast (by omega : 0 < N')
            have h2le : (N' : ℝ) ≤ 2 * ((a₀ + k * Q : ℕ) : ℝ) := by
              have hnat : N' ≤ 2 * (a₀ + k * Q) := by nlinarith
              exact_mod_cast hnat
            rw [div_le_iff₀ hstart_pos]
            have : (1 : ℝ) ≤ 2 * ((1 : ℝ) / (N' : ℝ)) * ((a₀ + k * Q : ℕ) : ℝ) := by
              field_simp [hN'pos.ne']; linarith
            linarith
    have hdisj_sum : ∑ k ∈ Finset.range (K_blk + 1), ∑ N' ∈ Ek k, (1 : ℝ) / (N' : ℝ) =
        ∑ N' ∈ (Finset.range (K_blk + 1)).biUnion Ek, (1 : ℝ) / (N' : ℝ) :=
      (Finset.sum_biUnion hdisj).symm
    have hsub_back : (Finset.range (K_blk + 1)).biUnion Ek ⊆
        (Finset.Icc a₀ M).filter (fun m => Odd m ∧ B m) := by
      intro N' hN'
      obtain ⟨k, _, hNk⟩ := Finset.mem_biUnion.mp hN'
      simp only [Ek, Finset.mem_filter, Finset.mem_inter] at hNk
      exact Finset.mem_filter.mpr ⟨hNk.1.2, hNk.2⟩
    have hbiUnion_le : ∑ N' ∈ (Finset.range (K_blk + 1)).biUnion Ek, (1 : ℝ) / (N' : ℝ) ≤
        ∑ N' ∈ (Finset.Icc a₀ M).filter (fun m => Odd m ∧ B m), (1 : ℝ) / (N' : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_back (fun _ _ _ => by positivity)
    have habel := abel_harmonic_sum_le_w258 (fun n => Odd n ∧ B n) ha₀ hM hδ0.le
      (fun m hm1 hm2 => by convert hpref m hm1 hm2)
    calc ∑ k ∈ Finset.range (K_blk + 1), w k * xk k
        ≤ ∑ k ∈ Finset.range (K_blk + 1), 2 * ∑ N' ∈ Ek k, (1 : ℝ) / (N' : ℝ) :=
          Finset.sum_le_sum heach_k
      _ = 2 * ∑ k ∈ Finset.range (K_blk + 1), ∑ N' ∈ Ek k, (1 : ℝ) / (N' : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (δ * (1 + Real.log ((M : ℝ) / (a₀ : ℝ)))) := by
          rw [hdisj_sum]
          have hchain : ∑ N' ∈ (Finset.range (K_blk + 1)).biUnion Ek, (1 : ℝ) / (N' : ℝ) ≤
              δ * (1 + Real.log ((M : ℝ) / (a₀ : ℝ))) :=
            hbiUnion_le.trans (by convert habel)
          linarith
      _ = 2 * δ * (1 + Real.log ((M : ℝ) / (a₀ : ℝ))) := by ring
  -- Cauchy–Schwarz on `∑ w k * (xk k)^{1/2}`
  have hCS : ∑ k ∈ Finset.range (K_blk + 1), w k * (xk k) ^ (1 / 2 : ℝ) ≤
      2 * δ ^ (1 / 2 : ℝ) * (1 + Real.log ((M : ℝ) / (a₀ : ℝ))) := by
    have hS1_nn : 0 ≤ ∑ k ∈ Finset.range (K_blk + 1), w k := Finset.sum_nonneg fun k _ => hw_nn k
    have hS2_nn : 0 ≤ ∑ k ∈ Finset.range (K_blk + 1), w k * xk k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hw_nn k) (hxk_nn k)
    have hsq : (∑ k ∈ Finset.range (K_blk + 1), w k * (xk k) ^ (1 / 2 : ℝ)) ^ 2 ≤
        (∑ k ∈ Finset.range (K_blk + 1), w k) * (∑ k ∈ Finset.range (K_blk + 1), w k * xk k) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (K_blk + 1))
        (fun k => Real.sqrt (w k)) (fun k => Real.sqrt (w k * xk k))
      have hL : ∀ k, Real.sqrt (w k) * Real.sqrt (w k * xk k) = w k * (xk k) ^ (1 / 2 : ℝ) := fun k => by
        rw [Real.sqrt_mul (hw_nn k), ← mul_assoc, Real.mul_self_sqrt (hw_nn k), Real.sqrt_eq_rpow]
      have hR1 : ∀ k, (Real.sqrt (w k)) ^ 2 = w k := fun k => Real.sq_sqrt (hw_nn k)
      have hR2 : ∀ k, (Real.sqrt (w k * xk k)) ^ 2 = w k * xk k := fun k =>
        Real.sq_sqrt (mul_nonneg (hw_nn k) (hxk_nn k))
      simp_rw [hL, hR1, hR2] at h
      exact h
    have hlog_nn : 0 ≤ 1 + Real.log ((M : ℝ) / (a₀ : ℝ)) := by
      have : 0 ≤ Real.log ((M : ℝ) / (a₀ : ℝ)) :=
        Real.log_nonneg ((one_le_div ha₀_pos).mpr (by exact_mod_cast hM))
      linarith
    have hsq2 : (∑ k ∈ Finset.range (K_blk + 1), w k * (xk k) ^ (1 / 2 : ℝ)) ^ 2 ≤
        (2 * δ ^ (1 / 2 : ℝ) * (1 + Real.log ((M : ℝ) / (a₀ : ℝ)))) ^ 2 := by
      calc (∑ k ∈ Finset.range (K_blk + 1), w k * (xk k) ^ (1 / 2 : ℝ)) ^ 2
          ≤ (1 + Real.log ((M : ℝ) / (a₀ : ℝ))) * (2 * δ * (1 + Real.log ((M : ℝ) / (a₀ : ℝ)))) :=
            hsq.trans (mul_le_mul hw_sum hwx_sum hS2_nn hlog_nn)
        _ ≤ 4 * δ * (1 + Real.log ((M : ℝ) / (a₀ : ℝ))) ^ 2 := by
            have : 0 ≤ δ * (1 + Real.log ((M : ℝ) / (a₀ : ℝ))) ^ 2 := by positivity
            nlinarith
        _ = (2 * δ ^ (1 / 2 : ℝ) * (1 + Real.log ((M : ℝ) / (a₀ : ℝ)))) ^ 2 := by
            have hδsq : (δ ^ (1 / 2 : ℝ)) ^ 2 = δ := by
              rw [← Real.rpow_natCast (δ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hδ0.le]
              norm_num
            ring_nf; rw [hδsq]; ring
    nlinarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range (K_blk + 1)) =>
      mul_nonneg (hw_nn k) (Real.rpow_nonneg (hxk_nn k) (1 / 2 : ℝ)),
      show (0 : ℝ) ≤ 2 * δ ^ (1 / 2 : ℝ) * (1 + Real.log ((M : ℝ) / (a₀ : ℝ))) by positivity]
  -- Assemble!
  have htot : (∑ N' ∈ (Finset.Icc a₀ M).filter (fun m => Odd m ∧ B m),
      (4 / (N' : ℝ)) * Syracuse3Adic.H_stopped L n_max (N' : ZMod (3 ^ n_max))) ≤
      ∑ k ∈ Finset.range (K_blk + 1),
        ∑ N' ∈ Ek k, (4 / (N' : ℝ)) * Syracuse3Adic.H_stopped L n_max (N' : ZMod (3 ^ n_max)) := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ =>
      mul_nonneg (by positivity) (Syracuse3Adic.H_stopped_nonneg L n_max _))
  have hlog32_ge1 : (1 : ℝ) ≤ (Real.log (20 / δ)) ^ (3 / 2 : ℝ) := by
    calc (1 : ℝ) = (1 : ℝ) ^ (3 / 2 : ℝ) := (Real.one_rpow _).symm
      _ ≤ (Real.log (20 / δ)) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hlog20_ge1 (by norm_num)
  have hlog_nn : 0 ≤ 1 + Real.log ((M : ℝ) / (a₀ : ℝ)) := by
    have : 0 ≤ Real.log ((M : ℝ) / (a₀ : ℝ)) :=
      Real.log_nonneg ((one_le_div ha₀_pos).mpr (by exact_mod_cast hM))
    linarith
  calc ∑ N' ∈ (Finset.Icc a₀ M).filter (fun m => Odd m ∧ B m),
          (4 / (N' : ℝ)) * Syracuse3Adic.H_stopped L n_max (N' : ZMod (3 ^ n_max))
      ≤ ∑ k ∈ Finset.range (K_blk + 1),
          4 * C_stop * (40 * δ ^ (1 / 2 : ℝ) * w k +
            3 * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) * (w k * (xk k) ^ (1 / 2 : ℝ))) :=
        htot.trans (Finset.sum_le_sum fun k _ => hblk_bound k)
    _ = 4 * C_stop * (40 * δ ^ (1 / 2 : ℝ) * (∑ k ∈ Finset.range (K_blk + 1), w k) +
          3 * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) * (∑ k ∈ Finset.range (K_blk + 1), w k * (xk k) ^ (1 / 2 : ℝ))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 4 * C_stop * (40 * δ ^ (1 / 2 : ℝ) * (1 + Real.log ((M : ℝ) / (a₀ : ℝ))) +
          3 * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) * (2 * δ ^ (1 / 2 : ℝ) * (1 + Real.log ((M : ℝ) / (a₀ : ℝ))))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact mul_le_mul_of_nonneg_left hw_sum (by positivity)
        · exact mul_le_mul_of_nonneg_left hCS (by positivity)
    _ ≤ 4 * C_stop * (40 * δ ^ (1 / 2 : ℝ) * (1 + Real.log ((M : ℝ) / (a₀ : ℝ))) * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) +
          6 * δ ^ (1 / 2 : ℝ) * (1 + Real.log ((M : ℝ) / (a₀ : ℝ))) * (Real.log (20 / δ)) ^ (3 / 2 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : 40 * δ ^ (1 / 2 : ℝ) * (1 + Real.log ((M : ℝ) / (a₀ : ℝ))) ≤
            40 * δ ^ (1 / 2 : ℝ) * (1 + Real.log ((M : ℝ) / (a₀ : ℝ))) * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) := by
          have hnn : 0 ≤ 40 * δ ^ (1 / 2 : ℝ) * (1 + Real.log ((M : ℝ) / (a₀ : ℝ))) := by positivity
          nlinarith
        linarith
    _ = 184 * C_stop * (1 + Real.log ((M : ℝ) / (a₀ : ℝ))) *
          δ ^ (1 / 2 : ℝ) * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) := by ring

/-- One-epoch transfer inequality for any `θ ∈ (theta0, 1)` under `theorem_stopped_density_quantitative_weakL2`. -/
private lemma one_epoch_transfer_w258 {E_sup θ : ℝ} (hE_nn : 0 ≤ E_sup)
    (hE_sup : ∀ k : ℕ, 1 ≤ k → pairExcess 3 2 k ≤ E_sup)
    (hθ_lo : theta0 < θ) (hθ_hi : θ < 1) :
    ∃ c₀ C₁ C₂ W_min : ℝ, 0 < c₀ ∧ 1 ≤ C₁ ∧ 1 ≤ C₂ ∧ 2 ≤ W_min ∧
      (∀ W : ℕ, W_min ≤ (W : ℝ) →
        ∀ B : ℕ → Prop, Syracuse3Adic.DownwardForwardInvariant B →
          -- Base case: `B` empty on `[1, 3 * ⌊W^θ⌋₊]`
          ((∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 3 * (W : ℝ) ^ θ → ¬ (Odd m ∧ B m)) →
            (((Finset.Ico W (2 * W)).filter (fun N => Odd N ∧ B N)).card : ℝ) / (W : ℝ) ≤
              C₁ * (W : ℝ) ^ (-c₀)) ∧
          -- Transfer case: prefix density `≤ δ` on `[1, 3 * ⌊W^θ⌋₊]`
          (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
            (∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 3 * (W : ℝ) ^ θ →
              (((Finset.Icc 1 m).filter (fun n => Odd n ∧ B n)).card : ℝ) ≤ δ * (m : ℝ)) →
            (((Finset.Ico W (2 * W)).filter (fun N => Odd N ∧ B N)).card : ℝ) / (W : ℝ) ≤
              C₁ * (W : ℝ) ^ (-c₀) +
                C₂ * (4 + Real.log (W : ℝ)) * δ ^ (1 / 2 : ℝ) * (Real.log (20 / δ)) ^ (3 / 2 : ℝ))) := by
  obtain ⟨C_stop, hC_stop_pos, hC_stop⟩ := theorem_stopped_density_quantitative_weakL2 hE_nn hE_sup
  set δ₁ : ℝ := (θ - theta0) / 4
  have hth_gt : (1 / 2 : ℝ) < theta0 := by linarith [theta0_bounds_w258.1]
  have hδ₁_pos : 0 < δ₁ := by dsimp only [δ₁]; linarith
  have hθ2_pos : (1 / 2 : ℝ) < θ - 2 * δ₁ := by dsimp only [δ₁]; linarith
  have hθ2_lt1 : θ - 2 * δ₁ < 1 := by linarith
  have hθ_pos : 0 < θ := by linarith
  have h1mθ_pos : 0 < 1 - θ := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by
    have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) this
    rwa [Real.log_exp] at this
  obtain ⟨t, ht0, ht1, hrate_neg⟩ := exists_tilt_rate_neg_w258 hθ_lo hθ_hi
  set c₁ : ℝ := -((1 - 2 * δ₁) * t - ((θ - 2 * δ₁) / Real.log 3) * Real.log ((2 : ℝ) ^ (t + 1) - 1))
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁, δ₁]; linarith
  set c₀ : ℝ := min c₁ (δ₁ / 2)
  have hc₀_pos : 0 < c₀ := lt_min hc₁_pos (by linarith)
  have h2t1_gt1 : (1 : ℝ) < (2 : ℝ) ^ (t + 1) := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : (0 : ℝ) < t + 1)
    rwa [Real.rpow_zero] at this
  set r_t : ℝ := (3 : ℝ) ^ t / ((2 : ℝ) ^ (t + 1) - 1)
  have hrt_pos : 0 < r_t := div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by linarith)
  have hrt_lt1 : r_t < 1 := by
    -- Since `(1 - 2 δ₁) * t > 0` and `(1 - 2 δ₁)*t - ((θ - 2 δ₁)/log 3) * log(2^{t+1}-1) < 0`,
    -- `log r_t = t * log 3 - log(2^{t+1}-1) < t * log 3 * (1 - (1 - 2 δ₁)/(θ - 2 δ₁)) < 0`
    have hlog_rt : Real.log r_t < 0 := by
      dsimp only [r_t]
      rw [Real.log_div (Real.rpow_pos_of_pos (by norm_num) _).ne' (by linarith),
          Real.log_rpow (by norm_num)]
      have h1 : ((θ - 2 * δ₁) / Real.log 3) * Real.log ((2 : ℝ) ^ (t + 1) - 1) > (1 - 2 * δ₁) * t := by linarith
      have h2 : (1 - 2 * δ₁) * t > (θ - 2 * δ₁) * t := by nlinarith
      have h3 : ((θ - 2 * δ₁) / Real.log 3) * (t * Real.log 3) = (θ - 2 * δ₁) * t := by
        field_simp [hlog3.ne']
      have h4 : ((θ - 2 * δ₁) / Real.log 3) * (Real.log ((2 : ℝ) ^ (t + 1) - 1) - t * Real.log 3) > 0 := by
        linarith
      have hcoef : 0 < (θ - 2 * δ₁) / Real.log 3 := by positivity
      nlinarith
    by_contra hge; push Not at hge
    have := Real.log_nonneg hge; linarith
  -- Choose `W_min` large enough for all asymptotic parameter inequalities
  set W_min : ℝ := max 100
    (max ((4 : ℝ) ^ (1 / (1 - θ)))
      (max ((16 : ℝ) ^ (1 / δ₁))
        (max (Real.exp (2 * Real.log 3 / (θ - 2 * δ₁)))
          (Real.exp (2 * Real.log 2 / δ₁)))))
  have hWmin_ge2 : 2 ≤ W_min := by
    have : (100 : ℝ) ≤ W_min := le_max_left _ _
    linarith
  set C₁ : ℝ := max 1 ((2 : ℝ) ^ t * r_t⁻¹ + 1 + 2 + 16 / δ₁)
  set C₂ : ℝ := max 1 (184 * C_stop)
  refine ⟨c₀, C₁, C₂, W_min, hc₀_pos, le_max_left _ _, le_max_left _ _, hWmin_ge2, ?_⟩
  intro W hW B hB
  have hW_ge100 : (100 : ℝ) ≤ (W : ℝ) := (le_max_left _ _).trans hW
  have hW_pos : (0 : ℝ) < (W : ℝ) := by linarith
  have hW_ge1 : 1 ≤ W := by
    have : (1 : ℝ) ≤ (W : ℝ) := by linarith
    exact_mod_cast this
  have hlogW_pos : 0 < Real.log (W : ℝ) := Real.log_pos (by linarith)
  -- Check power inequalities from `W ≥ W_min`
  have hW_1mθ : (4 : ℝ) ≤ (W : ℝ) ^ (1 - θ) := by
    have h1 : (4 : ℝ) ^ (1 / (1 - θ)) ≤ (W : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hW
    have h2 := Real.rpow_le_rpow (by positivity) h1 h1mθ_pos.le
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel h1mθ_pos.ne', Real.rpow_one] at h2
    exact h2
  have hW_δ₁ : (16 : ℝ) ≤ (W : ℝ) ^ δ₁ := by
    have h1 : (16 : ℝ) ^ (1 / δ₁) ≤ (W : ℝ) :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hW
    have h2 := Real.rpow_le_rpow (by positivity) h1 hδ₁_pos.le
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ₁_pos.ne', Real.rpow_one] at h2
    exact h2
  have hW_nmax_ge : (2 : ℝ) ≤ ((θ - 2 * δ₁) / Real.log 3) * Real.log (W : ℝ) := by
    have h1 : Real.exp (2 * Real.log 3 / (θ - 2 * δ₁)) ≤ (W : ℝ) :=
      ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hW
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    have hcoef : 0 < (θ - 2 * δ₁) / Real.log 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_left h2 hcoef.le
    have hsimp : ((θ - 2 * δ₁) / Real.log 3) * (2 * Real.log 3 / (θ - 2 * δ₁)) = 2 := by
      field_simp [hlog3.ne', (by linarith : θ - 2 * δ₁ ≠ 0)]
    linarith
  have hW_K_ge : (2 : ℝ) ≤ (δ₁ / Real.log 2) * Real.log (W : ℝ) := by
    have h1 : Real.exp (2 * Real.log 2 / δ₁) ≤ (W : ℝ) :=
      ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hW
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    have hcoef : 0 < δ₁ / Real.log 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left h2 hcoef.le
    have hsimp : (δ₁ / Real.log 2) * (2 * Real.log 2 / δ₁) = 2 := by
      field_simp [hlog2.ne', hδ₁_pos.ne']
    linarith
  clear hW hWmin_ge2
  -- Parameters `Y, L, n_max, A_max, K, a₀`
  set Y : ℕ := ⌊(W : ℝ) ^ θ⌋₊
  set L : ℝ := (W : ℝ) / (Y : ℝ)
  set n_max : ℕ := ⌊((θ - 2 * δ₁) / Real.log 3) * Real.log (W : ℝ)⌋₊
  set A_max : ℕ := ⌊((1 - δ₁) / Real.log 2) * Real.log (W : ℝ)⌋₊
  set K : ℕ := ⌊(δ₁ / Real.log 2) * Real.log (W : ℝ)⌋₊
  set a₀ : ℕ := ⌊(2 : ℝ)⁻¹ ^ K * (Y : ℝ)⌋₊
  -- Basic parameter inequalities
  have hWθ_ge4 : (4 : ℝ) ≤ (W : ℝ) ^ θ := by
    calc (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (W : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
      _ ≤ (W : ℝ) ^ θ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hY_le : (Y : ℝ) ≤ (W : ℝ) ^ θ := Nat.floor_le (by positivity)
  have hY_gt : (W : ℝ) ^ θ - 1 < (Y : ℝ) := Nat.sub_one_lt_floor _
  have hY_ge_half : (W : ℝ) ^ θ / 2 ≤ (Y : ℝ) := by linarith
  have hY_ge1 : 1 ≤ Y := by
    have : (1 : ℝ) ≤ (Y : ℝ) := by linarith
    exact_mod_cast this
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have h3Y_lt_W : 3 * Y < W := by
    have hmul : 3 * (W : ℝ) ^ θ < (W : ℝ) := by
      have hsplit : (W : ℝ) ^ θ * (W : ℝ) ^ (1 - θ) = (W : ℝ) := by
        rw [← Real.rpow_add hW_pos, add_sub_cancel, Real.rpow_one]
      nlinarith
    have : (3 * Y : ℝ) < (W : ℝ) := by linarith
    exact_mod_cast this
  have hL_gt1 : 1 < L := by
    dsimp only [L]; rw [one_lt_div hY_pos]
    have : (Y : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : Y < W)
    exact this
  have hL_le : L ≤ 2 * (W : ℝ) ^ (1 - θ) := by
    dsimp only [L]
    rw [div_le_iff₀ hY_pos]
    have hsplit : (W : ℝ) ^ (1 - θ) * (W : ℝ) ^ θ = (W : ℝ) := by
      rw [← Real.rpow_add hW_pos, sub_add_cancel, Real.rpow_one]
    nlinarith
  have hn_max_ge1 : 1 ≤ n_max := by
    have : (1 : ℝ) ≤ (n_max : ℝ) := by linarith [Nat.sub_one_lt_floor (((θ - 2 * δ₁) / Real.log 3) * Real.log (W : ℝ))]
    exact_mod_cast this
  have h3n_le : (3 : ℝ) ^ n_max ≤ (W : ℝ) ^ (θ - 2 * δ₁) := by
    have h1 : (n_max : ℝ) ≤ ((θ - 2 * δ₁) / Real.log 3) * Real.log (W : ℝ) := Nat.floor_le (by positivity)
    have h2 : (n_max : ℝ) * Real.log 3 ≤ (θ - 2 * δ₁) * Real.log (W : ℝ) := by
      calc (n_max : ℝ) * Real.log 3
          ≤ (((θ - 2 * δ₁) / Real.log 3) * Real.log (W : ℝ)) * Real.log 3 :=
            mul_le_mul_of_nonneg_right h1 hlog3.le
        _ = (θ - 2 * δ₁) * Real.log (W : ℝ) := by field_simp [hlog3.ne']
    calc (3 : ℝ) ^ n_max = Real.exp ((n_max : ℝ) * Real.log 3) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
      _ ≤ Real.exp ((θ - 2 * δ₁) * Real.log (W : ℝ)) := Real.exp_le_exp.mpr h2
      _ = (W : ℝ) ^ (θ - 2 * δ₁) := by rw [Real.rpow_def_of_pos hW_pos, mul_comm]
  have h2A_le : (2 : ℝ) ^ A_max ≤ (W : ℝ) ^ (1 - δ₁) := by
    have h1 : (A_max : ℝ) ≤ ((1 - δ₁) / Real.log 2) * Real.log (W : ℝ) :=
      Nat.floor_le (mul_nonneg (div_nonneg (by linarith) hlog2.le) hlogW_pos.le)
    have h2 : (A_max : ℝ) * Real.log 2 ≤ (1 - δ₁) * Real.log (W : ℝ) := by
      calc (A_max : ℝ) * Real.log 2
          ≤ (((1 - δ₁) / Real.log 2) * Real.log (W : ℝ)) * Real.log 2 :=
            mul_le_mul_of_nonneg_right h1 hlog2.le
        _ = (1 - δ₁) * Real.log (W : ℝ) := by field_simp [hlog2.ne']
    calc (2 : ℝ) ^ A_max = Real.exp ((A_max : ℝ) * Real.log 2) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
      _ ≤ Real.exp ((1 - δ₁) * Real.log (W : ℝ)) := Real.exp_le_exp.mpr h2
      _ = (W : ℝ) ^ (1 - δ₁) := by rw [Real.rpow_def_of_pos hW_pos, mul_comm]
  have h2A1_ge : (W : ℝ) ^ (1 - δ₁) ≤ (2 : ℝ) ^ (A_max + 1) := by
    have h1 : ((1 - δ₁) / Real.log 2) * Real.log (W : ℝ) ≤ (A_max : ℝ) + 1 :=
      (Nat.lt_floor_add_one _).le
    have h2 : (1 - δ₁) * Real.log (W : ℝ) ≤ ((A_max + 1 : ℕ) : ℝ) * Real.log 2 := by
      push_cast
      calc (1 - δ₁) * Real.log (W : ℝ)
          = (((1 - δ₁) / Real.log 2) * Real.log (W : ℝ)) * Real.log 2 := by field_simp [hlog2.ne']
        _ ≤ ((A_max : ℝ) + 1) * Real.log 2 := mul_le_mul_of_nonneg_right h1 hlog2.le
    calc (W : ℝ) ^ (1 - δ₁) = Real.exp ((1 - δ₁) * Real.log (W : ℝ)) := by
          rw [Real.rpow_def_of_pos hW_pos, mul_comm]
      _ ≤ Real.exp (((A_max + 1 : ℕ) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h2
      _ = (2 : ℝ) ^ (A_max + 1) := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
  have h2K_le : (2 : ℝ) ^ K ≤ (W : ℝ) ^ δ₁ := by
    have h1 : (K : ℝ) ≤ (δ₁ / Real.log 2) * Real.log (W : ℝ) := Nat.floor_le (by positivity)
    have h2 : (K : ℝ) * Real.log 2 ≤ δ₁ * Real.log (W : ℝ) := by
      calc (K : ℝ) * Real.log 2
          ≤ ((δ₁ / Real.log 2) * Real.log (W : ℝ)) * Real.log 2 :=
            mul_le_mul_of_nonneg_right h1 hlog2.le
        _ = δ₁ * Real.log (W : ℝ) := by field_simp [hlog2.ne']
    calc (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
      _ ≤ Real.exp (δ₁ * Real.log (W : ℝ)) := Real.exp_le_exp.mpr h2
      _ = (W : ℝ) ^ δ₁ := by rw [Real.rpow_def_of_pos hW_pos, mul_comm]
  have h2K1_ge : (W : ℝ) ^ δ₁ ≤ (2 : ℝ) ^ (K + 1) := by
    have h1 : (δ₁ / Real.log 2) * Real.log (W : ℝ) ≤ (K : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have h2 : δ₁ * Real.log (W : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * Real.log 2 := by
      push_cast
      calc δ₁ * Real.log (W : ℝ)
          = ((δ₁ / Real.log 2) * Real.log (W : ℝ)) * Real.log 2 := by field_simp [hlog2.ne']
        _ ≤ ((K : ℝ) + 1) * Real.log 2 := mul_le_mul_of_nonneg_right h1 hlog2.le
    calc (W : ℝ) ^ δ₁ = Real.exp (δ₁ * Real.log (W : ℝ)) := by
          rw [Real.rpow_def_of_pos hW_pos, mul_comm]
      _ ≤ Real.exp (((K + 1 : ℕ) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h2
      _ = (2 : ℝ) ^ (K + 1) := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
  have h2invK_le : (2 : ℝ)⁻¹ ^ K ≤ 2 * (W : ℝ) ^ (-δ₁) := by
    rw [inv_pow, Real.rpow_neg hW_pos.le]
    have h2 : (W : ℝ) ^ δ₁ ≤ 2 * (2 : ℝ) ^ K := by linarith [show (2 : ℝ) ^ (K + 1) = 2 * (2 : ℝ) ^ K by rw [pow_succ]; ring]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (Real.rpow_nonneg hW_pos.le δ₁))
    rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hW_pos δ₁).ne'] at this
    linarith
  have h2invK_ge : (W : ℝ) ^ (-δ₁) ≤ (2 : ℝ)⁻¹ ^ K := by
    rw [inv_pow, Real.rpow_neg hW_pos.le]
    exact inv_anti₀ (by positivity) h2K_le
  have hL3n_le : L * (3 : ℝ) ^ n_max ≤ 2 * (W : ℝ) ^ (1 - 2 * δ₁) := by
    calc L * (3 : ℝ) ^ n_max ≤ (2 * (W : ℝ) ^ (1 - θ)) * (W : ℝ) ^ (θ - 2 * δ₁) :=
          mul_le_mul hL_le h3n_le (by positivity) (by positivity)
      _ = 2 * ((W : ℝ) ^ (1 - θ) * (W : ℝ) ^ (θ - 2 * δ₁)) := by ring
      _ = 2 * (W : ℝ) ^ (1 - 2 * δ₁) := by rw [← Real.rpow_add hW_pos]; congr 2; ring
  have hA_ge : L * (3 : ℝ) ^ n_max ≤ (2 : ℝ) ^ A_max := by
    have hsplit : (W : ℝ) ^ (1 - 2 * δ₁) * (W : ℝ) ^ δ₁ = (W : ℝ) ^ (1 - δ₁) := by
      rw [← Real.rpow_add hW_pos]; congr 1; ring
    have h4 : 4 * (W : ℝ) ^ (1 - 2 * δ₁) ≤ (W : ℝ) ^ (1 - δ₁) := by
      nlinarith [Real.rpow_pos_of_pos hW_pos (1 - 2 * δ₁)]
    have h2A_ge : (W : ℝ) ^ (1 - δ₁) / 2 ≤ (2 : ℝ) ^ A_max := by
      linarith [show (2 : ℝ) ^ (A_max + 1) = 2 * (2 : ℝ) ^ A_max by rw [pow_succ]; ring]
    linarith
  have ha₀_le : (a₀ : ℝ) ≤ (2 : ℝ)⁻¹ ^ K * (Y : ℝ) := Nat.floor_le (by positivity)
  have h2invKY_ge : 4 * (W : ℝ) ^ (θ - 2 * δ₁) ≤ (2 : ℝ)⁻¹ ^ K * (Y : ℝ) := by
    have h1 : (W : ℝ) ^ (-δ₁) * ((W : ℝ) ^ θ / 2) ≤ (2 : ℝ)⁻¹ ^ K * (Y : ℝ) :=
      mul_le_mul h2invK_ge hY_ge_half (by positivity) (by positivity)
    have h2 : (W : ℝ) ^ (-δ₁) * (W : ℝ) ^ θ = (W : ℝ) ^ (θ - 2 * δ₁) * (W : ℝ) ^ δ₁ := by
      rw [← Real.rpow_add hW_pos, ← Real.rpow_add hW_pos]; congr 1; ring
    have h3 : (0 : ℝ) < (W : ℝ) ^ (θ - 2 * δ₁) := Real.rpow_pos_of_pos hW_pos _
    nlinarith
  have hWθ2_ge1 : (1 : ℝ) ≤ (W : ℝ) ^ (θ - 2 * δ₁) :=
    Real.one_le_rpow (by linarith) (by linarith)
  have ha₀_ge_2Q : 2 * (3 : ℝ) ^ n_max ≤ (a₀ : ℝ) := by
    have hgt : (2 : ℝ)⁻¹ ^ K * (Y : ℝ) - 1 < (a₀ : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have ha₀_ge1 : 1 ≤ a₀ := by
    have h31 : (1 : ℝ) ≤ (3 : ℝ) ^ n_max := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ (a₀ : ℝ) := by linarith
    exact_mod_cast this
  have ha₀_ge_quarter : (W : ℝ) ^ (θ - δ₁) / 4 ≤ (a₀ : ℝ) := by
    have hgt : (2 : ℝ)⁻¹ ^ K * (Y : ℝ) - 1 < (a₀ : ℝ) := Nat.sub_one_lt_floor _
    have h1 : (W : ℝ) ^ (-δ₁) * ((W : ℝ) ^ θ / 2) ≤ (2 : ℝ)⁻¹ ^ K * (Y : ℝ) :=
      mul_le_mul h2invK_ge hY_ge_half (by positivity) (by positivity)
    have h2 : (W : ℝ) ^ (-δ₁) * (W : ℝ) ^ θ = (W : ℝ) ^ (θ - δ₁) := by
      rw [← Real.rpow_add hW_pos]; congr 1; ring
    have h3 : (16 : ℝ) ≤ (W : ℝ) ^ (θ - δ₁) := by
      have hsplit : (W : ℝ) ^ (θ - δ₁) = (W : ℝ) ^ (θ - 2 * δ₁) * (W : ℝ) ^ δ₁ := by
        rw [← Real.rpow_add hW_pos]; congr 1; ring
      nlinarith
    linarith
  -- Bound the BadStart fraction by `C₁ * W^{-c₀}`
  have hBad_frac :
      (((Finset.Ico W (2 * W)).filter (fun N => Odd N ∧ ¬ Syracuse3Adic.GoodStart L n_max A_max K N)).card : ℝ) /
        (W : ℝ) ≤ C₁ * (W : ℝ) ^ (-c₀) := by
    have hcb := card_badStart_le_general_w258 hL_gt1 ht0 ht1 hn_max_ge1 hA_ge (K := K) (X := W)
    have hdiv := div_le_div_of_nonneg_right hcb hW_pos.le
    -- Term 1: `(1/2) * L^t * r_t^{n_max} ≤ (2^t * r_t⁻¹) * W^{-c₀}`
    have hT1 : L ^ t * r_t ^ n_max ≤ (2 : ℝ) ^ t * r_t⁻¹ * (W : ℝ) ^ (-c₀) := by
      have hLt : L ^ t ≤ (2 : ℝ) ^ t * (W : ℝ) ^ ((1 - θ) * t) := by
        calc L ^ t ≤ (2 * (W : ℝ) ^ (1 - θ)) ^ t := Real.rpow_le_rpow (by linarith) hL_le ht0.le
          _ = (2 : ℝ) ^ t * ((W : ℝ) ^ (1 - θ)) ^ t := Real.mul_rpow (by norm_num) (by positivity)
          _ = (2 : ℝ) ^ t * (W : ℝ) ^ ((1 - θ) * t) := by rw [← Real.rpow_mul hW_pos.le]
      have hrtn : r_t ^ n_max ≤ r_t⁻¹ * (W : ℝ) ^ (((θ - 2 * δ₁) / Real.log 3) * Real.log r_t) := by
        have hn_gt : ((θ - 2 * δ₁) / Real.log 3) * Real.log (W : ℝ) - 1 < (n_max : ℝ) :=
          Nat.sub_one_lt_floor _
        have hlog_rt_neg : Real.log r_t < 0 := Real.log_neg hrt_pos hrt_lt1
        have hexp_le : (n_max : ℝ) * Real.log r_t ≤
            (((θ - 2 * δ₁) / Real.log 3) * Real.log (W : ℝ) - 1) * Real.log r_t :=
          mul_le_mul_of_nonpos_right hn_gt.le hlog_rt_neg.le
        calc r_t ^ n_max = Real.exp ((n_max : ℝ) * Real.log r_t) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos hrt_pos]; ring_nf
          _ ≤ Real.exp ((((θ - 2 * δ₁) / Real.log 3) * Real.log (W : ℝ) - 1) * Real.log r_t) :=
              Real.exp_le_exp.mpr hexp_le
          _ = Real.exp (-Real.log r_t) * Real.exp ((((θ - 2 * δ₁) / Real.log 3) * Real.log r_t) * Real.log (W : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ = r_t⁻¹ * (W : ℝ) ^ (((θ - 2 * δ₁) / Real.log 3) * Real.log r_t) := by
              rw [Real.exp_neg, Real.exp_log hrt_pos, Real.rpow_def_of_pos hW_pos, mul_comm (Real.log (W : ℝ))]
      have hexp_eq : (1 - θ) * t + ((θ - 2 * δ₁) / Real.log 3) * Real.log r_t = -c₁ := by
        dsimp only [r_t, c₁]
        rw [Real.log_div (Real.rpow_pos_of_pos (by norm_num) _).ne' (by linarith),
            Real.log_rpow (by norm_num)]
        field_simp [hlog3.ne']; ring
      calc L ^ t * r_t ^ n_max
          ≤ ((2 : ℝ) ^ t * (W : ℝ) ^ ((1 - θ) * t)) *
              (r_t⁻¹ * (W : ℝ) ^ (((θ - 2 * δ₁) / Real.log 3) * Real.log r_t)) :=
            mul_le_mul hLt hrtn (by positivity) (by positivity)
        _ = (2 : ℝ) ^ t * r_t⁻¹ * ((W : ℝ) ^ ((1 - θ) * t) * (W : ℝ) ^ (((θ - 2 * δ₁) / Real.log 3) * Real.log r_t)) := by ring
        _ = (2 : ℝ) ^ t * r_t⁻¹ * (W : ℝ) ^ (-c₁) := by rw [← Real.rpow_add hW_pos, hexp_eq]
        _ ≤ (2 : ℝ) ^ t * r_t⁻¹ * (W : ℝ) ^ (-c₀) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (min_le_left _ _))
    -- Term 2: `(1/2) * 2^{-K} ≤ W^{-c₀}`
    have hW_δ_le : (W : ℝ) ^ (-δ₁) ≤ (W : ℝ) ^ (-c₀) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [min_le_right c₁ (δ₁ / 2)])
    have hW_2δ_le : (W : ℝ) ^ (-(2 * δ₁)) ≤ (W : ℝ) ^ (-c₀) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [min_le_right c₁ (δ₁ / 2)])
    have hW_hδ_le : (W : ℝ) ^ (-(δ₁ / 2)) ≤ (W : ℝ) ^ (-c₀) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (min_le_right _ _))
    -- Bound `n_max ≤ Real.log W` and `log W * W^{-δ₁} ≤ (2 / δ₁) * W^{-δ₁ / 2}`
    have hn_le_log : (n_max : ℝ) ≤ Real.log (W : ℝ) := by
      have h1 : (n_max : ℝ) ≤ ((θ - 2 * δ₁) / Real.log 3) * Real.log (W : ℝ) := Nat.floor_le (by positivity)
      have h2 : (θ - 2 * δ₁) / Real.log 3 ≤ 1 := (div_le_one hlog3).mpr (by linarith)
      calc (n_max : ℝ) ≤ ((θ - 2 * δ₁) / Real.log 3) * Real.log (W : ℝ) := h1
        _ ≤ 1 * Real.log (W : ℝ) := mul_le_mul_of_nonneg_right h2 hlogW_pos.le
        _ = Real.log (W : ℝ) := one_mul _
    have hlog_pow : Real.log (W : ℝ) * (W : ℝ) ^ (-δ₁) ≤ (2 / δ₁) * (W : ℝ) ^ (-c₀) := by
      have hlu : (δ₁ / 2) * Real.log (W : ℝ) ≤ (W : ℝ) ^ (δ₁ / 2) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hW_pos (δ₁ / 2))
        rw [Real.log_rpow hW_pos] at h
        exact h.trans (sub_le_self _ zero_le_one)
      have hlog_le : Real.log (W : ℝ) ≤ (2 / δ₁) * (W : ℝ) ^ (δ₁ / 2) := by
        have hmul := mul_le_mul_of_nonneg_left hlu (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ₁_pos.le)
        have hcancel : (2 / δ₁) * (δ₁ / 2) = 1 := by field_simp [hδ₁_pos.ne']
        rwa [← mul_assoc, hcancel, one_mul] at hmul
      calc Real.log (W : ℝ) * (W : ℝ) ^ (-δ₁)
          ≤ ((2 / δ₁) * (W : ℝ) ^ (δ₁ / 2)) * (W : ℝ) ^ (-δ₁) :=
            mul_le_mul_of_nonneg_right hlog_le (Real.rpow_nonneg hW_pos.le _)
        _ = (2 / δ₁) * ((W : ℝ) ^ (δ₁ / 2) * (W : ℝ) ^ (-δ₁)) := by ring
        _ = (2 / δ₁) * (W : ℝ) ^ (-(δ₁ / 2)) := by rw [← Real.rpow_add hW_pos]; congr 2; ring
        _ ≤ (2 / δ₁) * (W : ℝ) ^ (-c₀) := mul_le_mul_of_nonneg_left hW_hδ_le (div_nonneg (by norm_num) hδ₁_pos.le)
    -- Term 3: `(L * 3^{n_max}) / W ≤ 2 * W^{-c₀}`
    have hT3 : L * (3 : ℝ) ^ n_max / (W : ℝ) ≤ 2 * (W : ℝ) ^ (-c₀) := by
      have h1 : (W : ℝ) ^ (1 - 2 * δ₁) / (W : ℝ) = (W : ℝ) ^ (-(2 * δ₁)) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (W : ℝ)]
        rw [← Real.rpow_sub hW_pos]; congr 1; ring
      calc L * (3 : ℝ) ^ n_max / (W : ℝ)
          ≤ (2 * (W : ℝ) ^ (1 - 2 * δ₁)) / (W : ℝ) := div_le_div_of_nonneg_right hL3n_le hW_pos.le
        _ = 2 * (W : ℝ) ^ (-(2 * δ₁)) := by rw [mul_div_assoc, h1]
        _ ≤ 2 * (W : ℝ) ^ (-c₀) := mul_le_mul_of_nonneg_left hW_2δ_le (by norm_num)
    -- Term 4: `n_max * (L * 3^{n_max}) * (1 / 2^{A_max + 1} + 1 / W) ≤ (8 / δ₁) * W^{-c₀}`
    have hT4 : (n_max : ℝ) * (L * (3 : ℝ) ^ n_max) * ((W : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1) / (W : ℝ) ≤
        (8 / δ₁) * (W : ℝ) ^ (-c₀) := by
      have hA_inv : (L * (3 : ℝ) ^ n_max) / (2 : ℝ) ^ (A_max + 1) ≤ 2 * (W : ℝ) ^ (-δ₁) := by
        calc (L * (3 : ℝ) ^ n_max) / (2 : ℝ) ^ (A_max + 1)
            ≤ (2 * (W : ℝ) ^ (1 - 2 * δ₁)) / (W : ℝ) ^ (1 - δ₁) :=
              div_le_div₀ (by positivity) hL3n_le (Real.rpow_pos_of_pos hW_pos _) h2A1_ge
          _ = 2 * ((W : ℝ) ^ (1 - 2 * δ₁) / (W : ℝ) ^ (1 - δ₁)) := by ring
          _ = 2 * (W : ℝ) ^ (-δ₁) := by rw [← Real.rpow_sub hW_pos]; congr 2; ring
      have hW_inv : (L * (3 : ℝ) ^ n_max) / (W : ℝ) ≤ 2 * (W : ℝ) ^ (-δ₁) := by
        have h1 : (W : ℝ) ^ (1 - 2 * δ₁) / (W : ℝ) = (W : ℝ) ^ (-(2 * δ₁)) := by
          conv_lhs => arg 2; rw [← Real.rpow_one (W : ℝ)]
          rw [← Real.rpow_sub hW_pos]; congr 1; ring
        have h2 : (W : ℝ) ^ (-(2 * δ₁)) ≤ (W : ℝ) ^ (-δ₁) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        calc (L * (3 : ℝ) ^ n_max) / (W : ℝ)
            ≤ 2 * (W : ℝ) ^ (-(2 * δ₁)) := by
              rw [← h1, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hL3n_le hW_pos.le
          _ ≤ 2 * (W : ℝ) ^ (-δ₁) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      have hrew : (n_max : ℝ) * (L * (3 : ℝ) ^ n_max) * ((W : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1) / (W : ℝ) =
          (n_max : ℝ) * ((L * (3 : ℝ) ^ n_max) / (2 : ℝ) ^ (A_max + 1) + (L * (3 : ℝ) ^ n_max) / (W : ℝ)) := by
        field_simp [hW_pos.ne']
      rw [hrew]
      have hsum4 : (L * (3 : ℝ) ^ n_max) / (2 : ℝ) ^ (A_max + 1) + (L * (3 : ℝ) ^ n_max) / (W : ℝ) ≤
          4 * (W : ℝ) ^ (-δ₁) := by
        calc _ ≤ 2 * (W : ℝ) ^ (-δ₁) + 2 * (W : ℝ) ^ (-δ₁) := add_le_add hA_inv hW_inv
          _ = 4 * (W : ℝ) ^ (-δ₁) := by ring
      calc (n_max : ℝ) * ((L * (3 : ℝ) ^ n_max) / (2 : ℝ) ^ (A_max + 1) + (L * (3 : ℝ) ^ n_max) / (W : ℝ))
          ≤ Real.log (W : ℝ) * (4 * (W : ℝ) ^ (-δ₁)) :=
            mul_le_mul hn_le_log hsum4 (by positivity) hlogW_pos.le
        _ = 4 * (Real.log (W : ℝ) * (W : ℝ) ^ (-δ₁)) := by ring
        _ ≤ 4 * ((2 / δ₁) * (W : ℝ) ^ (-c₀)) := mul_le_mul_of_nonneg_left hlog_pow (by norm_num)
        _ = (8 / δ₁) * (W : ℝ) ^ (-c₀) := by ring
    -- Term 5: `n_max * 2^{A_max} / W ≤ (2 / δ₁) * W^{-c₀}`
    have hT5 : (n_max : ℝ) * (2 : ℝ) ^ A_max / (W : ℝ) ≤ (2 / δ₁) * (W : ℝ) ^ (-c₀) := by
      have h1 : (2 : ℝ) ^ A_max / (W : ℝ) ≤ (W : ℝ) ^ (-δ₁) := by
        calc (2 : ℝ) ^ A_max / (W : ℝ)
            ≤ (W : ℝ) ^ (1 - δ₁) / (W : ℝ) := div_le_div_of_nonneg_right h2A_le hW_pos.le
          _ = (W : ℝ) ^ (-δ₁) := by
              conv_lhs => arg 2; rw [← Real.rpow_one (W : ℝ)]
              rw [← Real.rpow_sub hW_pos]; congr 1; ring
      rw [mul_div_assoc]
      calc (n_max : ℝ) * ((2 : ℝ) ^ A_max / (W : ℝ))
          ≤ Real.log (W : ℝ) * (W : ℝ) ^ (-δ₁) :=
            mul_le_mul hn_le_log h1 (by positivity) hlogW_pos.le
        _ ≤ (2 / δ₁) * (W : ℝ) ^ (-c₀) := hlog_pow
    have hsplit_div :
        ((W : ℝ) / 2 * (L ^ t * r_t ^ n_max + (2 : ℝ)⁻¹ ^ K) + L * (3 : ℝ) ^ n_max +
          (n_max : ℝ) * (L * (3 : ℝ) ^ n_max) * ((W : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1) +
          (n_max : ℝ) * (2 : ℝ) ^ A_max) / (W : ℝ) =
        (1 / 2) * (L ^ t * r_t ^ n_max) + (1 / 2) * (2 : ℝ)⁻¹ ^ K +
          L * (3 : ℝ) ^ n_max / (W : ℝ) +
          (n_max : ℝ) * (L * (3 : ℝ) ^ n_max) * ((W : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1) / (W : ℝ) +
          (n_max : ℝ) * (2 : ℝ) ^ A_max / (W : ℝ) := by
      field_simp [hW_pos.ne']
    have hC1_ge : (2 : ℝ) ^ t * r_t⁻¹ + 1 + 2 + 16 / δ₁ ≤ C₁ := le_max_right _ _
    have hWc0_nn : 0 ≤ (W : ℝ) ^ (-c₀) := by positivity
    have hT1_nn : 0 ≤ (2 : ℝ) ^ t * r_t⁻¹ * (W : ℝ) ^ (-c₀) := by positivity
    have hsum_all :
        (1 / 2) * (L ^ t * r_t ^ n_max) + (1 / 2) * (2 : ℝ)⁻¹ ^ K +
          L * (3 : ℝ) ^ n_max / (W : ℝ) +
          (n_max : ℝ) * (L * (3 : ℝ) ^ n_max) * ((W : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1) / (W : ℝ) +
          (n_max : ℝ) * (2 : ℝ) ^ A_max / (W : ℝ) ≤
        ((2 : ℝ) ^ t * r_t⁻¹ + 1 + 2 + 16 / δ₁) * (W : ℝ) ^ (-c₀) := by
      have h82 : (8 / δ₁ + 2 / δ₁) * (W : ℝ) ^ (-c₀) ≤ (16 / δ₁) * (W : ℝ) ^ (-c₀) := by
        have : 8 / δ₁ + 2 / δ₁ ≤ 16 / δ₁ := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hδ₁_pos.le
        exact mul_le_mul_of_nonneg_right this hWc0_nn
      linarith
    calc (((Finset.Ico W (2 * W)).filter (fun N => Odd N ∧ ¬ Syracuse3Adic.GoodStart L n_max A_max K N)).card : ℝ) / (W : ℝ)
        ≤ ((2 : ℝ) ^ t * r_t⁻¹ + 1 + 2 + 16 / δ₁) * (W : ℝ) ^ (-c₀) := by
          rw [hsplit_div] at hdiv; linarith
      _ ≤ C₁ * (W : ℝ) ^ (-c₀) := mul_le_mul_of_nonneg_right hC1_ge hWc0_nn
  -- Split `Ico W (2W) ∩ Odd ∩ B` into `GoodStart` and `¬ GoodStart`
  have hsplit_B :
      (((Finset.Ico W (2 * W)).filter (fun N => Odd N ∧ B N)).card : ℝ) / (W : ℝ) ≤
        (((Finset.Ico W (2 * W)).filter (fun N => Odd N ∧ B N ∧ Syracuse3Adic.GoodStart L n_max A_max K N)).card : ℝ) / (W : ℝ) +
        (((Finset.Ico W (2 * W)).filter (fun N => Odd N ∧ ¬ Syracuse3Adic.GoodStart L n_max A_max K N)).card : ℝ) / (W : ℝ) := by
    have hsub : (Finset.Ico W (2 * W)).filter (fun N => Odd N ∧ B N) ⊆
        (Finset.Ico W (2 * W)).filter (fun N => Odd N ∧ B N ∧ Syracuse3Adic.GoodStart L n_max A_max K N) ∪
        (Finset.Ico W (2 * W)).filter (fun N => Odd N ∧ ¬ Syracuse3Adic.GoodStart L n_max A_max K N) := by
      intro N hN
      simp only [Finset.mem_filter, Finset.mem_union] at hN ⊢
      by_cases hg : Syracuse3Adic.GoodStart L n_max A_max K N
      · exact Or.inl ⟨hN.1, hN.2.1, hN.2.2, hg⟩
      · exact Or.inr ⟨hN.1, hN.2.1, hg⟩
    have hcard : (((Finset.Ico W (2 * W)).filter (fun N => Odd N ∧ B N)).card : ℝ) ≤
        (((Finset.Ico W (2 * W)).filter (fun N => Odd N ∧ B N ∧ Syracuse3Adic.GoodStart L n_max A_max K N)).card : ℝ) +
        (((Finset.Ico W (2 * W)).filter (fun N => Odd N ∧ ¬ Syracuse3Adic.GoodStart L n_max A_max K N)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [← add_div]; exact div_le_div_of_nonneg_right hcard hW_pos.le
  have hgood_trans := Syracuse3Adic.card_goodStart_B_le (A_max := A_max) hB hL_gt1 hW_ge1 hY_ge1 rfl h3Y_lt_W ha₀_ge1 ha₀_le ha₀_ge_2Q
  constructor
  · -- Base case: `B` empty on `[1, 3 * W^θ]`
    intro hemp
    have hT_empty : (Finset.Icc a₀ (3 * Y)).filter (fun m => Odd m ∧ B m) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro m hm
      have hm1 : 1 ≤ m := ha₀_ge1.trans (Finset.mem_Icc.mp hm).1
      have hm_le : (m : ℝ) ≤ 3 * (W : ℝ) ^ θ := by
        have h1 : (m : ℝ) ≤ 3 * (Y : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
        linarith
      exact hemp m hm1 hm_le
    rw [hT_empty, Finset.sum_empty] at hgood_trans
    linarith
  · -- Transfer case: prefix density `≤ δ` on `[1, 3 * W^θ]`
    intro δ hδ0 hδ1 hpref
    by_cases ha3Y : a₀ ≤ 3 * Y
    · have hQ_le_a₀ : 3 ^ n_max ≤ a₀ := by
        have : ((3 ^ n_max : ℕ) : ℝ) ≤ (a₀ : ℝ) := by push_cast; linarith [show (0 : ℝ) ≤ (3 : ℝ) ^ n_max by positivity]
        exact_mod_cast this
      have hblk := block_stopped_sum_le_w258 hC_stop_pos hL_gt1 hδ0 hδ1
        (fun N hN E hE => hC_stop L hL_gt1 N hN E hE) hn_max_ge1 ha₀_ge1 hQ_le_a₀ ha3Y B
        (fun m hm1 hm2 => hpref m (ha₀_ge1.trans hm1) (by
          have : (m : ℝ) ≤ 3 * (Y : ℝ) := by exact_mod_cast hm2
          linarith))
      have hlog_ratio : 1 + Real.log ((3 * Y : ℝ) / (a₀ : ℝ)) ≤ 4 + Real.log (W : ℝ) := by
        have ha₀_pos : (0 : ℝ) < (a₀ : ℝ) := by exact_mod_cast (by omega : 0 < a₀)
        have hrat : (3 * Y : ℝ) / (a₀ : ℝ) ≤ 12 * (W : ℝ) ^ δ₁ := by
          rw [div_le_iff₀ ha₀_pos]
          have hsplit : (W : ℝ) ^ δ₁ * (W : ℝ) ^ (θ - δ₁) = (W : ℝ) ^ θ := by
            rw [← Real.rpow_add hW_pos]; congr 1; ring
          calc (3 * Y : ℝ) ≤ 3 * (W : ℝ) ^ θ := mul_le_mul_of_nonneg_left hY_le (by norm_num)
            _ = 12 * (W : ℝ) ^ δ₁ * ((W : ℝ) ^ (θ - δ₁) / 4) := by rw [← hsplit]; ring
            _ ≤ 12 * (W : ℝ) ^ δ₁ * (a₀ : ℝ) :=
                mul_le_mul_of_nonneg_left ha₀_ge_quarter (by positivity)
        have h1 : Real.log ((3 * Y : ℝ) / (a₀ : ℝ)) ≤ Real.log 12 + δ₁ * Real.log (W : ℝ) := by
          have hl := Real.log_le_log (by positivity) hrat
          rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hW_pos δ₁).ne',
              Real.log_rpow hW_pos] at hl
          exact hl
        have hlog12 : Real.log 12 ≤ 3 := by
          have h12 : (12 : ℝ) ≤ Real.exp 3 := by
            have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have h3 : (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
            rw [← Real.exp_nat_mul] at h3
            norm_num at h3 ⊢; linarith
          have := Real.log_le_log (by norm_num) h12
          rwa [Real.log_exp] at this
        have hδ₁_le1 : δ₁ ≤ 1 := by dsimp only [δ₁]; linarith
        have hδlog : δ₁ * Real.log (W : ℝ) ≤ Real.log (W : ℝ) := by
          calc δ₁ * Real.log (W : ℝ) ≤ 1 * Real.log (W : ℝ) := mul_le_mul_of_nonneg_right hδ₁_le1 hlogW_pos.le
            _ = Real.log (W : ℝ) := one_mul _
        linarith
      have hC2_ge : 184 * C_stop ≤ C₂ := le_max_right _ _
      have hlog20_nn : 0 ≤ (Real.log (20 / δ)) ^ (3 / 2 : ℝ) := by
        exact Real.rpow_nonneg (Real.log_nonneg (by rw [one_le_div hδ0]; linarith)) _
      have hδh_nn : 0 ≤ δ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hδ0.le _
      have h1_nn : 0 ≤ 1 + Real.log ((3 * (Y : ℝ)) / (a₀ : ℝ)) := by
        have ha₀_pos : (0 : ℝ) < (a₀ : ℝ) := by exact_mod_cast (by omega : 0 < a₀)
        have h3Y_ge : (a₀ : ℝ) ≤ 3 * (Y : ℝ) := by exact_mod_cast ha3Y
        have : 0 ≤ Real.log ((3 * (Y : ℝ)) / (a₀ : ℝ)) :=
          Real.log_nonneg ((one_le_div ha₀_pos).mpr h3Y_ge)
        linarith
      rw [Nat.cast_mul, Nat.cast_ofNat] at hblk
      have hgood_final :
          (((Finset.Ico W (2 * W)).filter (fun N => Odd N ∧ B N ∧ Syracuse3Adic.GoodStart L n_max A_max K N)).card : ℝ) / (W : ℝ) ≤
            C₂ * (4 + Real.log (W : ℝ)) * δ ^ (1 / 2 : ℝ) * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) := by
        calc _ ≤ 184 * C_stop * (1 + Real.log ((3 * (Y : ℝ)) / (a₀ : ℝ))) * δ ^ (1 / 2 : ℝ) * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) :=
              hgood_trans.trans hblk
          _ ≤ C₂ * (4 + Real.log (W : ℝ)) * δ ^ (1 / 2 : ℝ) * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) := by
              have h1 := mul_le_mul hC2_ge hlog_ratio h1_nn (by linarith [le_max_left (1 : ℝ) (184 * C_stop)])
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hδh_nn) hlog20_nn
      linarith
    · -- `3 * Y < a₀`: target interval is empty!
      have hemp : Finset.Icc a₀ (3 * Y) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.filter_empty, Finset.sum_empty] at hgood_trans
      have hpos : 0 ≤ C₂ * (4 + Real.log (W : ℝ)) * δ ^ (1 / 2 : ℝ) * (Real.log (20 / δ)) ^ (3 / 2 : ℝ) := by
        have hlog20_nn : 0 ≤ Real.log (20 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
        have hC2_nn : 0 ≤ C₂ := by linarith [le_max_left (1 : ℝ) (184 * C_stop)]
        exact mul_nonneg (mul_nonneg (mul_nonneg hC2_nn (by linarith)) (Real.rpow_nonneg hδ0.le _))
          (Real.rpow_nonneg hlog20_nn _)
      linarith

/-- Master `J`-epoch induction on `B_{g₀}(n) := ∀ t, g₀ < Collatz.iter t n`!
For any `θ ∈ (theta0, 1)` with transfer parameters `(c₀, C₁, C₂, W_min)` from `one_epoch_transfer_w258`,
setting `S := 3 ^ (1 / (1 - θ))` and `R j := S * (g₀ / (6 * S)) ^ ((1 / θ) ^ (j + 1))`:
whenever `g₀` is large enough that `g₀ ≥ 12 * S`, `R 0 ≥ max W_min (g₀ / 2)`, `δ₀ := C₁ * (g₀ / 2) ^ (-c₀) ≤ 1 / 2`,
and `(X : ℝ) ≤ R J`, we obtain:
`card((Icc 1 X).filter B_{g₀}) / X ≤ 4 * A ^ 2 * δ₀ ^ ((1 / 2 : ℝ) ^ J)`
where `A = 2 + 2 * C₂ * (4 + Real.log X) * (Real.log (20 / δ₀)) ^ (3 / 2 : ℝ)`! -/
private lemma j_epoch_master_bound_w258 {θ c₀ C₁ C₂ W_min g₀ : ℝ} {X J : ℕ}
    (hθ_pos : 0 < θ) (hθ_lt1 : θ < 1)
    (hc₀ : 0 < c₀) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) (_hWmin : 2 ≤ W_min)
    (hX : 2 ≤ X)
    (htrans : ∀ W : ℕ, W_min ≤ (W : ℝ) →
      ∀ B : ℕ → Prop, Syracuse3Adic.DownwardForwardInvariant B →
        ((∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 3 * (W : ℝ) ^ θ → ¬ (Odd m ∧ B m)) →
          (((Finset.Ico W (2 * W)).filter (fun N => Odd N ∧ B N)).card : ℝ) / (W : ℝ) ≤
            C₁ * (W : ℝ) ^ (-c₀)) ∧
        (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          (∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 3 * (W : ℝ) ^ θ →
            (((Finset.Icc 1 m).filter (fun n => Odd n ∧ B n)).card : ℝ) ≤ δ * (m : ℝ)) →
          (((Finset.Ico W (2 * W)).filter (fun N => Odd N ∧ B N)).card : ℝ) / (W : ℝ) ≤
            C₁ * (W : ℝ) ^ (-c₀) +
              C₂ * (4 + Real.log (W : ℝ)) * δ ^ (1 / 2 : ℝ) * (Real.log (20 / δ)) ^ (3 / 2 : ℝ)))
    (hg₀_S : 12 * (3 : ℝ) ^ (1 / (1 - θ)) ≤ g₀)
    (hg₀_Wmin : 2 * W_min ≤ g₀)
    (hR0_g : g₀ / 2 ≤ (3 : ℝ) ^ (1 / (1 - θ)) * (g₀ / (6 * (3 : ℝ) ^ (1 / (1 - θ)))) ^ (1 / θ))
    (hδ₀_le : C₁ * (g₀ / 2) ^ (-c₀) ≤ 1 / 2)
    (hX_le_RJ : (X : ℝ) ≤ (3 : ℝ) ^ (1 / (1 - θ)) * (g₀ / (6 * (3 : ℝ) ^ (1 / (1 - θ)))) ^ ((1 / θ) ^ (J + 1))) :
    let δ₀ : ℝ := C₁ * (g₀ / 2) ^ (-c₀)
    let A : ℝ := 2 + 2 * C₂ * (4 + Real.log (X : ℝ)) * (Real.log (20 / δ₀)) ^ (3 / 2 : ℝ)
    (((Finset.Icc 1 X).filter (fun n => ∀ t : ℕ, g₀ < (Collatz.iter t n : ℝ))).card : ℝ) / (X : ℝ) ≤
      4 * A ^ 2 * δ₀ ^ ((1 / 2 : ℝ) ^ J) := by
  intro δ₀ A
  let B : ℕ → Prop := fun n => ∀ t : ℕ, g₀ < (Collatz.iter t n : ℝ)
  have hB : Syracuse3Adic.DownwardForwardInvariant B := downwardForwardInvariant_staysAbove_w258 g₀
  set S : ℝ := (3 : ℝ) ^ (1 / (1 - θ))
  have hS_pos : 0 < S := Real.rpow_pos_of_pos (by norm_num) _
  have h1mθ_pos : 0 < 1 - θ := by linarith
  have h3Sθ : 3 * S ^ θ = S := by
    dsimp only [S]
    rw [← Real.rpow_mul (by norm_num)]
    conv_lhs => arg 1; rw [← Real.rpow_one (3 : ℝ)]
    rw [← Real.rpow_add (by norm_num)]
    congr 1; field_simp [h1mθ_pos.ne']; ring
  have hg₀_pos : 0 < g₀ := by linarith
  have hbase_ge2 : (2 : ℝ) ≤ g₀ / (6 * S) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hbase_pos : 0 < g₀ / (6 * S) := by linarith
  let R : ℕ → ℝ := fun j => S * (g₀ / (6 * S)) ^ ((1 / θ) ^ (j + 1))
  have hR0_eq : R 0 = S * (g₀ / (6 * S)) ^ (1 / θ) := by dsimp only [R]; simp
  have hR_step : ∀ j : ℕ, 3 * (R (j + 1)) ^ θ = R j := fun j => by
    dsimp only [R]
    rw [Real.mul_rpow hS_pos.le (by positivity), ← Real.rpow_mul hbase_pos.le, ← mul_assoc, h3Sθ]
    congr 2
    rw [pow_succ, mul_assoc, one_div_mul_cancel hθ_pos.ne', mul_one]
  have hR0_bound : 3 * (R 0) ^ θ = g₀ / 6 := by
    rw [hR0_eq, Real.mul_rpow hS_pos.le (by positivity), ← Real.rpow_mul hbase_pos.le,
        one_div_mul_cancel hθ_pos.ne', Real.rpow_one, ← mul_assoc, h3Sθ]
    field_simp [hS_pos.ne']
  have hR_mono : ∀ j : ℕ, R j ≤ R (j + 1) := fun j => by
    dsimp only [R]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_) hS_pos.le
    have h1θ : (1 : ℝ) ≤ 1 / θ := (one_le_div hθ_pos).mpr hθ_lt1.le
    exact pow_le_pow_right₀ h1θ (Nat.le_succ _)
  have hR0_le : ∀ j : ℕ, R 0 ≤ R j := fun j => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact ih.trans (hR_mono j)
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX)
  have hlog20_pos : 0 < Real.log (20 / δ₀) := Real.log_pos (by rw [one_lt_div hδ₀_pos]; linarith)
  have hA_ge2 : 2 ≤ A := by
    dsimp only [A]
    have : 0 ≤ 2 * C₂ * (4 + Real.log (X : ℝ)) * (Real.log (20 / δ₀)) ^ (3 / 2 : ℝ) := by positivity
    linarith
  -- Case split: if `A ^ 2 * δ₀ ^ ((1/2)^J) > 1/2`, the RHS exceeds `2 ≥ 1`, so trivial!
  by_cases hbig : (1 / 2 : ℝ) < A ^ 2 * δ₀ ^ ((1 / 2 : ℝ) ^ J)
  · have hle1 : (((Finset.Icc 1 X).filter B).card : ℝ) / (X : ℝ) ≤ 1 := by
      rw [div_le_one hX_pos]
      have hcard : ((Finset.Icc 1 X).filter B).card ≤ X := by
        calc _ ≤ (Finset.Icc 1 X).card := Finset.card_filter_le _ _
          _ = X := by rw [Nat.card_Icc]; simp
      exact_mod_cast hcard
    linarith
  · push Not at hbig
    -- Induction on `j ≤ J`: for all `W ∈ [1, min X (R j)]`, `D_dyadic(W) ≤ A^2 * δ₀^{(1/2)^j}`
    have hη_le_half : ∀ j : ℕ, j ≤ J → A ^ 2 * δ₀ ^ ((1 / 2 : ℝ) ^ j) ≤ 1 / 2 := by
      intro j hj
      have hexp : (1 / 2 : ℝ) ^ J ≤ (1 / 2 : ℝ) ^ j :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
      have hrp : δ₀ ^ ((1 / 2 : ℝ) ^ j) ≤ δ₀ ^ ((1 / 2 : ℝ) ^ J) :=
        Real.rpow_le_rpow_of_exponent_ge hδ₀_pos (by linarith) hexp
      exact (mul_le_mul_of_nonneg_left hrp (sq_nonneg A)).trans hbig
    have hη_ge_δ₀ : ∀ j : ℕ, δ₀ ≤ A ^ 2 * δ₀ ^ ((1 / 2 : ℝ) ^ j) := by
      intro j
      have hexp : (1 / 2 : ℝ) ^ j ≤ (1 : ℝ) := pow_le_one₀ (by norm_num) (by norm_num)
      have hrp : δ₀ ≤ δ₀ ^ ((1 / 2 : ℝ) ^ j) := by
        conv_lhs => rw [← Real.rpow_one δ₀]
        exact Real.rpow_le_rpow_of_exponent_ge hδ₀_pos (by linarith) hexp
      have hA2 : (1 : ℝ) ≤ A ^ 2 := by nlinarith
      nlinarith
    have hind : ∀ j : ℕ, j ≤ J →
        ∀ W : ℕ, 1 ≤ W → (W : ℝ) ≤ min (X : ℝ) (R j) →
          (((Finset.Ico W (2 * W)).filter (fun N => Odd N ∧ B N)).card : ℝ) / (W : ℝ) ≤
            A ^ 2 * δ₀ ^ ((1 / 2 : ℝ) ^ j) := by
      intro j
      induction j with
      | zero =>
        intro _ W hW1 hW_le
        have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
        have hW_leR0 : (W : ℝ) ≤ R 0 := hW_le.trans (min_le_right _ _)
        by_cases hsmall : (W : ℝ) ≤ g₀ / 2
        · -- Every `N ∈ [W, 2W)` satisfies `N < 2 W ≤ g₀`, so `¬ B N`!
          have hemp : (Finset.Ico W (2 * W)).filter (fun N => Odd N ∧ B N) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro N hN ⟨_, hBN⟩
            have hN_lt : (N : ℝ) < 2 * (W : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hN).2
            have h0 := hBN 0
            simp only [Collatz.iter] at h0
            linarith
          rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
          positivity
        · push Not at hsmall
          have h3Wθ_lt : 3 * (W : ℝ) ^ θ ≤ g₀ := by
            have h1 : 3 * (W : ℝ) ^ θ ≤ 3 * (R 0) ^ θ :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hW_pos.le hW_leR0 hθ_pos.le) (by norm_num)
            linarith [hR0_bound]
          have hW_ge_min : W_min ≤ (W : ℝ) := by linarith
          have hbase := (htrans W hW_ge_min B hB).1 (fun m _ hm ⟨_, hBm⟩ => by
            have h0 := hBm 0; simp only [Collatz.iter] at h0; linarith)
          have hWc : (W : ℝ) ^ (-c₀) ≤ (g₀ / 2) ^ (-c₀) := by
            rw [Real.rpow_neg hW_pos.le, Real.rpow_neg (by positivity)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) c₀)
              (Real.rpow_le_rpow (by positivity) hsmall.le hc₀.le)
          calc _ ≤ C₁ * (W : ℝ) ^ (-c₀) := hbase
            _ ≤ δ₀ := mul_le_mul_of_nonneg_left hWc (by linarith)
            _ ≤ A ^ 2 * δ₀ ^ ((1 / 2 : ℝ) ^ 0) := by
                rw [pow_zero, Real.rpow_one]
                have hA2 : (1 : ℝ) ≤ A ^ 2 := by nlinarith
                nlinarith
      | succ j ih =>
        intro hj_le W hW1 hW_le
        have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
        have hW_leX : (W : ℝ) ≤ (X : ℝ) := hW_le.trans (min_le_left _ _)
        have hW_leR : (W : ℝ) ≤ R (j + 1) := hW_le.trans (min_le_right _ _)
        by_cases hW_prev : (W : ℝ) ≤ R j
        · -- Already covered by epoch `j`!
          have hprev := ih (Nat.le_of_succ_le hj_le) W hW1 (le_min hW_leX hW_prev)
          have hmono : δ₀ ^ ((1 / 2 : ℝ) ^ j) ≤ δ₀ ^ ((1 / 2 : ℝ) ^ (j + 1)) :=
            Real.rpow_le_rpow_of_exponent_ge hδ₀_pos (by linarith)
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j))
          exact hprev.trans (mul_le_mul_of_nonneg_left hmono (sq_nonneg A))
        · push Not at hW_prev
          -- `R j < W ≤ min X (R (j + 1))`
          have hW_ge_R0 : R 0 ≤ (W : ℝ) := (hR0_le j).trans hW_prev.le
          have hW_ge_min : W_min ≤ (W : ℝ) := (by rw [hR0_eq] at hW_ge_R0; linarith)
          have hW_ge_g2 : g₀ / 2 ≤ (W : ℝ) := (by rw [hR0_eq] at hW_ge_R0; linarith)
          set η_j : ℝ := A ^ 2 * δ₀ ^ ((1 / 2 : ℝ) ^ j)
          have hη_pos : 0 < η_j := by dsimp only [η_j]; positivity
          have h2η_le1 : 2 * η_j ≤ 1 := by linarith [hη_le_half j (Nat.le_of_succ_le hj_le)]
          -- Prefix bound on `[1, 3 * W^θ]` via `dyadic_to_prefix_w258`!
          have hpref : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 3 * (W : ℝ) ^ θ →
              (((Finset.Icc 1 m).filter (fun n => Odd n ∧ B n)).card : ℝ) ≤ (2 * η_j) * (m : ℝ) := by
            intro m _ hm
            have hm_leR : (m : ℝ) ≤ R j := by
              have h1 : 3 * (W : ℝ) ^ θ ≤ 3 * (R (j + 1)) ^ θ :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hW_pos.le hW_leR hθ_pos.le) (by norm_num)
              linarith [hR_step j]
            have hm_leX : (m : ℝ) ≤ (X : ℝ) := by
              -- Since `3 * W^θ ≤ R j < W ≤ X`!
              linarith
            have hdy_pref := dyadic_to_prefix_w258 (fun n => Odd n ∧ B n) hη_pos.le m fun W' hW'1 hW'm => by
              have hW'pos : (0 : ℝ) < (W' : ℝ) := by exact_mod_cast (by omega : 0 < W')
              have hW'le : (W' : ℝ) ≤ min (X : ℝ) (R j) :=
                le_min ((by exact_mod_cast hW'm : (W' : ℝ) ≤ m).trans hm_leX)
                  ((by exact_mod_cast hW'm : (W' : ℝ) ≤ m).trans hm_leR)
              have hdy := ih (Nat.le_of_succ_le hj_le) W' hW'1 hW'le
              rw [div_le_iff₀ hW'pos] at hdy
              exact (Nat.cast_le.mpr (Finset.card_le_card fun x hx => by
                simpa only [Finset.mem_filter] using hx)).trans hdy
            exact (Nat.cast_le.mpr (Finset.card_le_card fun x hx => by
              simpa only [Finset.mem_filter] using hx)).trans hdy_pref
          have htr := (htrans W hW_ge_min B hB).2 (2 * η_j) (by positivity) h2η_le1 hpref
          have hWc : C₁ * (W : ℝ) ^ (-c₀) ≤ η_j ^ (1 / 2 : ℝ) := by
            have h1 : (W : ℝ) ^ (-c₀) ≤ (g₀ / 2) ^ (-c₀) := by
              rw [Real.rpow_neg hW_pos.le, Real.rpow_neg (by positivity)]
              exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) c₀)
                (Real.rpow_le_rpow (by positivity) hW_ge_g2 hc₀.le)
            have h2 : C₁ * (W : ℝ) ^ (-c₀) ≤ δ₀ := mul_le_mul_of_nonneg_left h1 (by linarith)
            have h3 : δ₀ ≤ η_j := hη_ge_δ₀ j
            have h4 : η_j ≤ η_j ^ (1 / 2 : ℝ) := by
              conv_lhs => rw [← Real.rpow_one η_j]
              exact Real.rpow_le_rpow_of_exponent_ge hη_pos (by linarith) (by norm_num)
            linarith
          have hlogW_le : 4 + Real.log (W : ℝ) ≤ 4 + Real.log (X : ℝ) := by
            linarith [Real.log_le_log hW_pos hW_leX]
          have hlog20_le : Real.log (20 / (2 * η_j)) ≤ Real.log (20 / δ₀) := by
            refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hδ₀_pos ?_)
            linarith [hη_ge_δ₀ j]
          have h2η_sqrt : (2 * η_j) ^ (1 / 2 : ℝ) ≤ 2 * η_j ^ (1 / 2 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) hη_pos.le]
            have h2s : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
              conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            exact mul_le_mul_of_nonneg_right h2s (by positivity)
          have hlog32_le : (Real.log (20 / (2 * η_j))) ^ (3 / 2 : ℝ) ≤ (Real.log (20 / δ₀)) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (Real.log_nonneg (by rw [one_le_div (by positivity)]; linarith)) hlog20_le (by norm_num)
          have hterm2 :
              C₂ * (4 + Real.log (W : ℝ)) * (2 * η_j) ^ (1 / 2 : ℝ) * (Real.log (20 / (2 * η_j))) ^ (3 / 2 : ℝ) ≤
                (2 * C₂ * (4 + Real.log (X : ℝ)) * (Real.log (20 / δ₀)) ^ (3 / 2 : ℝ)) * η_j ^ (1 / 2 : ℝ) := by
            have h1 : C₂ * (4 + Real.log (W : ℝ)) ≤ C₂ * (4 + Real.log (X : ℝ)) :=
              mul_le_mul_of_nonneg_left hlogW_le (by linarith)
            have h2 := mul_le_mul h1 h2η_sqrt (by positivity) (by positivity)
            have h3 := mul_le_mul h2 hlog32_le
              (Real.rpow_nonneg (Real.log_nonneg (by rw [one_le_div (by positivity)]; linarith)) _)
              (by positivity)
            linarith
          have hη_next : A * η_j ^ (1 / 2 : ℝ) = A ^ 2 * δ₀ ^ ((1 / 2 : ℝ) ^ (j + 1)) := by
            dsimp only [η_j]
            have hA2s : (A ^ 2) ^ (1 / 2 : ℝ) = A := by
              rw [← Real.rpow_natCast A 2, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ A)]
              norm_num
            rw [Real.mul_rpow (sq_nonneg A) (by positivity), hA2s, ← Real.rpow_mul hδ₀_pos.le,
                ← pow_succ (1 / 2 : ℝ) j]
            ring
          have hcomb : (((Finset.Ico W (2 * W)).filter (fun N => Odd N ∧ B N)).card : ℝ) / (W : ℝ) ≤
              A * η_j ^ (1 / 2 : ℝ) := by
            dsimp only [A]
            have hnn : 0 ≤ η_j ^ (1 / 2 : ℝ) := by positivity
            linarith
          rwa [hη_next] at hcomb
    -- Apply at `j = J`: since `X ≤ R J`, `min X (R J) = X`, lift to odd prefix and all `n ∈ [1, X]`!
    set η_J : ℝ := A ^ 2 * δ₀ ^ ((1 / 2 : ℝ) ^ J)
    have hηJ_nn : 0 ≤ η_J := by dsimp only [η_J]; positivity
    have hodd_pref : ∀ Z : ℕ, 1 ≤ Z → Z ≤ X →
        (((Finset.Icc 1 Z).filter (fun m => Odd m ∧ B m)).card : ℝ) ≤ (2 * η_J) * (Z : ℝ) := by
      intro Z _ hZX
      have hdy_pref := dyadic_to_prefix_w258 (fun m => Odd m ∧ B m) hηJ_nn Z fun W hW1 hWZ => by
        have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
        have hW_le : (W : ℝ) ≤ min (X : ℝ) (R J) :=
          le_min (by exact_mod_cast (hWZ.trans hZX)) ((by exact_mod_cast (hWZ.trans hZX) : (W : ℝ) ≤ X).trans hX_le_RJ)
        have hdy := hind J le_rfl W hW1 hW_le
        rw [div_le_iff₀ hW_pos] at hdy
        exact (Nat.cast_le.mpr (Finset.card_le_card fun x hx => by
          simpa only [Finset.mem_filter] using hx)).trans hdy
      exact (Nat.cast_le.mpr (Finset.card_le_card fun x hx => by
        simpa only [Finset.mem_filter] using hx)).trans hdy_pref
    have hall := odd_prefix_to_all_w258 g₀ (by positivity : 0 ≤ 2 * η_J) hodd_pref
    rw [div_le_iff₀ hX_pos]
    dsimp only [η_J] at hall
    linarith

/-- **Pillar 3, Theorem 1 (`theorem_power_saving_natural_density_n_eps`):**
Unconditional power-saving natural density bound directly on frozen `Collatz.iter` (Wave 257B Thm 1B):
under `∀ k ≥ 1, pairExcess 3 2 k ≤ E_sup`, for EVERY `ε > 0`, there exist `α > 0` and `C > 0`
such that for all `X ≥ 2`, the fraction of positive integers `n ≤ X` whose Collatz orbit never
drops below `n^ε` is at most `C * X^(-α)`! -/
theorem theorem_power_saving_natural_density_n_eps
    {E_sup : ℝ} (hE_nn : 0 ≤ E_sup)
    (hE_sup : ∀ k : ℕ, 1 ≤ k → pairExcess 3 2 k ≤ E_sup) :
    ∀ ε : ℝ, 0 < ε →
      ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
        ∀ X : ℕ, 2 ≤ X →
          (((Finset.Icc 1 X).filter (fun n : ℕ => ∀ t : ℕ, (n : ℝ) ^ ε < (Collatz.iter t n : ℝ))).card : ℝ) /
            (X : ℝ) ≤ C * (X : ℝ) ^ (-α) := by
  intro ε hε
  -- Fix `θ = 4 / 5 ∈ (theta0, 1)`
  have hθ_lo : theta0 < (4 / 5 : ℝ) := by linarith [theta0_bounds_w258.2]
  have hθ_hi : (4 / 5 : ℝ) < 1 := by norm_num
  obtain ⟨c₀, C₁, C₂, W_min, hc₀, hC₁, hC₂, hWmin, htrans⟩ :=
    one_epoch_transfer_w258 hE_nn hE_sup hθ_lo hθ_hi
  -- Pick fixed `J : ℕ` so that `(4 / 5)^J < ε / 8`
  have htend : Filter.Tendsto (fun j : ℕ => (4 / 5 : ℝ) ^ j) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨J, hJ⟩ := (htend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 8))).exists
  -- Wait: `(5 / 4)^(J + 1) > 8 / ε`, so `(X^{ε/2} / const)^{(5/4)^{J+1}} ≥ X^2 ≥ X` for large `X`!
  set S : ℝ := (3 : ℝ) ^ (1 / (1 - (4 / 5 : ℝ)))
  have hS_pos : 0 < S := Real.rpow_pos_of_pos (by norm_num) _
  -- Target power-saving exponent `α > 0`
  set α : ℝ := min (1 / 2 : ℝ) ((c₀ * ε / 4) * (1 / 2 : ℝ) ^ J)
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  -- Show there exists `X₀ ≥ 2` such that for all `X ≥ X₀`, the fraction is `≤ 2 * X^{-α}`!
  have hbig_X : ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      (((Finset.Icc 1 X).filter (fun n : ℕ => ∀ t : ℕ, (n : ℝ) ^ ε < (Collatz.iter t n : ℝ))).card : ℝ) /
        (X : ℝ) ≤ 2 * (X : ℝ) ^ (-α) := by
    -- Asymptotic threshold via `Filter.atTop`!
    have hlog_inf : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hX_inf : Filter.Tendsto (fun X : ℕ => (X : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop
    have hg₀_inf : Filter.Tendsto (fun X : ℕ => (X : ℝ) ^ (ε / 2)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε / 2)).comp hX_inf
    -- 1. `g₀ ≥ max (12 * S) (2 * W_min)` and `g₀ / (6 * S) ≥ 2` and `R 0 ≥ max W_min (g₀ / 2)`
    have hev1 : ∀ᶠ X : ℕ in Filter.atTop, 12 * S ≤ (X : ℝ) ^ (ε / 2) ∧ 2 * W_min ≤ (X : ℝ) ^ (ε / 2) :=
      (hg₀_inf.eventually_ge_atTop (12 * S)).and (hg₀_inf.eventually_ge_atTop (2 * W_min))
    -- 2. `R 0 ≥ g₀ / 2`: since `R 0 = S * (g₀ / (6 * S))^(5/4) = (1 / (6^{5/4} * S^{1/4})) * g₀^{5/4}`,
    -- `R 0 ≥ g₀ / 2` iff `g₀^{1/4} ≥ 6^{5/4} * S^{1/4} / 2`, eventually true as `g₀ → ∞`!
    have hev2 : ∀ᶠ X : ℕ in Filter.atTop,
        (X : ℝ) ^ (ε / 2) / 2 ≤ S * ((X : ℝ) ^ (ε / 2) / (6 * S)) ^ (1 / (4 / 5 : ℝ)) := by
      have hpow_inf : Filter.Tendsto (fun X : ℕ => ((X : ℝ) ^ (ε / 2)) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hg₀_inf
      filter_upwards [hg₀_inf.eventually_gt_atTop 0,
        hpow_inf.eventually_ge_atTop ((6 * S) ^ (5 / 4 : ℝ) / (2 * S))] with X hg_pos hbig
      have h54 : (1 / (4 / 5 : ℝ) : ℝ) = 5 / 4 := by norm_num
      rw [h54, Real.div_rpow hg_pos.le (by positivity)]
      have hsplit : ((X : ℝ) ^ (ε / 2)) ^ (5 / 4 : ℝ) = (X : ℝ) ^ (ε / 2) * ((X : ℝ) ^ (ε / 2)) ^ (1 / 4 : ℝ) := by
        conv_rhs => arg 1; rw [← Real.rpow_one ((X : ℝ) ^ (ε / 2))]
        rw [← Real.rpow_add hg_pos]; congr 1; norm_num
      rw [hsplit]
      have h1 : (6 * S) ^ (5 / 4 : ℝ) ≤ ((X : ℝ) ^ (ε / 2)) ^ (1 / 4 : ℝ) * (2 * S) :=
        (div_le_iff₀ (by positivity)).mp hbig
      rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    -- 3. `C₁ * (g₀ / 2)^{-c₀} ≤ 1 / 2`
    have hev3 : ∀ᶠ X : ℕ in Filter.atTop, C₁ * ((X : ℝ) ^ (ε / 2) / 2) ^ (-c₀) ≤ 1 / 2 := by
      have h0 : Filter.Tendsto (fun X : ℕ => ((X : ℝ) ^ (ε / 2) / 2) ^ (-c₀)) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hc₀).comp (Filter.Tendsto.atTop_div_const (by norm_num) hg₀_inf)
      have h1 := h0.const_mul C₁
      rw [mul_zero] at h1
      exact h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    -- 4. `X ≤ R J`: since `(5/4)^{J+1} * (ε / 2) > 4 > 2`, `g₀ / (6 * S) ≥ X^{ε / 4}` gives `R J ≥ S * X^{2} ≥ X`!
    have hev4 : ∀ᶠ X : ℕ in Filter.atTop,
        (X : ℝ) ≤ S * ((X : ℝ) ^ (ε / 2) / (6 * S)) ^ ((1 / (4 / 5 : ℝ)) ^ (J + 1)) := by
      have hX_eps4 : Filter.Tendsto (fun X : ℕ => (X : ℝ) ^ (ε / 4)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε / 4)).comp hX_inf
      filter_upwards [hX_inf.eventually_ge_atTop 2, hX_eps4.eventually_ge_atTop (6 * S)] with X hX2 h6S
      have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
      have hbase : (X : ℝ) ^ (ε / 4) ≤ (X : ℝ) ^ (ε / 2) / (6 * S) := by
        rw [le_div_iff₀ (by positivity)]
        have hmul : (X : ℝ) ^ (ε / 4) * (X : ℝ) ^ (ε / 4) = (X : ℝ) ^ (ε / 2) := by
          rw [← Real.rpow_add hXpos]; congr 1; ring
        nlinarith [Real.rpow_pos_of_pos hXpos (ε / 4)]
      have hexp_ge : (1 : ℝ) ≤ (ε / 4) * (1 / (4 / 5 : ℝ)) ^ (J + 1) := by
        have h1 : (1 / (4 / 5 : ℝ)) ^ J = ((4 / 5 : ℝ) ^ J)⁻¹ := by rw [one_div, inv_pow]
        have h2 : (8 / ε) < (1 / (4 / 5 : ℝ)) ^ J := by
          rw [h1, lt_inv_comm₀ (by positivity) (by positivity), inv_div]
          exact hJ
        have h3 : (1 / (4 / 5 : ℝ)) ^ J ≤ (1 / (4 / 5 : ℝ)) ^ (J + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_succ J)
        have h4 : (2 : ℝ) < (ε / 4) * (1 / (4 / 5 : ℝ)) ^ (J + 1) := by
          have : (ε / 4) * (8 / ε) = 2 := by field_simp [hε.ne']; ring
          nlinarith
        linarith
      have hS_ge1 : (1 : ℝ) ≤ S := Real.one_le_rpow (by norm_num) (by norm_num)
      calc (X : ℝ) = 1 * (X : ℝ) ^ (1 : ℝ) := by rw [one_mul, Real.rpow_one]
        _ ≤ S * (X : ℝ) ^ ((ε / 4) * (1 / (4 / 5 : ℝ)) ^ (J + 1)) :=
            mul_le_mul hS_ge1 (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_ge)
              (by positivity) hS_pos.le
        _ = S * ((X : ℝ) ^ (ε / 4)) ^ ((1 / (4 / 5 : ℝ)) ^ (J + 1)) := by
            rw [← Real.rpow_mul hXpos.le]
        _ ≤ S * ((X : ℝ) ^ (ε / 2) / (6 * S)) ^ ((1 / (4 / 5 : ℝ)) ^ (J + 1)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase (by positivity)) hS_pos.le
    -- 5. Final decay: `4 * A^2 * δ₀^{(1/2)^J} ≤ X^{-α}` eventually!
    have hev5 : ∀ᶠ X : ℕ in Filter.atTop,
        let δ₀ : ℝ := C₁ * ((X : ℝ) ^ (ε / 2) / 2) ^ (-c₀)
        let A : ℝ := 2 + 2 * C₂ * (4 + Real.log (X : ℝ)) * (Real.log (20 / δ₀)) ^ (3 / 2 : ℝ)
        4 * A ^ 2 * δ₀ ^ ((1 / 2 : ℝ) ^ J) ≤ (X : ℝ) ^ (-α) := by
      -- Notice `δ₀ = (C₁ * 2^{c₀}) * X^{-c₀ ε / 2}`, so `δ₀^{(1/2)^J} = K_0 * X^{-2 * β₀}`
      -- where `β₀ = (c₀ ε / 4) * (1/2)^J ≥ α`, leaving `X^{-β₀}` to beat `A^2 = O((log X)^5)`!
      set β₀ : ℝ := (c₀ * ε / 4) * (1 / 2 : ℝ) ^ J
      have hβ₀_pos : 0 < β₀ := by positivity
      have hα_le_β₀ : α ≤ β₀ := min_le_right _ _
      set K₀ : ℝ := (C₁ * (2 : ℝ) ^ c₀) ^ ((1 / 2 : ℝ) ^ J)
      -- Bound `(log X)^5 * X^{-β₀} → 0`
      have hpoly_log : Filter.Tendsto (fun X : ℕ => (Real.log (X : ℝ)) ^ 5 * (X : ℝ) ^ (-β₀)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun u : ℝ => u ^ 5 / Real.exp (β₀ * u)) Filter.atTop (nhds 0) := by
          have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5
          have hcomp := h.comp (Filter.Tendsto.const_mul_atTop hβ₀_pos tendsto_id)
          have hrew : (fun u : ℝ => u ^ 5 / Real.exp (β₀ * u)) =
              fun u => (β₀ ^ 5)⁻¹ * ((β₀ * u) ^ 5 * Real.exp (-(β₀ * u))) := by
            ext u
            rw [mul_pow β₀ u 5, Real.exp_neg, ← mul_assoc, ← mul_assoc,
                inv_mul_cancel₀ (pow_ne_zero 5 hβ₀_pos.ne'), one_mul, div_eq_mul_inv]
          rw [hrew]
          simpa using hcomp.const_mul (β₀ ^ 5)⁻¹
        have h2 := h1.comp hlog_inf
        refine h2.congr' ?_
        filter_upwards [hX_inf.eventually_gt_atTop 0] with X hXpos
        dsimp only [Function.comp_apply]
        rw [Real.rpow_def_of_pos hXpos,
            show Real.log (X : ℝ) * -β₀ = -(β₀ * Real.log (X : ℝ)) by ring,
            Real.exp_neg, div_eq_mul_inv]
      set M_A : ℝ := 2 + 2 * C₂ * 5 * (2 + c₀ * ε / 2) ^ (3 / 2 : ℝ)
      have hMA_pos : 0 < M_A := by positivity
      have hpoly_scaled : Filter.Tendsto
          (fun X : ℕ => 4 * M_A ^ 2 * K₀ * ((Real.log (X : ℝ)) ^ 5 * (X : ℝ) ^ (-β₀)))
          Filter.atTop (nhds 0) := by
        simpa using hpoly_log.const_mul (4 * M_A ^ 2 * K₀)
      have hev_small := hpoly_scaled.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
      filter_upwards [hX_inf.eventually_ge_atTop (Real.exp 2),
        hlog_inf.eventually_ge_atTop (Real.log (20 / C₁) + c₀ * Real.log 2 + 1),
        hev3, hev_small] with X hXe2 hlog_big hδ_half hsmall
      dsimp only
      have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2) hXe2
      have hlogX_ge2 : (2 : ℝ) ≤ Real.log (X : ℝ) := by
        have := Real.log_le_log (Real.exp_pos 2) hXe2
        rwa [Real.log_exp] at this
      set δ₀ : ℝ := C₁ * ((X : ℝ) ^ (ε / 2) / 2) ^ (-c₀)
      set A : ℝ := 2 + 2 * C₂ * (4 + Real.log (X : ℝ)) * (Real.log (20 / δ₀)) ^ (3 / 2 : ℝ)
      have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
      have hδ₀_eq : δ₀ = (C₁ * (2 : ℝ) ^ c₀) * (X : ℝ) ^ (-(c₀ * ε / 2)) := by
        dsimp only [δ₀]
        rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
            ← Real.rpow_neg (by norm_num), neg_neg, ← Real.rpow_mul hXpos.le]
        ring_nf
      have hlog_δ₀ : Real.log (20 / δ₀) ≤ (2 + c₀ * ε / 2) * Real.log (X : ℝ) := by
        rw [hδ₀_eq, Real.log_div (by norm_num) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by linarith) (by positivity),
            Real.log_rpow (by norm_num), Real.log_rpow hXpos]
        have : Real.log (20 / C₁) = Real.log 20 - Real.log C₁ := Real.log_div (by norm_num) (by linarith)
        have hcl2 : 0 ≤ c₀ * Real.log 2 := mul_nonneg hc₀.le (Real.log_nonneg (by norm_num))
        nlinarith
      have hlog_δ₀_nn : 0 ≤ Real.log (20 / δ₀) :=
        Real.log_nonneg (by rw [one_le_div hδ₀_pos]; linarith)
      have hA_le : A ≤ M_A * (Real.log (X : ℝ)) ^ (5 / 2 : ℝ) := by
        have h1 : 4 + Real.log (X : ℝ) ≤ 5 * Real.log (X : ℝ) := by linarith
        have h2 : (Real.log (20 / δ₀)) ^ (3 / 2 : ℝ) ≤
            (2 + c₀ * ε / 2) ^ (3 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (3 / 2 : ℝ) := by
          calc (Real.log (20 / δ₀)) ^ (3 / 2 : ℝ)
              ≤ ((2 + c₀ * ε / 2) * Real.log (X : ℝ)) ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow hlog_δ₀_nn hlog_δ₀ (by norm_num)
            _ = _ := Real.mul_rpow (by positivity) (by linarith)
        have hlog52 : Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (3 / 2 : ℝ) = (Real.log (X : ℝ)) ^ (5 / 2 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (Real.log (X : ℝ))]
          rw [← Real.rpow_add (by linarith)]; congr 1; norm_num
        have hlog52_ge1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ (5 / 2 : ℝ) :=
          Real.one_le_rpow (by linarith) (by norm_num)
        dsimp only [A, M_A]
        have hprod := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C₂)) h2
          (by positivity) (by positivity)
        have hrhs : 2 * C₂ * (5 * Real.log (X : ℝ)) *
              ((2 + c₀ * ε / 2) ^ (3 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (3 / 2 : ℝ)) =
            (2 * C₂ * 5 * (2 + c₀ * ε / 2) ^ (3 / 2 : ℝ)) * (Real.log (X : ℝ)) ^ (5 / 2 : ℝ) := by
          rw [← hlog52]; ring
        nlinarith
      have hA_sq : A ^ 2 ≤ M_A ^ 2 * (Real.log (X : ℝ)) ^ 5 := by
        have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
        calc A ^ 2 ≤ (M_A * (Real.log (X : ℝ)) ^ (5 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ hA_nn hA_le 2
          _ = M_A ^ 2 * ((Real.log (X : ℝ)) ^ (5 / 2 : ℝ)) ^ 2 := mul_pow _ _ _
          _ = M_A ^ 2 * (Real.log (X : ℝ)) ^ 5 := by
              congr 1
              rw [← Real.rpow_natCast ((Real.log (X : ℝ)) ^ (5 / 2 : ℝ)) 2,
                  ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ Real.log (X : ℝ)),
                  ← Real.rpow_natCast (Real.log (X : ℝ)) 5]
              congr 1; norm_num
      have hδ₀_pow : δ₀ ^ ((1 / 2 : ℝ) ^ J) = K₀ * (X : ℝ) ^ (-(2 * β₀)) := by
        rw [hδ₀_eq, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hXpos.le]
        dsimp only [K₀, β₀]; congr 2; ring
      have hX_split : (X : ℝ) ^ (-(2 * β₀)) = (X : ℝ) ^ (-β₀) * (X : ℝ) ^ (-β₀) := by
        rw [← Real.rpow_add hXpos]; congr 1; ring
      have hX_β_le_α : (X : ℝ) ^ (-β₀) ≤ (X : ℝ) ^ (-α) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)])
          (neg_le_neg hα_le_β₀)
      calc 4 * A ^ 2 * δ₀ ^ ((1 / 2 : ℝ) ^ J)
          ≤ 4 * (M_A ^ 2 * (Real.log (X : ℝ)) ^ 5) * (K₀ * (X : ℝ) ^ (-(2 * β₀))) := by
            rw [hδ₀_pow]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_sq (by norm_num)) (by positivity)
        _ = (4 * M_A ^ 2 * K₀ * ((Real.log (X : ℝ)) ^ 5 * (X : ℝ) ^ (-β₀))) * (X : ℝ) ^ (-β₀) := by
            rw [hX_split]; ring
        _ ≤ 1 * (X : ℝ) ^ (-α) :=
            mul_le_mul hsmall hX_β_le_α (by positivity) (by norm_num)
        _ = (X : ℝ) ^ (-α) := one_mul _
    -- Combine all 5 eventualities!
    have hev_all := ((hev1.and hev2).and (hev3.and hev4)).and (hev5.and (Filter.eventually_ge_atTop (4 : ℕ)))
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev_all
    refine ⟨max 2 X₀, le_max_left _ _, fun X hX => ?_⟩
    obtain ⟨⟨⟨⟨hgS, hgW⟩, hR0g⟩, ⟨hδle, hXRJ⟩⟩, ⟨hA5, hX4⟩⟩ := hX₀ X ((le_max_right 2 X₀).trans hX)
    have hX2 : 2 ≤ X := by omega
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    set g₀ : ℝ := (X : ℝ) ^ (ε / 2)
    -- Split `n ∈ Icc 1 X` into `n ≤ ⌊X^{1/2}⌋` (`≤ X^{-1/2}`) and `n > X^{1/2}` (where `n^ε > g₀`!)
    have hsub : (Finset.Icc 1 X).filter (fun n : ℕ => ∀ t : ℕ, (n : ℝ) ^ ε < (Collatz.iter t n : ℝ)) ⊆
        Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ ∪
        (Finset.Icc 1 X).filter (fun n : ℕ => ∀ t : ℕ, g₀ < (Collatz.iter t n : ℝ)) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at hn ⊢
      by_cases hsm : n ≤ ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊
      · exact Or.inl ⟨hn.1.1, hsm⟩
      · right
        refine ⟨hn.1, fun t => ?_⟩
        have hngt : (X : ℝ) ^ (1 / 2 : ℝ) < (n : ℝ) := by
          have := Nat.lt_of_floor_lt (by omega : ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ < n)
          exact this
        have hg_lt : g₀ < (n : ℝ) ^ ε := by
          dsimp only [g₀]
          calc (X : ℝ) ^ (ε / 2) = ((X : ℝ) ^ (1 / 2 : ℝ)) ^ ε := by
                rw [← Real.rpow_mul hXpos.le]; congr 1; ring
            _ < (n : ℝ) ^ ε := Real.rpow_lt_rpow (by positivity) hngt hε
        exact hg_lt.trans (hn.2 t)
    have hcard_le : (((Finset.Icc 1 X).filter (fun n : ℕ => ∀ t : ℕ, (n : ℝ) ^ ε < (Collatz.iter t n : ℝ))).card : ℝ) / (X : ℝ) ≤
        ((Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊).card : ℝ) / (X : ℝ) +
        (((Finset.Icc 1 X).filter (fun n : ℕ => ∀ t : ℕ, g₀ < (Collatz.iter t n : ℝ))).card : ℝ) / (X : ℝ) := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hXpos.le
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hsmall_part : ((Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊).card : ℝ) / (X : ℝ) ≤ (X : ℝ) ^ (-α) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      calc (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℝ) / (X : ℝ)
          ≤ (X : ℝ) ^ (1 / 2 : ℝ) / (X : ℝ) :=
            div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hXpos.le
        _ = (X : ℝ) ^ (-(1 / 2 : ℝ)) := by
            conv_lhs => arg 2; rw [← Real.rpow_one (X : ℝ)]
            rw [← Real.rpow_sub hXpos]; congr 1; norm_num
        _ ≤ (X : ℝ) ^ (-α) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X))
              (neg_le_neg (min_le_left _ _))
    have hbig_part := j_epoch_master_bound_w258 (θ := 4 / 5) (X := X) (J := J)
      (by norm_num) (by norm_num) hc₀ hC₁ hC₂ hWmin hX2 htrans
      hgS hgW hR0g hδle hXRJ
    linarith
  obtain ⟨X₀, hX₀_ge2, hX₀⟩ := hbig_X
  refine ⟨α, max 2 ((X₀ : ℝ) ^ α), hα_pos, by positivity, fun X hX => ?_⟩
  by_cases hge : X₀ ≤ X
  · calc _ ≤ 2 * (X : ℝ) ^ (-α) := hX₀ X hge
      _ ≤ max 2 ((X₀ : ℝ) ^ α) * (X : ℝ) ^ (-α) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hle1 : (((Finset.Icc 1 X).filter (fun n : ℕ => ∀ t : ℕ, (n : ℝ) ^ ε < (Collatz.iter t n : ℝ))).card : ℝ) / (X : ℝ) ≤ 1 := by
      rw [div_le_one hXpos]
      exact_mod_cast ((Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; simp))
    have h1 : (1 : ℝ) ≤ (X₀ : ℝ) ^ α * (X : ℝ) ^ (-α) := by
      rw [Real.rpow_neg hXpos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hXpos α)]
      exact Real.rpow_le_rpow hXpos.le (by exact_mod_cast (by omega : X ≤ X₀)) hα_pos.le
    calc _ ≤ 1 := hle1
      _ ≤ (X₀ : ℝ) ^ α * (X : ℝ) ^ (-α) := h1
      _ ≤ max 2 ((X₀ : ℝ) ^ α) * (X : ℝ) ^ (-α) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Pillar 3, Theorem 2 (`theorem_subpower_natural_density_one`):**
Unconditional sub-power natural density `1` theorem directly on frozen `Collatz.iter` (Wave 257B Thm 1B):
under `∀ k ≥ 1, pairExcess 3 2 k ≤ E_sup`, for EVERY `β > betaStar` (`≈ 0.74880`), the natural density
of `{n ≥ 1 : ∃ t, (Collatz.iter t n : ℝ) ≤ Real.exp ((Real.log n) ^ β)}` equals **`1`**! -/
theorem theorem_subpower_natural_density_one
    {E_sup : ℝ} (hE_nn : 0 ≤ E_sup)
    (hE_sup : ∀ k : ℕ, 1 ≤ k → pairExcess 3 2 k ≤ E_sup) :
    ∀ β : ℝ, betaStar < β →
      Filter.Tendsto
        (fun X : ℕ =>
          (((Finset.Icc 1 X).filter
            (fun n => ∃ t : ℕ, (Collatz.iter t n : ℝ) ≤ Real.exp ((Real.log (n : ℝ)) ^ β))).card : ℝ) /
            (X : ℝ))
        Filter.atTop (nhds 1) := by
  intro β hβ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hth_pos : 0 < theta0 := by linarith [theta0_bounds_w258.1]
  have hth_lt1 : theta0 < 1 := by linarith [theta0_bounds_w258.2]
  -- Step 1: Pick `θ ∈ (theta0, 1)` such that `Real.log 2 / Real.log (2 / θ) < β`
  have hβ_pos : 0 < β := lt_trans (by linarith [theorem_betaStar_bounds.1]) hβ
  have hcont_at : ContinuousAt (fun θ : ℝ => Real.log 2 / Real.log (2 / θ)) theta0 := by
    have h2th : (2 : ℝ) / theta0 ≠ 0 := (div_pos (by norm_num) hth_pos).ne'
    have hlog_ne : Real.log (2 / theta0) ≠ 0 :=
      (Real.log_pos (by rw [one_lt_div hth_pos]; linarith)).ne'
    exact continuousAt_const.div
      ((continuousAt_const.div continuousAt_id hth_pos.ne').log h2th) hlog_ne
  have hval_th0 : Real.log 2 / Real.log (2 / theta0) = betaStar := by
    unfold betaStar theta0; congr 2; ring
  have hev_θ : ∀ᶠ θ in nhdsWithin theta0 (Set.Ioi theta0),
      Real.log 2 / Real.log (2 / θ) < β ∧ θ < 1 := by
    have h1 : ∀ᶠ θ in nhds theta0, Real.log 2 / Real.log (2 / θ) < β :=
      hcont_at.tendsto.eventually (gt_mem_nhds (by rwa [hval_th0]))
    have h2 : ∀ᶠ θ in nhds theta0, θ < 1 := gt_mem_nhds hth_lt1
    exact nhdsWithin_le_nhds (h1.and h2)
  obtain ⟨θ, ⟨hβ_θ, hθ_hi⟩, hθ_lo⟩ := (hev_θ.and self_mem_nhdsWithin).exists
  change theta0 < θ at hθ_lo
  have hθ_pos : 0 < θ := lt_trans hth_pos hθ_lo
  have h1mθ_pos : 0 < 1 - θ := by linarith
  have hlog_invθ_pos : 0 < Real.log (1 / θ) := Real.log_pos ((one_lt_div hθ_pos).mpr hθ_hi)
  have hlog_2θ_pos : 0 < Real.log (2 / θ) := Real.log_pos (by rw [one_lt_div hθ_pos]; linarith)
  -- If `β ≥ 1`, replace `β` by `β' = min β ((1 + betaStar)/2)`? Even simpler:
  -- if `β ≥ 1`, `exp((log n)^β) ≥ exp(log n) = n`, so `t = 0` already works for ALL `n ≥ 1`!
  by_cases hβ1 : 1 ≤ β
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with X hX
    have hall : (Finset.Icc 1 X).filter
        (fun n => ∃ t : ℕ, (Collatz.iter t n : ℝ) ≤ Real.exp ((Real.log (n : ℝ)) ^ β)) =
        Finset.Icc 1 X := by
      rw [Finset.filter_eq_self]
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      by_cases hne1 : n = 1
      · subst hne1
        refine ⟨0, ?_⟩
        simp [Collatz.iter, Real.log_one, Real.zero_rpow hβ_pos.ne']
      · by_cases hne2 : n = 2
        · subst hne2
          refine ⟨1, ?_⟩
          simp only [Collatz.iter, Collatz.step]
          norm_num
          exact Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _
        · refine ⟨0, ?_⟩
          simp only [Collatz.iter]
          have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
          have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
            have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
            have := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ (n : ℝ))
            rwa [Real.log_exp] at this
          calc (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hnpos).symm
            _ ≤ Real.exp ((Real.log (n : ℝ)) ^ β) := Real.exp_le_exp.mpr (by
                conv_lhs => rw [← Real.rpow_one (Real.log (n : ℝ))]
                exact Real.rpow_le_rpow_of_exponent_le hlog1 hβ1)
    rw [hall, Nat.card_Icc, Nat.add_sub_cancel]
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    exact (div_self hXpos.ne').symm
  · push Not at hβ1
    -- Here `betaStar < β < 1` and `Real.log 2 / Real.log (2 / θ) < β < 1`!
    -- Step 2: Obtain one-epoch transfer constants for `θ`
    obtain ⟨c₀, C₁, C₂, W_min, hc₀, hC₁, hC₂, hWmin, htrans⟩ :=
      one_epoch_transfer_w258 hE_nn hE_sup hθ_lo hθ_hi
    set S : ℝ := (3 : ℝ) ^ (1 / (1 - θ))
    have hS_pos : 0 < S := Real.rpow_pos_of_pos (by norm_num) _
    -- Key positive exponent `γ := β - (1 - β) * (Real.log 2 / Real.log (1 / θ)) > 0`!
    set ρ : ℝ := Real.log 2 / Real.log (1 / θ)
    have hρ_pos : 0 < ρ := div_pos hlog2 hlog_invθ_pos
    set γ : ℝ := β - (1 - β) * ρ
    have hγ_pos : 0 < γ := by
      have hlog_add : Real.log (2 / θ) = Real.log 2 + Real.log (1 / θ) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
      have h1 : Real.log 2 < β * (Real.log 2 + Real.log (1 / θ)) := by
        rw [div_lt_iff₀ hlog_2θ_pos, hlog_add] at hβ_θ; exact hβ_θ
      dsimp only [γ, ρ]
      have h2 := div_lt_div_of_pos_right h1 hlog_invθ_pos
      have h3 : β * (Real.log 2 + Real.log (1 / θ)) / Real.log (1 / θ) =
          β * (Real.log 2 / Real.log (1 / θ)) + β := by
        field_simp [hlog_invθ_pos.ne']
      linarith
    -- Reduce tending to `1` to showing the bad fraction tends to `0`
    have hbad_zero : Filter.Tendsto
        (fun X : ℕ =>
          (((Finset.Icc 1 X).filter
            (fun n : ℕ => ∀ t : ℕ, Real.exp ((Real.log (n : ℝ)) ^ β) < (Collatz.iter t n : ℝ))).card : ℝ) /
            (X : ℝ))
        Filter.atTop (nhds 0) := by
      -- For `X` large, set `g₀(X) := Real.exp (2^{-β} * (Real.log X)^β)` and
      -- `J(X) := ⌈Real.log (2 * Real.log X / (2^{-β} * (Real.log X)^β)) / Real.log (1 / θ)⌉₊`!
      set κ : ℝ := (2 : ℝ) ^ (-β)
      have hκ_pos : 0 < κ := Real.rpow_pos_of_pos (by norm_num) _
      let g₀ : ℕ → ℝ := fun X => Real.exp (κ * (Real.log (X : ℝ)) ^ β)
      let Jfn : ℕ → ℕ := fun X =>
        ⌈Real.log (2 * (Real.log (X : ℝ)) ^ (1 - β) / κ) / Real.log (1 / θ)⌉₊
      have hlog_inf : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have hX_inf : Filter.Tendsto (fun X : ℕ => (X : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop
      have hlogβ_inf : Filter.Tendsto (fun X : ℕ => (Real.log (X : ℝ)) ^ β) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop hβ_pos).comp hlog_inf
      have hlog1mβ_inf : Filter.Tendsto (fun X : ℕ => (Real.log (X : ℝ)) ^ (1 - β)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by linarith : 0 < 1 - β)).comp hlog_inf
      have hg₀_inf : Filter.Tendsto g₀ Filter.atTop Filter.atTop :=
        Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hκ_pos hlogβ_inf)
      -- Upper bound function `U(X) := X^{-1/2} + 4 * M_A^2 * (log X)^5 * exp(-c_γ * (log X)^γ)` → 0!
      set c_γ : ℝ := (c₀ * κ / 4) * (2 / κ) ^ (-ρ)
      have hcγ_pos : 0 < c_γ := by positivity
      set M_A : ℝ := 2 + 2 * C₂ * 5 * (2 + c₀) ^ (3 / 2 : ℝ)
      have hU_zero : Filter.Tendsto
          (fun X : ℕ => (X : ℝ) ^ (-(1 / 2 : ℝ)) +
            4 * M_A ^ 2 * (Real.log (X : ℝ)) ^ 5 * Real.exp (-(c_γ * (Real.log (X : ℝ)) ^ γ)))
          Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun X : ℕ => (X : ℝ) ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds 0) :=
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hX_inf
        have h2 : Filter.Tendsto
            (fun X : ℕ => (Real.log (X : ℝ)) ^ 5 * Real.exp (-(c_γ * (Real.log (X : ℝ)) ^ γ)))
            Filter.atTop (nhds 0) := by
          -- Substitute `u = (log X)^γ → ∞`; then `(log X)^5 = u^{5/γ} ≤ u^{⌈5/γ⌉₊}`!
          set N5 : ℕ := ⌈(5 : ℝ) / γ⌉₊
          have hN5_ge : (5 : ℝ) / γ ≤ (N5 : ℝ) := Nat.le_ceil _
          have hcore : Filter.Tendsto (fun u : ℝ => u ^ N5 * Real.exp (-(c_γ * u))) Filter.atTop (nhds 0) := by
            have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N5).comp
              (Filter.Tendsto.const_mul_atTop hcγ_pos tendsto_id)
            have hrew : (fun u : ℝ => u ^ N5 * Real.exp (-(c_γ * u))) =
                fun u => (c_γ ^ N5)⁻¹ * ((c_γ * u) ^ N5 * Real.exp (-(c_γ * u))) := by
              ext u
              rw [mul_pow c_γ u N5, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero N5 hcγ_pos.ne'), one_mul]
            rw [hrew]
            simpa using h.const_mul (c_γ ^ N5)⁻¹
          have hu_inf : Filter.Tendsto (fun X : ℕ => (Real.log (X : ℝ)) ^ γ) Filter.atTop Filter.atTop :=
            (tendsto_rpow_atTop hγ_pos).comp hlog_inf
          refine squeeze_zero' ?_ ?_ (hcore.comp hu_inf)
          · filter_upwards [hlog_inf.eventually_ge_atTop 1] with X hlog1
            exact mul_nonneg (pow_nonneg (by linarith) 5) (Real.exp_pos _).le
          · filter_upwards [hlog_inf.eventually_ge_atTop 1] with X hlog1
            dsimp only [Function.comp_apply]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have h5le : (5 : ℝ) ≤ γ * (N5 : ℝ) := (div_le_iff₀ hγ_pos).mp hN5_ge |>.trans_eq (mul_comm _ _)
            calc (Real.log (X : ℝ)) ^ (5 : ℕ) = (Real.log (X : ℝ)) ^ (5 : ℝ) := (Real.rpow_natCast _ 5).symm
              _ ≤ (Real.log (X : ℝ)) ^ (γ * (N5 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hlog1 h5le
              _ = ((Real.log (X : ℝ)) ^ γ) ^ N5 := by
                  rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
        have h3 := h2.const_mul (4 * M_A ^ 2)
        rw [mul_zero] at h3
        simpa [mul_assoc] using h1.add h3
      -- Now prove pointwise eventual upper bound by `U(X)`!
      refine squeeze_zero' ?_ ?_ hU_zero
      · filter_upwards [Filter.eventually_ge_atTop 1] with X _
        exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · -- Collect eventual conditions for `X` large
        have hev_gS : ∀ᶠ X : ℕ in Filter.atTop, 12 * S ≤ g₀ X ∧ 2 * W_min ≤ g₀ X :=
          (hg₀_inf.eventually_ge_atTop (12 * S)).and (hg₀_inf.eventually_ge_atTop (2 * W_min))
        have hev_R0g : ∀ᶠ X : ℕ in Filter.atTop,
            g₀ X / 2 ≤ S * (g₀ X / (6 * S)) ^ (1 / θ) := by
          have hexp_pos : 0 < 1 / θ - 1 := by
            have : (1 : ℝ) < 1 / θ := (one_lt_div hθ_pos).mpr hθ_hi
            linarith
          have hpow_inf : Filter.Tendsto (fun X : ℕ => (g₀ X) ^ (1 / θ - 1)) Filter.atTop Filter.atTop :=
            (tendsto_rpow_atTop hexp_pos).comp hg₀_inf
          filter_upwards [hg₀_inf.eventually_gt_atTop 0,
            hpow_inf.eventually_ge_atTop ((6 * S) ^ (1 / θ) / (2 * S))] with X hg_pos hbig
          rw [Real.div_rpow hg_pos.le (by positivity)]
          have hsplit : (g₀ X) ^ (1 / θ) = g₀ X * (g₀ X) ^ (1 / θ - 1) := by
            conv_rhs => arg 1; rw [← Real.rpow_one (g₀ X)]
            rw [← Real.rpow_add hg_pos]; congr 1; ring
          rw [hsplit]
          have h1 : (6 * S) ^ (1 / θ) ≤ (g₀ X) ^ (1 / θ - 1) * (2 * S) :=
            (div_le_iff₀ (by positivity)).mp hbig
          rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith
        have hev_δle : ∀ᶠ X : ℕ in Filter.atTop, C₁ * (g₀ X / 2) ^ (-c₀) ≤ 1 / 2 := by
          have h0 : Filter.Tendsto (fun X : ℕ => (g₀ X / 2) ^ (-c₀)) Filter.atTop (nhds 0) :=
            (tendsto_rpow_neg_atTop hc₀).comp (Filter.Tendsto.atTop_div_const (by norm_num) hg₀_inf)
          have h1 := h0.const_mul C₁
          rw [mul_zero] at h1
          exact h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
        have hev_log_big : ∀ᶠ X : ℕ in Filter.atTop,
            Real.log (6 * S) ≤ (κ / 2) * (Real.log (X : ℝ)) ^ β ∧
            Real.log (C₁ * (2 : ℝ) ^ c₀) ≤ (c₀ * κ / 2) * (Real.log (X : ℝ)) ^ β ∧
            Real.log (20 / C₁) + c₀ * Real.log 2 ≤ Real.log (X : ℝ) ∧
            1 ≤ 2 * (Real.log (X : ℝ)) ^ (1 - β) / κ ∧
            (Real.exp 2 : ℝ) ≤ (X : ℝ) := by
          have h1 := (Filter.Tendsto.const_mul_atTop (by positivity : 0 < κ / 2) hlogβ_inf).eventually_ge_atTop (Real.log (6 * S))
          have h2 := (Filter.Tendsto.const_mul_atTop (by positivity : 0 < c₀ * κ / 2) hlogβ_inf).eventually_ge_atTop (Real.log (C₁ * (2 : ℝ) ^ c₀))
          have h3 := hlog_inf.eventually_ge_atTop (Real.log (20 / C₁) + c₀ * Real.log 2)
          have h4 := ((Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hlog1mβ_inf).atTop_div_const hκ_pos).eventually_ge_atTop 1
          have h5 := hX_inf.eventually_ge_atTop (Real.exp 2)
          exact ((h1.and h2).and (h3.and h4)).and h5 |>.mono fun X h => ⟨h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2, h.2⟩
        filter_upwards [hev_gS, hev_R0g, hev_δle, hev_log_big, Filter.eventually_ge_atTop (4 : ℕ)] with
          X ⟨hgS, hgW⟩ hR0g hδle ⟨hlog6S, hlogC1, hlog20, harg1, hXe2⟩ hX4
        have hX2 : 2 ≤ X := by omega
        have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
        have hlogX_ge2 : (2 : ℝ) ≤ Real.log (X : ℝ) := by
          have := Real.log_le_log (Real.exp_pos 2) hXe2
          rwa [Real.log_exp] at this
        have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
        -- Check `X ≤ R (Jfn X)`:
        have hXRJ : (X : ℝ) ≤ S * (g₀ X / (6 * S)) ^ ((1 / θ) ^ (Jfn X + 1)) := by
          have hlog_base : (κ / 2) * (Real.log (X : ℝ)) ^ β ≤ Real.log (g₀ X / (6 * S)) := by
            dsimp only [g₀]
            rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp]
            linarith
          have hinvθ_J : 2 * (Real.log (X : ℝ)) ^ (1 - β) / κ ≤ (1 / θ) ^ (Jfn X) := by
            have hceil : Real.log (2 * (Real.log (X : ℝ)) ^ (1 - β) / κ) / Real.log (1 / θ) ≤ (Jfn X : ℝ) :=
              Nat.le_ceil _
            have hmul : Real.log (2 * (Real.log (X : ℝ)) ^ (1 - β) / κ) ≤ (Jfn X : ℝ) * Real.log (1 / θ) :=
              (div_le_iff₀ hlog_invθ_pos).mp hceil
            calc 2 * (Real.log (X : ℝ)) ^ (1 - β) / κ
                = Real.exp (Real.log (2 * (Real.log (X : ℝ)) ^ (1 - β) / κ)) := (Real.exp_log (by linarith)).symm
              _ ≤ Real.exp ((Jfn X : ℝ) * Real.log (1 / θ)) := Real.exp_le_exp.mpr hmul
              _ = (1 / θ) ^ (Jfn X) := by
                  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; ring_nf
          have hinvθ_J1 : (1 / θ) ^ (Jfn X) ≤ (1 / θ) ^ (Jfn X + 1) :=
            pow_le_pow_right₀ ((one_le_div hθ_pos).mpr hθ_hi.le) (Nat.le_succ _)
          have hprod_ge : Real.log (X : ℝ) ≤ ((1 / θ) ^ (Jfn X + 1)) * Real.log (g₀ X / (6 * S)) := by
            have hmul := mul_le_mul (hinvθ_J.trans hinvθ_J1) hlog_base (by positivity) (by positivity)
            have hlhs : (2 * (Real.log (X : ℝ)) ^ (1 - β) / κ) * ((κ / 2) * (Real.log (X : ℝ)) ^ β) =
                Real.log (X : ℝ) := by
              have hadd : (Real.log (X : ℝ)) ^ (1 - β) * (Real.log (X : ℝ)) ^ β = Real.log (X : ℝ) := by
                rw [← Real.rpow_add hlogX_pos, sub_add_cancel, Real.rpow_one]
              calc (2 * (Real.log (X : ℝ)) ^ (1 - β) / κ) * ((κ / 2) * (Real.log (X : ℝ)) ^ β)
                  = (2 / κ * (κ / 2)) * ((Real.log (X : ℝ)) ^ (1 - β) * (Real.log (X : ℝ)) ^ β) := by ring
                _ = 1 * Real.log (X : ℝ) := by rw [hadd]; field_simp [hκ_pos.ne']
                _ = Real.log (X : ℝ) := one_mul _
            linarith
          have hS_ge1 : (1 : ℝ) ≤ S := Real.one_le_rpow (by norm_num) (by positivity)
          have hbase_pos : 0 < g₀ X / (6 * S) := by dsimp only [g₀]; positivity
          calc (X : ℝ) = 1 * Real.exp (Real.log (X : ℝ)) := by rw [one_mul, Real.exp_log hXpos]
            _ ≤ S * Real.exp (((1 / θ) ^ (Jfn X + 1)) * Real.log (g₀ X / (6 * S))) :=
                mul_le_mul hS_ge1 (Real.exp_le_exp.mpr hprod_ge) (Real.exp_pos _).le hS_pos.le
            _ = S * (g₀ X / (6 * S)) ^ ((1 / θ) ^ (Jfn X + 1)) := by
                rw [Real.rpow_def_of_pos hbase_pos, mul_comm (Real.log _)]
        -- Split `n ∈ Icc 1 X` at `⌊X^{1/2}⌋`
        have hsub : (Finset.Icc 1 X).filter
            (fun n : ℕ => ∀ t : ℕ, Real.exp ((Real.log (n : ℝ)) ^ β) < (Collatz.iter t n : ℝ)) ⊆
            Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ ∪
            (Finset.Icc 1 X).filter (fun n : ℕ => ∀ t : ℕ, g₀ X < (Collatz.iter t n : ℝ)) := by
          intro n hn
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at hn ⊢
          by_cases hsm : n ≤ ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊
          · exact Or.inl ⟨hn.1.1, hsm⟩
          · right
            refine ⟨hn.1, fun t => ?_⟩
            have hngt : (X : ℝ) ^ (1 / 2 : ℝ) < (n : ℝ) :=
              Nat.lt_of_floor_lt (by omega : ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ < n)
            have hlogn_gt : (1 / 2 : ℝ) * Real.log (X : ℝ) < Real.log (n : ℝ) := by
              have h := Real.log_lt_log (by positivity) hngt
              rwa [Real.log_rpow hXpos] at h
            have hpow_gt : κ * (Real.log (X : ℝ)) ^ β < (Real.log (n : ℝ)) ^ β := by
              have h1 : ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ β < (Real.log (n : ℝ)) ^ β :=
                Real.rpow_lt_rpow (by positivity) hlogn_gt hβ_pos
              rw [Real.mul_rpow (by norm_num) hlogX_pos.le, one_div, Real.inv_rpow (by norm_num),
                  ← Real.rpow_neg (by norm_num)] at h1
              exact h1
            exact (Real.exp_lt_exp.mpr hpow_gt).trans (hn.2 t)
        have hcard_le : (((Finset.Icc 1 X).filter
            (fun n : ℕ => ∀ t : ℕ, Real.exp ((Real.log (n : ℝ)) ^ β) < (Collatz.iter t n : ℝ))).card : ℝ) / (X : ℝ) ≤
            (X : ℝ) ^ (-(1 / 2 : ℝ)) +
            (((Finset.Icc 1 X).filter (fun n : ℕ => ∀ t : ℕ, g₀ X < (Collatz.iter t n : ℝ))).card : ℝ) / (X : ℝ) := by
          have h1 : (((Finset.Icc 1 X).filter
              (fun n : ℕ => ∀ t : ℕ, Real.exp ((Real.log (n : ℝ)) ^ β) < (Collatz.iter t n : ℝ))).card : ℝ) / (X : ℝ) ≤
              ((Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊).card : ℝ) / (X : ℝ) +
              (((Finset.Icc 1 X).filter (fun n : ℕ => ∀ t : ℕ, g₀ X < (Collatz.iter t n : ℝ))).card : ℝ) / (X : ℝ) := by
            rw [← add_div]
            refine div_le_div_of_nonneg_right ?_ hXpos.le
            exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have h2 : ((Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊).card : ℝ) / (X : ℝ) ≤ (X : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [Nat.card_Icc, Nat.add_sub_cancel]
            calc (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℝ) / (X : ℝ)
                ≤ (X : ℝ) ^ (1 / 2 : ℝ) / (X : ℝ) :=
                  div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hXpos.le
              _ = (X : ℝ) ^ (-(1 / 2 : ℝ)) := by
                  conv_lhs => arg 2; rw [← Real.rpow_one (X : ℝ)]
                  rw [← Real.rpow_sub hXpos]; congr 1; norm_num
          linarith
        -- Apply `j_epoch_master_bound_w258`!
        have hmaster := j_epoch_master_bound_w258 (θ := θ) (g₀ := g₀ X) (X := X) (J := Jfn X)
          hθ_pos hθ_hi hc₀ hC₁ hC₂ hWmin hX2 htrans hgS hgW hR0g hδle hXRJ
        dsimp only at hmaster
        set δ₀ : ℝ := C₁ * (g₀ X / 2) ^ (-c₀)
        set A : ℝ := 2 + 2 * C₂ * (4 + Real.log (X : ℝ)) * (Real.log (20 / δ₀)) ^ (3 / 2 : ℝ)
        -- Bound `A^2 ≤ M_A^2 * (log X)^5`
        have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀, g₀]; positivity
        have hδ₀_eq : δ₀ = (C₁ * (2 : ℝ) ^ c₀) * Real.exp (-(c₀ * κ * (Real.log (X : ℝ)) ^ β)) := by
          dsimp only [δ₀, g₀]
          rw [Real.div_rpow (Real.exp_pos _).le (by norm_num), div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num), neg_neg, ← Real.exp_mul]
          ring_nf
        have hlog20_nn : 0 ≤ Real.log (20 / δ₀) :=
          Real.log_nonneg (by rw [one_le_div hδ₀_pos]; linarith)
        have hlog_δ₀ : Real.log (20 / δ₀) ≤ (2 + c₀) * Real.log (X : ℝ) := by
          rw [hδ₀_eq, Real.log_div (by norm_num) (by positivity),
              Real.log_mul (by positivity) (Real.exp_pos _).ne',
              Real.log_mul (by linarith) (by positivity),
              Real.log_rpow (by norm_num), Real.log_exp]
          have hdiv : Real.log (20 / C₁) = Real.log 20 - Real.log C₁ := Real.log_div (by norm_num) (by linarith)
          have hκ_le1 : κ ≤ 1 := by
            dsimp only [κ]
            calc (2 : ℝ) ^ (-β) ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 1 := Real.rpow_zero _
          have hlogβ_le : (Real.log (X : ℝ)) ^ β ≤ Real.log (X : ℝ) := by
            conv_rhs => rw [← Real.rpow_one (Real.log (X : ℝ))]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) hβ1.le
          have hck : c₀ * κ * (Real.log (X : ℝ)) ^ β ≤ c₀ * Real.log (X : ℝ) := by
            have : κ * (Real.log (X : ℝ)) ^ β ≤ 1 * Real.log (X : ℝ) :=
              mul_le_mul hκ_le1 hlogβ_le (by positivity) (by norm_num)
            nlinarith
          nlinarith
        have hA_sq : A ^ 2 ≤ M_A ^ 2 * (Real.log (X : ℝ)) ^ 5 := by
          have hA_le : A ≤ M_A * (Real.log (X : ℝ)) ^ (5 / 2 : ℝ) := by
            have h1 : 4 + Real.log (X : ℝ) ≤ 5 * Real.log (X : ℝ) := by linarith
            have h2 : (Real.log (20 / δ₀)) ^ (3 / 2 : ℝ) ≤
                (2 + c₀) ^ (3 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (3 / 2 : ℝ) := by
              calc (Real.log (20 / δ₀)) ^ (3 / 2 : ℝ)
                  ≤ ((2 + c₀) * Real.log (X : ℝ)) ^ (3 / 2 : ℝ) :=
                    Real.rpow_le_rpow hlog20_nn hlog_δ₀ (by norm_num)
                _ = _ := Real.mul_rpow (by positivity) hlogX_pos.le
            have hlog52 : Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (3 / 2 : ℝ) = (Real.log (X : ℝ)) ^ (5 / 2 : ℝ) := by
              conv_lhs => arg 1; rw [← Real.rpow_one (Real.log (X : ℝ))]
              rw [← Real.rpow_add hlogX_pos]; congr 1; norm_num
            have hlog52_ge1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ (5 / 2 : ℝ) :=
              Real.one_le_rpow (by linarith) (by norm_num)
            dsimp only [A, M_A]
            have hprod := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C₂)) h2
              (by positivity) (by positivity)
            have hrhs : 2 * C₂ * (5 * Real.log (X : ℝ)) * ((2 + c₀) ^ (3 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (3 / 2 : ℝ)) =
                (2 * C₂ * 5 * (2 + c₀) ^ (3 / 2 : ℝ)) * (Real.log (X : ℝ)) ^ (5 / 2 : ℝ) := by
              rw [← hlog52]; ring
            nlinarith
          have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
          calc A ^ 2 ≤ (M_A * (Real.log (X : ℝ)) ^ (5 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ hA_nn hA_le 2
            _ = M_A ^ 2 * ((Real.log (X : ℝ)) ^ (5 / 2 : ℝ)) ^ 2 := mul_pow _ _ _
            _ = M_A ^ 2 * (Real.log (X : ℝ)) ^ 5 := by
                congr 1
                rw [← Real.rpow_natCast ((Real.log (X : ℝ)) ^ (5 / 2 : ℝ)) 2,
                    ← Real.rpow_mul hlogX_pos.le, ← Real.rpow_natCast (Real.log (X : ℝ)) 5]
                congr 1; norm_num
        -- Bound `δ₀ ^ ((1/2)^{Jfn X}) ≤ Real.exp (-(c_γ * (Real.log X)^γ))`!
        have hδ₀_le_exp : δ₀ ≤ Real.exp (-((c₀ * κ / 2) * (Real.log (X : ℝ)) ^ β)) := by
          rw [hδ₀_eq]
          have hC1_le : C₁ * (2 : ℝ) ^ c₀ ≤ Real.exp ((c₀ * κ / 2) * (Real.log (X : ℝ)) ^ β) := by
            have := Real.exp_le_exp.mpr hlogC1
            rwa [Real.exp_log (by positivity)] at this
          calc (C₁ * (2 : ℝ) ^ c₀) * Real.exp (-(c₀ * κ * (Real.log (X : ℝ)) ^ β))
              ≤ Real.exp ((c₀ * κ / 2) * (Real.log (X : ℝ)) ^ β) *
                  Real.exp (-(c₀ * κ * (Real.log (X : ℝ)) ^ β)) :=
                mul_le_mul_of_nonneg_right hC1_le (Real.exp_pos _).le
            _ = Real.exp (-((c₀ * κ / 2) * (Real.log (X : ℝ)) ^ β)) := by
                rw [← Real.exp_add]; congr 1; ring
        have hhalfJ_ge : (1 / 2 : ℝ) * (2 / κ) ^ (-ρ) * (Real.log (X : ℝ)) ^ (-((1 - β) * ρ)) ≤
            (1 / 2 : ℝ) ^ (Jfn X) := by
          have hJ_lt : (Jfn X : ℝ) < Real.log (2 * (Real.log (X : ℝ)) ^ (1 - β) / κ) / Real.log (1 / θ) + 1 := by
            have hnn : 0 ≤ Real.log (2 * (Real.log (X : ℝ)) ^ (1 - β) / κ) / Real.log (1 / θ) :=
              div_nonneg (Real.log_nonneg harg1) hlog_invθ_pos.le
            exact Nat.ceil_lt_add_one hnn
          have h2J_le : (2 : ℝ) ^ (Jfn X) ≤ 2 * (2 * (Real.log (X : ℝ)) ^ (1 - β) / κ) ^ ρ := by
            have hmul : (Jfn X : ℝ) * Real.log 2 ≤
                Real.log 2 + ρ * Real.log (2 * (Real.log (X : ℝ)) ^ (1 - β) / κ) := by
              have h1 := mul_le_mul_of_nonneg_right hJ_lt.le hlog2.le
              dsimp only [ρ]
              have h2 : Real.log (2 * (Real.log (X : ℝ)) ^ (1 - β) / κ) / Real.log (1 / θ) * Real.log 2 =
                  (Real.log 2 / Real.log (1 / θ)) * Real.log (2 * (Real.log (X : ℝ)) ^ (1 - β) / κ) := by ring
              linarith
            calc (2 : ℝ) ^ (Jfn X) = Real.exp ((Jfn X : ℝ) * Real.log 2) := by
                  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
              _ ≤ Real.exp (Real.log 2 + ρ * Real.log (2 * (Real.log (X : ℝ)) ^ (1 - β) / κ)) :=
                  Real.exp_le_exp.mpr hmul
              _ = 2 * (2 * (Real.log (X : ℝ)) ^ (1 - β) / κ) ^ ρ := by
                  rw [Real.exp_add, Real.exp_log (by norm_num)]
                  congr 1
                  rw [Real.rpow_def_of_pos (x := 2 * (Real.log (X : ℝ)) ^ (1 - β) / κ) (by linarith), mul_comm ρ]
          have hinv := inv_anti₀ (by positivity) h2J_le
          rw [← inv_pow, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num] at hinv
          refine le_trans ?_ hinv
          have hsplit : 2 * (Real.log (X : ℝ)) ^ (1 - β) / κ = (2 / κ) * (Real.log (X : ℝ)) ^ (1 - β) := by ring
          rw [hsplit, Real.mul_rpow (by positivity) (by positivity), mul_inv, mul_inv,
              ← Real.rpow_neg (by positivity), ← Real.rpow_neg (by positivity),
              ← Real.rpow_mul hlogX_pos.le, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← mul_assoc]
          exact le_of_eq (by congr 2; ring)
        have hδ₀_pow : δ₀ ^ ((1 / 2 : ℝ) ^ (Jfn X)) ≤
            Real.exp (-(c_γ * (Real.log (X : ℝ)) ^ γ)) := by
          calc δ₀ ^ ((1 / 2 : ℝ) ^ (Jfn X))
              ≤ (Real.exp (-((c₀ * κ / 2) * (Real.log (X : ℝ)) ^ β))) ^ ((1 / 2 : ℝ) ^ (Jfn X)) :=
                Real.rpow_le_rpow hδ₀_pos.le hδ₀_le_exp (by positivity)
            _ = Real.exp (-(((c₀ * κ / 2) * (Real.log (X : ℝ)) ^ β) * (1 / 2 : ℝ) ^ (Jfn X))) := by
                rw [← Real.exp_mul]; congr 1; ring
            _ ≤ Real.exp (-(c_γ * (Real.log (X : ℝ)) ^ γ)) := by
                refine Real.exp_le_exp.mpr (neg_le_neg ?_)
                have h1 := mul_le_mul_of_nonneg_left hhalfJ_ge (by positivity : 0 ≤ (c₀ * κ / 2) * (Real.log (X : ℝ)) ^ β)
                refine le_trans ?_ h1
                have hpow_add : (Real.log (X : ℝ)) ^ β * (Real.log (X : ℝ)) ^ (-((1 - β) * ρ)) =
                    (Real.log (X : ℝ)) ^ γ := by
                  rw [← Real.rpow_add hlogX_pos]
                  exact congrArg (Real.log (X : ℝ) ^ ·) (by dsimp only [γ]; ring)
                dsimp only [c_γ]
                rw [← hpow_add]
                exact le_of_eq (by ring)
        have h4master : 4 * A ^ 2 * δ₀ ^ ((1 / 2 : ℝ) ^ (Jfn X)) ≤
            4 * M_A ^ 2 * (Real.log (X : ℝ)) ^ 5 * Real.exp (-(c_γ * (Real.log (X : ℝ)) ^ γ)) := by
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hA_sq (by norm_num : (0 : ℝ) ≤ 4)) hδ₀_pow
            (by positivity) (by positivity)
          linarith
        linarith
    -- Convert `bad_frac → 0` to `good_frac = 1 - bad_frac → 1`!
    have h1_sub : Filter.Tendsto
        (fun X : ℕ => 1 - (((Finset.Icc 1 X).filter
          (fun n : ℕ => ∀ t : ℕ, Real.exp ((Real.log (n : ℝ)) ^ β) < (Collatz.iter t n : ℝ))).card : ℝ) / (X : ℝ))
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hbad_zero
    refine h1_sub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with X hX1
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hcomp : ((Finset.Icc 1 X).filter
          (fun n : ℕ => ∃ t : ℕ, (Collatz.iter t n : ℝ) ≤ Real.exp ((Real.log (n : ℝ)) ^ β))).card +
        ((Finset.Icc 1 X).filter
          (fun n : ℕ => ∀ t : ℕ, Real.exp ((Real.log (n : ℝ)) ^ β) < (Collatz.iter t n : ℝ))).card = X := by
      have hdisj : Disjoint
          ((Finset.Icc 1 X).filter
            (fun n : ℕ => ∃ t : ℕ, (Collatz.iter t n : ℝ) ≤ Real.exp ((Real.log (n : ℝ)) ^ β)))
          ((Finset.Icc 1 X).filter
            (fun n : ℕ => ∀ t : ℕ, Real.exp ((Real.log (n : ℝ)) ^ β) < (Collatz.iter t n : ℝ))) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        simp only [Finset.mem_filter] at h1 h2
        obtain ⟨t, ht⟩ := h1.2
        linarith [h2.2 t]
      have hunion :
          ((Finset.Icc 1 X).filter
            (fun n : ℕ => ∃ t : ℕ, (Collatz.iter t n : ℝ) ≤ Real.exp ((Real.log (n : ℝ)) ^ β))) ∪
          ((Finset.Icc 1 X).filter
            (fun n : ℕ => ∀ t : ℕ, Real.exp ((Real.log (n : ℝ)) ^ β) < (Collatz.iter t n : ℝ))) =
          Finset.Icc 1 X := by
        ext n
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases hex : ∃ t : ℕ, (Collatz.iter t n : ℝ) ≤ Real.exp ((Real.log (n : ℝ)) ^ β)
          · exact Or.inl ⟨h, hex⟩
          · push Not at hex; exact Or.inr ⟨h, hex⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Icc]; simp
    have hcomp_real : (((Finset.Icc 1 X).filter
          (fun n : ℕ => ∃ t : ℕ, (Collatz.iter t n : ℝ) ≤ Real.exp ((Real.log (n : ℝ)) ^ β))).card : ℝ) +
        (((Finset.Icc 1 X).filter
          (fun n : ℕ => ∀ t : ℕ, Real.exp ((Real.log (n : ℝ)) ^ β) < (Collatz.iter t n : ℝ))).card : ℝ) = (X : ℝ) := by
      exact_mod_cast hcomp
    field_simp [hXpos.ne']; linarith

end Pillar3PowerSavingAndSubPowerNatDensity

end Collatz.Wave258.SubPowerNatDensityAndExactGoldieConstant
