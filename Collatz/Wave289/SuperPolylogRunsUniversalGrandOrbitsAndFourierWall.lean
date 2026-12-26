import Collatz.Statement
import Collatz.Wave243.SpitzerNonDippingFloor
import Collatz.Wave250.UnconditionalLowerNatDensityB1Pos
import Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt
import Collatz.Wave280.SuperPowerLawBasinOneSOL4of6AndComplementaryFME
import Collatz.Wave285.CoalescenceGInfSlidingSplitHenselAndQ3Uniqueness
import Collatz.Wave286.PrimeTaoGlobalLimitLawsComponentCountAndFourfoldQ3
import Collatz.Wave288.HistoricSubExpBasinOneShortIntervalCollapseAndAP
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Wave 289: Super-Polylogarithmic Equal-Stopping-Time Runs, Exact `3`-Smooth Shift Law,
# Multivariate Jacobian Bitwise Hensel Independence, Universal Grand-Orbit & Tail-Protected
# Sub-Orbit Lower Bounds, `3x + d_n` Control Barrier, and Exact Shell-Energy / Single-Exit
# Renewal Fourier Wall

This module (`Collatz.Wave289`) formally verifies seven crown-jewel theorems across three pillars
in Lean 4 with complete kernel-checked proofs depending solely on the standard axioms
`[propext, Classical.choice, Quot.sound]`:

1. **Pillar 1 — Polylogarithmic Coalescing `k`-Blocks, Super-Polylogarithmic Equal-Stopping-Time
   Runs, Exact `3`-Smooth Shift Law, Peak-Glide Floor, & Multivariate Jacobian Bitwise Hensel:**
   - `theorem_polylog_coalescing_kblocks_and_superpolylog_equal_stopping_runs_on_frozen_iter`
   - `theorem_exact_3smooth_stopping_time_shift_law_and_peak_glide_bounds_on_frozen_iter`
   - `theorem_multivariate_jacobian_bitwise_hensel_independence`
2. **Pillar 2 — Universal Grand-Orbit Lower Bounds, Tail-Protected `S_M(O)` Linear Floor &
   `o(1/M)` Bridge to `NoDivergence ∧ FinitelyManyCycles`, & `3x + d_n` Control Barrier:**
   - `theorem_nine_residue_witness_and_universal_grand_orbit_subexp_bound_on_frozen_iter`
   - `theorem_tail_protected_suborbit_linear_floor_and_o_inv_M_bridge_on_frozen_iter`
   - `theorem_convergent_denominator_3x_plus_dn_control_barrier`
3. **Pillar 3 — Exact Shell-Energy Identity, Exponential Lower Bounds, Universal Crossing-Step
   Reduction, & Single-Exit Renewal `exp(-C (ln m)^2)` Fourier Wall:**
   - `theorem_shell_energy_identity_exponential_lower_bounds_and_single_exit_fourier_wall`

**Honest scope note:** These results establish unconditional super-polylogarithmic equal-stopping
runs, exact stopping-time shift identities, multivariate Hensel independence, universal
grand-orbit and tail-protected sub-orbit floors, exact `o(1/M)` reduction bridges, and sharp
Fourier/offset-blind barriers on frozen `Collatz.iter`. They do **not** prove `Collatz.Conjecture`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

namespace Collatz.Wave289

open scoped BigOperators Classical Matrix
open Classical Filter

/-! ============================================================================================
## PILLAR 3 — EXACT SHELL-ENERGY IDENTITY, EXPONENTIAL LOWER BOUNDS, UNIVERSAL CROSSING-STEP
## REDUCTION, & SINGLE-EXIT RENEWAL `exp(-C (ln m)^2)` FOURIER WALL
============================================================================================ -/

section Pillar3ShellEnergyAndFourierWall

open Syracuse3Adic
open Collatz.Wave250.UnconditionalLowerNatDensityB1Pos
open Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier
open Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt

/-- Level-`s` 3-adic Syracuse probability mass `μ_s(x) = h_m s x / 3^s`. -/
noncomputable def syrMu (s : ℕ) (x : ZMod (3 ^ s)) : ℝ :=
  h_m s x / (3 : ℝ) ^ s

/-- Shell `L²` Fourier energy `E_s = ∑_{3 ∤ ξ} |syrHat3 s ξ|^2`. -/
noncomputable def shellEnergy (s : ℕ) : ℝ :=
  ∑ ξ : ZMod (3 ^ s), if ¬ 3 ∣ ξ.val then ‖syrHat3 s ξ‖ ^ 2 else 0

private lemma syrMu_eq_tsum (s : ℕ) (x : ZMod (3 ^ s)) :
    syrMu s x = ∑' u : Fin s → ℕ, if wordY s u = x then wordWeight u else 0 := by
  unfold syrMu h_m
  have h3 : (3 : ℝ) ^ s ≠ 0 := by positivity
  field_simp

private lemma syrMu_nonneg (s : ℕ) (x : ZMod (3 ^ s)) : 0 ≤ syrMu s x :=
  div_nonneg (h_m_nonneg s x) (by positivity)

private lemma syrMu_zero_level (x : ZMod (3 ^ 0)) : syrMu 0 x = 1 := by
  rw [syrMu_eq_tsum]
  have hsub : Subsingleton (ZMod (3 ^ 0)) := by rw [pow_zero]; infer_instance
  have heq : ∀ u : Fin 0 → ℕ, wordY 0 u = x := fun u => @Subsingleton.elim _ hsub _ _
  simp only [heq, ↓reduceIte]
  rw [tsum_fintype]
  have huniv : (Finset.univ : Finset (Fin 0 → ℕ)) = {Fin.elim0} := by
    ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact funext fun i => Fin.elim0 i
  rw [huniv, Finset.sum_singleton]
  unfold wordWeight wordSum; simp

private lemma syrMu_zero_of_dvd_three {s : ℕ} (hs : 1 ≤ s) {x : ZMod (3 ^ s)} (h3 : 3 ∣ x.val) :
    syrMu s x = 0 := by
  unfold syrMu
  rw [h_m_zero_mod_three hs h3, zero_div]

private lemma syrHat3_eq_sum_syrMu (s : ℕ) (ξ : ZMod (3 ^ s)) :
    syrHat3 s ξ = ∑ a : ZMod (3 ^ s), (syrMu s a : ℂ) * e3 s (ξ * a) := by
  unfold syrHat3 syrMu
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [e3_mul_eq]
  push_cast
  ring

private lemma zmod_three_pow_invTwo_mul (s : ℕ) :
    (2 : ZMod (3 ^ s)) * (Collatz.Theory.syrInvTwo s : ZMod (3 ^ s)) = 1 := by
  simpa using pow_two_mul_pow_syrInvTwo_zmod s 1

private lemma wordY_cons_eq (m : ℕ) (a : ℕ) (u : Fin m → ℕ) :
    wordY (m + 1) (Fin.cons a u) =
      (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ (a + 1) *
        (1 + 3 * ((wordY m u).val : ZMod (3 ^ (m + 1)))) := by
  have hc : (2 : ZMod (3 ^ (m + 1))) ^ wordSum u *
      (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ wordSum u = 1 :=
    pow_two_mul_pow_syrInvTwo_zmod (m + 1) (wordSum u)
  have h3eq : (3 : ZMod (3 ^ (m + 1))) *
      ((wordC u : ZMod (3 ^ (m + 1))) *
        (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ wordSum u) =
      (3 : ZMod (3 ^ (m + 1))) * ((wordY m u).val : ZMod (3 ^ (m + 1))) := by
    have hproj : proj3 (Nat.le_succ m)
        ((wordC u : ZMod (3 ^ (m + 1))) *
          (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ wordSum u) = wordY m u := by
      rw [map_mul, map_pow, map_natCast, proj3_syrInvTwo]; rfl
    have hdiff : proj3 (Nat.le_succ m)
        ((wordC u : ZMod (3 ^ (m + 1))) *
          (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ wordSum u -
          ((wordY m u).val : ZMod (3 ^ (m + 1)))) = 0 := by
      rw [map_sub, hproj, map_natCast, ZMod.natCast_zmod_val, sub_self]
    set d := (wordC u : ZMod (3 ^ (m + 1))) *
        (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ wordSum u -
        ((wordY m u).val : ZMod (3 ^ (m + 1)))
    have hd0 : (d.val : ZMod (3 ^ m)) = 0 := by
      have : proj3 (Nat.le_succ m) (d.val : ZMod (3 ^ (m + 1))) = 0 := by
        simpa [ZMod.natCast_zmod_val] using hdiff
      rwa [map_natCast] at this
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff d.val (3 ^ m)).mp hd0
    have h3d : (3 : ZMod (3 ^ (m + 1))) * d = 0 := by
      have : (3 * d.val : ℕ) = 3 ^ (m + 1) * q := by rw [hq, pow_succ']; ring
      have hcast : ((3 * d.val : ℕ) : ZMod (3 ^ (m + 1))) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr ⟨q, this⟩
      simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hcast
    exact sub_eq_zero.mp (by rw [← mul_sub]; exact h3d)
  conv_lhs => unfold wordY
  rw [wordC_cons, wordSum_cons]
  push_cast
  rw [pow_add (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) (a + 1) (wordSum u)]
  have h1 : ((2 : ZMod (3 ^ (m + 1))) ^ wordSum u + 3 * (wordC u : ZMod (3 ^ (m + 1)))) *
      ((Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ (a + 1) *
        (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ wordSum u) =
      (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ (a + 1) *
        ((2 : ZMod (3 ^ (m + 1))) ^ wordSum u *
          (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ wordSum u +
        3 * ((wordC u : ZMod (3 ^ (m + 1))) *
          (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) ^ wordSum u)) := by ring
  rw [h1, hc, h3eq]

private lemma tsum_wordWeight_eq_one_w289 : ∀ m : ℕ, ∑' u : Fin m → ℕ, wordWeight u = 1 := by
  intro m
  induction m with
  | zero =>
    rw [tsum_fintype]
    have huniv : (Finset.univ : Finset (Fin 0 → ℕ)) = {Fin.elim0} := by
      ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact funext fun i => Fin.elim0 i
    rw [huniv, Finset.sum_singleton]; unfold wordWeight wordSum; simp
  | succ m ih =>
    let e := Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)
    rw [← e.tsum_eq]
    have hs : Summable (fun p : ℕ × (Fin m → ℕ) => wordWeight (e p)) :=
      (summable_wordWeight (m + 1)).comp_injective e.injective
    rw [Summable.tsum_prod hs]
    have hinner : ∀ a : ℕ, ∑' u : Fin m → ℕ, wordWeight (e (a, u)) = geomWeight a := by
      intro a
      change ∑' u : Fin m → ℕ, wordWeight (Fin.cons a u) = geomWeight a
      simp_rw [wordWeight_cons, tsum_mul_left, ih, mul_one]
    simp_rw [hinner]
    have hrew : (fun a : ℕ => geomWeight a) = fun a : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ a := by
      ext a; unfold geomWeight; rw [pow_succ']; ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num

private lemma syrMu_step_eq (m : ℕ) (x : ZMod (3 ^ (m + 1))) :
    syrMu (m + 1) x =
      (1 / 2 : ℝ) * (∑' u : Fin m → ℕ,
        if (1 + 3 * ((wordY m u).val : ZMod (3 ^ (m + 1)))) = 2 * x then wordWeight u else 0) +
      (1 / 2 : ℝ) * syrMu (m + 1) (2 * x) := by
  rw [syrMu_eq_tsum, syrMu_eq_tsum]
  let e := Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)
  rw [← e.tsum_eq]
  have hsumm_all : Summable (fun p : ℕ × (Fin m → ℕ) =>
      if wordY (m + 1) (e p) = x then wordWeight (e p) else 0) :=
    (summable_wordWeight_ite (m + 1) (fun w => wordY (m + 1) w = x)).comp_injective e.injective
  rw [Summable.tsum_prod hsumm_all]
  have hsum_out : Summable (fun b : ℕ =>
      ∑' c : Fin m → ℕ, if wordY (m + 1) (e (b, c)) = x then wordWeight (e (b, c)) else 0) := by
    have hgeom : Summable (fun b : ℕ => geomWeight b) := by
      have hrew : (fun b : ℕ => geomWeight b) = fun b : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ b := by
        ext b; unfold geomWeight; rw [pow_succ']; ring
      rw [hrew]; exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun b => tsum_nonneg fun c => by split_ifs <;> [exact wordWeight_nonneg _; exact le_rfl])
      (fun b => ?_) hgeom
    have hle : (∑' c : Fin m → ℕ, if wordY (m + 1) (e (b, c)) = x then wordWeight (e (b, c)) else 0) ≤
        ∑' c : Fin m → ℕ, geomWeight b * wordWeight c := by
      refine Summable.tsum_le_tsum (fun c => ?_) (hsumm_all.prod_factor b)
        ((summable_wordWeight m).mul_left (geomWeight b))
      change (if wordY (m + 1) (Fin.cons b c) = x then wordWeight (Fin.cons b c) else 0) ≤ _
      rw [wordWeight_cons]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (by unfold geomWeight; positivity) (wordWeight_nonneg c)
    rw [tsum_mul_left, tsum_wordWeight_eq_one_w289 m, mul_one] at hle
    exact hle
  rw [hsum_out.tsum_eq_zero_add]
  congr 1
  · -- `a = 0` term
    have hiff : ∀ u : Fin m → ℕ,
        wordY (m + 1) (Fin.cons 0 u) = x ↔
          1 + 3 * ((wordY m u).val : ZMod (3 ^ (m + 1))) = 2 * x := by
      intro u
      rw [wordY_cons_eq, zero_add, pow_one]
      have hinv := zmod_three_pow_invTwo_mul (m + 1)
      constructor
      · intro h
        have h2 := congrArg (fun z => (2 : ZMod (3 ^ (m + 1))) * z) h
        rw [← mul_assoc, hinv, one_mul] at h2
        exact h2
      · intro h
        have h2 := congrArg (fun z => (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) * z) h
        rw [← mul_assoc, mul_comm (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) 2, hinv, one_mul] at h2
        exact h2
    rw [← tsum_mul_left]
    refine tsum_congr fun u => ?_
    change (if wordY (m + 1) (Fin.cons 0 u) = x then wordWeight (Fin.cons 0 u) else 0) = _
    have hg0 : geomWeight 0 = 1 / 2 := by unfold geomWeight; norm_num
    by_cases hc : 1 + 3 * ((wordY m u).val : ZMod (3 ^ (m + 1))) = 2 * x
    · rw [ite_eq_left ((hiff u).mpr hc), ite_eq_left hc, wordWeight_cons, hg0]
    · rw [ite_eq_right (fun h => hc ((hiff u).mp h)), ite_eq_right hc, mul_zero]
  · -- `a = a' + 1` tail
    rw [← e.tsum_eq]
    have hsumm_2x : Summable (fun p : ℕ × (Fin m → ℕ) =>
        if wordY (m + 1) (e p) = 2 * x then wordWeight (e p) else 0) :=
      (summable_wordWeight_ite (m + 1) (fun w => wordY (m + 1) w = 2 * x)).comp_injective e.injective
    rw [Summable.tsum_prod hsumm_2x, ← tsum_mul_left]
    refine tsum_congr fun a => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun u => ?_
    have hiff : wordY (m + 1) (Fin.cons (a + 1) u) = x ↔ wordY (m + 1) (Fin.cons a u) = 2 * x := by
      rw [wordY_cons_eq, wordY_cons_eq, show a + 1 + 1 = 1 + (a + 1) by omega,
        pow_add (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) 1 (a + 1), pow_one, mul_assoc]
      have hinv := zmod_three_pow_invTwo_mul (m + 1)
      constructor
      · intro h
        have h2 := congrArg (fun z => (2 : ZMod (3 ^ (m + 1))) * z) h
        rw [← mul_assoc, hinv, one_mul] at h2
        exact h2
      · intro h
        rw [h]
        calc (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) * (2 * x)
            = ((2 : ZMod (3 ^ (m + 1))) * (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1)))) * x := by ring
          _ = x := by rw [hinv, one_mul]
    change (if wordY (m + 1) (Fin.cons (a + 1) u) = x then wordWeight (Fin.cons (a + 1) u) else 0) =
      (1 / 2 : ℝ) * (if wordY (m + 1) (Fin.cons a u) = 2 * x then wordWeight (Fin.cons a u) else 0)
    have hga : geomWeight (a + 1) = (1 / 2 : ℝ) * geomWeight a := by
      unfold geomWeight; rw [pow_succ']; ring
    by_cases hc : wordY (m + 1) (Fin.cons a u) = 2 * x
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, wordWeight_cons, wordWeight_cons, hga]; ring
    · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc, mul_zero]

private lemma syrMu_step_mod1 (m : ℕ) (x : ZMod (3 ^ (m + 1))) (hx : x.val % 3 = 1) :
    syrMu (m + 1) x = (1 / 2 : ℝ) * syrMu (m + 1) (2 * x) := by
  rw [syrMu_step_eq]
  have hzero : ∀ u : Fin m → ℕ,
      (1 + 3 * ((wordY m u).val : ZMod (3 ^ (m + 1)))) ≠ 2 * x := by
    intro u heq
    have hdvd : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (Nat.succ_ne_zero m)
    let f : ZMod (3 ^ (m + 1)) →+* ZMod 3 := ZMod.castHom hdvd (ZMod 3)
    have hmap := congrArg f heq
    simp only [map_add, map_one, map_mul, map_ofNat, map_natCast] at hmap
    have h30 : (3 : ZMod 3) = 0 := by decide
    have hfx : f x = (x.val : ZMod 3) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      rw [map_natCast]
    rw [h30, zero_mul, add_zero, hfx] at hmap
    have hxv : (x.val : ZMod 3) = 1 := by
      rw [← Nat.mod_add_div x.val 3, hx]; push_cast
      have : (3 : ZMod 3) = 0 := by decide
      rw [this, zero_mul, add_zero]
    rw [hxv, mul_one] at hmap
    exact absurd hmap (by decide)
  simp only [hzero, ↓reduceIte, tsum_zero, mul_zero, zero_add]

private lemma syrMu_step_mod2 (m : ℕ) (y : ZMod (3 ^ m)) :
    let x : ZMod (3 ^ (m + 1)) :=
      (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) * (1 + 3 * (y.val : ZMod (3 ^ (m + 1))))
    syrMu (m + 1) x = (1 / 2 : ℝ) * syrMu m y + (1 / 2 : ℝ) * syrMu (m + 1) (1 + 3 * (y.val : ZMod (3 ^ (m + 1)))) := by
  intro x
  have h2x : 2 * x = 1 + 3 * (y.val : ZMod (3 ^ (m + 1))) := by
    dsimp only [x]; rw [← mul_assoc, zmod_three_pow_invTwo_mul, one_mul]
  rw [syrMu_step_eq, h2x]
  conv_rhs => rw [syrMu_eq_tsum m y]
  congr 2
  refine tsum_congr fun u => ?_
  have hiff : (1 + 3 * ((wordY m u).val : ZMod (3 ^ (m + 1)))) = 1 + 3 * (y.val : ZMod (3 ^ (m + 1))) ↔
      wordY m u = y := by
    constructor
    · intro h
      have hsub : (3 : ZMod (3 ^ (m + 1))) * (((wordY m u).val : ZMod (3 ^ (m + 1))) - (y.val : ZMod (3 ^ (m + 1)))) = 0 := by
        linear_combination h
      have hcast : ((3 * (wordY m u).val : ℕ) : ZMod (3 ^ (m + 1))) = ((3 * y.val : ℕ) : ZMod (3 ^ (m + 1))) := by
        push_cast; linear_combination h
      have hmod : (3 * (wordY m u).val) % 3 ^ (m + 1) = (3 * y.val) % 3 ^ (m + 1) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
      have hlt1 : 3 * (wordY m u).val < 3 ^ (m + 1) := by
        rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (by decide)
      have hlt2 : 3 * y.val < 3 ^ (m + 1) := by
        rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (by decide)
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
      have hveq : (wordY m u).val = y.val := by omega
      exact ZMod.val_injective (3 ^ m) hveq
    · intro h; rw [h]
  simp only [hiff]

private lemma e3_sum_orthogonality (s : ℕ) (a : ZMod (3 ^ s)) :
    ∑ ξ : ZMod (3 ^ s), e3 s (ξ * a) = if a = 0 then ((3 : ℝ) ^ s : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp only [mul_zero, e3_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one, ↓reduceIte]
    push_cast; rfl
  · rw [ite_eq_right ha]
    have hene : e3 s a ≠ 1 := by
      intro h1
      unfold e3 eReal at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hrat : (((a.val : ℝ) / (3 : ℝ) ^ s : ℝ) : ℂ) = (k : ℂ) := by
        have hmul : (2 * (Real.pi : ℂ) * Complex.I) * (((a.val : ℝ) / (3 : ℝ) ^ s : ℝ) : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by
          calc _ = 2 * (Real.pi : ℂ) * Complex.I * (((a.val : ℝ) / (3 : ℝ) ^ s : ℝ) : ℂ) := rfl
            _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
            _ = _ := by ring
        exact mul_left_cancel₀ hpi hmul
      have hreal : (a.val : ℝ) / (3 : ℝ) ^ s = (k : ℝ) := by exact_mod_cast hrat
      have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha ((ZMod.val_eq_zero a).mp h0))
      have ha_lt : a.val < 3 ^ s := ZMod.val_lt a
      have h0 : (0 : ℝ) < (a.val : ℝ) / (3 : ℝ) ^ s := by positivity
      have hlt1 : (a.val : ℝ) / (3 : ℝ) ^ s < 1 := by
        rw [div_lt_one (by positivity)]; exact_mod_cast ha_lt
      have hk_pos : (0 : ℤ) < k := by exact_mod_cast (hreal ▸ h0 : (0 : ℝ) < (k : ℝ))
      have hk_lt1 : k < 1 := by exact_mod_cast (hreal ▸ hlt1 : (k : ℝ) < 1)
      omega
    have hshift : e3 s a * ∑ ξ : ZMod (3 ^ s), e3 s (ξ * a) = ∑ ξ : ZMod (3 ^ s), e3 s (ξ * a) := by
      rw [Finset.mul_sum]
      calc ∑ ξ : ZMod (3 ^ s), e3 s a * e3 s (ξ * a)
          = ∑ ξ : ZMod (3 ^ s), e3 s ((ξ + 1) * a) := by
              refine Finset.sum_congr rfl fun ξ _ => ?_
              rw [add_mul, one_mul, e3_add, mul_comm]
        _ = ∑ ξ : ZMod (3 ^ s), e3 s (ξ * a) :=
              Equiv.sum_comp (Equiv.addRight (1 : ZMod (3 ^ s))) (fun ξ => e3 s (ξ * a))
    have hzero : (e3 s a - 1) * ∑ ξ : ZMod (3 ^ s), e3 s (ξ * a) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hene)

private lemma syrHat3_parseval (s : ℕ) :
    ∑ ξ : ZMod (3 ^ s), ‖syrHat3 s ξ‖ ^ 2 = (3 : ℝ) ^ s * ∑ a : ZMod (3 ^ s), syrMu s a ^ 2 := by
  have hC : ((∑ ξ : ZMod (3 ^ s), ‖syrHat3 s ξ‖ ^ 2 : ℝ) : ℂ) =
      (((3 : ℝ) ^ s * ∑ a : ZMod (3 ^ s), syrMu s a ^ 2 : ℝ) : ℂ) := by
    have hnormSq : ∀ ξ : ZMod (3 ^ s), (‖syrHat3 s ξ‖ ^ 2 : ℂ) =
        syrHat3 s ξ * starRingEnd ℂ (syrHat3 s ξ) := fun ξ => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    push_cast
    simp_rw [hnormSq, syrHat3_eq_sum_syrMu]
    have hstar : ∀ ξ : ZMod (3 ^ s),
        starRingEnd ℂ (∑ b : ZMod (3 ^ s), (syrMu s b : ℂ) * e3 s (ξ * b)) =
          ∑ b : ZMod (3 ^ s), (syrMu s b : ℂ) * e3 s (-(ξ * b)) := fun ξ => by
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, Complex.conj_ofReal]
      congr 1
      have hneg : e3 s (-(ξ * b)) = (e3 s (ξ * b))⁻¹ := by
        have h1 := e3_add s (-(ξ * b)) (ξ * b)
        rw [neg_add_cancel, e3_zero] at h1
        have hne : e3 s (ξ * b) ≠ 0 := by intro h0; rw [h0, mul_zero] at h1; exact one_ne_zero h1
        exact eq_inv_of_mul_eq_one_left h1.symm
      rw [hneg]
      unfold e3
      rw [star_eReal, eReal_neg]
    simp_rw [hstar, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ a : ZMod (3 ^ s),
        ∑ ξ : ZMod (3 ^ s), ∑ b : ZMod (3 ^ s),
          (syrMu s a : ℂ) * e3 s (ξ * a) * ((syrMu s b : ℂ) * e3 s (-(ξ * b))) =
        ((3 : ℝ) ^ s : ℂ) * (syrMu s a : ℂ) ^ 2 := by
      intro a
      rw [Finset.sum_comm]
      have hterm : ∀ b : ZMod (3 ^ s),
          ∑ ξ : ZMod (3 ^ s), (syrMu s a : ℂ) * e3 s (ξ * a) * ((syrMu s b : ℂ) * e3 s (-(ξ * b))) =
          (syrMu s a : ℂ) * (syrMu s b : ℂ) * ∑ ξ : ZMod (3 ^ s), e3 s (ξ * (a - b)) := by
        intro b
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        have he : e3 s (ξ * a) * e3 s (-(ξ * b)) = e3 s (ξ * (a - b)) := by
          rw [← e3_add]; congr 1; ring
        calc (syrMu s a : ℂ) * e3 s (ξ * a) * ((syrMu s b : ℂ) * e3 s (-(ξ * b)))
            = (syrMu s a : ℂ) * (syrMu s b : ℂ) * (e3 s (ξ * a) * e3 s (-(ξ * b))) := by ring
          _ = _ := by rw [he]
      simp_rw [hterm, e3_sum_orthogonality]
      have hsub : ∀ b : ZMod (3 ^ s), (a - b = 0 ↔ b = a) := fun b => by
        rw [sub_eq_zero, eq_comm]
      simp_rw [hsub, mul_ite, mul_zero, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
    push_cast; rfl
  exact_mod_cast hC

private lemma syrHat3_three_mul (m : ℕ) (η : ZMod (3 ^ m)) :
    syrHat3 (m + 1) (3 * (η.val : ZMod (3 ^ (m + 1)))) = syrHat3 m η := by
  rw [syrHat3_eq_tsum, syrHat3_eq_tsum]
  let e' := Fin.snocEquiv (fun _ : Fin (m + 1) => ℕ)
  rw [← e'.tsum_eq]
  have hY_proj : ∀ (u : Fin m → ℕ) (a : ℕ),
      proj3 (Nat.le_succ m) (wordY (m + 1) (Fin.snoc u a)) = wordY m u := by
    intro u a
    have hpre : prefixWord m (Nat.le_succ m) (Fin.snoc u a) = u := by
      ext i; simp [prefixWord, Fin.snoc]
    have hp := proj3_wordY_prefix (Nat.le_succ m) (Fin.snoc u a)
    rw [hpre] at hp; exact hp
  have hsumm : Summable (fun p : ℕ × (Fin m → ℕ) =>
      (wordWeight (e' p) : ℂ) *
        e3 (m + 1) (3 * (η.val : ZMod (3 ^ (m + 1))) * wordY (m + 1) (e' p))) := by
    have h1 := summable_wordWeight_complex (m + 1)
      (fun w => e3 (m + 1) (3 * (η.val : ZMod (3 ^ (m + 1))) * wordY (m + 1) w))
      (fun w => (norm_e3 _ _).le)
    exact h1.comp_injective e'.injective
  rw [Summable.tsum_prod' hsumm (fun a => hsumm.prod_factor a)]
  have hterm : ∀ (a : ℕ) (u : Fin m → ℕ),
      (wordWeight (e' (a, u)) : ℂ) *
        e3 (m + 1) (3 * (η.val : ZMod (3 ^ (m + 1))) * wordY (m + 1) (e' (a, u))) =
      ((geomWeight a : ℂ) * ((wordWeight u : ℂ) * e3 m (η * wordY m u))) := by
    intro a u
    change (wordWeight (Fin.snoc u a) : ℂ) *
      e3 (m + 1) (3 * (η.val : ZMod (3 ^ (m + 1))) * wordY (m + 1) (Fin.snoc u a)) = _
    have hsum_snoc : wordSum (Fin.snoc u a) = wordSum u + (a + 1) := by
      unfold wordSum
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc]
    have hwt : wordWeight (Fin.snoc u a) = geomWeight a * wordWeight u := by
      unfold wordWeight geomWeight
      rw [hsum_snoc, pow_add]; ring
    have he3 : e3 (m + 1) (3 * (η.val : ZMod (3 ^ (m + 1))) * wordY (m + 1) (Fin.snoc u a)) =
        e3 m (η * wordY m u) := by
      rw [mul_assoc, e3_three_mul]
      congr 1
      rw [← proj3_eq_cast (Nat.le_succ m), map_mul, map_natCast, ZMod.natCast_zmod_val, hY_proj u a]
    rw [hwt, Complex.ofReal_mul, he3]; ring
  have hinner : ∀ a : ℕ,
      ∑' u : Fin m → ℕ, (wordWeight (e' (a, u)) : ℂ) *
        e3 (m + 1) (3 * (η.val : ZMod (3 ^ (m + 1))) * wordY (m + 1) (e' (a, u))) =
      (geomWeight a : ℂ) * ∑' u : Fin m → ℕ, (wordWeight u : ℂ) * e3 m (η * wordY m u) := fun a => by
    simp_rw [hterm a, tsum_mul_left]
  simp_rw [hinner]
  rw [tsum_mul_right]
  have hgeom1 : (∑' a : ℕ, (geomWeight a : ℂ)) = 1 := by
    rw [← Complex.ofReal_tsum]
    have h1 : ∑' a : ℕ, geomWeight a = 1 := by
      have hrew : (fun a : ℕ => geomWeight a) = fun a : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ a := by
        ext a; unfold geomWeight; rw [pow_succ']; ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      norm_num
    rw [h1, Complex.ofReal_one]
  rw [hgeom1, one_mul]

private lemma shellEnergy_eq_parseval_diff (m : ℕ) :
    shellEnergy (m + 1) =
      (3 : ℝ) ^ (m + 1) * (∑ a : ZMod (3 ^ (m + 1)), syrMu (m + 1) a ^ 2) -
      (3 : ℝ) ^ m * (∑ b : ZMod (3 ^ m), syrMu m b ^ 2) := by
  rw [← syrHat3_parseval (m + 1), ← syrHat3_parseval m]
  unfold shellEnergy
  have hsplit : ∑ ξ : ZMod (3 ^ (m + 1)), ‖syrHat3 (m + 1) ξ‖ ^ 2 =
      (∑ ξ : ZMod (3 ^ (m + 1)), if ¬ 3 ∣ ξ.val then ‖syrHat3 (m + 1) ξ‖ ^ 2 else 0) +
      (∑ ξ : ZMod (3 ^ (m + 1)), if 3 ∣ ξ.val then ‖syrHat3 (m + 1) ξ‖ ^ 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    by_cases h : 3 ∣ ξ.val <;> simp [h]
  have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
  have hmul3 : (∑ ξ : ZMod (3 ^ (m + 1)), if 3 ∣ ξ.val then ‖syrHat3 (m + 1) ξ‖ ^ 2 else 0) =
      ∑ η : ZMod (3 ^ m), ‖syrHat3 m η‖ ^ 2 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun ξ _ => ((ξ.val / 3 : ℕ) : ZMod (3 ^ m))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ξ₁ h₁ ξ₂ h₂ heq
      have hd₁ : 3 ∣ ξ₁.val := (Finset.mem_filter.mp h₁).2
      have hd₂ : 3 ∣ ξ₂.val := (Finset.mem_filter.mp h₂).2
      have hlt₁ : ξ₁.val / 3 < 3 ^ m := by have := ZMod.val_lt ξ₁; omega
      have hlt₂ : ξ₂.val / 3 < 3 ^ m := by have := ZMod.val_lt ξ₂; omega
      have hveq : ξ₁.val / 3 = ξ₂.val / 3 := by
        have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp heq
        rwa [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hm
      exact ZMod.val_injective (3 ^ (m + 1)) (by omega)
    · intro η _
      refine ⟨3 * (η.val : ZMod (3 ^ (m + 1))), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt : 3 * η.val < 3 ^ (m + 1) := by have := ZMod.val_lt η; omega
        have hv : (3 * (η.val : ZMod (3 ^ (m + 1)))).val = 3 * η.val := by
          rw [show (3 : ZMod (3 ^ (m + 1))) * (η.val : ZMod (3 ^ (m + 1))) = ((3 * η.val : ℕ) : ZMod (3 ^ (m + 1))) by
            push_cast; rfl, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        rw [hv]; exact dvd_mul_right 3 _
      · have hlt : 3 * η.val < 3 ^ (m + 1) := by have := ZMod.val_lt η; omega
        have hv : (3 * (η.val : ZMod (3 ^ (m + 1)))).val = 3 * η.val := by
          rw [show (3 : ZMod (3 ^ (m + 1))) * (η.val : ZMod (3 ^ (m + 1))) = ((3 * η.val : ℕ) : ZMod (3 ^ (m + 1))) by
            push_cast; rfl, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        rw [hv, Nat.mul_div_cancel_left _ (by decide), ZMod.natCast_zmod_val]
    · intro ξ hξ
      have hd : 3 ∣ ξ.val := (Finset.mem_filter.mp hξ).2
      have hlt : ξ.val / 3 < 3 ^ m := by have := ZMod.val_lt ξ; omega
      have hval_div : (((ξ.val / 3 : ℕ) : ZMod (3 ^ m)).val : ZMod (3 ^ (m + 1))) =
          ((ξ.val / 3 : ℕ) : ZMod (3 ^ (m + 1))) := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have h3ξ : 3 * (((ξ.val / 3 : ℕ) : ZMod (3 ^ m)).val : ZMod (3 ^ (m + 1))) = ξ := by
        rw [hval_div, show (3 : ZMod (3 ^ (m + 1))) * ((ξ.val / 3 : ℕ) : ZMod (3 ^ (m + 1))) =
          ((3 * (ξ.val / 3) : ℕ) : ZMod (3 ^ (m + 1))) by push_cast; rfl,
          Nat.mul_div_cancel' hd, ZMod.natCast_zmod_val]
      rw [← syrHat3_three_mul m ((ξ.val / 3 : ℕ) : ZMod (3 ^ m)), h3ξ]
  linarith

private lemma shellEnergy_exact_identity (s : ℕ) (hs : 1 ≤ s) :
    shellEnergy s =
      2 * (3 : ℝ) ^ (s - 1) *
        ∑ y : ZMod (3 ^ (s - 1)), syrMu (s - 1) y * syrMu s (1 + 3 * (y.val : ZMod (3 ^ s))) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [shellEnergy_eq_parseval_diff m]
  set S_all : ℝ := ∑ a : ZMod (3 ^ (m + 1)), syrMu (m + 1) a ^ 2
  set S_prev : ℝ := ∑ y : ZMod (3 ^ m), syrMu m y ^ 2
  set S1 : ℝ := ∑ a ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => x.val % 3 = 1), syrMu (m + 1) a ^ 2
  set S2 : ℝ := ∑ a ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => x.val % 3 = 2), syrMu (m + 1) a ^ 2
  have hS_split : S_all = S1 + S2 := by
    have h0 : ∑ a ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => x.val % 3 = 0), syrMu (m + 1) a ^ 2 = 0 :=
      Finset.sum_eq_zero fun a ha => by
        rw [syrMu_zero_of_dvd_three (Nat.succ_pos m) (Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp ha).2), zero_pow (by decide)]
    have hpart : S_all =
        (∑ a ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => x.val % 3 = 0), syrMu (m + 1) a ^ 2) +
        S1 + S2 := by
      dsimp only [S_all, S1, S2]
      simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hmod : a.val % 3 = 0 ∨ a.val % 3 = 1 ∨ a.val % 3 = 2 := by omega
      rcases hmod with h | h | h <;> simp [h]
    linarith
  -- Bijection `x ↦ 2 * x` from `{x % 3 = 1}` to `{x % 3 = 2}`:
  have hmod3_two_mul : ∀ x : ZMod (3 ^ (m + 1)), (2 * x).val % 3 = (2 * x.val) % 3 := by
    have hmod_gen : ∀ k : ℕ, (k % 3 ^ (m + 1)) % 3 = k % 3 := fun k => by
      rw [pow_succ']; exact Nat.mod_mul_right_mod k 3 (3 ^ m)
    intro x
    have hcast : (2 * x).val = (2 * x.val) % 3 ^ (m + 1) := by
      rw [show (2 : ZMod (3 ^ (m + 1))) * x = ((2 * x.val : ℕ) : ZMod (3 ^ (m + 1))) by
        rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val], ZMod.val_natCast]
    rw [hcast, hmod_gen]
  have hS1_eq : S1 = (1 / 4 : ℝ) * S2 := by
    dsimp only [S1, S2]
    have hrew : ∑ a ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => x.val % 3 = 1), syrMu (m + 1) a ^ 2 =
        ∑ a ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => x.val % 3 = 1),
          (1 / 4 : ℝ) * syrMu (m + 1) (2 * a) ^ 2 := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [syrMu_step_mod1 m a (Finset.mem_filter.mp ha).2]; ring
    rw [hrew, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun a _ => 2 * a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [hmod3_two_mul]; omega
    · intro a₁ _ a₂ _ heq
      have h := congrArg (fun z => (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) * z) heq
      rw [← mul_assoc, ← mul_assoc, mul_comm (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) 2,
        zmod_three_pow_invTwo_mul, one_mul, one_mul] at h
      exact h
    · intro b hb
      refine ⟨(Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) * b, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        have h2 := hmod3_two_mul ((Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) * b)
        rw [← mul_assoc, zmod_three_pow_invTwo_mul, one_mul, hb] at h2
        omega
      · rw [← mul_assoc, zmod_three_pow_invTwo_mul, one_mul]
    · intro _ _; rfl
  -- Bijection `y ↦ syrInvTwo * (1 + 3 * y.val)` from `ZMod (3^m)` to `{x % 3 = 2}`:
  have hS2_eq : S2 = (1 / 4 : ℝ) * S_prev + (1 / 4 : ℝ) * S1 +
      (1 / 2 : ℝ) * ∑ y : ZMod (3 ^ m), syrMu m y * syrMu (m + 1) (1 + 3 * (y.val : ZMod (3 ^ (m + 1)))) := by
    have hbij_S2 : S2 = ∑ y : ZMod (3 ^ m),
        syrMu (m + 1) ((Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) *
          (1 + 3 * (y.val : ZMod (3 ^ (m + 1))))) ^ 2 := by
      dsimp only [S2]
      symm
      refine Finset.sum_bij (fun y _ => (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) *
          (1 + 3 * (y.val : ZMod (3 ^ (m + 1))))) ?_ ?_ ?_ ?_
      · intro y _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h2 := hmod3_two_mul ((Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) *
          (1 + 3 * (y.val : ZMod (3 ^ (m + 1)))))
        rw [← mul_assoc, zmod_three_pow_invTwo_mul, one_mul] at h2
        have hlt : 1 + 3 * y.val < 3 ^ (m + 1) := by
          have := ZMod.val_lt y; rw [pow_succ']; omega
        have hv : (1 + 3 * (y.val : ZMod (3 ^ (m + 1)))).val = 1 + 3 * y.val := by
          rw [show (1 + 3 * (y.val : ZMod (3 ^ (m + 1)))) = ((1 + 3 * y.val : ℕ) : ZMod (3 ^ (m + 1))) by push_cast; rfl,
            ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        rw [hv] at h2; omega
      · intro y₁ _ y₂ _ heq
        have h2 := congrArg (fun z => (2 : ZMod (3 ^ (m + 1))) * z) heq
        rw [← mul_assoc, ← mul_assoc, zmod_three_pow_invTwo_mul, one_mul, one_mul] at h2
        have hlt₁ : 1 + 3 * y₁.val < 3 ^ (m + 1) := by have := ZMod.val_lt y₁; rw [pow_succ']; omega
        have hlt₂ : 1 + 3 * y₂.val < 3 ^ (m + 1) := by have := ZMod.val_lt y₂; rw [pow_succ']; omega
        have hcast : ((1 + 3 * y₁.val : ℕ) : ZMod (3 ^ (m + 1))) = ((1 + 3 * y₂.val : ℕ) : ZMod (3 ^ (m + 1))) := by
          push_cast; exact h2
        have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
        rw [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hm
        exact ZMod.val_injective (3 ^ m) (by omega)
      · intro b hb
        have hb2 : b.val % 3 = 2 := (Finset.mem_filter.mp hb).2
        have h2b_mod : (2 * b).val % 3 = 1 := by rw [hmod3_two_mul]; omega
        set y : ZMod (3 ^ m) := ((((2 * b).val - 1) / 3 : ℕ) : ZMod (3 ^ m))
        refine ⟨y, Finset.mem_univ _, ?_⟩
        have hlt : ((2 * b).val - 1) / 3 < 3 ^ m := by
          have := ZMod.val_lt (2 * b); have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
        have hyv : y.val = ((2 * b).val - 1) / 3 := by
          dsimp only [y]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        have h13y : 1 + 3 * (y.val : ZMod (3 ^ (m + 1))) = 2 * b := by
          rw [hyv]
          have hnat : 1 + 3 * (((2 * b).val - 1) / 3) = (2 * b).val := by omega
          calc 1 + 3 * ((((2 * b).val - 1) / 3 : ℕ) : ZMod (3 ^ (m + 1)))
              = ((1 + 3 * (((2 * b).val - 1) / 3) : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rfl
            _ = ((2 * b).val : ZMod (3 ^ (m + 1))) := by rw [hnat]
            _ = 2 * b := ZMod.natCast_zmod_val (2 * b)
        rw [h13y, ← mul_assoc, mul_comm (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) 2,
          zmod_three_pow_invTwo_mul, one_mul]
      · intro _ _; rfl
    have hbij_S1 : S1 = ∑ y : ZMod (3 ^ m),
        syrMu (m + 1) (1 + 3 * (y.val : ZMod (3 ^ (m + 1)))) ^ 2 := by
      dsimp only [S1]
      symm
      refine Finset.sum_bij (fun y _ => 1 + 3 * (y.val : ZMod (3 ^ (m + 1)))) ?_ ?_ ?_ ?_
      · intro y _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt : 1 + 3 * y.val < 3 ^ (m + 1) := by have := ZMod.val_lt y; rw [pow_succ']; omega
        have hv : (1 + 3 * (y.val : ZMod (3 ^ (m + 1)))).val = 1 + 3 * y.val := by
          rw [show (1 + 3 * (y.val : ZMod (3 ^ (m + 1)))) = ((1 + 3 * y.val : ℕ) : ZMod (3 ^ (m + 1))) by push_cast; rfl,
            ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        rw [hv]; omega
      · intro y₁ _ y₂ _ heq
        have hlt₁ : 1 + 3 * y₁.val < 3 ^ (m + 1) := by have := ZMod.val_lt y₁; rw [pow_succ']; omega
        have hlt₂ : 1 + 3 * y₂.val < 3 ^ (m + 1) := by have := ZMod.val_lt y₂; rw [pow_succ']; omega
        have hcast : ((1 + 3 * y₁.val : ℕ) : ZMod (3 ^ (m + 1))) = ((1 + 3 * y₂.val : ℕ) : ZMod (3 ^ (m + 1))) := by
          push_cast; exact heq
        have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
        rw [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hm
        exact ZMod.val_injective (3 ^ m) (by omega)
      · intro a ha
        have ha1 : a.val % 3 = 1 := (Finset.mem_filter.mp ha).2
        set y : ZMod (3 ^ m) := (((a.val - 1) / 3 : ℕ) : ZMod (3 ^ m))
        refine ⟨y, Finset.mem_univ _, ?_⟩
        have hlt : (a.val - 1) / 3 < 3 ^ m := by
          have := ZMod.val_lt a; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
        have hyv : y.val = (a.val - 1) / 3 := by
          dsimp only [y]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        rw [hyv]
        have hnat : 1 + 3 * ((a.val - 1) / 3) = a.val := by omega
        calc 1 + 3 * (((a.val - 1) / 3 : ℕ) : ZMod (3 ^ (m + 1)))
            = ((1 + 3 * ((a.val - 1) / 3) : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rfl
          _ = (a.val : ZMod (3 ^ (m + 1))) := by rw [hnat]
          _ = a := ZMod.natCast_zmod_val a
      · intro _ _; rfl
    rw [hbij_S2, hbij_S1]
    dsimp only [S_prev]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [syrMu_step_mod2 m y]; ring
  have hrel : (3 / 4 : ℝ) * S_all = (1 / 4 : ℝ) * S_prev +
      (1 / 2 : ℝ) * ∑ y : ZMod (3 ^ m), syrMu m y * syrMu (m + 1) (1 + 3 * (y.val : ZMod (3 ^ (m + 1)))) := by
    linarith
  have hpow : (3 : ℝ) ^ (m + 1) = 3 * (3 : ℝ) ^ m := by rw [pow_succ']
  rw [hpow]
  calc 3 * (3 : ℝ) ^ m * S_all - (3 : ℝ) ^ m * S_prev
      = 4 * (3 : ℝ) ^ m * ((3 / 4 : ℝ) * S_all - (1 / 4 : ℝ) * S_prev) := by ring
    _ = 4 * (3 : ℝ) ^ m * ((1 / 2 : ℝ) * ∑ y : ZMod (3 ^ m),
          syrMu m y * syrMu (m + 1) (1 + 3 * (y.val : ZMod (3 ^ (m + 1))))) := by rw [hrel]; ring
    _ = 2 * (3 : ℝ) ^ m * ∑ y : ZMod (3 ^ m),
          syrMu m y * syrMu (m + 1) (1 + 3 * (y.val : ZMod (3 ^ (m + 1)))) := by ring

private lemma syrMu_neg_one_ge_two_pow (s : ℕ) :
    (2 : ℝ) ^ (-(s : ℤ)) ≤ syrMu s (-1) := by
  induction s with
  | zero =>
    rw [syrMu_zero_level]; norm_num
  | succ m ih =>
    have hstep := syrMu_step_mod2 m (-1 : ZMod (3 ^ m))
    have hval_neg1 : ((-1 : ZMod (3 ^ m)).val : ZMod (3 ^ (m + 1))) = ((3 ^ m - 1 : ℕ) : ZMod (3 ^ (m + 1))) := by
      have hpos : 0 < 3 ^ m := by positivity
      have h1 : (-1 : ZMod (3 ^ m)) = ((3 ^ m - 1 : ℕ) : ZMod (3 ^ m)) := by
        rw [Nat.cast_sub hpos, ZMod.natCast_self, zero_sub, Nat.cast_one]
      rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have h13 : 1 + 3 * ((-1 : ZMod (3 ^ m)).val : ZMod (3 ^ (m + 1))) = -2 := by
      rw [hval_neg1]
      have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
      have hnat : 1 + 3 * (3 ^ m - 1) + 2 = 3 ^ (m + 1) := by rw [pow_succ']; omega
      have hz : ((1 + 3 * (3 ^ m - 1) + 2 : ℕ) : ZMod (3 ^ (m + 1))) = 0 := by
        rw [hnat, ZMod.natCast_self]
      push_cast at hz
      linear_combination hz
    have hx_eq : (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) *
        (1 + 3 * ((-1 : ZMod (3 ^ m)).val : ZMod (3 ^ (m + 1)))) = (-1 : ZMod (3 ^ (m + 1))) := by
      rw [h13]
      calc (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) * (-2)
          = -((2 : ZMod (3 ^ (m + 1))) * (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1)))) := by ring
        _ = -1 := by rw [zmod_three_pow_invTwo_mul]
    rw [hx_eq] at hstep
    have hnn := syrMu_nonneg (m + 1) (1 + 3 * ((-1 : ZMod (3 ^ m)).val : ZMod (3 ^ (m + 1))))
    have hpow : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [show (-((m + 1 : ℕ) : ℤ)) = -1 + -(m : ℤ) by omega, zpow_add₀ (by norm_num)]; norm_num
    rw [hpow, hstep]
    linarith

private lemma syrMu_fourier_inversion_diff (m : ℕ) (a : ZMod (3 ^ (m + 1))) :
    ((syrMu (m + 1) a - (1 / 3 : ℝ) * syrMu m (ZMod.cast a) : ℝ) : ℂ) =
      (((3 : ℝ) ^ (m + 1))⁻¹ : ℂ) *
        ∑ ξ : ZMod (3 ^ (m + 1)), if ¬ 3 ∣ ξ.val then syrHat3 (m + 1) ξ * e3 (m + 1) (-(ξ * a)) else 0 := by
  have hinv : ∀ (s : ℕ) (b : ZMod (3 ^ s)),
      (syrMu s b : ℂ) = (((3 : ℝ) ^ s)⁻¹ : ℂ) * ∑ ξ : ZMod (3 ^ s), syrHat3 s ξ * e3 s (-(ξ * b)) := by
    intro s b
    simp_rw [syrHat3_eq_sum_syrMu, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ x : ZMod (3 ^ s),
        ∑ ξ : ZMod (3 ^ s), (syrMu s x : ℂ) * e3 s (ξ * x) * e3 s (-(ξ * b)) =
        (syrMu s x : ℂ) * (if x - b = 0 then ((3 : ℝ) ^ s : ℂ) else 0) := by
      intro x
      rw [← e3_sum_orthogonality s (x - b), Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [mul_assoc, ← e3_add]; congr 2; ring
    simp_rw [hinner]
    have hsub : ∀ x : ZMod (3 ^ s), (x - b = 0 ↔ x = b) := fun x => sub_eq_zero
    simp_rw [hsub, mul_ite, mul_zero, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have h3ne : ((3 : ℝ) ^ s : ℂ) ≠ 0 := by
      have hpos : (0 : ℝ) < (3 : ℝ) ^ s := by positivity
      exact_mod_cast hpos.ne'
    field_simp
  have hsplit : ∑ ξ : ZMod (3 ^ (m + 1)), syrHat3 (m + 1) ξ * e3 (m + 1) (-(ξ * a)) =
      (∑ ξ : ZMod (3 ^ (m + 1)), if ¬ 3 ∣ ξ.val then syrHat3 (m + 1) ξ * e3 (m + 1) (-(ξ * a)) else 0) +
      (∑ ξ : ZMod (3 ^ (m + 1)), if 3 ∣ ξ.val then syrHat3 (m + 1) ξ * e3 (m + 1) (-(ξ * a)) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    by_cases h : 3 ∣ ξ.val <;> simp [h]
  have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
  have hdiv3 : (∑ ξ : ZMod (3 ^ (m + 1)), if 3 ∣ ξ.val then syrHat3 (m + 1) ξ * e3 (m + 1) (-(ξ * a)) else 0) =
      ∑ η : ZMod (3 ^ m), syrHat3 m η * e3 m (-(η * ZMod.cast a)) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun ξ _ => ((ξ.val / 3 : ℕ) : ZMod (3 ^ m))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ξ₁ h₁ ξ₂ h₂ heq
      have hd₁ : 3 ∣ ξ₁.val := (Finset.mem_filter.mp h₁).2
      have hd₂ : 3 ∣ ξ₂.val := (Finset.mem_filter.mp h₂).2
      have hlt₁ : ξ₁.val / 3 < 3 ^ m := by have := ZMod.val_lt ξ₁; omega
      have hlt₂ : ξ₂.val / 3 < 3 ^ m := by have := ZMod.val_lt ξ₂; omega
      have hveq : ξ₁.val / 3 = ξ₂.val / 3 := by
        have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp heq
        rwa [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hm
      exact ZMod.val_injective (3 ^ (m + 1)) (by omega)
    · intro η _
      refine ⟨3 * (η.val : ZMod (3 ^ (m + 1))), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt : 3 * η.val < 3 ^ (m + 1) := by have := ZMod.val_lt η; omega
        have hv : (3 * (η.val : ZMod (3 ^ (m + 1)))).val = 3 * η.val := by
          rw [show (3 : ZMod (3 ^ (m + 1))) * (η.val : ZMod (3 ^ (m + 1))) = ((3 * η.val : ℕ) : ZMod (3 ^ (m + 1))) by
            push_cast; rfl, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        rw [hv]; exact dvd_mul_right 3 _
      · have hlt : 3 * η.val < 3 ^ (m + 1) := by have := ZMod.val_lt η; omega
        have hv : (3 * (η.val : ZMod (3 ^ (m + 1)))).val = 3 * η.val := by
          rw [show (3 : ZMod (3 ^ (m + 1))) * (η.val : ZMod (3 ^ (m + 1))) = ((3 * η.val : ℕ) : ZMod (3 ^ (m + 1))) by
            push_cast; rfl, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        rw [hv, Nat.mul_div_cancel_left _ (by decide), ZMod.natCast_zmod_val]
    · intro ξ hξ
      have hd : 3 ∣ ξ.val := (Finset.mem_filter.mp hξ).2
      have hlt : ξ.val / 3 < 3 ^ m := by have := ZMod.val_lt ξ; omega
      set η : ZMod (3 ^ m) := ((ξ.val / 3 : ℕ) : ZMod (3 ^ m))
      have hval_div : (η.val : ZMod (3 ^ (m + 1))) = ((ξ.val / 3 : ℕ) : ZMod (3 ^ (m + 1))) := by
        dsimp only [η]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have h3ξ : 3 * (η.val : ZMod (3 ^ (m + 1))) = ξ := by
        rw [hval_div, show (3 : ZMod (3 ^ (m + 1))) * ((ξ.val / 3 : ℕ) : ZMod (3 ^ (m + 1))) =
          ((3 * (ξ.val / 3) : ℕ) : ZMod (3 ^ (m + 1))) by push_cast; rfl,
          Nat.mul_div_cancel' hd, ZMod.natCast_zmod_val]
      rw [← h3ξ, syrHat3_three_mul]
      congr 1
      have he3 : e3 (m + 1) (-(3 * (η.val : ZMod (3 ^ (m + 1))) * a)) = e3 m (-(η * ZMod.cast a)) := by
        rw [show -(3 * (η.val : ZMod (3 ^ (m + 1))) * a) = 3 * (-((η.val : ZMod (3 ^ (m + 1))) * a)) by ring,
          e3_three_mul]
        congr 1
        rw [← proj3_eq_cast (Nat.le_succ m), map_neg, map_mul, map_natCast, ZMod.natCast_zmod_val, proj3_eq_cast]
      exact he3
  rw [Complex.ofReal_sub, Complex.ofReal_mul, hinv (m + 1) a, hinv m (ZMod.cast a), hsplit, hdiv3, mul_add]
  have hpow : (((3 : ℝ) ^ (m + 1))⁻¹ : ℂ) = ((1 / 3 : ℝ) : ℂ) * (((3 : ℝ) ^ m)⁻¹ : ℂ) := by
    rw [pow_succ']; push_cast; ring
  rw [hpow]
  ring

private lemma card_nonMult3_zmod (m : ℕ) :
    (Finset.univ.filter (fun ξ : ZMod (3 ^ (m + 1)) => ¬ 3 ∣ ξ.val)).card = 2 * 3 ^ m := by
  have htot : (Finset.univ.filter (fun ξ : ZMod (3 ^ (m + 1)) => ¬ 3 ∣ ξ.val)).card +
      (Finset.univ.filter (fun ξ : ZMod (3 ^ (m + 1)) => 3 ∣ ξ.val)).card = 3 ^ (m + 1) := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
    have hun : Finset.univ.filter (fun ξ : ZMod (3 ^ (m + 1)) => ¬ 3 ∣ ξ.val) ∪
        Finset.univ.filter (fun ξ : ZMod (3 ^ (m + 1)) => 3 ∣ ξ.val) = Finset.univ := by
      ext ξ; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; tauto
    rw [hun, Finset.card_univ, ZMod.card]
  have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
  have hdiv : (Finset.univ.filter (fun ξ : ZMod (3 ^ (m + 1)) => 3 ∣ ξ.val)).card = 3 ^ m := by
    have hbij : (Finset.univ.filter (fun ξ : ZMod (3 ^ (m + 1)) => 3 ∣ ξ.val)).card =
        (Finset.univ : Finset (ZMod (3 ^ m))).card := by
      refine Finset.card_bij (fun ξ _ => ((ξ.val / 3 : ℕ) : ZMod (3 ^ m))) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ξ₁ h₁ ξ₂ h₂ heq
        have hd₁ : 3 ∣ ξ₁.val := (Finset.mem_filter.mp h₁).2
        have hd₂ : 3 ∣ ξ₂.val := (Finset.mem_filter.mp h₂).2
        have hlt₁ : ξ₁.val / 3 < 3 ^ m := by have := ZMod.val_lt ξ₁; omega
        have hlt₂ : ξ₂.val / 3 < 3 ^ m := by have := ZMod.val_lt ξ₂; omega
        have hveq : ξ₁.val / 3 = ξ₂.val / 3 := by
          have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp heq
          rwa [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hm
        exact ZMod.val_injective (3 ^ (m + 1)) (by omega)
      · intro η _
        refine ⟨3 * (η.val : ZMod (3 ^ (m + 1))), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hlt : 3 * η.val < 3 ^ (m + 1) := by have := ZMod.val_lt η; omega
          have hv : (3 * (η.val : ZMod (3 ^ (m + 1)))).val = 3 * η.val := by
            rw [show (3 : ZMod (3 ^ (m + 1))) * (η.val : ZMod (3 ^ (m + 1))) = ((3 * η.val : ℕ) : ZMod (3 ^ (m + 1))) by
              push_cast; rfl, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          rw [hv]; exact dvd_mul_right 3 _
        · have hlt : 3 * η.val < 3 ^ (m + 1) := by have := ZMod.val_lt η; omega
          have hv : (3 * (η.val : ZMod (3 ^ (m + 1)))).val = 3 * η.val := by
            rw [show (3 : ZMod (3 ^ (m + 1))) * (η.val : ZMod (3 ^ (m + 1))) = ((3 * η.val : ℕ) : ZMod (3 ^ (m + 1))) by
              push_cast; rfl, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          rw [hv, Nat.mul_div_cancel_left _ (by decide), ZMod.natCast_zmod_val]
    rw [hbij, Finset.card_univ, ZMod.card]
  omega

private lemma M3_lower_bounds (s : ℕ) (hs : 1 ≤ s) :
    max ((2 : ℝ) ^ (-((s + 1 : ℕ) : ℤ)))
      (Real.sqrt (3 * shellEnergy s / 2) * (3 : ℝ) ^ (-(s : ℝ) / 2)) ≤ M₃ s := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  refine max_le ?_ ?_
  · -- Bound 1: `-1`-pole inversion lower bound `2^(-(m+2)) ≤ M₃ (m+1)`
    have hinv := syrMu_fourier_inversion_diff m (-1 : ZMod (3 ^ (m + 1)))
    have hcast_neg1 : (ZMod.cast (-1 : ZMod (3 ^ (m + 1))) : ZMod (3 ^ m)) = -1 := by
      rw [← proj3_eq_cast (Nat.le_succ m), map_neg, map_one]
    rw [hcast_neg1] at hinv
    have hnorm := congrArg (fun z : ℂ => ‖z‖) hinv
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_ofNat] at hnorm
    have hsum_le : ‖∑ ξ : ZMod (3 ^ (m + 1)),
          if ¬ 3 ∣ ξ.val then syrHat3 (m + 1) ξ * e3 (m + 1) (-(ξ * -1)) else 0‖ ≤
        (2 * (3 : ℝ) ^ m) * M₃ (m + 1) := by
      rw [← Finset.sum_filter]
      calc _ ≤ ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (3 ^ (m + 1)) => ¬ 3 ∣ ξ.val),
              ‖syrHat3 (m + 1) ξ * e3 (m + 1) (-(ξ * -1))‖ := norm_sum_le _ _
        _ ≤ ∑ _ξ ∈ Finset.univ.filter (fun ξ : ZMod (3 ^ (m + 1)) => ¬ 3 ∣ ξ.val), M₃ (m + 1) := by
              refine Finset.sum_le_sum fun ξ hξ => ?_
              rw [norm_mul, norm_e3, mul_one]
              exact F_le_M₃ (Nat.succ_pos m) (Finset.mem_filter.mp hξ).2
        _ = (2 * (3 : ℝ) ^ m) * M₃ (m + 1) := by
              rw [Finset.sum_const, nsmul_eq_mul, card_nonMult3_zmod m]; push_cast; ring
    have hdiff_le : |syrMu (m + 1) (-1) - (1 / 3 : ℝ) * syrMu m (-1)| ≤ (2 / 3 : ℝ) * M₃ (m + 1) := by
      rw [hnorm]
      calc ((3 : ℝ) ^ (m + 1))⁻¹ * _ ≤ ((3 : ℝ) ^ (m + 1))⁻¹ * ((2 * (3 : ℝ) ^ m) * M₃ (m + 1)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (2 / 3 : ℝ) * M₃ (m + 1) := by
            rw [pow_succ']; have h3m : (3 : ℝ) ^ m ≠ 0 := by positivity
            field_simp
    -- Now show `syrMu (m + 1) (-1) ≥ (1/2) * syrMu m (-1)` and `syrMu m (-1) ≥ 2^(-m)`:
    have hstep := syrMu_step_mod2 m (-1 : ZMod (3 ^ m))
    have hval_neg1 : ((-1 : ZMod (3 ^ m)).val : ZMod (3 ^ (m + 1))) = ((3 ^ m - 1 : ℕ) : ZMod (3 ^ (m + 1))) := by
      have hpos : 0 < 3 ^ m := by positivity
      have h1 : (-1 : ZMod (3 ^ m)) = ((3 ^ m - 1 : ℕ) : ZMod (3 ^ m)) := by
        rw [Nat.cast_sub hpos, ZMod.natCast_self, zero_sub, Nat.cast_one]
      rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have h13 : 1 + 3 * ((-1 : ZMod (3 ^ m)).val : ZMod (3 ^ (m + 1))) = -2 := by
      rw [hval_neg1]
      have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
      have hnat : 1 + 3 * (3 ^ m - 1) + 2 = 3 ^ (m + 1) := by rw [pow_succ']; omega
      have hz : ((1 + 3 * (3 ^ m - 1) + 2 : ℕ) : ZMod (3 ^ (m + 1))) = 0 := by
        rw [hnat, ZMod.natCast_self]
      push_cast at hz; linear_combination hz
    have hx_eq : (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) *
        (1 + 3 * ((-1 : ZMod (3 ^ m)).val : ZMod (3 ^ (m + 1)))) = (-1 : ZMod (3 ^ (m + 1))) := by
      rw [h13]
      calc (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1))) * (-2)
          = -((2 : ZMod (3 ^ (m + 1))) * (Collatz.Theory.syrInvTwo (m + 1) : ZMod (3 ^ (m + 1)))) := by ring
        _ = -1 := by rw [zmod_three_pow_invTwo_mul]
    rw [hx_eq] at hstep
    have hge_half : (1 / 2 : ℝ) * syrMu m (-1) ≤ syrMu (m + 1) (-1) := by
      have hnn := syrMu_nonneg (m + 1) (1 + 3 * ((-1 : ZMod (3 ^ m)).val : ZMod (3 ^ (m + 1))))
      linarith
    have hge_pow := syrMu_neg_one_ge_two_pow m
    have hdiff_ge : (1 / 6 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) ≤ syrMu (m + 1) (-1) - (1 / 3 : ℝ) * syrMu m (-1) := by
      linarith
    have habs_ge : (1 / 6 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) ≤ |syrMu (m + 1) (-1) - (1 / 3 : ℝ) * syrMu m (-1)| :=
      hdiff_ge.trans (le_abs_self _)
    have hpow2 : (2 : ℝ) ^ (-((m + 1 + 1 : ℕ) : ℤ)) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [show (-((m + 1 + 1 : ℕ) : ℤ)) = -2 + -(m : ℤ) by omega, zpow_add₀ (by norm_num)]; norm_num
    rw [hpow2]; linarith
  · -- Bound 2: Parseval shell lower bound
    have hE_le : shellEnergy (m + 1) ≤ (2 * (3 : ℝ) ^ m) * M₃ (m + 1) ^ 2 := by
      unfold shellEnergy
      rw [← Finset.sum_filter]
      calc ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (3 ^ (m + 1)) => ¬ 3 ∣ ξ.val), ‖syrHat3 (m + 1) ξ‖ ^ 2
          ≤ ∑ _ξ ∈ Finset.univ.filter (fun ξ : ZMod (3 ^ (m + 1)) => ¬ 3 ∣ ξ.val), M₃ (m + 1) ^ 2 := by
            refine Finset.sum_le_sum fun ξ hξ => ?_
            exact pow_le_pow_left₀ (norm_nonneg _) (F_le_M₃ (Nat.succ_pos m) (Finset.mem_filter.mp hξ).2) 2
        _ = (2 * (3 : ℝ) ^ m) * M₃ (m + 1) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, card_nonMult3_zmod m]; push_cast; ring
    have hE_nn : 0 ≤ shellEnergy (m + 1) := by
      unfold shellEnergy; refine Finset.sum_nonneg fun ξ _ => by split_ifs <;> positivity
    have hM_nn : 0 ≤ M₃ (m + 1) := M₃_nonneg (m + 1)
    have hsq : (Real.sqrt (3 * shellEnergy (m + 1) / 2) * (3 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2)) ^ 2 ≤ M₃ (m + 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity),
        ← Real.rpow_natCast ((3 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        show (-((m + 1 : ℕ) : ℝ) / 2) * (2 : ℕ) = -((m + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast, pow_succ']
      have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
      calc 3 * shellEnergy (m + 1) / 2 * (3 * (3 : ℝ) ^ m)⁻¹
          = shellEnergy (m + 1) / (2 * (3 : ℝ) ^ m) := by field_simp
        _ ≤ ((2 * (3 : ℝ) ^ m) * M₃ (m + 1) ^ 2) / (2 * (3 : ℝ) ^ m) :=
            div_le_div_of_nonneg_right hE_le (by positivity)
        _ = M₃ (m + 1) ^ 2 := by field_simp
    exact le_of_sq_le_sq hsq hM_nn

private lemma binom_tail_chernoff (r t : ℕ) (lam : ℝ) (hlam : 0 < lam) :
    ∑ j ∈ Finset.Icc t r, (Nat.choose r j : ℝ) * ((2 : ℝ) ^ r)⁻¹ ≤
      Real.exp (-lam * (t : ℝ)) * ((1 + Real.exp lam) / 2) ^ r := by
  have hterm : ∀ j ∈ Finset.Icc t r,
      (Nat.choose r j : ℝ) * ((2 : ℝ) ^ r)⁻¹ ≤
        Real.exp (-lam * (t : ℝ)) * ((Nat.choose r j : ℝ) * Real.exp (lam * (j : ℝ)) * ((2 : ℝ) ^ r)⁻¹) := by
    intro j hj
    have htj : (t : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have h1 : (1 : ℝ) ≤ Real.exp (-lam * (t : ℝ)) * Real.exp (lam * (j : ℝ)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc (Nat.choose r j : ℝ) * ((2 : ℝ) ^ r)⁻¹
        = 1 * ((Nat.choose r j : ℝ) * ((2 : ℝ) ^ r)⁻¹) := (one_mul _).symm
      _ ≤ (Real.exp (-lam * (t : ℝ)) * Real.exp (lam * (j : ℝ))) * ((Nat.choose r j : ℝ) * ((2 : ℝ) ^ r)⁻¹) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hsum_sub : ∑ j ∈ Finset.Icc t r, (Nat.choose r j : ℝ) * Real.exp (lam * (j : ℝ)) ≤
      (1 + Real.exp lam) ^ r := by
    have hsub : Finset.Icc t r ⊆ Finset.range (r + 1) := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
    calc ∑ j ∈ Finset.Icc t r, (Nat.choose r j : ℝ) * Real.exp (lam * (j : ℝ))
        ≤ ∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℝ) * Real.exp (lam * (j : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ j ∈ Finset.range (r + 1), (Real.exp lam) ^ j * (1 : ℝ) ^ (r - j) * (Nat.choose r j : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [one_pow, mul_one, ← Real.exp_nat_mul]; ring_nf
      _ = (Real.exp lam + 1) ^ r := (add_pow (Real.exp lam) 1 r).symm
      _ = (1 + Real.exp lam) ^ r := by ring
  calc ∑ j ∈ Finset.Icc t r, (Nat.choose r j : ℝ) * ((2 : ℝ) ^ r)⁻¹
      ≤ ∑ j ∈ Finset.Icc t r, Real.exp (-lam * (t : ℝ)) *
          ((Nat.choose r j : ℝ) * Real.exp (lam * (j : ℝ)) * ((2 : ℝ) ^ r)⁻¹) := Finset.sum_le_sum hterm
    _ = Real.exp (-lam * (t : ℝ)) * ((∑ j ∈ Finset.Icc t r, (Nat.choose r j : ℝ) * Real.exp (lam * (j : ℝ))) * ((2 : ℝ) ^ r)⁻¹) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ Real.exp (-lam * (t : ℝ)) * ((1 + Real.exp lam) ^ r * ((2 : ℝ) ^ r)⁻¹) := by
        gcongr
    _ = Real.exp (-lam * (t : ℝ)) * ((1 + Real.exp lam) / 2) ^ r := by
        rw [div_pow, div_eq_mul_inv]

private lemma universal_crossing_step_reduction
    (ψ : ℕ → ℝ) (hψ_nn : ∀ k, 0 ≤ ψ k) (hψ_anti : Antitone ψ)
    (hψ_bd : ∀ k : ℕ, 1 ≤ k → ‖syrHatBiased 3 (1 / 2) k 1‖ ≤ ψ k)
    (m r : ℕ) (hm : 1 ≤ m) (hr : 2 ^ r ≤ 3 ^ m) :
    ‖syrHatBiased 3 (1 / 2) m ((2 : ZMod (3 ^ m)) ^ r)‖ ≤
      ψ (m / 10) + 2 * Real.exp (-(14 / 1000 : ℝ) * (m : ℝ)) := by
  have hbase := theorem_exact_crossing_step_dyadic_norm_bound m r
  -- Split `τ ∈ Finset.range m` at `t_cut := m - m / 10`:
  set t_cut : ℕ := m - m / 10
  have hcut_le : t_cut ≤ m := Nat.sub_le m (m / 10)
  have hfirst_split :
      ∑ τ ∈ Finset.range m, (Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ * ‖syrHatBiased 3 (1 / 2) (m - τ) 1‖ ≤
        ψ (m / 10) + ∑ j ∈ Finset.Icc t_cut r, (Nat.choose r j : ℝ) * ((2 : ℝ) ^ r)⁻¹ := by
    have hsplit : ∑ τ ∈ Finset.range m, (Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ * ‖syrHatBiased 3 (1 / 2) (m - τ) 1‖ =
        (∑ τ ∈ (Finset.range m).filter (fun τ => τ < t_cut),
          (Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ * ‖syrHatBiased 3 (1 / 2) (m - τ) 1‖) +
        (∑ τ ∈ (Finset.range m).filter (fun τ => t_cut ≤ τ),
          (Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ * ‖syrHatBiased 3 (1 / 2) (m - τ) 1‖) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m) (fun τ => τ < t_cut)]
      congr 2; ext τ; simp only [Finset.mem_filter, not_lt]
    rw [hsplit]
    refine add_le_add ?_ ?_
    · have hle1 : ∑ τ ∈ (Finset.range m).filter (fun τ => τ < t_cut),
            (Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ * ‖syrHatBiased 3 (1 / 2) (m - τ) 1‖ ≤
          ∑ τ ∈ (Finset.range m).filter (fun τ => τ < t_cut),
            (Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ * ψ (m / 10) := by
        refine Finset.sum_le_sum fun τ hτ => ?_
        rcases Finset.mem_filter.mp hτ with ⟨hτm, hτc⟩
        have hτ_lt : τ < m := Finset.mem_range.mp hτm
        have hmt_ge : m / 10 ≤ m - τ := by dsimp only [t_cut] at hτc; omega
        have h1 := (hψ_bd (m - τ) (by omega)).trans (hψ_anti hmt_ge)
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      rw [← Finset.sum_mul] at hle1
      have hprob_le1 : ∑ τ ∈ (Finset.range m).filter (fun τ => τ < t_cut),
            (Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ ≤ 1 := by
        have hsum_r : ∑ τ ∈ Finset.range (r + 1), (Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ = 1 := by
          rw [← Finset.sum_mul]
          have hbin : ∑ τ ∈ Finset.range (r + 1), (Nat.choose r τ : ℝ) = (2 : ℝ) ^ r := by
            exact_mod_cast Nat.sum_range_choose r
          rw [hbin, mul_inv_cancel₀ (by positivity)]
        rw [← hsum_r]
        have hsub : ((Finset.range m).filter (fun τ => τ < t_cut)).filter (fun τ => τ ≤ r) ⊆ Finset.range (r + 1) :=
          fun τ hτ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hτ).2)
        have hdrop : ∑ τ ∈ (Finset.range m).filter (fun τ => τ < t_cut),
              (Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ =
            ∑ τ ∈ ((Finset.range m).filter (fun τ => τ < t_cut)).filter (fun τ => τ ≤ r),
              (Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ := by
          conv_rhs => rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun τ _ => ?_
          by_cases hτr : τ ≤ r
          · simp [hτr]
          · simp [hτr, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hτr)]
        rw [hdrop]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      exact hle1.trans ((mul_le_mul_of_nonneg_right hprob_le1 (hψ_nn _)).trans_eq (one_mul _))
    · have hnorm_le1 : ∀ k : ℕ, ‖syrHatBiased 3 (1 / 2) k 1‖ ≤ 1 := fun k =>
        norm_syrHatBiased_le_one (q := 3) (ρ := 1 / 2) (by norm_num) (by norm_num) k 1
      have hle : ∑ τ ∈ (Finset.range m).filter (fun τ => t_cut ≤ τ),
            (Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ * ‖syrHatBiased 3 (1 / 2) (m - τ) 1‖ ≤
          ∑ τ ∈ (Finset.range m).filter (fun τ => t_cut ≤ τ),
            (Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ :=
        Finset.sum_le_sum fun τ _ => (mul_le_mul_of_nonneg_left (hnorm_le1 _) (by positivity)).trans_eq (mul_one _)
      refine hle.trans ?_
      have hdrop : ∑ τ ∈ (Finset.range m).filter (fun τ => t_cut ≤ τ),
            (Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ =
          ∑ τ ∈ ((Finset.range m).filter (fun τ => t_cut ≤ τ)).filter (fun τ => τ ≤ r),
            (Nat.choose r τ : ℝ) * ((2 : ℝ) ^ r)⁻¹ := by
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun τ _ => ?_
        by_cases hτr : τ ≤ r
        · simp [hτr]
        · simp [hτr, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hτr)]
      rw [hdrop]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hτ ⊢
      exact ⟨hτ.1.2, hτ.2⟩
  -- Both tail sums `Icc t_cut r` and `Icc m r` are bounded by `Icc t_cut r` ≤ `exp(-0.014 * m)`!
  have hm_sub_tcut : ∑ j ∈ Finset.Icc m r, (Nat.choose r j : ℝ) * ((2 : ℝ) ^ r)⁻¹ ≤
      ∑ j ∈ Finset.Icc t_cut r, (Nat.choose r j : ℝ) * ((2 : ℝ) ^ r)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_Icc.mpr ⟨hcut_le.trans (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2⟩)
      (fun _ _ _ => by positivity)
  -- Apply `binom_tail_chernoff` with `lam = 27 / 100` (`0.27`):
  have hcher := binom_tail_chernoff r t_cut (27 / 100 : ℝ) (by norm_num)
  -- Bound `(1 + exp 0.27) / 2 ≤ exp (1442 / 10000)` using `Real.exp_bound`!
  have hexp027 : Real.exp (27 / 100 : ℝ) ≤ 13101 / 10000 := by
    have hb := Real.exp_bound (x := (27 / 100 : ℝ)) (n := 4) (by norm_num) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    rw [abs_le] at hb
    norm_num at hb
    linarith
  have hhalf_le : (1 + Real.exp (27 / 100 : ℝ)) / 2 ≤ Real.exp (1442 / 10000 : ℝ) := by
    have hlow : (115505 / 100000 : ℝ) ≤ Real.exp (1442 / 10000 : ℝ) := by
      have hb := Real.exp_bound (x := (1442 / 10000 : ℝ)) (n := 4) (by norm_num) (by decide)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
      rw [abs_le] at hb
      norm_num at hb
      linarith
    linarith
  have hr_le_m : (r : ℝ) ≤ (65 / 41 : ℝ) * (m : ℝ) := by
    have hpow : ((2 : ℝ) ^ r) ≤ (3 : ℝ) ^ m := by exact_mod_cast hr
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlog3_le : Real.log 3 ≤ (65 / 41 : ℝ) * Real.log 2 := by
      have h341 : (3 : ℝ) ^ 41 ≤ (2 : ℝ) ^ 65 := by norm_num
      have h1 := Real.log_le_log (by positivity) h341
      rw [Real.log_pow, Real.log_pow] at h1
      push_cast at h1; linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  have htcut_ge : (9 / 10 : ℝ) * (m : ℝ) ≤ (t_cut : ℝ) := by
    have hnat : 9 * m ≤ 10 * t_cut := by dsimp only [t_cut]; omega
    have hreal : (9 : ℝ) * (m : ℝ) ≤ 10 * (t_cut : ℝ) := by exact_mod_cast hnat
    linarith
  have hcher_le : Real.exp (-(27 / 100 : ℝ) * (t_cut : ℝ)) * ((1 + Real.exp (27 / 100 : ℝ)) / 2) ^ r ≤
      Real.exp (-(14 / 1000 : ℝ) * (m : ℝ)) := by
    have hpow_le : ((1 + Real.exp (27 / 100 : ℝ)) / 2) ^ r ≤ Real.exp ((1442 / 10000 : ℝ) * (r : ℝ)) := by
      calc ((1 + Real.exp (27 / 100 : ℝ)) / 2) ^ r
          ≤ (Real.exp (1442 / 10000 : ℝ)) ^ r := pow_le_pow_left₀ (by positivity) hhalf_le r
        _ = Real.exp ((r : ℝ) * (1442 / 10000 : ℝ)) := (Real.exp_nat_mul _ r).symm
        _ = Real.exp ((1442 / 10000 : ℝ) * (r : ℝ)) := by ring_nf
    calc Real.exp (-(27 / 100 : ℝ) * (t_cut : ℝ)) * ((1 + Real.exp (27 / 100 : ℝ)) / 2) ^ r
        ≤ Real.exp (-(27 / 100 : ℝ) * (t_cut : ℝ)) * Real.exp ((1442 / 10000 : ℝ) * (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
      _ = Real.exp (-(27 / 100 : ℝ) * (t_cut : ℝ) + (1442 / 10000 : ℝ) * (r : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(14 / 1000 : ℝ) * (m : ℝ)) := by
          apply Real.exp_le_exp.mpr
          -- `-0.27 * 0.9 * m + 0.1442 * 1.585 * m = (-0.243 + 0.228557) * m = -0.014443 * m ≤ -0.014 * m`!
          nlinarith
  have htail_le : ∑ j ∈ Finset.Icc t_cut r, (Nat.choose r j : ℝ) * ((2 : ℝ) ^ r)⁻¹ ≤
      Real.exp (-(14 / 1000 : ℝ) * (m : ℝ)) := hcher.trans hcher_le
  linarith

private lemma central_binom_even_lb (n : ℕ) (hn : 1 ≤ n) :
    (4 : ℝ) ^ n ≤ 2 * Real.sqrt (n : ℝ) * (Nat.choose (2 * n) n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [Nat.choose]
  | succ k hk ih =>
    have hrec : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) = (4 * k + 2) * Nat.choose (2 * k) k := by
      have h1 : Nat.choose (2 * k + 2) (k + 1) = Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) :=
        Nat.choose_succ_succ (2 * k + 1) k
      have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
        have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
        rwa [show 2 * k + 1 - k = k + 1 by omega] at this
      have h3 := Nat.add_one_mul_choose_eq (2 * k) k
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, h1, hsym]
      nlinarith
    have hrecR : ((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
        (4 * (k : ℝ) + 2) * (Nat.choose (2 * k) k : ℝ) := by exact_mod_cast hrec
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hsq_ineq : (4 * (k : ℝ) + 4) * Real.sqrt (k : ℝ) ≤ (4 * (k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 1) := by
      have h1 : ((4 * (k : ℝ) + 4) * Real.sqrt (k : ℝ)) ^ 2 ≤ ((4 * (k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hk_pos.le, Real.sq_sqrt (by linarith)]
        nlinarith
      exact le_of_sq_le_sq h1 (by positivity)
    have hmul : (4 * (k : ℝ) + 4) * (4 : ℝ) ^ k ≤
        (4 * (k : ℝ) + 4) * (2 * Real.sqrt (k : ℝ) * (Nat.choose (2 * k) k : ℝ)) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have hstep : (4 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) ≤
        2 * Real.sqrt ((k : ℝ) + 1) * (((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ)) := by
      rw [hrecR, pow_succ']
      have h1 : 4 * (4 : ℝ) ^ k * ((k : ℝ) + 1) = (4 * (k : ℝ) + 4) * (4 : ℝ) ^ k := by ring
      rw [h1]
      calc (4 * (k : ℝ) + 4) * (4 : ℝ) ^ k
          ≤ (4 * (k : ℝ) + 4) * (2 * Real.sqrt (k : ℝ) * (Nat.choose (2 * k) k : ℝ)) := hmul
        _ = 2 * ((4 * (k : ℝ) + 4) * Real.sqrt (k : ℝ)) * (Nat.choose (2 * k) k : ℝ) := by ring
        _ ≤ 2 * ((4 * (k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 1)) * (Nat.choose (2 * k) k : ℝ) := by
            gcongr
        _ = 2 * Real.sqrt ((k : ℝ) + 1) * ((4 * (k : ℝ) + 2) * (Nat.choose (2 * k) k : ℝ)) := by ring
    push_cast
    nlinarith

private lemma central_binom_prob_lb (K : ℕ) (hK : 1 ≤ K) :
    1 / (2 * Real.sqrt (K : ℝ)) ≤ (Nat.choose K (K / 2) : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) := by
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  rcases Nat.even_or_odd K with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have hn : 1 ≤ n := by omega
    rw [show (n + n) / 2 = n by omega, show n + n = 2 * n by ring]
    have h4 : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by rw [pow_mul]; norm_num
    rw [h4]
    calc (4 : ℝ) ^ n ≤ 2 * Real.sqrt (n : ℝ) * (Nat.choose (2 * n) n : ℝ) := central_binom_even_lb n hn
      _ ≤ 2 * Real.sqrt ((2 * n : ℕ) : ℝ) * (Nat.choose (2 * n) n : ℝ) := by
          gcongr; exact_mod_cast (show n ≤ 2 * n by omega)
      _ = (Nat.choose (2 * n) n : ℝ) * (2 * Real.sqrt ((2 * n : ℕ) : ℝ)) := by ring
  · rw [show (2 * n + 1) / 2 = n by omega]
    have hsym : Nat.choose (2 * (n + 1)) (n + 1) = 2 * Nat.choose (2 * n + 1) n := by
      have h1 := Nat.choose_succ_succ (2 * n + 1) n
      have h2 := Nat.choose_symm (show n ≤ 2 * n + 1 by omega)
      rw [show 2 * n + 1 - n = n + 1 by omega] at h2
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, h1, h2]; ring
    have hsymR : (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) = 2 * (Nat.choose (2 * n + 1) n : ℝ) := by
      exact_mod_cast hsym
    have h4 : (4 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ (2 * n + 1) := by
      rw [pow_succ', pow_succ', pow_mul]; norm_num; ring
    have hlb := central_binom_even_lb (n + 1) (Nat.succ_pos n)
    rw [h4, hsymR] at hlb
    have hsqrt_le : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ Real.sqrt ((2 * n + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show n + 1 ≤ 2 * n + 1 by omega))
    have hnn : 0 ≤ (Nat.choose (2 * n + 1) n : ℝ) := by positivity
    nlinarith

private lemma single_exit_strong_induction_ceiling
    (f : ℕ → ℝ) (cstar C₀ θ : ℝ) (m₀ : ℕ)
    (hcstar : 0 < cstar) (hC₀ : 0 ≤ C₀) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hm₀ : 2 ≤ m₀)
    (hstep : ∀ m : ℕ, m₀ ≤ m → f m - f (Nat.floor (θ * (m : ℝ))) ≤ cstar * Real.log (m : ℝ) + C₀)
    (hbase : ∀ m : ℕ, m < m₀ → f m ≤ C₀) :
    ∃ A : ℝ, 0 < A ∧ ∀ m : ℕ, m₀ ≤ m → f m ≤ A * (Real.log (m : ℝ)) ^ 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_invθ_pos : 0 < Real.log (θ⁻¹) := Real.log_pos (one_lt_inv₀ hθ0 |>.mpr hθ1)
  set A : ℝ := max ((2 * C₀) / (Real.log 2) ^ 2 + cstar / Real.log 2)
    ((cstar + C₀ / Real.log 2) / Real.log (θ⁻¹)) + 1
  have hA_pos : 0 < A := by
    have h1 : 0 ≤ (2 * C₀) / (Real.log 2) ^ 2 + cstar / Real.log 2 := by positivity
    have h2 : 0 ≤ max ((2 * C₀) / (Real.log 2) ^ 2 + cstar / Real.log 2)
      ((cstar + C₀ / Real.log 2) / Real.log (θ⁻¹)) := le_trans h1 (le_max_left _ _)
    linarith
  refine ⟨A, hA_pos, fun m => ?_⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hlogm_ge : Real.log 2 ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ m by omega))
    have hlogm_pos : 0 < Real.log (m : ℝ) := lt_of_lt_of_le hlog2_pos hlogm_ge
    set m' : ℕ := Nat.floor (θ * (m : ℝ))
    have hm'_lt : m' < m := by
      have h1 : (m' : ℝ) ≤ θ * (m : ℝ) := Nat.floor_le (by positivity)
      have h2 : θ * (m : ℝ) < (m : ℝ) := by nlinarith
      exact_mod_cast (h1.trans_lt h2)
    have hst := hstep m hm
    by_cases hm'0 : m' < m₀
    · have hb := hbase m' hm'0
      have hA1 : (2 * C₀) / (Real.log 2) ^ 2 + cstar / Real.log 2 ≤ A := by
        have := le_max_left ((2 * C₀) / (Real.log 2) ^ 2 + cstar / Real.log 2)
          ((cstar + C₀ / Real.log 2) / Real.log (θ⁻¹))
        linarith
      have hC0_sq : 2 * C₀ ≤ ((2 * C₀) / (Real.log 2) ^ 2) * (Real.log (m : ℝ)) ^ 2 := by
        have hsq : (Real.log 2) ^ 2 ≤ (Real.log (m : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hlog2_pos.le hlogm_ge 2
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      have hcs_sq : cstar * Real.log (m : ℝ) ≤ (cstar / Real.log 2) * (Real.log (m : ℝ)) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
        have hpos : 0 < cstar * Real.log (m : ℝ) := mul_pos hcstar hlogm_pos
        nlinarith
      have htot : 2 * C₀ + cstar * Real.log (m : ℝ) ≤ A * (Real.log (m : ℝ)) ^ 2 := by
        calc 2 * C₀ + cstar * Real.log (m : ℝ)
            ≤ ((2 * C₀) / (Real.log 2) ^ 2 + cstar / Real.log 2) * (Real.log (m : ℝ)) ^ 2 := by linarith
          _ ≤ A * (Real.log (m : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hA1 (sq_nonneg _)
      linarith
    · have hm'_ge : m₀ ≤ m' := Nat.le_of_not_lt hm'0
      have hih := ih m' hm'_lt hm'_ge
      have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (show 0 < m' by omega)
      have hlogm'_nn : 0 ≤ Real.log (m' : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m' by omega))
      have hlogm'_le : Real.log (m' : ℝ) ≤ Real.log (m : ℝ) - Real.log (θ⁻¹) := by
        have h1 : (m' : ℝ) ≤ θ * (m : ℝ) := Nat.floor_le (by positivity)
        have h2 := Real.log_le_log hm'_pos h1
        rw [Real.log_mul hθ0.ne' hm_pos.ne'] at h2
        rw [Real.log_inv]
        linarith
      have hd_le_x : Real.log (θ⁻¹) ≤ Real.log (m : ℝ) := by linarith
      have hsq_drop : (Real.log (m' : ℝ)) ^ 2 ≤
          (Real.log (m : ℝ)) ^ 2 - Real.log (θ⁻¹) * Real.log (m : ℝ) := by
        have h1 : (Real.log (m' : ℝ)) ^ 2 ≤ (Real.log (m : ℝ) - Real.log (θ⁻¹)) ^ 2 :=
          pow_le_pow_left₀ hlogm'_nn hlogm'_le 2
        nlinarith
      have hA2 : (cstar + C₀ / Real.log 2) / Real.log (θ⁻¹) ≤ A := by
        have := le_max_right ((2 * C₀) / (Real.log 2) ^ 2 + cstar / Real.log 2)
          ((cstar + C₀ / Real.log 2) / Real.log (θ⁻¹))
        linarith
      have hAd : cstar + C₀ / Real.log 2 ≤ A * Real.log (θ⁻¹) :=
        (div_le_iff₀ hlog_invθ_pos).mp hA2
      have hC0_le : C₀ ≤ (C₀ / Real.log 2) * Real.log (m : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]; nlinarith
      nlinarith

/-- **Pillar 3, Crown-Jewel Theorem (`theorem_shell_energy_identity_exponential_lower_bounds_and_single_exit_fourier_wall`):**
1. **Exact Shell-Energy Identity:** For every `s ≥ 1`,
   `E_s = 2 * 3^(s - 1) * ∑_{y : ZMod (3^(s-1))} μ_{s-1}(y) * μ_s(1 + 3 * y)`.
2. **Unconditional Exponential Lower Bounds:** For every `s ≥ 1`,
   `max (2^(-(s + 1))) (√(3 * E_s / 2) * 3^(-s / 2)) ≤ M₃ s`.
3. **Universal Crossing-Step Reduction:** For ANY non-increasing `ψ : ℕ → ℝ` (`0 ≤ ψ`) bounding
   `|syrHatBiased 3 (1/2) k 1| ≤ ψ k` (`k ≥ 1`), every pure dyadic frequency `2^r ≤ 3^m` satisfies
   `|syrHatBiased 3 (1/2) m (2^r)| ≤ ψ (m / 10) + 2 * exp(-0.014 * m)`.
4. **Explicit Adversarial Unit Frequency & Single-Exit Renewal `exp(-A (ln m)^2)` Wall:**
   - For every `m ≥ 12`, `K ≥ 8`, `B ≥ 8` with `18 * 2^(K + B) < 3^m`, the explicit unit frequency
     `ξ_{m, K, B} = 2^K * (2^B * q - 3^(m - 1 - ⌊K/2⌋))` lies inside a depth-`K` black triangle
     (`12 * |ξ| < 3^m`, `v₂(ξ) = K`, `3 ∤ ξ`), exits at `j₀ = ⌊K/2⌋` with probability
     `C(K, j₀) * 2^(-K) ≥ 1 / (2 * √K)`, has exact post-crossing `2`-adic phase `z(j) ≡ 3^(j - j₀) (mod 2^B)`
     (`z(j₀) ≡ 1 (mod 2^B)`), and lands after `4` steps inside a depth-`(B - 4)` black triangle at level `N₀`;
   - Any strong-induction single-exit renewal bound `f(m) - f(⌊θ m⌋) ≤ c_* log m + C₀` (`θ ∈ (0, 1)`)
     is sealed at `f(m) ≤ A * (log m)^2` (`exp(-A (log m)^2)` functional-form ceiling)! -/
theorem theorem_shell_energy_identity_exponential_lower_bounds_and_single_exit_fourier_wall :
    -- Part 1: Exact shell-energy identity
    (∀ s : ℕ, 1 ≤ s →
      shellEnergy s =
        2 * (3 : ℝ) ^ (s - 1) *
          ∑ y : ZMod (3 ^ (s - 1)), syrMu (s - 1) y * syrMu s (1 + 3 * (y.val : ZMod (3 ^ s)))) ∧
    -- Part 2: Unconditional exponential lower bounds
    (∀ s : ℕ, 1 ≤ s →
      max ((2 : ℝ) ^ (-((s + 1 : ℕ) : ℤ)))
        (Real.sqrt (3 * shellEnergy s / 2) * (3 : ℝ) ^ (-(s : ℝ) / 2)) ≤ M₃ s) ∧
    -- Part 3: Universal crossing-step reduction
    (∀ (ψ : ℕ → ℝ), (∀ k, 0 ≤ ψ k) → Antitone ψ →
      (∀ k : ℕ, 1 ≤ k → ‖syrHatBiased 3 (1 / 2) k 1‖ ≤ ψ k) →
      ∀ m r : ℕ, 1 ≤ m → 2 ^ r ≤ 3 ^ m →
        ‖syrHatBiased 3 (1 / 2) m ((2 : ZMod (3 ^ m)) ^ r)‖ ≤
          ψ (m / 10) + 2 * Real.exp (-(14 / 1000 : ℝ) * (m : ℝ))) ∧
    -- Part 4a: Explicit adversarial unit frequency `ξ_{m, K, B}`
    (∀ m K B : ℕ, 12 ≤ m → 8 ≤ K → 8 ≤ B → 18 * 2 ^ (K + B) < 3 ^ m →
      let j₀ : ℕ := K / 2
      let N₀ : ℕ := m - 1 - j₀
      let q₀ : ℕ := (3 ^ N₀ + 2 ^ (B - 1)) / 2 ^ B
      let q : ℕ := if 3 ∣ q₀ then q₀ + 1 else q₀
      let w : ℤ := (2 : ℤ) ^ B * (q : ℤ) - (3 : ℤ) ^ N₀
      let ξ : ℤ := (2 : ℤ) ^ K * w
      Odd w ∧ ¬ ((3 : ℤ) ∣ ξ) ∧ ((2 : ℤ) ^ K ∣ ξ) ∧ ¬ ((2 : ℤ) ^ (K + 1) ∣ ξ) ∧
      12 * |ξ| < (3 : ℤ) ^ m ∧
      (∀ j : ℕ, j₀ ≤ j →
        ((-w : ZMod (2 ^ B)) * ((3 : ZMod (2 ^ B))⁻¹) ^ (m - 1) * (3 : ZMod (2 ^ B)) ^ j) =
          (3 : ZMod (2 ^ B)) ^ (j - j₀)) ∧
      (12 * (2 ^ (B - 4) * q) : ℕ) < 3 ^ N₀ ∧
      (((2 : ℤ) ^ (B - 4) * (q : ℤ) * (2 : ℤ) ^ (K + 4)) : ZMod (3 ^ N₀)) = (ξ : ZMod (3 ^ N₀)) ∧
      1 / (2 * Real.sqrt (K : ℝ)) ≤ (Nat.choose K j₀ : ℝ) * (2 : ℝ) ^ (-(K : ℤ))) ∧
    -- Part 4b: Exact `exp(-A (ln m)^2)` strong-induction renewal wall
    (∀ (f : ℕ → ℝ) (cstar C₀ θ : ℝ) (m₀ : ℕ),
      0 < cstar → 0 ≤ C₀ → 0 < θ → θ < 1 → 2 ≤ m₀ →
      (∀ m : ℕ, m₀ ≤ m → f m - f (Nat.floor (θ * (m : ℝ))) ≤ cstar * Real.log (m : ℝ) + C₀) →
      (∀ m : ℕ, m < m₀ → f m ≤ C₀) →
      ∃ A : ℝ, 0 < A ∧ ∀ m : ℕ, m₀ ≤ m → f m ≤ A * (Real.log (m : ℝ)) ^ 2) := by
  refine ⟨shellEnergy_exact_identity, M3_lower_bounds, universal_crossing_step_reduction, ?_, single_exit_strong_induction_ceiling⟩
  -- Part 4a: Explicit adversarial unit frequency `ξ_{m, K, B}`
  intro m K B hm hK hB hbound
  dsimp only
  set j₀ : ℕ := K / 2
  set N₀ : ℕ := m - 1 - j₀
  set q₀ : ℕ := (3 ^ N₀ + 2 ^ (B - 1)) / 2 ^ B
  set q : ℕ := if 3 ∣ q₀ then q₀ + 1 else q₀
  set w : ℤ := (2 : ℤ) ^ B * (q : ℤ) - (3 : ℤ) ^ N₀
  set ξ : ℤ := (2 : ℤ) ^ K * w
  have hKB_lt_3m : 18 * 2 ^ (K + B) < 3 ^ m := hbound
  -- Show `N₀ ≥ 1` (actually `j₀ = K / 2 < m - 1` since `2^K < 3^m` and `2^(K+B) < 3^m / 18`!):
  have hj₀_lt : j₀ + 1 < m := by
    by_contra hge
    have hK_ge : 2 * (m - 1) ≤ K := by dsimp only [j₀] at hge; omega
    have h2K : 3 ^ m < 18 * 2 ^ (K + B) := by
      have h1 : 3 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by decide) m
      have h4m : 4 ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
      have hle : 2 * m ≤ K + B := by omega
      have h2 : 2 ^ (2 * m) ≤ 2 ^ (K + B) := Nat.pow_le_pow_right (by decide) hle
      omega
    omega
  have hN₀_pos : 1 ≤ N₀ := by dsimp only [N₀]; omega
  have h2B_pos : 0 < 2 ^ B := by positivity
  have h2Bm1 : 2 ^ B = 2 * 2 ^ (B - 1) := by
    conv_lhs => rw [show B = (B - 1) + 1 by omega, pow_succ']
  have hq₀_bounds : (3 ^ N₀ : ℤ) - (2 : ℤ) ^ (B - 1) ≤ (2 : ℤ) ^ B * (q₀ : ℤ) ∧
      (2 : ℤ) ^ B * (q₀ : ℤ) ≤ (3 ^ N₀ : ℤ) + (2 : ℤ) ^ (B - 1) := by
    have hdiv := Nat.div_add_mod (3 ^ N₀ + 2 ^ (B - 1)) (2 ^ B)
    have hmod := Nat.mod_lt (3 ^ N₀ + 2 ^ (B - 1)) h2B_pos
    have h1 : 2 ^ B * q₀ ≤ 3 ^ N₀ + 2 ^ (B - 1) := by dsimp only [q₀]; omega
    have h2 : 3 ^ N₀ + 2 ^ (B - 1) < 2 ^ B * q₀ + 2 ^ B := by dsimp only [q₀]; omega
    have h1z : (2 : ℤ) ^ B * (q₀ : ℤ) ≤ (3 : ℤ) ^ N₀ + (2 : ℤ) ^ (B - 1) := by exact_mod_cast h1
    have h2z : (3 : ℤ) ^ N₀ + (2 : ℤ) ^ (B - 1) < (2 : ℤ) ^ B * (q₀ : ℤ) + (2 : ℤ) ^ B := by exact_mod_cast h2
    have h2B_z : (2 : ℤ) ^ B = 2 * (2 : ℤ) ^ (B - 1) := by exact_mod_cast h2Bm1
    constructor <;> linarith
  have hq_diff : q = q₀ ∨ q = q₀ + 1 := by dsimp only [q]; split_ifs <;> simp
  have hq_ndvd3 : ¬ 3 ∣ q := by
    dsimp only [q]; split_ifs with h3
    · intro h3'; have : 3 ∣ 1 := (Nat.dvd_add_right h3).mp h3'; omega
    · exact h3
  have hw_abs : |w| ≤ 3 * (2 : ℤ) ^ (B - 1) := by
    have h2B_z : (2 : ℤ) ^ B = 2 * (2 : ℤ) ^ (B - 1) := by exact_mod_cast h2Bm1
    rw [abs_le]
    rcases hq_diff with hqeq | hqeq
    · dsimp only [w]; rw [hqeq]; constructor <;> linarith
    · dsimp only [w]; rw [hqeq]; push_cast; constructor <;> linarith
  have hw_odd : Odd w := by
    have h2B_even : (2 : ℤ) ∣ (2 : ℤ) ^ B := dvd_pow_self (2 : ℤ) (by omega)
    obtain ⟨c, hc⟩ := h2B_even
    have h3_odd : Odd ((3 : ℤ) ^ N₀) := Odd.pow ⟨1, rfl⟩
    obtain ⟨k, hk⟩ := h3_odd
    dsimp only [w]
    rw [hc, hk]
    refine ⟨c * (q : ℤ) - k - 1, by ring⟩
  have hw_ndvd3 : ¬ ((3 : ℤ) ∣ w) := by
    intro h3w
    have h3N : (3 : ℤ) ∣ (3 : ℤ) ^ N₀ := dvd_pow_self (3 : ℤ) (by omega)
    have h3_2Bq : (3 : ℤ) ∣ (2 : ℤ) ^ B * (q : ℤ) := by
      have : (2 : ℤ) ^ B * (q : ℤ) = w + (3 : ℤ) ^ N₀ := by dsimp only [w]; ring
      rw [this]; exact dvd_add h3w h3N
    have hcop : IsCoprime ((3 : ℤ)) ((2 : ℤ) ^ B) :=
      IsCoprime.pow_right (by exact ⟨1, -1, by norm_num⟩)
    have h3q : (3 : ℤ) ∣ (q : ℤ) := hcop.dvd_of_dvd_mul_left h3_2Bq
    exact hq_ndvd3 (Int.ofNat_dvd.mp h3q)
  have hξ_ndvd3 : ¬ ((3 : ℤ) ∣ ξ) := by
    intro h3ξ
    have hcop : IsCoprime ((3 : ℤ)) ((2 : ℤ) ^ K) :=
      IsCoprime.pow_right (by exact ⟨1, -1, by norm_num⟩)
    exact hw_ndvd3 (hcop.dvd_of_dvd_mul_left h3ξ)
  have hξ_dvd2K : (2 : ℤ) ^ K ∣ ξ := ⟨w, rfl⟩
  have hξ_ndvd2K1 : ¬ ((2 : ℤ) ^ (K + 1) ∣ ξ) := by
    rintro ⟨t, ht⟩
    dsimp only [ξ] at ht
    rw [pow_succ, mul_assoc] at ht
    have h2w : w = 2 * t := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ K ≠ 0) ht
    obtain ⟨k, hk⟩ := hw_odd
    omega
  have h12ξ : 12 * |ξ| < (3 : ℤ) ^ m := by
    dsimp only [ξ]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ K)]
    have h2B_z : (2 : ℤ) ^ B = 2 * (2 : ℤ) ^ (B - 1) := by exact_mod_cast h2Bm1
    have hbound_z : 18 * (2 : ℤ) ^ (K + B) < (3 : ℤ) ^ m := by exact_mod_cast hKB_lt_3m
    calc 12 * ((2 : ℤ) ^ K * |w|)
        ≤ 12 * ((2 : ℤ) ^ K * (3 * (2 : ℤ) ^ (B - 1))) := by gcongr
      _ = 18 * ((2 : ℤ) ^ K * (2 * (2 : ℤ) ^ (B - 1))) := by ring
      _ = 18 * ((2 : ℤ) ^ K * (2 : ℤ) ^ B) := by rw [← h2B_z]
      _ = 18 * (2 : ℤ) ^ (K + B) := by rw [pow_add]
      _ < (3 : ℤ) ^ m := hbound_z
  have hphase : ∀ j : ℕ, j₀ ≤ j →
      ((-w : ZMod (2 ^ B)) * ((3 : ZMod (2 ^ B))⁻¹) ^ (m - 1) * (3 : ZMod (2 ^ B)) ^ j) =
        (3 : ZMod (2 ^ B)) ^ (j - j₀) := by
    intro j hj
    have hnegw : (-w : ZMod (2 ^ B)) = (3 : ZMod (2 ^ B)) ^ N₀ := by
      dsimp only [w]
      push_cast
      have h0 : ((2 : ZMod (2 ^ B)) ^ B) = 0 := by
        rw [show (2 : ZMod (2 ^ B)) ^ B = ((2 ^ B : ℕ) : ZMod (2 ^ B)) by push_cast; rfl, ZMod.natCast_self]
      rw [h0, zero_mul, zero_sub, neg_neg]
    have h3inv : (3 : ZMod (2 ^ B)) * (3 : ZMod (2 ^ B))⁻¹ = 1 := by
      have hcop : Nat.Coprime 3 (2 ^ B) := Nat.Coprime.pow_right B (by decide)
      exact ZMod.mul_inv_of_unit 3 (ZMod.isUnit_iff_coprime 3 (2 ^ B) |>.mpr hcop)
    rw [hnegw]
    have hm1 : m - 1 = N₀ + j₀ := by dsimp only [N₀]; omega
    have hj_split : j = j₀ + (j - j₀) := (Nat.add_sub_of_le hj).symm
    rw [hm1, pow_add]
    conv_lhs => rw [hj_split, pow_add]
    have hpow_cancel : ∀ n : ℕ, (3 : ZMod (2 ^ B)) ^ n * ((3 : ZMod (2 ^ B))⁻¹) ^ n = 1 := fun n => by
      rw [← mul_pow, h3inv, one_pow]
    calc (3 : ZMod (2 ^ B)) ^ N₀ * (((3 : ZMod (2 ^ B))⁻¹) ^ N₀ * ((3 : ZMod (2 ^ B))⁻¹) ^ j₀) *
          ((3 : ZMod (2 ^ B)) ^ j₀ * (3 : ZMod (2 ^ B)) ^ (j - j₀))
        = ((3 : ZMod (2 ^ B)) ^ N₀ * ((3 : ZMod (2 ^ B))⁻¹) ^ N₀) *
          ((3 : ZMod (2 ^ B)) ^ j₀ * ((3 : ZMod (2 ^ B))⁻¹) ^ j₀) * (3 : ZMod (2 ^ B)) ^ (j - j₀) := by ring
      _ = (3 : ZMod (2 ^ B)) ^ (j - j₀) := by rw [hpow_cancel N₀, hpow_cancel j₀, one_mul, one_mul]
  -- Show `12 * (2^(B-4) * q) < 3^N₀`!
  have h12q : 12 * (2 ^ (B - 4) * q) < 3 ^ N₀ := by
    have h2B4 : 2 ^ B = 16 * 2 ^ (B - 4) := by
      conv_lhs => rw [show B = (B - 4) + 4 by omega, pow_add]
      norm_num; ring
    have h2Bq_le : 2 ^ B * q ≤ 3 ^ N₀ + 3 * 2 ^ (B - 1) := by
      have h2B_z : (2 : ℤ) ^ B = 2 * (2 : ℤ) ^ (B - 1) := by exact_mod_cast h2Bm1
      have hq_z : (2 : ℤ) ^ B * (q : ℤ) ≤ (3 ^ N₀ : ℤ) + 3 * (2 : ℤ) ^ (B - 1) := by
        rcases hq_diff with hqeq | hqeq
        · rw [hqeq]; linarith
        · rw [hqeq]; push_cast; linarith
      exact_mod_cast hq_z
    -- Also show `18 * 2^B < 3^N₀`? Wait: `18 * 2^(K+B) < 3^m = 3^(N₀ + j₀ + 1) = 3 * 3^j₀ * 3^N₀`!
    -- Since `j₀ = K / 2`, `3^j₀ < 2^(2 * j₀) ≤ 2^K`! So `3 * 3^j₀ ≤ 3 * 2^K`, hence `6 * 2^B < 3^N₀`!
    -- Wait: let's check `12 * 2^(B-4) * q = (3/4) * 2^B * q ≤ (3/4) * (3^N₀ + 3/2 * 2^B) = (3/4) * 3^N₀ + (9/8) * 2^B`!
    -- We only need `(9/8) * 2^B < (1/4) * 3^N₀`, i.e., `9 * 2^B < 2 * 3^N₀`!
    -- Check from `18 * 2^(K+B) < 3^m`: `3^m = 3 * 3^j₀ * 3^N₀ ≤ 3 * 4^j₀ * 3^N₀ = 3 * 2^(2*j₀) * 3^N₀ ≤ 3 * 2^K * 3^N₀`!
    -- Dividing by `3 * 2^K`: `6 * 2^B < 3^N₀`, hence `9 * 2^B < 12 * 2^B < 2 * 3^N₀`!!
    have h6_2B : 6 * 2 ^ B < 3 ^ N₀ := by
      have h3m_le : 3 ^ m ≤ 3 * 2 ^ K * 3 ^ N₀ := by
        have hm_eq : m = N₀ + j₀ + 1 := by dsimp only [N₀]; omega
        rw [hm_eq, pow_add, pow_add, pow_one]
        have h3j : 3 ^ j₀ ≤ 2 ^ K := by
          calc 3 ^ j₀ ≤ 4 ^ j₀ := Nat.pow_le_pow_left (by decide) j₀
            _ = 2 ^ (2 * j₀) := by rw [pow_mul]; norm_num
            _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by dsimp only [j₀]; omega)
        calc 3 ^ N₀ * 3 ^ j₀ * 3 = 3 * 3 ^ j₀ * 3 ^ N₀ := by ring
          _ ≤ 3 * 2 ^ K * 3 ^ N₀ := by gcongr
      have h18 : 18 * 2 ^ K * 2 ^ B < 3 * 2 ^ K * 3 ^ N₀ := by
        have : 18 * 2 ^ (K + B) = 18 * 2 ^ K * 2 ^ B := by rw [pow_add]; ring
        omega
      have hpos : 0 < 3 * 2 ^ K := by positivity
      nlinarith
    have hmul4 : 4 * (12 * (2 ^ (B - 4) * q)) = 3 * (2 ^ B * q) := by rw [h2B4]; ring
    have h2Bm1_le : 2 * 2 ^ (B - 1) = 2 ^ B := h2Bm1.symm
    omega
  have hmod_N0 : (((2 : ℤ) ^ (B - 4) * (q : ℤ) * (2 : ℤ) ^ (K + 4)) : ZMod (3 ^ N₀)) =
      (ξ : ZMod (3 ^ N₀)) := by
    dsimp only [ξ, w]
    have h3N0 : ((3 : ZMod (3 ^ N₀)) ^ N₀) = 0 := by
      rw [show (3 : ZMod (3 ^ N₀)) ^ N₀ = ((3 ^ N₀ : ℕ) : ZMod (3 ^ N₀)) by push_cast; rfl, ZMod.natCast_self]
    push_cast
    rw [h3N0, sub_zero]
    have hpow_z : ((2 : ZMod (3 ^ N₀)) ^ (B - 4) * (2 : ZMod (3 ^ N₀)) ^ (K + 4)) =
        (2 : ZMod (3 ^ N₀)) ^ K * (2 : ZMod (3 ^ N₀)) ^ B := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc (2 : ZMod (3 ^ N₀)) ^ (B - 4) * (q : ZMod (3 ^ N₀)) * (2 : ZMod (3 ^ N₀)) ^ (K + 4)
        = ((2 : ZMod (3 ^ N₀)) ^ (B - 4) * (2 : ZMod (3 ^ N₀)) ^ (K + 4)) * (q : ZMod (3 ^ N₀)) := by ring
      _ = (2 : ZMod (3 ^ N₀)) ^ K * (2 : ZMod (3 ^ N₀)) ^ B * (q : ZMod (3 ^ N₀)) := by rw [hpow_z]
      _ = _ := by ring
  exact ⟨hw_odd, hξ_ndvd3, hξ_dvd2K, hξ_ndvd2K1, h12ξ, hphase, h12q, hmod_N0,
    central_binom_prob_lb K (by omega)⟩

end Pillar3ShellEnergyAndFourierWall

/-! ============================================================================================
## PILLAR 2 — UNIVERSAL GRAND-ORBIT SUB-EXPONENTIAL LOWER BOUNDS, TAIL-PROTECTED `S_M(O)`
## LINEAR FLOOR & `o(1/M)` BRIDGE TO `NoDivergence ∧ FinitelyManyCycles`, & `3x + d_n` BARRIER
============================================================================================ -/

section Pillar2GrandOrbitsTailBridgeAndControlBarrier

open Syracuse3Adic
open Collatz.Theory
open Collatz.Wave19.KrasikovLagariasLPAndReachOne81
open Collatz.Wave22.MonksAPSufficiencyAndInverseSemigroup
open Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum
open Collatz.Wave32.SuperpolynomialKrasikovAndCoalescence
open Collatz.Wave250.UnconditionalLowerNatDensityB1Pos
open Collatz.Wave288

/-- Canonical `9`-residue witness `m₀(g)` for an odd minimum `g` of a `3x + 1` grand orbit:
always satisfies `m₀(g) ≤ 8 * g`, `m₀(g) % 9 ∈ {2, 8}`, `(2 * m₀(g)) % 3 = 1`, and
`¬ 3 ∣ ((2 * m₀(g) - 1) / 3)`. -/
def nineResidueWitness (g : ℕ) : ℕ :=
  if g % 9 = 2 ∨ g % 9 = 8 then g
  else if g % 9 = 1 ∨ g % 9 = 4 then 2 * g
  else if g % 9 = 5 then 4 * g
  else if g % 9 = 7 then 8 * g
  else 6 * g + 2

private lemma collatz_step_two_mul_w289 (u : ℕ) : Collatz.step (2 * u) = u := by
  unfold Collatz.step
  have hev : (2 * u) % 2 = 0 := by omega
  rw [ite_eq_left hev]; omega

private lemma collatz_step_odd_w289 {n : ℕ} (hn : n % 2 = 1) : Collatz.step n = 3 * n + 1 := by
  unfold Collatz.step
  have hne : ¬ n % 2 = 0 := by omega
  rw [ite_eq_right hne]

private lemma nineResidueWitness_spec (G : ℕ → Prop)
    (hne : ∃ n : ℕ, 1 ≤ n ∧ G n)
    (hinv : ∀ n : ℕ, 1 ≤ n → (G n ↔ G (Collatz.step n))) :
    let g := Nat.find hne
    let m₀ := nineResidueWitness g
    1 ≤ g ∧ Odd g ∧ G g ∧ (∀ n : ℕ, 1 ≤ n → G n → g ≤ n) ∧
    1 ≤ m₀ ∧ G m₀ ∧ m₀ ≤ 8 * g ∧ (m₀ % 9 = 2 ∨ m₀ % 9 = 8) ∧
    (2 * m₀) % 3 = 1 ∧ ¬ 3 ∣ ((2 * m₀ - 1) / 3) := by
  dsimp only
  set g : ℕ := Nat.find hne
  have hg_spec : 1 ≤ g ∧ G g := Nat.find_spec hne
  have hg_min : ∀ n : ℕ, 1 ≤ n → G n → g ≤ n := fun n hn hGn => Nat.find_min' hne ⟨hn, hGn⟩
  have hg_odd : Odd g := by
    rw [Nat.odd_iff]
    by_contra hne1
    have hev : g % 2 = 0 := by omega
    have hstep : Collatz.step g = g / 2 := by unfold Collatz.step; rw [ite_eq_left hev]
    have hGhalf : G (g / 2) := hstep ▸ (hinv g hg_spec.1).mp hg_spec.2
    have hle := hg_min (g / 2) (by omega) hGhalf
    omega
  have hG_double : ∀ u : ℕ, 1 ≤ u → G u → G (2 * u) := fun u hu hGu =>
    (hinv (2 * u) (by omega)).mpr (by rw [collatz_step_two_mul_w289]; exact hGu)
  have hG2g : G (2 * g) := hG_double g hg_spec.1 hg_spec.2
  have hG4g : G (4 * g) := by
    have := hG_double (2 * g) (by omega) hG2g; rwa [show 2 * (2 * g) = 4 * g by ring] at this
  have hG8g : G (8 * g) := by
    have := hG_double (4 * g) (by omega) hG4g; rwa [show 2 * (4 * g) = 8 * g by ring] at this
  have hG6g2 : G (6 * g + 2) := by
    have hstep : Collatz.step g = 3 * g + 1 := collatz_step_odd_w289 (Nat.odd_iff.mp hg_odd)
    have hG3g1 : G (3 * g + 1) := hstep ▸ (hinv g hg_spec.1).mp hg_spec.2
    have := hG_double (3 * g + 1) (by omega) hG3g1
    rwa [show 2 * (3 * g + 1) = 6 * g + 2 by ring] at this
  set m₀ : ℕ := nineResidueWitness g
  have hm₀_pos : 1 ≤ m₀ := by dsimp only [m₀, nineResidueWitness]; split_ifs <;> omega
  have hm₀_G : G m₀ := by
    dsimp only [m₀, nineResidueWitness]; split_ifs
    · exact hg_spec.2
    · exact hG2g
    · exact hG4g
    · exact hG8g
    · exact hG6g2
  have hm₀_le : m₀ ≤ 8 * g := by dsimp only [m₀, nineResidueWitness]; split_ifs <;> omega
  have hm₀_mod9 : m₀ % 9 = 2 ∨ m₀ % 9 = 8 := by
    dsimp only [m₀, nineResidueWitness]; split_ifs <;> omega
  refine ⟨hg_spec.1, hg_odd, hg_spec.2, hg_min, hm₀_pos, hm₀_G, hm₀_le, hm₀_mod9, ?_, ?_⟩ <;> omega

private noncomputable def allInG (G : ℕ → Prop) (M a x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun n => n % M = a ∧ G n)).card

private noncomputable def evenInG (G : ℕ → Prop) (M a x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun n => n % M = a ∧ Even n ∧ G n)).card

private noncomputable def oddInG (G : ℕ → Prop) (M a x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun n => n % M = a ∧ Odd n ∧ G n)).card

private lemma allInG_eq_odd_add_even (G : ℕ → Prop) (M a x : ℕ) :
    allInG G M a x = oddInG G M a x + evenInG G M a x := by
  unfold allInG oddInG evenInG
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hn, hm, hG⟩
      rcases Nat.even_or_odd n with he | ho
      · exact Or.inr ⟨hn, hm, he, hG⟩
      · exact Or.inl ⟨hn, hm, ho, hG⟩
    · rintro (⟨hn, hm, _, hG⟩ | ⟨hn, hm, _, hG⟩) <;> exact ⟨hn, hm, hG⟩
  · rw [Finset.disjoint_left]; intro n h1 h2
    have ho : Odd n := (Finset.mem_filter.mp h1).2.2.1
    have he : Even n := (Finset.mem_filter.mp h2).2.2.1
    rw [Nat.odd_iff] at ho; rw [Nat.even_iff] at he; omega

private lemma krasikov_even_doubling_eq_G {G : ℕ → Prop}
    (hinv : ∀ n : ℕ, 1 ≤ n → (G n ↔ G (Collatz.step n)))
    (k a x : ℕ) (ha_lt : a < 3 ^ k) :
    evenInG G (3 ^ k) ((2 * a) % 3 ^ k) x = allInG G (3 ^ k) a (x / 2) := by
  unfold evenInG allInG
  refine Finset.card_bij (fun n _ => n / 2) ?_ ?_ ?_
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hIcc, hmod, hev, hGn⟩
    rcases Finset.mem_Icc.mp hIcc with ⟨hn1, hnx⟩
    have hn2 : n % 2 = 0 := Nat.even_iff.mp hev
    have hstep : Collatz.step n = n / 2 := by unfold Collatz.step; rw [ite_eq_left hn2]
    have hGhalf : G (n / 2) := hstep ▸ (hinv n hn1).mp hGn
    have hmod_half : (n / 2) % 3 ^ k = a := by
      have h2eq : 2 * (n / 2) = n := by omega
      have hmod2 : (2 * (n / 2)) % 3 ^ k = (2 * a) % 3 ^ k := by rw [h2eq, hmod]
      have hcop : Nat.Coprime 2 (3 ^ k) := (by decide : Nat.Coprime 2 3).pow_right k
      have hmeq : n / 2 ≡ a [MOD 3 ^ k] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod2
      rwa [Nat.ModEq, Nat.mod_eq_of_lt ha_lt] at hmeq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hmod_half, hGhalf⟩
  · intro n₁ h₁ n₂ h₂ heq
    have he1 := Nat.even_iff.mp (Finset.mem_filter.mp h₁).2.2.1
    have he2 := Nat.even_iff.mp (Finset.mem_filter.mp h₂).2.2.1
    omega
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hIcc, hmod, hGu⟩
    rcases Finset.mem_Icc.mp hIcc with ⟨hu1, hux⟩
    refine ⟨2 * u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ⟨u, by ring⟩, ?_⟩, by omega⟩
    · have hmeq : u ≡ a [MOD 3 ^ k] := by rwa [Nat.ModEq, Nat.mod_eq_of_lt ha_lt]
      exact hmeq.mul_left 2
    · exact (hinv (2 * u) (by omega)).mpr (by rw [collatz_step_two_mul_w289]; exact hGu)

private lemma krasikov_odd_triple_sum_le_G {G : ℕ → Prop}
    (hinv : ∀ n : ℕ, 1 ≤ n → (G n ↔ G (Collatz.step n)))
    (k r x : ℕ) (hk : 1 ≤ k) (_hr_lt : r < 3 ^ (k - 1)) :
    evenInG G (3 ^ k) (3 * r + 1) (3 * x + 1) ≤
      oddInG G (3 ^ k) r x + oddInG G (3 ^ k) (r + 3 ^ (k - 1)) x +
      oddInG G (3 ^ k) (r + 2 * 3 ^ (k - 1)) x := by
  unfold evenInG oddInG
  set S₀ := (Finset.Icc 1 x).filter (fun n => n % 3 ^ k = r ∧ Odd n ∧ G n)
  set S₁ := (Finset.Icc 1 x).filter (fun n => n % 3 ^ k = r + 3 ^ (k - 1) ∧ Odd n ∧ G n)
  set S₂ := (Finset.Icc 1 x).filter (fun n => n % 3 ^ k = r + 2 * 3 ^ (k - 1) ∧ Odd n ∧ G n)
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hmap : ((Finset.Icc 1 (3 * x + 1)).filter (fun n => n % 3 ^ k = 3 * r + 1 ∧ Even n ∧ G n)).card ≤
      (S₀ ∪ S₁ ∪ S₂).card := by
    refine Finset.card_le_card_of_injOn (fun n => (n - 1) / 3) ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hIcc, hmod, hev, hGn⟩
      rcases Finset.mem_Icc.mp hIcc with ⟨hn1, hnx⟩
      have hmod3 : n % 3 = 1 := by
        have h1 : (n % 3 ^ k) % 3 = n % 3 := by rw [hpow]; exact Nat.mod_mul_right_mod n 3 (3 ^ (k - 1))
        omega
      have hn_eq : 3 * ((n - 1) / 3) + 1 = n := by omega
      have hodd : Odd ((n - 1) / 3) := by
        rw [Nat.odd_iff]; have := Nat.even_iff.mp hev; omega
      have hu1 : 1 ≤ (n - 1) / 3 := by
        have := Nat.odd_iff.mp hodd; omega
      have hux : (n - 1) / 3 ≤ x := by omega
      have hGu : G ((n - 1) / 3) :=
        (hinv ((n - 1) / 3) hu1).mpr (by rw [collatz_step_odd_w289 (Nat.odd_iff.mp hodd), hn_eq]; exact hGn)
      have hmod_div : ((n - 1) / 3) % 3 ^ (k - 1) = r := by
        have h1 : (3 * ((n - 1) / 3) + 1) % (3 * 3 ^ (k - 1)) = 3 * r + 1 := by rwa [← hpow, hn_eq]
        have hmul := Nat.mul_mod_mul_left 3 ((n - 1) / 3) (3 ^ (k - 1))
        have hlt : 3 * (((n - 1) / 3) % 3 ^ (k - 1)) + 1 < 3 * 3 ^ (k - 1) := by
          have := Nat.mod_lt ((n - 1) / 3) (by positivity : 0 < 3 ^ (k - 1)); omega
        have h2 : (3 * (((n - 1) / 3) % 3 ^ (k - 1)) + 1) % (3 * 3 ^ (k - 1)) = 3 * r + 1 := by
          rw [Nat.add_mod, ← hmul, Nat.mod_mod, ← Nat.add_mod]; exact h1
        rw [Nat.mod_eq_of_lt hlt] at h2
        omega
      set q := (((n - 1) / 3) % 3 ^ k) / 3 ^ (k - 1)
      have hq_lt : q < 3 := by
        have hlt : ((n - 1) / 3) % 3 ^ k < 3 * 3 ^ (k - 1) := by
          rw [← hpow]; exact Nat.mod_lt _ (by positivity)
        exact Nat.div_lt_of_lt_mul (by linarith)
      have hrem : ((n - 1) / 3) % 3 ^ k = r + q * 3 ^ (k - 1) := by
        have hdiv := Nat.div_add_mod (((n - 1) / 3) % 3 ^ k) (3 ^ (k - 1))
        have hmod2 : (((n - 1) / 3) % 3 ^ k) % 3 ^ (k - 1) = ((n - 1) / 3) % 3 ^ (k - 1) := by
          rw [hpow, mul_comm]; exact Nat.mod_mul_right_mod _ _ _
        change 3 ^ (k - 1) * q + (((n - 1) / 3) % 3 ^ k) % 3 ^ (k - 1) = ((n - 1) / 3) % 3 ^ k at hdiv
        rw [hmod2, hmod_div] at hdiv; linarith
      have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 := by
        revert hq_lt; generalize q = q'; omega
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
      rcases hq_cases with hq0 | hq1 | hq2
      · left; left; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, hux⟩, by rw [hrem, hq0]; simp, hodd, hGu⟩
      · left; right; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, hux⟩, by rw [hrem, hq1]; simp, hodd, hGu⟩
      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, hux⟩, by rw [hrem, hq2], hodd, hGu⟩
    · intro n₁ h₁ n₂ h₂ heq
      dsimp only at heq
      have hm1 : n₁ % 3 = 1 := by
        have h1 : (n₁ % 3 ^ k) % 3 = n₁ % 3 := by rw [hpow]; exact Nat.mod_mul_right_mod n₁ 3 (3 ^ (k - 1))
        have h2 := (Finset.mem_filter.mp h₁).2.1; omega
      have hm2 : n₂ % 3 = 1 := by
        have h1 : (n₂ % 3 ^ k) % 3 = n₂ % 3 := by rw [hpow]; exact Nat.mod_mul_right_mod n₂ 3 (3 ^ (k - 1))
        have h2 := (Finset.mem_filter.mp h₂).2.1; omega
      omega
  calc _ ≤ (S₀ ∪ S₁ ∪ S₂).card := hmap
    _ ≤ (S₀ ∪ S₁).card + S₂.card := Finset.card_union_le _ _
    _ ≤ S₀.card + S₁.card + S₂.card := by have := Finset.card_union_le S₀ S₁; omega

private lemma krasikov_dual_weighted_ineq_G {G : ℕ → Prop}
    (hinv : ∀ n : ℕ, 1 ≤ n → (G n ↔ G (Collatz.step n)))
    {k : ℕ} (hk : 2 ≤ k) {Q : ℕ → ℝ} (hQ_nn : ∀ a ∈ nonMult3Set k, 0 ≤ Q a) (x : ℕ) :
    (∑ a ∈ nonMult3Set k, dualMReal k Q a * (allInG G (3 ^ k) a ((3 * x + 1) / 2) : ℝ)) +
    (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) * (allInG G (3 ^ k) a (x / 2) : ℝ)) ≤
      ∑ a ∈ nonMult3Set k, Q a * (allInG G (3 ^ k) a x : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hpow2 : 3 ^ (k - 1) = 3 * 3 ^ (k - 2) := by conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  have htwo_bij : ∀ f : ℕ → ℝ, ∑ a ∈ nonMult3Set k, f ((2 * a) % 3 ^ k) = ∑ a ∈ nonMult3Set k, f a := by
    intro f
    refine Finset.sum_bij (fun a _ => (2 * a) % 3 ^ k) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha ⊢
      refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
      have hm3 : ((2 * a) % 3 ^ k) % 3 = (2 * a) % 3 := by rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
      omega
    · intro a₁ h₁ a₂ h₂ heq
      have hlt1 : a₁ < 3 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp h₁).1
      have hlt2 : a₂ < 3 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp h₂).1
      have hcop : Nat.Coprime 2 (3 ^ k) := (by decide : Nat.Coprime 2 3).pow_right k
      have hm : a₁ ≡ a₂ [MOD 3 ^ k] := Nat.ModEq.cancel_left_of_coprime hcop.symm heq
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hm
    · intro b hb
      simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hb
      refine ⟨(inv2Step k * b) % 3 ^ k, ?_, ?_⟩
      · simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
        have hodd3 : 3 ^ k % 2 = 1 := by
          have : Odd (3 ^ k) := Odd.pow ⟨1, rfl⟩; exact Nat.odd_iff.mp this
        have h2inv : 2 * inv2Step k = 3 ^ k + 1 := by unfold inv2Step; omega
        have hm3 : ((inv2Step k * b) % 3 ^ k) % 3 = (inv2Step k * b) % 3 := by
          rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
        have h2i3 : (2 * inv2Step k) % 3 = 1 := by rw [h2inv, hpow]; omega
        have h2b : (2 * (inv2Step k * b)) % 3 = b % 3 := by
          rw [← mul_assoc, Nat.mul_mod, h2i3, one_mul, Nat.mod_mod]
        rw [hm3]; intro h0
        have : (2 * (inv2Step k * b)) % 3 = 0 := by rw [Nat.mul_mod, h0]
        omega
      · have hodd3 : 3 ^ k % 2 = 1 := by have : Odd (3 ^ k) := Odd.pow ⟨1, rfl⟩; exact Nat.odd_iff.mp this
        have h2inv : 2 * inv2Step k = 3 ^ k + 1 := by unfold inv2Step; omega
        calc (2 * (inv2Step k * b % 3 ^ k)) % 3 ^ k
            = (2 * (inv2Step k * b)) % 3 ^ k := Nat.ModEq.mul_left 2 (Nat.mod_modEq (inv2Step k * b) (3 ^ k))
          _ = ((2 * inv2Step k) * b) % 3 ^ k := by rw [mul_assoc]
          _ = (3 ^ k * b + b) % 3 ^ k := by rw [h2inv]; ring_nf
          _ = b % 3 ^ k := Nat.mul_add_mod _ _ _
          _ = b := Nat.mod_eq_of_lt hb.1
    · intro _ _; rfl
  -- Part 1: Even sum
  have hsum_even :
      ∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) * (allInG G (3 ^ k) a (x / 2) : ℝ) =
        ∑ a ∈ nonMult3Set k, Q a * (evenInG G (3 ^ k) a x : ℝ) := by
    have hrew : ∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) * (allInG G (3 ^ k) a (x / 2) : ℝ) =
        ∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) * (evenInG G (3 ^ k) ((2 * a) % 3 ^ k) x : ℝ) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha_lt : a < 3 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      rw [krasikov_even_doubling_eq_G hinv k a x ha_lt]
    rw [hrew]
    exact htwo_bij (fun a => Q a * (evenInG G (3 ^ k) a x : ℝ))
  -- Part 2: Odd sum
  have hsum_odd :
      ∑ a ∈ nonMult3Set k, dualMReal k Q a * (allInG G (3 ^ k) a ((3 * x + 1) / 2) : ℝ) ≤
        ∑ a ∈ nonMult3Set k, Q a * (oddInG G (3 ^ k) a x : ℝ) := by
    have hrew_M : ∑ a ∈ nonMult3Set k, dualMReal k Q a * (allInG G (3 ^ k) a ((3 * x + 1) / 2) : ℝ) =
        ∑ r ∈ nonMult3Set (k - 1), dualMinReal k Q r * (evenInG G (3 ^ k) (3 * r + 1) (3 * x + 1) : ℝ) := by
      have hstep1 : ∑ a ∈ nonMult3Set k, dualMReal k Q a * (allInG G (3 ^ k) a ((3 * x + 1) / 2) : ℝ) =
          ∑ a ∈ nonMult3Set k, dualMReal k Q a * (evenInG G (3 ^ k) ((2 * a) % 3 ^ k) (3 * x + 1) : ℝ) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_lt : a < 3 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        rw [krasikov_even_doubling_eq_G hinv k a (3 * x + 1) ha_lt]
      rw [hstep1]
      -- Reindex by `b = (2 * a) % 3^k`
      have hstep2 : ∑ a ∈ nonMult3Set k, dualMReal k Q a * (evenInG G (3 ^ k) ((2 * a) % 3 ^ k) (3 * x + 1) : ℝ) =
          ∑ b ∈ nonMult3Set k,
            (if b % 3 = 1 ∧ ((b - 1) / 3) % 3 ≠ 0 then dualMinReal k Q ((b - 1) / 3) else 0) *
              (evenInG G (3 ^ k) b (3 * x + 1) : ℝ) := by
        exact htwo_bij (fun b => (if b % 3 = 1 ∧ ((b - 1) / 3) % 3 ≠ 0 then dualMinReal k Q ((b - 1) / 3) else 0) *
          (evenInG G (3 ^ k) b (3 * x + 1) : ℝ))
      rw [hstep2]
      rw [show (∑ b ∈ nonMult3Set k,
            (if b % 3 = 1 ∧ ((b - 1) / 3) % 3 ≠ 0 then dualMinReal k Q ((b - 1) / 3) else 0) *
              (evenInG G (3 ^ k) b (3 * x + 1) : ℝ)) =
          ∑ b ∈ (nonMult3Set k).filter (fun b => b % 3 = 1 ∧ ((b - 1) / 3) % 3 ≠ 0),
            dualMinReal k Q ((b - 1) / 3) * (evenInG G (3 ^ k) b (3 * x + 1) : ℝ) by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring]
      refine Finset.sum_bij (fun b _ => (b - 1) / 3) ?_ ?_ ?_ ?_
      · intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbk, hb1, hb2⟩
        have hblt : b < 3 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hbk).1
        simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hb2⟩
      · intro b₁ h₁ b₂ h₂ heq
        have hb1 := (Finset.mem_filter.mp h₁).2.1
        have hb2 := (Finset.mem_filter.mp h₂).2.1
        omega
      · intro r hr
        simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hr
        refine ⟨3 * r + 1, ?_, by omega⟩
        simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega, by simpa [Nat.add_sub_cancel, Nat.mul_div_cancel_left r (by decide : 0 < 3)] using hr.2⟩
      · intro b hb
        have hb1 := (Finset.mem_filter.mp hb).2.1
        rw [show 3 * ((b - 1) / 3) + 1 = b by omega]
    have hsplit_RHS : ∑ a ∈ nonMult3Set k, Q a * (oddInG G (3 ^ k) a x : ℝ) =
        ∑ r ∈ nonMult3Set (k - 1),
          (Q r * (oddInG G (3 ^ k) r x : ℝ) +
           Q (r + 3 ^ (k - 1)) * (oddInG G (3 ^ k) (r + 3 ^ (k - 1)) x : ℝ) +
           Q (r + 2 * 3 ^ (k - 1)) * (oddInG G (3 ^ k) (r + 2 * 3 ^ (k - 1)) x : ℝ)) := by
      have hpart : ∀ j ∈ Finset.range 3,
          ∑ r ∈ nonMult3Set (k - 1), Q (r + j * 3 ^ (k - 1)) * (oddInG G (3 ^ k) (r + j * 3 ^ (k - 1)) x : ℝ) =
          ∑ a ∈ (nonMult3Set k).filter (fun a => a / 3 ^ (k - 1) = j), Q a * (oddInG G (3 ^ k) a x : ℝ) := by
        intro j hj
        have hj3 : j < 3 := Finset.mem_range.mp hj
        refine Finset.sum_bij (fun r _ => r + j * 3 ^ (k - 1)) ?_ ?_ ?_ ?_
        · intro r hr
          simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hr ⊢
          refine ⟨⟨by nlinarith, ?_⟩, ?_⟩
          · rw [hpow2, show r + j * (3 * 3 ^ (k - 2)) = r + 3 * (j * 3 ^ (k - 2)) by ring, Nat.add_mul_mod_self_left]
            exact hr.2
          · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hr.1, zero_add]
        · intro r₁ _ r₂ _ heq; omega
        · intro a ha
          rcases Finset.mem_filter.mp ha with ⟨hak, haj⟩
          simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hak
          refine ⟨a % 3 ^ (k - 1), ?_, ?_⟩
          · simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
            refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
            have hm3 : (a % 3 ^ (k - 1)) % 3 = a % 3 := by rw [hpow2]; exact Nat.mod_mul_right_mod _ _ _
            rw [hm3]; exact hak.2
          · have hdiv := Nat.div_add_mod a (3 ^ (k - 1)); rw [haj] at hdiv; linarith
        · intro _ _; rfl
      have hfib : ∑ a ∈ nonMult3Set k, Q a * (oddInG G (3 ^ k) a x : ℝ) =
          ∑ j ∈ Finset.range 3, ∑ a ∈ (nonMult3Set k).filter (fun a => a / 3 ^ (k - 1) = j),
            Q a * (oddInG G (3 ^ k) a x : ℝ) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun a => a / 3 ^ (k - 1))]
        intro a ha
        have hlt : a < 3 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        exact Finset.mem_range.mpr (by rw [hpow] at hlt; exact Nat.div_lt_of_lt_mul (by linarith))
      rw [hfib, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      rw [← hpart 0 (by decide), ← hpart 1 (by decide), ← hpart 2 (by decide)]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by simp
    rw [hrew_M, hsplit_RHS]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr_lt : r < 3 ^ (k - 1) := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hcov : (evenInG G (3 ^ k) (3 * r + 1) (3 * x + 1) : ℝ) ≤
        (oddInG G (3 ^ k) r x : ℝ) + (oddInG G (3 ^ k) (r + 3 ^ (k - 1)) x : ℝ) +
        (oddInG G (3 ^ k) (r + 2 * 3 ^ (k - 1)) x : ℝ) := by
      exact_mod_cast krasikov_odd_triple_sum_le_G hinv k r x hk1 hr_lt
    have hmem : ∀ j < 3, r + j * 3 ^ (k - 1) ∈ nonMult3Set k := by
      intro j hj
      simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hr ⊢
      refine ⟨by nlinarith, ?_⟩
      rw [hpow2, show r + j * (3 * 3 ^ (k - 2)) = r + 3 * (j * 3 ^ (k - 2)) by ring, Nat.add_mul_mod_self_left]
      exact hr.2
    have hd_nn : 0 ≤ dualMinReal k Q r := by
      unfold dualMinReal
      exact le_min (by simpa using hQ_nn (r + 0 * 3 ^ (k - 1)) (hmem 0 (by decide)))
        (le_min (by simpa using hQ_nn (r + 1 * 3 ^ (k - 1)) (hmem 1 (by decide)))
          (hQ_nn (r + 2 * 3 ^ (k - 1)) (hmem 2 (by decide))))
    have hm0 : dualMinReal k Q r ≤ Q r := min_le_left _ _
    have hm1 : dualMinReal k Q r ≤ Q (r + 3 ^ (k - 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hm2 : dualMinReal k Q r ≤ Q (r + 2 * 3 ^ (k - 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
    calc dualMinReal k Q r * (evenInG G (3 ^ k) (3 * r + 1) (3 * x + 1) : ℝ)
        ≤ dualMinReal k Q r * ((oddInG G (3 ^ k) r x : ℝ) +
            (oddInG G (3 ^ k) (r + 3 ^ (k - 1)) x : ℝ) +
            (oddInG G (3 ^ k) (r + 2 * 3 ^ (k - 1)) x : ℝ)) := mul_le_mul_of_nonneg_left hcov hd_nn
      _ = dualMinReal k Q r * (oddInG G (3 ^ k) r x : ℝ) +
          dualMinReal k Q r * (oddInG G (3 ^ k) (r + 3 ^ (k - 1)) x : ℝ) +
          dualMinReal k Q r * (oddInG G (3 ^ k) (r + 2 * 3 ^ (k - 1)) x : ℝ) := by ring
      _ ≤ Q r * (oddInG G (3 ^ k) r x : ℝ) +
          Q (r + 3 ^ (k - 1)) * (oddInG G (3 ^ k) (r + 3 ^ (k - 1)) x : ℝ) +
          Q (r + 2 * 3 ^ (k - 1)) * (oddInG G (3 ^ k) (r + 2 * 3 ^ (k - 1)) x : ℝ) := by gcongr
  have hsplit_all :
      (∑ a ∈ nonMult3Set k, Q a * (oddInG G (3 ^ k) a x : ℝ)) +
      (∑ a ∈ nonMult3Set k, Q a * (evenInG G (3 ^ k) a x : ℝ)) =
      ∑ a ∈ nonMult3Set k, Q a * (allInG G (3 ^ k) a x : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hall : (allInG G (3 ^ k) a x : ℝ) = (oddInG G (3 ^ k) a x : ℝ) + (evenInG G (3 ^ k) a x : ℝ) := by
      exact_mod_cast allInG_eq_odd_add_even G (3 ^ k) a x
    rw [hall]; ring
  rw [hsum_even]; linarith

private lemma sum_increments_eq_w289 (f : ℕ → ℝ) (hf0 : f 0 = 0) (M : ℕ) :
    ∑ u ∈ Finset.Icc 1 M, (f u - f (u - 1)) = f M := by
  induction M with
  | zero => simp [hf0]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]; simp

private lemma abel_sum_monotone_w289 (N : ℕ) (W f : ℕ → ℝ) (hf0 : f 0 = 0)
    (g h : ℕ → ℕ)
    (hg_mono : ∀ x ∈ Finset.Icc 1 N, g x ≤ g N)
    (hiff : ∀ u ∈ Finset.Icc 1 (g N),
      1 ≤ h u ∧ h u ≤ N ∧ ∀ x ∈ Finset.Icc 1 N, u ≤ g x ↔ h u ≤ x) :
    ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) * f (g x) =
      (∑ u ∈ Finset.Icc 1 (g N), (f u - f (u - 1)) * W (h u)) - W (N + 1) * f (g N) := by
  have htel : ∀ a b : ℕ, a ≤ b → ∑ x ∈ Finset.Icc a b, (W x - W (x + 1)) = W a - W (b + 1) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hIcc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]; ring
  have hstep1 :
      ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) * f (g x) =
        ∑ u ∈ Finset.Icc 1 (g N),
          (f u - f (u - 1)) * (∑ x ∈ (Finset.Icc 1 N).filter (fun x => u ≤ g x), (W x - W (x + 1))) := by
    have hexp : ∀ x ∈ Finset.Icc 1 N,
        (W x - W (x + 1)) * f (g x) =
          ∑ u ∈ Finset.Icc 1 (g N),
            if u ≤ g x then (W x - W (x + 1)) * (f u - f (u - 1)) else 0 := by
      intro x hx
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      have hfilt : (Finset.Icc 1 (g N)).filter (fun u => u ≤ g x) = Finset.Icc 1 (g x) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_Icc]; have := hg_mono x hx; omega
      rw [hfilt, sum_increments_eq_w289 f hf0 (g x)]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hstep1]
  have hstep2 :
      ∑ u ∈ Finset.Icc 1 (g N),
          (f u - f (u - 1)) * (∑ x ∈ (Finset.Icc 1 N).filter (fun x => u ≤ g x), (W x - W (x + 1))) =
        ∑ u ∈ Finset.Icc 1 (g N), (f u - f (u - 1)) * (W (h u) - W (N + 1)) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rcases hiff u hu with ⟨h1, h2, h3⟩
    have hfilt : (Finset.Icc 1 N).filter (fun x => u ≤ g x) = Finset.Icc (h u) N := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hx, hux⟩; exact ⟨(h3 x (Finset.mem_Icc.mpr hx)).mp hux, hx.2⟩
      · rintro ⟨hux, hxN⟩
        have hx1 : 1 ≤ x := le_trans h1 hux
        exact ⟨⟨hx1, hxN⟩, (h3 x (Finset.mem_Icc.mpr ⟨hx1, hxN⟩)).mpr hux⟩
    rw [hfilt, htel (h u) N h2]
  rw [hstep2]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_increments_eq_w289 f hf0 (g N)]
  ring

private lemma allInG_succ (G : ℕ → Prop) (M a u : ℕ) :
    allInG G M a (u + 1) = allInG G M a u + (if (u + 1) % M = a ∧ G (u + 1) then 1 else 0) := by
  unfold allInG
  have hIcc : Finset.Icc 1 (u + 1) = insert (u + 1) (Finset.Icc 1 u) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]; simp
  · simp

/-- Power weight `n^(-α)` shared verbatim across Krasikov Abel-summation lemmas. -/
private noncomputable def powWeight (α : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-α)

/-- Core Abel-summation inequality for ANY `Collatz.step`-invariant grand orbit `G`. -/
private lemma grand_orbit_krasikov_abel_core
    {G : ℕ → Prop} (hinv : ∀ n : ℕ, 1 ≤ n → (G n ↔ G (Collatz.step n)))
    {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα0 : 0 < α)
    {Q : ℕ → ℝ} (hQ_nn : ∀ a ∈ nonMult3Set k, 0 ≤ Q a)
    (X : ℕ) (hX1 : 1 ≤ X) :
    (∑ a ∈ nonMult3Set k, dualMReal k Q a *
      ∑ u ∈ Finset.Icc 1 X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * powWeight α ((2 * u + 1) / 3)) +
    (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) *
      ∑ u ∈ Finset.Icc 1 (X / 2), ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * powWeight α (2 * u)) ≤
    ∑ a ∈ nonMult3Set k, Q a *
      ∑ u ∈ Finset.Icc 1 X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * powWeight α u := by
  let W : ℕ → ℝ := powWeight α
  have hα_nn : 0 ≤ α := hα0.le
  have hW_anti : ∀ x y : ℕ, 1 ≤ x → x ≤ y → W y ≤ W x := fun x y hx hxy => by
    dsimp only [W, powWeight]
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by exact_mod_cast hx) α)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hxy) hα_nn)
  have hall0 : ∀ a, allInG G (3 ^ k) a 0 = 0 := fun a => by unfold allInG; simp
  have hdiff_nn : ∀ a u, (0 : ℝ) ≤ (allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ) := by
    intro a u; cases u with
    | zero => simp
    | succ u => have h := allInG_succ G (3 ^ k) a u; have : allInG G (3 ^ k) a u ≤ allInG G (3 ^ k) a (u + 1) := by omega
                have hR : (allInG G (3 ^ k) a u : ℝ) ≤ (allInG G (3 ^ k) a (u + 1) : ℝ) := by exact_mod_cast this
                simpa using sub_nonneg.mpr hR
  have hdualM_nn : ∀ a ∈ nonMult3Set k, 0 ≤ dualMReal k Q a := by
    intro a _; unfold dualMReal; split_ifs with hcond
    · set r := ((2 * a) % 3 ^ k - 1) / 3
      have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hpow2 : 3 ^ (k - 1) = 3 * 3 ^ (k - 2) := by conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
      have hr_lt : r < 3 ^ (k - 1) := by have := Nat.mod_lt (2 * a) (by positivity : 0 < 3 ^ k); omega
      have hmem : ∀ j < 3, r + j * 3 ^ (k - 1) ∈ nonMult3Set k := fun j hj => by
        simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
        refine ⟨by nlinarith, ?_⟩
        rw [hpow2, show r + j * (3 * 3 ^ (k - 2)) = r + 3 * (j * 3 ^ (k - 2)) by ring, Nat.add_mul_mod_self_left]
        exact hcond.2
      unfold dualMinReal
      exact le_min (by simpa using hQ_nn (r + 0 * 3 ^ (k - 1)) (hmem 0 (by decide)))
        (le_min (by simpa using hQ_nn (r + 1 * 3 ^ (k - 1)) (hmem 1 (by decide)))
          (hQ_nn (r + 2 * 3 ^ (k - 1)) (hmem 2 (by decide))))
    · exact le_rfl
  have hW_step :
      ∑ x ∈ Finset.Icc 1 X, (W x - W (x + 1)) *
        ((∑ a ∈ nonMult3Set k, dualMReal k Q a * (allInG G (3 ^ k) a ((3 * x + 1) / 2) : ℝ)) +
         (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) * (allInG G (3 ^ k) a (x / 2) : ℝ))) ≤
      ∑ x ∈ Finset.Icc 1 X, (W x - W (x + 1)) *
        (∑ a ∈ nonMult3Set k, Q a * (allInG G (3 ^ k) a x : ℝ)) :=
    Finset.sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_left (krasikov_dual_weighted_ineq_G hinv hk hQ_nn x)
        (sub_nonneg.mpr (hW_anti x (x + 1) (Finset.mem_Icc.mp hx).1 (Nat.le_succ x)))
  have habel_1 : ∀ a ∈ nonMult3Set k,
      ∑ x ∈ Finset.Icc 1 X, (W x - W (x + 1)) * (allInG G (3 ^ k) a ((3 * x + 1) / 2) : ℝ) =
        (∑ u ∈ Finset.Icc 1 ((3 * X + 1) / 2),
          ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W ((2 * u + 1) / 3)) -
        W (X + 1) * (allInG G (3 ^ k) a ((3 * X + 1) / 2) : ℝ) := fun a _ =>
    abel_sum_monotone_w289 X W (fun m => (allInG G (3 ^ k) a m : ℝ))
      (by simp [hall0]) (fun x => (3 * x + 1) / 2) (fun u => (2 * u + 1) / 3)
      (fun x hx => by have := (Finset.mem_Icc.mp hx).2; omega)
      (fun u hu => by rcases Finset.mem_Icc.mp hu with ⟨hu1, huX⟩; exact ⟨by omega, by omega, fun x _ => by omega⟩)
  have habel_2 : ∀ a ∈ nonMult3Set k,
      ∑ x ∈ Finset.Icc 1 X, (W x - W (x + 1)) * (allInG G (3 ^ k) a (x / 2) : ℝ) =
        (∑ u ∈ Finset.Icc 1 (X / 2),
          ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W (2 * u)) -
        W (X + 1) * (allInG G (3 ^ k) a (X / 2) : ℝ) := fun a _ =>
    abel_sum_monotone_w289 X W (fun m => (allInG G (3 ^ k) a m : ℝ))
      (by simp [hall0]) (fun x => x / 2) (fun u => 2 * u)
      (fun x hx => by have := (Finset.mem_Icc.mp hx).2; omega)
      (fun u hu => by rcases Finset.mem_Icc.mp hu with ⟨hu1, huX⟩; exact ⟨by omega, by omega, fun x _ => by omega⟩)
  have habel_0 : ∀ a ∈ nonMult3Set k,
      ∑ x ∈ Finset.Icc 1 X, (W x - W (x + 1)) * (allInG G (3 ^ k) a x : ℝ) =
        (∑ u ∈ Finset.Icc 1 X,
          ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W u) -
        W (X + 1) * (allInG G (3 ^ k) a X : ℝ) := fun a _ =>
    abel_sum_monotone_w289 X W (fun m => (allInG G (3 ^ k) a m : ℝ))
      (by simp [hall0]) (fun x => x) (fun u => u)
      (fun x hx => (Finset.mem_Icc.mp hx).2)
      (fun u hu => by rcases Finset.mem_Icc.mp hu with ⟨hu1, huX⟩; exact ⟨hu1, huX, fun _ _ => Iff.rfl⟩)
  have hbdry_le :
      W (X + 1) *
        ((∑ a ∈ nonMult3Set k, dualMReal k Q a * (allInG G (3 ^ k) a ((3 * X + 1) / 2) : ℝ)) +
         (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) * (allInG G (3 ^ k) a (X / 2) : ℝ))) ≤
      W (X + 1) * (∑ a ∈ nonMult3Set k, Q a * (allInG G (3 ^ k) a X : ℝ)) :=
    mul_le_mul_of_nonneg_left (krasikov_dual_weighted_ineq_G hinv hk hQ_nn X)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hdrop_tail :
      ∑ a ∈ nonMult3Set k, dualMReal k Q a *
        ∑ u ∈ Finset.Icc 1 X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W ((2 * u + 1) / 3) ≤
      ∑ a ∈ nonMult3Set k, dualMReal k Q a *
        ∑ u ∈ Finset.Icc 1 ((3 * X + 1) / 2),
          ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W ((2 * u + 1) / 3) :=
    Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1, by have := (Finset.mem_Icc.mp hu).2; omega⟩)
        (fun u _ _ => mul_nonneg (hdiff_nn a u) (Real.rpow_nonneg (Nat.cast_nonneg _) _))) (hdualM_nn a ha)
  have hLHS_rw :
      ∑ x ∈ Finset.Icc 1 X, (W x - W (x + 1)) *
        ((∑ a ∈ nonMult3Set k, dualMReal k Q a * (allInG G (3 ^ k) a ((3 * x + 1) / 2) : ℝ)) +
         (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) * (allInG G (3 ^ k) a (x / 2) : ℝ))) =
      (∑ a ∈ nonMult3Set k, dualMReal k Q a *
        ∑ u ∈ Finset.Icc 1 ((3 * X + 1) / 2),
          ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W ((2 * u + 1) / 3)) +
      (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) *
        ∑ u ∈ Finset.Icc 1 (X / 2),
          ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W (2 * u)) -
      W (X + 1) *
        ((∑ a ∈ nonMult3Set k, dualMReal k Q a * (allInG G (3 ^ k) a ((3 * X + 1) / 2) : ℝ)) +
         (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) * (allInG G (3 ^ k) a (X / 2) : ℝ))) := by
    have hsplit :
        ∑ x ∈ Finset.Icc 1 X, (W x - W (x + 1)) *
          ((∑ a ∈ nonMult3Set k, dualMReal k Q a * (allInG G (3 ^ k) a ((3 * x + 1) / 2) : ℝ)) +
           (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) * (allInG G (3 ^ k) a (x / 2) : ℝ))) =
        (∑ a ∈ nonMult3Set k, dualMReal k Q a *
          ∑ x ∈ Finset.Icc 1 X, (W x - W (x + 1)) * (allInG G (3 ^ k) a ((3 * x + 1) / 2) : ℝ)) +
        (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) *
          ∑ x ∈ Finset.Icc 1 X, (W x - W (x + 1)) * (allInG G (3 ^ k) a (x / 2) : ℝ)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit, Finset.sum_congr rfl (fun a ha => congrArg (dualMReal k Q a * ·) (habel_1 a ha)),
      Finset.sum_congr rfl (fun a ha => congrArg (Q ((2 * a) % 3 ^ k) * ·) (habel_2 a ha))]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have hc1 : ∑ a ∈ nonMult3Set k, dualMReal k Q a * (W (X + 1) * (allInG G (3 ^ k) a ((3 * X + 1) / 2) : ℝ)) =
        W (X + 1) * ∑ a ∈ nonMult3Set k, dualMReal k Q a * (allInG G (3 ^ k) a ((3 * X + 1) / 2) : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hc2 : ∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) * (W (X + 1) * (allInG G (3 ^ k) a (X / 2) : ℝ)) =
        W (X + 1) * ∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) * (allInG G (3 ^ k) a (X / 2) : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hc1, hc2]; ring
  have hRHS_rw :
      ∑ x ∈ Finset.Icc 1 X, (W x - W (x + 1)) *
        (∑ a ∈ nonMult3Set k, Q a * (allInG G (3 ^ k) a x : ℝ)) =
      (∑ a ∈ nonMult3Set k, Q a *
        ∑ u ∈ Finset.Icc 1 X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W u) -
      W (X + 1) * (∑ a ∈ nonMult3Set k, Q a * (allInG G (3 ^ k) a X : ℝ)) := by
    have hsplit :
        ∑ x ∈ Finset.Icc 1 X, (W x - W (x + 1)) *
          (∑ a ∈ nonMult3Set k, Q a * (allInG G (3 ^ k) a x : ℝ)) =
        ∑ a ∈ nonMult3Set k, Q a *
          ∑ x ∈ Finset.Icc 1 X, (W x - W (x + 1)) * (allInG G (3 ^ k) a x : ℝ) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit, Finset.sum_congr rfl (fun a ha => congrArg (Q a * ·) (habel_0 a ha))]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  linarith only [hW_step, hLHS_rw, hRHS_rw, hbdry_le, hdrop_tail]

/-- Generalized zero-loss Krasikov integral soundness for ANY `Collatz.step`-invariant grand orbit `G`! -/
private lemma grand_orbit_krasikov_integral_soundness
    {G : ℕ → Prop} (hinv : ∀ n : ℕ, 1 ≤ n → (G n ↔ G (Collatz.step n)))
    {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα0 : 0 < α)
    {Q : ℕ → ℝ} (hQ_nn : ∀ a ∈ nonMult3Set k, 0 ≤ Q a)
    {Qmax : ℝ} (hQmax_pos : 0 < Qmax) (hQ_le : ∀ a ∈ nonMult3Set k, Q a ≤ Qmax)
    (hR_nn : ∀ a ∈ nonMult3Set k, 0 ≤ transferOp k α Q a - Q a)
    {m₀ : ℕ} (hm₀_pos : 1 ≤ m₀) (hm₀_G : G m₀)
    (ha₀_mem : m₀ % 3 ^ k ∈ nonMult3Set k) :
    ∀ X : ℕ, 2 * m₀ ≤ X →
      ((transferOp k α Q (m₀ % 3 ^ k) - Q (m₀ % 3 ^ k)) / Qmax) *
        ((X : ℝ) / (m₀ : ℝ)) ^ α ≤
      (((Finset.Icc 1 X).filter G).card : ℝ) := by
  intro X hX
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hm₀_posR : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀_pos
  have hα_nn : 0 ≤ α := hα0.le
  let W : ℕ → ℝ := powWeight α
  have hW_anti : ∀ x y : ℕ, 1 ≤ x → x ≤ y → W y ≤ W x := fun x y hx hxy => by
    dsimp only [W, powWeight]
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by exact_mod_cast hx) α)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hxy) hα_nn)
  have hall0 : ∀ a, allInG G (3 ^ k) a 0 = 0 := fun a => by unfold allInG; simp
  have hdiff_nn : ∀ a u, (0 : ℝ) ≤ (allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ) := by
    intro a u; cases u with
    | zero => simp
    | succ u => have h := allInG_succ G (3 ^ k) a u; have : allInG G (3 ^ k) a u ≤ allInG G (3 ^ k) a (u + 1) := by omega
                have hR : (allInG G (3 ^ k) a u : ℝ) ≤ (allInG G (3 ^ k) a (u + 1) : ℝ) := by exact_mod_cast this
                simpa using sub_nonneg.mpr hR
  have hdualM_nn : ∀ a ∈ nonMult3Set k, 0 ≤ dualMReal k Q a := by
    intro a _; unfold dualMReal; split_ifs with hcond
    · set r := ((2 * a) % 3 ^ k - 1) / 3
      have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hr_lt : r < 3 ^ (k - 1) := by
        have hlt : (2 * a) % 3 ^ k < 3 * 3 ^ (k - 1) := by rw [← hpow]; exact Nat.mod_lt _ (by positivity)
        dsimp only [r]; omega
      have hmem : ∀ q < 3, r + q * 3 ^ (k - 1) ∈ nonMult3Set k := by
        intro q hq
        simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
        refine ⟨by rw [hpow]; nlinarith, ?_⟩
        have hm3 : (r + q * 3 ^ (k - 1)) % 3 = r % 3 := by
          have hk2 : 3 ∣ 3 ^ (k - 1) := dvd_pow_self 3 (by omega)
          obtain ⟨t, ht⟩ := hk2
          rw [ht, ← mul_assoc, mul_comm q 3, mul_assoc, Nat.add_mul_mod_self_left]
        rw [hm3]; exact hcond.2
      unfold dualMinReal
      exact le_min (hQ_nn _ (by simpa using hmem 0 (by omega)))
        (le_min (hQ_nn _ (by simpa using hmem 1 (by omega))) (hQ_nn _ (hmem 2 (by omega))))
    · exact le_rfl
  have hcore :
      (∑ a ∈ nonMult3Set k, dualMReal k Q a *
        ∑ u ∈ Finset.Icc 1 X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W ((2 * u + 1) / 3)) +
      (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) *
        ∑ u ∈ Finset.Icc 1 (X / 2), ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W (2 * u)) ≤
      ∑ a ∈ nonMult3Set k, Q a *
        ∑ u ∈ Finset.Icc 1 X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W u :=
    grand_orbit_krasikov_abel_core hinv hk hα0 hQ_nn X hX1
  have hsplit_2u : ∀ a ∈ nonMult3Set k,
      ∑ u ∈ Finset.Icc 1 X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W (2 * u) =
      (∑ u ∈ Finset.Icc 1 (X / 2), ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W (2 * u)) +
      (∑ u ∈ Finset.Icc (X / 2 + 1) X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W (2 * u)) := by
    intro a _
    rw [← Finset.sum_union]
    · congr 1; ext u; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    · rw [Finset.disjoint_left]; intro u h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hW_odd_ge : ∀ u : ℕ, 1 ≤ u → u % 3 = 2 → ((3 : ℝ) / 2) ^ α * W u ≤ W ((2 * u + 1) / 3) := by
    intro u hu hu2
    have hnat : 3 * ((2 * u + 1) / 3) ≤ 2 * u := by omega
    have hpos : (0 : ℝ) < (((2 * u + 1) / 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < (2 * u + 1) / 3 by omega)
    have hle : (((2 * u + 1) / 3 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * (u : ℝ) := by
      have hR : 3 * (((2 * u + 1) / 3 : ℕ) : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast hnat
      linarith
    have hpow := Real.rpow_le_rpow hpos.le hle hα_nn
    rw [Real.mul_rpow (by positivity) (by positivity)] at hpow
    dsimp only [W, powWeight]
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      show ((3 : ℝ) / 2) ^ α = ((2 / 3 : ℝ) ^ α)⁻¹ by rw [← Real.inv_rpow (by positivity)]; norm_num,
      ← mul_inv]
    exact inv_anti₀ (Real.rpow_pos_of_pos hpos α) hpow
  have hW_2u_eq : ∀ u : ℕ, 1 ≤ u → W (2 * u) = (2 : ℝ) ^ (-α) * W u := fun u hu => by
    dsimp only [W, powWeight]
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  have hLHS_ge_R :
      ∑ a ∈ nonMult3Set k, (transferOp k α Q a - Q a) *
        ∑ u ∈ Finset.Icc 1 X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W u ≤
      ∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) *
        ∑ u ∈ Finset.Icc (X / 2 + 1) X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W (2 * u) := by
    have hstep_a : ∀ a ∈ nonMult3Set k,
        transferOp k α Q a *
          ∑ u ∈ Finset.Icc 1 X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W u ≤
        dualMReal k Q a *
          ∑ u ∈ Finset.Icc 1 X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W ((2 * u + 1) / 3) +
        Q ((2 * a) % 3 ^ k) *
          ∑ u ∈ Finset.Icc 1 X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W (2 * u) := by
      intro a ha
      unfold transferOp
      rw [add_mul]
      refine add_le_add ?_ ?_
      · by_cases hd0 : dualMReal k Q a = 0
        · simp [hd0]
        · have ha2 : a % 3 = 2 := by
            unfold dualMReal at hd0; split_ifs at hd0 with hcond
            · have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
              have hm3 : ((2 * a) % 3 ^ k) % 3 = (2 * a) % 3 := by rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
              omega
            · exact False.elim (hd0 rfl)
          rw [mul_assoc, mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ (hdualM_nn a ha)
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun u hu => ?_
          have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
          by_cases hmod : u % 3 ^ k = a
          · have hu2 : u % 3 = 2 := by
              have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
              have hm3 : (u % 3 ^ k) % 3 = u % 3 := by rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
              omega
            calc ((3 : ℝ) / 2) ^ α * (((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W u)
                = ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * (((3 : ℝ) / 2) ^ α * W u) := by ring
              _ ≤ ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W ((2 * u + 1) / 3) :=
                  mul_le_mul_of_nonneg_left (hW_odd_ge u hu1 hu2) (hdiff_nn a u)
          · obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
            have h0 : (allInG G (3 ^ k) a (v + 1) : ℝ) - (allInG G (3 ^ k) a v : ℝ) = 0 := by
              rw [allInG_succ]; simp [hmod]
            simp [h0]
      · rw [mul_assoc, mul_left_comm]
        refine le_of_eq (congrArg (Q ((2 * a) % 3 ^ k) * ·) ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [hW_2u_eq u (Finset.mem_Icc.mp hu).1]; ring
    have hsum_all := Finset.sum_le_sum hstep_a
    rw [Finset.sum_add_distrib] at hsum_all
    have h2u_sum : ∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) *
          ∑ u ∈ Finset.Icc 1 X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W (2 * u) =
        (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) *
          ∑ u ∈ Finset.Icc 1 (X / 2), ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W (2 * u)) +
        (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) *
          ∑ u ∈ Finset.Icc (X / 2 + 1) X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W (2 * u)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => by rw [hsplit_2u a ha, mul_add]
    have hsub : ∑ a ∈ nonMult3Set k, (transferOp k α Q a - Q a) *
          ∑ u ∈ Finset.Icc 1 X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W u =
        (∑ a ∈ nonMult3Set k, transferOp k α Q a *
          ∑ u ∈ Finset.Icc 1 X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W u) -
        (∑ a ∈ nonMult3Set k, Q a *
          ∑ u ∈ Finset.Icc 1 X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W u) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
    have hcombine : ∀ A B C D E : ℝ, A ≤ B + (C + D) → B + C ≤ E → A - E ≤ D := fun _ _ _ _ _ h1 h2 => by linarith
    have hsum_all' :
        ∑ a ∈ nonMult3Set k, transferOp k α Q a *
          ∑ u ∈ Finset.Icc 1 X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W u ≤
        (∑ a ∈ nonMult3Set k, dualMReal k Q a *
          ∑ u ∈ Finset.Icc 1 X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W ((2 * u + 1) / 3)) +
        ((∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) *
          ∑ u ∈ Finset.Icc 1 (X / 2), ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W (2 * u)) +
         (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) *
          ∑ u ∈ Finset.Icc (X / 2 + 1) X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W (2 * u))) := by
      rw [← h2u_sum]; exact hsum_all
    rw [hsub]
    exact hcombine _ _ _ _ _ hsum_all' hcore
  have hW_nn : ∀ u : ℕ, 0 ≤ W u := fun u => Real.rpow_nonneg (Nat.cast_nonneg u) (-α)
  -- Lower bound LHS by the single term `(a = m₀ % 3^k, u = m₀)`:
  have hLHS_single : (transferOp k α Q (m₀ % 3 ^ k) - Q (m₀ % 3 ^ k)) * W m₀ ≤
      ∑ a ∈ nonMult3Set k, (transferOp k α Q a - Q a) *
        ∑ u ∈ Finset.Icc 1 X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W u := by
    have h1 : (transferOp k α Q (m₀ % 3 ^ k) - Q (m₀ % 3 ^ k)) *
          ∑ u ∈ Finset.Icc 1 X, ((allInG G (3 ^ k) (m₀ % 3 ^ k) u : ℝ) - (allInG G (3 ^ k) (m₀ % 3 ^ k) (u - 1) : ℝ)) * W u ≤
        ∑ a ∈ nonMult3Set k, (transferOp k α Q a - Q a) *
          ∑ u ∈ Finset.Icc 1 X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W u :=
      Finset.single_le_sum (fun a ha => mul_nonneg (hR_nn a ha)
        (Finset.sum_nonneg fun u _ => mul_nonneg (hdiff_nn a u) (hW_nn u))) ha₀_mem
    have h2 : W m₀ ≤ ∑ u ∈ Finset.Icc 1 X,
        ((allInG G (3 ^ k) (m₀ % 3 ^ k) u : ℝ) - (allInG G (3 ^ k) (m₀ % 3 ^ k) (u - 1) : ℝ)) * W u := by
      have hm₀_mem : m₀ ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨hm₀_pos, by omega⟩
      have hsingle := Finset.single_le_sum (f := fun u =>
        ((allInG G (3 ^ k) (m₀ % 3 ^ k) u : ℝ) - (allInG G (3 ^ k) (m₀ % 3 ^ k) (u - 1) : ℝ)) * W u)
        (fun u _ => mul_nonneg (hdiff_nn _ u) (hW_nn u)) hm₀_mem
      obtain ⟨v, hv⟩ : ∃ v, m₀ = v + 1 := ⟨m₀ - 1, by omega⟩
      have hdiff1 : (allInG G (3 ^ k) (m₀ % 3 ^ k) m₀ : ℝ) - (allInG G (3 ^ k) (m₀ % 3 ^ k) (m₀ - 1) : ℝ) = 1 := by
        conv_lhs => rw [hv, allInG_succ, Nat.add_sub_cancel]
        rw [← hv]; simp [hm₀_G]
      rwa [hdiff1, one_mul] at hsingle
    exact (mul_le_mul_of_nonneg_left h2 (hR_nn _ ha₀_mem)).trans h1
  -- Upper bound RHS by `Qmax * W X * |G ∩ [1, X]|`:
  have hRHS_ub :
      ∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) *
        ∑ u ∈ Finset.Icc (X / 2 + 1) X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W (2 * u) ≤
      Qmax * W X * (((Finset.Icc 1 X).filter G).card : ℝ) := by
    have h1 : ∀ a ∈ nonMult3Set k,
        Q ((2 * a) % 3 ^ k) *
          ∑ u ∈ Finset.Icc (X / 2 + 1) X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W (2 * u) ≤
        Qmax * W X * (allInG G (3 ^ k) a X : ℝ) := by
      intro a ha
      have h2a_mem : (2 * a) % 3 ^ k ∈ nonMult3Set k := by
        have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha ⊢
        refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
        have hm3 : ((2 * a) % 3 ^ k) % 3 = (2 * a) % 3 := by rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
        omega
      have hQ2a_le : Q ((2 * a) % 3 ^ k) ≤ Qmax := hQ_le _ h2a_mem
      have hQ2a_nn : 0 ≤ Q ((2 * a) % 3 ^ k) := hQ_nn _ h2a_mem
      have hsum_u : ∑ u ∈ Finset.Icc (X / 2 + 1) X,
            ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W (2 * u) ≤
          W X * (allInG G (3 ^ k) a X : ℝ) := by
        calc ∑ u ∈ Finset.Icc (X / 2 + 1) X,
              ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W (2 * u)
            ≤ ∑ u ∈ Finset.Icc (X / 2 + 1) X,
              ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W X :=
              Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
                (hW_anti X (2 * u) hX1 (by have := (Finset.mem_Icc.mp hu).1; omega)) (hdiff_nn a u)
          _ ≤ ∑ u ∈ Finset.Icc 1 X,
              ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ)) * W X :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hu).1; omega, (Finset.mem_Icc.mp hu).2⟩)
                (fun u _ _ => mul_nonneg (hdiff_nn a u) (hW_nn X))
          _ = (∑ u ∈ Finset.Icc 1 X, ((allInG G (3 ^ k) a u : ℝ) - (allInG G (3 ^ k) a (u - 1) : ℝ))) * W X := by
              rw [← Finset.sum_mul]
          _ = W X * (allInG G (3 ^ k) a X : ℝ) := by
              rw [sum_increments_eq_w289 (fun m => (allInG G (3 ^ k) a m : ℝ)) (by simp [hall0]) X, mul_comm]
      calc Q ((2 * a) % 3 ^ k) * _
          ≤ Qmax * (W X * (allInG G (3 ^ k) a X : ℝ)) :=
            mul_le_mul hQ2a_le hsum_u (Finset.sum_nonneg fun u _ => mul_nonneg (hdiff_nn a u) (hW_nn (2 * u))) hQmax_pos.le
        _ = Qmax * W X * (allInG G (3 ^ k) a X : ℝ) := by ring
    have hsum_card : ∑ a ∈ nonMult3Set k, (allInG G (3 ^ k) a X : ℝ) ≤ (((Finset.Icc 1 X).filter G).card : ℝ) := by
      have hnat : ∑ a ∈ nonMult3Set k, allInG G (3 ^ k) a X ≤ ((Finset.Icc 1 X).filter G).card := by
        unfold allInG
        rw [← Finset.card_biUnion]
        · refine Finset.card_le_card fun n hn => ?_
          rcases Finset.mem_biUnion.mp hn with ⟨a, _, hna⟩
          rcases Finset.mem_filter.mp hna with ⟨hIcc, _, hGn⟩
          exact Finset.mem_filter.mpr ⟨hIcc, hGn⟩
        · intro a₁ _ a₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
          intro n h₁ h₂
          exact hne ((Finset.mem_filter.mp h₁).2.1.symm.trans (Finset.mem_filter.mp h₂).2.1)
      exact_mod_cast hnat
    calc _ ≤ ∑ a ∈ nonMult3Set k, Qmax * W X * (allInG G (3 ^ k) a X : ℝ) := Finset.sum_le_sum h1
      _ = Qmax * W X * ∑ a ∈ nonMult3Set k, (allInG G (3 ^ k) a X : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ Qmax * W X * (((Finset.Icc 1 X).filter G).card : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_card (mul_nonneg hQmax_pos.le (hW_nn X))
  -- Divide by `Qmax * W X > 0`:
  have hWX_pos : 0 < W X := Real.rpow_pos_of_pos hX_pos (-α)
  have hfinal : (transferOp k α Q (m₀ % 3 ^ k) - Q (m₀ % 3 ^ k)) * W m₀ ≤
      Qmax * W X * (((Finset.Icc 1 X).filter G).card : ℝ) :=
    hLHS_single.trans (hLHS_ge_R.trans hRHS_ub)
  have hdiv : ((transferOp k α Q (m₀ % 3 ^ k) - Q (m₀ % 3 ^ k)) / Qmax) * (W m₀ / W X) ≤
      (((Finset.Icc 1 X).filter G).card : ℝ) := by
    rw [show ((transferOp k α Q (m₀ % 3 ^ k) - Q (m₀ % 3 ^ k)) / Qmax) * (W m₀ / W X) =
        ((transferOp k α Q (m₀ % 3 ^ k) - Q (m₀ % 3 ^ k)) * W m₀) / (Qmax * W X) by ring]
    exact (div_le_iff₀ (mul_pos hQmax_pos hWX_pos)).mpr (by linarith)
  have hratio : W m₀ / W X = ((X : ℝ) / (m₀ : ℝ)) ^ α := by
    dsimp only [W, powWeight]
    rw [Real.rpow_neg hm₀_posR.le, Real.rpow_neg hX_pos.le, Real.div_rpow hX_pos.le hm₀_posR.le]
    have h1 : (X : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hX_pos α).ne'
    have h2 : (m₀ : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hm₀_posR α).ne'
    field_simp
  rwa [hratio] at hdiv

private lemma C_op_sup_le_w289 {k : ℕ} {α M : ℝ} (hα : (1 / 2 : ℝ) < α) (hα1 : α < 1)
    {f : ZMod (3 ^ k) → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_le : ∀ x, f x ≤ M) (x : ZMod (3 ^ k)) :
    C_op k α f x ≤ 9 * M := by
  have hM_nn : 0 ≤ M := le_trans (hf_nn x) (hf_le x)
  have hα_pos : 0 < α := by linarith
  have hr_nn : 0 ≤ (2 : ℝ) ^ (-α) := by positivity
  have hr_lt1 : (2 : ℝ) ^ (-α) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα_pos)
  have h3a : (3 : ℝ) ^ α ≤ 3 := by
    calc (3 : ℝ) ^ α ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le
      _ = 3 := Real.rpow_one 3
  have hgeom : Summable (fun e : ℕ => ((3 : ℝ) ^ α * (2 : ℝ) ^ (-α) * M) * ((2 : ℝ) ^ (-α)) ^ e) :=
    (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left _
  have hterm : ∀ e : ℕ,
      (3 : ℝ) ^ α * (2 : ℝ) ^ (-((e + 1 : ℕ) : ℝ) * α) *
        (if ((2 : ZMod (3 ^ k)) ^ (e + 1) * x).val % 3 = 1 then
          f ((((2 : ZMod (3 ^ k)) ^ (e + 1) * x).val - 1) / 3 : ℕ) else 0) ≤
      ((3 : ℝ) ^ α * (2 : ℝ) ^ (-α) * M) * ((2 : ℝ) ^ (-α)) ^ e := by
    intro e
    have hpow_eq : (2 : ℝ) ^ (-((e + 1 : ℕ) : ℝ) * α) = (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ e := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) e, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    rw [hpow_eq]
    have hif : (if ((2 : ZMod (3 ^ k)) ^ (e + 1) * x).val % 3 = 1 then
        f ((((2 : ZMod (3 ^ k)) ^ (e + 1) * x).val - 1) / 3 : ℕ) else 0) ≤ M := by
      split_ifs <;> [exact hf_le _; exact hM_nn]
    calc (3 : ℝ) ^ α * ((2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ e) * _
        ≤ (3 : ℝ) ^ α * ((2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ e) * M := mul_le_mul_of_nonneg_left hif (by positivity)
      _ = ((3 : ℝ) ^ α * (2 : ℝ) ^ (-α) * M) * ((2 : ℝ) ^ (-α)) ^ e := by ring
  have hsum_le : C_op k α f x ≤ ((3 : ℝ) ^ α * (2 : ℝ) ^ (-α) * M) * (1 - (2 : ℝ) ^ (-α))⁻¹ := by
    unfold C_op
    have h1 := (C_op_summable hα_pos f x).tsum_le_tsum hterm hgeom
    rwa [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1] at h1
  have h2a_gt : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ α := by
    have h1 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα.le
    have h2 : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]; norm_num
    exact h2.trans h1
  have hfrac_le : (2 : ℝ) ^ (-α) * (1 - (2 : ℝ) ^ (-α))⁻¹ ≤ 3 := by
    have h1m : 0 < 1 - (2 : ℝ) ^ (-α) := by linarith
    have hle34 : (2 : ℝ) ^ (-α) ≤ 3 / 4 := by
      rw [Real.rpow_neg (by norm_num), inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; exact h2a_gt
    rw [← div_eq_mul_inv, div_le_iff₀ h1m]; linarith
  calc C_op k α f x ≤ ((3 : ℝ) ^ α * (2 : ℝ) ^ (-α) * M) * (1 - (2 : ℝ) ^ (-α))⁻¹ := hsum_le
    _ = ((3 : ℝ) ^ α * ((2 : ℝ) ^ (-α) * (1 - (2 : ℝ) ^ (-α))⁻¹)) * M := by ring
    _ ≤ (3 * 3) * M := mul_le_mul_of_nonneg_right (mul_le_mul h3a hfrac_le (by positivity) (by norm_num)) hM_nn
    _ = 9 * M := by ring

private lemma C_op_iterate_sup_le_w289 {k : ℕ} {α M : ℝ} (hα : (1 / 2 : ℝ) < α) (hα1 : α < 1)
    {f : ZMod (3 ^ k) → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_le : ∀ x, f x ≤ M) :
    ∀ j : ℕ, ∀ x : ZMod (3 ^ k), (C_op k α)^[j] f x ≤ 9 ^ j * M := by
  intro j; induction j with
  | zero => intro x; simpa using hf_le x
  | succ j ih =>
    intro x; rw [Function.iterate_succ_apply']
    calc C_op k α ((C_op k α)^[j] f) x ≤ 9 * (9 ^ j * M) :=
          C_op_sup_le_w289 hα hα1 (C_op_iterate_nonneg hf_nn j) ih x
      _ = 9 ^ (j + 1) * M := by rw [pow_succ']; ring

/-- Uniform quasi-polynomial Krasikov dual certificate valid for EVERY witness `m₀ % 9 ∈ {2, 8}`! -/
private lemma quasipoly_krasikov_uniform_mod9_witness :
    ∃ (β₀ C_m c_m : ℝ) (h₁ : ℕ), 0 < β₀ ∧ 0 < C_m ∧ 0 < c_m ∧ 12 ≤ h₁ ∧
      ∀ h : ℕ, h₁ ≤ h →
        let p := 101 * h
        let n := 101 * h ^ 2
        let k := n + p + 1
        let η := C_m * Real.exp (-c_m * (Real.log (h : ℝ)) ^ 2)
        let δ := 21 * η / (n : ℝ)
        let α := 1 - δ
        (1 / 2 : ℝ) < α ∧ α < 1 ∧
        ∃ Q : ℕ → ℝ,
          (∀ a ∈ nonMult3Set k, 0 ≤ Q a) ∧
          (∀ a ∈ nonMult3Set k, Q a ≤ (3 : ℝ) ^ (3 * k)) ∧
          (∀ a ∈ nonMult3Set k, 0 ≤ transferOp k α Q a - Q a) ∧
          (∀ m₀ : ℕ, (m₀ % 9 = 2 ∨ m₀ % 9 = 8) →
            m₀ % 3 ^ k ∈ nonMult3Set k ∧
            (β₀ / 80) * η ≤ transferOp k α Q (m₀ % 3 ^ k) - Q (m₀ % 3 ^ k)) := by
  obtain ⟨β₀, hβ₀, ⟨C_m, c_m, h₀, hCm, hcm, hh₀2, hminor⟩, _⟩ :=
    theorem_unconditional_h1_uniform_unit_density_floor
  set L_half : ℝ := Real.sqrt (Real.log (42 * C_m + 1) / c_m)
  set h₁ : ℕ := max (max h₀ 12) (Nat.ceil (Real.exp L_half) + 1)
  refine ⟨β₀, C_m, c_m, h₁, hβ₀, hCm, hcm, le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro h hh
  have hh0 : h₀ ≤ h := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hh)
  have hh12 : 12 ≤ h := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hh)
  set p := 101 * h
  set n := 101 * h ^ 2
  set k := n + p + 1
  have hk2 : 2 ≤ k := by dsimp only [k, n, p]; nlinarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by dsimp only [n]; nlinarith)
  set η : ℝ := C_m * Real.exp (-c_m * (Real.log (h : ℝ)) ^ 2)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_small : 21 * η ≤ 1 / 2 := by
    have h1 : Nat.ceil (Real.exp L_half) ≤ h := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hh)
    have h2 : Real.exp L_half ≤ (h : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have h3 : L_half ≤ Real.log (h : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) h2; rwa [Real.log_exp] at this
    have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
    have harg : 1 ≤ 42 * C_m + 1 := by linarith
    rw [Real.sq_sqrt (div_nonneg (Real.log_nonneg harg) hcm.le), div_le_iff₀ hcm] at h4
    have h5 := Real.exp_le_exp.mpr (show Real.log (42 * C_m + 1) ≤ c_m * (Real.log (h : ℝ)) ^ 2 by linarith)
    rw [Real.exp_log (by positivity)] at h5
    dsimp only [η]
    rw [show -c_m * (Real.log (h : ℝ)) ^ 2 = -(c_m * (Real.log (h : ℝ)) ^ 2) by ring,
      Real.exp_neg, ← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hη_half : η ≤ 1 / 2 := by linarith
  set δ : ℝ := 21 * η / (n : ℝ)
  set α : ℝ := 1 - δ
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt_half : δ < 1 / 2 := by
    dsimp only [δ]; rw [div_lt_iff₀ (by linarith)]
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by dsimp only [n]; nlinarith)
    linarith
  have hα_half : (1 / 2 : ℝ) < α := by dsimp only [α]; linarith
  have hα_pos : 0 < α := by linarith
  have hα_lt1 : α < 1 := by dsimp only [α]; linarith
  refine ⟨hα_half, hα_lt1, ?_⟩
  obtain ⟨g, hg_nn, hg_zero, hg_supp, hg_pt, hg_mass, hg_fl⟩ := hminor h hh0 p le_rfl
  let f_p : ZMod (3 ^ p) → ℝ := fun z => ∑ s ∈ Finset.range (3 * n + 1), g s z
  have hfp_nn : ∀ y, 0 ≤ f_p y := fun y => Finset.sum_nonneg fun s _ => hg_nn s y
  have hfp_mean : 1 - η ≤ haarMean p f_p := by dsimp only [f_p]; rw [haarMean_sum]; exact hg_mass
  have hfp_le : ∀ y : ZMod (3 ^ p), f_p y ≤ (3 : ℝ) ^ (n + p) := by
    intro y
    have hlift : coarseProjLe (by have : h ≤ h ^ 2 := Nat.le_self_pow (by decide) h; nlinarith : p ≤ n + p)
        (y.val : ZMod (3 ^ (n + p))) = y := by rw [map_natCast, ZMod.natCast_zmod_val]
    have hsum_le : f_p y ≤ (3 : ℝ) ^ (n + p) * ∑ s ∈ Finset.range (3 * n + 1), shellProb n s := by
      dsimp only [f_p]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      have hpt := hg_pt s (y.val : ZMod (3 ^ (n + p))); rw [hlift] at hpt
      have hcard : (((wordShell n s).filter (fun w => realBackOffset w ≤ Real.exp (2 * c_m * (Real.log (h : ℝ)) ^ 2) + 1 ∧
          backPoint (n + p) w = (y.val : ZMod (3 ^ (n + p))))).card : ℝ) ≤ ((wordShell n s).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ (wordShell n s))
      calc g s y ≤ (3 : ℝ) ^ (n + p) * (1 / 2 : ℝ) ^ s * ((wordShell n s).card : ℝ) :=
            hpt.trans (mul_le_mul_of_nonneg_left hcard (by positivity))
        _ = (3 : ℝ) ^ (n + p) * shellProb n s := by unfold shellProb; ring
    have hshell_le1 : ∑ s ∈ Finset.range (3 * n + 1), shellProb n s ≤ 1 := by
      rw [← shellProb_tsum_eq_one n]; exact (shellProb_summable n).sum_le_tsum _ (fun s _ => shellProb_nonneg n s)
    exact hsum_le.trans ((mul_le_mul_of_nonneg_left hshell_le1 (by positivity)).trans_eq (mul_one _))
  let f : ZMod (3 ^ k) → ℝ := fun x => f_p (coarseProjLe (by omega : p ≤ k) x)
  have hf_nn : ∀ x, 0 ≤ f x := fun x => hfp_nn _
  have hf_le : ∀ x, f x ≤ (3 : ℝ) ^ (n + p) := fun x => hfp_le _
  have hf_per : IsPeriodicMod p (by omega : p ≤ k) f := fun x y hxy => by dsimp only [f]; rw [hxy]
  have hamp_ge : 1 + (1 / 20 : ℝ) * η ≤ (2 : ℝ) ^ (δ * (n : ℝ) / 5) * (1 - η) := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2ge : 1 + δ * (n : ℝ) / 10 ≤ (2 : ℝ) ^ (δ * (n : ℝ) / 5) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 := Real.add_one_le_exp (Real.log 2 * (δ * (n : ℝ) / 5))
      have hdn_pos : 0 < δ * (n : ℝ) := mul_pos hδ_pos (by linarith)
      have h2 : δ * (n : ℝ) / 10 ≤ Real.log 2 * (δ * (n : ℝ) / 5) := by nlinarith
      linarith
    have hδn : δ * (n : ℝ) = 21 * η := by dsimp only [δ]; rw [div_mul_cancel₀ _ (by linarith)]
    have hprod : 1 + (1 / 20 : ℝ) * η ≤ (1 + δ * (n : ℝ) / 10) * (1 - η) := by
      rw [hδn]
      have hrew : (1 + 21 * η / 10) * (1 - η) = 1 + η * (11 / 10 - 21 / 10 * η) := by ring
      rw [hrew]; nlinarith
    exact hprod.trans (mul_le_mul_of_nonneg_right h2ge (by linarith))
  have hCn_ge : ∀ x : ZMod (3 ^ k), (2 : ℝ) ^ (δ * (n : ℝ) / 5) * (1 - η) * f x ≤ (C_op k α)^[n] f x := by
    intro x
    set x_np : ZMod (3 ^ (n + p)) := coarseProjLe (by omega : n + p ≤ k) x
    set x_p : ZMod (3 ^ p) := coarseProjLe (by omega : p ≤ k) x
    let W : Finset (List ℕ) := (Finset.range (3 * n + 1)).biUnion (wordShell n)
    have hW_spec : ∀ w ∈ W, w.length = n ∧ ∀ e ∈ w, 1 ≤ e := fun w hw => by
      rcases Finset.mem_biUnion.mp hw with ⟨s, _, hws⟩; exact ⟨(mem_wordShell.mp hws).1, (mem_wordShell.mp hws).2.1⟩
    have hbase := C_op_iterate_ge_wordSum hα_pos hfp_nn (by omega : p ≤ k) n (by omega : n + p ≤ k) W hW_spec x
    have hdisj : (Finset.range (3 * n + 1) : Set ℕ).PairwiseDisjoint (wordShell n) := by
      intro s₁ _ s₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro w hw₁ hw₂; exact hne ((mem_wordShell.mp hw₁).2.2.symm.trans (mem_wordShell.mp hw₂).2.2)
    have hW_sum :
        ∑ w ∈ W, (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(w.sum : ℝ) * α) *
          (∑ y : ZMod (3 ^ p), if wordAffine n p w y = x_np then f_p y else 0) =
        ∑ s ∈ Finset.range (3 * n + 1), (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) *
          ∑ y : ZMod (3 ^ p), f_p y * (((wordShell n s).filter (fun w => wordAffine n p w y = x_np)).card : ℝ) := by
      dsimp only [W]; rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hcongr : ∑ w ∈ wordShell n s, (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(w.sum : ℝ) * α) *
            (∑ y : ZMod (3 ^ p), if wordAffine n p w y = x_np then f_p y else 0) =
          (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) *
            ∑ w ∈ wordShell n s, ∑ y : ZMod (3 ^ p), if wordAffine n p w y = x_np then f_p y else 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w hw => by rw [(mem_wordShell.mp hw).2.2]
      rw [hcongr, Finset.sum_comm]; congr 1
      exact Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcard_lb : ∀ s ∈ Finset.range (3 * n + 1), ∀ y : ZMod (3 ^ p),
        (3 : ℝ) ^ (-(n + p : ℤ)) * (2 : ℝ) ^ s * g s x_p ≤
        (((wordShell n s).filter (fun w => wordAffine n p w y = x_np)).card : ℝ) := by
      intro s _ y
      set z_y : ZMod (3 ^ (n + p)) :=
        x_np - (3 : ZMod (3 ^ (n + p))) ^ n * ((2 : ZMod (3 ^ (n + p)))⁻¹) ^ s * (y.val : ZMod (3 ^ (n + p)))
      have hp_le_n : p ≤ n := by dsimp only [p, n]; nlinarith
      have hproj_zy : coarseProjLe (by have : h ≤ h ^ 2 := Nat.le_self_pow (by decide) h; nlinarith : p ≤ n + p) z_y = x_p := by
        dsimp only [z_y, x_np, x_p]; rw [map_sub, coarseProjLe_comp, map_mul, map_mul, map_pow, map_ofNat]
        have h3n0 : (3 : ZMod (3 ^ p)) ^ n = 0 := by
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff (3 ^ n) (3 ^ p)).mpr (Nat.pow_dvd_pow 3 hp_le_n)
        rw [h3n0, zero_mul, zero_mul, sub_zero]
      have hpt := hg_pt s z_y; rw [hproj_zy] at hpt
      have hsub_filt : (wordShell n s).filter (fun w => realBackOffset w ≤ Real.exp (2 * c_m * (Real.log (h : ℝ)) ^ 2) + 1 ∧ backPoint (n + p) w = z_y) ⊆
          (wordShell n s).filter (fun w => wordAffine n p w y = x_np) := fun w hw => by
        rcases Finset.mem_filter.mp hw with ⟨hws, _, hbp⟩
        refine Finset.mem_filter.mpr ⟨hws, ?_⟩; unfold wordAffine; rw [hbp, (mem_wordShell.mp hws).2.2]; dsimp only [z_y]; ring
      have hcard_le : (((wordShell n s).filter (fun w => realBackOffset w ≤ Real.exp (2 * c_m * (Real.log (h : ℝ)) ^ 2) + 1 ∧ backPoint (n + p) w = z_y)).card : ℝ) ≤
          (((wordShell n s).filter (fun w => wordAffine n p w y = x_np)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_filt
      have hpt2 := hpt.trans (mul_le_mul_of_nonneg_left hcard_le (by positivity))
      have hmul := mul_le_mul_of_nonneg_left hpt2 (show 0 ≤ (3 : ℝ) ^ (-(n + p : ℤ)) * (2 : ℝ) ^ s by positivity)
      refine hmul.trans_eq ?_
      have h3c : (3 : ℝ) ^ (-(n + p : ℤ)) * (3 : ℝ) ^ (n + p) = 1 := by
        rw [show (-(n + p : ℤ)) = -((n + p : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
      have h2c : (2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s = 1 := by rw [← mul_pow]; norm_num
      calc _ = ((3 : ℝ) ^ (-(n + p : ℤ)) * (3 : ℝ) ^ (n + p)) * ((2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s) *
              (((wordShell n s).filter (fun w => wordAffine n p w y = x_np)).card : ℝ) := by ring
        _ = _ := by rw [h3c, h2c, one_mul, one_mul]
    have hexp_ge : ∀ s : ℕ, 9 * n ≤ 5 * s →
        (2 : ℝ) ^ (δ * (n : ℝ) / 5) ≤ (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) * ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s) := by
      intro s hs9
      have hrew : (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) * ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s) =
          ((2 : ℝ) ^ (5 * s) / (3 : ℝ) ^ (5 * n)) ^ (δ / 5) := by
        rw [Real.div_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (2 : ℝ) (5 * s), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast (3 : ℝ) (5 * n), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
          div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
        have h3eq : (3 : ℝ) ^ ((n : ℝ) * α) * (3 : ℝ) ^ (-(n : ℤ)) = (3 : ℝ) ^ (-(((5 * n : ℕ) : ℝ) * (δ / 5))) := by
          rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast (3 : ℝ) n, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; congr 1; dsimp only [α]; push_cast; ring
        have h2eq : (2 : ℝ) ^ (-(s : ℝ) * α) * (2 : ℝ) ^ s = (2 : ℝ) ^ (((5 * s : ℕ) : ℝ) * (δ / 5)) := by
          rw [← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; dsimp only [α]; push_cast; ring
        calc _ = ((2 : ℝ) ^ (-(s : ℝ) * α) * (2 : ℝ) ^ s) * ((3 : ℝ) ^ ((n : ℝ) * α) * (3 : ℝ) ^ (-(n : ℤ))) := by ring
          _ = _ := by rw [h2eq, h3eq]
      rw [hrew]
      have hratio : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (5 * s) / (3 : ℝ) ^ (5 * n) := by
        rw [le_div_iff₀ (by positivity)]
        have h2s : (2 : ℝ) ^ (9 * n) ≤ (2 : ℝ) ^ (5 * s) := pow_le_pow_right₀ (by norm_num) hs9
        have h512 : (2 : ℝ) ^ n * (3 : ℝ) ^ (5 * n) ≤ (2 : ℝ) ^ (9 * n) := by
          rw [pow_mul (3 : ℝ) 5 n, pow_mul (2 : ℝ) 9 n, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (by norm_num : (2 : ℝ) * 3 ^ 5 ≤ 2 ^ 9) n
        exact h512.trans h2s
      have hpow := Real.rpow_le_rpow (by positivity) hratio (show 0 ≤ δ / 5 by positivity)
      refine hpow.trans_eq' ?_
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    have hstep_sum :
        (2 : ℝ) ^ (δ * (n : ℝ) / 5) * (1 - η) * f x ≤
        ∑ s ∈ Finset.range (3 * n + 1), (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) *
          ∑ y : ZMod (3 ^ p), f_p y * (((wordShell n s).filter (fun w => wordAffine n p w y = x_np)).card : ℝ) := by
      have h1 :
          ∑ s ∈ Finset.range (3 * n + 1), (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) *
            ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s) * g s x_p * haarMean p f_p ≤
          ∑ s ∈ Finset.range (3 * n + 1), (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) *
            ∑ y : ZMod (3 ^ p), f_p y * (((wordShell n s).filter (fun w => wordAffine n p w y = x_np)).card : ℝ) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hinner : ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s) * g s x_p * haarMean p f_p ≤
            ∑ y : ZMod (3 ^ p), f_p y * (((wordShell n s).filter (fun w => wordAffine n p w y = x_np)).card : ℝ) := by
          have hrew_in : ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s) * g s x_p * haarMean p f_p =
              ∑ y : ZMod (3 ^ p), f_p y * ((3 : ℝ) ^ (-(n + p : ℤ)) * (2 : ℝ) ^ s * g s x_p) := by
            unfold haarMean; rw [← Finset.sum_mul]
            have h3split : (3 : ℝ) ^ (-(n + p : ℤ)) = (3 : ℝ) ^ (-(n : ℤ)) * (3 : ℝ) ^ (-(p : ℤ)) := by
              rw [show (-(n + p : ℤ)) = (-(n : ℤ)) + (-(p : ℤ)) by omega, zpow_add₀ (by norm_num)]
            rw [h3split]; ring
          rw [hrew_in]
          exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hcard_lb s hs y) (hfp_nn y)
        calc _ = (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) * (((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s) * g s x_p * haarMean p f_p) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hinner (by positivity)
      have h2 : (2 : ℝ) ^ (δ * (n : ℝ) / 5) * (1 - η) * f x ≤
          ∑ s ∈ Finset.range (3 * n + 1), (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) *
            ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s) * g s x_p * haarMean p f_p := by
        have hfx_eq : f x = ∑ s ∈ Finset.range (3 * n + 1), g s x_p := rfl
        rw [hfx_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun s _ => ?_
        by_cases h9 : 9 * n ≤ 5 * s
        · have h1' : (2 : ℝ) ^ (δ * (n : ℝ) / 5) * (1 - η) ≤
              ((3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) * ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s)) * haarMean p f_p :=
            mul_le_mul (hexp_ge s h9) hfp_mean (by linarith) (by positivity)
          calc _ ≤ (((3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) * ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s)) * haarMean p f_p) * g s x_p :=
                mul_le_mul_of_nonneg_right h1' (hg_nn s x_p)
            _ = _ := by ring
        · rw [hg_supp s x_p (fun ⟨h9', _⟩ => h9 h9')]; ring_nf; exact le_rfl
      exact h2.trans h1
    exact hstep_sum.trans (hW_sum ▸ hbase)
  let Q_z : ZMod (3 ^ k) → ℝ := fun x => ∑ j ∈ Finset.range n, (C_op k α)^[j + 1] f x
  have hQz_nn : ∀ x, 0 ≤ Q_z x := fun x => Finset.sum_nonneg fun j _ => C_op_iterate_nonneg hf_nn (j + 1) x
  have hQz_zero : ∀ x : ZMod (3 ^ k), 3 ∣ x.val → Q_z x = 0 := fun x hx =>
    Finset.sum_eq_zero fun j _ => by rw [Function.iterate_succ_apply']; exact C_op_zero_of_dvd_three (by omega) α _ hx
  have hQz_per : IsPeriodicMod (k - 1) (by omega : k - 1 ≤ k) Q_z := by
    intro x y hxy; dsimp only [Q_z]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    have hpj : p + (j + 1) ≤ k - 1 := by dsimp only [k]; omega
    have hproj_pj : coarseProjLe (by omega : p + (j + 1) ≤ k) x = coarseProjLe (by omega : p + (j + 1) ≤ k) y := by
      have h1 := congrArg (coarseProjLe hpj) hxy; rwa [coarseProjLe_comp, coarseProjLe_comp] at h1
    exact C_op_iterate_periodic α (by omega : p ≤ k) hf_per (j + 1) (by omega) x y hproj_pj
  have hQz_le : ∀ x : ZMod (3 ^ k), Q_z x ≤ (3 : ℝ) ^ (3 * k) := by
    intro x
    have hsum : Q_z x ≤ (n : ℝ) * (9 : ℝ) ^ n * (3 : ℝ) ^ (n + p) := by
      dsimp only [Q_z]
      calc ∑ j ∈ Finset.range n, (C_op k α)^[j + 1] f x
          ≤ ∑ j ∈ Finset.range n, (9 : ℝ) ^ (j + 1) * (3 : ℝ) ^ (n + p) :=
            Finset.sum_le_sum fun j _ => C_op_iterate_sup_le_w289 hα_half hα_lt1 hf_nn hf_le (j + 1) x
        _ ≤ ∑ _j ∈ Finset.range n, (9 : ℝ) ^ n * (3 : ℝ) ^ (n + p) :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt (Finset.mem_range.mp hj))) (by positivity)
        _ = (n : ℝ) * (9 : ℝ) ^ n * (3 : ℝ) ^ (n + p) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hn_le_3p : (n : ℝ) ≤ (3 : ℝ) ^ p := by
      have h1 : n ≤ 3 ^ p := by
        have h101 : n ≤ 2 ^ (2 * h + 7) := by
          have hh2 : h ^ 2 ≤ 2 ^ (2 * h) := by
            have : h ≤ 2 ^ h := Nat.lt_two_pow_self.le
            calc h ^ 2 = h * h := sq h
              _ ≤ 2 ^ h * 2 ^ h := Nat.mul_le_mul this this
              _ = 2 ^ (2 * h) := by rw [← pow_add, two_mul]
          dsimp only [n]
          calc 101 * h ^ 2 ≤ 128 * 2 ^ (2 * h) := Nat.mul_le_mul (by decide) hh2
            _ = 2 ^ (2 * h + 7) := by rw [pow_add]; ring
        exact h101.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans
          (Nat.pow_le_pow_right (by decide) (by dsimp only [p]; omega)))
      exact_mod_cast h1
    have h9n : (9 : ℝ) ^ n = (3 : ℝ) ^ (2 * n) := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul]
    calc Q_z x ≤ (n : ℝ) * (9 : ℝ) ^ n * (3 : ℝ) ^ (n + p) := hsum
      _ ≤ (3 : ℝ) ^ p * (3 : ℝ) ^ (2 * n) * (3 : ℝ) ^ (n + p) := by rw [h9n]; gcongr
      _ = (3 : ℝ) ^ (3 * n + 2 * p) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ (3 : ℝ) ^ (3 * k) := pow_le_pow_right₀ (by norm_num) (by dsimp only [k]; omega)
  let Q_nat : ℕ → ℝ := fun a => Q_z (a : ZMod (3 ^ k))
  have hQ_res : ∀ a ∈ nonMult3Set k,
      transferOp k α Q_nat a - Q_nat a =
        ((3 : ℝ) / 2) ^ α * M_lin k (fun z => (C_op k α)^[n] f z - f z) (a : ZMod (3 ^ k)) := by
    intro a ha
    have ha_lt : a < 3 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    unfold transferOp; dsimp only [Q_nat]
    rw [dualMReal_eq_M_lin hk2 hQz_zero hQz_per ha_lt]
    have h2a_cast : (((2 * a) % 3 ^ k : ℕ) : ZMod (3 ^ k)) = 2 * (a : ZMod (3 ^ k)) := by
      rw [ZMod.natCast_mod]; push_cast; rfl
    rw [h2a_cast]
    have hM_sum : M_lin k Q_z (a : ZMod (3 ^ k)) = ∑ j ∈ Finset.range n, M_lin k ((C_op k α)^[j + 1] f) (a : ZMod (3 ^ k)) := by
      unfold M_lin; dsimp only [Q_z]; split_ifs <;> [rfl; simp]
    have hsub_sum : Q_z (a : ZMod (3 ^ k)) - (2 : ℝ) ^ (-α) * U_op k Q_z (a : ZMod (3 ^ k)) =
        ((3 : ℝ) / 2) ^ α * ∑ j ∈ Finset.range n, M_lin k ((C_op k α)^[j] f) (a : ZMod (3 ^ k)) := by
      dsimp only [U_op, Q_z]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [Function.iterate_succ_apply']; exact C_op_shift_identity hα_pos _ _
    have htele := Finset.sum_range_sub (fun j => M_lin k ((C_op k α)^[j] f) (a : ZMod (3 ^ k))) n
    rw [Finset.sum_sub_distrib, Function.iterate_zero_apply] at htele
    have hM_sub : M_lin k ((C_op k α)^[n] f) (a : ZMod (3 ^ k)) - M_lin k f (a : ZMod (3 ^ k)) =
        M_lin k (fun z => (C_op k α)^[n] f z - f z) (a : ZMod (3 ^ k)) := by unfold M_lin; split_ifs <;> ring
    dsimp only [U_op] at hsub_sum
    rw [hM_sum, ← hM_sub, ← htele]; linarith
  refine ⟨Q_nat, fun a _ => hQz_nn _, fun a _ => hQz_le _, fun a ha => ?_, fun m₀ hm₀9 => ?_⟩
  · rw [hQ_res a ha]; refine mul_nonneg (by positivity) ?_; unfold M_lin
    split_ifs
    · have hge := hCn_ge ((((2 * (a : ZMod (3 ^ k))).val - 1) / 3 : ℕ) : ZMod (3 ^ k))
      have hfx := hf_nn ((((2 * (a : ZMod (3 ^ k))).val - 1) / 3 : ℕ) : ZMod (3 ^ k))
      nlinarith
    · exact le_rfl
  · -- Uniform evaluation for ANY `m₀` with `m₀ % 9 ∈ {2, 8}`!
    have h9_dvd : 9 ∣ 3 ^ k := (show 9 = 3 ^ 2 by decide) ▸ Nat.pow_dvd_pow 3 hk2
    have hmod9_a : (m₀ % 3 ^ k) % 9 = m₀ % 9 := Nat.mod_mod_of_dvd m₀ h9_dvd
    have ha_mem : m₀ % 3 ^ k ∈ nonMult3Set k := by
      simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt _ (by positivity), by omega⟩
    refine ⟨ha_mem, ?_⟩
    rw [hQ_res (m₀ % 3 ^ k) ha_mem]
    unfold M_lin
    have h2a_val : (2 * ((m₀ % 3 ^ k : ℕ) : ZMod (3 ^ k))).val = (2 * m₀) % 3 ^ k := by
      rw [show (2 : ZMod (3 ^ k)) * ((m₀ % 3 ^ k : ℕ) : ZMod (3 ^ k)) =
        ((2 * (m₀ % 3 ^ k) : ℕ) : ZMod (3 ^ k)) by push_cast; rfl, ZMod.val_natCast,
        Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [h2a_val]
    have h2m_mod9 : ((2 * m₀) % 3 ^ k) % 9 = (2 * m₀) % 9 := Nat.mod_mod_of_dvd (2 * m₀) h9_dvd
    have h2m_mod3 : ((2 * m₀) % 3 ^ k) % 3 = 1 := by omega
    rw [ite_eq_left h2m_mod3]
    set y_nat : ℕ := ((2 * m₀) % 3 ^ k - 1) / 3
    have hy_mod3 : y_nat % 3 ≠ 0 := by dsimp only [y_nat]; omega
    have hf_eq : f (y_nat : ZMod (3 ^ k)) = f_p (y_nat : ZMod (3 ^ p)) := by
      dsimp only [f]; rw [map_natCast]
    have hy_ndvd : ¬ 3 ∣ (y_nat : ZMod (3 ^ p)).val := by
      rw [ZMod.val_natCast]
      have h3p : 3 ∣ 3 ^ p := dvd_pow_self 3 (by dsimp only [p]; omega)
      have hm3 : (y_nat % 3 ^ p) % 3 = y_nat % 3 := Nat.mod_mod_of_dvd y_nat h3p
      omega
    have hfpy_ge : β₀ / 4 ≤ f_p (y_nat : ZMod (3 ^ p)) := hg_fl (y_nat : ZMod (3 ^ p)) hy_ndvd
    have hdiff : (1 / 20 : ℝ) * η * (β₀ / 4) ≤
        (C_op k α)^[n] f (y_nat : ZMod (3 ^ k)) - f (y_nat : ZMod (3 ^ k)) := by
      have hge := hCn_ge (y_nat : ZMod (3 ^ k))
      rw [hf_eq] at hge ⊢
      have hfp_nn' : 0 ≤ f_p (y_nat : ZMod (3 ^ p)) := by linarith
      nlinarith
    have h32_ge1 : (1 : ℝ) ≤ ((3 : ℝ) / 2) ^ α := Real.one_le_rpow (by norm_num) hα_pos.le
    calc (β₀ / 80) * η = 1 * ((1 / 20 : ℝ) * η * (β₀ / 4)) := by ring
      _ ≤ ((3 : ℝ) / 2) ^ α * ((C_op k α)^[n] f (y_nat : ZMod (3 ^ k)) - f (y_nat : ZMod (3 ^ k))) :=
          mul_le_mul h32_ge1 hdiff (by positivity) (by positivity)

/-- **Pillar 2, Theorem 4 (`theorem_nine_residue_witness_and_universal_grand_orbit_subexp_bound_on_frozen_iter`):**
1. **Exact 9-Residue Witness Lemma:** Every nonempty `3x + 1` grand orbit `G` on `ℕ_{≥ 1}` has an
   odd minimum `g = min(G)` and an explicit witness `m₀ = nineResidueWitness g ∈ G` with
   `m₀ ≤ 8 * g`, `m₀ % 9 ∈ {2, 8}`, `(2 * m₀) % 3 = 1`, and `¬ 3 ∣ ((2 * m₀ - 1) / 3)`.
2. **Universal Grand-Orbit World-Record Sub-Exponential Lower Bound:** There exist absolute
   constants `c₀, C₁, C₂ > 0` and `X_abs ≥ 16` (independent of `G` and `m₀`!) such that for
   **EVERY** nonempty `3x + 1` grand orbit `G` (`Basin(1)`, any nontrivial cycle basin, OR any
   divergent grand orbit!), with `m₀ = nineResidueWitness (min G) ≤ 8 * min(G)`,
   `∀ X ≥ max X_abs (2 * m₀), (c₀ / m₀) * X * exp(-C₁ * exp(C₂ * √(log (log X)))) ≤ #(G ∩ [1, X])`
   directly on frozen `Collatz.iter`! -/
theorem theorem_nine_residue_witness_and_universal_grand_orbit_subexp_bound_on_frozen_iter :
    (∀ (G : ℕ → Prop) (hne : ∃ n : ℕ, 1 ≤ n ∧ G n),
      (∀ n : ℕ, 1 ≤ n → (G n ↔ G (Collatz.step n))) →
      let g := Nat.find hne
      let m₀ := nineResidueWitness g
      Odd g ∧ 1 ≤ m₀ ∧ G m₀ ∧ m₀ ≤ 8 * g ∧ (m₀ % 9 = 2 ∨ m₀ % 9 = 8) ∧
      (2 * m₀) % 3 = 1 ∧ ¬ 3 ∣ ((2 * m₀ - 1) / 3)) ∧
    (∃ (c₀ C₁ C₂ : ℝ) (X_abs : ℕ), 0 < c₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 16 ≤ X_abs ∧
      ∀ (G : ℕ → Prop) (hne : ∃ n : ℕ, 1 ≤ n ∧ G n),
        (∀ n : ℕ, 1 ≤ n → (G n ↔ G (Collatz.step n))) →
        let m₀ := nineResidueWitness (Nat.find hne)
        ∀ X : ℕ, max X_abs (2 * m₀) ≤ X →
          (c₀ / (m₀ : ℝ)) * (X : ℝ) *
            Real.exp (-C₁ * Real.exp (C₂ * Real.sqrt (Real.log (Real.log (X : ℝ))))) ≤
          (((Finset.Icc 1 X).filter G).card : ℝ)) := by
  constructor
  · intro G hne hinv
    have h := nineResidueWitness_spec G hne hinv
    exact ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩
  · obtain ⟨β₀, C_m, c_m, h₁, hβ₀, hCm, hcm, hh₁12, hcert⟩ := quasipoly_krasikov_uniform_mod9_witness
    set C₂ : ℝ := 2 / Real.sqrt c_m
    have hC₂ : 0 < C₂ := by dsimp only [C₂]; positivity
    set K_const : ℝ := max 0 (Real.log (160 / (β₀ * C_m))) + 21 * C_m + 2 * c_m + 5000
    set C₁ : ℝ := K_const + 8000 + c_m
    set u₀ : ℝ := max 4 (c_m * (Real.log (h₁ : ℝ) + 2) ^ 2)
    set X_abs : ℕ := max 16 (Nat.ceil (Real.exp (Real.exp u₀)) + 1)
    refine ⟨1, C₁, C₂, X_abs, by norm_num, by dsimp only [C₁, K_const]; positivity, hC₂, le_max_left _ _, ?_⟩
    intro G hne hinv
    dsimp only
    intro X hX
    set m₀ : ℕ := nineResidueWitness (Nat.find hne)
    have hspec := nineResidueWitness_spec G hne hinv
    have hm₀_pos : 1 ≤ m₀ := hspec.2.2.2.2.1
    have hm₀_G : G m₀ := hspec.2.2.2.2.2.1
    have hm₀_mod9 : m₀ % 9 = 2 ∨ m₀ % 9 = 8 := hspec.2.2.2.2.2.2.2.1
    have hX_abs : X_abs ≤ X := le_trans (le_max_left _ _) hX
    have hX_2m₀ : 2 * m₀ ≤ X := le_trans (le_max_right _ _) hX
    have hX16 : 16 ≤ X := le_trans (le_max_left _ _) hX_abs
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hm₀_posR : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀_pos
    have hlogX_ge : Real.exp u₀ ≤ Real.log (X : ℝ) := by
      have h1 : Nat.ceil (Real.exp (Real.exp u₀)) ≤ X :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hX_abs)
      have h2 : Real.exp (Real.exp u₀) ≤ (X : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have h3 := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at h3
    set L : ℝ := Real.log (Real.log (X : ℝ))
    have hL_ge : u₀ ≤ L := by
      have h1 := Real.log_le_log (Real.exp_pos _) hlogX_ge; rwa [Real.log_exp] at h1
    have hL_ge4 : 4 ≤ L := le_trans (le_max_left _ _) hL_ge
    have hL_pos : 0 < L := by linarith
    have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogX_ge
    set v : ℝ := Real.sqrt (L / c_m)
    have hv_pos : 0 < v := Real.sqrt_pos.mpr (div_pos hL_pos hcm)
    have hv_ge : Real.log (h₁ : ℝ) + 2 ≤ v := by
      have h1 : c_m * (Real.log (h₁ : ℝ) + 2) ^ 2 ≤ L := le_trans (le_max_right _ _) hL_ge
      have h2 : (Real.log (h₁ : ℝ) + 2) ^ 2 ≤ L / c_m := (le_div_iff₀ hcm).mpr (by linarith)
      have h3 : 0 ≤ Real.log (h₁ : ℝ) + 2 := by
        have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ h₁ by omega) : (1 : ℝ) ≤ h₁); linarith
      rw [← Real.sqrt_sq h3]; exact Real.sqrt_le_sqrt h2
    set h : ℕ := Nat.ceil (Real.exp v)
    have hh_ge_expv : Real.exp v ≤ (h : ℝ) := Nat.le_ceil _
    have hh_ge_h1 : h₁ ≤ h := by
      have h1 : (h₁ : ℝ) ≤ Real.exp v := by
        have hl : Real.log (h₁ : ℝ) ≤ v := by linarith
        have he := Real.exp_le_exp.mpr hl
        rwa [Real.exp_log (by exact_mod_cast (show 0 < h₁ by omega))] at he
      exact_mod_cast h1.trans hh_ge_expv
    have hh12 : 12 ≤ h := le_trans hh₁12 hh_ge_h1
    have hh_le_2expv : (h : ℝ) ≤ 2 * Real.exp v := by
      have h1 := (Nat.ceil_lt_add_one (Real.exp_pos v).le).le
      have h2 : 1 ≤ Real.exp v := Real.one_le_exp hv_pos.le
      dsimp only [h]; linarith
    have hlogh_ge : v ≤ Real.log (h : ℝ) := by
      have h1 := Real.log_le_log (Real.exp_pos v) hh_ge_expv; rwa [Real.log_exp] at h1
    have hlogh_le : Real.log (h : ℝ) ≤ v + 1 := by
      have h1 := Real.log_le_log (by exact_mod_cast (show 0 < h by omega)) hh_le_2expv
      rw [Real.log_mul (by norm_num) (Real.exp_pos v).ne', Real.log_exp] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    obtain ⟨hα_half, hα_lt1, Q, hQ_nn, hQ_le, hR_nn, hR_mod9⟩ := hcert h hh_ge_h1
    set p := 101 * h
    set n := 101 * h ^ 2
    set k := n + p + 1
    set η : ℝ := C_m * Real.exp (-c_m * (Real.log (h : ℝ)) ^ 2)
    set δ : ℝ := 21 * η / (n : ℝ)
    set α : ℝ := 1 - δ
    have hk2 : 2 ≤ k := by dsimp only [k, n, p]; nlinarith
    obtain ⟨ha₀_mem, hR_m0⟩ := hR_mod9 m₀ hm₀_mod9
    have hsound := grand_orbit_krasikov_integral_soundness hinv hk2 (by linarith : 0 < α)
      hQ_nn (by positivity : (0 : ℝ) < (3 : ℝ) ^ (3 * k)) hQ_le hR_nn hm₀_pos hm₀_G ha₀_mem X hX_2m₀
    have hm₀_rpow : (m₀ : ℝ)⁻¹ ≤ (m₀ : ℝ) ^ (-α) := by
      rw [Real.rpow_neg hm₀_posR.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hm₀_posR α)
        ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm₀_pos) hα_lt1.le).trans_eq (Real.rpow_one _))
    -- Compare `(1 / m₀) * X * exp(-C₁ * exp(C₂ * √L)) ≤ ((β₀ / 80) * η / 3^(3*k)) * (X / m₀)^α`:
    have hE2_eq : Real.exp (C₂ * Real.sqrt L) = Real.exp (2 * v) := by
      congr 1; dsimp only [C₂, v]
      rw [Real.sqrt_div hL_pos.le]; field_simp
    have hEv_ge1 : 1 ≤ Real.exp (2 * v) := Real.one_le_exp (by positivity)
    have hv_sq : c_m * v ^ 2 = L := by
      dsimp only [v]; rw [Real.sq_sqrt (div_nonneg hL_pos.le hcm.le), mul_div_cancel₀ _ hcm.ne']
    have hη_le : η ≤ C_m / Real.log (X : ℝ) := by
      have h1 : L ≤ c_m * (Real.log (h : ℝ)) ^ 2 := by
        rw [← hv_sq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv_pos.le hlogh_ge 2) hcm.le
      have h2 : Real.exp (-c_m * (Real.log (h : ℝ)) ^ 2) ≤ (Real.log (X : ℝ))⁻¹ := by
        rw [show -c_m * (Real.log (h : ℝ)) ^ 2 = -(c_m * (Real.log (h : ℝ)) ^ 2) by ring,
          Real.exp_neg]
        refine inv_anti₀ hlogX_pos ?_
        have h3 := Real.exp_le_exp.mpr h1
        rwa [Real.exp_log hlogX_pos] at h3
      dsimp only [η]; rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left h2 hCm.le
    have hδlogX : δ * Real.log (X : ℝ) ≤ 21 * C_m := by
      dsimp only [δ]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by dsimp only [n]; nlinarith)
      calc (21 * η / (n : ℝ)) * Real.log (X : ℝ)
          ≤ (21 * η) * Real.log (X : ℝ) := by
            have : 21 * η / (n : ℝ) ≤ 21 * η := div_le_self (by positivity) hn1
            exact mul_le_mul_of_nonneg_right this hlogX_pos.le
        _ ≤ (21 * (C_m / Real.log (X : ℝ))) * Real.log (X : ℝ) := by gcongr
        _ = 21 * C_m := by field_simp
    have h3k_log8 : (3 * k : ℝ) * Real.log 3 ≤ 8000 * Real.exp (2 * v) := by
      have hk_le : (k : ℝ) ≤ 203 * (h : ℝ) ^ 2 := by
        have h1 : k ≤ 203 * h ^ 2 := by dsimp only [k, n, p]; nlinarith
        exact_mod_cast h1
      have hh2_le : (h : ℝ) ^ 2 ≤ 4 * Real.exp (2 * v) := by
        calc (h : ℝ) ^ 2 ≤ (2 * Real.exp v) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg h) hh_le_2expv 2
          _ = 4 * (Real.exp v) ^ 2 := by ring
          _ = 4 * Real.exp (2 * v) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      have hlog3 : Real.log 3 ≤ 2 := by
        have h3e2 : (3 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
        have := Real.log_le_log (by norm_num) h3e2; rwa [Real.log_exp] at this
      have hk_4 : (k : ℝ) ≤ 203 * (4 * Real.exp (2 * v)) := hk_le.trans (by linarith)
      have h1 : (3 * k : ℝ) * Real.log 3 ≤ (3 * (203 * (4 * Real.exp (2 * v)))) * 2 :=
        mul_le_mul (by linarith) hlog3 (Real.log_nonneg (by norm_num)) (by positivity)
      linarith [Real.exp_pos (2 * v)]
    have hexp2v_ge1 : (1 : ℝ) ≤ Real.exp (2 * v) := Real.one_le_exp (by positivity)
    have hcm_logh : c_m * (Real.log (h : ℝ)) ^ 2 ≤ (2 * c_m + c_m) * Real.exp (2 * v) := by
      have hv1_le : v + 1 ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
      have hsq : (Real.log (h : ℝ)) ^ 2 ≤ Real.exp (2 * v) := by
        calc (Real.log (h : ℝ)) ^ 2 ≤ (Real.exp v) ^ 2 :=
              pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ h by omega))) (hlogh_le.trans hv1_le) 2
          _ = Real.exp (2 * v) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      calc c_m * (Real.log (h : ℝ)) ^ 2 ≤ c_m * Real.exp (2 * v) := mul_le_mul_of_nonneg_left hsq hcm.le
        _ ≤ (2 * c_m + c_m) * Real.exp (2 * v) := by
            have : 0 ≤ 2 * c_m * Real.exp (2 * v) := by positivity
            linarith
    have hexp_main : Real.exp (-C₁ * Real.exp (2 * v)) ≤
        ((β₀ / 80) * η / (3 : ℝ) ^ (3 * k)) * (X : ℝ) ^ (-δ) := by
      have hrhs_pos : 0 < ((β₀ / 80) * η / (3 : ℝ) ^ (3 * k)) * (X : ℝ) ^ (-δ) := by positivity
      rw [← Real.exp_log hrhs_pos]
      apply Real.exp_le_exp.mpr
      rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hX_pos]
      dsimp only [η]
      rw [Real.log_mul hCm.ne' (Real.exp_pos _).ne', Real.log_exp]
      have hlog80 : -(Real.log (160 / (β₀ * C_m))) ≤ Real.log (β₀ / 80) + Real.log C_m := by
        rw [← Real.log_mul (by positivity) hCm.ne', ← Real.log_inv]
        apply Real.log_le_log (by positivity)
        rw [inv_div]
        have : 0 < β₀ * C_m := mul_pos hβ₀ hCm
        linarith
      have hterm1 : (Real.log (160 / (β₀ * C_m)) + 21 * C_m) ≤
          (max 0 (Real.log (160 / (β₀ * C_m))) + 21 * C_m) * Real.exp (2 * v) := by
        have hpos_m : 0 ≤ max 0 (Real.log (160 / (β₀ * C_m))) + 21 * C_m := by linarith [le_max_left 0 (Real.log (160 / (β₀ * C_m)))]
        calc Real.log (160 / (β₀ * C_m)) + 21 * C_m
            ≤ (max 0 (Real.log (160 / (β₀ * C_m))) + 21 * C_m) * 1 := by linarith [le_max_right 0 (Real.log (160 / (β₀ * C_m)))]
          _ ≤ (max 0 (Real.log (160 / (β₀ * C_m))) + 21 * C_m) * Real.exp (2 * v) := mul_le_mul_of_nonneg_left hexp2v_ge1 hpos_m
      have hC1_split : max 0 (Real.log (160 / (β₀ * C_m))) + 21 * C_m + (2 * c_m + c_m) + 8000 ≤ C₁ := by
        dsimp only [C₁, K_const]; linarith
      have hC1_mul := mul_le_mul_of_nonneg_right hC1_split (Real.exp_pos (2 * v)).le
      push_cast at h3k_log8 ⊢
      linarith only [hlog80, hterm1, hC1_mul, hcm_logh, h3k_log8, hδlogX]
    have hX_split : (X : ℝ) * (X : ℝ) ^ (-δ) = (X : ℝ) ^ α := by
      dsimp only [α]
      calc (X : ℝ) * (X : ℝ) ^ (-δ) = (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-δ) := by rw [Real.rpow_one]
        _ = (X : ℝ) ^ (1 + -δ) := (Real.rpow_add hX_pos 1 (-δ)).symm
        _ = (X : ℝ) ^ (1 - δ) := by ring_nf
    calc (1 / (m₀ : ℝ)) * (X : ℝ) * Real.exp (-C₁ * Real.exp (C₂ * Real.sqrt L))
        = (m₀ : ℝ)⁻¹ * (X : ℝ) * Real.exp (-C₁ * Real.exp (2 * v)) := by rw [one_div, hE2_eq]
      _ ≤ (m₀ : ℝ)⁻¹ * (X : ℝ) * (((β₀ / 80) * η / (3 : ℝ) ^ (3 * k)) * (X : ℝ) ^ (-δ)) :=
          mul_le_mul_of_nonneg_left hexp_main (by positivity)
      _ = ((β₀ / 80) * η / (3 : ℝ) ^ (3 * k)) * ((X : ℝ) ^ α * (m₀ : ℝ)⁻¹) := by
          rw [← hX_split]; ring
      _ ≤ ((β₀ / 80) * η / (3 : ℝ) ^ (3 * k)) * ((X : ℝ) ^ α * (m₀ : ℝ) ^ (-α)) := by gcongr
      _ = ((β₀ / 80) * η / (3 : ℝ) ^ (3 * k)) * ((X : ℝ) / (m₀ : ℝ)) ^ α := by
          rw [Real.div_rpow hX_pos.le hm₀_posR.le, Real.rpow_neg hm₀_posR.le]; ring
      _ ≤ ((transferOp k α Q (m₀ % 3 ^ k) - Q (m₀ % 3 ^ k)) / (3 : ℝ) ^ (3 * k)) *
            ((X : ℝ) / (m₀ : ℝ)) ^ α := by gcongr
      _ ≤ (((Finset.Icc 1 X).filter G).card : ℝ) := hsound

/-! ### Pillar 2, Theorem 5: Tail-Protected `S_M(O)` Linear Floor & Exact `o(1/M)` Bridge -/

/-- Tail-protected sub-orbit `S_M(x₀)`: positive integers in `CollatzGrandOrbit x₀` whose entire
forward frozen `Collatz.iter` trajectory never dips below `M`. -/
def TailProtectedSubOrbit (M x₀ : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ n ∈ CollatzGrandOrbit x₀ ∧ ∀ t : ℕ, M ≤ Collatz.iter t n}

/-- Global no-divergence predicate on frozen `Collatz.iter`. -/
def NoDivergence : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ B : ℕ, ∀ t : ℕ, Collatz.iter t n ≤ B

/-- Cycle-element predicate on frozen `Collatz.iter`. -/
def IsCollatzCycle (a : ℕ) : Prop :=
  1 ≤ a ∧ ∃ p : ℕ, 1 ≤ p ∧ Collatz.iter p a = a

/-- Global finitely-many-cycles predicate on frozen `Collatz.iter`. -/
def FinitelyManyCycles : Prop :=
  ∃ B : ℕ, ∀ a : ℕ, IsCollatzCycle a → a ≤ B

/-- Tao's exceptional-set count at threshold `M` up to `X` on frozen `Collatz.iter`. -/
noncomputable def taoExcCount (X M : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter (fun n => ∀ t : ℕ, M ≤ Collatz.iter t n)).card

private lemma collatz_iter_add_w289 (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => rw [Nat.succ_add]; exact ih (Collatz.step n)

private lemma collatz_iter_two_pow_mul_w289 (e m : ℕ) :
    Collatz.iter e (2 ^ e * m) = m := by
  induction e generalizing m with
  | zero => simp [Collatz.iter]
  | succ e ih =>
    have hstep : Collatz.step (2 ^ (e + 1) * m) = 2 ^ e * m := by
      rw [pow_succ', mul_assoc]; exact collatz_step_two_mul_w289 _
    rw [Collatz.iter, hstep]; exact ih m

private lemma collatz_iter_syrStep_between {y : ℕ} (hy : Odd y) :
    Collatz.iter (1 + syrExp y) y = syrStep y ∧
    ∀ t : ℕ, t ≤ 1 + syrExp y → min y (syrStep y) ≤ Collatz.iter t y := by
  have hy_odd : y % 2 = 1 := Nat.odd_iff.mp hy
  have hfac := syrStep_factor y
  have hstep1 : Collatz.step y = 2 ^ syrExp y * syrStep y := by
    rw [collatz_step_odd_w289 hy_odd, hfac]
  constructor
  · rw [show 1 + syrExp y = (syrExp y) + 1 by omega, ← Nat.succ_eq_add_one]
    have h1 : Collatz.iter (syrExp y + 1) y = Collatz.iter (syrExp y) (Collatz.step y) := by
      rw [show syrExp y + 1 = 1 + syrExp y by omega, collatz_iter_add_w289]; rfl
    rw [h1, hstep1, collatz_iter_two_pow_mul_w289]
  · intro t ht
    cases t with
    | zero => simp [Collatz.iter]
    | succ t' =>
      have ht' : t' ≤ syrExp y := by omega
      have hsplit : 2 ^ syrExp y * syrStep y = 2 ^ t' * (2 ^ (syrExp y - t') * syrStep y) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le ht']
      rw [Collatz.iter, hstep1, hsplit, collatz_iter_two_pow_mul_w289]
      exact (min_le_right y (syrStep y)).trans (Nat.le_mul_of_pos_left _ (by positivity))

private lemma collatz_iter_ge_of_nonDipping {M a' x : ℕ}
    (ha'_ge : 2 * M ≤ a') (ha'_stay : ∀ t : ℕ, M ≤ Collatz.iter t a')
    (hx : x ∈ NonDippingBackwardTree a') :
    ∀ t : ℕ, M ≤ Collatz.iter t x := by
  rcases hx with ⟨hx_odd, n, hn_eq, hn_nd⟩
  induction n generalizing x with
  | zero =>
    simp only [syrIter] at hn_eq; subst hn_eq; exact ha'_stay
  | succ n ih =>
    have hstep_odd : Odd (syrStep x) := Nat.odd_iff.mpr (syrStep_odd x)
    have hx_ge : M ≤ x := by have := hn_nd 0 (Nat.zero_le _); simp only [syrIter] at this; omega
    have hsx_ge : M ≤ syrStep x := by have := hn_nd 1 (by omega); simp only [syrIter] at this; omega
    have hnext_stay : ∀ t : ℕ, M ≤ Collatz.iter t (syrStep x) :=
      ih hstep_odd hn_eq (fun r hr => by simpa [syrIter] using hn_nd (r + 1) (by omega))
    obtain ⟨hreach, hbetw⟩ := collatz_iter_syrStep_between hx_odd
    intro t
    by_cases ht : t ≤ 1 + syrExp x
    · exact (le_min hx_ge hsx_ge).trans (hbetw t ht)
    · have hts : t = (1 + syrExp x) + (t - (1 + syrExp x)) := by omega
      rw [hts, collatz_iter_add_w289, hreach]
      exact hnext_stay _

private lemma collatzGrandOrbit_trans {a b c : ℕ}
    (hab : a ∈ CollatzGrandOrbit b) (hbc : b ∈ CollatzGrandOrbit c) :
    a ∈ CollatzGrandOrbit c := by
  rcases hab with ⟨ha, r₁, s₁, h1⟩
  rcases hbc with ⟨_, r₂, s₂, h2⟩
  refine ⟨ha, r₁ + r₂, s₂ + s₁, ?_⟩
  rw [collatz_iter_add_w289, h1, ← collatz_iter_add_w289, add_comm s₁ r₂, collatz_iter_add_w289, h2,
    ← collatz_iter_add_w289]

private lemma syrStep_eq_of_factor_w289 {x y e : ℕ} (hy : Odd y) (heq : 3 * x + 1 = 2 ^ e * y) :
    syrStep x = y := by
  have hfac := syrStep_factor x
  have hodd := syrStep_odd x
  have hy_mod : y % 2 = 1 := Nat.odd_iff.mp hy
  have hmatch : 2 ^ syrExp x * syrStep x = 2 ^ e * y := hfac.trans heq
  have hle : ∀ p q u v : ℕ, u % 2 = 1 → v % 2 = 1 → 2 ^ p * u = 2 ^ q * v → p ≤ q → p = q := by
    intro p q u v hu _ he hpq
    by_contra hne
    have hpow : 2 ^ p * (2 ^ (q - p) * v) = 2 ^ p * u := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hpq, he]
    have hcancel := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ p) hpow
    have h2u : 2 ∣ u := hcancel ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) v
    omega
  have hexp : syrExp x = e := by
    rcases le_total (syrExp x) e with h1 | h2
    · exact hle _ _ _ _ hodd hy_mod hmatch h1
    · exact (hle _ _ _ _ hy_mod hodd hmatch.symm h2).symm
  rw [hexp] at hmatch
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hmatch

private lemma syrIter_mul_fixed_w289 {a p : ℕ} (h : syrIter p a = a) : ∀ k : ℕ, syrIter (k * p) a = a := by
  intro k; induction k with
  | zero => simp [syrIter]
  | succ k ih =>
    have hadd : ∀ m n x, syrIter (m + n) x = syrIter n (syrIter m x) := by
      intro m n x; induction m generalizing x with
      | zero => simp [syrIter]
      | succ m ihm => rw [Nat.succ_add]; exact ihm (syrStep x)
    rw [Nat.succ_mul, hadd, ih, h]

/-- Certified non-cyclic tail-protected witness `a' ∈ S_{2M}(a) ∩ [2M, 129 M]`. -/
private lemma exists_noncyclic_tail_witness_129 {M a : ℕ}
    (ha_odd : Odd a) (ha_3 : ¬ 3 ∣ a) (ha_lo : 2 * M ≤ a) (ha_hi : a ≤ 3 * M)
    (ha_stay : ∀ t : ℕ, 2 * M ≤ Collatz.iter t a) :
    ∃ a' : ℕ, Odd a' ∧ ¬ 3 ∣ a' ∧ IsNonCyclic a' ∧ 2 * M ≤ a' ∧ a' ≤ 129 * M ∧
      a' ∈ TailProtectedSubOrbit (2 * M) a := by
  have ha1 : 1 ≤ a := by have := Nat.odd_iff.mp ha_odd; omega
  by_cases hnc : IsNonCyclic a
  · refine ⟨a, ha_odd, ha_3, hnc, ha_lo, by omega, ha1, ⟨ha1, 0, 0, rfl⟩, ha_stay⟩
  · unfold IsNonCyclic at hnc; push Not at hnc
    obtain ⟨p, hp1, hpa⟩ := hnc
    have ha_mod3 : a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases ha_mod3 with h1 | h2
    · -- `a % 3 = 1`: sibling `a' = 4 * a + 1`!
      set a' := 4 * a + 1
      have ha'_odd : Odd a' := ⟨2 * a, by dsimp only [a']; ring⟩
      have ha'_3 : ¬ 3 ∣ a' := by dsimp only [a']; omega
      have hsib : syrStep a' = syrStep a := by
        have hfac := syrStep_factor a
        exact syrStep_eq_of_factor_w289 (Nat.odd_iff.mpr (syrStep_odd a)) (by
          calc 3 * a' + 1 = 4 * (3 * a + 1) := by dsimp only [a']; ring
            _ = 4 * (2 ^ syrExp a * syrStep a) := by rw [← hfac]
            _ = 2 ^ (syrExp a + 2) * syrStep a := by rw [pow_add]; ring)
      have ha'_nc : IsNonCyclic a' := by
        intro k hk heq
        have hleft : syrIter (k * p) a' = a' := by rw [mul_comm]; exact syrIter_mul_fixed_w289 heq p
        have hright : syrIter (k * p) a' = a := by
          obtain ⟨m, hm⟩ : ∃ m, k * p = m + 1 := ⟨k * p - 1, by have := Nat.mul_pos hk hp1; omega⟩
          calc syrIter (k * p) a' = syrIter m (syrStep a') := by rw [hm, syrIter]
            _ = syrIter m (syrStep a) := by rw [hsib]
            _ = syrIter (k * p) a := by rw [hm, syrIter]
            _ = a := syrIter_mul_fixed_w289 hpa k
        have hcontra : a' = a := hleft.symm.trans hright
        dsimp only [a'] at hcontra; omega
      have hiter3 : Collatz.iter 3 a' = Collatz.step a := by
        have h1' : Collatz.step a' = 4 * (3 * a + 1) := by rw [collatz_step_odd_w289 (Nat.odd_iff.mp ha'_odd)]; dsimp only [a']; ring
        have h2' : Collatz.step (4 * (3 * a + 1)) = 2 * (3 * a + 1) := by
          rw [show 4 * (3 * a + 1) = 2 * (2 * (3 * a + 1)) by ring]; exact collatz_step_two_mul_w289 _
        have h3' : Collatz.step (2 * (3 * a + 1)) = 3 * a + 1 := collatz_step_two_mul_w289 _
        rw [Collatz.iter, h1', Collatz.iter, h2', Collatz.iter, h3', Collatz.iter, collatz_step_odd_w289 (Nat.odd_iff.mp ha_odd)]
      have hstay' : ∀ t : ℕ, 2 * M ≤ Collatz.iter t a' := by
        intro t
        match t with
        | 0 => simp only [Collatz.iter]; dsimp only [a']; omega
        | 1 => rw [Collatz.iter, Collatz.iter, collatz_step_odd_w289 (Nat.odd_iff.mp ha'_odd)]; dsimp only [a']; omega
        | 2 =>
          rw [Collatz.iter, collatz_step_odd_w289 (Nat.odd_iff.mp ha'_odd),
            show 3 * a' + 1 = 2 * (6 * a + 2) by dsimp only [a']; ring,
            Collatz.iter, collatz_step_two_mul_w289, Collatz.iter]
          omega
        | t + 3 =>
          rw [show t + 3 = 3 + t by omega, collatz_iter_add_w289, hiter3]
          have := ha_stay (t + 1)
          rwa [show t + 1 = 1 + t by omega, collatz_iter_add_w289, Collatz.iter, Collatz.iter] at this
      refine ⟨a', ha'_odd, ha'_3, ha'_nc, by dsimp only [a']; omega, by dsimp only [a']; omega,
        by dsimp only [a']; omega, ⟨by dsimp only [a']; omega, 3, 1, by rw [hiter3]; rfl⟩, hstay'⟩
    · -- `a % 3 = 2`: three predecessors `y₁ = (8a-1)/3, y₂ = (32a-1)/3, y₃ = (128a-1)/3`!
      set y₁ : ℕ := (8 * a - 1) / 3
      set y₂ : ℕ := (32 * a - 1) / 3
      set y₃ : ℕ := (128 * a - 1) / 3
      have hy_prop : ∀ y e : ℕ, 3 * y + 1 = 2 ^ e * a → Odd y → 2 * M ≤ y →
          syrStep y = a ∧ y ∈ TailProtectedSubOrbit (2 * M) a := by
        intro y e heq hy_odd hy_lo
        have hss : syrStep y = a := syrStep_eq_of_factor_w289 ha_odd heq
        have hy1 : 1 ≤ y := by have := Nat.odd_iff.mp hy_odd; omega
        have hstep1 : Collatz.step y = 2 ^ e * a := by rw [collatz_step_odd_w289 (Nat.odd_iff.mp hy_odd), heq]
        have hit : Collatz.iter (e + 1) y = a := by
          rw [show e + 1 = 1 + e by omega, collatz_iter_add_w289, Collatz.iter, Collatz.iter, hstep1,
            collatz_iter_two_pow_mul_w289]
        have hstay_y : ∀ t : ℕ, 2 * M ≤ Collatz.iter t y := by
          intro t
          by_cases ht : t ≤ e + 1
          · cases t with
            | zero => simpa [Collatz.iter] using hy_lo
            | succ t' =>
              have ht' : t' ≤ e := by omega
              have hsp : 2 ^ e * a = 2 ^ t' * (2 ^ (e - t') * a) := by
                rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le ht']
              rw [Collatz.iter, hstep1, hsp, collatz_iter_two_pow_mul_w289]
              exact ha_lo.trans (Nat.le_mul_of_pos_left _ (by positivity))
          · rw [show t = (e + 1) + (t - (e + 1)) by omega, collatz_iter_add_w289, hit]
            exact ha_stay _
        exact ⟨hss, hy1, ⟨hy1, e + 1, 0, hit⟩, hstay_y⟩
      have hy1_eq : 3 * y₁ + 1 = 2 ^ 3 * a := by dsimp only [y₁]; omega
      have hy2_eq : 3 * y₂ + 1 = 2 ^ 5 * a := by dsimp only [y₂]; omega
      have hy3_eq : 3 * y₃ + 1 = 2 ^ 7 * a := by dsimp only [y₃]; omega
      have hy1_odd : Odd y₁ := by rw [Nat.odd_iff]; dsimp only [y₁]; omega
      have hy2_odd : Odd y₂ := by rw [Nat.odd_iff]; dsimp only [y₂]; omega
      have hy3_odd : Odd y₃ := by rw [Nat.odd_iff]; dsimp only [y₃]; omega
      have ⟨hs1, hS1⟩ := hy_prop y₁ 3 hy1_eq hy1_odd (by dsimp only [y₁]; omega)
      have ⟨hs2, hS2⟩ := hy_prop y₂ 5 hy2_eq hy2_odd (by dsimp only [y₂]; omega)
      have ⟨hs3, hS3⟩ := hy_prop y₃ 7 hy3_eq hy3_odd (by dsimp only [y₃]; omega)
      have hat_most_one : ∀ u v : ℕ, syrStep u = a → syrStep v = a →
          ¬ IsNonCyclic u → ¬ IsNonCyclic v → u = v := by
        intro u v hu hv hcu hcv
        unfold IsNonCyclic at hcu hcv; push Not at hcu hcv
        obtain ⟨k, hk1, hku⟩ := hcu; obtain ⟨j, hj1, hjv⟩ := hcv
        have hu' : syrIter (k * j) u = u := by rw [mul_comm]; exact syrIter_mul_fixed_w289 hku j
        have hv' : syrIter (k * j) v = v := syrIter_mul_fixed_w289 hjv k
        obtain ⟨m, hm⟩ : ∃ m, k * j = m + 1 := ⟨k * j - 1, by have := Nat.mul_pos hk1 hj1; omega⟩
        rw [hm, syrIter, hu] at hu'
        rw [hm, syrIter, hv] at hv'
        rw [← hu', hv']
      have hne12 : y₁ ≠ y₂ := by dsimp only [y₁, y₂]; omega
      have hne13 : y₁ ≠ y₃ := by dsimp only [y₁, y₃]; omega
      have hne23 : y₂ ≠ y₃ := by dsimp only [y₂, y₃]; omega
      -- Two of `{y₁, y₂, y₃}` are not divisible by 3 (since `y₂ = 4*y₁ + 1`, `y₃ = 4*y₂ + 1`!):
      have hmod_cases : (¬ 3 ∣ y₁ ∧ ¬ 3 ∣ y₂) ∨ (¬ 3 ∣ y₁ ∧ ¬ 3 ∣ y₃) ∨ (¬ 3 ∣ y₂ ∧ ¬ 3 ∣ y₃) := by
        have hy21 : y₂ = 4 * y₁ + 1 := by dsimp only [y₁, y₂]; omega
        have hy32 : y₃ = 4 * y₂ + 1 := by dsimp only [y₂, y₃]; omega
        omega
      rcases hmod_cases with ⟨h13, h23⟩ | ⟨h13, h33⟩ | ⟨h23, h33⟩
      · by_cases hnc1 : IsNonCyclic y₁
        · exact ⟨y₁, hy1_odd, h13, hnc1, by dsimp only [y₁]; omega, by dsimp only [y₁]; omega, hS1⟩
        · have hnc2 : IsNonCyclic y₂ := by by_contra h; exact hne12 (hat_most_one y₁ y₂ hs1 hs2 hnc1 h)
          exact ⟨y₂, hy2_odd, h23, hnc2, by dsimp only [y₂]; omega, by dsimp only [y₂]; omega, hS2⟩
      · by_cases hnc1 : IsNonCyclic y₁
        · exact ⟨y₁, hy1_odd, h13, hnc1, by dsimp only [y₁]; omega, by dsimp only [y₁]; omega, hS1⟩
        · have hnc3 : IsNonCyclic y₃ := by by_contra h; exact hne13 (hat_most_one y₁ y₃ hs1 hs3 hnc1 h)
          exact ⟨y₃, hy3_odd, h33, hnc3, by dsimp only [y₃]; omega, by dsimp only [y₃]; omega, hS3⟩
      · by_cases hnc2 : IsNonCyclic y₂
        · exact ⟨y₂, hy2_odd, h23, hnc2, by dsimp only [y₂]; omega, by dsimp only [y₂]; omega, hS2⟩
        · have hnc3 : IsNonCyclic y₃ := by by_contra h; exact hne23 (hat_most_one y₂ y₃ hs2 hs3 hnc2 h)
          exact ⟨y₃, hy3_odd, h33, hnc3, by dsimp only [y₃]; omega, by dsimp only [y₃]; omega, hS3⟩

/-- Every divergent orbit `x₀ ≥ 1` admits a certified non-cyclic tail witness `a' ∈ [2*M, 3*M]`
for every `M > x₀`. -/
private lemma exists_divergent_tail_witness {x₀ M : ℕ} (hx₀ : 1 ≤ x₀)
    (hdiv : ∀ B : ℕ, ∃ t : ℕ, B < Collatz.iter t x₀) (hM : x₀ < M) :
    ∃ a' : ℕ, Odd a' ∧ ¬ 3 ∣ a' ∧ IsNonCyclic a' ∧ 2 * M ≤ a' ∧ a' ≤ 3 * M ∧
      a' ∈ TailProtectedSubOrbit (2 * M) x₀ := by
  -- Show `{t | Collatz.iter t x₀ < 2 * M}` is bounded (otherwise pigeonhole forces periodicity = boundedness!):
  have hfin : ∃ T : ℕ, ∀ t : ℕ, T < t → 2 * M ≤ Collatz.iter t x₀ := by
    by_contra hunb
    push Not at hunb
    -- Construct a strictly increasing sequence `t : Fin (2 * M + 1) → ℕ` with `Collatz.iter (t i) x₀ < 2 * M`!
    have hseq : ∀ k : ℕ, ∃ f : Fin k → ℕ, StrictMono f ∧ ∀ i : Fin k, Collatz.iter (f i) x₀ < 2 * M := by
      intro k; induction k with
      | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      | succ k ih =>
        obtain ⟨f, hf_mono, hf_lt⟩ := ih
        set T_max := if hk : 0 < k then f ⟨k - 1, by omega⟩ else 0
        obtain ⟨t_next, ht_gt, ht_lt⟩ := hunb T_max
        refine ⟨fun i : Fin (k + 1) => if h : i.val < k then f ⟨i.val, h⟩ else t_next, ?_, ?_⟩
        · intro i j hij
          by_cases hj : j.val < k
          · have hi : i.val < k := lt_trans hij hj
            simp only [hi, hj, ↓reduceDIte]
            exact hf_mono hij
          · have hi : i.val < k := by omega
            simp only [hi, hj, ↓reduceDIte]
            have hkpos : 0 < k := by omega
            have hle : f ⟨i.val, hi⟩ ≤ T_max := by
              dsimp only [T_max]; rw [dite_eq_left hkpos]
              by_cases heq : i.val = k - 1
              · exact le_of_eq (congrArg f (by ext; exact heq))
              · exact (hf_mono (show (⟨i.val, hi⟩ : Fin k) < ⟨k - 1, by omega⟩ by simp [Fin.lt_def]; omega)).le
            exact lt_of_le_of_lt hle ht_gt
        · intro i
          by_cases hi : i.val < k
          · simp only [hi, ↓reduceDIte]; exact hf_lt ⟨i.val, hi⟩
          · simp only [hi, ↓reduceDIte]; exact ht_lt
    obtain ⟨f, hf_mono, hf_lt⟩ := hseq (2 * M + 1)
    have hcard : Fintype.card (Fin (2 * M)) < Fintype.card (Fin (2 * M + 1)) := by simp
    obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun a : Fin (2 * M + 1) => (⟨Collatz.iter (f a) x₀, hf_lt a⟩ : Fin (2 * M))) hcard
    wlog hij : i < j generalizing i j
    · exact this j i hne.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hij) hne.symm)
    have hveq : Collatz.iter (f i) x₀ = Collatz.iter (f j) x₀ := congrArg Fin.val heq
    have hflt : f i < f j := hf_mono hij
    set p : ℕ := f j - f i
    have hp : 1 ≤ p := by omega
    have hper : ∀ m : ℕ, Collatz.iter (f i + m) x₀ = Collatz.iter (f i + m % p) x₀ := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ihm =>
        by_cases hmp : m < p
        · rw [Nat.mod_eq_of_lt hmp]
        · have h1 : f i + m = f j + (m - p) := by dsimp only [p]; omega
          have hmod_step : (m - p) % p = m % p := by
            conv_rhs => rw [show m = (m - p) + p by omega]
            rw [Nat.add_mod_right]
          rw [h1, collatz_iter_add_w289, ← hveq, ← collatz_iter_add_w289, ihm (m - p) (by omega), hmod_step]
    set B : ℕ := (Finset.range (f i + p)).sup (fun t => Collatz.iter t x₀)
    obtain ⟨t_big, ht_big⟩ := hdiv B
    have hleB : Collatz.iter t_big x₀ ≤ B := by
      by_cases hti : t_big < f i
      · exact Finset.le_sup (f := fun t => Collatz.iter t x₀) (Finset.mem_range.mpr (by omega))
      · rw [show t_big = f i + (t_big - f i) by omega, hper (t_big - f i)]
        exact Finset.le_sup (f := fun t => Collatz.iter t x₀)
          (Finset.mem_range.mpr (by have := Nat.mod_lt (t_big - f i) (by omega : 0 < p); omega))
    omega
  obtain ⟨T, hT⟩ := hfin
  set S_dip := (Finset.range (T + 1)).filter (fun t => Collatz.iter t x₀ < 2 * M)
  have hS_ne : S_dip.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos T), by simp [Collatz.iter]; omega⟩⟩
  set t_last := S_dip.max' hS_ne
  have ht_last_mem : t_last ∈ S_dip := Finset.max'_mem S_dip hS_ne
  have hy_lt : Collatz.iter t_last x₀ < 2 * M := (Finset.mem_filter.mp ht_last_mem).2
  set y := Collatz.iter t_last x₀
  have hy_pos : 1 ≤ y := by
    have hpos : ∀ s n, 1 ≤ n → 1 ≤ Collatz.iter s n := by
      intro s; induction s with
      | zero => intro n hn; exact hn
      | succ s ih => intro n hn; exact ih (Collatz.step n) (by unfold Collatz.step; split_ifs <;> omega)
    exact hpos t_last x₀ hx₀
  have hy_after : ∀ s : ℕ, 1 ≤ s → 2 * M ≤ Collatz.iter s y := by
    intro s hs
    have hgt : t_last < t_last + s := by omega
    rw [← collatz_iter_add_w289]
    by_cases hleT : t_last + s ≤ T
    · by_contra hlt; push Not at hlt
      have hmem : t_last + s ∈ S_dip := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩
      have := Finset.le_max' S_dip (t_last + s) hmem; omega
    · exact hT (t_last + s) (by omega)
  have hy_odd : Odd y := by
    rw [Nat.odd_iff]
    by_contra hne
    have hev : y % 2 = 0 := by omega
    have hstep : Collatz.iter 1 y = y / 2 := by simp [Collatz.iter, Collatz.step, hev]
    have := hy_after 1 le_rfl; omega
  set a' := syrStep y
  have ha'_odd : Odd a' := Nat.odd_iff.mpr (syrStep_odd y)
  have ha'_3 : ¬ 3 ∣ a' := by
    intro h3
    have hfac := syrStep_factor y
    have h3_dvd : 3 ∣ 3 * y + 1 := hfac ▸ dvd_mul_of_dvd_right h3 _
    omega
  have hfac := syrStep_factor y
  have he_pos : 1 ≤ syrExp y := by
    by_contra h0
    have he0 : syrExp y = 0 := by omega
    rw [he0, pow_zero, one_mul] at hfac
    have hy1 := Nat.odd_iff.mp hy_odd
    have ha1 := syrStep_odd y
    omega
  have ha'_reach : Collatz.iter (1 + syrExp y) y = a' := (collatz_iter_syrStep_between hy_odd).1
  have ha'_lo : 2 * M ≤ a' := ha'_reach ▸ hy_after (1 + syrExp y) (by omega)
  have ha'_hi : a' ≤ 3 * M := by
    have h2 : 2 ≤ 2 ^ syrExp y := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ syrExp y := Nat.pow_le_pow_right (by decide) he_pos
    have : 2 * a' ≤ 3 * y + 1 := by
      calc 2 * a' ≤ 2 ^ syrExp y * a' := Nat.mul_le_mul_right a' h2
        _ = 3 * y + 1 := hfac
    omega
  have ha'_stay : ∀ t : ℕ, 2 * M ≤ Collatz.iter t a' := fun t => by
    rw [← ha'_reach, ← collatz_iter_add_w289]
    exact hy_after ((1 + syrExp y) + t) (by omega)
  have ha'_nc : IsNonCyclic a' := by
    intro p hp hpa
    -- If `syrIter p a' = a'`, then `Collatz.iter` from `a'` is periodic, hence `x₀` is bounded!
    have hex_col : ∀ k u : ℕ, Odd u → ∃ s : ℕ, 1 ≤ k → 1 ≤ s ∧ Collatz.iter s u = syrIter k u := by
      intro k; induction k with
      | zero => intro u _; exact ⟨0, fun h => by omega⟩
      | succ k ih =>
        intro u hu
        obtain ⟨s, hs⟩ := ih (syrStep u) (Nat.odd_iff.mpr (syrStep_odd u))
        by_cases hk0 : k = 0
        · subst hk0
          exact ⟨1 + syrExp u, fun _ => ⟨by omega, (collatz_iter_syrStep_between hu).1⟩⟩
        · obtain ⟨hs1, hseq⟩ := hs (by omega)
          refine ⟨(1 + syrExp u) + s, fun _ => ⟨by omega, ?_⟩⟩
          rw [collatz_iter_add_w289, (collatz_iter_syrStep_between hu).1, hseq]; rfl
    obtain ⟨s, hs⟩ := hex_col p a' ha'_odd
    obtain ⟨hs1, hseq⟩ := hs hp
    rw [hpa] at hseq
    have hper : ∀ m : ℕ, Collatz.iter m a' = Collatz.iter (m % s) a' := by
      intro m; induction m using Nat.strong_induction_on with
      | ind m ihm =>
        by_cases hms : m < s
        · rw [Nat.mod_eq_of_lt hms]
        · have hmod_step : (m - s) % s = m % s := by
            conv_rhs => rw [show m = (m - s) + s by omega]
            rw [Nat.add_mod_right]
          conv_lhs => rw [show m = s + (m - s) by omega]
          rw [collatz_iter_add_w289, hseq, ihm (m - s) (by omega), hmod_step]
    set t₀ := t_last + (1 + syrExp y)
    have ht₀ : Collatz.iter t₀ x₀ = a' := by rw [collatz_iter_add_w289]; exact ha'_reach
    set B := max ((Finset.range t₀).sup (fun t => Collatz.iter t x₀)) ((Finset.range s).sup (fun t => Collatz.iter t a'))
    obtain ⟨t_big, ht_big⟩ := hdiv B
    have hleB : Collatz.iter t_big x₀ ≤ B := by
      by_cases hlt : t_big < t₀
      · exact (Finset.le_sup (f := fun t => Collatz.iter t x₀) (Finset.mem_range.mpr hlt)).trans (le_max_left _ _)
      · rw [show t_big = t₀ + (t_big - t₀) by omega, collatz_iter_add_w289, ht₀, hper (t_big - t₀)]
        exact (Finset.le_sup (f := fun t => Collatz.iter t a')
          (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))).trans (le_max_right _ _)
    omega
  refine ⟨a', ha'_odd, ha'_3, ha'_nc, ha'_lo, ha'_hi, by omega,
    ⟨by omega, 0, t_last + (1 + syrExp y), by rw [collatz_iter_add_w289, ha'_reach]; rfl⟩, ha'_stay⟩

private lemma abel_log_density_to_upper_nat_density (P : ℕ → Prop) (c : ℝ) (hc : 0 < c)
    (hlog : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * Real.log (X : ℝ) ≤ ∑ x ∈ (Finset.Icc 1 X).filter P, (1 : ℝ) / (x : ℝ)) :
    ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧ (c / 2) * (X : ℝ) ≤ (((Finset.Icc 1 X).filter P).card : ℝ) := by
  obtain ⟨X₀, hX₀⟩ := hlog
  intro N
  by_contra hno; push Not at hno
  have habel : ∀ X : ℕ, 1 ≤ X →
      (∑ x ∈ (Finset.Icc 1 X).filter P, (1 : ℝ) / (x : ℝ)) =
        (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) +
        ∑ n ∈ Finset.Icc 1 (X - 1),
          (((Finset.Icc 1 n).filter P).card : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    intro X hX
    induction X, hX using Nat.le_induction with
    | base =>
      simp only [Nat.sub_self]; rw [show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty, add_zero]
      by_cases hP1 : P 1
      · have : (Finset.Icc 1 1).filter P = {1} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => by omega, fun h => by subst h; exact ⟨⟨le_rfl, le_rfl⟩, hP1⟩⟩
        rw [this]; simp
      · have : (Finset.Icc 1 1).filter P = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          exact fun ⟨⟨h1, h2⟩, hPx⟩ => hP1 ((by omega : x = 1) ▸ hPx)
        rw [this]; simp
    | succ k hk ih =>
      have hIcc_s : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc_k : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_f : k + 1 ∉ (Finset.Icc 1 k).filter P := by simp
      have hnot_k : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
      rw [Nat.add_sub_cancel, hIcc_k, Finset.sum_insert hnot_k, hIcc_s, Finset.filter_insert]
      by_cases hPk : P (k + 1)
      · rw [ite_eq_left hPk, Finset.sum_insert hnot_f, Finset.card_insert_of_notMem hnot_f,
          Nat.cast_add, Nat.cast_one, ih]; push_cast; ring
      · rw [ite_eq_right hPk, ih]; push_cast; ring
  have hharm_log : ∀ X : ℕ, 1 ≤ X →
      ∑ n ∈ Finset.Icc 1 (X - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log (X : ℝ) := by
    intro X hX
    induction X, hX using Nat.le_induction with
    | base => simp [Real.log_one]
    | succ k hk ih =>
      have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_k : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
      rw [Nat.add_sub_cancel, hIcc, Finset.sum_insert hnot_k]
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hkp_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hkp_pos.ne' hk_pos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hkp_pos)
        rw [Real.log_div hk_pos.ne' hkp_pos.ne'] at h1
        have h2 : (1 : ℝ) - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
        have h3 : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) = -(Real.log (k : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) := by ring
        rw [Real.log_div hkp_pos.ne' hk_pos.ne']
        linarith
      linarith
  set M₀ : ℕ := max (max N X₀) 2
  set C_head : ℝ := 1 + ∑ n ∈ Finset.Icc 1 (M₀ - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ)
  obtain ⟨X_big, hX_big⟩ := exists_nat_gt (Real.exp (4 * (C_head + 1) / c))
  set X : ℕ := max (M₀ + 1) X_big
  have hX_ge_X0 : X₀ ≤ X := le_trans (le_trans (le_max_right N X₀) (le_max_left _ 2)) (le_trans (Nat.le_succ M₀) (le_max_left _ _))
  have hX_ge_N : N ≤ X := le_trans (le_trans (le_max_left N X₀) (le_max_left _ 2)) (le_trans (Nat.le_succ M₀) (le_max_left _ _))
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hlb := hX₀ X hX_ge_X0
  rw [habel X hX1] at hlb
  have hfirst : (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) ≤ 1 := by
    rw [div_le_one hX_pos]
    have hcard : ((Finset.Icc 1 X).filter P).card ≤ X :=
      (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast hcard
  have hsplit : ∑ n ∈ Finset.Icc 1 (X - 1),
        (((Finset.Icc 1 n).filter P).card : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) =
      (∑ n ∈ Finset.Icc 1 (M₀ - 1),
        (((Finset.Icc 1 n).filter P).card : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ))) +
      (∑ n ∈ Finset.Icc M₀ (X - 1),
        (((Finset.Icc 1 n).filter P).card : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ))) := by
    rw [← Finset.sum_union]
    · congr 1; ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    · rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hhead_le : ∑ n ∈ Finset.Icc 1 (M₀ - 1),
        (((Finset.Icc 1 n).filter P).card : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
      ∑ n ∈ Finset.Icc 1 (M₀ - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hcard : (((Finset.Icc 1 n).filter P).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    have hdiff : (1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp; ring
    rw [hdiff]
    calc (((Finset.Icc 1 n).filter P).card : ℝ) * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)))
        ≤ (n : ℝ) * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 / ((n + 1 : ℕ) : ℝ) := by field_simp
  have htail_le : ∑ n ∈ Finset.Icc M₀ (X - 1),
        (((Finset.Icc 1 n).filter P).card : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
      (c / 2) * Real.log (X : ℝ) := by
    calc ∑ n ∈ Finset.Icc M₀ (X - 1),
          (((Finset.Icc 1 n).filter P).card : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ))
        ≤ ∑ n ∈ Finset.Icc M₀ (X - 1), (c / 2) * (1 / ((n + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnM : M₀ ≤ n := (Finset.mem_Icc.mp hn).1
          have hnN : N ≤ n := le_trans (le_trans (le_max_left N X₀) (le_max_left _ 2)) hnM
          have hlt := (hno n hnN).le
          have hn1 : 1 ≤ n := by omega
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          have hdiff : (1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp; ring
          rw [hdiff]
          calc (((Finset.Icc 1 n).filter P).card : ℝ) * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)))
              ≤ ((c / 2) * (n : ℝ)) * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_right hlt (by positivity)
            _ = (c / 2) * (1 / ((n + 1 : ℕ) : ℝ)) := by field_simp
      _ = (c / 2) * ∑ n ∈ Finset.Icc M₀ (X - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (c / 2) * ∑ n ∈ Finset.Icc 1 (X - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hn).1; omega, (Finset.mem_Icc.mp hn).2⟩)
            (fun _ _ _ => by positivity)) (by positivity)
      _ ≤ (c / 2) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_left (hharm_log X hX1) (by positivity)
  have hlogX_big : 4 * (C_head + 1) / c < Real.log (X : ℝ) := by
    have h1 : Real.exp (4 * (C_head + 1) / c) < (X : ℝ) :=
      lt_of_lt_of_le hX_big (by exact_mod_cast le_max_right (M₀ + 1) X_big)
    have h2 := Real.log_lt_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hC_lt : C_head < (c / 2) * Real.log (X : ℝ) := by
    have h1 := (div_lt_iff₀ hc).mp hlogX_big
    have hC_nn : 0 ≤ C_head := by dsimp only [C_head]; positivity
    nlinarith
  linarith

/-- **Pillar 2, Theorem 5 (`theorem_tail_protected_suborbit_linear_floor_and_o_inv_M_bridge_on_frozen_iter`):**
1. **Certified Non-Cyclic Tail Witness `a' ∈ S_{2M}(O) ∩ [2M, 129 M]`:** For any odd `a ∈ [2M, 3M]`
   with `¬ 3 ∣ a` staying `≥ 2M` (or any divergent `x₀ < M`), there exists non-cyclic odd `a'` with
   `¬ 3 ∣ a'`, `2 * M ≤ a' ≤ 129 * M`, and `a' ∈ TailProtectedSubOrbit (2 * M) O`.
2. **Sharp Linear `c_nd^* / M` Log-Density & `c_nd^* / (2 M)` Upper-Natural-Density Floor:**
   Directly on frozen `Collatz.iter`, for every `M ≥ M_abs` and every orbit `x₀` admitting such a
   tail witness `a'`, `TailProtectedSubOrbit M x₀` has lower log-density `≥ c_nd^* / M` and upper
   natural density `≥ c_nd^* / (2 * M)`.
3. **Exact `o(1/M)` Tao-Tail Bridge to `NoDivergence` & `NoDivergence ∧ FinitelyManyCycles`:**
   For ANY `Φ : ℕ → ℝ` upper-bounding the upper natural density of `taoExcCount X M / X`:
   - `(∀ M₀, ∃ M ≥ M₀, (M : ℝ) * Φ M < c_nd^* / 2) → NoDivergence`
   - `(∃ M₁, ∀ M ≥ M₁, (M : ℝ) * Φ M < c_crit) → NoDivergence ∧ FinitelyManyCycles`! -/
theorem theorem_tail_protected_suborbit_linear_floor_and_o_inv_M_bridge_on_frozen_iter :
    -- Part 1: Certified non-cyclic tail witness in `[2M, 129M]`
    (∀ M a : ℕ, Odd a → ¬ 3 ∣ a → 2 * M ≤ a → a ≤ 3 * M → (∀ t : ℕ, 2 * M ≤ Collatz.iter t a) →
      ∃ a' : ℕ, Odd a' ∧ ¬ 3 ∣ a' ∧ IsNonCyclic a' ∧ 2 * M ≤ a' ∧ a' ≤ 129 * M ∧
        a' ∈ TailProtectedSubOrbit (2 * M) a) ∧
    (∀ x₀ M : ℕ, 1 ≤ x₀ → (∀ B : ℕ, ∃ t : ℕ, B < Collatz.iter t x₀) → x₀ < M →
      ∃ a' : ℕ, Odd a' ∧ ¬ 3 ∣ a' ∧ IsNonCyclic a' ∧ 2 * M ≤ a' ∧ a' ≤ 3 * M ∧
        a' ∈ TailProtectedSubOrbit (2 * M) x₀) ∧
    -- Part 2 & 3: Sharp linear floor + exact o(1/M) bridge to NoDivergence & FinitelyManyCycles
    (∃ (c_nd_star c_crit : ℝ) (M_abs : ℕ), 0 < c_nd_star ∧ 0 < c_crit ∧ c_crit ≤ c_nd_star / 2 ∧ 16 ≤ M_abs ∧
      (∀ M x₀ a' : ℕ, M_abs ≤ M → Odd a' → ¬ 3 ∣ a' → IsNonCyclic a' →
        2 * M ≤ a' → a' ≤ 129 * M → a' ∈ TailProtectedSubOrbit (2 * M) x₀ →
        (∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          (c_nd_star / (M : ℝ)) * Real.log (X : ℝ) ≤
            ∑ x ∈ (Finset.Icc 1 X).filter (fun n => n ∈ TailProtectedSubOrbit M x₀), (1 : ℝ) / (x : ℝ)) ∧
        (∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
          (c_nd_star / (2 * (M : ℝ))) * (X : ℝ) ≤
            (((Finset.Icc 1 X).filter (fun n => n ∈ TailProtectedSubOrbit M x₀)).card : ℝ))) ∧
      (∀ Φ : ℕ → ℝ,
        (∀ M : ℕ, 1 ≤ M → ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          (taoExcCount X M : ℝ) / (X : ℝ) ≤ Φ M + ε) →
        ((∀ M₀ : ℕ, ∃ M : ℕ, M₀ ≤ M ∧ (M : ℝ) * Φ M < c_nd_star / 2) → NoDivergence) ∧
        ((∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → (M : ℝ) * Φ M < c_crit) → NoDivergence ∧ FinitelyManyCycles))) := by
  refine ⟨fun M a => exists_noncyclic_tail_witness_129, fun x₀ M => exists_divergent_tail_witness, ?_⟩
  obtain ⟨c_nd, hc_nd, hnd_log⟩ := theorem_nondipping_tree_lower_log_density_inv_a theorem_unconditional_taoProp114
  obtain ⟨c_bas, hc_bas, hbas_nat⟩ := theorem_every_odd_basin_upper_nat_density_inv_a theorem_unconditional_taoProp114
  set c_nd_star : ℝ := c_nd / 129
  set c_crit : ℝ := min (c_nd_star / 2) c_bas
  set M_abs : ℕ := max 16 (Nat.ceil (B0_nd + 2) + 1)
  have hc_nd_star : 0 < c_nd_star := by dsimp only [c_nd_star]; positivity
  have hc_crit : 0 < c_crit := lt_min (half_pos hc_nd_star) hc_bas
  have hfloor : ∀ M x₀ a' : ℕ, M_abs ≤ M → Odd a' → ¬ 3 ∣ a' → IsNonCyclic a' →
      2 * M ≤ a' → a' ≤ 129 * M → a' ∈ TailProtectedSubOrbit (2 * M) x₀ →
      (∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (c_nd_star / (M : ℝ)) * Real.log (X : ℝ) ≤
          ∑ x ∈ (Finset.Icc 1 X).filter (fun n => n ∈ TailProtectedSubOrbit M x₀), (1 : ℝ) / (x : ℝ)) ∧
      (∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
        (c_nd_star / (2 * (M : ℝ))) * (X : ℝ) ≤
          (((Finset.Icc 1 X).filter (fun n => n ∈ TailProtectedSubOrbit M x₀)).card : ℝ)) := by
    intro M x₀ a' hM ha'_odd ha'_3 ha'_nc ha'_lo ha'_hi ha'_sub
    have hM16 : 16 ≤ M := le_trans (le_max_left _ _) hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have ha'_pos : (0 : ℝ) < (a' : ℝ) := by have := Nat.odd_iff.mp ha'_odd; exact_mod_cast (show 0 < a' by omega)
    have ha'_big : 2 * (B0_nd + 2) ≤ (a' : ℝ) := by
      have h1 : B0_nd + 2 ≤ (M : ℝ) := by
        have hceil : Nat.ceil (B0_nd + 2) ≤ M := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hM)
        exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
      have h2 : 2 * (M : ℝ) ≤ (a' : ℝ) := by exact_mod_cast ha'_lo
      linarith
    have hsub : NonDippingBackwardTree a' ⊆ TailProtectedSubOrbit M x₀ := by
      intro x hx
      have hx_odd : Odd x := hx.1
      have hx1 : 1 ≤ x := by have := Nat.odd_iff.mp hx_odd; omega
      have hx_syr : x ∈ SyrGrandOrbit a' := by
        rcases hx with ⟨hxo, n, hn, _⟩; exact ⟨hxo, n, 0, hn⟩
      have hx_orb_a' : x ∈ CollatzGrandOrbit a' := syrGrandOrbit_subset_collatzGrandOrbit ha'_odd hx_syr
      have hx_orb : x ∈ CollatzGrandOrbit x₀ := collatzGrandOrbit_trans hx_orb_a' ha'_sub.2.1
      have hx_stay : ∀ t : ℕ, M ≤ Collatz.iter t x :=
        collatz_iter_ge_of_nonDipping ha'_lo (fun t => le_trans (by omega) (ha'_sub.2.2 t)) hx
      exact ⟨hx1, hx_orb, hx_stay⟩
    have hlog_res : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (c_nd_star / (M : ℝ)) * Real.log (X : ℝ) ≤
          ∑ x ∈ (Finset.Icc 1 X).filter (fun n => n ∈ TailProtectedSubOrbit M x₀), (1 : ℝ) / (x : ℝ) := by
      obtain ⟨X₀, hX₀⟩ := hnd_log a' ha'_odd ha'_3 ha'_nc ha'_big
      refine ⟨max X₀ 2, fun X hX => ?_⟩
      have h1 := hX₀ X (le_trans (le_max_left _ _) hX)
      have h2 : ∑ x ∈ (Finset.Icc 1 X).filter (fun n => n ∈ NonDippingBackwardTree a'), (1 : ℝ) / (x : ℝ) ≤
          ∑ x ∈ (Finset.Icc 1 X).filter (fun n => n ∈ TailProtectedSubOrbit M x₀), (1 : ℝ) / (x : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
          rcases Finset.mem_filter.mp hx with ⟨hI, hT⟩; exact Finset.mem_filter.mpr ⟨hI, hsub hT⟩)
          (fun _ _ _ => by positivity)
      have hconst : c_nd_star / (M : ℝ) ≤ c_nd / (a' : ℝ) := by
        dsimp only [c_nd_star]
        rw [div_div, div_le_div_iff₀ (by positivity) ha'_pos]
        have ha'_hiR : (a' : ℝ) ≤ 129 * (M : ℝ) := by exact_mod_cast ha'_hi
        nlinarith
      have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by have := le_max_right X₀ 2; omega))
      exact (mul_le_mul_of_nonneg_right hconst hlogX_nn).trans (h1.trans h2)
    refine ⟨hlog_res, ?_⟩
    have hnat := abel_log_density_to_upper_nat_density (fun n => n ∈ TailProtectedSubOrbit M x₀)
      (c_nd_star / (M : ℝ)) (by positivity) hlog_res
    intro N
    obtain ⟨X, hXN, hXbd⟩ := hnat N
    have hrew : (c_nd_star / (M : ℝ)) / 2 = c_nd_star / (2 * (M : ℝ)) := by ring
    rw [hrew] at hXbd
    exact ⟨X, hXN, hXbd⟩
  refine ⟨c_nd_star, c_crit, M_abs, hc_nd_star, hc_crit, min_le_left _ _, le_max_left _ _, hfloor, ?_⟩
  intro Φ hΦ
  have hNoDiv : (∀ M₀ : ℕ, ∃ M : ℕ, M₀ ≤ M ∧ (M : ℝ) * Φ M < c_nd_star / 2) → NoDivergence := by
    intro hliminf x₀ hx₀
    by_contra hdiv
    push Not at hdiv
    obtain ⟨M, hM_ge, hM_lt⟩ := hliminf (max M_abs (x₀ + 1))
    have hM_abs : M_abs ≤ M := le_trans (le_max_left _ _) hM_ge
    have hM_gt : x₀ < M := by have := le_trans (le_max_right M_abs (x₀ + 1)) hM_ge; omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    obtain ⟨a', ha'_odd, ha'_3, ha'_nc, ha'_lo, ha'_hi, ha'_sub⟩ :=
      exists_divergent_tail_witness hx₀ hdiv hM_gt
    have hnat := (hfloor M x₀ a' hM_abs ha'_odd ha'_3 ha'_nc ha'_lo (by omega) ha'_sub).2
    have hΦ_lt : Φ M < c_nd_star / (2 * (M : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    set ε : ℝ := (c_nd_star / (2 * (M : ℝ)) - Φ M) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨X₀, hX₀⟩ := hΦ M (by omega) ε hε
    obtain ⟨X, hX_ge, hX_lb⟩ := hnat (max X₀ 1)
    have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX_ge
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
    have hX_ub := hX₀ X (le_trans (le_max_left _ _) hX_ge)
    have hsub_exc : ((Finset.Icc 1 X).filter (fun n => n ∈ TailProtectedSubOrbit M x₀)).card ≤ taoExcCount X M :=
      Finset.card_le_card fun n hn => by
        rcases Finset.mem_filter.mp hn with ⟨hI, hS⟩
        exact Finset.mem_filter.mpr ⟨hI, hS.2.2⟩
    have hsub_R : (((Finset.Icc 1 X).filter (fun n => n ∈ TailProtectedSubOrbit M x₀)).card : ℝ) ≤ (taoExcCount X M : ℝ) := by
      exact_mod_cast hsub_exc
    have hlb_div : c_nd_star / (2 * (M : ℝ)) ≤ (taoExcCount X M : ℝ) / (X : ℝ) := by
      rw [le_div_iff₀ hX_pos]; linarith
    dsimp only [ε] at hX_ub; linarith
  refine ⟨hNoDiv, fun hlimsup => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hlimsup
  have hnd : NoDivergence := hNoDiv fun M₀ =>
    ⟨max M₀ M₁, le_max_left _ _, lt_of_lt_of_le (hM₁ (max M₀ M₁) (le_max_right _ _)) (min_le_left _ _)⟩
  refine ⟨hnd, ?_⟩
  -- Prove `FinitelyManyCycles`!
  by_contra hinf
  unfold FinitelyManyCycles at hinf; push Not at hinf
  -- Any two cycle elements sharing a grand orbit belong to the same finite cycle:
  have hcyc_same : ∀ a b p : ℕ, IsCollatzCycle a → IsCollatzCycle b →
      1 ≤ p → Collatz.iter p a = a → b ∈ CollatzGrandOrbit a →
      b ≤ (Finset.range p).sup (fun t => Collatz.iter t a) := by
    intro a b p _ ⟨_, q, hq1, hqb⟩ hp1 hpa ⟨_, r, s, hrs⟩
    have hiter_mul : ∀ m n x, Collatz.iter n x = x → Collatz.iter (m * n) x = x := by
      intro m n x h; induction m with
      | zero => simp [Collatz.iter]
      | succ m ih => rw [Nat.succ_mul, collatz_iter_add_w289, ih, h]
    have hb_eq : b = Collatz.iter (s + (r * q - r)) a := by
      have hrq : r ≤ r * q := Nat.le_mul_of_pos_right r hq1
      calc b = Collatz.iter (r * q) b := (hiter_mul r q b hqb).symm
        _ = Collatz.iter (r + (r * q - r)) b := by rw [Nat.add_sub_of_le hrq]
        _ = Collatz.iter (r * q - r) (Collatz.iter r b) := collatz_iter_add_w289 _ _ _
        _ = Collatz.iter (r * q - r) (Collatz.iter s a) := by rw [hrs]
        _ = Collatz.iter (s + (r * q - r)) a := (collatz_iter_add_w289 _ _ _).symm
    have hper_a : ∀ m : ℕ, Collatz.iter m a = Collatz.iter (m % p) a := by
      intro m; induction m using Nat.strong_induction_on with
      | ind m ihm =>
        by_cases hmp : m < p
        · rw [Nat.mod_eq_of_lt hmp]
        · have hmod_step : (m - p) % p = m % p := by
            conv_rhs => rw [show m = (m - p) + p by omega]
            rw [Nat.add_mod_right]
          conv_lhs => rw [show m = p + (m - p) by omega]
          rw [collatz_iter_add_w289, hpa, ihm (m - p) (by omega), hmod_step]
    rw [hb_eq, hper_a]
    exact Finset.le_sup (f := fun t => Collatz.iter t a) (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
  let B_of : ℕ → ℕ := fun x =>
    if h : ∃ a, IsCollatzCycle a ∧ x ∈ CollatzGrandOrbit a then
      let a := Classical.choose h
      let p := Classical.choose (Classical.choose_spec h).1.2
      (Finset.range p).sup (fun t => Collatz.iter t a)
    else 0
  set B_all : ℕ := (Finset.Icc 1 (max M₁ 1)).sup B_of
  obtain ⟨b_cyc, hb_cyc, hb_big⟩ := hinf B_all
  have hdisj_small : ∀ x : ℕ, x ∈ CollatzGrandOrbit b_cyc → max M₁ 1 < x := by
    intro x hx
    by_contra hle; push Not at hle
    have hxIcc : x ∈ Finset.Icc 1 (max M₁ 1) := Finset.mem_Icc.mpr ⟨hx.1, hle⟩
    have hex : ∃ a, IsCollatzCycle a ∧ x ∈ CollatzGrandOrbit a := ⟨b_cyc, hb_cyc, hx⟩
    set a := Classical.choose hex
    have ha_spec := Classical.choose_spec hex
    set p := Classical.choose ha_spec.1.2
    have hp_spec := Classical.choose_spec ha_spec.1.2
    have hb_in_a : b_cyc ∈ CollatzGrandOrbit a := by
      have hx_in_b : b_cyc ∈ CollatzGrandOrbit x := by
        rcases hx with ⟨_, r, s, h⟩; exact ⟨hb_cyc.1, s, r, h.symm⟩
      exact collatzGrandOrbit_trans hx_in_b ha_spec.2
    have hble : b_cyc ≤ (Finset.range p).sup (fun t => Collatz.iter t a) :=
      hcyc_same a b_cyc p ha_spec.1 hb_cyc hp_spec.1 hp_spec.2 hb_in_a
    have hBx : B_of x = (Finset.range p).sup (fun t => Collatz.iter t a) := by
      dsimp only [B_of]; rw [dite_eq_left hex]
    have hle_all : B_of x ≤ B_all := Finset.le_sup (f := B_of) hxIcc
    omega
  have hne_orb : ∃ n : ℕ, n ∈ CollatzGrandOrbit b_cyc := ⟨b_cyc, ⟨hb_cyc.1, 0, 0, rfl⟩⟩
  set a_min : ℕ := Nat.find hne_orb
  have ha_min_mem : a_min ∈ CollatzGrandOrbit b_cyc := Nat.find_spec hne_orb
  have ha_min_gt : max M₁ 1 < a_min := hdisj_small a_min ha_min_mem
  have ha_min_ge_M1 : M₁ ≤ a_min := le_trans (le_max_left M₁ 1) ha_min_gt.le
  have ha_min_odd : Odd a_min := by
    rw [Nat.odd_iff]; by_contra hne
    have hev : a_min % 2 = 0 := by omega
    have h1 : 1 ≤ a_min / 2 := by omega
    have hmem : a_min / 2 ∈ CollatzGrandOrbit b_cyc := by
      have hstep : Collatz.step a_min = a_min / 2 := by unfold Collatz.step; rw [ite_eq_left hev]
      have ha_half : a_min / 2 ∈ CollatzGrandOrbit a_min := ⟨h1, 0, 1, by simpa [Collatz.iter] using hstep.symm⟩
      exact collatzGrandOrbit_trans ha_half ha_min_mem
    have hle := Nat.find_min' hne_orb hmem; omega
  have hsub_exc : ∀ n : ℕ, n ∈ CollatzGrandOrbit a_min → ∀ t : ℕ, a_min ≤ Collatz.iter t n := by
    intro n hn t
    have hiter_in : Collatz.iter t n ∈ CollatzGrandOrbit b_cyc := by
      have hpos : 1 ≤ Collatz.iter t n := by
        have h1 : 1 ≤ n := hn.1
        clear hn; induction t generalizing n with
        | zero => exact h1
        | succ t ih => exact ih (Collatz.step n) (by unfold Collatz.step; split_ifs <;> omega)
      have h2 : Collatz.iter t n ∈ CollatzGrandOrbit n := ⟨hpos, 0, t, rfl⟩
      exact collatzGrandOrbit_trans (collatzGrandOrbit_trans h2 hn) ha_min_mem
    exact Nat.find_min' hne_orb hiter_in
  have hM_lt := lt_of_lt_of_le (hM₁ a_min ha_min_ge_M1) (min_le_right _ _)
  have ha_pos : (0 : ℝ) < (a_min : ℝ) := by exact_mod_cast (show 0 < a_min by omega)
  have hΦ_lt : Φ a_min < c_bas / (a_min : ℝ) := by rw [lt_div_iff₀ ha_pos]; linarith
  set ε : ℝ := (c_bas / (a_min : ℝ) - Φ a_min) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨X₀, hX₀⟩ := hΦ a_min (by omega) ε hε
  obtain ⟨X, hX_ge, hX_lb⟩ := hbas_nat a_min ha_min_odd (max X₀ 1)
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX_ge
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hX_ub := hX₀ X (le_trans (le_max_left _ _) hX_ge)
  have hcard_le : ((Finset.Icc 1 X).filter (fun n => n ∈ CollatzGrandOrbit a_min)).card ≤ taoExcCount X a_min :=
    Finset.card_le_card fun n hn => by
      rcases Finset.mem_filter.mp hn with ⟨hI, hO⟩
      exact Finset.mem_filter.mpr ⟨hI, hsub_exc n hO⟩
  have hcard_R : (((Finset.Icc 1 X).filter (fun n => n ∈ CollatzGrandOrbit a_min)).card : ℝ) ≤ (taoExcCount X a_min : ℝ) := by
    exact_mod_cast hcard_le
  have hlb_div : c_bas / (a_min : ℝ) ≤ (taoExcCount X a_min : ℝ) / (X : ℝ) := by
    rw [le_div_iff₀ hX_pos]; linarith
  dsimp only [ε] at hX_ub; linarith

/-! ### Pillar 2, Theorem 6: Infinite Upper-Convergent `3x + d_n` Control Barrier -/

/-- Uncompressed `3x + d` Collatz step on `ℕ`. -/
def stepD (d n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + d

/-- `k`-fold iteration of uncompressed `3x + d` map on `ℕ`. -/
def iterD (d : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => iterD d k (stepD d n)

/-- Tao exceptional-set count at threshold `M` for the `3x + d` map up to `X`. -/
noncomputable def taoExcCountD (d X M : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter (fun n => ∀ t : ℕ, M ≤ iterD d t n)).card

/-- Syracuse step for `3x + d` (`d` odd). -/
noncomputable def syrStepD (d n : ℕ) : ℕ :=
  (3 * n + d) / 2 ^ ((3 * n + d).factorization 2)

/-- `k`-fold iteration of Syracuse `3x + d`. -/
noncomputable def syrIterD (d : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => syrIterD d k (syrStepD d n)

private lemma iterD_add (d a b n : ℕ) : iterD d (a + b) n = iterD d b (iterD d a n) := by
  induction a generalizing n with
  | zero => simp [iterD]
  | succ a ih => rw [Nat.succ_add]; exact ih (stepD d n)

private lemma iterD_two_pow_mul (d e m : ℕ) : iterD d e (2 ^ e * m) = m := by
  induction e generalizing m with
  | zero => simp [iterD]
  | succ e ih =>
    have hstep : stepD d (2 ^ (e + 1) * m) = 2 ^ e * m := by
      unfold stepD; rw [pow_succ', mul_assoc]; simp [Nat.mul_mod_right]
    rw [iterD, hstep]; exact ih m

/-- Farey / Stern–Brocot bracket step for `log₂ 3`: preserves `2^p₁ < 3^q₁`, `3^q₂ < 2^p₂`,
and `p₂ * q₁ - p₁ * q₂ = 1`. -/
private def fareyStep (s : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if 2 ^ (s.1 + s.2.2.1) < 3 ^ (s.2.1 + s.2.2.2) then
    (s.1 + s.2.2.1, s.2.1 + s.2.2.2, s.2.2.1, s.2.2.2)
  else
    (s.1, s.2.1, s.1 + s.2.2.1, s.2.1 + s.2.2.2)

private lemma two_pow_ne_three_pow {a b : ℕ} (ha : 1 ≤ a) : 2 ^ a ≠ 3 ^ b := by
  intro h
  have hev : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have hodd : Odd (3 ^ b) := Odd.pow ⟨1, rfl⟩
  rw [h] at hev
  obtain ⟨k, hk⟩ := hev; obtain ⟨j, hj⟩ := hodd; omega

private lemma exists_upper_convergent_log2_3 (K₀ : ℕ) :
    ∃ S K : ℕ, max K₀ 4 ≤ K ∧ 3 ^ K < 2 ^ S ∧
      ((K : ℝ) / 2) ≤ ((3 ^ K - 2 ^ K : ℕ) : ℝ) / ((2 ^ S - 3 ^ K : ℕ) : ℝ) := by
  let st : ℕ → ℕ × ℕ × ℕ × ℕ := fun t => fareyStep^[t] (1, 1, 2, 1)
  have hst_succ : ∀ t : ℕ, st (t + 1) = fareyStep (st t) := fun t =>
    Function.iterate_succ_apply' fareyStep t (1, 1, 2, 1)
  have hinv : ∀ t : ℕ,
      1 ≤ (st t).1 ∧ 1 ≤ (st t).2.1 ∧ 1 ≤ (st t).2.2.1 ∧ 1 ≤ (st t).2.2.2 ∧
      2 ^ (st t).1 < 3 ^ (st t).2.1 ∧ 3 ^ (st t).2.2.2 < 2 ^ (st t).2.2.1 ∧
      (st t).2.2.1 * (st t).2.1 = (st t).1 * (st t).2.2.2 + 1 := by
    intro t; induction t with
    | zero => dsimp only [st]; norm_num
    | succ t ih =>
      rcases ih with ⟨hp1, hq1, hp2, hq2, hlt1, hlt2, hdet⟩
      rw [hst_succ t]; unfold fareyStep
      split_ifs with hlt
      · dsimp only; refine ⟨by omega, by omega, hp2, hq2, hlt, hlt2, by nlinarith⟩
      · dsimp only
        have hgt : 3 ^ ((st t).2.1 + (st t).2.2.2) < 2 ^ ((st t).1 + (st t).2.2.1) :=
          lt_of_le_of_ne (Nat.le_of_not_lt hlt) (two_pow_ne_three_pow (by omega)).symm
        refine ⟨hp1, hq1, by omega, by omega, hlt1, hgt, by nlinarith⟩
  have hq2_unb : ∀ N : ℕ, ∃ t : ℕ, N ≤ (st t).2.2.2 := by
    intro N; by_contra hbd; push Not at hbd
    have hne : Set.Nonempty (Set.range (fun t : ℕ => (st t).2.2.2)) := ⟨(st 0).2.2.2, 0, rfl⟩
    have hbdd : BddAbove (Set.range (fun t : ℕ => (st t).2.2.2)) := ⟨N, by rintro _ ⟨t, rfl⟩; exact (hbd t).le⟩
    obtain ⟨t₀, ht₀⟩ : ∃ t₀, ∀ t, (st t).2.2.2 ≤ (st t₀).2.2.2 := by
      obtain ⟨t₀, ht₀⟩ := Nat.sSup_mem hne hbdd
      exact ⟨t₀, fun t => by have hle := le_csSup hbdd ⟨t, rfl⟩; dsimp only at ht₀ hle; omega⟩
    have hstep_q1 : ∀ k : ℕ,
        (st (t₀ + k)).2.2.1 = (st t₀).2.2.1 ∧ (st (t₀ + k)).2.2.2 = (st t₀).2.2.2 ∧
        (st t₀).2.1 + k ≤ (st (t₀ + k)).2.1 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hst_eq : st (t₀ + (k + 1)) = fareyStep (st (t₀ + k)) := by rw [← add_assoc]; exact hst_succ _
        have hinvk := hinv (t₀ + k)
        have hmax := ht₀ (t₀ + (k + 1))
        rw [hst_eq] at hmax ⊢; unfold fareyStep at hmax ⊢
        split_ifs at hmax ⊢ with hlt
        · dsimp only; exact ⟨ih.1, ih.2.1, by omega⟩
        · dsimp only at hmax; omega
    set p₂₀ := (st t₀).2.2.1; set q₂₀ := (st t₀).2.2.2
    have hinv0 := hinv t₀
    have hgap_pos : 0 < (p₂₀ : ℝ) * Real.log 2 - (q₂₀ : ℝ) * Real.log 3 := by
      have hpow : (3 : ℝ) ^ q₂₀ < (2 : ℝ) ^ p₂₀ := by exact_mod_cast hinv0.2.2.2.2.2.1
      have hlog := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at hlog; linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.log 2 / ((p₂₀ : ℝ) * Real.log 2 - (q₂₀ : ℝ) * Real.log 3))
    have hinvk := hinv (t₀ + k)
    have hsk := hstep_q1 k
    set p₁ := (st (t₀ + k)).1; set q₁ := (st (t₀ + k)).2.1
    have hlt1_log : (p₁ : ℝ) * Real.log 2 < (q₁ : ℝ) * Real.log 3 := by
      have hpow : (2 : ℝ) ^ p₁ < (3 : ℝ) ^ q₁ := by exact_mod_cast hinvk.2.2.2.2.1
      have hlog := Real.log_lt_log (by positivity) hpow
      rwa [Real.log_pow, Real.log_pow] at hlog
    have hdetR : (p₂₀ : ℝ) * (q₁ : ℝ) = (p₁ : ℝ) * (q₂₀ : ℝ) + 1 := by
      have hnat := hinvk.2.2.2.2.2.2; rw [hsk.1, hsk.2.1] at hnat; exact_mod_cast hnat
    have hq2_pos : (0 : ℝ) < (q₂₀ : ℝ) := by exact_mod_cast hinv0.2.2.2.1
    have hgap_le : ((p₂₀ : ℝ) * Real.log 2 - (q₂₀ : ℝ) * Real.log 3) * (q₁ : ℝ) < Real.log 2 := by
      have h1 : ((p₂₀ : ℝ) * Real.log 2 - (q₂₀ : ℝ) * Real.log 3) * (q₁ : ℝ) =
          Real.log 2 - (q₂₀ : ℝ) * ((q₁ : ℝ) * Real.log 3 - (p₁ : ℝ) * Real.log 2) := by
        calc _ = ((p₂₀ : ℝ) * (q₁ : ℝ)) * Real.log 2 - (q₂₀ : ℝ) * (q₁ : ℝ) * Real.log 3 := by ring
          _ = ((p₁ : ℝ) * (q₂₀ : ℝ) + 1) * Real.log 2 - (q₂₀ : ℝ) * (q₁ : ℝ) * Real.log 3 := by rw [hdetR]
          _ = _ := by ring
      rw [h1]; nlinarith
    have hk_le_q1 : (k : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast (show k ≤ q₁ by omega)
    have h1 := (div_lt_iff₀ hgap_pos).mp hk
    nlinarith
  obtain ⟨t₁, ht₁⟩ := hq2_unb (max K₀ 4)
  have hq1_inc : ∃ t : ℕ, t₁ ≤ t ∧ (st t).2.1 < (st (t + 1)).2.1 := by
    by_contra hno; push Not at hno
    have hstep_q2 : ∀ k : ℕ,
        (st (t₁ + k)).1 = (st t₁).1 ∧ (st (t₁ + k)).2.1 = (st t₁).2.1 ∧
        (st t₁).2.2.2 + k ≤ (st (t₁ + k)).2.2.2 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hst_eq : st (t₁ + (k + 1)) = fareyStep (st (t₁ + k)) := by rw [← add_assoc]; exact hst_succ _
        have hinvk := hinv (t₁ + k)
        have hle := hno (t₁ + k) (by omega)
        rw [show t₁ + k + 1 = t₁ + (k + 1) by omega, hst_eq] at hle
        rw [hst_eq]; unfold fareyStep at hle ⊢
        split_ifs at hle ⊢ with hlt
        · dsimp only at hle; omega
        · dsimp only; exact ⟨ih.1, ih.2.1, by omega⟩
    set p₁₀ := (st t₁).1; set q₁₀ := (st t₁).2.1
    have hinv1 := hinv t₁
    have hgap_pos : 0 < (q₁₀ : ℝ) * Real.log 3 - (p₁₀ : ℝ) * Real.log 2 := by
      have hpow : (2 : ℝ) ^ p₁₀ < (3 : ℝ) ^ q₁₀ := by exact_mod_cast hinv1.2.2.2.2.1
      have hlog := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at hlog; linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.log 2 / ((q₁₀ : ℝ) * Real.log 3 - (p₁₀ : ℝ) * Real.log 2))
    have hinvk := hinv (t₁ + k)
    have hsk := hstep_q2 k
    set p₂ := (st (t₁ + k)).2.2.1; set q₂ := (st (t₁ + k)).2.2.2
    have hgt2_log : (q₂ : ℝ) * Real.log 3 < (p₂ : ℝ) * Real.log 2 := by
      have hpow : (3 : ℝ) ^ q₂ < (2 : ℝ) ^ p₂ := by exact_mod_cast hinvk.2.2.2.2.2.1
      have hlog := Real.log_lt_log (by positivity) hpow
      rwa [Real.log_pow, Real.log_pow] at hlog
    have hdetR : (p₂ : ℝ) * (q₁₀ : ℝ) = (p₁₀ : ℝ) * (q₂ : ℝ) + 1 := by
      have hnat := hinvk.2.2.2.2.2.2; rw [hsk.1, hsk.2.1] at hnat; exact_mod_cast hnat
    have hq1_pos : (0 : ℝ) < (q₁₀ : ℝ) := by exact_mod_cast hinv1.2.1
    have hgap_le : ((q₁₀ : ℝ) * Real.log 3 - (p₁₀ : ℝ) * Real.log 2) * (q₂ : ℝ) < Real.log 2 := by
      have h1 : ((q₁₀ : ℝ) * Real.log 3 - (p₁₀ : ℝ) * Real.log 2) * (q₂ : ℝ) =
          Real.log 2 - (q₁₀ : ℝ) * ((p₂ : ℝ) * Real.log 2 - (q₂ : ℝ) * Real.log 3) := by
        calc _ = (q₁₀ : ℝ) * (q₂ : ℝ) * Real.log 3 - ((p₁₀ : ℝ) * (q₂ : ℝ)) * Real.log 2 := by ring
          _ = (q₁₀ : ℝ) * (q₂ : ℝ) * Real.log 3 - ((p₂ : ℝ) * (q₁₀ : ℝ) - 1) * Real.log 2 := by
                linear_combination Real.log 2 * hdetR
          _ = _ := by ring
      rw [h1]; nlinarith
    have hk_le_q2 : (k : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast (show k ≤ q₂ by omega)
    have h1 := (div_lt_iff₀ hgap_pos).mp hk
    nlinarith
  obtain ⟨t_star, ht_star_ge, hinc⟩ := hq1_inc
  have hmono2 : ∀ t₁ t₂ : ℕ, t₁ ≤ t₂ → (st t₁).2.2.2 ≤ (st t₂).2.2.2 := by
    intro t₁ t₂ hle; induction t₂, hle using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      have h1 : (st k).2.2.2 ≤ (st (k + 1)).2.2.2 := by
        rw [hst_succ k]; unfold fareyStep; split_ifs <;> dsimp only <;> omega
      exact ih.trans h1
  have hq2_star : max K₀ 4 ≤ (st (t_star + 1)).2.2.2 := ht₁.trans (hmono2 t₁ (t_star + 1) (by omega))
  have hq1_gt_q2 : (st (t_star + 1)).2.2.2 ≤ (st (t_star + 1)).2.1 := by
    rw [hst_succ t_star] at hinc ⊢; unfold fareyStep at hinc ⊢
    split_ifs at hinc ⊢ <;> dsimp only at hinc ⊢ <;> omega
  have hinv_s := hinv (t_star + 1)
  set p₁ := (st (t_star + 1)).1; set q₁ := (st (t_star + 1)).2.1
  set S := (st (t_star + 1)).2.2.1; set K := (st (t_star + 1)).2.2.2
  refine ⟨S, K, hq2_star, hinv_s.2.2.2.2.2.1, ?_⟩
  have hK4 : 4 ≤ K := le_trans (le_max_right K₀ 4) hq2_star
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hq1_ge_K : (K : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq1_gt_q2
  have hlt1_log : (p₁ : ℝ) * Real.log 2 < (q₁ : ℝ) * Real.log 3 := by
    have hpow : (2 : ℝ) ^ p₁ < (3 : ℝ) ^ q₁ := by exact_mod_cast hinv_s.2.2.2.2.1
    have hlog := Real.log_lt_log (by positivity) hpow
    rwa [Real.log_pow, Real.log_pow] at hlog
  have hdetR : (S : ℝ) * (q₁ : ℝ) = (p₁ : ℝ) * (K : ℝ) + 1 := by exact_mod_cast hinv_s.2.2.2.2.2.2
  have hgap_log : (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 < Real.log 2 / (K : ℝ) := by
    have h1 : ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) * (q₁ : ℝ) < Real.log 2 := by
      have heq : ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) * (q₁ : ℝ) =
          Real.log 2 - (K : ℝ) * ((q₁ : ℝ) * Real.log 3 - (p₁ : ℝ) * Real.log 2) := by
        calc _ = ((S : ℝ) * (q₁ : ℝ)) * Real.log 2 - (K : ℝ) * (q₁ : ℝ) * Real.log 3 := by ring
          _ = ((p₁ : ℝ) * (K : ℝ) + 1) * Real.log 2 - (K : ℝ) * (q₁ : ℝ) * Real.log 3 := by rw [hdetR]
          _ = _ := by ring
      rw [heq]; nlinarith
    have hgap_pos : 0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
      have hpow : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by exact_mod_cast hinv_s.2.2.2.2.2.1
      have hlog := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at hlog; linarith
    rw [lt_div_iff₀ hK_pos]
    nlinarith
  have hlog2_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hdiff_le : ((2 ^ S - 3 ^ K : ℕ) : ℝ) ≤ (14 / 10 : ℝ) * (3 : ℝ) ^ K / (K : ℝ) := by
    have hcast : ((2 ^ S - 3 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ S - (3 : ℝ) ^ K := by
      rw [Nat.cast_sub hinv_s.2.2.2.2.2.1.le]; push_cast; rfl
    rw [hcast]
    have hratio : (2 : ℝ) ^ S / (3 : ℝ) ^ K = Real.exp ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    have hx_le : (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 ≤ (7 / 10 : ℝ) / (K : ℝ) := by
      have : Real.log 2 / (K : ℝ) ≤ (7 / 10 : ℝ) / (K : ℝ) := div_le_div_of_nonneg_right hlog2_lt.le hK_pos.le
      linarith
    have hx_half : (7 / 10 : ℝ) / (K : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hK_pos]
      have hK4R : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK4
      linarith
    have hexp_ub : Real.exp ((7 / 10 : ℝ) / (K : ℝ)) ≤ 1 + 2 * ((7 / 10 : ℝ) / (K : ℝ)) := by
      have h1 := Real.exp_bound' (x := (7 / 10 : ℝ) / (K : ℝ)) (n := 2) (by positivity) (by linarith) (by decide)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1
      have ht : 0 ≤ (7 / 10 : ℝ) / (K : ℝ) := by positivity
      norm_num at h1
      nlinarith
    have h2S_le : (2 : ℝ) ^ S / (3 : ℝ) ^ K ≤ 1 + (14 / 10 : ℝ) / (K : ℝ) := by
      rw [hratio]
      calc Real.exp ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3)
          ≤ Real.exp ((7 / 10 : ℝ) / (K : ℝ)) := Real.exp_le_exp.mpr hx_le
        _ ≤ 1 + 2 * ((7 / 10 : ℝ) / (K : ℝ)) := hexp_ub
        _ = 1 + (14 / 10 : ℝ) / (K : ℝ) := by ring
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ K)).mp h2S_le
    linarith [show (1 + (14 / 10 : ℝ) / (K : ℝ)) * (3 : ℝ) ^ K = (3 : ℝ) ^ K + (14 / 10 : ℝ) * (3 : ℝ) ^ K / (K : ℝ) by ring]
  have hnum_ge : (4 / 5 : ℝ) * (3 : ℝ) ^ K ≤ ((3 ^ K - 2 ^ K : ℕ) : ℝ) := by
    have h23 : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by decide) K
    rw [Nat.cast_sub h23]; push_cast
    have hpow : (2 / 3 : ℝ) ^ K ≤ (2 / 3 : ℝ) ^ 4 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hK4
    have h1 : (2 : ℝ) ^ K / (3 : ℝ) ^ K ≤ 16 / 81 := by rw [← div_pow]; norm_num at hpow; linarith
    have h2 : (2 : ℝ) ^ K ≤ (16 / 81 : ℝ) * (3 : ℝ) ^ K := (div_le_iff₀ (by positivity)).mp h1
    nlinarith [show (0 : ℝ) < (3 : ℝ) ^ K by positivity]
  have hden_pos : (0 : ℝ) < ((2 ^ S - 3 ^ K : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 ^ S - 3 ^ K by have := hinv_s.2.2.2.2.2.1; omega)
  rw [le_div_iff₀ hden_pos]
  calc ((K : ℝ) / 2) * ((2 ^ S - 3 ^ K : ℕ) : ℝ)
      ≤ ((K : ℝ) / 2) * ((14 / 10 : ℝ) * (3 : ℝ) ^ K / (K : ℝ)) := mul_le_mul_of_nonneg_left hdiff_le (by positivity)
    _ = (7 / 10 : ℝ) * (3 : ℝ) ^ K := by field_simp; ring
    _ ≤ (4 / 5 : ℝ) * (3 : ℝ) ^ K := by linarith [show (0 : ℝ) < (3 : ℝ) ^ K by positivity]
    _ ≤ ((3 ^ K - 2 ^ K : ℕ) : ℝ) := hnum_ge

/-- General `3x + d` non-dipping backward preimage `backPreimageD d a u = (2^{S(u)} a - d * C(u)) / 3^n`. -/
private def backPreimageD (d a : ℕ) {n : ℕ} (u : Fin n → ℕ) : ℕ :=
  (2 ^ wordSum u * a - d * wordC u) / 3 ^ n

private lemma syrStepD_factor {d n : ℕ} (hd : Odd d) (hn : Odd n) :
    2 ^ ((3 * n + d).factorization 2) * syrStepD d n = 3 * n + d ∧
    Odd (syrStepD d n) ∧ 1 ≤ (3 * n + d).factorization 2 := by
  have hd_mod : d % 2 = 1 := Nat.odd_iff.mp hd
  have hn_mod : n % 2 = 1 := Nat.odd_iff.mp hn
  have hpos : 3 * n + d ≠ 0 := by omega
  have hdvd : 2 ^ ((3 * n + d).factorization 2) ∣ 3 * n + d := Nat.ordProj_dvd (3 * n + d) 2
  have hmul : 2 ^ ((3 * n + d).factorization 2) * syrStepD d n = 3 * n + d := Nat.mul_div_cancel' hdvd
  have hndvd : ¬ 2 ∣ syrStepD d n := by
    intro h2
    have hpow : 2 ^ ((3 * n + d).factorization 2 + 1) ∣ 3 * n + d := by
      rw [pow_succ]; exact (mul_dvd_mul_left _ h2).trans (by rw [hmul])
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos).mp hpow
    omega
  have hodd : Odd (syrStepD d n) := Nat.odd_iff.mpr (by omega)
  have h2dvd : 2 ∣ 3 * n + d := by omega
  have hfac1 : 1 ≤ (3 * n + d).factorization 2 := by
    have h2p : 2 ^ 1 ∣ 3 * n + d := by rw [pow_one]; exact h2dvd
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos).mp h2p
  exact ⟨hmul, hodd, hfac1⟩

private lemma wordC_snoc_w289 : ∀ (n : ℕ) (v : Fin n → ℕ) (e : ℕ),
    wordC (Fin.snoc (α := fun _ => ℕ) v e) = 2 ^ (e + 1) * wordC v + 3 ^ n := by
  intro n; induction n with
  | zero =>
    intro v e
    unfold wordC suffixSum
    simp
  | succ m ihm =>
    intro v e
    have htail : Fin.tail (Fin.snoc (α := fun _ => ℕ) v e) = Fin.snoc (α := fun _ => ℕ) (Fin.tail v) e := by
      ext i; by_cases hi : i.val < m
      · rw [show i = Fin.castSucc ⟨i.val, hi⟩ by ext; rfl, Fin.snoc_castSucc]
        change Fin.snoc (α := fun _ => ℕ) v e (Fin.castSucc ⟨i.val + 1, by omega⟩) = v ⟨i.val + 1, by omega⟩
        rw [Fin.snoc_castSucc]
      · rw [show i = Fin.last m by ext; rw [Fin.val_last]; omega, Fin.snoc_last]
        change Fin.snoc (α := fun _ => ℕ) v e (Fin.last (m + 1)) = e
        rw [Fin.snoc_last]
    have h0 : Fin.snoc (α := fun _ => ℕ) v e 0 = v 0 := by
      change Fin.snoc (α := fun _ => ℕ) v e (Fin.castSucc 0) = v 0
      rw [Fin.snoc_castSucc]
    have hcs : Fin.cons (v 0) (Fin.snoc (α := fun _ => ℕ) (Fin.tail v) e) = Fin.snoc (α := fun _ => ℕ) v e := by
      rw [← h0, ← htail, Fin.cons_self_tail]
    have hcv : Fin.cons (v 0) (Fin.tail v) = v := Fin.cons_self_tail v
    rw [← hcs, wordC_cons]
    conv_rhs => rw [← hcv, wordC_cons]
    rw [ihm (Fin.tail v) e]
    have hSt : wordSum (Fin.snoc (α := fun _ => ℕ) (Fin.tail v) e) = wordSum (Fin.tail v) + (e + 1) := by
      unfold wordSum; rw [Fin.sum_univ_castSucc]; simp [Fin.snoc]
    rw [hSt, pow_add, pow_succ']; ring

private lemma odd_sub_of_even_odd {a b : ℕ} (ha : 2 ∣ a) (hb : Odd b) (hlt : b < a) : Odd (a - b) := by
  rw [Nat.odd_iff]; obtain ⟨k, hk⟩ := ha; obtain ⟨j, hj⟩ := hb; omega

private lemma syrStepD_eq_of_factor {d x y e : ℕ} (hd : Odd d) (hx : Odd x) (hy : Odd y)
    (heq : 3 * x + d = 2 ^ e * y) : syrStepD d x = y := by
  obtain ⟨hfac, hodd, _⟩ := syrStepD_factor hd hx
  have hmatch : 2 ^ ((3 * x + d).factorization 2) * syrStepD d x = 2 ^ e * y := hfac.trans heq
  have hle : ∀ p q u v : ℕ, Odd u → Odd v → 2 ^ p * u = 2 ^ q * v → p ≤ q → p = q := by
    intro p q u v hu _ he hpq
    by_contra hne
    have hpow : 2 ^ p * (2 ^ (q - p) * v) = 2 ^ p * u := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hpq, he]
    have hcancel := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ p) hpow
    have h2u : 2 ∣ u := hcancel ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) v
    have := Nat.odd_iff.mp hu; omega
  have hexp : (3 * x + d).factorization 2 = e := by
    rcases le_total ((3 * x + d).factorization 2) e with h1 | h2
    · exact hle _ _ _ _ hodd hy hmatch h1
    · exact (hle _ _ _ _ hy hodd hmatch.symm h2).symm
  rw [hexp] at hmatch
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hmatch

private lemma iterD_syrStepD_between {d y : ℕ} (hd : Odd d) (hy : Odd y) :
    iterD d (1 + (3 * y + d).factorization 2) y = syrStepD d y ∧
    ∀ t : ℕ, t ≤ 1 + (3 * y + d).factorization 2 → min y (syrStepD d y) ≤ iterD d t y := by
  obtain ⟨hfac, _, _⟩ := syrStepD_factor hd hy
  have hy_odd : y % 2 = 1 := Nat.odd_iff.mp hy
  have hstep1 : stepD d y = 2 ^ ((3 * y + d).factorization 2) * syrStepD d y := by
    unfold stepD; rw [ite_eq_right (by omega), hfac]
  constructor
  · rw [show 1 + (3 * y + d).factorization 2 = 1 + (3 * y + d).factorization 2 by rfl, iterD_add,
      iterD, iterD, hstep1, iterD_two_pow_mul]
  · intro t ht
    cases t with
    | zero => simp [iterD]
    | succ t' =>
      have ht' : t' ≤ (3 * y + d).factorization 2 := by omega
      have hsp : 2 ^ ((3 * y + d).factorization 2) * syrStepD d y =
          2 ^ t' * (2 ^ ((3 * y + d).factorization 2 - t') * syrStepD d y) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le ht']
      rw [iterD, hstep1, hsp, iterD_two_pow_mul]
      exact (min_le_right y (syrStepD d y)).trans (Nat.le_mul_of_pos_left _ (by positivity))

private lemma backPreimageD_spec {d a : ℕ} (hd : Odd d) (hd3 : ¬ 3 ∣ d) (ha : Odd a)
    (ha_big : 2 * (d : ℝ) * (B0_nd + 2) ≤ (a : ℝ)) :
    ∀ {n : ℕ} (u : Fin n → ℕ), IsNonDippingGood u →
      wordY n u = (a : ZMod (3 ^ n)) * (d : ZMod (3 ^ n))⁻¹ →
      let y := backPreimageD d a u
      Odd y ∧ syrIterD d n y = a ∧
      3 ^ n * y + d * wordC u = 2 ^ wordSum u * a ∧
      (∀ r : ℕ, r ≤ n → a ≤ 2 * syrIterD d r y) ∧
      (y : ℝ) ≤ (a : ℝ) * (2 : ℝ) ^ wordSum u / (3 : ℝ) ^ n ∧
      (3 : ℝ) ^ n * wordWeight u / (a : ℝ) ≤ (1 : ℝ) / (y : ℝ) := by
  intro n; induction n with
  | zero =>
    intro u _ _
    have h0 : backPreimageD d a u = a := by
      unfold backPreimageD wordSum wordC; simp
    dsimp only; rw [h0]
    have ha_pos : (0 : ℝ) < (a : ℝ) := by have := Nat.odd_iff.mp ha; exact_mod_cast (show 0 < a by omega)
    refine ⟨ha, rfl, by unfold wordSum wordC; simp,
      fun r hr => by rw [show r = 0 by omega]; simp [syrIterD]; omega,
      by unfold wordSum; simp, by unfold Syracuse3Adic.wordWeight wordSum; simp⟩
  | succ n ih =>
    intro u hu_nd hu_Y
    have hcons : Fin.cons (u 0) (Fin.tail u) = u := Fin.cons_self_tail u
    have hCu : wordC u = 2 ^ wordSum (Fin.tail u) + 3 * wordC (Fin.tail u) := by
      conv_lhs => rw [← hcons]; exact wordC_cons (u 0) (Fin.tail u)
    have hSu : wordSum u = (u 0 + 1) + wordSum (Fin.tail u) := by
      conv_lhs => rw [← hcons]; exact wordSum_cons (u 0) (Fin.tail u)
    have hd_unit : IsUnit (d : ZMod (3 ^ (n + 1))) :=
      (ZMod.isUnit_iff_coprime d (3 ^ (n + 1))).mpr ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hd3 |>.symm.pow_right (n + 1))
    have hd_mul_inv : (d : ZMod (3 ^ (n + 1))) * (d : ZMod (3 ^ (n + 1)))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit (d : ZMod (3 ^ (n + 1))) hd_unit
    have hmod_all : (d : ZMod (3 ^ (n + 1))) * (wordC u : ZMod (3 ^ (n + 1))) =
        (2 : ZMod (3 ^ (n + 1))) ^ wordSum u * (a : ZMod (3 ^ (n + 1))) := by
      have h1 := (wordY_eq_iff (n + 1) u _).mp hu_Y
      have h2 := congrArg (fun z => (d : ZMod (3 ^ (n + 1))) * z) h1
      calc (d : ZMod (3 ^ (n + 1))) * (wordC u : ZMod (3 ^ (n + 1)))
          = (d : ZMod (3 ^ (n + 1))) * ((2 : ZMod (3 ^ (n + 1))) ^ wordSum u * ((a : ZMod (3 ^ (n + 1))) * (d : ZMod (3 ^ (n + 1)))⁻¹)) := h2
        _ = (2 : ZMod (3 ^ (n + 1))) ^ wordSum u * (a : ZMod (3 ^ (n + 1))) * ((d : ZMod (3 ^ (n + 1))) * (d : ZMod (3 ^ (n + 1)))⁻¹) := by ring
        _ = (2 : ZMod (3 ^ (n + 1))) ^ wordSum u * (a : ZMod (3 ^ (n + 1))) := by rw [hd_mul_inv, mul_one]
    have hdvd_all : 3 ^ (n + 1) ∣ (2 ^ wordSum u * a - d * wordC u) ∧ d * wordC u < 2 ^ wordSum u * a := by
      have hC_le : (wordC u : ℝ) ≤ (B0_nd + 2) * (2 : ℝ) ^ wordSum u := by
        have hrbo := hu_nd.2; unfold wordRbo at hrbo
        have h1 := mul_le_mul_of_nonneg_right hrbo (show (0 : ℝ) ≤ (2 : ℝ) ^ wordSum u by positivity)
        have hc : (2 : ℝ)⁻¹ ^ wordSum u * (2 : ℝ) ^ wordSum u = 1 := by rw [← mul_pow]; norm_num
        linarith [show (wordC u : ℝ) * (2 : ℝ)⁻¹ ^ wordSum u * (2 : ℝ) ^ wordSum u = (wordC u : ℝ) by rw [mul_assoc, hc, mul_one]]
      have hlt_real : (d : ℝ) * (wordC u : ℝ) < (2 : ℝ) ^ wordSum u * (a : ℝ) := by
        have hd_pos : (0 : ℝ) < (d : ℝ) := by have := Nat.odd_iff.mp hd; exact_mod_cast (show 0 < d by omega)
        have h2_pos : (0 : ℝ) < (2 : ℝ) ^ wordSum u := by positivity
        have hB : (0 : ℝ) < B0_nd + 2 := by linarith [B0_nd_pos]
        have hda : (d : ℝ) * (B0_nd + 2) < (a : ℝ) := by
          have : 0 < (d : ℝ) * (B0_nd + 2) := mul_pos hd_pos hB; linarith
        calc (d : ℝ) * (wordC u : ℝ)
            ≤ (d : ℝ) * ((B0_nd + 2) * (2 : ℝ) ^ wordSum u) := mul_le_mul_of_nonneg_left hC_le hd_pos.le
          _ = ((d : ℝ) * (B0_nd + 2)) * (2 : ℝ) ^ wordSum u := by ring
          _ < (a : ℝ) * (2 : ℝ) ^ wordSum u := mul_lt_mul_of_pos_right hda h2_pos
          _ = (2 : ℝ) ^ wordSum u * (a : ℝ) := mul_comm _ _
      have hlt_nat : d * wordC u < 2 ^ wordSum u * a := by exact_mod_cast hlt_real
      have hsub_zero : ((2 ^ wordSum u * a - d * wordC u : ℕ) : ZMod (3 ^ (n + 1))) = 0 := by
        rw [Nat.cast_sub hlt_nat.le]; push_cast; linear_combination -hmod_all
      exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp hsub_zero, hlt_nat⟩
    set y := backPreimageD d a u
    have haff : 3 ^ (n + 1) * y + d * wordC u = 2 ^ wordSum u * a := by
      dsimp only [y, backPreimageD]
      have hmul := Nat.mul_div_cancel' hdvd_all.1
      omega
    have hC_odd_aux : ∀ {m : ℕ} (w : Fin (m + 1) → ℕ), wordC w % 2 = 1 := by
      intro m; induction m with
      | zero =>
        intro w; unfold wordC suffixSum
        have hfin : ∑ i : Fin 1, 3 ^ (i : ℕ) * 2 ^ (∑ j ∈ Finset.univ.filter (fun t : Fin 1 => i < t), (w j + 1)) = 1 := by
          rw [Fin.sum_univ_one]
          have hempty : Finset.univ.filter (fun t : Fin 1 => (0 : Fin 1) < t) = ∅ := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            exact not_lt_of_ge (show t ≤ (0 : Fin 1) by omega)
          rw [hempty, Finset.sum_empty]; norm_num
        rw [hfin]
      | succ m ihm =>
        intro w
        have hc : Fin.cons (w 0) (Fin.tail w) = w := Fin.cons_self_tail w
        have hCw : wordC w = 2 ^ wordSum (Fin.tail w) + 3 * wordC (Fin.tail w) := by
          conv_lhs => rw [← hc]; exact wordC_cons (w 0) (Fin.tail w)
        have hS_pos : 1 ≤ wordSum (Fin.tail w) := by
          unfold wordSum
          have h0 : 0 < (Fin.tail w 0) + 1 := Nat.succ_pos _
          have hle := Finset.single_le_sum (f := fun i : Fin (m + 1) => Fin.tail w i + 1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (m + 1)))
          omega
        have h2ev : 2 ∣ 2 ^ wordSum (Fin.tail w) := dvd_pow_self 2 (by omega)
        have htail := ihm (Fin.tail w)
        obtain ⟨k₂, hk₂⟩ := h2ev
        rw [hCw, hk₂]; omega
    have hy_odd : Odd y := by
      rw [Nat.odd_iff]
      have h3odd : 3 ^ (n + 1) % 2 = 1 := Nat.odd_iff.mp (Odd.pow ⟨1, rfl⟩)
      have hd_odd : d % 2 = 1 := Nat.odd_iff.mp hd
      have hC_odd : wordC u % 2 = 1 := hC_odd_aux u
      have hSu_pos : 1 ≤ wordSum u := by rw [hSu]; omega
      have h2ev : (2 ^ wordSum u * a) % 2 = 0 := by
        obtain ⟨k₂, hk₂⟩ := dvd_pow_self 2 (by omega : wordSum u ≠ 0)
        rw [hk₂, mul_assoc]; exact Nat.mul_mod_right _ _
      have hdC : (d * wordC u) % 2 = 1 := by rw [Nat.mul_mod, hd_odd, hC_odd]
      have h3y : (3 ^ (n + 1) * y) % 2 = y % 2 := by rw [Nat.mul_mod, h3odd, one_mul, Nat.mod_mod]
      have hsum_mod : ((3 ^ (n + 1) * y) % 2 + (d * wordC u) % 2) % 2 = 0 := by
        rw [← Nat.add_mod, haff, h2ev]
      rw [h3y, hdC] at hsum_mod; omega
    -- Step 1: Show `syrStepD d y = backPreimageD d a (prefixWord n (Nat.le_succ n) u)`!
    -- Wait: `prefixWord n (Nat.le_succ n) u` drops the LAST entry `u (Fin.last n)`, NOT `u 0`!
    -- Look at `wordC u = 3 * wordC (init u) + ...`? No! `wordC (Fin.cons a v) = 2^(S(v)) + 3 * wordC v`,
    -- wait: in `wordY`, `u 0` is the FIRST Syracuse step from `y` or the LAST step into `a`?!
    -- CHECK `haff`: `3^(n+1) * y + d * (2^(S(tail u)) + 3 * wordC (tail u)) = 2^(u 0 + 1 + S(tail u)) * a`!
    -- Wait: `3 * (3^n * y + d * wordC (tail u)) = 2^(S(tail u)) * (2^(u 0 + 1) * a - d)`!
    -- So `y_last := (2^(u 0 + 1) * a - d) / 3` has `syrStepD d y_last = a`, and `y` reaches `y_last` in `n` steps!
    -- Whereas for `Fin.snoc v e`: `wordC (Fin.snoc v e) = 2^(e + 1) * wordC v + 3^n`,
    -- so `3 * y + d = 2^(e + 1) * backPreimageD d a v`, meaning `syrStepD d y = backPreimageD d a v`!!
    set v : Fin n → ℕ := prefixWord n (Nat.le_succ n) u
    set e_last : ℕ := u ⟨n, Nat.lt_succ_self n⟩
    have hv_nd : IsNonDippingGood v := isNonDippingGood_prefixWord (Nat.le_succ n) hu_nd
    have hv_Y : wordY n v = (a : ZMod (3 ^ n)) * (d : ZMod (3 ^ n))⁻¹ := by
      have hp := proj3_wordY_prefix (Nat.le_succ n) u
      rw [hu_Y, map_mul, map_natCast] at hp
      have hinv_proj : proj3 (Nat.le_succ n) ((d : ZMod (3 ^ (n + 1)))⁻¹) = (d : ZMod (3 ^ n))⁻¹ := by
        have hd_unit_n : IsUnit (d : ZMod (3 ^ n)) :=
          (ZMod.isUnit_iff_coprime d (3 ^ n)).mpr ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hd3 |>.symm.pow_right n)
        have h1 : (d : ZMod (3 ^ n)) * proj3 (Nat.le_succ n) ((d : ZMod (3 ^ (n + 1)))⁻¹) = 1 := by
          rw [← map_natCast (proj3 (Nat.le_succ n)) d, ← map_mul, hd_mul_inv, map_one]
        have h2 := congrArg (fun z => (d : ZMod (3 ^ n))⁻¹ * z) h1
        rw [← mul_assoc, mul_comm (d : ZMod (3 ^ n))⁻¹, ZMod.mul_inv_of_unit (d : ZMod (3 ^ n)) hd_unit_n, one_mul, mul_one] at h2
        exact h2
      rw [hinv_proj] at hp; exact hp.symm
    have ⟨hv_odd, hv_iter, hv_aff, hv_nd_ge, _, _⟩ := ih v hv_nd hv_Y
    have hS_split : wordSum u = wordSum v + (e_last + 1) := by
      unfold wordSum; rw [Fin.sum_univ_castSucc]; rfl
    have hC_split : wordC u = 2 ^ (e_last + 1) * wordC v + 3 ^ n := by
      have hsnoc : Fin.snoc (α := fun _ => ℕ) v e_last = u := by
        ext i; by_cases hi : i.val < n
        · rw [show i = Fin.castSucc ⟨i.val, hi⟩ by ext; rfl, Fin.snoc_castSucc]; rfl
        · rw [show i = Fin.last n by ext; rw [Fin.val_last]; omega, Fin.snoc_last]; rfl
      rw [← hsnoc]; exact wordC_snoc_w289 n v e_last
    have hstep_eq : 3 * y + d = 2 ^ (e_last + 1) * backPreimageD d a v := by
      have hmul : 3 ^ n * (3 * y + d) = 3 ^ n * (2 ^ (e_last + 1) * backPreimageD d a v) := by
        have h1 : 3 ^ n * (3 * y + d) = 3 ^ (n + 1) * y + d * 3 ^ n := by rw [pow_succ']; ring
        have h2 : 3 ^ n * (2 ^ (e_last + 1) * backPreimageD d a v) =
            2 ^ (e_last + 1) * (2 ^ wordSum v * a - d * wordC v) := by
          have : 3 ^ n * backPreimageD d a v = 2 ^ wordSum v * a - d * wordC v := by omega
          calc 3 ^ n * (2 ^ (e_last + 1) * backPreimageD d a v)
              = 2 ^ (e_last + 1) * (3 ^ n * backPreimageD d a v) := by ring
            _ = 2 ^ (e_last + 1) * (2 ^ wordSum v * a - d * wordC v) := by rw [this]
        have h3 : 2 ^ (e_last + 1) * (3 ^ n * backPreimageD d a v + d * wordC v) =
            2 ^ wordSum u * a := by
          rw [hv_aff, hS_split, pow_add]; ring
        have h4 : 3 ^ (n + 1) * y + d * (2 ^ (e_last + 1) * wordC v + 3 ^ n) = 2 ^ wordSum u * a := by
          rwa [← hC_split]
        linarith
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ n) hmul
    have hsyr : syrStepD d y = backPreimageD d a v := syrStepD_eq_of_factor hd hy_odd hv_odd hstep_eq
    have hy_ge_half : a ≤ 2 * y := by
      have h32 : 3 ^ (n + 1) ≤ 2 ^ wordSum u := by
        have hlast := hu_nd.1 ⟨n, Nat.lt_succ_self n⟩
        have hpre : prefixSum u ⟨n, Nat.lt_succ_self n⟩ = wordSum u := by
          unfold prefixSum wordSum
          have : Finset.univ.filter (fun t : Fin (n + 1) => t ≤ ⟨n, Nat.lt_succ_self n⟩) = Finset.univ := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]; omega
          rw [this]
        rwa [hpre] at hlast
      have haffR : (3 : ℝ) ^ (n + 1) * (y : ℝ) + (d : ℝ) * (wordC u : ℝ) = (2 : ℝ) ^ wordSum u * (a : ℝ) := by
        exact_mod_cast haff
      have hC_le : (wordC u : ℝ) ≤ (B0_nd + 2) * (2 : ℝ) ^ wordSum u := by
        have hrbo := hu_nd.2; unfold wordRbo at hrbo
        have h1 := mul_le_mul_of_nonneg_right hrbo (show (0 : ℝ) ≤ (2 : ℝ) ^ wordSum u by positivity)
        have hc : (2 : ℝ)⁻¹ ^ wordSum u * (2 : ℝ) ^ wordSum u = 1 := by rw [← mul_pow]; norm_num
        linarith [show (wordC u : ℝ) * (2 : ℝ)⁻¹ ^ wordSum u * (2 : ℝ) ^ wordSum u = (wordC u : ℝ) by rw [mul_assoc, hc, mul_one]]
      have h32R : (3 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ wordSum u := by exact_mod_cast h32
      have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ wordSum u := by positivity
      have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (n + 1) := by positivity
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have h1 : (2 : ℝ) ^ wordSum u * ((a : ℝ) / 2) ≤ (3 : ℝ) ^ (n + 1) * (y : ℝ) := by nlinarith
      have h2 : (3 : ℝ) ^ (n + 1) * ((a : ℝ) / 2) ≤ (2 : ℝ) ^ wordSum u * ((a : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right h32R (by positivity)
      have hreal : (a : ℝ) ≤ 2 * (y : ℝ) := by nlinarith
      exact_mod_cast hreal
    have hy_ub : (y : ℝ) ≤ (a : ℝ) * (2 : ℝ) ^ wordSum u / (3 : ℝ) ^ (n + 1) := by
      have haffR : (3 : ℝ) ^ (n + 1) * (y : ℝ) + (d : ℝ) * (wordC u : ℝ) = (2 : ℝ) ^ wordSum u * (a : ℝ) := by
        exact_mod_cast haff
      rw [le_div_iff₀ (by positivity)]
      have hnn : (0 : ℝ) ≤ (d : ℝ) * (wordC u : ℝ) := by positivity
      linarith
    have hy_inv : (3 : ℝ) ^ (n + 1) * Syracuse3Adic.wordWeight u / (a : ℝ) ≤ (1 : ℝ) / (y : ℝ) := by
      have hy_pos : (0 : ℝ) < (y : ℝ) := by have := Nat.odd_iff.mp hy_odd; exact_mod_cast (show 0 < y by omega)
      have ha_pos : (0 : ℝ) < (a : ℝ) := by have := Nat.odd_iff.mp ha; exact_mod_cast (show 0 < a by omega)
      unfold Syracuse3Adic.wordWeight
      rw [div_le_div_iff₀ ha_pos hy_pos, one_mul]
      have h1 := mul_le_mul_of_nonneg_left hy_ub (show 0 ≤ (3 : ℝ) ^ (n + 1) * (2 : ℝ)⁻¹ ^ wordSum u by positivity)
      have h2c : (2 : ℝ)⁻¹ ^ wordSum u * (2 : ℝ) ^ wordSum u = 1 := by rw [← mul_pow]; norm_num
      have h3ne : (3 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      have hrhs : (3 : ℝ) ^ (n + 1) * (2 : ℝ)⁻¹ ^ wordSum u * ((a : ℝ) * (2 : ℝ) ^ wordSum u / (3 : ℝ) ^ (n + 1)) = (a : ℝ) := by
        calc _ = ((3 : ℝ) ^ (n + 1) / (3 : ℝ) ^ (n + 1)) * ((2 : ℝ)⁻¹ ^ wordSum u * (2 : ℝ) ^ wordSum u) * (a : ℝ) := by ring
          _ = (a : ℝ) := by rw [div_self h3ne, h2c, one_mul, one_mul]
      linarith
    refine ⟨hy_odd, by rw [syrIterD, hsyr]; exact hv_iter, haff, fun r hr => ?_, hy_ub, hy_inv⟩
    cases r with
    | zero => simpa [syrIterD] using hy_ge_half
    | succ r' => rw [syrIterD, hsyr]; exact hv_nd_ge r' (by omega)

private lemma backPreimageD_injective {d a : ℕ} (hd : Odd d) (hd3 : ¬ 3 ∣ d) (ha : Odd a)
    (ha_big : 2 * (d : ℝ) * (B0_nd + 2) ≤ (a : ℝ)) {n : ℕ}
    {u v : Fin n → ℕ} (hu_nd : IsNonDippingGood u) (hv_nd : IsNonDippingGood v)
    (hu_Y : wordY n u = (a : ZMod (3 ^ n)) * (d : ZMod (3 ^ n))⁻¹)
    (hv_Y : wordY n v = (a : ZMod (3 ^ n)) * (d : ZMod (3 ^ n))⁻¹)
    (heq : backPreimageD d a u = backPreimageD d a v) : u = v := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    have hsu := backPreimageD_spec hd hd3 ha ha_big u hu_nd hu_Y
    have hsv := backPreimageD_spec hd hd3 ha ha_big v hv_nd hv_Y
    set u' := prefixWord n (Nat.le_succ n) u
    set v' := prefixWord n (Nat.le_succ n) v
    have hproj_u : wordY n u' = (a : ZMod (3 ^ n)) * (d : ZMod (3 ^ n))⁻¹ := by
      have hp := proj3_wordY_prefix (Nat.le_succ n) u
      rw [hu_Y, map_mul, map_natCast] at hp
      have hd_unit_n : IsUnit (d : ZMod (3 ^ n)) :=
        (ZMod.isUnit_iff_coprime d (3 ^ n)).mpr ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hd3 |>.symm.pow_right n)
      have hd_unit_n1 : IsUnit (d : ZMod (3 ^ (n + 1))) :=
        (ZMod.isUnit_iff_coprime d (3 ^ (n + 1))).mpr ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hd3 |>.symm.pow_right (n + 1))
      have h1 : (d : ZMod (3 ^ n)) * proj3 (Nat.le_succ n) ((d : ZMod (3 ^ (n + 1)))⁻¹) = 1 := by
        rw [← map_natCast (proj3 (Nat.le_succ n)) d, ← map_mul, ZMod.mul_inv_of_unit (d : ZMod (3 ^ (n + 1))) hd_unit_n1, map_one]
      have h2 := congrArg (fun z => (d : ZMod (3 ^ n))⁻¹ * z) h1
      rw [← mul_assoc, mul_comm (d : ZMod (3 ^ n))⁻¹, ZMod.mul_inv_of_unit (d : ZMod (3 ^ n)) hd_unit_n, one_mul, mul_one] at h2
      rw [h2] at hp; exact hp.symm
    have hproj_v : wordY n v' = (a : ZMod (3 ^ n)) * (d : ZMod (3 ^ n))⁻¹ := by
      have hp := proj3_wordY_prefix (Nat.le_succ n) v
      rw [hv_Y, map_mul, map_natCast] at hp
      have hd_unit_n : IsUnit (d : ZMod (3 ^ n)) :=
        (ZMod.isUnit_iff_coprime d (3 ^ n)).mpr ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hd3 |>.symm.pow_right n)
      have hd_unit_n1 : IsUnit (d : ZMod (3 ^ (n + 1))) :=
        (ZMod.isUnit_iff_coprime d (3 ^ (n + 1))).mpr ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hd3 |>.symm.pow_right (n + 1))
      have h1 : (d : ZMod (3 ^ n)) * proj3 (Nat.le_succ n) ((d : ZMod (3 ^ (n + 1)))⁻¹) = 1 := by
        rw [← map_natCast (proj3 (Nat.le_succ n)) d, ← map_mul, ZMod.mul_inv_of_unit (d : ZMod (3 ^ (n + 1))) hd_unit_n1, map_one]
      have h2 := congrArg (fun z => (d : ZMod (3 ^ n))⁻¹ * z) h1
      rw [← mul_assoc, mul_comm (d : ZMod (3 ^ n))⁻¹, ZMod.mul_inv_of_unit (d : ZMod (3 ^ n)) hd_unit_n, one_mul, mul_one] at h2
      rw [h2] at hp; exact hp.symm
    have hfac_last : ∀ (w : Fin (n + 1) → ℕ), IsNonDippingGood w →
        wordY (n + 1) w = (a : ZMod (3 ^ (n + 1))) * (d : ZMod (3 ^ (n + 1)))⁻¹ →
        3 * backPreimageD d a w + d = 2 ^ (w ⟨n, Nat.lt_succ_self n⟩ + 1) * backPreimageD d a (prefixWord n (Nat.le_succ n) w) := by
      intro w hw_nd hw_Y
      have hsw := backPreimageD_spec hd hd3 ha ha_big w hw_nd hw_Y
      set w' := prefixWord n (Nat.le_succ n) w
      have hw'_Y : wordY n w' = (a : ZMod (3 ^ n)) * (d : ZMod (3 ^ n))⁻¹ := by
        have hp := proj3_wordY_prefix (Nat.le_succ n) w
        rw [hw_Y, map_mul, map_natCast] at hp
        have hd_unit_n : IsUnit (d : ZMod (3 ^ n)) :=
          (ZMod.isUnit_iff_coprime d (3 ^ n)).mpr ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hd3 |>.symm.pow_right n)
        have hd_unit_n1 : IsUnit (d : ZMod (3 ^ (n + 1))) :=
          (ZMod.isUnit_iff_coprime d (3 ^ (n + 1))).mpr ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hd3 |>.symm.pow_right (n + 1))
        have h1 : (d : ZMod (3 ^ n)) * proj3 (Nat.le_succ n) ((d : ZMod (3 ^ (n + 1)))⁻¹) = 1 := by
          rw [← map_natCast (proj3 (Nat.le_succ n)) d, ← map_mul, ZMod.mul_inv_of_unit (d : ZMod (3 ^ (n + 1))) hd_unit_n1, map_one]
        have h2 := congrArg (fun z => (d : ZMod (3 ^ n))⁻¹ * z) h1
        rw [← mul_assoc, mul_comm (d : ZMod (3 ^ n))⁻¹, ZMod.mul_inv_of_unit (d : ZMod (3 ^ n)) hd_unit_n, one_mul, mul_one] at h2
        rw [h2] at hp; exact hp.symm
      have hsw' := backPreimageD_spec hd hd3 ha ha_big w' (isNonDippingGood_prefixWord (Nat.le_succ n) hw_nd) hw'_Y
      have hS : wordSum w = wordSum w' + (w ⟨n, Nat.lt_succ_self n⟩ + 1) := by
        unfold wordSum; rw [Fin.sum_univ_castSucc]; rfl
      have hC : wordC w = 2 ^ (w ⟨n, Nat.lt_succ_self n⟩ + 1) * wordC w' + 3 ^ n := by
        have hsnoc : Fin.snoc (α := fun _ => ℕ) w' (w ⟨n, Nat.lt_succ_self n⟩) = w := by
          ext i; by_cases hi : i.val < n
          · rw [show i = Fin.castSucc ⟨i.val, hi⟩ by ext; rfl, Fin.snoc_castSucc]; rfl
          · rw [show i = Fin.last n by ext; rw [Fin.val_last]; omega, Fin.snoc_last]; rfl
        conv_lhs => rw [← hsnoc]
        exact wordC_snoc_w289 n w' (w ⟨n, Nat.lt_succ_self n⟩)
      have hmul : 3 ^ n * (3 * backPreimageD d a w + d) =
          3 ^ n * (2 ^ (w ⟨n, Nat.lt_succ_self n⟩ + 1) * backPreimageD d a w') := by
        have h1 : 3 ^ n * (3 * backPreimageD d a w + d) = 3 ^ (n + 1) * backPreimageD d a w + d * 3 ^ n := by
          rw [pow_succ']; ring
        have h2 : 3 ^ (n + 1) * backPreimageD d a w + d * (2 ^ (w ⟨n, Nat.lt_succ_self n⟩ + 1) * wordC w' + 3 ^ n) =
            2 ^ wordSum w * a := by rw [← hC]; exact hsw.2.2.1
        have h3 : 2 ^ (w ⟨n, Nat.lt_succ_self n⟩ + 1) * (3 ^ n * backPreimageD d a w' + d * wordC w') =
            2 ^ wordSum w * a := by rw [hsw'.2.2.1, hS, pow_add]; ring
        linarith
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ n) hmul
    have hfu := hfac_last u hu_nd hu_Y
    have hfv := hfac_last v hv_nd hv_Y
    rw [heq] at hfu
    have hmatch : 2 ^ (u ⟨n, Nat.lt_succ_self n⟩ + 1) * backPreimageD d a u' =
        2 ^ (v ⟨n, Nat.lt_succ_self n⟩ + 1) * backPreimageD d a v' := hfu.symm.trans hfv
    have hu'_odd := (backPreimageD_spec hd hd3 ha ha_big u' (isNonDippingGood_prefixWord (Nat.le_succ n) hu_nd) hproj_u).1
    have hv'_odd := (backPreimageD_spec hd hd3 ha ha_big v' (isNonDippingGood_prefixWord (Nat.le_succ n) hv_nd) hproj_v).1
    have hle_exp : ∀ p q x y : ℕ, Odd x → Odd y → 2 ^ p * x = 2 ^ q * y → p ≤ q → p = q := by
      intro p q x y hx _ h hpq; by_contra hne
      have hpow : 2 ^ p * (2 ^ (q - p) * y) = 2 ^ p * x := by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hpq, h]
      have hc := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ p) hpow
      have h2x : 2 ∣ x := hc ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) y
      have := Nat.odd_iff.mp hx; omega
    have hlast_eq : u ⟨n, Nat.lt_succ_self n⟩ = v ⟨n, Nat.lt_succ_self n⟩ := by
      have hexp : u ⟨n, Nat.lt_succ_self n⟩ + 1 = v ⟨n, Nat.lt_succ_self n⟩ + 1 := by
        rcases le_total (u ⟨n, Nat.lt_succ_self n⟩ + 1) (v ⟨n, Nat.lt_succ_self n⟩ + 1) with h1 | h2
        · exact hle_exp _ _ _ _ hu'_odd hv'_odd hmatch h1
        · exact (hle_exp _ _ _ _ hv'_odd hu'_odd hmatch.symm h2).symm
      omega
    rw [hlast_eq] at hmatch
    have hpre_eq : backPreimageD d a u' = backPreimageD d a v' :=
      Nat.eq_of_mul_eq_mul_left (by positivity) hmatch
    have huv' : u' = v' := ih (isNonDippingGood_prefixWord (Nat.le_succ n) hu_nd)
      (isNonDippingGood_prefixWord (Nat.le_succ n) hv_nd) hproj_u hproj_v hpre_eq
    ext i
    by_cases hi : i.val < n
    · exact congrFun huv' ⟨i.val, hi⟩
    · have hi_eq : i = ⟨n, Nat.lt_succ_self n⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [hi_eq, hlast_eq]

/-- **Pillar 2, Theorem 6 (`theorem_convergent_denominator_3x_plus_dn_control_barrier`):**
Infinite upper-convergent `3x + d_n` control barrier: there exists a universal absolute constant
`c_nd_star > 0` such that for EVERY `K₀ : ℕ`, there exist `S, K, d, x₀ : ℕ` with `K₀ ≤ K`,
`3^K < 2^S`, `1 ≤ d`, `Odd d`, `¬ 3 ∣ d`, `1 ≤ x₀`, `Odd x₀`, `Nat.Coprime x₀ d`, such that:
1. `x₀` generates an exact primitive `3x + d` 1-circuit `iterD d (S + K) x₀ = x₀` with minimum
   `∀ t, x₀ ≤ iterD d t x₀` and normalized height `(K : ℝ) / 2 ≤ (x₀ : ℝ) / (d : ℝ)` (`→ ∞`);
2. The `3x + d` Tao exceptional set at threshold `M_n' = x₀` obeys the unconditional linear floor
   `∀ N, ∃ X ≥ N, (c_nd_star / (2 * x₀)) * X ≤ taoExcCountD d X x₀`,
   sealing any offset-blind proof of `Φ(M) = o(1/M)`! -/
theorem theorem_convergent_denominator_3x_plus_dn_control_barrier :
    ∃ c_nd_star : ℝ, 0 < c_nd_star ∧
      ∀ K₀ : ℕ, ∃ S K d x₀ : ℕ,
        K₀ ≤ K ∧ 3 ^ K < 2 ^ S ∧ 1 ≤ d ∧ Odd d ∧ ¬ 3 ∣ d ∧
        1 ≤ x₀ ∧ Odd x₀ ∧ Nat.Coprime x₀ d ∧
        iterD d (S + K) x₀ = x₀ ∧
        (∀ t : ℕ, x₀ ≤ iterD d t x₀) ∧
        ((K : ℝ) / 2) ≤ (x₀ : ℝ) / (d : ℝ) ∧
        (∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
          (c_nd_star / (2 * (x₀ : ℝ))) * (X : ℝ) ≤ (taoExcCountD d X x₀ : ℝ)) := by
  obtain ⟨β_nd, hβ_pos, hβ_floor⟩ := theorem_spitzer_nondipping_floor theorem_unconditional_taoProp114
  have hlog64_pos : 0 < Real.log (64 / 3 : ℝ) := Real.log_pos (by norm_num)
  set c_nd : ℝ := β_nd / (4 * Real.log (64 / 3 : ℝ))
  set c_nd_star : ℝ := c_nd / 129
  refine ⟨c_nd_star, by dsimp only [c_nd_star, c_nd]; positivity, fun K₀ => ?_⟩
  set K_req : ℕ := max K₀ (Nat.ceil (4 * (B0_nd + 2)) + 4)
  obtain ⟨S, K, hK_ge, h3K_lt_2S, hratio⟩ := exists_upper_convergent_log2_3 K_req
  have hK₀ : K₀ ≤ K := le_trans (le_max_left K₀ _) (le_trans (le_max_left K_req 4) hK_ge)
  have hK4 : 4 ≤ K := le_trans (le_max_right K_req 4) hK_ge
  have hK_big : 4 * (B0_nd + 2) ≤ (K : ℝ) := by
    have h1 : Nat.ceil (4 * (B0_nd + 2)) ≤ K :=
      le_trans (by omega : Nat.ceil (4 * (B0_nd + 2)) ≤ Nat.ceil (4 * (B0_nd + 2)) + 4)
        (le_trans (le_max_right K₀ _) (le_trans (le_max_left K_req 4) hK_ge))
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hK_lt_S : K < S := by
    by_contra hle; push Not at hle
    have h1 : 2 ^ S ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hle
    have h2 : 2 ^ K < 3 ^ K := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  set A : ℕ := 2 ^ S - 3 ^ K
  set B : ℕ := 2 ^ (S - K) - 1
  set g : ℕ := Nat.gcd A B
  set d : ℕ := A / g
  set t : ℕ := B / g
  have hA_pos : 1 ≤ A := by dsimp only [A]; omega
  have hB_pos : 1 ≤ B := by
    have : 2 ≤ 2 ^ (S - K) := (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    dsimp only [B]; omega
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left B hA_pos
  have hdg : d * g = A := Nat.div_mul_cancel (Nat.gcd_dvd_left A B)
  have htg : t * g = B := Nat.div_mul_cancel (Nat.gcd_dvd_right A B)
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hdg; omega
  have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at htg; omega
  have hA_odd : Odd A := by
    rw [Nat.odd_iff]
    have h2S : 2 ∣ 2 ^ S := dvd_pow_self 2 (by omega)
    have h3K : 3 ^ K % 2 = 1 := Nat.odd_iff.mp (Odd.pow ⟨1, rfl⟩)
    dsimp only [A]; omega
  have hA_ndvd3 : ¬ 3 ∣ A := by
    intro h3A
    have h3K : 3 ∣ 3 ^ K := dvd_pow_self 3 (by omega)
    have h3_2S : 3 ∣ 2 ^ S := by
      have : 2 ^ S = A + 3 ^ K := by dsimp only [A]; omega
      rw [this]; exact dvd_add h3A h3K
    have hcop : Nat.Coprime 3 (2 ^ S) := (by decide : Nat.Coprime 3 2).pow_right S
    exact absurd (Nat.dvd_gcd dvd_rfl h3_2S) (by rw [hcop.gcd_eq_one]; decide)
  have hd_odd : Odd d := by
    rw [Nat.odd_iff]; have := Nat.odd_iff.mp hA_odd
    by_contra hne; have : 2 ∣ d := by omega
    have : 2 ∣ A := hdg ▸ dvd_mul_of_dvd_left this g; omega
  have hd_ndvd3 : ¬ 3 ∣ d := fun h3d => hA_ndvd3 (hdg ▸ dvd_mul_of_dvd_left h3d g)
  have hcop_dt : Nat.Coprime d t := Nat.coprime_div_gcd_div_gcd hg_pos
  have hdt_rel : (2 ^ S - 3 ^ K) * t = (2 ^ (S - K) - 1) * d := by
    have h1 : d * g * t = t * g * d := by ring
    rwa [hdg, htg] at h1
  have h3Kt : 3 ^ K * t + (2 ^ (S - K) - 1) * d = 2 ^ S * t := by
    have : (2 ^ S - 3 ^ K) * t + 3 ^ K * t = 2 ^ S * t := by
      rw [← add_mul, Nat.sub_add_cancel h3K_lt_2S.le]
    linarith
  have hd_lt_2Kt : d < 2 ^ K * t := by
    have h1 : 2 ^ K * (2 ^ (S - K) - 1) = 2 ^ S - 2 ^ K := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hK_lt_S.le]
    have h2 : 2 ^ S - 3 ^ K < 2 ^ S - 2 ^ K := by
      have : 2 ^ K < 3 ^ K := Nat.pow_lt_pow_left (by decide) (by omega)
      omega
    have h3 : d * g < 2 ^ K * (t * g) := by rw [hdg, htg]; dsimp only [A, B]; omega
    have h4 : d * g < (2 ^ K * t) * g := by linarith
    exact Nat.lt_of_mul_lt_mul_right h4
  set x₀ : ℕ := 2 ^ K * t - d
  have hx₀_pos : 1 ≤ x₀ := by dsimp only [x₀]; omega
  have hx₀_odd : Odd x₀ :=
    odd_sub_of_even_odd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) t) hd_odd hd_lt_2Kt
  have hcop_x₀d : Nat.Coprime x₀ d := by
    have hcop2 : Nat.Coprime (2 ^ K) d :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun h2 => by have := Nat.odd_iff.mp hd_odd; omega) |>.pow_left K
    have hcop2t : Nat.Coprime (2 ^ K * t) d := hcop2.mul_left hcop_dt.symm
    have hsum : x₀ + d = 2 ^ K * t := Nat.sub_add_cancel hd_lt_2Kt.le
    rw [Nat.coprime_iff_gcd_eq_one] at hcop2t ⊢
    rw [← Nat.gcd_add_self_left, hsum]; exact hcop2t
  -- Exact `3x + d` 1-circuit trajectory!
  have hclimb : ∀ j : ℕ, j ≤ K →
      iterD d (2 * j) x₀ = 2 ^ (K - j) * 3 ^ j * t - d ∧
      d < 2 ^ (K - j) * 3 ^ j * t ∧
      (∀ s : ℕ, s ≤ 2 * j → x₀ ≤ iterD d s x₀) := by
    intro j hj; induction j with
    | zero =>
      refine ⟨by simp [iterD, x₀], by simpa using hd_lt_2Kt, fun s hs => by rw [show s = 0 by omega]; simp [iterD]⟩
    | succ j ih =>
      obtain ⟨heq, hlt, hge⟩ := ih (by omega)
      set y := 2 ^ (K - j) * 3 ^ j * t - d
      have hpow_j : 2 ^ (K - j) = 2 * 2 ^ (K - (j + 1)) := by
        conv_lhs => rw [show K - j = (K - (j + 1)) + 1 by omega, pow_succ']
      have hy_odd : y % 2 = 1 :=
        Nat.odd_iff.mp (odd_sub_of_even_odd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hpow_j ▸ dvd_mul_right 2 _) _) _) hd_odd hlt)
      have hy_ge_x0 : x₀ ≤ y := by
        have h23 : 2 ^ K ≤ 2 ^ (K - j) * 3 ^ j := by
          have : 2 ^ K = 2 ^ (K - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [this]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j)
        dsimp only [x₀, y]; have := Nat.mul_le_mul_right t h23; omega
      have hstep1 : stepD d y = 2 * (2 ^ (K - (j + 1)) * 3 ^ (j + 1) * t - d) := by
        unfold stepD; rw [ite_eq_right (by omega)]
        dsimp only [y]
        have h1 : 3 * (2 ^ (K - j) * 3 ^ j * t - d) + d = 3 * (2 ^ (K - j) * 3 ^ j * t) - 2 * d := by omega
        have h2 : 3 * (2 ^ (K - j) * 3 ^ j * t) = 2 * (2 ^ (K - (j + 1)) * 3 ^ (j + 1) * t) := by
          rw [hpow_j, pow_succ']; ring
        omega
      have hle_j : 2 ^ (K - j) * 3 ^ j ≤ 2 ^ (K - (j + 1)) * 3 ^ (j + 1) := by
        rw [hpow_j, pow_succ']
        have hmul23 : 2 * 2 ^ (K - (j + 1)) * 3 ^ j ≤ 3 * 2 ^ (K - (j + 1)) * 3 ^ j := by
          have hnn : 0 ≤ 2 ^ (K - (j + 1)) * 3 ^ j := Nat.zero_le _
          nlinarith
        linarith [show 3 * 2 ^ (K - (j + 1)) * 3 ^ j = 2 ^ (K - (j + 1)) * (3 * 3 ^ j) by ring]
      have hlt_next : d < 2 ^ (K - (j + 1)) * 3 ^ (j + 1) * t := by
        have := Nat.mul_le_mul_right t hle_j; omega
      have hnext_ge : x₀ ≤ 2 ^ (K - (j + 1)) * 3 ^ (j + 1) * t - d := by
        have := Nat.mul_le_mul_right t hle_j; dsimp only [y] at hy_ge_x0; omega
      have hstep2 : stepD d (stepD d y) = 2 ^ (K - (j + 1)) * 3 ^ (j + 1) * t - d := by
        rw [hstep1]; unfold stepD; simp [Nat.mul_mod_right]
      have hiter_next : iterD d (2 * (j + 1)) x₀ = 2 ^ (K - (j + 1)) * 3 ^ (j + 1) * t - d := by
        rw [show 2 * (j + 1) = 2 * j + 2 by ring, iterD_add, heq, iterD, iterD, iterD, hstep2]
      refine ⟨hiter_next, hlt_next, fun s hs => ?_⟩
      by_cases hs2j : s ≤ 2 * j
      · exact hge s hs2j
      · by_cases hs1 : s = 2 * j + 1
        · rw [hs1, iterD_add, heq, iterD, iterD, hstep1]; omega
        · have hs2 : s = 2 * (j + 1) := by omega
          rw [hs2, hiter_next]; exact hnext_ge
  obtain ⟨hpeak_eq, _, hclimb_ge⟩ := hclimb K le_rfl
  simp only [Nat.sub_self, pow_zero, one_mul] at hpeak_eq
  have hpeak_pow : 3 ^ K * t - d = 2 ^ (S - K) * x₀ := by
    have hmul : 2 ^ (S - K) * x₀ = 2 ^ S * t - 2 ^ (S - K) * d := by
      dsimp only [x₀]
      rw [Nat.mul_sub_left_distrib, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hK_lt_S.le]
    have h3Kt' : 3 ^ K * t + 2 ^ (S - K) * d = 2 ^ S * t + d := by
      have h1 : (2 ^ (S - K) - 1) * d + d = 2 ^ (S - K) * d := by
        have h2p : 1 ≤ 2 ^ (S - K) := Nat.one_le_pow _ 2 (by decide)
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left d h2p)]
      linarith
    omega
  have hcyc : iterD d (S + K) x₀ = x₀ := by
    rw [show S + K = 2 * K + (S - K) by omega, iterD_add, hpeak_eq, hpeak_pow, iterD_two_pow_mul]
  have hstay_x₀ : ∀ n : ℕ, x₀ ≤ iterD d n x₀ := by
    have hper : ∀ m : ℕ, iterD d m x₀ = iterD d (m % (S + K)) x₀ := by
      intro m; induction m using Nat.strong_induction_on with
      | ind m ihm =>
        by_cases hlt : m < S + K
        · rw [Nat.mod_eq_of_lt hlt]
        · have hmod_step : (m - (S + K)) % (S + K) = m % (S + K) := by
            conv_rhs => rw [show m = (m - (S + K)) + (S + K) by omega]
            rw [Nat.add_mod_right]
          conv_lhs => rw [show m = (S + K) + (m - (S + K)) by omega]
          rw [iterD_add, hcyc, ihm (m - (S + K)) (by omega), hmod_step]
    intro n; rw [hper n]
    set r := n % (S + K)
    have hr : r < S + K := Nat.mod_lt n (by omega)
    by_cases hr2K : r ≤ 2 * K
    · exact hclimb_ge r hr2K
    · have hsp : r = 2 * K + (r - 2 * K) := by omega
      have hle : r - 2 * K ≤ S - K := by omega
      rw [hsp, iterD_add, hpeak_eq, hpeak_pow,
        show 2 ^ (S - K) * x₀ = 2 ^ (r - 2 * K) * (2 ^ ((S - K) - (r - 2 * K)) * x₀) by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle], iterD_two_pow_mul]
      exact Nat.le_mul_of_pos_left x₀ (by positivity)
  have hx₀_ratio : (K : ℝ) / 2 ≤ (x₀ : ℝ) / (d : ℝ) := by
    have h1 : (2 ^ S - 3 ^ K : ℕ) * x₀ = (3 ^ K - 2 ^ K : ℕ) * d := by
      have h23 : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by decide) K
      have hx0_mul : (2 ^ S - 3 ^ K) * x₀ = 2 ^ K * ((2 ^ S - 3 ^ K) * t) - (2 ^ S - 3 ^ K) * d := by
        dsimp only [x₀]; rw [Nat.mul_sub_left_distrib]; ring_nf
      rw [hx0_mul, hdt_rel]
      have h2K_mul : 2 ^ K * ((2 ^ (S - K) - 1) * d) = (2 ^ S - 2 ^ K) * d := by
        rw [← mul_assoc, Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hK_lt_S.le]
      rw [h2K_mul]
      have hsub : (2 ^ S - 2 ^ K) * d - (2 ^ S - 3 ^ K) * d = (3 ^ K - 2 ^ K) * d := by
        rw [← Nat.sub_mul]; congr 1; omega
      exact hsub
    have h1R : ((2 ^ S - 3 ^ K : ℕ) : ℝ) * (x₀ : ℝ) = ((3 ^ K - 2 ^ K : ℕ) : ℝ) * (d : ℝ) := by
      exact_mod_cast h1
    have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hden_posR : (0 : ℝ) < ((2 ^ S - 3 ^ K : ℕ) : ℝ) := by exact_mod_cast hA_pos
    have heq_ratio : (x₀ : ℝ) / (d : ℝ) = ((3 ^ K - 2 ^ K : ℕ) : ℝ) / ((2 ^ S - 3 ^ K : ℕ) : ℝ) := by
      rw [div_eq_div_iff hd_posR.ne' hden_posR.ne']; linarith
    rw [heq_ratio]; exact hratio
  -- Show `¬ 3 ∣ x₀` (from `3 * y_{K-1} + d = 2 * (3^K * t - d) = 2^(S - K + 1) * x₀`):
  have hx₀_ndvd3 : ¬ 3 ∣ x₀ := by
    intro h3x
    have h3_peak : 3 ∣ 3 ^ K * t - d := hpeak_pow ▸ dvd_mul_of_dvd_right h3x _
    have h3_3Kt : 3 ∣ 3 ^ K * t := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) t
    have hlt_d : d < 3 ^ K * t := by
      have : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by decide) K
      have := Nat.mul_le_mul_right t this; omega
    have h3d : 3 ∣ d := by
      have : 3 ^ K * t = (3 ^ K * t - d) + d := (Nat.sub_add_cancel hlt_d.le).symm
      exact (Nat.dvd_add_right h3_peak).mp (this ▸ h3_3Kt)
    exact hd_ndvd3 h3d
  -- Show `x₀` is `syrStepD`-cyclic (period `K`) and pick a non-cyclic odd witness `a' ∈ [2*x₀, 43*x₀]` with `¬ 3 ∣ a'`!
  have hsyr_cyc : syrIterD d K x₀ = x₀ := by
    have hstep_j : ∀ j : ℕ, j < K →
        syrStepD d (2 ^ (K - j) * 3 ^ j * t - d) =
          if j + 1 = K then x₀ else 2 ^ (K - (j + 1)) * 3 ^ (j + 1) * t - d := by
      intro j hj
      have hpow_j : 2 ^ (K - j) = 2 * 2 ^ (K - (j + 1)) := by
        conv_lhs => rw [show K - j = (K - (j + 1)) + 1 by omega, pow_succ']
      set y := 2 ^ (K - j) * 3 ^ j * t - d
      have hlt_j : d < 2 ^ (K - j) * 3 ^ j * t := (hclimb j (by omega)).2.1
      have hy_odd : Odd y :=
        odd_sub_of_even_odd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hpow_j ▸ dvd_mul_right 2 _) _) _) hd_odd hlt_j
      have h3yd : 3 * y + d = 2 * (2 ^ (K - (j + 1)) * 3 ^ (j + 1) * t - d) := by
        have h1 : 3 * (2 ^ (K - j) * 3 ^ j * t - d) + d = 3 * (2 ^ (K - j) * 3 ^ j * t) - 2 * d := by omega
        have h2 : 3 * (2 ^ (K - j) * 3 ^ j * t) = 2 * (2 ^ (K - (j + 1)) * 3 ^ (j + 1) * t) := by
          rw [hpow_j, pow_succ']; ring
        have hlt_n := (hclimb (j + 1) (by omega)).2.1
        dsimp only [y]; omega
      split_ifs with hlast
      · rw [hlast, Nat.sub_self, pow_zero, one_mul, hpeak_pow] at h3yd
        rw [show 2 * (2 ^ (S - K) * x₀) = 2 ^ (S - K + 1) * x₀ by rw [pow_succ']; ring] at h3yd
        exact syrStepD_eq_of_factor hd_odd hy_odd hx₀_odd h3yd
      · have hlt_n := (hclimb (j + 1) (by omega)).2.1
        have hnext_odd : Odd (2 ^ (K - (j + 1)) * 3 ^ (j + 1) * t - d) :=
          odd_sub_of_even_odd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _) _) hd_odd hlt_n
        exact syrStepD_eq_of_factor hd_odd hy_odd hnext_odd (by rw [pow_one]; exact h3yd)
    have hiter_j : ∀ j : ℕ, j ≤ K →
        syrIterD d j x₀ = if j = K then x₀ else 2 ^ (K - j) * 3 ^ j * t - d := by
      intro j hj; induction j with
      | zero => simp [syrIterD, show (0 : ℕ) ≠ K by omega, x₀]
      | succ j ih =>
        have hadd : ∀ m n x, syrIterD d (m + n) x = syrIterD d n (syrIterD d m x) := by
          intro m n x; induction m generalizing x with
          | zero => simp [syrIterD]
          | succ m ihm => rw [Nat.succ_add]; exact ihm (syrStepD d x)
        rw [show j + 1 = j + 1 by rfl, hadd j 1 x₀, ih (by omega), ite_eq_right (by omega)]
        simp only [syrIterD]
        exact hstep_j j (by omega)
    simpa using hiter_j K le_rfl
  -- Pick non-cyclic odd `a'` with `¬ 3 ∣ a'`, `2 * x₀ ≤ a' ≤ 43 * x₀`, `∀ t, x₀ ≤ iterD d t a'`:
  have hnoncyc_a' : ∃ a' : ℕ, Odd a' ∧ ¬ 3 ∣ a' ∧ (∀ p : ℕ, 1 ≤ p → syrIterD d p a' ≠ a') ∧
      2 * x₀ ≤ a' ∧ a' ≤ 43 * x₀ ∧ (∀ t : ℕ, x₀ ≤ iterD d t a') := by
    have hmul_fix : ∀ x p k : ℕ, syrIterD d p x = x → syrIterD d (k * p) x = x := by
      intro x p k h; induction k with
      | zero => simp [syrIterD]
      | succ k ih =>
        have hadd : ∀ m n z, syrIterD d (m + n) z = syrIterD d n (syrIterD d m z) := by
          intro m n z; induction m generalizing z with
          | zero => simp [syrIterD]
          | succ m ihm => rw [Nat.succ_add]; exact ihm (syrStepD d z)
        rw [Nat.succ_mul, hadd, ih, h]
    have hmod_cases : (x₀ % 3 = d % 3) ∨ (x₀ + d) % 3 = 0 := by omega
    rcases hmod_cases with hsame | hsum0
    · -- `x₀ ≡ d (mod 3)`: sibling `a' = 4 * x₀ + d`!
      set a' := 4 * x₀ + d
      have ha'_odd : Odd a' := by rw [Nat.odd_iff]; have := Nat.odd_iff.mp hd_odd; dsimp only [a']; omega
      have ha'_3 : ¬ 3 ∣ a' := by dsimp only [a']; omega
      have hsib : syrStepD d a' = syrStepD d x₀ := by
        obtain ⟨hfac, hodd, _⟩ := syrStepD_factor hd_odd hx₀_odd
        exact syrStepD_eq_of_factor hd_odd ha'_odd hodd (by
          calc 3 * a' + d = 4 * (3 * x₀ + d) := by dsimp only [a']; ring
            _ = 4 * (2 ^ ((3 * x₀ + d).factorization 2) * syrStepD d x₀) := by conv_lhs => rw [← hfac]
            _ = 2 ^ ((3 * x₀ + d).factorization 2 + 2) * syrStepD d x₀ := by rw [pow_add]; ring)
      have ha'_nc : ∀ p : ℕ, 1 ≤ p → syrIterD d p a' ≠ a' := by
        intro p hp hpa
        have h1 : syrIterD d (p * K) a' = a' := by rw [mul_comm]; exact hmul_fix a' p K hpa
        have h2 : syrIterD d (p * K) a' = x₀ := by
          obtain ⟨m, hm⟩ : ∃ m, p * K = m + 1 := ⟨p * K - 1, by have := Nat.mul_pos hp (by omega : 0 < K); omega⟩
          calc syrIterD d (p * K) a' = syrIterD d m (syrStepD d a') := by rw [hm, syrIterD]
            _ = syrIterD d m (syrStepD d x₀) := by rw [hsib]
            _ = syrIterD d (p * K) x₀ := by rw [hm, syrIterD]
            _ = x₀ := hmul_fix x₀ K p hsyr_cyc
        have hcontra : a' = x₀ := h1.symm.trans h2
        dsimp only [a'] at hcontra; omega
      have hiter3 : iterD d 3 a' = stepD d x₀ := by
        have h1 : stepD d a' = 4 * (3 * x₀ + d) := by
          unfold stepD; rw [ite_eq_right (by have := Nat.odd_iff.mp ha'_odd; omega)]; dsimp only [a']; ring
        have h2 : stepD d (4 * (3 * x₀ + d)) = 2 * (3 * x₀ + d) := by
          unfold stepD; simp [show 4 * (3 * x₀ + d) % 2 = 0 by omega]; omega
        have h3 : stepD d (2 * (3 * x₀ + d)) = 3 * x₀ + d := by
          unfold stepD; simp [Nat.mul_mod_right]
        rw [iterD, h1, iterD, h2, iterD, h3, iterD]; unfold stepD
        rw [ite_eq_right (by have := Nat.odd_iff.mp hx₀_odd; omega)]
      have hstay' : ∀ s : ℕ, x₀ ≤ iterD d s a' := by
        intro s; match s with
        | 0 => simp [iterD, a']; omega
        | 1 => rw [iterD, iterD]; unfold stepD; rw [ite_eq_right (by have := Nat.odd_iff.mp ha'_odd; omega)]; dsimp only [a']; omega
        | 2 =>
          rw [iterD, iterD, iterD]
          have h1 : stepD d a' = 4 * (3 * x₀ + d) := by
            unfold stepD; rw [ite_eq_right (by have := Nat.odd_iff.mp ha'_odd; omega)]; dsimp only [a']; ring
          rw [h1]; unfold stepD; simp [show 4 * (3 * x₀ + d) % 2 = 0 by omega]; omega
        | s + 3 =>
          rw [show s + 3 = 3 + s by omega, iterD_add, hiter3]
          have := hstay_x₀ (s + 1)
          rwa [show s + 1 = 1 + s by omega, iterD_add, iterD, iterD] at this
      have hd_le_x0 : d ≤ x₀ := by
        have hK4R : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK4
        have h1 : (2 : ℝ) * (d : ℝ) ≤ (x₀ : ℝ) := by
          have : (2 : ℝ) ≤ (K : ℝ) / 2 := by linarith
          have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
          have := (le_div_iff₀ hd_posR).mp (this.trans hx₀_ratio); linarith
        have : 2 * d ≤ x₀ := by exact_mod_cast h1
        omega
      exact ⟨a', ha'_odd, ha'_3, ha'_nc, by dsimp only [a']; omega, by dsimp only [a']; omega, hstay'⟩
    · -- `x₀ + d ≡ 0 (mod 3)`: three predecessors `(8x₀-d)/3, (32x₀-d)/3, (128x₀-d)/3`!
      have hd_le_x0 : d ≤ x₀ := by
        have hK4R : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK4
        have h1 : (2 : ℝ) * (d : ℝ) ≤ (x₀ : ℝ) := by
          have : (2 : ℝ) ≤ (K : ℝ) / 2 := by linarith
          have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
          have := (le_div_iff₀ hd_posR).mp (this.trans hx₀_ratio); linarith
        have : 2 * d ≤ x₀ := by exact_mod_cast h1
        omega
      set y₁ := (8 * x₀ - d) / 3
      set y₂ := (32 * x₀ - d) / 3
      set y₃ := (128 * x₀ - d) / 3
      have hy1_eq : 3 * y₁ + d = 2 ^ 3 * x₀ := by dsimp only [y₁]; omega
      have hy2_eq : 3 * y₂ + d = 2 ^ 5 * x₀ := by dsimp only [y₂]; omega
      have hy3_eq : 3 * y₃ + d = 2 ^ 7 * x₀ := by dsimp only [y₃]; omega
      have hy1_odd : Odd y₁ := by rw [Nat.odd_iff]; have := Nat.odd_iff.mp hd_odd; dsimp only [y₁]; omega
      have hy2_odd : Odd y₂ := by rw [Nat.odd_iff]; have := Nat.odd_iff.mp hd_odd; dsimp only [y₂]; omega
      have hy3_odd : Odd y₃ := by rw [Nat.odd_iff]; have := Nat.odd_iff.mp hd_odd; dsimp only [y₃]; omega
      have hs1 : syrStepD d y₁ = x₀ := syrStepD_eq_of_factor hd_odd hy1_odd hx₀_odd hy1_eq
      have hs2 : syrStepD d y₂ = x₀ := syrStepD_eq_of_factor hd_odd hy2_odd hx₀_odd hy2_eq
      have hs3 : syrStepD d y₃ = x₀ := syrStepD_eq_of_factor hd_odd hy3_odd hx₀_odd hy3_eq
      have hstay_pred : ∀ y e : ℕ, Odd y → 3 * y + d = 2 ^ e * x₀ → x₀ ≤ y → ∀ s : ℕ, x₀ ≤ iterD d s y := by
        intro y e hy_odd heq hy_lo s
        have hstep1 : stepD d y = 2 ^ e * x₀ := by
          unfold stepD; rw [ite_eq_right (by have := Nat.odd_iff.mp hy_odd; omega), heq]
        have hit : iterD d (e + 1) y = x₀ := by
          rw [show e + 1 = 1 + e by omega, iterD_add, iterD, iterD, hstep1, iterD_two_pow_mul]
        by_cases hs : s ≤ e + 1
        · cases s with
          | zero => simpa [iterD] using hy_lo
          | succ s' =>
            have hs' : s' ≤ e := by omega
            rw [iterD, hstep1, show 2 ^ e * x₀ = 2 ^ s' * (2 ^ (e - s') * x₀) by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hs'], iterD_two_pow_mul]
            exact Nat.le_mul_of_pos_left x₀ (by positivity)
        · rw [show s = (e + 1) + (s - (e + 1)) by omega, iterD_add, hit]; exact hstay_x₀ _
      have hat_most_one : ∀ u v : ℕ, syrStepD d u = x₀ → syrStepD d v = x₀ →
          (∃ p, 1 ≤ p ∧ syrIterD d p u = u) → (∃ q, 1 ≤ q ∧ syrIterD d q v = v) → u = v := by
        rintro u v hu hv ⟨p, hp, hpu⟩ ⟨q, hq, hqv⟩
        have h1 : syrIterD d (p * q) u = u := by rw [mul_comm]; exact hmul_fix u p q hpu
        have h2 : syrIterD d (p * q) v = v := hmul_fix v q p hqv
        obtain ⟨m, hm⟩ : ∃ m, p * q = m + 1 := ⟨p * q - 1, by have := Nat.mul_pos hp hq; omega⟩
        rw [hm, syrIterD, hu] at h1; rw [hm, syrIterD, hv] at h2; rw [← h1, h2]
      have hy21 : y₂ = 4 * y₁ + d := by dsimp only [y₁, y₂]; omega
      have hy32 : y₃ = 4 * y₂ + d := by dsimp only [y₂, y₃]; omega
      have hmod_cases' : (¬ 3 ∣ y₁ ∧ ¬ 3 ∣ y₂) ∨ (¬ 3 ∣ y₁ ∧ ¬ 3 ∣ y₃) ∨ (¬ 3 ∣ y₂ ∧ ¬ 3 ∣ y₃) := by omega
      have hne12 : y₁ ≠ y₂ := by omega
      have hne13 : y₁ ≠ y₃ := by omega
      have hne23 : y₂ ≠ y₃ := by omega
      rcases hmod_cases' with ⟨h13, h23⟩ | ⟨h13, h33⟩ | ⟨h23, h33⟩
      · by_cases hc1 : ∃ p, 1 ≤ p ∧ syrIterD d p y₁ = y₁
        · exact ⟨y₂, hy2_odd, h23, fun p hp h => hne12 (hat_most_one y₁ y₂ hs1 hs2 hc1 ⟨p, hp, h⟩),
            by dsimp only [y₂]; omega, by dsimp only [y₂]; omega, hstay_pred y₂ 5 hy2_odd hy2_eq (by dsimp only [y₂]; omega)⟩
        · push Not at hc1
          exact ⟨y₁, hy1_odd, h13, hc1, by dsimp only [y₁]; omega, by dsimp only [y₁]; omega,
            hstay_pred y₁ 3 hy1_odd hy1_eq (by dsimp only [y₁]; omega)⟩
      · by_cases hc1 : ∃ p, 1 ≤ p ∧ syrIterD d p y₁ = y₁
        · exact ⟨y₃, hy3_odd, h33, fun p hp h => hne13 (hat_most_one y₁ y₃ hs1 hs3 hc1 ⟨p, hp, h⟩),
            by dsimp only [y₃]; omega, by dsimp only [y₃]; omega, hstay_pred y₃ 7 hy3_odd hy3_eq (by dsimp only [y₃]; omega)⟩
        · push Not at hc1
          exact ⟨y₁, hy1_odd, h13, hc1, by dsimp only [y₁]; omega, by dsimp only [y₁]; omega,
            hstay_pred y₁ 3 hy1_odd hy1_eq (by dsimp only [y₁]; omega)⟩
      · by_cases hc2 : ∃ p, 1 ≤ p ∧ syrIterD d p y₂ = y₂
        · exact ⟨y₃, hy3_odd, h33, fun p hp h => hne23 (hat_most_one y₂ y₃ hs2 hs3 hc2 ⟨p, hp, h⟩),
            by dsimp only [y₃]; omega, by dsimp only [y₃]; omega, hstay_pred y₃ 7 hy3_odd hy3_eq (by dsimp only [y₃]; omega)⟩
        · push Not at hc2
          exact ⟨y₂, hy2_odd, h23, hc2, by dsimp only [y₂]; omega, by dsimp only [y₂]; omega,
            hstay_pred y₂ 5 hy2_odd hy2_eq (by dsimp only [y₂]; omega)⟩
  obtain ⟨a', ha'_odd, ha'_3, ha'_nc, ha'_lo, ha'_hi, ha'_stay⟩ := hnoncyc_a'
  have ha'_big : 2 * (d : ℝ) * (B0_nd + 2) ≤ (a' : ℝ) := by
    have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hx0_big : 2 * (d : ℝ) * (B0_nd + 2) ≤ (x₀ : ℝ) := by
      have h1 : 2 * (B0_nd + 2) ≤ (K : ℝ) / 2 := by linarith
      have := (le_div_iff₀ hd_posR).mp (h1.trans hx₀_ratio); linarith
    have h2 : (x₀ : ℝ) ≤ (a' : ℝ) := by exact_mod_cast (show x₀ ≤ a' by omega)
    linarith
  -- Prove the logarithmic density floor `c_nd_star / x₀` for `{n | ∀ t, x₀ ≤ iterD d t n}`, then Abel sum!
  let ExcSet : ℕ → Prop := fun n => ∀ t : ℕ, x₀ ≤ iterD d t n
  have hlog_floor : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (c_nd_star / (x₀ : ℝ)) * Real.log (X : ℝ) ≤
        ∑ x ∈ (Finset.Icc 1 X).filter ExcSet, (1 : ℝ) / (x : ℝ) := by
    obtain ⟨n₀', hn₀'⟩ := exists_pow_lt_of_lt_one (half_pos hβ_pos) (by norm_num : (2187 / 3125 : ℝ) < 1)
    set n₀ : ℕ := max 1 n₀'
    have hchern_n₀ : ∀ n : ℕ, n₀ ≤ n → (2187 / 3125 : ℝ) ^ n ≤ β_nd / 2 := fun n hn =>
      (pow_le_pow_of_le_one (by positivity) (by norm_num) ((le_max_right 1 n₀').trans hn)).trans hn₀'.le
    have hy_unit : ∀ n : ℕ, 1 ≤ n → ¬ 3 ∣ ((a' : ZMod (3 ^ n)) * (d : ZMod (3 ^ n))⁻¹).val := by
      intro n hn h3
      have hd_unit_n : IsUnit (d : ZMod (3 ^ n)) :=
        (ZMod.isUnit_iff_coprime d (3 ^ n)).mpr ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hd_ndvd3 |>.symm.pow_right n)
      have h3_dvd : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
      let f : ZMod (3 ^ n) →+* ZMod 3 := ZMod.castHom h3_dvd (ZMod 3)
      have hf0 : f ((a' : ZMod (3 ^ n)) * (d : ZMod (3 ^ n))⁻¹) = 0 := by
        conv_lhs => rw [← ZMod.natCast_zmod_val ((a' : ZMod (3 ^ n)) * (d : ZMod (3 ^ n))⁻¹)]
        rw [map_natCast]; exact (ZMod.natCast_eq_zero_iff _ 3).mpr h3
      have hfa : f (a' : ZMod (3 ^ n)) = 0 := by
        have h1 : (a' : ZMod (3 ^ n)) = (d : ZMod (3 ^ n)) * ((a' : ZMod (3 ^ n)) * (d : ZMod (3 ^ n))⁻¹) := by
          rw [mul_left_comm, ZMod.mul_inv_of_unit (d : ZMod (3 ^ n)) hd_unit_n, mul_one]
        rw [h1, map_mul, hf0, mul_zero]
      rw [map_natCast] at hfa
      exact ha'_3 ((ZMod.natCast_eq_zero_iff a' 3).mp hfa)
    have hhm_y : ∀ n : ℕ, 1 ≤ n → β_nd ≤ h_m_nd n ((a' : ZMod (3 ^ n)) * (d : ZMod (3 ^ n))⁻¹) :=
      fun n hn => hβ_floor n hn _ (hy_unit n hn)
    -- Every `y = backPreimageD d a' u` (`u` good) lies in `ExcSet`!
    have hback_in_exc : ∀ {n : ℕ} (u : Fin n → ℕ), IsNonDippingGood u →
        wordY n u = (a' : ZMod (3 ^ n)) * (d : ZMod (3 ^ n))⁻¹ →
        ExcSet (backPreimageD d a' u) := by
      intro n u hu_nd hu_Y
      obtain ⟨hy_odd, hy_iter, _, hy_ge, _, _⟩ := backPreimageD_spec hd_odd hd_ndvd3 ha'_odd ha'_big u hu_nd hu_Y
      have hstay_gen : ∀ m x : ℕ, Odd x → syrIterD d m x = a' → (∀ r ≤ m, a' ≤ 2 * syrIterD d r x) →
          ∀ s : ℕ, x₀ ≤ iterD d s x := by
        intro m; induction m with
        | zero => intro x _ hx _; simp only [syrIterD] at hx; subst hx; exact ha'_stay
        | succ m ih =>
          intro x hx hiter hnd s
          have hx_ge : x₀ ≤ x := by have := hnd 0 (Nat.zero_le _); simp only [syrIterD] at this; omega
          have hsx_odd : Odd (syrStepD d x) := (syrStepD_factor hd_odd hx).2.1
          have hsx_ge : x₀ ≤ syrStepD d x := by have := hnd 1 (by omega); simp only [syrIterD] at this; omega
          have hnext : ∀ t, x₀ ≤ iterD d t (syrStepD d x) :=
            ih (syrStepD d x) hsx_odd hiter (fun r hr => by simpa [syrIterD] using hnd (r + 1) (by omega))
          obtain ⟨hreach, hbetw⟩ := iterD_syrStepD_between hd_odd hx
          by_cases hs : s ≤ 1 + (3 * x + d).factorization 2
          · exact (le_min hx_ge hsx_ge).trans (hbetw s hs)
          · rw [show s = (1 + (3 * x + d).factorization 2) + (s - (1 + (3 * x + d).factorization 2)) by omega,
              iterD_add, hreach]
            exact hnext _
      exact hstay_gen n (backPreimageD d a' u) hy_odd hy_iter hy_ge
    -- Depth shells `ShellD n := {x | Odd x ∧ syrIterD d n x = a' ∧ ExcSet x}` are pairwise disjoint (since `a'` is non-cyclic!):
    let ShellD : ℕ → Set ℕ := fun n => {x | Odd x ∧ syrIterD d n x = a' ∧ ExcSet x}
    have hshell_disj : ∀ {m n : ℕ}, m ≠ n → Disjoint (ShellD m) (ShellD n) := by
      intro m n hne
      rw [Set.disjoint_left]; intro x hxm hxn
      wlog hlt : m < n generalizing m n
      · exact this hne.symm hxn hxm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
      have hadd : ∀ p q z, syrIterD d (p + q) z = syrIterD d q (syrIterD d p z) := by
        intro p q z; induction p generalizing z with
        | zero => simp [syrIterD]
        | succ p ihp => rw [Nat.succ_add]; exact ihp (syrStepD d z)
      have h1 : syrIterD d (n - m) a' = a' := by
        calc syrIterD d (n - m) a'
            = syrIterD d (n - m) (syrIterD d m x) := by rw [hxm.2.1]
          _ = syrIterD d (m + (n - m)) x := (hadd m (n - m) x).symm
          _ = syrIterD d n x := by rw [Nat.add_sub_of_le hlt.le]
          _ = a' := hxn.2.1
      exact ha'_nc (n - m) (by omega) h1
    have ha'_pos : (0 : ℝ) < (a' : ℝ) := by exact_mod_cast (show 0 < a' by omega)
    have hshell_harm : ∀ n X : ℕ, (a' : ℝ) * (64 / 3 : ℝ) ^ n ≤ (X : ℝ) →
        (h_m_nd n ((a' : ZMod (3 ^ n)) * (d : ZMod (3 ^ n))⁻¹) - (2187 / 3125 : ℝ) ^ n) / (a' : ℝ) ≤
          ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ ShellD n), (1 : ℝ) / (x : ℝ) := by
      intro n X hX
      set y_targ : ZMod (3 ^ n) := (a' : ZMod (3 ^ n)) * (d : ZMod (3 ^ n))⁻¹
      let box := wordBox n (6 * n)
      let S_w := box.filter (fun u => wordSum u ≤ 6 * n ∧ IsNonDippingGood u ∧ wordY n u = y_targ)
      have hmaps : Set.MapsTo (backPreimageD d a') (S_w : Set (Fin n → ℕ))
          (((Finset.Icc 1 X).filter (fun x => x ∈ ShellD n) : Finset ℕ) : Set ℕ) := by
        intro u hu
        simp only [S_w, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hu ⊢
        obtain ⟨_, hS6, hG, hYa⟩ := hu
        have hsp := backPreimageD_spec hd_odd hd_ndvd3 ha'_odd ha'_big u hG hYa
        have hx1 : 1 ≤ backPreimageD d a' u := by have := Nat.odd_iff.mp hsp.1; omega
        have hxX : backPreimageD d a' u ≤ X := by
          have h2le : (2 : ℝ) ^ wordSum u ≤ (64 : ℝ) ^ n := by
            calc (2 : ℝ) ^ wordSum u ≤ (2 : ℝ) ^ (6 * n) := pow_le_pow_right₀ (by norm_num) hS6
              _ = (64 : ℝ) ^ n := by rw [pow_mul]; norm_num
          have hreal : (backPreimageD d a' u : ℝ) ≤ (X : ℝ) := by
            calc (backPreimageD d a' u : ℝ) ≤ (a' : ℝ) * (2 : ℝ) ^ wordSum u / (3 : ℝ) ^ n := hsp.2.2.2.2.1
              _ ≤ (a' : ℝ) * (64 : ℝ) ^ n / (3 : ℝ) ^ n := by gcongr
              _ = (a' : ℝ) * (64 / 3 : ℝ) ^ n := by rw [div_pow]; ring
              _ ≤ (X : ℝ) := hX
          exact_mod_cast hreal
        exact ⟨⟨hx1, hxX⟩, hsp.1, hsp.2.1, hback_in_exc u hG hYa⟩
      have hinj : Set.InjOn (backPreimageD d a') (S_w : Set (Fin n → ℕ)) := fun u hu v hv heq => by
        simp only [S_w, Finset.coe_filter, Set.mem_ofPred_eq] at hu hv
        exact backPreimageD_injective hd_odd hd_ndvd3 ha'_odd ha'_big hu.2.2.1 hv.2.2.1 hu.2.2.2 hv.2.2.2 heq
      have hharm_ge : ((3 : ℝ) ^ n * ∑ u ∈ S_w, wordWeight u) / (a' : ℝ) ≤
          ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ ShellD n), (1 : ℝ) / (x : ℝ) := by
        have hrew : ((3 : ℝ) ^ n * ∑ u ∈ S_w, wordWeight u) / (a' : ℝ) =
            ∑ u ∈ S_w, (3 : ℝ) ^ n * wordWeight u / (a' : ℝ) := by
          simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, Finset.mul_sum]
        rw [hrew]
        calc ∑ u ∈ S_w, (3 : ℝ) ^ n * wordWeight u / (a' : ℝ)
            ≤ ∑ u ∈ S_w, (1 : ℝ) / (backPreimageD d a' u : ℝ) := Finset.sum_le_sum fun u hu => by
              have hm := (Finset.mem_filter.mp hu).2
              exact (backPreimageD_spec hd_odd hd_ndvd3 ha'_odd ha'_big u hm.2.1 hm.2.2).2.2.2.2.2
          _ = ∑ x ∈ S_w.image (backPreimageD d a'), (1 : ℝ) / (x : ℝ) :=
              (Finset.sum_image (f := fun x : ℕ => (1 : ℝ) / (x : ℝ)) (fun u hu v hv heq => hinj hu hv heq)).symm
          _ ≤ ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ ShellD n), (1 : ℝ) / (x : ℝ) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro x hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx; exact hmaps hu
      have hS_eq : (3 : ℝ) ^ n * ∑ u ∈ S_w, wordWeight u =
          (3 : ℝ) ^ n * ∑' u : Fin n → ℕ,
            if wordSum u ≤ 6 * n ∧ IsNonDippingGood u ∧ wordY n u = y_targ then wordWeight u else 0 := by
        congr 1
        rw [tsum_eq_sum (s := box) (fun u hu => ite_eq_right (fun h => hu (mem_wordBox_of_wordSum_le h.1))),
          ← Finset.sum_filter]
      have hsplit : h_m_nd n y_targ ≤
          (3 : ℝ) ^ n * ∑ u ∈ S_w, wordWeight u +
          (3 : ℝ) ^ n * ∑' u : Fin n → ℕ, if 6 * n < wordSum u then wordWeight u else 0 := by
        rw [hS_eq, ← mul_add]; unfold h_m_nd
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Summable.tsum_add (summable_wordWeight_ite n _) (summable_wordWeight_ite n _)]
        refine Summable.tsum_le_tsum (fun u => ?_) (summable_wordWeight_ite n _)
          ((summable_wordWeight_ite n _).add (summable_wordWeight_ite n _))
        by_cases h6 : wordSum u ≤ 6 * n <;> by_cases hG : IsNonDippingGood u ∧ wordY n u = y_targ
        · rw [ite_eq_left hG, ite_eq_left ⟨h6, hG⟩, ite_eq_right (by omega)]; linarith
        · rw [ite_eq_right hG, ite_eq_right (fun h => hG h.2), ite_eq_right (by omega)]; linarith
        · rw [ite_eq_left hG, ite_eq_right (fun h => h6 h.1), ite_eq_left (by omega)]; linarith
        · rw [ite_eq_right hG, ite_eq_right (fun h => hG h.2), ite_eq_left (by omega)]
          linarith [wordWeight_nonneg u]
      have hnum : h_m_nd n y_targ - (2187 / 3125 : ℝ) ^ n ≤ (3 : ℝ) ^ n * ∑ u ∈ S_w, wordWeight u := by
        linarith [chernoff_six_bound n]
      exact (div_le_div_of_nonneg_right hnum ha'_pos.le).trans hharm_ge
    set T : ℝ := max 1 (2 * (Real.log (a' : ℝ) + ((n₀ + 1 : ℕ) : ℝ) * Real.log (64 / 3 : ℝ)))
    obtain ⟨X₀', hX₀'⟩ := exists_nat_gt (Real.exp T)
    refine ⟨max (a' + 2) X₀', fun X hX => ?_⟩
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlogX_ge : 2 * (Real.log (a' : ℝ) + ((n₀ + 1 : ℕ) : ℝ) * Real.log (64 / 3 : ℝ)) ≤ Real.log (X : ℝ) := by
      have h1 : Real.exp T < (X : ℝ) := lt_of_lt_of_le hX₀' (by exact_mod_cast ((le_max_right _ _).trans hX))
      have h2 := Real.log_lt_log (Real.exp_pos T) h1
      rw [Real.log_exp] at h2
      exact (le_max_right _ _).trans h2.le
    set N : ℕ := Nat.floor (Real.log ((X : ℝ) / (a' : ℝ)) / Real.log (64 / 3 : ℝ))
    have hXa_ge1 : 1 ≤ (X : ℝ) / (a' : ℝ) := (one_le_div ha'_pos).mpr (by exact_mod_cast (by omega : a' ≤ X))
    have hdiv_nn : 0 ≤ Real.log ((X : ℝ) / (a' : ℝ)) / Real.log (64 / 3 : ℝ) :=
      div_nonneg (Real.log_nonneg hXa_ge1) hlog64_pos.le
    have hN_gt : Real.log ((X : ℝ) / (a' : ℝ)) / Real.log (64 / 3 : ℝ) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    have hN_ge_n₀ : n₀ ≤ N := by
      have hreal : (n₀ : ℝ) < (N : ℝ) + 1 := by
        rw [Real.log_div hX_pos.ne' ha'_pos.ne'] at hN_gt
        have hloga : 0 ≤ Real.log (a' : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ a' by omega))
        have h1 : (n₀ : ℝ) * Real.log (64 / 3 : ℝ) < Real.log (X : ℝ) - Real.log (a' : ℝ) := by
          push_cast at hlogX_ge; nlinarith
        linarith [(lt_div_iff₀ hlog64_pos).mpr h1]
      exact Nat.le_of_lt_succ (by exact_mod_cast hreal)
    have hdisj_sum : ∑ n ∈ Finset.Icc n₀ N,
          ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ ShellD n), (1 : ℝ) / (x : ℝ) ≤
        ∑ x ∈ (Finset.Icc 1 X).filter ExcSet, (1 : ℝ) / (x : ℝ) := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro x hx; rw [Finset.mem_biUnion] at hx; obtain ⟨n, _, hxn⟩ := hx
        rw [Finset.mem_filter] at hxn ⊢; exact ⟨hxn.1, hxn.2.2.2⟩
      · intro m _ n _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro x hxm hxn; rw [Finset.mem_filter] at hxm hxn
        exact Set.disjoint_left.mp (hshell_disj hne) hxm.2 hxn.2
    have hshell_ge : ∀ n ∈ Finset.Icc n₀ N,
        β_nd / (2 * (a' : ℝ)) ≤
          ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ ShellD n), (1 : ℝ) / (x : ℝ) := by
      intro n hn; rw [Finset.mem_Icc] at hn
      have hn_le_real : (n : ℝ) ≤ Real.log ((X : ℝ) / (a' : ℝ)) / Real.log (64 / 3 : ℝ) :=
        (by exact_mod_cast hn.2 : (n : ℝ) ≤ (N : ℝ)).trans (Nat.floor_le hdiv_nn)
      have hX_n : (a' : ℝ) * (64 / 3 : ℝ) ^ n ≤ (X : ℝ) := by
        have h1 := (le_div_iff₀ hlog64_pos).mp hn_le_real
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_log (div_pos hX_pos ha'_pos), Real.exp_nat_mul, Real.exp_log (by norm_num),
          le_div_iff₀ ha'_pos] at h2
        linarith
      have hlow := hshell_harm n X hX_n
      have hnum : β_nd / 2 ≤ h_m_nd n ((a' : ZMod (3 ^ n)) * (d : ZMod (3 ^ n))⁻¹) - (2187 / 3125 : ℝ) ^ n := by
        linarith [hhm_y n ((le_max_left 1 n₀').trans hn.1), hchern_n₀ n hn.1]
      calc β_nd / (2 * (a' : ℝ)) = (β_nd / 2) / (a' : ℝ) := by ring
        _ ≤ (h_m_nd n ((a' : ZMod (3 ^ n)) * (d : ZMod (3 ^ n))⁻¹) - (2187 / 3125 : ℝ) ^ n) / (a' : ℝ) :=
            div_le_div_of_nonneg_right hnum ha'_pos.le
        _ ≤ _ := hlow
    have hcount_ge : Real.log (X : ℝ) / (2 * Real.log (64 / 3 : ℝ)) ≤ ((Finset.Icc n₀ N).card : ℝ) := by
      rw [Nat.card_Icc, show N + 1 - n₀ = N - n₀ + 1 by omega]
      have hcast : ((N - n₀ + 1 : ℕ) : ℝ) = (N : ℝ) + 1 - (n₀ : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hN_ge_n₀, Nat.cast_one]; ring
      rw [hcast]; rw [Real.log_div hX_pos.ne' ha'_pos.ne'] at hN_gt
      have hmul : Real.log (X : ℝ) / 2 ≤ Real.log (X : ℝ) - Real.log (a' : ℝ) - (n₀ : ℝ) * Real.log (64 / 3 : ℝ) := by
        push_cast at hlogX_ge; linarith
      have hdiv2 := div_le_div_of_nonneg_right hmul hlog64_pos.le
      have hne : Real.log (64 / 3 : ℝ) ≠ 0 := hlog64_pos.ne'
      have hl : Real.log (X : ℝ) / 2 / Real.log (64 / 3 : ℝ) = Real.log (X : ℝ) / (2 * Real.log (64 / 3 : ℝ)) := by ring
      have hr : (Real.log (X : ℝ) - Real.log (a' : ℝ) - (n₀ : ℝ) * Real.log (64 / 3 : ℝ)) / Real.log (64 / 3 : ℝ) =
          (Real.log (X : ℝ) - Real.log (a' : ℝ)) / Real.log (64 / 3 : ℝ) - (n₀ : ℝ) := by field_simp
      linarith
    have hconst_le : c_nd_star / (x₀ : ℝ) ≤ c_nd / (a' : ℝ) := by
      dsimp only [c_nd_star]
      have hx0_posR : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast hx₀_pos
      rw [div_div, div_le_div_iff₀ (by positivity) ha'_pos]
      have ha'_le : (a' : ℝ) ≤ 129 * (x₀ : ℝ) := by exact_mod_cast (show a' ≤ 129 * x₀ by omega)
      have hc_nd_pos : 0 < c_nd := by dsimp only [c_nd]; positivity
      nlinarith
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
    calc (c_nd_star / (x₀ : ℝ)) * Real.log (X : ℝ)
        ≤ (c_nd / (a' : ℝ)) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right hconst_le hlogX_nn
      _ = (Real.log (X : ℝ) / (2 * Real.log (64 / 3 : ℝ))) * (β_nd / (2 * (a' : ℝ))) := by dsimp only [c_nd]; ring
      _ ≤ ((Finset.Icc n₀ N).card : ℝ) * (β_nd / (2 * (a' : ℝ))) := mul_le_mul_of_nonneg_right hcount_ge (by positivity)
      _ = ∑ _n ∈ Finset.Icc n₀ N, β_nd / (2 * (a' : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.Icc n₀ N, ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ ShellD n), (1 : ℝ) / (x : ℝ) :=
          Finset.sum_le_sum hshell_ge
      _ ≤ _ := hdisj_sum
  have hc_div_pos : 0 < c_nd_star / (x₀ : ℝ) := by
    have hx0_posR : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast hx₀_pos
    dsimp only [c_nd_star, c_nd]; positivity
  have hnat_floor := abel_log_density_to_upper_nat_density ExcSet (c_nd_star / (x₀ : ℝ)) hc_div_pos hlog_floor
  refine ⟨S, K, d, x₀, hK₀, h3K_lt_2S, hd_pos, hd_odd, hd_ndvd3, hx₀_pos, hx₀_odd, hcop_x₀d,
    hcyc, hstay_x₀, hx₀_ratio, fun N => ?_⟩
  obtain ⟨X, hXN, hXbd⟩ := hnat_floor N
  have hrew : (c_nd_star / (x₀ : ℝ)) / 2 = c_nd_star / (2 * (x₀ : ℝ)) := by ring
  rw [hrew] at hXbd
  exact ⟨X, hXN, hXbd⟩

end Pillar2GrandOrbitsTailBridgeAndControlBarrier

/-! ============================================================================================
## PILLAR 1: HISTORIC SUPER-POLYLOGARITHMIC EQUAL-STOPPING-TIME RUNS (`Wave 288C`),
## EXACT `3`-SMOOTH STOPPING-TIME SHIFT LAW, PEAK-GLIDE FLOOR, & MULTIVARIATE JACOBIAN HENSEL
============================================================================================ -/

section Pillar1RunsShiftLawAndMultivariateHensel

open Collatz.Wave285
open Collatz.Wave286
open Collatz.Wave288

/-! ### Shared `T_plus` / `K_plus` / `TqIter 3` / `Collatz.iter` Bridge Helpers -/

private lemma T_plus_nat_eq_Tq (n : ℕ) : T_plus (n : ℤ) = (Tq 3 n : ℤ) := by
  unfold T_plus T_qb Tq
  have hmod : ((n : ℤ) % 2 = 0) ↔ (n % 2 = 0) := by omega
  by_cases h : n % 2 = 0
  · rw [ite_eq_left (hmod.mpr h), ite_eq_left h]; omega
  · rw [ite_eq_right (mt hmod.mp h), ite_eq_right h]; omega

private lemma T_plus_iter_nat_eq_TqIter (L n : ℕ) :
    T_plus^[L] (n : ℤ) = (TqIter 3 L n : ℤ) := by
  induction L generalizing n with
  | zero => simp [TqIter]
  | succ L ih =>
    rw [Function.iterate_succ_apply, T_plus_nat_eq_Tq, ih (Tq 3 n)]
    rfl

private lemma isOddBit_nat (n : ℕ) :
    isOddBit (n : ℤ) = if n % 2 = 1 then 1 else 0 := by
  unfold isOddBit; split_ifs <;> omega

private lemma card_filter_add_not_w289 {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private lemma K_plus_nat_eq_oddCountTq (L n : ℕ) :
    K_plus L (n : ℤ) = oddCountTq 3 L n := by
  induction L generalizing n with
  | zero => simp [K_plus, K_qb, oddCountTq]
  | succ L ih =>
    unfold K_plus K_qb at ih ⊢
    rw [Finset.sum_range_succ']
    have h0 : isOddBit ((T_qb 3 1)^[0] (n : ℤ)) = if n % 2 = 1 then 1 else 0 := isOddBit_nat n
    have hshift : ∑ k ∈ Finset.range L, isOddBit ((T_qb 3 1)^[k + 1] (n : ℤ)) =
        ∑ k ∈ Finset.range L, isOddBit ((T_qb 3 1)^[k] (Tq 3 n : ℤ)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Function.iterate_succ_apply]
      change isOddBit (T_plus^[k] (T_plus (n : ℤ))) = _
      rw [T_plus_nat_eq_Tq]; rfl
    rw [h0, hshift, ih (Tq 3 n)]
    change oddCountTq 3 L (Tq 3 n) + (if n % 2 = 1 then 1 else 0) =
      (if n % 2 = 1 then 1 else 0) + oddCountTq 3 L (Tq 3 n)
    omega

private lemma isOddBit_add_two_mul_w289 (k r : ℤ) : isOddBit (2 * k + r) = isOddBit r := by
  unfold isOddBit
  have : (2 * k + r) % 2 = r % 2 := by omega
  rw [this]

private lemma isOddBit_lt_two_w289 (x : ℤ) : isOddBit x < 2 := by
  unfold isOddBit; split_ifs <;> omega

private lemma T_plus_add_two_mul_w289 (k r : ℤ) :
    T_plus (2 * k + r) = (3 : ℤ) ^ (isOddBit r) * k + T_plus r := by
  unfold T_plus T_qb isOddBit
  have hmod : (2 * k + r) % 2 = r % 2 := by omega
  rw [hmod]
  by_cases hr : r % 2 = 0
  · simp only [hr, ↓reduceIte, pow_zero, one_mul]; omega
  · simp only [hr, ↓reduceIte, pow_one]; omega

private lemma K_plus_succ_w289 (L : ℕ) (x : ℤ) :
    K_plus (L + 1) x = K_plus L x + isOddBit (T_plus^[L] x) := by
  unfold K_plus K_qb; rw [Finset.sum_range_succ]; rfl

private lemma K_plus_add_w289 (a c : ℕ) (x : ℤ) :
    K_plus (a + c) x = K_plus a x + K_plus c (T_plus^[a] x) := by
  induction c with
  | zero => simp [K_plus, K_qb]
  | succ c ih =>
    rw [← Nat.add_assoc, K_plus_succ_w289, K_plus_succ_w289, ih, add_comm a c,
      Function.iterate_add_apply, add_assoc]

private lemma T_plus_iterate_linear_w289 (L : ℕ) (k r : ℤ) :
    K_plus L (2 ^ L * k + r) = K_plus L r ∧
    T_plus^[L] (2 ^ L * k + r) = 3 ^ (K_plus L r) * k + T_plus^[L] r := by
  induction L generalizing k with
  | zero => simp [K_plus, K_qb]
  | succ L ih =>
    have hsplit : (2 : ℤ) ^ (L + 1) * k + r = 2 ^ L * (2 * k) + r := by rw [pow_succ]; ring
    obtain ⟨hK, hT⟩ := ih (2 * k)
    rw [K_plus_succ_w289, K_plus_succ_w289, hsplit, hK,
      Function.iterate_succ_apply', Function.iterate_succ_apply', hT]
    have hmul : (3 : ℤ) ^ K_plus L r * (2 * k) = 2 * ((3 : ℤ) ^ K_plus L r * k) := by ring
    rw [hmul, isOddBit_add_two_mul_w289, T_plus_add_two_mul_w289]
    refine ⟨rfl, ?_⟩
    rw [pow_add]; ring

private lemma w_plus_periodic_w289 {j L : ℕ} (hj : j < L) (k r : ℤ) :
    w_plus j (2 ^ L * k + r) = w_plus j r := by
  have hsp : (2 : ℤ) ^ L * k + r = 2 ^ j * (2 ^ (L - j) * k) + r := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj.le]
  unfold w_plus
  rw [hsp, (T_plus_iterate_linear_w289 j _ r).2]
  have hev : 2 ∣ (2 : ℤ) ^ (L - j) := dvd_pow_self 2 (by omega)
  obtain ⟨m, hm⟩ := hev
  rw [hm, show (3 : ℤ) ^ K_plus j r * (2 * m * k) = 2 * ((3 : ℤ) ^ K_plus j r * m * k) by ring]
  exact isOddBit_add_two_mul_w289 _ _

private lemma coalPred_periodic_w289 (δ : ℤ) (L : ℕ) (k r : ℤ) :
    coalPred_qb 3 1 δ L (2 ^ L * k + r) ↔ coalPred_qb 3 1 δ L r := by
  unfold coalPred_qb
  have h1 := T_plus_iterate_linear_w289 L k r
  have h2 := T_plus_iterate_linear_w289 L k (r + δ)
  have hassoc : (2 : ℤ) ^ L * k + r + δ = 2 ^ L * k + (r + δ) := by ring
  change (K_plus L (2 ^ L * k + r) = K_plus L (2 ^ L * k + r + δ) ∧
      T_plus^[L] (2 ^ L * k + r) = T_plus^[L] (2 ^ L * k + r + δ)) ↔
    (K_plus L r = K_plus L (r + δ) ∧ T_plus^[L] r = T_plus^[L] (r + δ))
  rw [hassoc, h1.1, h1.2, h2.1, h2.2]
  constructor
  · rintro ⟨hK, hT⟩; rw [hK] at hT; exact ⟨hK, by linarith⟩
  · rintro ⟨hK, hT⟩; exact ⟨hK, by rw [hK, hT]⟩

private lemma bad_count_mul_odd_le (δ : ℤ) (L a : ℕ) (ha_odd : a % 2 = 1) :
    (((Finset.range (2 ^ L)).filter (fun u : ℕ => ¬ coalPred_qb 3 1 δ L ((a * u : ℕ) : ℤ))).card : ℝ) /
      (2 ^ L : ℝ) = 1 - c_plus δ L := by
  have hcop : Nat.Coprime a (2 ^ L) :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm.pow_right L
  have hbij : ((Finset.range (2 ^ L)).filter (fun u : ℕ => ¬ coalPred_qb 3 1 δ L ((a * u : ℕ) : ℤ))).card =
      ((Finset.range (2 ^ L)).filter (fun r : ℕ => ¬ coalPred_qb 3 1 δ L (r : ℤ))).card := by
    refine Finset.card_bij (fun u _ => (a * u) % 2 ^ L) ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨_, hbad⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
      intro hgood
      apply hbad
      have hdiv : ((a * u : ℕ) : ℤ) = 2 ^ L * (((a * u) / 2 ^ L : ℕ) : ℤ) + (((a * u) % 2 ^ L : ℕ) : ℤ) := by
        have := Nat.div_add_mod (a * u) (2 ^ L); exact_mod_cast this.symm
      rw [hdiv, coalPred_periodic_w289]; exact hgood
    · intro u₁ h₁ u₂ h₂ heq
      have hlt1 : u₁ < 2 ^ L := Finset.mem_range.mp (Finset.mem_filter.mp h₁).1
      have hlt2 : u₂ < 2 ^ L := Finset.mem_range.mp (Finset.mem_filter.mp h₂).1
      have hmeq : u₁ ≡ u₂ [MOD 2 ^ L] := Nat.ModEq.cancel_left_of_coprime hcop.symm heq
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmeq
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrlt, hbad⟩
      have hrlt' : r < 2 ^ L := Finset.mem_range.mp hrlt
      have hu_ex : ∃ u < 2 ^ L, (a * u) % 2 ^ L = r := by
        have ha_unit : IsUnit (a : ZMod (2 ^ L)) := (ZMod.isUnit_iff_coprime a (2 ^ L)).mpr hcop
        set u := (((a : ZMod (2 ^ L))⁻¹ * (r : ZMod (2 ^ L))).val)
        refine ⟨u, ZMod.val_lt _, ?_⟩
        have hcast : ((a * u : ℕ) : ZMod (2 ^ L)) = (r : ZMod (2 ^ L)) := by
          push_cast; dsimp only [u]; rw [ZMod.natCast_zmod_val, ← mul_assoc, ZMod.mul_inv_of_unit _ ha_unit, one_mul]
        have hmeq : a * u ≡ r [MOD 2 ^ L] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hrlt'] at hmeq
      obtain ⟨u, hult, humod⟩ := hu_ex
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hult, ?_⟩, humod⟩
      intro hgood; apply hbad
      have hdiv : ((a * u : ℕ) : ℤ) = 2 ^ L * (((a * u) / 2 ^ L : ℕ) : ℤ) + (r : ℤ) := by
        have := Nat.div_add_mod (a * u) (2 ^ L); rw [humod] at this; exact_mod_cast this.symm
      rw [hdiv, coalPred_periodic_w289] at hgood; exact hgood
  rw [hbij]
  unfold c_plus c_qb
  have hpart : ((Finset.range (2 ^ L)).filter (fun r : ℕ => ¬ coalPred_qb 3 1 δ L (r : ℤ))).card +
      ((Finset.range (2 ^ L)).filter (fun r : ℕ => coalPred_qb 3 1 δ L (r : ℤ))).card = 2 ^ L := by
    have := card_filter_add_not_w289 (Finset.range (2 ^ L)) (fun r : ℕ => coalPred_qb 3 1 δ L (r : ℤ))
    rw [Finset.card_range] at this; omega
  have hpartR : (((Finset.range (2 ^ L)).filter (fun r : ℕ => ¬ coalPred_qb 3 1 δ L (r : ℤ))).card : ℝ) +
      (((Finset.range (2 ^ L)).filter (fun r : ℕ => coalPred_qb 3 1 δ L (r : ℤ))).card : ℝ) = (2 ^ L : ℝ) := by
    exact_mod_cast hpart
  have hpos : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  rw [eq_sub_iff_add_eq, ← add_div, hpartR, div_self hpos.ne']

private lemma bad_count_mul_two_odd_le (δ : ℤ) (L a : ℕ) (ha_odd : a % 2 = 1) :
    (((Finset.range (2 ^ L)).filter (fun u : ℕ => ¬ coalPred_qb 3 1 δ (L + 1) ((2 * a * u : ℕ) : ℤ))).card : ℝ) /
      (2 ^ L : ℝ) ≤ 2 * (1 - c_plus δ (L + 1)) := by
  have hcop : Nat.Coprime a (2 ^ L) :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm.pow_right L
  have hinj : ((Finset.range (2 ^ L)).filter (fun u : ℕ => ¬ coalPred_qb 3 1 δ (L + 1) ((2 * a * u : ℕ) : ℤ))).card ≤
      ((Finset.range (2 ^ (L + 1))).filter (fun r : ℕ => ¬ coalPred_qb 3 1 δ (L + 1) (r : ℤ))).card := by
    refine Finset.card_le_card_of_injOn (fun u => (2 * a * u) % 2 ^ (L + 1)) ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨_, hbad⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
      intro hgood; apply hbad
      have hdiv : ((2 * a * u : ℕ) : ℤ) = 2 ^ (L + 1) * (((2 * a * u) / 2 ^ (L + 1) : ℕ) : ℤ) +
          (((2 * a * u) % 2 ^ (L + 1) : ℕ) : ℤ) := by
        have := Nat.div_add_mod (2 * a * u) (2 ^ (L + 1)); exact_mod_cast this.symm
      rw [hdiv, coalPred_periodic_w289]; exact hgood
    · intro u₁ h₁ u₂ h₂ heq
      have hlt1 : u₁ < 2 ^ L := Finset.mem_range.mp (Finset.mem_filter.mp h₁).1
      have hlt2 : u₂ < 2 ^ L := Finset.mem_range.mp (Finset.mem_filter.mp h₂).1
      have hmod1 : (2 * (a * u₁)) % (2 * 2 ^ L) = (2 * (a * u₂)) % (2 * 2 ^ L) := by
        have hp : 2 ^ (L + 1) = 2 * 2 ^ L := pow_succ' 2 L
        simpa [hp, mul_assoc] using heq
      rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod1
      have hmeq : a * u₁ ≡ a * u₂ [MOD 2 ^ L] := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmod1
      have hmeq' : u₁ ≡ u₂ [MOD 2 ^ L] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmeq
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmeq'
  have hinjR : (((Finset.range (2 ^ L)).filter (fun u : ℕ => ¬ coalPred_qb 3 1 δ (L + 1) ((2 * a * u : ℕ) : ℤ))).card : ℝ) ≤
      (((Finset.range (2 ^ (L + 1))).filter (fun r : ℕ => ¬ coalPred_qb 3 1 δ (L + 1) (r : ℤ))).card : ℝ) := by
    exact_mod_cast hinj
  have hpart : (((Finset.range (2 ^ (L + 1))).filter (fun r : ℕ => ¬ coalPred_qb 3 1 δ (L + 1) (r : ℤ))).card : ℝ) /
      (2 ^ (L + 1) : ℝ) = 1 - c_plus δ (L + 1) := by
    have hsum : ((Finset.range (2 ^ (L + 1))).filter (fun r : ℕ => ¬ coalPred_qb 3 1 δ (L + 1) (r : ℤ))).card +
        ((Finset.range (2 ^ (L + 1))).filter (fun r : ℕ => coalPred_qb 3 1 δ (L + 1) (r : ℤ))).card = 2 ^ (L + 1) := by
      have := card_filter_add_not_w289 (Finset.range (2 ^ (L + 1))) (fun r : ℕ => coalPred_qb 3 1 δ (L + 1) (r : ℤ))
      rw [Finset.card_range] at this; omega
    have hsumR : (((Finset.range (2 ^ (L + 1))).filter (fun r : ℕ => ¬ coalPred_qb 3 1 δ (L + 1) (r : ℤ))).card : ℝ) +
        (((Finset.range (2 ^ (L + 1))).filter (fun r : ℕ => coalPred_qb 3 1 δ (L + 1) (r : ℤ))).card : ℝ) = (2 ^ (L + 1) : ℝ) := by
      exact_mod_cast hsum
    unfold c_plus c_qb
    rw [eq_sub_iff_add_eq, ← add_div, hsumR, div_self (by positivity)]
  rw [← hpart]
  calc _ ≤ (((Finset.range (2 ^ (L + 1))).filter (fun r : ℕ => ¬ coalPred_qb 3 1 δ (L + 1) (r : ℤ))).card : ℝ) / (2 ^ L : ℝ) :=
        div_le_div_of_nonneg_right hinjR (by positivity)
    _ = 2 * ((((Finset.range (2 ^ (L + 1))).filter (fun r : ℕ => ¬ coalPred_qb 3 1 δ (L + 1) (r : ℤ))).card : ℝ) /
        (2 ^ (L + 1) : ℝ)) := by rw [pow_succ']; ring

private lemma hmul3_step_of_coalPred (L : ℕ) (x : ℤ)
    (h1 : coalPred_qb 3 1 1 (L + 1) (2 * x)) (h2 : coalPred_qb 3 1 2 L (3 * x)) :
    K_plus L x = 1 + K_plus L (3 * x) ∧ T_plus^[L] x = T_plus^[L] (3 * x) := by
  have hT_even : T_plus (2 * x) = x := by
    unfold T_plus T_qb; rw [ite_eq_left (by omega)]; omega
  have hT_odd : T_plus (2 * x + 1) = 3 * x + 2 := by
    unfold T_plus T_qb; rw [ite_eq_right (by omega)]; omega
  have hK_even : K_plus (L + 1) (2 * x) = K_plus L x := by
    rw [show L + 1 = 1 + L by omega, K_plus_add_w289]
    have hK1 : K_plus 1 (2 * x) = 0 := by unfold K_plus K_qb isOddBit; simp
    rw [hK1, zero_add, Function.iterate_one, hT_even]
  have hK_odd : K_plus (L + 1) (2 * x + 1) = 1 + K_plus L (3 * x + 2) := by
    rw [show L + 1 = 1 + L by omega, K_plus_add_w289]
    have hK1 : K_plus 1 (2 * x + 1) = 1 := by
      unfold K_plus K_qb isOddBit; simp
    rw [hK1, Function.iterate_one, hT_odd]
  have hI_even : T_plus^[L + 1] (2 * x) = T_plus^[L] x := by
    rw [Function.iterate_succ_apply, hT_even]
  have hI_odd : T_plus^[L + 1] (2 * x + 1) = T_plus^[L] (3 * x + 2) := by
    rw [Function.iterate_succ_apply, hT_odd]
  rcases h1 with ⟨hK1, hI1⟩
  rcases h2 with ⟨hK2, hI2⟩
  change K_plus (L + 1) (2 * x) = K_plus (L + 1) (2 * x + 1) at hK1
  change T_plus^[L + 1] (2 * x) = T_plus^[L + 1] (2 * x + 1) at hI1
  change K_plus L (3 * x) = K_plus L (3 * x + 2) at hK2
  change T_plus^[L] (3 * x) = T_plus^[L] (3 * x + 2) at hI2
  rw [hK_even, hK_odd, ← hK2] at hK1
  rw [hI_even, hI_odd, ← hI2] at hI1
  exact ⟨hK1, hI1⟩

private lemma TqIter3_ge_div_two_pow (L n : ℕ) : n ≤ 2 ^ L * TqIter 3 L n := by
  induction L generalizing n with
  | zero => simp [TqIter]
  | succ L ih =>
    have h1 : n ≤ 2 * Tq 3 n := by unfold Tq; split_ifs <;> omega
    have h2 := ih (Tq 3 n)
    calc n ≤ 2 * Tq 3 n := h1
      _ ≤ 2 * (2 ^ L * TqIter 3 L (Tq 3 n)) := Nat.mul_le_mul_left 2 h2
      _ = 2 ^ (L + 1) * TqIter 3 (L + 1) n := by rw [pow_succ', mul_assoc]; rfl

private lemma TqIter3_le_two_pow_mul (L n : ℕ) : TqIter 3 L n ≤ 2 ^ L * (n + 1) := by
  induction L generalizing n with
  | zero => simp [TqIter]
  | succ L ih =>
    have h1 : Tq 3 n + 1 ≤ 2 * (n + 1) := by unfold Tq; split_ifs <;> omega
    calc TqIter 3 (L + 1) n = TqIter 3 L (Tq 3 n) := rfl
      _ ≤ 2 ^ L * (Tq 3 n + 1) := ih (Tq 3 n)
      _ ≤ 2 ^ L * (2 * (n + 1)) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (L + 1) * (n + 1) := by rw [pow_succ]; ring

private lemma collatz_iter_of_TqIter (L n : ℕ) :
    Collatz.iter (L + oddCountTq 3 L n) n = TqIter 3 L n := by
  induction L generalizing n with
  | zero => simp [Collatz.iter, TqIter, oddCountTq]
  | succ L ih =>
    change Collatz.iter (L + 1 + ((if n % 2 = 1 then 1 else 0) + oddCountTq 3 L (Tq 3 n))) n = TqIter 3 L (Tq 3 n)
    by_cases hodd : n % 2 = 1
    · rw [ite_eq_left hodd, show L + 1 + (1 + oddCountTq 3 L (Tq 3 n)) = 2 + (L + oddCountTq 3 L (Tq 3 n)) by omega,
        collatz_iter_add_w289]
      have h2 : Collatz.iter 2 n = Tq 3 n := by
        simp only [Collatz.iter, Collatz.step, Tq, show ¬ n % 2 = 0 by omega, ↓reduceIte,
          show (3 * n + 1) % 2 = 0 by omega]
      rw [h2]; exact ih (Tq 3 n)
    · rw [ite_eq_right hodd, show L + 1 + (0 + oddCountTq 3 L (Tq 3 n)) = 1 + (L + oddCountTq 3 L (Tq 3 n)) by omega,
        collatz_iter_add_w289]
      have h1 : Collatz.iter 1 n = Tq 3 n := by
        simp only [Collatz.iter, Collatz.step, Tq, show n % 2 = 0 by omega, ↓reduceIte]
      rw [h1]; exact ih (Tq 3 n)

private lemma collatz_iter_ge_before_TqIter (L n : ℕ) (B : ℕ)
    (hge : ∀ l < L, B ≤ TqIter 3 l n) :
    ∀ t < L + oddCountTq 3 L n, B ≤ Collatz.iter t n := by
  induction L generalizing n with
  | zero => intro t ht; simp [oddCountTq] at ht
  | succ L ih =>
    intro t ht
    have h0 : B ≤ n := by simpa [TqIter] using hge 0 (Nat.succ_pos L)
    by_cases ht0 : t = 0
    · subst ht0; simpa [Collatz.iter] using h0
    · by_cases hodd : n % 2 = 1
      · by_cases ht1 : t = 1
        · subst ht1
          have hstep1 : Collatz.iter 1 n = 3 * n + 1 := by
            simp [Collatz.iter, Collatz.step, show ¬ n % 2 = 0 by omega]
          rw [hstep1]; omega
        · have ht2 : 2 ≤ t := by omega
          have h2 : Collatz.iter 2 n = Tq 3 n := by
            simp only [Collatz.iter, Collatz.step, Tq, show ¬ n % 2 = 0 by omega, ↓reduceIte,
              show (3 * n + 1) % 2 = 0 by omega]
          rw [show t = 2 + (t - 2) by omega, collatz_iter_add_w289, h2]
          apply ih (Tq 3 n) (fun l hl => hge (l + 1) (by omega)) (t - 2)
          have hodd_succ : oddCountTq 3 (L + 1) n = 1 + oddCountTq 3 L (Tq 3 n) := by
            change (if n % 2 = 1 then 1 else 0) + oddCountTq 3 L (Tq 3 n) = _; rw [ite_eq_left hodd]
          omega
      · have h1 : Collatz.iter 1 n = Tq 3 n := by
          simp only [Collatz.iter, Collatz.step, Tq, show n % 2 = 0 by omega, ↓reduceIte]
        rw [show t = 1 + (t - 1) by omega, collatz_iter_add_w289, h1]
        apply ih (Tq 3 n) (fun l hl => hge (l + 1) (by omega)) (t - 1)
        have hodd_succ : oddCountTq 3 (L + 1) n = oddCountTq 3 L (Tq 3 n) := by
          change (if n % 2 = 1 then 1 else 0) + oddCountTq 3 L (Tq 3 n) = _; rw [ite_eq_right hodd, zero_add]
        omega

/-! ### Pillar 1, Theorem 3: Exact Multivariate Jacobian Bitwise Hensel Independence -/

/-- Multivariate Jacobian matrix `(∂P_i / ∂X_j)(x)` over `ℤ`. -/
noncomputable def jacobianMat {r : ℕ} (P : Fin r → MvPolynomial (Fin r) ℤ) (x : Fin r → ℤ) :
    Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of (fun i j => MvPolynomial.eval x (MvPolynomial.pderiv j (P i)))

private lemma mvpoly_eval_congr_mod {r : ℕ} (p : MvPolynomial (Fin r) ℤ) {m : ℤ}
    {x y : Fin r → ℤ} (hxy : ∀ j, m ∣ (y j - x j)) :
    m ∣ (MvPolynomial.eval y p - MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq =>
    rw [map_add, map_add, show MvPolynomial.eval y p + MvPolynomial.eval y q -
        (MvPolynomial.eval x p + MvPolynomial.eval x q) =
        (MvPolynomial.eval y p - MvPolynomial.eval x p) +
        (MvPolynomial.eval y q - MvPolynomial.eval x q) by ring]
    exact dvd_add ihp ihq
  | mul_X p i ihp =>
    rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
    have hsplit : MvPolynomial.eval y p * y i - MvPolynomial.eval x p * x i =
        (MvPolynomial.eval y p - MvPolynomial.eval x p) * y i +
        MvPolynomial.eval x p * (y i - x i) := by ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_left ihp _) (dvd_mul_of_dvd_right (hxy i) _)

private lemma mvpoly_eval_add_mul_mod {r : ℕ} (p : MvPolynomial (Fin r) ℤ) (m : ℤ)
    (x h : Fin r → ℤ) :
    m ^ 2 ∣ (MvPolynomial.eval (fun j => x j + m * h j) p -
      (MvPolynomial.eval x p + m * ∑ j : Fin r, MvPolynomial.eval x (MvPolynomial.pderiv j p) * h j)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq =>
    have hsum : ∑ j : Fin r, MvPolynomial.eval x (MvPolynomial.pderiv j (p + q)) * h j =
        (∑ j : Fin r, MvPolynomial.eval x (MvPolynomial.pderiv j p) * h j) +
        (∑ j : Fin r, MvPolynomial.eval x (MvPolynomial.pderiv j q) * h j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_add, map_add, add_mul]
    rw [map_add, map_add, hsum]
    have hsplit : MvPolynomial.eval (fun j => x j + m * h j) p + MvPolynomial.eval (fun j => x j + m * h j) q -
        (MvPolynomial.eval x p + MvPolynomial.eval x q +
          m * ((∑ j, MvPolynomial.eval x (MvPolynomial.pderiv j p) * h j) +
               (∑ j, MvPolynomial.eval x (MvPolynomial.pderiv j q) * h j))) =
        (MvPolynomial.eval (fun j => x j + m * h j) p -
          (MvPolynomial.eval x p + m * ∑ j, MvPolynomial.eval x (MvPolynomial.pderiv j p) * h j)) +
        (MvPolynomial.eval (fun j => x j + m * h j) q -
          (MvPolynomial.eval x q + m * ∑ j, MvPolynomial.eval x (MvPolynomial.pderiv j q) * h j)) := by ring
    rw [hsplit]; exact dvd_add ihp ihq
  | mul_X p i ihp =>
    obtain ⟨Q, hQ⟩ := ihp
    set D : ℤ := ∑ j : Fin r, MvPolynomial.eval x (MvPolynomial.pderiv j p) * h j
    have hA : MvPolynomial.eval (fun j => x j + m * h j) p =
        MvPolynomial.eval x p + m * D + m ^ 2 * Q := by linarith
    have hsum : ∑ j : Fin r, MvPolynomial.eval x (MvPolynomial.pderiv j (p * MvPolynomial.X i)) * h j =
        D * x i + MvPolynomial.eval x p * h i := by
      have hterm : ∀ j : Fin r,
          MvPolynomial.eval x (MvPolynomial.pderiv j (p * MvPolynomial.X i)) * h j =
            MvPolynomial.eval x (MvPolynomial.pderiv j p) * h j * x i +
            if j = i then MvPolynomial.eval x p * h i else 0 := by
        intro j
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, map_mul,
          MvPolynomial.eval_X]
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte, Pi.single_eq_same, map_one, mul_one]; ring
        · rw [ite_eq_right hji, Pi.single_eq_of_ne (Ne.symm hji), map_zero, mul_zero, add_zero]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq']
      simp [D]
    rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, hA, hsum]
    refine ⟨D * h i + Q * (x i + m * h i), ?_⟩
    ring

private lemma w_plus_bits_injective (L : ℕ) {r₁ r₂ : ℕ} (h₁ : r₁ < 2 ^ L) (h₂ : r₂ < 2 ^ L)
    (heq : ∀ j < L, w_plus j (r₁ : ℤ) = w_plus j (r₂ : ℤ)) : r₁ = r₂ := by
  induction L generalizing r₁ r₂ with
  | zero => omega
  | succ L ih =>
    have h0 : r₁ % 2 = r₂ % 2 := by
      have hw0 := heq 0 (Nat.succ_pos L)
      unfold w_plus at hw0; simp only [Function.iterate_zero, id_eq] at hw0
      rw [isOddBit_nat, isOddBit_nat] at hw0
      split_ifs at hw0 <;> omega
    set k₁ := r₁ / 2; set k₂ := r₂ / 2
    have hk₁ : k₁ < 2 ^ L := by rw [pow_succ'] at h₁; omega
    have hk₂ : k₂ < 2 ^ L := by rw [pow_succ'] at h₂; omega
    have hT_eq : ∀ j < L, w_plus j ((Tq 3 r₁ % 2 ^ L : ℕ) : ℤ) = w_plus j ((Tq 3 r₂ % 2 ^ L : ℕ) : ℤ) := by
      intro j hj
      have hdiv1 : (Tq 3 r₁ : ℤ) = 2 ^ L * ((Tq 3 r₁ / 2 ^ L : ℕ) : ℤ) + ((Tq 3 r₁ % 2 ^ L : ℕ) : ℤ) := by
        have := Nat.div_add_mod (Tq 3 r₁) (2 ^ L); exact_mod_cast this.symm
      have hdiv2 : (Tq 3 r₂ : ℤ) = 2 ^ L * ((Tq 3 r₂ / 2 ^ L : ℕ) : ℤ) + ((Tq 3 r₂ % 2 ^ L : ℕ) : ℤ) := by
        have := Nat.div_add_mod (Tq 3 r₂) (2 ^ L); exact_mod_cast this.symm
      have hwj := heq (j + 1) (by omega)
      unfold w_plus at hwj
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, T_plus_nat_eq_Tq, T_plus_nat_eq_Tq] at hwj
      change w_plus j (Tq 3 r₁ : ℤ) = w_plus j (Tq 3 r₂ : ℤ) at hwj
      rw [hdiv1, hdiv2, w_plus_periodic_w289 hj, w_plus_periodic_w289 hj] at hwj
      exact hwj
    have hTq_mod : Tq 3 r₁ % 2 ^ L = Tq 3 r₂ % 2 ^ L :=
      ih (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)) hT_eq
    have hk_eq : k₁ = k₂ := by
      unfold Tq at hTq_mod
      by_cases hev : r₁ % 2 = 0
      · have hev2 : r₂ % 2 = 0 := by omega
        rw [ite_eq_left hev, ite_eq_left hev2] at hTq_mod
        change k₁ % 2 ^ L = k₂ % 2 ^ L at hTq_mod
        rwa [Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] at hTq_mod
      · have hev2 : ¬ r₂ % 2 = 0 := by omega
        rw [ite_eq_right hev, ite_eq_right hev2] at hTq_mod
        have h1 : (3 * r₁ + 1) / 2 = 3 * k₁ + 2 := by dsimp only [k₁]; omega
        have h2 : (3 * r₂ + 1) / 2 = 3 * k₂ + 2 := by dsimp only [k₂]; omega
        rw [h1, h2] at hTq_mod
        have hmeq : 3 * k₁ + 2 ≡ 3 * k₂ + 2 [MOD 2 ^ L] := hTq_mod
        have hmeq3 : 3 * k₁ ≡ 3 * k₂ [MOD 2 ^ L] := Nat.ModEq.add_right_cancel' 2 hmeq
        have hcop3 : Nat.Coprime 3 (2 ^ L) := (by decide : Nat.Coprime 3 2).pow_right L
        have hmeqk : k₁ ≡ k₂ [MOD 2 ^ L] := Nat.ModEq.cancel_left_of_coprime hcop3.symm hmeq3
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] at hmeqk
    dsimp only [k₁, k₂] at hk_eq; omega

private lemma w_plus_bits_bijective (L : ℕ) :
    Function.Bijective (fun r : Fin (2 ^ L) => fun j : Fin L =>
      (⟨w_plus j.val (r.val : ℤ), isOddBit_lt_two_w289 _⟩ : Fin 2)) := by
  have hinj : Function.Injective (fun r : Fin (2 ^ L) => fun j : Fin L =>
      (⟨w_plus j.val (r.val : ℤ), isOddBit_lt_two_w289 _⟩ : Fin 2)) := by
    intro r₁ r₂ h
    ext
    refine w_plus_bits_injective L r₁.isLt r₂.isLt fun j hj => ?_
    exact congrArg Fin.val (congrFun h ⟨j, hj⟩)
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩

/-- **Pillar 1, Theorem 3 (`theorem_multivariate_jacobian_bitwise_hensel_independence`, `Wave 288C Thm 3A`):**
For ANY `r : ℕ`, ANY polynomial map `P : Fin r → MvPolynomial (Fin r) ℤ`, ANY `v, L : ℕ` with
`2 * v + 1 < L`, and ANY center `x₀ : Fin r → ℕ` (`∀ j, x₀ j < 2 ^ (v + 1)`) with exact `2`-adic
Jacobian determinant valuation `v₂(det DP(x₀)) = v`, ALL `r * (L - (2 * v + 1))` tail parity bits
`(w_{2v+1}(P_i(x)), ..., w_{L-1}(P_i(x)))_{i : Fin r}` are **exact uniform i.i.d. Bernoulli(1/2)**
on the ball `x ≡ x₀ (mod 2^(v+1))` in `(Fin (2^L))^r`: every target bit-matrix
`β : Fin r → Fin (L - (2 * v + 1)) → Fin 2` is hit with **exact multiplicity `2 ^ (r * v)`**! -/
theorem theorem_multivariate_jacobian_bitwise_hensel_independence
    (r : ℕ) (P : Fin r → MvPolynomial (Fin r) ℤ) (v L : ℕ) (x₀ : Fin r → ℕ)
    (hvL : 2 * v + 1 < L) (hx₀ : ∀ j : Fin r, x₀ j < 2 ^ (v + 1))
    (hdvd : (2 ^ v : ℤ) ∣ (jacobianMat P (fun j => (x₀ j : ℤ))).det)
    (hndvd : ¬ ((2 ^ (v + 1) : ℤ) ∣ (jacobianMat P (fun j => (x₀ j : ℤ))).det)) :
    ∀ β : Fin r → Fin (L - (2 * v + 1)) → Fin 2,
      (Finset.univ.filter (fun x : Fin r → Fin (2 ^ L) =>
        (∀ j : Fin r, (x j).val % 2 ^ (v + 1) = x₀ j) ∧
        (∀ (i : Fin r) (k : Fin (L - (2 * v + 1))),
          w_plus (2 * v + 1 + k.val) (MvPolynomial.eval (fun j => ((x j).val : ℤ)) (P i)) = (β i k).val))).card =
        2 ^ (r * v) := by
  let ball : Finset (Fin r → Fin (2 ^ L)) :=
    Finset.univ.filter (fun x => ∀ j : Fin r, (x j).val % 2 ^ (v + 1) = x₀ j)
  let evalP : (Fin r → Fin (2 ^ L)) → Fin r → ℤ :=
    fun x i => MvPolynomial.eval (fun j => ((x j).val : ℤ)) (P i)
  let S : (Fin r → ℤ) → ℕ :=
    fun w => (ball.filter (fun x => ∀ i : Fin r, (2 ^ L : ℤ) ∣ (evalP x i - w i))).card
  -- Step 1: Exact `2`-adic factorization `det(DP(x₀)) = 2^v * u₀` with `u₀` odd, so `det ≡ 2^v (mod 2^(v+1))`.
  set M₀ : Matrix (Fin r) (Fin r) ℤ := jacobianMat P (fun j => (x₀ j : ℤ))
  have hdet_mod : (2 ^ (v + 1) : ℤ) ∣ (M₀.det - (2 ^ v : ℤ)) := by
    obtain ⟨u₀, hu₀⟩ := hdvd
    have hu₀_odd : u₀ % 2 = 1 := by
      by_contra hne
      have h2u : (2 : ℤ) ∣ u₀ := Int.dvd_of_emod_eq_zero (by omega)
      obtain ⟨u₁, hu₁⟩ := h2u
      apply hndvd
      refine ⟨u₁, ?_⟩
      rw [hu₀, hu₁, pow_succ]; ring
    refine ⟨(u₀ - 1) / 2, ?_⟩
    have h2 : 2 * ((u₀ - 1) / 2) = u₀ - 1 := by omega
    rw [hu₀, pow_succ, mul_assoc, h2]; ring
  -- Step 2: Downward induction on `k` from `L` down to `2 * v + 1`:
  -- `S w₁ = S w₂` whenever `∀ i, 2^k ∣ (w₂ i - w₁ i)`!
  have hconst_down : ∀ d : ℕ, d ≤ L - (2 * v + 1) →
      ∀ w₁ w₂ : Fin r → ℤ,
        (∀ i : Fin r, (2 ^ (L - d) : ℤ) ∣ (w₂ i - w₁ i)) → S w₁ = S w₂ := by
    intro d
    induction d with
    | zero =>
      intro _ w₁ w₂ hdiv
      simp only [Nat.sub_zero] at hdiv
      dsimp only [S]
      congr 1; ext x
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _; constructor <;> intro hx i
      · have := dvd_sub (hx i) (hdiv i)
        simpa [show evalP x i - w₁ i - (w₂ i - w₁ i) = evalP x i - w₂ i by ring] using this
      · have := dvd_add (hx i) (hdiv i)
        simpa [show evalP x i - w₂ i + (w₂ i - w₁ i) = evalP x i - w₁ i by ring] using this
    | succ d ih =>
      intro hd_le w₁ w₂ hdiv
      set k := L - (d + 1)
      have hk_ge : 2 * v + 1 ≤ k := by dsimp only [k]; omega
      have hk_lt : k < L := by dsimp only [k]; omega
      have hLd : L - d = k + 1 := by dsimp only [k]; omega
      have hih : ∀ u₁ u₂ : Fin r → ℤ, (∀ i, (2 ^ (k + 1) : ℤ) ∣ (u₂ i - u₁ i)) → S u₁ = S u₂ := by
        have h := ih (by omega); rwa [hLd] at h
      -- Express `N_{k+1}(w) = 2^(r * (L - (k + 1))) * S w` via fiber decomposition over `Fin r → Fin (2^(L - (k+1)))`:
      have hN_eq : ∀ w : Fin r → ℤ,
          (ball.filter (fun x => ∀ i : Fin r, (2 ^ (k + 1) : ℤ) ∣ (evalP x i - w i))).card =
            2 ^ (r * (L - (k + 1))) * S w := by
        intro w
        set m := L - (k + 1)
        let fiber : (Fin r → Fin (2 ^ m)) → Finset (Fin r → Fin (2 ^ L)) :=
          fun u => ball.filter (fun x => ∀ i : Fin r,
            (2 ^ L : ℤ) ∣ (evalP x i - (w i + (2 ^ (k + 1) : ℤ) * ((u i).val : ℤ))))
        have hbiU : ball.filter (fun x => ∀ i : Fin r, (2 ^ (k + 1) : ℤ) ∣ (evalP x i - w i)) =
            Finset.univ.biUnion fiber := by
          ext x; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, fiber]
          constructor
          · rintro ⟨hxb, hxdiv⟩
            have hu_ex : ∀ i : Fin r, ∃ u : Fin (2 ^ m),
                (2 ^ L : ℤ) ∣ (evalP x i - (w i + (2 ^ (k + 1) : ℤ) * (u.val : ℤ))) := by
              intro i
              obtain ⟨q, hq⟩ := hxdiv i
              have h2m_pos : (0 : ℤ) < (2 ^ m : ℤ) := by positivity
              have hrem_nn : 0 ≤ q % (2 ^ m : ℤ) := Int.emod_nonneg q h2m_pos.ne'
              have hrem_lt : (q % (2 ^ m : ℤ)).toNat < 2 ^ m := by
                exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hrem_nn]; exact Int.emod_lt_of_pos q h2m_pos)
              refine ⟨⟨(q % (2 ^ m : ℤ)).toNat, hrem_lt⟩, q / (2 ^ m : ℤ), ?_⟩
              have hq_split : q = (2 ^ m : ℤ) * (q / (2 ^ m : ℤ)) + ((q % (2 ^ m : ℤ)).toNat : ℤ) := by
                have h1 := Int.mul_ediv_add_emod q (2 ^ m : ℤ)
                have h2 : ((q % (2 ^ m : ℤ)).toNat : ℤ) = q % (2 ^ m : ℤ) := Int.toNat_of_nonneg hrem_nn
                linarith
              have hpow : (2 ^ L : ℤ) = (2 ^ (k + 1) : ℤ) * (2 ^ m : ℤ) := by
                rw [← pow_add, show k + 1 + m = L by dsimp only [m]; omega]
              have hval : (⟨(q % (2 ^ m : ℤ)).toNat, hrem_lt⟩ : Fin (2 ^ m)).val = (q % (2 ^ m : ℤ)).toNat := rfl
              rw [hval, hpow]; linear_combination hq + (2 ^ (k + 1) : ℤ) * hq_split
            refine ⟨fun i => Classical.choose (hu_ex i), hxb, fun i => Classical.choose_spec (hu_ex i)⟩
          · rintro ⟨u, hxb, hxu⟩
            refine ⟨hxb, fun i => ?_⟩
            have hpow : (2 ^ (k + 1) : ℤ) ∣ (2 ^ L : ℤ) := pow_dvd_pow 2 (by omega)
            have h1 : (2 ^ (k + 1) : ℤ) ∣ (evalP x i - (w i + (2 ^ (k + 1) : ℤ) * ((u i).val : ℤ))) :=
              dvd_trans hpow (hxu i)
            have h2 : (2 ^ (k + 1) : ℤ) ∣ ((2 ^ (k + 1) : ℤ) * ((u i).val : ℤ)) := dvd_mul_right _ _
            simpa [show evalP x i - (w i + (2 ^ (k + 1) : ℤ) * ((u i).val : ℤ)) +
                (2 ^ (k + 1) : ℤ) * ((u i).val : ℤ) = evalP x i - w i by ring] using dvd_add h1 h2
        have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin r → Fin (2 ^ m))) : Set (Fin r → Fin (2 ^ m))) fiber := by
          intro u₁ _ u₂ _ hne
          change Disjoint (fiber u₁) (fiber u₂)
          rw [Finset.disjoint_left]; intro x hx₁ hx₂
          apply hne; funext i
          have h1 := (Finset.mem_filter.mp hx₁).2 i
          have h2 := (Finset.mem_filter.mp hx₂).2 i
          have hsub := dvd_sub h2 h1
          have hpow : (2 ^ L : ℤ) = (2 ^ (k + 1) : ℤ) * (2 ^ m : ℤ) := by
            rw [← pow_add, show k + 1 + m = L by dsimp only [m]; omega]
          have hdiff : evalP x i - (w i + (2 ^ (k + 1) : ℤ) * ((u₂ i).val : ℤ)) -
              (evalP x i - (w i + (2 ^ (k + 1) : ℤ) * ((u₁ i).val : ℤ))) =
              (2 ^ (k + 1) : ℤ) * (((u₁ i).val : ℤ) - ((u₂ i).val : ℤ)) := by ring
          rw [hdiff, hpow] at hsub
          have hdvd_m : (2 ^ m : ℤ) ∣ (((u₁ i).val : ℤ) - ((u₂ i).val : ℤ)) :=
            (mul_dvd_mul_iff_left (by positivity : (2 ^ (k + 1) : ℤ) ≠ 0)).mp hsub
          have hlt1 := (u₁ i).isLt; have hlt2 := (u₂ i).isLt
          obtain ⟨q, hq⟩ := hdvd_m
          have hq0 : q = 0 := by nlinarith
          have heqZ : ((u₁ i).val : ℤ) = ((u₂ i).val : ℤ) := by rw [hq0, mul_zero] at hq; linarith
          ext; exact_mod_cast heqZ
        rw [hbiU, Finset.card_biUnion hdisj]
        have hcard_u : ∀ u : Fin r → Fin (2 ^ m), (fiber u).card = S w := fun u =>
          hih (fun i => w i + (2 ^ (k + 1) : ℤ) * ((u i).val : ℤ)) w
            (fun i => ⟨-((u i).val : ℤ), by ring⟩)
        simp_rw [hcard_u, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          smul_eq_mul, ← pow_mul, mul_comm m r]
      -- Constant translation bijection `Ψ` between `N_{k+1}(w₁)` and `N_{k+1}(w₂)`:
      have he_ex : ∀ i : Fin r, ∃ e : ℤ, w₂ i - w₁ i = (2 ^ k : ℤ) * e := fun i => hdiv i
      let e : Fin r → ℤ := fun i => Classical.choose (he_ex i)
      have he_spec : ∀ i : Fin r, w₂ i - w₁ i = (2 ^ k : ℤ) * e i := fun i => Classical.choose_spec (he_ex i)
      let shift : Fin r → ℤ := fun j => ∑ i : Fin r, M₀.adjugate j i * e i
      have h2L_pos : (0 : ℤ) < (2 ^ L : ℤ) := by positivity
      let Ψ : (Fin r → Fin (2 ^ L)) → (Fin r → Fin (2 ^ L)) := fun x j =>
        ⟨((((x j).val : ℤ) + (2 ^ (k - v) : ℤ) * shift j) % (2 ^ L : ℤ)).toNat,
          Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h2L_pos.ne')]; exact Int.emod_lt_of_pos _ h2L_pos)⟩
      let Ψ_inv : (Fin r → Fin (2 ^ L)) → (Fin r → Fin (2 ^ L)) := fun y j =>
        ⟨((((y j).val : ℤ) - (2 ^ (k - v) : ℤ) * shift j) % (2 ^ L : ℤ)).toNat,
          Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h2L_pos.ne')]; exact Int.emod_lt_of_pos _ h2L_pos)⟩
      have hΨ_val : ∀ x j, (((Ψ x j).val : ℤ)) = (((x j).val : ℤ) + (2 ^ (k - v) : ℤ) * shift j) % (2 ^ L : ℤ) := by
        intro x j; dsimp only [Ψ]
        exact Int.toNat_of_nonneg (Int.emod_nonneg _ h2L_pos.ne')
      have hΨinv_val : ∀ y j, (((Ψ_inv y j).val : ℤ)) = (((y j).val : ℤ) - (2 ^ (k - v) : ℤ) * shift j) % (2 ^ L : ℤ) := by
        intro y j; dsimp only [Ψ_inv]
        exact Int.toNat_of_nonneg (Int.emod_nonneg _ h2L_pos.ne')
      have hΨ_left_inv : ∀ x, Ψ_inv (Ψ x) = x := by
        intro x; funext j; ext
        have h1 : (((Ψ_inv (Ψ x) j).val : ℤ)) = ((x j).val : ℤ) := by
          rw [hΨinv_val, hΨ_val, Int.sub_emod, Int.emod_emod, ← Int.sub_emod,
            show ((x j).val : ℤ) + (2 ^ (k - v) : ℤ) * shift j - (2 ^ (k - v) : ℤ) * shift j = ((x j).val : ℤ) by ring]
          exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast (x j).isLt)
        exact_mod_cast h1
      have hΨ_right_inv : ∀ y, Ψ (Ψ_inv y) = y := by
        intro y; funext j; ext
        have h1 : (((Ψ (Ψ_inv y) j).val : ℤ)) = ((y j).val : ℤ) := by
          rw [hΨ_val, hΨinv_val, Int.add_emod, Int.emod_emod, ← Int.add_emod,
            show ((y j).val : ℤ) - (2 ^ (k - v) : ℤ) * shift j + (2 ^ (k - v) : ℤ) * shift j = ((y j).val : ℤ) by ring]
          exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast (y j).isLt)
        exact_mod_cast h1
      have hΨ_ball : ∀ x, x ∈ ball → Ψ x ∈ ball := by
        intro x hx
        simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        intro j
        have hdiv : (2 ^ (v + 1) : ℤ) ∣ (((Ψ x j).val : ℤ) - ((x j).val : ℤ)) := by
          rw [hΨ_val]
          have h1 : (2 ^ L : ℤ) ∣ (((x j).val : ℤ) + (2 ^ (k - v) : ℤ) * shift j -
              (((x j).val : ℤ) + (2 ^ (k - v) : ℤ) * shift j) % (2 ^ L : ℤ)) := by
            refine ⟨(((x j).val : ℤ) + (2 ^ (k - v) : ℤ) * shift j) / (2 ^ L : ℤ), ?_⟩
            linarith [Int.mul_ediv_add_emod (((x j).val : ℤ) + (2 ^ (k - v) : ℤ) * shift j) (2 ^ L : ℤ)]
          have h2 : (2 ^ (v + 1) : ℤ) ∣ (2 ^ L : ℤ) := pow_dvd_pow 2 (by omega)
          have h3 : (2 ^ (v + 1) : ℤ) ∣ ((2 ^ (k - v) : ℤ) * shift j) :=
            dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
          have h4 := dvd_sub h3 (dvd_trans h2 h1)
          simpa [show (2 ^ (k - v) : ℤ) * shift j -
              (((x j).val : ℤ) + (2 ^ (k - v) : ℤ) * shift j -
                (((x j).val : ℤ) + (2 ^ (k - v) : ℤ) * shift j) % (2 ^ L : ℤ)) =
              (((x j).val : ℤ) + (2 ^ (k - v) : ℤ) * shift j) % (2 ^ L : ℤ) - ((x j).val : ℤ) by ring] using h4
        have hmodZ : (((Ψ x j).val : ℤ)) % (2 ^ (v + 1) : ℤ) = ((x j).val : ℤ) % (2 ^ (v + 1) : ℤ) := by
          obtain ⟨q, hq⟩ := hdiv
          rw [show ((Ψ x j).val : ℤ) = ((x j).val : ℤ) + (2 ^ (v + 1) : ℤ) * q by linarith]
          exact Int.add_mul_emod_self_left _ _ _
        have hmodN : (Ψ x j).val % 2 ^ (v + 1) = (x j).val % 2 ^ (v + 1) := by exact_mod_cast hmodZ
        rw [hmodN, hx j]
      have hΨinv_ball : ∀ y, y ∈ ball → Ψ_inv y ∈ ball := by
        intro y hy
        simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        intro j
        have hdiv : (2 ^ (v + 1) : ℤ) ∣ (((Ψ_inv y j).val : ℤ) - ((y j).val : ℤ)) := by
          rw [hΨinv_val]
          have h1 : (2 ^ L : ℤ) ∣ (((y j).val : ℤ) - (2 ^ (k - v) : ℤ) * shift j -
              (((y j).val : ℤ) - (2 ^ (k - v) : ℤ) * shift j) % (2 ^ L : ℤ)) := by
            refine ⟨(((y j).val : ℤ) - (2 ^ (k - v) : ℤ) * shift j) / (2 ^ L : ℤ), ?_⟩
            linarith [Int.mul_ediv_add_emod (((y j).val : ℤ) - (2 ^ (k - v) : ℤ) * shift j) (2 ^ L : ℤ)]
          have h2 : (2 ^ (v + 1) : ℤ) ∣ (2 ^ L : ℤ) := pow_dvd_pow 2 (by omega)
          have h3 : (2 ^ (v + 1) : ℤ) ∣ (-((2 ^ (k - v) : ℤ) * shift j)) :=
            dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _)
          have h4 := dvd_sub h3 (dvd_trans h2 h1)
          simpa [show -((2 ^ (k - v) : ℤ) * shift j) -
              (((y j).val : ℤ) - (2 ^ (k - v) : ℤ) * shift j -
                (((y j).val : ℤ) - (2 ^ (k - v) : ℤ) * shift j) % (2 ^ L : ℤ)) =
              (((y j).val : ℤ) - (2 ^ (k - v) : ℤ) * shift j) % (2 ^ L : ℤ) - ((y j).val : ℤ) by ring] using h4
        have hmodZ : (((Ψ_inv y j).val : ℤ)) % (2 ^ (v + 1) : ℤ) = ((y j).val : ℤ) % (2 ^ (v + 1) : ℤ) := by
          obtain ⟨q, hq⟩ := hdiv
          rw [show ((Ψ_inv y j).val : ℤ) = ((y j).val : ℤ) + (2 ^ (v + 1) : ℤ) * q by linarith]
          exact Int.add_mul_emod_self_left _ _ _
        have hmodN : (Ψ_inv y j).val % 2 ^ (v + 1) = (y j).val % 2 ^ (v + 1) := by exact_mod_cast hmodZ
        rw [hmodN, hy j]
      -- Core Jacobian Taylor congruence: `P_i(Ψ x) ≡ P_i(x) + (w₂ i - w₁ i) (mod 2^(k+1))` for all `x ∈ ball`!
      have hΨ_eval : ∀ x ∈ ball, ∀ i : Fin r,
          (2 ^ (k + 1) : ℤ) ∣ (evalP (Ψ x) i - (evalP x i + (w₂ i - w₁ i))) := by
        intro x hx i
        have hx_mod : ∀ j : Fin r, (2 ^ (v + 1) : ℤ) ∣ (((x j).val : ℤ) - (x₀ j : ℤ)) := by
          intro j
          have hm : (x j).val % 2 ^ (v + 1) = x₀ j := (Finset.mem_filter.mp hx).2 j
          refine ⟨((x j).val / 2 ^ (v + 1) : ℕ), ?_⟩
          have hnat := Nat.div_add_mod (x j).val (2 ^ (v + 1))
          rw [hm] at hnat
          have hz : (2 ^ (v + 1) : ℤ) * (((x j).val / 2 ^ (v + 1) : ℕ) : ℤ) + (x₀ j : ℤ) = ((x j).val : ℤ) := by
            exact_mod_cast hnat
          linarith
        -- Step A: Replace `Ψ x` by unreduced `x + 2^(k - v) * shift` mod `2^L` (hence mod `2^(k+1)`):
        have hstepA : (2 ^ (k + 1) : ℤ) ∣
            (evalP (Ψ x) i - MvPolynomial.eval (fun j => ((x j).val : ℤ) + (2 ^ (k - v) : ℤ) * shift j) (P i)) := by
          refine dvd_trans (pow_dvd_pow 2 (by omega) : (2 ^ (k + 1) : ℤ) ∣ (2 ^ L : ℤ)) ?_
          refine mvpoly_eval_congr_mod (P i) fun j => ?_
          rw [hΨ_val]
          refine ⟨-((((x j).val : ℤ) + (2 ^ (k - v) : ℤ) * shift j) / (2 ^ L : ℤ)), ?_⟩
          linarith [Int.mul_ediv_add_emod (((x j).val : ℤ) + (2 ^ (k - v) : ℤ) * shift j) (2 ^ L : ℤ)]
        -- Step B: Multivariate Taylor mod `(2^(k - v))^2` (divisible by `2^(k + 1)` since `2*(k - v) ≥ k + 1`):
        have hstepB : (2 ^ (k + 1) : ℤ) ∣
            (MvPolynomial.eval (fun j => ((x j).val : ℤ) + (2 ^ (k - v) : ℤ) * shift j) (P i) -
              (evalP x i + (2 ^ (k - v) : ℤ) * ∑ j : Fin r,
                MvPolynomial.eval (fun t => ((x t).val : ℤ)) (MvPolynomial.pderiv j (P i)) * shift j)) := by
          have h2kv : (2 ^ (k + 1) : ℤ) ∣ ((2 ^ (k - v) : ℤ) ^ 2) := by
            rw [← pow_mul]; exact pow_dvd_pow 2 (by omega)
          exact dvd_trans h2kv (mvpoly_eval_add_mul_mod (P i) (2 ^ (k - v)) (fun t => ((x t).val : ℤ)) shift)
        -- Step C: Replace `DP(x)` by `M₀ = DP(x₀)` mod `2^(v+1)` and apply `M₀ * adj(M₀) = det(M₀) • I`:
        have hmat_id : ∑ j : Fin r, M₀ i j * shift j = M₀.det * e i := by
          have h1 : ∑ j : Fin r, M₀ i j * shift j = (M₀ * M₀.adjugate).mulVec e i := by
            simp only [shift, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => by ring
          rw [h1, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
        have hstepC_inner : (2 ^ (v + 1) : ℤ) ∣
            ((∑ j : Fin r, MvPolynomial.eval (fun t => ((x t).val : ℤ)) (MvPolynomial.pderiv j (P i)) * shift j) -
              (2 ^ v : ℤ) * e i) := by
          have h1 : (2 ^ (v + 1) : ℤ) ∣
              ((∑ j : Fin r, MvPolynomial.eval (fun t => ((x t).val : ℤ)) (MvPolynomial.pderiv j (P i)) * shift j) -
                (∑ j : Fin r, M₀ i j * shift j)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.dvd_sum fun j _ => ?_
            rw [← sub_mul]
            exact dvd_mul_of_dvd_left (mvpoly_eval_congr_mod (MvPolynomial.pderiv j (P i)) hx_mod) _
          have h2 : (2 ^ (v + 1) : ℤ) ∣ (M₀.det * e i - (2 ^ v : ℤ) * e i) := by
            rw [← sub_mul]; exact dvd_mul_of_dvd_left hdet_mod _
          rw [hmat_id] at h1
          simpa [sub_add_sub_cancel] using dvd_add h1 h2
        have hstepC : (2 ^ (k + 1) : ℤ) ∣
            ((2 ^ (k - v) : ℤ) * (∑ j : Fin r,
              MvPolynomial.eval (fun t => ((x t).val : ℤ)) (MvPolynomial.pderiv j (P i)) * shift j) -
              (w₂ i - w₁ i)) := by
          have hpow1 : (2 ^ (k + 1) : ℤ) = (2 ^ (k - v) : ℤ) * (2 ^ (v + 1) : ℤ) := by
            rw [← pow_add, show (k - v) + (v + 1) = k + 1 by omega]
          have hpow2 : (2 ^ k : ℤ) = (2 ^ (k - v) : ℤ) * (2 ^ v : ℤ) := by
            rw [← pow_add, show (k - v) + v = k by omega]
          rw [he_spec i, hpow1, hpow2, show (2 ^ (k - v) : ℤ) * (∑ j, MvPolynomial.eval (fun t => ((x t).val : ℤ))
              (MvPolynomial.pderiv j (P i)) * shift j) - (2 ^ (k - v) : ℤ) * (2 ^ v : ℤ) * e i =
              (2 ^ (k - v) : ℤ) * ((∑ j, MvPolynomial.eval (fun t => ((x t).val : ℤ))
              (MvPolynomial.pderiv j (P i)) * shift j) - (2 ^ v : ℤ) * e i) by ring]
          exact mul_dvd_mul_left _ hstepC_inner
        have htot := dvd_add (dvd_add hstepA hstepB) hstepC
        have halg : (evalP (Ψ x) i - MvPolynomial.eval (fun j => ((x j).val : ℤ) + (2 ^ (k - v) : ℤ) * shift j) (P i)) +
            (MvPolynomial.eval (fun j => ((x j).val : ℤ) + (2 ^ (k - v) : ℤ) * shift j) (P i) -
              (evalP x i + (2 ^ (k - v) : ℤ) * ∑ j : Fin r,
                MvPolynomial.eval (fun t => ((x t).val : ℤ)) (MvPolynomial.pderiv j (P i)) * shift j)) +
            ((2 ^ (k - v) : ℤ) * (∑ j : Fin r,
              MvPolynomial.eval (fun t => ((x t).val : ℤ)) (MvPolynomial.pderiv j (P i)) * shift j) -
              (w₂ i - w₁ i)) =
            evalP (Ψ x) i - (evalP x i + (w₂ i - w₁ i)) := by ring
        rwa [halg] at htot
      have hN_eq_w1w2 :
          (ball.filter (fun x => ∀ i : Fin r, (2 ^ (k + 1) : ℤ) ∣ (evalP x i - w₁ i))).card =
          (ball.filter (fun x => ∀ i : Fin r, (2 ^ (k + 1) : ℤ) ∣ (evalP x i - w₂ i))).card := by
        refine Finset.card_bij (fun x _ => Ψ x) ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxb, hxdiv⟩
          refine Finset.mem_filter.mpr ⟨hΨ_ball x hxb, fun i => ?_⟩
          have h := dvd_add (hΨ_eval x hxb i) (hxdiv i)
          simpa [show evalP (Ψ x) i - (evalP x i + (w₂ i - w₁ i)) + (evalP x i - w₁ i) =
              evalP (Ψ x) i - w₂ i by ring] using h
        · intro x₁ _ x₂ _ h
          have := congrArg Ψ_inv h; rwa [hΨ_left_inv, hΨ_left_inv] at this
        · intro y hy
          rcases Finset.mem_filter.mp hy with ⟨hyb, hydiv⟩
          refine ⟨Ψ_inv y, Finset.mem_filter.mpr ⟨hΨinv_ball y hyb, fun i => ?_⟩, hΨ_right_inv y⟩
          have hev := hΨ_eval (Ψ_inv y) (hΨinv_ball y hyb) i
          rw [hΨ_right_inv y] at hev
          have h := dvd_sub (hydiv i) hev
          simpa [show evalP y i - w₂ i - (evalP y i - (evalP (Ψ_inv y) i + (w₂ i - w₁ i))) =
              evalP (Ψ_inv y) i - w₁ i by ring] using h
      rw [hN_eq w₁, hN_eq w₂] at hN_eq_w1w2
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (r * (L - (k + 1)))) hN_eq_w1w2
  -- Specialize at `d = L - (2 * v + 1)` (so `L - d = 2 * v + 1`):
  have hconst_2v1 : ∀ w₁ w₂ : Fin r → ℤ,
      (∀ i : Fin r, (2 ^ (2 * v + 1) : ℤ) ∣ (w₂ i - w₁ i)) → S w₁ = S w₂ := by
    have h := hconst_down (L - (2 * v + 1)) le_rfl
    rwa [show L - (L - (2 * v + 1)) = 2 * v + 1 by omega] at h
  -- Step 3: Connect tail bit-matrix counts to `∑_{prefix} S(W(prefix, β))` via `w_plus_bits_bijective L`!
  let bitMap : Fin (2 ^ L) → (Fin L → Fin 2) :=
    fun z j => ⟨w_plus j.val (z.val : ℤ), isOddBit_lt_two_w289 _⟩
  let eBits : Fin (2 ^ L) ≃ (Fin L → Fin 2) := Equiv.ofBijective bitMap (w_plus_bits_bijective L)
  let combine : (Fin r → Fin (2 * v + 1) → Fin 2) → (Fin r → Fin (L - (2 * v + 1)) → Fin 2) →
      (Fin r → Fin (2 ^ L)) :=
    fun α β i => eBits.symm (fun j =>
      if h : j.val < 2 * v + 1 then α i ⟨j.val, h⟩ else β i ⟨j.val - (2 * v + 1), by omega⟩)
  let tailCount : (Fin r → Fin (L - (2 * v + 1)) → Fin 2) → ℕ :=
    fun β => (ball.filter (fun x => ∀ (i : Fin r) (k : Fin (L - (2 * v + 1))),
      w_plus (2 * v + 1 + k.val) (evalP x i) = (β i k).val)).card
  have htail_eq_sum : ∀ β, tailCount β =
      ∑ α : Fin r → Fin (2 * v + 1) → Fin 2, S (fun i => ((combine α β i).val : ℤ)) := by
    intro β
    let slice : (Fin r → Fin (2 * v + 1) → Fin 2) → Finset (Fin r → Fin (2 ^ L)) :=
      fun α => ball.filter (fun x => ∀ i : Fin r, (2 ^ L : ℤ) ∣ (evalP x i - ((combine α β i).val : ℤ)))
    have hbiU : ball.filter (fun x => ∀ (i : Fin r) (k : Fin (L - (2 * v + 1))),
          w_plus (2 * v + 1 + k.val) (evalP x i) = (β i k).val) =
        Finset.univ.biUnion slice := by
      ext x; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, slice]
      constructor
      · rintro ⟨hxb, hxβ⟩
        let α : Fin r → Fin (2 * v + 1) → Fin 2 :=
          fun i j => ⟨w_plus j.val (evalP x i), isOddBit_lt_two_w289 _⟩
        refine ⟨α, hxb, fun i => ?_⟩
        have h2L_pos : (0 : ℤ) < (2 ^ L : ℤ) := by positivity
        let z : Fin (2 ^ L) := ⟨((evalP x i) % (2 ^ L : ℤ)).toNat,
          Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h2L_pos.ne')]; exact Int.emod_lt_of_pos _ h2L_pos)⟩
        have hz_val : (z.val : ℤ) = evalP x i % (2 ^ L : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ h2L_pos.ne')
        have hz_eq : z = combine α β i := by
          apply eBits.injective; funext j; ext
          have hdiv : evalP x i = 2 ^ L * (evalP x i / (2 ^ L : ℤ)) + (z.val : ℤ) := by
            rw [hz_val]; linarith [Int.mul_ediv_add_emod (evalP x i) (2 ^ L : ℤ)]
          have hwz : (eBits z j).val = w_plus j.val (evalP x i) := by
            change w_plus j.val (z.val : ℤ) = _
            rw [hdiv, w_plus_periodic_w289 j.isLt]
          rw [hwz, Equiv.apply_symm_apply]
          by_cases hj : j.val < 2 * v + 1
          · simp [hj, α]
          · simp only [hj, ↓reduceDIte]
            have hk := hxβ i ⟨j.val - (2 * v + 1), by omega⟩
            have hadd : 2 * v + 1 + (j.val - (2 * v + 1)) = j.val := by omega
            rwa [hadd] at hk
        rw [← hz_eq, hz_val]
        refine ⟨evalP x i / (2 ^ L : ℤ), ?_⟩
        linarith [Int.mul_ediv_add_emod (evalP x i) (2 ^ L : ℤ)]
      · rintro ⟨α, hxb, hxdiv⟩
        refine ⟨hxb, fun i k => ?_⟩
        obtain ⟨q, hq⟩ := hxdiv i
        have h1 : evalP x i = 2 ^ L * q + ((combine α β i).val : ℤ) := by linarith
        rw [h1, w_plus_periodic_w289 (by omega : 2 * v + 1 + k.val < L)]
        have hbits := congrArg Fin.val (congrFun (eBits.apply_symm_apply (fun j : Fin L =>
          if h : j.val < 2 * v + 1 then α i ⟨j.val, h⟩ else β i ⟨j.val - (2 * v + 1), by omega⟩))
          ⟨2 * v + 1 + k.val, by omega⟩)
        change w_plus (2 * v + 1 + k.val) ((combine α β i).val : ℤ) = _ at hbits
        rw [hbits]
        have hnot : ¬ 2 * v + 1 + k.val < 2 * v + 1 := by omega
        simp [hnot]
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin r → Fin (2 * v + 1) → Fin 2)) : Set (Fin r → Fin (2 * v + 1) → Fin 2)) slice := by
      intro α₁ _ α₂ _ hne
      change Disjoint (slice α₁) (slice α₂)
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      apply hne; funext i j
      have h1 := (Finset.mem_filter.mp hx₁).2 i
      have h2 := (Finset.mem_filter.mp hx₂).2 i
      have hsub := dvd_sub h2 h1
      have hdvd : (2 ^ L : ℤ) ∣ (((combine α₁ β i).val : ℤ) - ((combine α₂ β i).val : ℤ)) := by
        simpa [show evalP x i - ((combine α₂ β i).val : ℤ) - (evalP x i - ((combine α₁ β i).val : ℤ)) =
            ((combine α₁ β i).val : ℤ) - ((combine α₂ β i).val : ℤ) by ring] using hsub
      obtain ⟨q, hq⟩ := hdvd
      have hlt1 := (combine α₁ β i).isLt; have hlt2 := (combine α₂ β i).isLt
      have hq0 : q = 0 := by nlinarith
      have heqZ : ((combine α₁ β i).val : ℤ) = ((combine α₂ β i).val : ℤ) := by rw [hq0, mul_zero] at hq; linarith
      have heq_c : combine α₁ β i = combine α₂ β i := by ext; exact_mod_cast heqZ
      have heq_f := congrFun (eBits.symm.injective heq_c) ⟨j.val, by omega⟩
      simp [j.isLt] at heq_f; exact heq_f
    rw [show tailCount β = (Finset.univ.biUnion slice).card by exact congrArg Finset.card hbiU,
      Finset.card_biUnion hdisj]
  -- Show `combine α β₁ i ≡ combine α β₂ i (mod 2^(2*v+1))`, hence `tailCount β₁ = tailCount β₂`!
  have htail_const : ∀ β₁ β₂, tailCount β₁ = tailCount β₂ := by
    intro β₁ β₂
    rw [htail_eq_sum β₁, htail_eq_sum β₂]
    refine Finset.sum_congr rfl fun α _ => hconst_2v1 _ _ fun i => ?_
    set z₁ := (combine α β₁ i).val; set z₂ := (combine α β₂ i).val
    have hmod_eq : z₁ % 2 ^ (2 * v + 1) = z₂ % 2 ^ (2 * v + 1) := by
      refine w_plus_bits_injective (2 * v + 1) (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
        fun j hj => ?_
      have hd1 : (z₁ : ℤ) = 2 ^ (2 * v + 1) * ((z₁ / 2 ^ (2 * v + 1) : ℕ) : ℤ) + ((z₁ % 2 ^ (2 * v + 1) : ℕ) : ℤ) := by
        have := Nat.div_add_mod z₁ (2 ^ (2 * v + 1)); exact_mod_cast this.symm
      have hd2 : (z₂ : ℤ) = 2 ^ (2 * v + 1) * ((z₂ / 2 ^ (2 * v + 1) : ℕ) : ℤ) + ((z₂ % 2 ^ (2 * v + 1) : ℕ) : ℤ) := by
        have := Nat.div_add_mod z₂ (2 ^ (2 * v + 1)); exact_mod_cast this.symm
      have h1 : w_plus j (z₁ : ℤ) = w_plus j ((z₁ % 2 ^ (2 * v + 1) : ℕ) : ℤ) := by
        rw [hd1]; exact w_plus_periodic_w289 hj ((z₁ / 2 ^ (2 * v + 1) : ℕ) : ℤ) _
      have h2 : w_plus j (z₂ : ℤ) = w_plus j ((z₂ % 2 ^ (2 * v + 1) : ℕ) : ℤ) := by
        rw [hd2]; exact w_plus_periodic_w289 hj ((z₂ / 2 ^ (2 * v + 1) : ℕ) : ℤ) _
      rw [← h1, ← h2]
      have hb1 := congrArg Fin.val (congrFun (eBits.apply_symm_apply (fun t : Fin L =>
        if h : t.val < 2 * v + 1 then α i ⟨t.val, h⟩ else β₁ i ⟨t.val - (2 * v + 1), by omega⟩)) ⟨j, by omega⟩)
      have hb2 := congrArg Fin.val (congrFun (eBits.apply_symm_apply (fun t : Fin L =>
        if h : t.val < 2 * v + 1 then α i ⟨t.val, h⟩ else β₂ i ⟨t.val - (2 * v + 1), by omega⟩)) ⟨j, by omega⟩)
      change w_plus j (z₁ : ℤ) = _ at hb1
      change w_plus j (z₂ : ℤ) = _ at hb2
      rw [hb1, hb2]; simp [hj]
    refine ⟨((z₂ / 2 ^ (2 * v + 1) : ℕ) : ℤ) - ((z₁ / 2 ^ (2 * v + 1) : ℕ) : ℤ), ?_⟩
    have h1 := Nat.div_add_mod z₁ (2 ^ (2 * v + 1))
    have h2 := Nat.div_add_mod z₂ (2 ^ (2 * v + 1))
    have h1z : (2 ^ (2 * v + 1) : ℤ) * ((z₁ / 2 ^ (2 * v + 1) : ℕ) : ℤ) + ((z₁ % 2 ^ (2 * v + 1) : ℕ) : ℤ) = (z₁ : ℤ) := by
      exact_mod_cast h1
    have h2z : (2 ^ (2 * v + 1) : ℤ) * ((z₂ / 2 ^ (2 * v + 1) : ℕ) : ℤ) + ((z₂ % 2 ^ (2 * v + 1) : ℕ) : ℤ) = (z₂ : ℤ) := by
      exact_mod_cast h2
    rw [hmod_eq] at h1z; linarith
  -- Step 4: Sum `tailCount β` over all `β` to equal `ball.card = 2^(r * (L - (v + 1)))`!
  have hball_card : ball.card = 2 ^ (r * (L - (v + 1))) := by
    have hbij : ball.card = Fintype.card (Fin r → Fin (2 ^ (L - (v + 1)))) := by
      refine Finset.card_bij (fun x _ j => ⟨(x j).val / 2 ^ (v + 1), by
          have hpow : 2 ^ L = 2 ^ (v + 1) * 2 ^ (L - (v + 1)) := by
            rw [← pow_add, show v + 1 + (L - (v + 1)) = L by omega]
          have hlt : (x j).val < 2 ^ (v + 1) * 2 ^ (L - (v + 1)) := hpow ▸ (x j).isLt
          exact Nat.div_lt_of_lt_mul (by linarith)⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ hx₁ x₂ hx₂ h
        funext j; ext
        have hq : (x₁ j).val / 2 ^ (v + 1) = (x₂ j).val / 2 ^ (v + 1) := congrArg Fin.val (congrFun h j)
        have hm1 : (x₁ j).val % 2 ^ (v + 1) = x₀ j := (Finset.mem_filter.mp hx₁).2 j
        have hm2 : (x₂ j).val % 2 ^ (v + 1) = x₀ j := (Finset.mem_filter.mp hx₂).2 j
        have hd1 := Nat.div_add_mod (x₁ j).val (2 ^ (v + 1))
        have hd2 := Nat.div_add_mod (x₂ j).val (2 ^ (v + 1))
        rw [hm1] at hd1; rw [hm2, ← hq] at hd2; linarith
      · intro q _
        refine ⟨fun j => ⟨2 ^ (v + 1) * (q j).val + x₀ j, ?_⟩, ?_, ?_⟩
        · have hpow : 2 ^ L = 2 ^ (v + 1) * 2 ^ (L - (v + 1)) := by
            rw [← pow_add, show v + 1 + (L - (v + 1)) = L by omega]
          have hqlt := (q j).isLt; have hxlt := hx₀ j
          rw [hpow]; nlinarith
        · simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]
          intro j; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (hx₀ j)]
        · funext j; ext; dsimp only
          rw [Nat.mul_add_div (by positivity : 0 < 2 ^ (v + 1)), Nat.div_eq_of_lt (hx₀ j), add_zero]
    rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
  intro β
  have hsum_all : ∑ β' : Fin r → Fin (L - (2 * v + 1)) → Fin 2, tailCount β' = ball.card := by
    have hpart : ball = Finset.univ.biUnion (fun β' : Fin r → Fin (L - (2 * v + 1)) → Fin 2 =>
        ball.filter (fun x => ∀ (i : Fin r) (k : Fin (L - (2 * v + 1))),
          w_plus (2 * v + 1 + k.val) (evalP x i) = (β' i k).val)) := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · intro hxb
        exact ⟨fun i k => ⟨w_plus (2 * v + 1 + k.val) (evalP x i), isOddBit_lt_two_w289 _⟩, hxb, fun _ _ => rfl⟩
      · rintro ⟨_, hxb, _⟩; exact hxb
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin r → Fin (L - (2 * v + 1)) → Fin 2)) : Set (Fin r → Fin (L - (2 * v + 1)) → Fin 2))
        (fun β' => ball.filter (fun x => ∀ (i : Fin r) (k : Fin (L - (2 * v + 1))),
          w_plus (2 * v + 1 + k.val) (evalP x i) = (β' i k).val)) := by
      intro β₁ _ β₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      apply hne; funext i k; ext
      rw [← (Finset.mem_filter.mp hx₁).2 i k, (Finset.mem_filter.mp hx₂).2 i k]
    rw [hpart, Finset.card_biUnion hdisj]
  have hsum_const : ∑ β' : Fin r → Fin (L - (2 * v + 1)) → Fin 2, tailCount β' =
      2 ^ (r * (L - (2 * v + 1))) * tailCount β := by
    simp_rw [htail_const _ β, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      smul_eq_mul, ← pow_mul, mul_comm (L - (2 * v + 1)) r]
  have hmul_eq : 2 ^ (r * (L - (2 * v + 1))) * tailCount β = 2 ^ (r * (L - (2 * v + 1))) * 2 ^ (r * v) := by
    rw [← hsum_const, hsum_all, hball_card, ← pow_add, ← mul_add,
      show L - (2 * v + 1) + v = L - (v + 1) by omega]
  have hres := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (r * (L - (2 * v + 1)))) hmul_eq
  simpa [tailCount, ball, evalP, Finset.filter_filter] using hres

/-! ### Pillar 1, Theorem 2: Exact `3`-Smooth Stopping-Time Shift Law & Peak-Glide Equality Floor -/

/-- Exact peak glide `M(n) = ⨆ t, Collatz.iter t n` in `WithTop ℕ` (unconditional without Collatz!). -/
noncomputable def peakGlide (n : ℕ) : WithTop ℕ :=
  ⨆ t : ℕ, (Collatz.iter t n : WithTop ℕ)

private lemma peakGlide_128_eq (m : ℕ) :
    peakGlide (128 * m + 124) = peakGlide (128 * m + 125) := by
  set n := 128 * m + 124
  have h1a : Collatz.iter 1 n = 64 * m + 62 := by
    simp [Collatz.iter, Collatz.step, n, show (128 * m + 124) % 2 = 0 by omega]; omega
  have h2a : Collatz.iter 2 n = 32 * m + 31 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, collatz_iter_add_w289, h1a]
    simp [Collatz.iter, Collatz.step, show (64 * m + 62) % 2 = 0 by omega]; omega
  have h3a : Collatz.iter 3 n = 96 * m + 94 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, collatz_iter_add_w289, h2a]
    simp [Collatz.iter, Collatz.step, show ¬ (32 * m + 31) % 2 = 0 by omega]; omega
  have h4a : Collatz.iter 4 n = 48 * m + 47 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, collatz_iter_add_w289, h3a]
    simp [Collatz.iter, Collatz.step, show (96 * m + 94) % 2 = 0 by omega]; omega
  have h1b : Collatz.iter 1 (n + 1) = 384 * m + 376 := by
    simp [Collatz.iter, Collatz.step, n, show ¬ (128 * m + 124 + 1) % 2 = 0 by omega]; omega
  have h2b : Collatz.iter 2 (n + 1) = 192 * m + 188 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, collatz_iter_add_w289, h1b]
    simp [Collatz.iter, Collatz.step, show (384 * m + 376) % 2 = 0 by omega]; omega
  have h3b : Collatz.iter 3 (n + 1) = 96 * m + 94 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, collatz_iter_add_w289, h2b]
    simp [Collatz.iter, Collatz.step, show (192 * m + 188) % 2 = 0 by omega]; omega
  have h4b : Collatz.iter 4 (n + 1) = 48 * m + 47 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, collatz_iter_add_w289, h3b]
    simp [Collatz.iter, Collatz.step, show (96 * m + 94) % 2 = 0 by omega]; omega
  -- Follow shared orbit from `48 * m + 47` to peak `486 * m + 484 > 384 * m + 376` in 7 steps:
  have h5 : Collatz.iter 5 n = 144 * m + 142 := by
    rw [show (5 : ℕ) = 4 + 1 by rfl, collatz_iter_add_w289, h4a]
    simp [Collatz.iter, Collatz.step, show ¬ (48 * m + 47) % 2 = 0 by omega]; omega
  have h6 : Collatz.iter 6 n = 72 * m + 71 := by
    rw [show (6 : ℕ) = 5 + 1 by rfl, collatz_iter_add_w289, h5]
    simp [Collatz.iter, Collatz.step, show (144 * m + 142) % 2 = 0 by omega]; omega
  have h7 : Collatz.iter 7 n = 216 * m + 214 := by
    rw [show (7 : ℕ) = 6 + 1 by rfl, collatz_iter_add_w289, h6]
    simp [Collatz.iter, Collatz.step, show ¬ (72 * m + 71) % 2 = 0 by omega]; omega
  have h8 : Collatz.iter 8 n = 108 * m + 107 := by
    rw [show (8 : ℕ) = 7 + 1 by rfl, collatz_iter_add_w289, h7]
    simp [Collatz.iter, Collatz.step, show (216 * m + 214) % 2 = 0 by omega]; omega
  have h9 : Collatz.iter 9 n = 324 * m + 322 := by
    rw [show (9 : ℕ) = 8 + 1 by rfl, collatz_iter_add_w289, h8]
    simp [Collatz.iter, Collatz.step, show ¬ (108 * m + 107) % 2 = 0 by omega]; omega
  have h10 : Collatz.iter 10 n = 162 * m + 161 := by
    rw [show (10 : ℕ) = 9 + 1 by rfl, collatz_iter_add_w289, h9]
    simp [Collatz.iter, Collatz.step, show (324 * m + 322) % 2 = 0 by omega]; omega
  have h11a : Collatz.iter 11 n = 486 * m + 484 := by
    rw [show (11 : ℕ) = 10 + 1 by rfl, collatz_iter_add_w289, h10]
    simp [Collatz.iter, Collatz.step, show ¬ (162 * m + 161) % 2 = 0 by omega]; omega
  have hsync : ∀ t ≥ 4, Collatz.iter t n = Collatz.iter t (n + 1) := by
    intro t ht
    rw [show t = 4 + (t - 4) by omega, collatz_iter_add_w289, collatz_iter_add_w289, h4a, h4b]
  have h11b : Collatz.iter 11 (n + 1) = 486 * m + 484 := by rw [← hsync 11 (by omega), h11a]
  apply le_antisymm
  · refine iSup_le fun t => ?_
    by_cases ht : t < 4
    · have hle : Collatz.iter t n ≤ Collatz.iter 11 (n + 1) := by
        rw [h11b]; interval_cases t
        · simp [Collatz.iter, n]; omega
        · rw [h1a]; omega
        · rw [h2a]; omega
        · rw [h3a]; omega
      exact le_trans (WithTop.coe_le_coe.mpr hle) (le_iSup (fun s => (Collatz.iter s (n + 1) : WithTop ℕ)) 11)
    · rw [hsync t (by omega)]
      exact le_iSup (fun s => (Collatz.iter s (n + 1) : WithTop ℕ)) t
  · refine iSup_le fun t => ?_
    by_cases ht : t < 4
    · have hle : Collatz.iter t (n + 1) ≤ Collatz.iter 11 n := by
        rw [h11a]; interval_cases t
        · simp [Collatz.iter, n]; omega
        · rw [h1b]; omega
        · rw [h2b]; omega
        · rw [h3b]; omega
      exact le_trans (WithTop.coe_le_coe.mpr hle) (le_iSup (fun s => (Collatz.iter s n : WithTop ℕ)) 11)
    · rw [← hsync t (by omega)]
      exact le_iSup (fun s => (Collatz.iter s n : WithTop ℕ)) t

private lemma count_mod_period_le (L X : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hper : ∀ n : ℕ, P (n + 2 ^ L) ↔ P n) :
    (((Finset.Icc 1 X).filter P).card : ℝ) ≤
      ((X / 2 ^ L + 1 : ℕ) : ℝ) * (((Finset.range (2 ^ L)).filter P).card : ℝ) := by
  have hper_mul : ∀ q r : ℕ, P (q * 2 ^ L + r) ↔ P r := by
    intro q; induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show (q + 1) * 2 ^ L + r = (q * 2 ^ L + r) + 2 ^ L by ring, hper, ih]
  set Q := X / 2 ^ L
  have hsub : (Finset.Icc 1 X).filter P ⊆
      (Finset.range (Q + 1)).biUnion (fun q =>
        ((Finset.range (2 ^ L)).filter P).image (fun r => q * 2 ^ L + r)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hIcc, hPn⟩
    rcases Finset.mem_Icc.mp hIcc with ⟨_, hnX⟩
    have hq_lt : n / 2 ^ L < Q + 1 := by
      have : n / 2 ^ L ≤ Q := Nat.div_le_div_right hnX
      omega
    refine Finset.mem_biUnion.mpr ⟨n / 2 ^ L, Finset.mem_range.mpr hq_lt,
      Finset.mem_image.mpr ⟨n % 2 ^ L, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩, ?_⟩⟩
    · rw [← hper_mul (n / 2 ^ L) (n % 2 ^ L)]
      rwa [mul_comm, Nat.div_add_mod]
    · rw [mul_comm, Nat.div_add_mod]
  have hcard : ((Finset.Icc 1 X).filter P).card ≤ (Q + 1) * ((Finset.range (2 ^ L)).filter P).card := by
    calc ((Finset.Icc 1 X).filter P).card
        ≤ ((Finset.range (Q + 1)).biUnion (fun q =>
            ((Finset.range (2 ^ L)).filter P).image (fun r => q * 2 ^ L + r))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ q ∈ Finset.range (Q + 1), (((Finset.range (2 ^ L)).filter P).image (fun r => q * 2 ^ L + r)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ Finset.range (Q + 1), ((Finset.range (2 ^ L)).filter P).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = (Q + 1) * ((Finset.range (2 ^ L)).filter P).card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  exact_mod_cast hcard

/-- Coalescence core for `shift_law_pointwise_w289`: shows `a * n + b` and `c * n + d`
reach the exact same `TqIter 3` value after `L + ea` and `L + ec` steps with odd-step difference `v₂ - v₁`. -/
private lemma shift_law_coalesce_core_w289
    (a b c d v₁ v₂ ea ec a_odd c_odd L n : ℕ)
    (ha_eq : 2 ^ ea * a_odd = a) (hc_eq : 2 ^ ec * c_odd = c)
    (hodd_rel : a_odd * 3 ^ v₂ = c_odd * 3 ^ v₁)
    (hgb : b ≠ 0 → coalPred_qb 3 1 (b : ℤ) (L + ea) ((a * n : ℕ) : ℤ))
    (hgd : d ≠ 0 → coalPred_qb 3 1 (d : ℤ) (L + ec) ((c * n : ℕ) : ℤ))
    (hgv2 : ∀ j < v₂, coalPred_qb 3 1 1 (L + 1) ((2 * (a_odd * 3 ^ j) * n : ℕ) : ℤ) ∧
        coalPred_qb 3 1 2 L ((a_odd * 3 ^ (j + 1) * n : ℕ) : ℤ))
    (hgv1 : ∀ j < v₁, coalPred_qb 3 1 1 (L + 1) ((2 * (c_odd * 3 ^ j) * n : ℕ) : ℤ) ∧
        coalPred_qb 3 1 2 L ((c_odd * 3 ^ (j + 1) * n : ℕ) : ℤ)) :
    TqIter 3 (L + ea) (a * n + b) = TqIter 3 (L + ec) (c * n + d) ∧
    oddCountTq 3 (L + ea) (a * n + b) + v₁ = oddCountTq 3 (L + ec) (c * n + d) + v₂ := by
  have hcoal_ab : K_plus (L + ea) ((a * n + b : ℕ) : ℤ) = K_plus (L + ea) ((a * n : ℕ) : ℤ) ∧
      T_plus^[L + ea] ((a * n + b : ℕ) : ℤ) = T_plus^[L + ea] ((a * n : ℕ) : ℤ) := by
    by_cases hb0 : b = 0
    · subst hb0; simp
    · have h := hgb hb0; unfold coalPred_qb at h
      simpa [K_plus, T_plus, Nat.cast_add] using ⟨h.1.symm, h.2.symm⟩
  have hcoal_cd : K_plus (L + ec) ((c * n + d : ℕ) : ℤ) = K_plus (L + ec) ((c * n : ℕ) : ℤ) ∧
      T_plus^[L + ec] ((c * n + d : ℕ) : ℤ) = T_plus^[L + ec] ((c * n : ℕ) : ℤ) := by
    by_cases hd0 : d = 0
    · subst hd0; simp
    · have h := hgd hd0; unfold coalPred_qb at h
      simpa [K_plus, T_plus, Nat.cast_add] using ⟨h.1.symm, h.2.symm⟩
  have hstrip_a : TqIter 3 (L + ea) (a * n) = TqIter 3 L (a_odd * n) ∧
      oddCountTq 3 (L + ea) (a * n) = oddCountTq 3 L (a_odd * n) := by
    rw [show a * n = 2 ^ ea * (a_odd * n) by rw [← mul_assoc, ha_eq], add_comm L ea,
      (TqIter3_add ea L _).1, (TqIter3_add ea L _).2,
      (TqIter3_two_pow_mul ea _).1, (TqIter3_two_pow_mul ea _).2, zero_add]
    exact ⟨rfl, rfl⟩
  have hstrip_c : TqIter 3 (L + ec) (c * n) = TqIter 3 L (c_odd * n) ∧
      oddCountTq 3 (L + ec) (c * n) = oddCountTq 3 L (c_odd * n) := by
    rw [show c * n = 2 ^ ec * (c_odd * n) by rw [← mul_assoc, hc_eq], add_comm L ec,
      (TqIter3_add ec L _).1, (TqIter3_add ec L _).2,
      (TqIter3_two_pow_mul ec _).1, (TqIter3_two_pow_mul ec _).2, zero_add]
    exact ⟨rfl, rfl⟩
  have htele_a : ∀ j ≤ v₂, K_plus L ((a_odd * n : ℕ) : ℤ) = j + K_plus L ((a_odd * 3 ^ j * n : ℕ) : ℤ) ∧
      T_plus^[L] ((a_odd * n : ℕ) : ℤ) = T_plus^[L] ((a_odd * 3 ^ j * n : ℕ) : ℤ) := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      obtain ⟨hK_prev, hT_prev⟩ := ih (by omega)
      obtain ⟨h1, h2⟩ := hgv2 j (by omega)
      have hstep := hmul3_step_of_coalPred L ((a_odd * 3 ^ j * n : ℕ) : ℤ)
        (by simpa [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using h1)
        (by simpa [pow_succ, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using h2)
      have hmul3_eq : (3 : ℤ) * ((a_odd * 3 ^ j * n : ℕ) : ℤ) = ((a_odd * 3 ^ (j + 1) * n : ℕ) : ℤ) := by
        push_cast; rw [pow_succ]; ring
      rw [hmul3_eq] at hstep
      exact ⟨by omega, hT_prev.trans hstep.2⟩
  have htele_c : ∀ j ≤ v₁, K_plus L ((c_odd * n : ℕ) : ℤ) = j + K_plus L ((c_odd * 3 ^ j * n : ℕ) : ℤ) ∧
      T_plus^[L] ((c_odd * n : ℕ) : ℤ) = T_plus^[L] ((c_odd * 3 ^ j * n : ℕ) : ℤ) := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      obtain ⟨hK_prev, hT_prev⟩ := ih (by omega)
      obtain ⟨h1, h2⟩ := hgv1 j (by omega)
      have hstep := hmul3_step_of_coalPred L ((c_odd * 3 ^ j * n : ℕ) : ℤ)
        (by simpa [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using h1)
        (by simpa [pow_succ, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using h2)
      have hmul3_eq : (3 : ℤ) * ((c_odd * 3 ^ j * n : ℕ) : ℤ) = ((c_odd * 3 ^ (j + 1) * n : ℕ) : ℤ) := by
        push_cast; rw [pow_succ]; ring
      rw [hmul3_eq] at hstep
      exact ⟨by omega, hT_prev.trans hstep.2⟩
  obtain ⟨hKa_M, hTa_M⟩ := htele_a v₂ le_rfl
  obtain ⟨hKc_M, hTc_M⟩ := htele_c v₁ le_rfl
  rw [hodd_rel] at hKa_M hTa_M
  constructor
  · have h1 : (TqIter 3 (L + ea) (a * n + b) : ℤ) = (TqIter 3 (L + ec) (c * n + d) : ℤ) := by
      rw [← T_plus_iter_nat_eq_TqIter, hcoal_ab.2, T_plus_iter_nat_eq_TqIter, hstrip_a.1,
        ← T_plus_iter_nat_eq_TqIter, hTa_M, ← hTc_M, T_plus_iter_nat_eq_TqIter, ← hstrip_c.1,
        ← T_plus_iter_nat_eq_TqIter, ← hcoal_cd.2, T_plus_iter_nat_eq_TqIter]
    exact_mod_cast h1
  · have h1 : oddCountTq 3 (L + ea) (a * n + b) = v₂ + oddCountTq 3 L (c_odd * 3 ^ v₁ * n) := by
      rw [← K_plus_nat_eq_oddCountTq, hcoal_ab.1, K_plus_nat_eq_oddCountTq, hstrip_a.2,
        ← K_plus_nat_eq_oddCountTq, hKa_M, K_plus_nat_eq_oddCountTq]
    have h2 : oddCountTq 3 (L + ec) (c * n + d) = v₁ + oddCountTq 3 L (c_odd * 3 ^ v₁ * n) := by
      rw [← K_plus_nat_eq_oddCountTq, hcoal_cd.1, K_plus_nat_eq_oddCountTq, hstrip_c.2,
        ← K_plus_nat_eq_oddCountTq, hKc_M, K_plus_nat_eq_oddCountTq]
    omega

/-- Pointwise exact stopping-time shift law once the `3`-smooth coalescence predicate holds
and `2^(L + E) < √n`. -/
private lemma shift_law_pointwise_w289
    (a b c d u₁ u₂ v₁ v₂ ea ec a_odd c_odd L n : ℕ) (B : ℕ → ℝ)
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hn1 : 1 ≤ n)
    (ha_eq : 2 ^ ea * a_odd = a) (hc_eq : 2 ^ ec * c_odd = c)
    (he_rel : ea + u₂ = ec + u₁) (hodd_rel : a_odd * 3 ^ v₂ = c_odd * 3 ^ v₁)
    (hB : B n ≤ Real.sqrt (n : ℝ))
    (hpow_le_sqrt : (2 : ℝ) ^ (L + max ea ec) < Real.sqrt (n : ℝ))
    (hgb : b ≠ 0 → coalPred_qb 3 1 (b : ℤ) (L + ea) ((a * n : ℕ) : ℤ))
    (hgd : d ≠ 0 → coalPred_qb 3 1 (d : ℤ) (L + ec) ((c * n : ℕ) : ℤ))
    (hgv2 : ∀ j < v₂, coalPred_qb 3 1 1 (L + 1) ((2 * (a_odd * 3 ^ j) * n : ℕ) : ℤ) ∧
        coalPred_qb 3 1 2 L ((a_odd * 3 ^ (j + 1) * n : ℕ) : ℤ))
    (hgv1 : ∀ j < v₁, coalPred_qb 3 1 1 (L + 1) ((2 * (c_odd * 3 ^ j) * n : ℕ) : ℤ) ∧
        coalPred_qb 3 1 2 L ((c_odd * 3 ^ (j + 1) * n : ℕ) : ℤ)) :
    ((∃ t : ℕ, (Collatz.iter t (a * n + b) : ℝ) < B n) ↔
     (∃ t : ℕ, (Collatz.iter t (c * n + d) : ℝ) < B n)) ∧
    ((∃ t : ℕ, (Collatz.iter t (a * n + b) : ℝ) < B n) →
      (tauComp (fun _ => B n) (a * n + b) : ℤ) - (tauComp (fun _ => B n) (c * n + d) : ℤ) = (u₁ : ℤ) - (u₂ : ℤ) ∧
      (kSyr (fun _ => B n) (a * n + b) : ℤ) - (kSyr (fun _ => B n) (c * n + d) : ℤ) = (v₂ : ℤ) - (v₁ : ℤ) ∧
      (tauOrig (fun _ => B n) (a * n + b) : ℤ) - (tauOrig (fun _ => B n) (c * n + d) : ℤ) =
        ((u₁ : ℤ) - (u₂ : ℤ)) - ((v₁ : ℤ) - (v₂ : ℤ))) := by
  set E := max ea ec
  obtain ⟨hTq_eq, hodd_eq⟩ :=
    shift_law_coalesce_core_w289 a b c d v₁ v₂ ea ec a_odd c_odd L n ha_eq hc_eq hodd_rel hgb hgd hgv2 hgv1
  have han_ge : n ≤ a * n + b := Nat.le_add_right_of_le (Nat.le_mul_of_pos_left n ha)
  have hcn_ge : n ≤ c * n + d := Nat.le_add_right_of_le (Nat.le_mul_of_pos_left n hc)
  have han1 : 1 ≤ a * n + b := hn1.trans han_ge
  have hcn1 : 1 ≤ c * n + d := hn1.trans hcn_ge
  have hno_early : ∀ (x l : ℕ), n ≤ x → l ≤ L + E → B n ≤ (TqIter 3 l x : ℝ) := by
    intro x l hnx hl
    have hge := TqIter3_ge_div_two_pow l x
    have h2pow : 2 ^ l ≤ 2 ^ (L + E) := Nat.pow_le_pow_right (by decide) hl
    have hnat : n ≤ 2 ^ (L + E) * TqIter 3 l x :=
      hnx.trans (hge.trans (Nat.mul_le_mul_right _ h2pow))
    have hgeR : (n : ℝ) ≤ (2 : ℝ) ^ (L + E) * (TqIter 3 l x : ℝ) := by exact_mod_cast hnat
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (TqIter 3 l x : ℝ) := by
      have hmul : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * (TqIter 3 l x : ℝ) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
        exact hgeR.trans (mul_le_mul_of_nonneg_right hpow_le_sqrt.le (Nat.cast_nonneg _))
      exact le_of_mul_le_mul_left hmul hsqrt_pos
    exact hB.trans hsqrt_le
  have hno_early_a : ∀ l ≤ L + ea, B n ≤ (TqIter 3 l (a * n + b) : ℝ) := fun l hl =>
    hno_early (a * n + b) l han_ge (hl.trans (by dsimp only [E]; omega))
  have hno_early_c : ∀ l ≤ L + ec, B n ≤ (TqIter 3 l (c * n + d) : ℝ) := fun l hl =>
    hno_early (c * n + d) l hcn_ge (hl.trans (by dsimp only [E]; omega))
  set Bn : ℕ → ℝ := fun _ => B n
  have hiff_ex : (∃ t : ℕ, (Collatz.iter t (a * n + b) : ℝ) < B n) ↔
      (∃ t : ℕ, (Collatz.iter t (c * n + d) : ℝ) < B n) := by
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨l, hl⟩ := (lemma_hitting_time_exact_identities Bn (a * n + b) han1 ⟨t, ht⟩).1
      have hl_gt : L + ea < l := by by_contra hle; push Not at hle; linarith only [hl, hno_early_a l hle]
      refine ⟨(L + ec + (l - (L + ea))) + oddCountTq 3 (L + ec + (l - (L + ea))) (c * n + d), ?_⟩
      rw [collatz_iter_of_TqIter, (TqIter3_add (L + ec) (l - (L + ea)) (c * n + d)).1, ← hTq_eq,
        ← (TqIter3_add (L + ea) (l - (L + ea)) (a * n + b)).1, Nat.add_sub_of_le hl_gt.le]
      exact hl
    · rintro ⟨t, ht⟩
      obtain ⟨l, hl⟩ := (lemma_hitting_time_exact_identities Bn (c * n + d) hcn1 ⟨t, ht⟩).1
      have hl_gt : L + ec < l := by by_contra hle; push Not at hle; linarith only [hl, hno_early_c l hle]
      refine ⟨(L + ea + (l - (L + ec))) + oddCountTq 3 (L + ea + (l - (L + ec))) (a * n + b), ?_⟩
      rw [collatz_iter_of_TqIter, (TqIter3_add (L + ea) (l - (L + ec)) (a * n + b)).1, hTq_eq,
        ← (TqIter3_add (L + ec) (l - (L + ec)) (c * n + d)).1, Nat.add_sub_of_le hl_gt.le]
      exact hl
  refine ⟨hiff_ex, fun hex_a => ?_⟩
  have hex_c := hiff_ex.mp hex_a
  have hida := lemma_hitting_time_exact_identities Bn (a * n + b) han1 hex_a
  have hidc := lemma_hitting_time_exact_identities Bn (c * n + d) hcn1 hex_c
  have hca_eq : tauComp Bn (a * n + b) = Nat.find hida.1 := dite_eq_left hida.1
  have hcc_eq : tauComp Bn (c * n + d) = Nat.find hidc.1 := dite_eq_left hidc.1
  have hca_spec : (TqIter 3 (tauComp Bn (a * n + b)) (a * n + b) : ℝ) < B n := by
    rw [hca_eq]; exact Nat.find_spec hida.1
  have hcc_spec : (TqIter 3 (tauComp Bn (c * n + d)) (c * n + d) : ℝ) < B n := by
    rw [hcc_eq]; exact Nat.find_spec hidc.1
  have hca_gt : L + ea < tauComp Bn (a * n + b) := by
    by_contra hle; push Not at hle; linarith only [hca_spec, hno_early_a _ hle]
  have hcc_gt : L + ec < tauComp Bn (c * n + d) := by
    by_contra hle; push Not at hle; linarith only [hcc_spec, hno_early_c _ hle]
  set ra := tauComp Bn (a * n + b) - (L + ea)
  set rc := tauComp Bn (c * n + d) - (L + ec)
  have hra_le_rc : ra ≤ rc := by
    have hhit : (TqIter 3 (L + ea + rc) (a * n + b) : ℝ) < B n := by
      rw [(TqIter3_add (L + ea) rc (a * n + b)).1, hTq_eq,
        ← (TqIter3_add (L + ec) rc (c * n + d)).1, show L + ec + rc = tauComp Bn (c * n + d) by dsimp only [rc]; omega]
      exact hcc_spec
    have hmin : tauComp Bn (a * n + b) ≤ L + ea + rc := by rw [hca_eq]; exact Nat.find_min' hida.1 hhit
    dsimp only [ra]; omega
  have hrc_le_ra : rc ≤ ra := by
    have hhit : (TqIter 3 (L + ec + ra) (c * n + d) : ℝ) < B n := by
      rw [(TqIter3_add (L + ec) ra (c * n + d)).1, ← hTq_eq,
        ← (TqIter3_add (L + ea) ra (a * n + b)).1, show L + ea + ra = tauComp Bn (a * n + b) by dsimp only [ra]; omega]
      exact hca_spec
    have hmin : tauComp Bn (c * n + d) ≤ L + ec + ra := by rw [hcc_eq]; exact Nat.find_min' hidc.1 hhit
    dsimp only [rc]; omega
  have hr_eq : ra = rc := le_antisymm hra_le_rc hrc_le_ra
  have hΔcomp : (tauComp Bn (a * n + b) : ℤ) - (tauComp Bn (c * n + d) : ℤ) = (u₁ : ℤ) - (u₂ : ℤ) := by
    have h1 : tauComp Bn (a * n + b) + ec = tauComp Bn (c * n + d) + ea := by dsimp only [ra, rc] at hr_eq; omega
    have h1Z : (tauComp Bn (a * n + b) : ℤ) + (ec : ℤ) = (tauComp Bn (c * n + d) : ℤ) + (ea : ℤ) := by exact_mod_cast h1
    have heZ : (ea : ℤ) + (u₂ : ℤ) = (ec : ℤ) + (u₁ : ℤ) := by exact_mod_cast he_rel
    linarith only [h1Z, heZ]
  have hΔsyr : (kSyr Bn (a * n + b) : ℤ) - (kSyr Bn (c * n + d) : ℤ) = (v₂ : ℤ) - (v₁ : ℤ) := by
    rw [hida.2.2.1, hidc.2.2.1]
    have hka : oddCountTq 3 (tauComp Bn (a * n + b)) (a * n + b) =
        oddCountTq 3 (L + ea) (a * n + b) + oddCountTq 3 ra (TqIter 3 (L + ea) (a * n + b)) := by
      rw [show tauComp Bn (a * n + b) = (L + ea) + ra by dsimp only [ra]; omega, (TqIter3_add _ _ _).2]
    have hkc : oddCountTq 3 (tauComp Bn (c * n + d)) (c * n + d) =
        oddCountTq 3 (L + ec) (c * n + d) + oddCountTq 3 rc (TqIter 3 (L + ec) (c * n + d)) := by
      rw [show tauComp Bn (c * n + d) = (L + ec) + rc by dsimp only [rc]; omega, (TqIter3_add _ _ _).2]
    rw [hka, hkc, hr_eq, hTq_eq]
    have hoddZ : (oddCountTq 3 (L + ea) (a * n + b) : ℤ) + (v₁ : ℤ) =
        (oddCountTq 3 (L + ec) (c * n + d) : ℤ) + (v₂ : ℤ) := by exact_mod_cast hodd_eq
    push_cast; linarith only [hoddZ]
  have hΔorig : (tauOrig Bn (a * n + b) : ℤ) - (tauOrig Bn (c * n + d) : ℤ) =
      ((u₁ : ℤ) - (u₂ : ℤ)) - ((v₁ : ℤ) - (v₂ : ℤ)) := by
    rw [hida.2.2.2, hidc.2.2.2]; push_cast; linarith only [hΔcomp, hΔsyr]
  exact ⟨hΔcomp, hΔsyr, hΔorig⟩

/-- Part 1 of Theorem 2 (`Wave 288C Thm 2A`): exact `3`-smooth stopping-time shift law
with explicit `O(1 / √(ln X))` exception density. -/
private lemma shift_law_part1_w289
    (a b c d u₁ u₂ v₁ v₂ : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hrel : a * 2 ^ u₂ * 3 ^ v₂ = c * 2 ^ u₁ * 3 ^ v₁) :
    ∃ C_aff : ℝ, 0 < C_aff ∧
      ∀ (X : ℕ), 16 ≤ X →
      ∀ (B : ℕ → ℝ), (∀ n : ℕ, 1 ≤ n → B n ≤ Real.sqrt (n : ℝ)) →
        (((Finset.Icc 1 X).filter (fun n =>
          ¬ (((∃ t : ℕ, (Collatz.iter t (a * n + b) : ℝ) < B n) ↔
              (∃ t : ℕ, (Collatz.iter t (c * n + d) : ℝ) < B n)) ∧
             ((∃ t : ℕ, (Collatz.iter t (a * n + b) : ℝ) < B n) →
               (tauComp (fun _ => B n) (a * n + b) : ℤ) - (tauComp (fun _ => B n) (c * n + d) : ℤ) = (u₁ : ℤ) - (u₂ : ℤ) ∧
               (kSyr (fun _ => B n) (a * n + b) : ℤ) - (kSyr (fun _ => B n) (c * n + d) : ℤ) = (v₂ : ℤ) - (v₁ : ℤ) ∧
               (tauOrig (fun _ => B n) (a * n + b) : ℤ) - (tauOrig (fun _ => B n) (c * n + d) : ℤ) =
                 ((u₁ : ℤ) - (u₂ : ℤ)) - ((v₁ : ℤ) - (v₂ : ℤ)))))).card : ℝ) / (X : ℝ) ≤
          C_aff / Real.sqrt (Real.log (X : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hFL⟩ := theorem_foster_lyapunov_uniform_coalescence_rate
  set ea := a.factorization 2
  set a_odd := oddPart a
  have ha_fac := oddPart_spec ha
  have ha_eq : 2 ^ ea * a_odd = a := ha_fac.1
  have ha_odd : a_odd % 2 = 1 := ha_fac.2.1
  set ec := c.factorization 2
  set c_odd := oddPart c
  have hc_fac := oddPart_spec hc
  have hc_eq : 2 ^ ec * c_odd = c := hc_fac.1
  have hc_odd : c_odd % 2 = 1 := hc_fac.2.1
  have he_rel : ea + u₂ = ec + u₁ := by
    have hLHS : 2 ^ (ea + u₂) * (a_odd * 3 ^ v₂) = a * 2 ^ u₂ * 3 ^ v₂ := by
      rw [pow_add, ← ha_eq]; ring
    have hRHS : 2 ^ (ec + u₁) * (c_odd * 3 ^ v₁) = c * 2 ^ u₁ * 3 ^ v₁ := by
      rw [pow_add, ← hc_eq]; ring
    have heq_fac : 2 ^ (ea + u₂) * (a_odd * 3 ^ v₂) = 2 ^ (ec + u₁) * (c_odd * 3 ^ v₁) := by
      rw [hLHS, hRHS, hrel]
    have hoddL : (a_odd * 3 ^ v₂) % 2 = 1 := by
      have h3 : (3 ^ v₂) % 2 = 1 := Nat.odd_iff.mp (Odd.pow ⟨1, rfl⟩)
      rw [Nat.mul_mod, ha_odd, h3]
    have hoddR : (c_odd * 3 ^ v₁) % 2 = 1 := by
      have h3 : (3 ^ v₁) % 2 = 1 := Nat.odd_iff.mp (Odd.pow ⟨1, rfl⟩)
      rw [Nat.mul_mod, hc_odd, h3]
    have hf1 : (2 ^ (ea + u₂) * (a_odd * 3 ^ v₂)).factorization 2 = ea + u₂ := by
      rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by omega), add_zero]
    have hf2 : (2 ^ (ec + u₁) * (c_odd * 3 ^ v₁)).factorization 2 = ec + u₁ := by
      rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by omega), add_zero]
    rw [← hf1, ← hf2, heq_fac]
  have hodd_rel : a_odd * 3 ^ v₂ = c_odd * 3 ^ v₁ := by
    have hLHS : 2 ^ (ea + u₂) * (a_odd * 3 ^ v₂) = a * 2 ^ u₂ * 3 ^ v₂ := by
      rw [pow_add, ← ha_eq]; ring
    have hRHS : 2 ^ (ea + u₂) * (c_odd * 3 ^ v₁) = c * 2 ^ u₁ * 3 ^ v₁ := by
      rw [he_rel, pow_add, ← hc_eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (ea + u₂)) (by rw [hLHS, hRHS, hrel])
  set E := max ea ec
  set X_thr : ℕ := max 64 ((2 ^ (4 * E + 8)) + 16)
  set K_bad : ℝ := (2 ^ ea : ℝ) * C₁ * Real.log ((b : ℝ) + 2) +
    (2 ^ ec : ℝ) * C₁ * Real.log ((d : ℝ) + 2) +
    ((v₂ + v₁ : ℕ) : ℝ) * C₁ * (2 * Real.log 3 + Real.log 4)
  set C_aff : ℝ := max (Real.sqrt (Real.log (X_thr : ℝ)) + 1) (16 * K_bad + 8)
  have hC_aff_pos : 0 < C_aff := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_aff, hC_aff_pos, fun X hX B hB => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hX_small : X ≤ X_thr
  · have h1 : (((Finset.Icc 1 X).filter (fun n =>
        ¬ (((∃ t : ℕ, (Collatz.iter t (a * n + b) : ℝ) < B n) ↔
            (∃ t : ℕ, (Collatz.iter t (c * n + d) : ℝ) < B n)) ∧
           ((∃ t : ℕ, (Collatz.iter t (a * n + b) : ℝ) < B n) →
             (tauComp (fun _ => B n) (a * n + b) : ℤ) - (tauComp (fun _ => B n) (c * n + d) : ℤ) = (u₁ : ℤ) - (u₂ : ℤ) ∧
             (kSyr (fun _ => B n) (a * n + b) : ℤ) - (kSyr (fun _ => B n) (c * n + d) : ℤ) = (v₂ : ℤ) - (v₁ : ℤ) ∧
             (tauOrig (fun _ => B n) (a * n + b) : ℤ) - (tauOrig (fun _ => B n) (c * n + d) : ℤ) =
               ((u₁ : ℤ) - (u₂ : ℤ)) - ((v₁ : ℤ) - (v₂ : ℤ)))))).card : ℝ) / (X : ℝ) ≤ 1 := by
      rw [div_le_one hX_pos]
      exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
    have h2 : 1 ≤ C_aff / Real.sqrt (Real.log (X : ℝ)) := by
      rw [one_le_div (Real.sqrt_pos.mpr hlogX_pos)]
      calc Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt (Real.log (X_thr : ℝ)) :=
            Real.sqrt_le_sqrt (Real.log_le_log hX_pos (by exact_mod_cast hX_small))
        _ ≤ Real.sqrt (Real.log (X_thr : ℝ)) + 1 := by linarith
        _ ≤ C_aff := le_max_left _ _
    exact h1.trans h2
  have hX_big : X_thr < X := Nat.lt_of_not_ge hX_small
  set L : ℕ := Nat.floor (Real.log (X : ℝ) / (8 * Real.log 2))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)])
    rwa [Real.log_exp] at this
  have hX_gt_2pow : 2 ^ (4 * E + 8) < X := by
    have : 2 ^ (4 * E + 8) + 16 ≤ X_thr := le_max_right _ _
    omega
  have hlogX_ge : ((4 * E + 8 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
    have h1 : ((2 ^ (4 * E + 8) : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_gt_2pow.le
    have h2 := Real.log_le_log (by positivity) h1
    simpa [Real.log_pow] using h2
  have hL_ge1 : 1 ≤ L := by
    dsimp only [L]
    rw [Nat.one_le_floor_iff, le_div_iff₀ (by positivity)]
    have : (8 : ℝ) ≤ ((4 * E + 8 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  have h2L_le_X18 : (2 : ℝ) ^ L ≤ (X : ℝ) ^ ((1 : ℝ) / 8) := by
    have hL_le : (L : ℝ) ≤ Real.log (X : ℝ) / (8 * Real.log 2) := Nat.floor_le (by positivity)
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ L), Real.log_pow,
      Real.rpow_def_of_pos hX_pos]
    apply Real.exp_le_exp.mpr
    have h1 := (le_div_iff₀ (by positivity : 0 < 8 * Real.log 2)).mp hL_le
    linarith
  have h2E_lt_X14 : (2 : ℝ) ^ (E + 2) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : (2 : ℝ) ^ (4 * E + 8) ≤ (X : ℝ) := by exact_mod_cast hX_gt_2pow.le
    have h4 : ((2 : ℝ) ^ (E + 2)) ^ (4 : ℕ) ≤ (X : ℝ) := by
      rw [← pow_mul, show (E + 2) * 4 = 4 * E + 8 by ring]; exact h1
    calc (2 : ℝ) ^ (E + 2) = (((2 : ℝ) ^ (E + 2)) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ = (((2 : ℝ) ^ (E + 2)) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_natCast]; norm_num
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h4 (by positivity)
  have hL_ge_log : Real.log (X : ℝ) / 16 ≤ (L : ℝ) := by
    have h1 : Real.log (X : ℝ) / 8 ≤ Real.log (X : ℝ) / (8 * Real.log 2) :=
      div_le_div_of_nonneg_left hlogX_pos.le (by positivity) (by nlinarith)
    have hL2 : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by
      have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge1
      linarith
    have hlt := Nat.lt_floor_add_one (Real.log (X : ℝ) / (8 * Real.log 2))
    linarith
  let BadMod : ℕ → Prop := fun n =>
    (b ≠ 0 ∧ ¬ coalPred_qb 3 1 (b : ℤ) (L + ea) ((a * n : ℕ) : ℤ)) ∨
    (d ≠ 0 ∧ ¬ coalPred_qb 3 1 (d : ℤ) (L + ec) ((c * n : ℕ) : ℤ)) ∨
    (∃ j < v₂, ¬ coalPred_qb 3 1 1 (L + 1) ((2 * (a_odd * 3 ^ j) * n : ℕ) : ℤ) ∨
               ¬ coalPred_qb 3 1 2 L ((a_odd * 3 ^ (j + 1) * n : ℕ) : ℤ)) ∨
    (∃ j < v₁, ¬ coalPred_qb 3 1 1 (L + 1) ((2 * (c_odd * 3 ^ j) * n : ℕ) : ℤ) ∨
               ¬ coalPred_qb 3 1 2 L ((c_odd * 3 ^ (j + 1) * n : ℕ) : ℤ))
  have hBadMod_per : ∀ n, BadMod (n + 2 ^ L) ↔ BadMod n := by
    intro n
    have ha_per : ((a * (n + 2 ^ L) : ℕ) : ℤ) = 2 ^ (L + ea) * (a_odd : ℤ) + ((a * n : ℕ) : ℤ) := by
      have hnat : a * (n + 2 ^ L) = 2 ^ (L + ea) * a_odd + a * n := by
        rw [mul_add, pow_add, ← ha_eq]; ring
      exact_mod_cast hnat
    have hc_per : ((c * (n + 2 ^ L) : ℕ) : ℤ) = 2 ^ (L + ec) * (c_odd : ℤ) + ((c * n : ℕ) : ℤ) := by
      have hnat : c * (n + 2 ^ L) = 2 ^ (L + ec) * c_odd + c * n := by
        rw [mul_add, pow_add, ← hc_eq]; ring
      exact_mod_cast hnat
    have h2m_per : ∀ m : ℕ, ((2 * m * (n + 2 ^ L) : ℕ) : ℤ) = 2 ^ (L + 1) * (m : ℤ) + ((2 * m * n : ℕ) : ℤ) := by
      intro m; have hnat : 2 * m * (n + 2 ^ L) = 2 ^ (L + 1) * m + 2 * m * n := by rw [pow_succ']; ring
      exact_mod_cast hnat
    have hm_per : ∀ m : ℕ, ((m * (n + 2 ^ L) : ℕ) : ℤ) = 2 ^ L * (m : ℤ) + ((m * n : ℕ) : ℤ) := by
      intro m; have hnat : m * (n + 2 ^ L) = 2 ^ L * m + m * n := by ring
      exact_mod_cast hnat
    dsimp only [BadMod]
    simp_rw [ha_per, hc_per, h2m_per, hm_per, coalPred_periodic_w289]
  set N_small : ℕ := Nat.floor ((X : ℝ) ^ ((7 : ℝ) / 8))
  have hGood_of : ∀ n ∈ Finset.Icc 1 X, N_small < n → ¬ BadMod n →
      ((∃ t : ℕ, (Collatz.iter t (a * n + b) : ℝ) < B n) ↔
       (∃ t : ℕ, (Collatz.iter t (c * n + d) : ℝ) < B n)) ∧
      ((∃ t : ℕ, (Collatz.iter t (a * n + b) : ℝ) < B n) →
        (tauComp (fun _ => B n) (a * n + b) : ℤ) - (tauComp (fun _ => B n) (c * n + d) : ℤ) = (u₁ : ℤ) - (u₂ : ℤ) ∧
        (kSyr (fun _ => B n) (a * n + b) : ℤ) - (kSyr (fun _ => B n) (c * n + d) : ℤ) = (v₂ : ℤ) - (v₁ : ℤ) ∧
        (tauOrig (fun _ => B n) (a * n + b) : ℤ) - (tauOrig (fun _ => B n) (c * n + d) : ℤ) =
          ((u₁ : ℤ) - (u₂ : ℤ)) - ((v₁ : ℤ) - (v₂ : ℤ))) := by
    intro n hnIcc hn_big hgood
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
    dsimp only [BadMod] at hgood
    push Not at hgood
    obtain ⟨hgb, hgd, hgv2, hgv1⟩ := hgood
    have hn_gt_X78 : (X : ℝ) ^ ((7 : ℝ) / 8) < (n : ℝ) := Nat.lt_of_floor_lt hn_big
    have hpow_le_sqrt : (2 : ℝ) ^ (L + E) < Real.sqrt (n : ℝ) := by
      have h2LE : (2 : ℝ) ^ (L + E) ≤ (X : ℝ) ^ ((3 : ℝ) / 8) := by
        calc (2 : ℝ) ^ (L + E) = (2 : ℝ) ^ L * (2 : ℝ) ^ E := pow_add 2 L E
          _ ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (E + 2) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right E 2)) (by positivity)
          _ ≤ (X : ℝ) ^ ((1 : ℝ) / 8) * (X : ℝ) ^ ((1 : ℝ) / 4) :=
              mul_le_mul h2L_le_X18 h2E_lt_X14 (by positivity) (by positivity)
          _ = (X : ℝ) ^ ((3 : ℝ) / 8) := by rw [← Real.rpow_add hX_pos]; norm_num
      have hX38_lt : (X : ℝ) ^ ((3 : ℝ) / 8) < Real.sqrt (n : ℝ) := by
        have h1 : ((X : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 < (n : ℝ) := by
          calc ((X : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 = (X : ℝ) ^ ((6 : ℝ) / 8) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
            _ ≤ (X : ℝ) ^ ((7 : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
            _ < (n : ℝ) := hn_gt_X78
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (X : ℝ) ^ ((3 : ℝ) / 8))]
        exact Real.sqrt_lt_sqrt (by positivity) h1
      exact lt_of_le_of_lt h2LE hX38_lt
    exact shift_law_pointwise_w289 a b c d u₁ u₂ v₁ v₂ ea ec a_odd c_odd L n B
      ha hc hn1 ha_eq hc_eq he_rel hodd_rel (hB n hn1) hpow_le_sqrt hgb hgd hgv2 hgv1
  -- Union bound on `BadMod` over `Finset.range (2 ^ L)`:
  have hBadMod_dens : (((Finset.range (2 ^ L)).filter BadMod).card : ℝ) / (2 ^ L : ℝ) ≤
      K_bad / Real.sqrt (L : ℝ) := by
    have h2L_pos : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_ge1
    -- Bound each disjunct on `Finset.range (2^L)`:
    have hterm_b : (((Finset.range (2 ^ L)).filter (fun n : ℕ => b ≠ 0 ∧ ¬ coalPred_qb 3 1 (b : ℤ) (L + ea) ((a * n : ℕ) : ℤ))).card : ℝ) / (2 ^ L : ℝ) ≤
        (2 ^ ea : ℝ) * C₁ * Real.log ((b : ℝ) + 2) / Real.sqrt (L : ℝ) := by
      by_cases hb0 : b = 0
      · simp [hb0]; positivity
      · have hinj : ((Finset.range (2 ^ L)).filter (fun n : ℕ => b ≠ 0 ∧ ¬ coalPred_qb 3 1 (b : ℤ) (L + ea) ((a * n : ℕ) : ℤ))).card ≤
            ((Finset.range (2 ^ (L + ea))).filter (fun r : ℕ => ¬ coalPred_qb 3 1 (b : ℤ) (L + ea) (r : ℤ))).card := by
          refine Finset.card_le_card_of_injOn (fun (n : ℕ) => (a * n) % 2 ^ (L + ea)) ?_ ?_
          · intro n hn
            rcases Finset.mem_filter.mp hn with ⟨_, _, hbad⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity : 0 < 2 ^ (L + ea))), ?_⟩
            intro hgood; apply hbad
            have hdiv : ((a * n : ℕ) : ℤ) = 2 ^ (L + ea) * (((a * n) / 2 ^ (L + ea) : ℕ) : ℤ) +
                (((a * n) % 2 ^ (L + ea) : ℕ) : ℤ) := by
              have := Nat.div_add_mod (a * n) (2 ^ (L + ea)); exact_mod_cast this.symm
            rw [hdiv, coalPred_periodic_w289]; exact hgood
          · intro n₁ h₁ n₂ h₂ heq
            have hlt1 : n₁ < 2 ^ L := Finset.mem_range.mp (Finset.mem_filter.mp h₁).1
            have hlt2 : n₂ < 2 ^ L := Finset.mem_range.mp (Finset.mem_filter.mp h₂).1
            have hpow : 2 ^ (L + ea) = 2 ^ ea * 2 ^ L := by rw [pow_add, mul_comm]
            have hmod1 : (2 ^ ea * (a_odd * n₁)) % (2 ^ ea * 2 ^ L) = (2 ^ ea * (a_odd * n₂)) % (2 ^ ea * 2 ^ L) := by
              have heq' : (a * n₁) % 2 ^ (L + ea) = (a * n₂) % 2 ^ (L + ea) := heq
              rw [hpow, ← ha_eq, mul_assoc, mul_assoc] at heq'; exact heq'
            rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod1
            have hmeq : a_odd * n₁ ≡ a_odd * n₂ [MOD 2 ^ L] := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ ea) hmod1
            have hcop : Nat.Coprime a_odd (2 ^ L) :=
              ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm.pow_right L
            have hmeq' := Nat.ModEq.cancel_left_of_coprime hcop.symm hmeq
            rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmeq'
        have hfl := (hFL (L + ea) (by omega) (b : ℤ) (by exact_mod_cast hb0)).2.2
        have habs : |((b : ℤ) : ℝ)| = (b : ℝ) := abs_of_nonneg (Nat.cast_nonneg b)
        rw [habs] at hfl
        have hcard_eq : (((Finset.range (2 ^ (L + ea))).filter (fun r : ℕ => ¬ coalPred_qb 3 1 (b : ℤ) (L + ea) (r : ℤ))).card : ℝ) /
            (2 ^ (L + ea) : ℝ) = 1 - c_plus (b : ℤ) (L + ea) := by
          have hsum := card_filter_add_not_w289 (Finset.range (2 ^ (L + ea))) (fun r : ℕ => coalPred_qb 3 1 (b : ℤ) (L + ea) (r : ℤ))
          rw [Finset.card_range] at hsum
          have hsumR : (((Finset.range (2 ^ (L + ea))).filter (fun r : ℕ => ¬ coalPred_qb 3 1 (b : ℤ) (L + ea) (r : ℤ))).card : ℝ) +
              (((Finset.range (2 ^ (L + ea))).filter (fun r : ℕ => coalPred_qb 3 1 (b : ℤ) (L + ea) (r : ℤ))).card : ℝ) = (2 ^ (L + ea) : ℝ) := by
            exact_mod_cast (by omega : ((Finset.range (2 ^ (L + ea))).filter (fun r : ℕ => ¬ coalPred_qb 3 1 (b : ℤ) (L + ea) (r : ℤ))).card +
              ((Finset.range (2 ^ (L + ea))).filter (fun r : ℕ => coalPred_qb 3 1 (b : ℤ) (L + ea) (r : ℤ))).card = 2 ^ (L + ea))
          unfold c_plus c_qb; rw [eq_sub_iff_add_eq, ← add_div, hsumR, div_self (by positivity)]
        calc _ ≤ (((Finset.range (2 ^ (L + ea))).filter (fun r : ℕ => ¬ coalPred_qb 3 1 (b : ℤ) (L + ea) (r : ℤ))).card : ℝ) / (2 ^ L : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hinj) h2L_pos.le
          _ = (2 ^ ea : ℝ) * ((((Finset.range (2 ^ (L + ea))).filter (fun r : ℕ => ¬ coalPred_qb 3 1 (b : ℤ) (L + ea) (r : ℤ))).card : ℝ) / (2 ^ (L + ea) : ℝ)) := by
              have hp : (2 : ℝ) ^ (L + ea) = (2 : ℝ) ^ L * (2 : ℝ) ^ ea := pow_add 2 L ea
              rw [hp]; field_simp
          _ = (2 ^ ea : ℝ) * (1 - c_plus (b : ℤ) (L + ea)) := by rw [hcard_eq]
          _ ≤ (2 ^ ea : ℝ) * (C₁ * Real.log ((b : ℝ) + 2) / Real.sqrt ((L + ea : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hfl (by positivity)
          _ ≤ (2 ^ ea : ℝ) * (C₁ * Real.log ((b : ℝ) + 2) / Real.sqrt (L : ℝ)) := by
              have hsq : Real.sqrt (L : ℝ) ≤ Real.sqrt ((L + ea : ℕ) : ℝ) :=
                Real.sqrt_le_sqrt (by exact_mod_cast (show L ≤ L + ea by omega))
              exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
                (mul_nonneg hC₁_pos.le (Real.log_nonneg (by have : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b; linarith)))
                (Real.sqrt_pos.mpr hL_pos) hsq) (by positivity)
          _ = _ := by ring
    have hterm_d : (((Finset.range (2 ^ L)).filter (fun n : ℕ => d ≠ 0 ∧ ¬ coalPred_qb 3 1 (d : ℤ) (L + ec) ((c * n : ℕ) : ℤ))).card : ℝ) / (2 ^ L : ℝ) ≤
        (2 ^ ec : ℝ) * C₁ * Real.log ((d : ℝ) + 2) / Real.sqrt (L : ℝ) := by
      by_cases hd0 : d = 0
      · simp [hd0]; positivity
      · have hinj : ((Finset.range (2 ^ L)).filter (fun n : ℕ => d ≠ 0 ∧ ¬ coalPred_qb 3 1 (d : ℤ) (L + ec) ((c * n : ℕ) : ℤ))).card ≤
            ((Finset.range (2 ^ (L + ec))).filter (fun r : ℕ => ¬ coalPred_qb 3 1 (d : ℤ) (L + ec) (r : ℤ))).card := by
          refine Finset.card_le_card_of_injOn (fun (n : ℕ) => (c * n) % 2 ^ (L + ec)) ?_ ?_
          · intro n hn
            rcases Finset.mem_filter.mp hn with ⟨_, _, hbad⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity : 0 < 2 ^ (L + ec))), ?_⟩
            intro hgood; apply hbad
            have hdiv : ((c * n : ℕ) : ℤ) = 2 ^ (L + ec) * (((c * n) / 2 ^ (L + ec) : ℕ) : ℤ) +
                (((c * n) % 2 ^ (L + ec) : ℕ) : ℤ) := by
              have := Nat.div_add_mod (c * n) (2 ^ (L + ec)); exact_mod_cast this.symm
            rw [hdiv, coalPred_periodic_w289]; exact hgood
          · intro n₁ h₁ n₂ h₂ heq
            have hlt1 : n₁ < 2 ^ L := Finset.mem_range.mp (Finset.mem_filter.mp h₁).1
            have hlt2 : n₂ < 2 ^ L := Finset.mem_range.mp (Finset.mem_filter.mp h₂).1
            have hpow : 2 ^ (L + ec) = 2 ^ ec * 2 ^ L := by rw [pow_add, mul_comm]
            have hmod1 : (2 ^ ec * (c_odd * n₁)) % (2 ^ ec * 2 ^ L) = (2 ^ ec * (c_odd * n₂)) % (2 ^ ec * 2 ^ L) := by
              have heq' : (c * n₁) % 2 ^ (L + ec) = (c * n₂) % 2 ^ (L + ec) := heq
              rw [hpow, ← hc_eq, mul_assoc, mul_assoc] at heq'; exact heq'
            rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod1
            have hmeq : c_odd * n₁ ≡ c_odd * n₂ [MOD 2 ^ L] := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ ec) hmod1
            have hcop : Nat.Coprime c_odd (2 ^ L) :=
              ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm.pow_right L
            have hmeq' := Nat.ModEq.cancel_left_of_coprime hcop.symm hmeq
            rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmeq'
        have hfl := (hFL (L + ec) (by omega) (d : ℤ) (by exact_mod_cast hd0)).2.2
        have habs : |((d : ℤ) : ℝ)| = (d : ℝ) := abs_of_nonneg (Nat.cast_nonneg d)
        rw [habs] at hfl
        have hcard_eq : (((Finset.range (2 ^ (L + ec))).filter (fun r : ℕ => ¬ coalPred_qb 3 1 (d : ℤ) (L + ec) (r : ℤ))).card : ℝ) /
            (2 ^ (L + ec) : ℝ) = 1 - c_plus (d : ℤ) (L + ec) := by
          have hsum := card_filter_add_not_w289 (Finset.range (2 ^ (L + ec))) (fun r : ℕ => coalPred_qb 3 1 (d : ℤ) (L + ec) (r : ℤ))
          rw [Finset.card_range] at hsum
          have hsumR : (((Finset.range (2 ^ (L + ec))).filter (fun r : ℕ => ¬ coalPred_qb 3 1 (d : ℤ) (L + ec) (r : ℤ))).card : ℝ) +
              (((Finset.range (2 ^ (L + ec))).filter (fun r : ℕ => coalPred_qb 3 1 (d : ℤ) (L + ec) (r : ℤ))).card : ℝ) = (2 ^ (L + ec) : ℝ) := by
            exact_mod_cast (by omega : ((Finset.range (2 ^ (L + ec))).filter (fun r : ℕ => ¬ coalPred_qb 3 1 (d : ℤ) (L + ec) (r : ℤ))).card +
              ((Finset.range (2 ^ (L + ec))).filter (fun r : ℕ => coalPred_qb 3 1 (d : ℤ) (L + ec) (r : ℤ))).card = 2 ^ (L + ec))
          unfold c_plus c_qb; rw [eq_sub_iff_add_eq, ← add_div, hsumR, div_self (by positivity)]
        calc _ ≤ (((Finset.range (2 ^ (L + ec))).filter (fun r : ℕ => ¬ coalPred_qb 3 1 (d : ℤ) (L + ec) (r : ℤ))).card : ℝ) / (2 ^ L : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hinj) h2L_pos.le
          _ = (2 ^ ec : ℝ) * ((((Finset.range (2 ^ (L + ec))).filter (fun r : ℕ => ¬ coalPred_qb 3 1 (d : ℤ) (L + ec) (r : ℤ))).card : ℝ) / (2 ^ (L + ec) : ℝ)) := by
              have hp : (2 : ℝ) ^ (L + ec) = (2 : ℝ) ^ L * (2 : ℝ) ^ ec := pow_add 2 L ec
              rw [hp]; field_simp
          _ = (2 ^ ec : ℝ) * (1 - c_plus (d : ℤ) (L + ec)) := by rw [hcard_eq]
          _ ≤ (2 ^ ec : ℝ) * (C₁ * Real.log ((d : ℝ) + 2) / Real.sqrt ((L + ec : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hfl (by positivity)
          _ ≤ (2 ^ ec : ℝ) * (C₁ * Real.log ((d : ℝ) + 2) / Real.sqrt (L : ℝ)) := by
              have hsq : Real.sqrt (L : ℝ) ≤ Real.sqrt ((L + ec : ℕ) : ℝ) :=
                Real.sqrt_le_sqrt (by exact_mod_cast (show L ≤ L + ec by omega))
              exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
                (mul_nonneg hC₁_pos.le (Real.log_nonneg (by have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith)))
                (Real.sqrt_pos.mpr hL_pos) hsq) (by positivity)
          _ = _ := by ring
    have hterm_hmul3 : ∀ (m₀ v_cnt : ℕ), m₀ % 2 = 1 →
        (((Finset.range (2 ^ L)).filter (fun n => ∃ j < v_cnt,
          ¬ coalPred_qb 3 1 1 (L + 1) ((2 * (m₀ * 3 ^ j) * n : ℕ) : ℤ) ∨
          ¬ coalPred_qb 3 1 2 L ((m₀ * 3 ^ (j + 1) * n : ℕ) : ℤ))).card : ℝ) / (2 ^ L : ℝ) ≤
        (v_cnt : ℝ) * C₁ * (2 * Real.log 3 + Real.log 4) / Real.sqrt (L : ℝ) := by
      intro m₀ v_cnt hm₀
      have hsub : (Finset.range (2 ^ L)).filter (fun n => ∃ j < v_cnt,
          ¬ coalPred_qb 3 1 1 (L + 1) ((2 * (m₀ * 3 ^ j) * n : ℕ) : ℤ) ∨
          ¬ coalPred_qb 3 1 2 L ((m₀ * 3 ^ (j + 1) * n : ℕ) : ℤ)) ⊆
          (Finset.range v_cnt).biUnion (fun j =>
            ((Finset.range (2 ^ L)).filter (fun n => ¬ coalPred_qb 3 1 1 (L + 1) ((2 * (m₀ * 3 ^ j) * n : ℕ) : ℤ))) ∪
            ((Finset.range (2 ^ L)).filter (fun n => ¬ coalPred_qb 3 1 2 L ((m₀ * 3 ^ (j + 1) * n : ℕ) : ℤ)))) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnr, j, hj, hdisj⟩
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, ?_⟩
        rcases hdisj with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnr, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnr, h2⟩)
      have hcard : ((Finset.range (2 ^ L)).filter (fun n => ∃ j < v_cnt,
          ¬ coalPred_qb 3 1 1 (L + 1) ((2 * (m₀ * 3 ^ j) * n : ℕ) : ℤ) ∨
          ¬ coalPred_qb 3 1 2 L ((m₀ * 3 ^ (j + 1) * n : ℕ) : ℤ))).card ≤
          ∑ j ∈ Finset.range v_cnt,
            (((Finset.range (2 ^ L)).filter (fun n => ¬ coalPred_qb 3 1 1 (L + 1) ((2 * (m₀ * 3 ^ j) * n : ℕ) : ℤ))).card +
             ((Finset.range (2 ^ L)).filter (fun n => ¬ coalPred_qb 3 1 2 L ((m₀ * 3 ^ (j + 1) * n : ℕ) : ℤ))).card) :=
        (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_union_le _ _))
      have hcardR : (((Finset.range (2 ^ L)).filter (fun n => ∃ j < v_cnt,
          ¬ coalPred_qb 3 1 1 (L + 1) ((2 * (m₀ * 3 ^ j) * n : ℕ) : ℤ) ∨
          ¬ coalPred_qb 3 1 2 L ((m₀ * 3 ^ (j + 1) * n : ℕ) : ℤ))).card : ℝ) / (2 ^ L : ℝ) ≤
          ∑ j ∈ Finset.range v_cnt,
            ((((Finset.range (2 ^ L)).filter (fun n => ¬ coalPred_qb 3 1 1 (L + 1) ((2 * (m₀ * 3 ^ j) * n : ℕ) : ℤ))).card : ℝ) / (2 ^ L : ℝ) +
             (((Finset.range (2 ^ L)).filter (fun n => ¬ coalPred_qb 3 1 2 L ((m₀ * 3 ^ (j + 1) * n : ℕ) : ℤ))).card : ℝ) / (2 ^ L : ℝ)) := by
        simp_rw [← add_div, ← Finset.sum_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) h2L_pos.le
      have hterm_j : ∀ j ∈ Finset.range v_cnt,
          ((((Finset.range (2 ^ L)).filter (fun n => ¬ coalPred_qb 3 1 1 (L + 1) ((2 * (m₀ * 3 ^ j) * n : ℕ) : ℤ))).card : ℝ) / (2 ^ L : ℝ) +
           (((Finset.range (2 ^ L)).filter (fun n => ¬ coalPred_qb 3 1 2 L ((m₀ * 3 ^ (j + 1) * n : ℕ) : ℤ))).card : ℝ) / (2 ^ L : ℝ)) ≤
          C₁ * (2 * Real.log 3 + Real.log 4) / Real.sqrt (L : ℝ) := by
        intro j _
        have hoddj : (m₀ * 3 ^ j) % 2 = 1 := by
          have h3 : (3 ^ j) % 2 = 1 := Nat.odd_iff.mp (Odd.pow ⟨1, rfl⟩)
          rw [Nat.mul_mod, hm₀, h3]
        have hoddj1 : (m₀ * 3 ^ (j + 1)) % 2 = 1 := by
          have h3 : (3 ^ (j + 1)) % 2 = 1 := Nat.odd_iff.mp (Odd.pow ⟨1, rfl⟩)
          rw [Nat.mul_mod, hm₀, h3]
        have h1 := bad_count_mul_two_odd_le 1 L (m₀ * 3 ^ j) hoddj
        have h2 := bad_count_mul_odd_le 2 L (m₀ * 3 ^ (j + 1)) hoddj1
        have hfl1 := (hFL (L + 1) (by omega) 1 (by decide)).2.2
        have hfl2 := (hFL L hL_ge1 2 (by decide)).2.2
        have hsq : Real.sqrt (L : ℝ) ≤ Real.sqrt ((L + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast (show L ≤ L + 1 by omega))
        have hfl1' : 1 - c_plus 1 (L + 1) ≤ C₁ * Real.log 3 / Real.sqrt (L : ℝ) := by
          have h3 : |((1 : ℤ) : ℝ)| + 2 = (3 : ℝ) := by norm_num
          rw [h3] at hfl1
          exact hfl1.trans (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hL_pos) hsq)
        have hfl2' : 1 - c_plus 2 L ≤ C₁ * Real.log 4 / Real.sqrt (L : ℝ) := by
          have h4 : |((2 : ℤ) : ℝ)| + 2 = (4 : ℝ) := by norm_num
          rwa [h4] at hfl2
        have hsum_le : 2 * (1 - c_plus 1 (L + 1)) + (1 - c_plus 2 L) ≤
            C₁ * (2 * Real.log 3 + Real.log 4) / Real.sqrt (L : ℝ) := by
          have := add_le_add (mul_le_mul_of_nonneg_left hfl1' (by norm_num : (0 : ℝ) ≤ 2)) hfl2'
          linarith [show 2 * (C₁ * Real.log 3 / Real.sqrt (L : ℝ)) + C₁ * Real.log 4 / Real.sqrt (L : ℝ) =
              C₁ * (2 * Real.log 3 + Real.log 4) / Real.sqrt (L : ℝ) by ring]
        linarith
      calc _ ≤ ∑ _j ∈ Finset.range v_cnt, C₁ * (2 * Real.log 3 + Real.log 4) / Real.sqrt (L : ℝ) :=
            hcardR.trans (Finset.sum_le_sum hterm_j)
        _ = (v_cnt : ℝ) * C₁ * (2 * Real.log 3 + Real.log 4) / Real.sqrt (L : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hcard_union : ((Finset.range (2 ^ L)).filter BadMod).card ≤
        ((Finset.range (2 ^ L)).filter (fun n => b ≠ 0 ∧ ¬ coalPred_qb 3 1 (b : ℤ) (L + ea) ((a * n : ℕ) : ℤ))).card +
        ((Finset.range (2 ^ L)).filter (fun n => d ≠ 0 ∧ ¬ coalPred_qb 3 1 (d : ℤ) (L + ec) ((c * n : ℕ) : ℤ))).card +
        ((Finset.range (2 ^ L)).filter (fun n => ∃ j < v₂,
          ¬ coalPred_qb 3 1 1 (L + 1) ((2 * (a_odd * 3 ^ j) * n : ℕ) : ℤ) ∨
          ¬ coalPred_qb 3 1 2 L ((a_odd * 3 ^ (j + 1) * n : ℕ) : ℤ))).card +
        ((Finset.range (2 ^ L)).filter (fun n => ∃ j < v₁,
          ¬ coalPred_qb 3 1 1 (L + 1) ((2 * (c_odd * 3 ^ j) * n : ℕ) : ℤ) ∨
          ¬ coalPred_qb 3 1 2 L ((c_odd * 3 ^ (j + 1) * n : ℕ) : ℤ))).card := by
      have hsub : (Finset.range (2 ^ L)).filter BadMod ⊆
          (((Finset.range (2 ^ L)).filter (fun n => b ≠ 0 ∧ ¬ coalPred_qb 3 1 (b : ℤ) (L + ea) ((a * n : ℕ) : ℤ))) ∪
           ((Finset.range (2 ^ L)).filter (fun n => d ≠ 0 ∧ ¬ coalPred_qb 3 1 (d : ℤ) (L + ec) ((c * n : ℕ) : ℤ)))) ∪
          (((Finset.range (2 ^ L)).filter (fun n => ∃ j < v₂,
             ¬ coalPred_qb 3 1 1 (L + 1) ((2 * (a_odd * 3 ^ j) * n : ℕ) : ℤ) ∨
             ¬ coalPred_qb 3 1 2 L ((a_odd * 3 ^ (j + 1) * n : ℕ) : ℤ))) ∪
           ((Finset.range (2 ^ L)).filter (fun n => ∃ j < v₁,
             ¬ coalPred_qb 3 1 1 (L + 1) ((2 * (c_odd * 3 ^ j) * n : ℕ) : ℤ) ∨
             ¬ coalPred_qb 3 1 2 L ((c_odd * 3 ^ (j + 1) * n : ℕ) : ℤ)))) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hr, hbad⟩
        rcases hbad with h1 | h2 | h3 | h4
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, h1⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, h3⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, h4⟩))
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le
        (((Finset.range (2 ^ L)).filter (fun n => b ≠ 0 ∧ ¬ coalPred_qb 3 1 (b : ℤ) (L + ea) ((a * n : ℕ) : ℤ))) ∪
         ((Finset.range (2 ^ L)).filter (fun n => d ≠ 0 ∧ ¬ coalPred_qb 3 1 (d : ℤ) (L + ec) ((c * n : ℕ) : ℤ))))
        (((Finset.range (2 ^ L)).filter (fun n => ∃ j < v₂,
           ¬ coalPred_qb 3 1 1 (L + 1) ((2 * (a_odd * 3 ^ j) * n : ℕ) : ℤ) ∨
           ¬ coalPred_qb 3 1 2 L ((a_odd * 3 ^ (j + 1) * n : ℕ) : ℤ))) ∪
         ((Finset.range (2 ^ L)).filter (fun n => ∃ j < v₁,
           ¬ coalPred_qb 3 1 1 (L + 1) ((2 * (c_odd * 3 ^ j) * n : ℕ) : ℤ) ∨
           ¬ coalPred_qb 3 1 2 L ((c_odd * 3 ^ (j + 1) * n : ℕ) : ℤ))))
      have h3 := Finset.card_union_le
        ((Finset.range (2 ^ L)).filter (fun n => b ≠ 0 ∧ ¬ coalPred_qb 3 1 (b : ℤ) (L + ea) ((a * n : ℕ) : ℤ)))
        ((Finset.range (2 ^ L)).filter (fun n => d ≠ 0 ∧ ¬ coalPred_qb 3 1 (d : ℤ) (L + ec) ((c * n : ℕ) : ℤ)))
      have h4 := Finset.card_union_le
        ((Finset.range (2 ^ L)).filter (fun n => ∃ j < v₂,
           ¬ coalPred_qb 3 1 1 (L + 1) ((2 * (a_odd * 3 ^ j) * n : ℕ) : ℤ) ∨
           ¬ coalPred_qb 3 1 2 L ((a_odd * 3 ^ (j + 1) * n : ℕ) : ℤ)))
        ((Finset.range (2 ^ L)).filter (fun n => ∃ j < v₁,
           ¬ coalPred_qb 3 1 1 (L + 1) ((2 * (c_odd * 3 ^ j) * n : ℕ) : ℤ) ∨
           ¬ coalPred_qb 3 1 2 L ((c_odd * 3 ^ (j + 1) * n : ℕ) : ℤ)))
      omega
    have hcard_div : (((Finset.range (2 ^ L)).filter BadMod).card : ℝ) / (2 ^ L : ℝ) ≤
        (((Finset.range (2 ^ L)).filter (fun n => b ≠ 0 ∧ ¬ coalPred_qb 3 1 (b : ℤ) (L + ea) ((a * n : ℕ) : ℤ))).card : ℝ) / (2 ^ L : ℝ) +
        (((Finset.range (2 ^ L)).filter (fun n => d ≠ 0 ∧ ¬ coalPred_qb 3 1 (d : ℤ) (L + ec) ((c * n : ℕ) : ℤ))).card : ℝ) / (2 ^ L : ℝ) +
        (((Finset.range (2 ^ L)).filter (fun n => ∃ j < v₂,
          ¬ coalPred_qb 3 1 1 (L + 1) ((2 * (a_odd * 3 ^ j) * n : ℕ) : ℤ) ∨
          ¬ coalPred_qb 3 1 2 L ((a_odd * 3 ^ (j + 1) * n : ℕ) : ℤ))).card : ℝ) / (2 ^ L : ℝ) +
        (((Finset.range (2 ^ L)).filter (fun n => ∃ j < v₁,
          ¬ coalPred_qb 3 1 1 (L + 1) ((2 * (c_odd * 3 ^ j) * n : ℕ) : ℤ) ∨
          ¬ coalPred_qb 3 1 2 L ((c_odd * 3 ^ (j + 1) * n : ℕ) : ℤ))).card : ℝ) / (2 ^ L : ℝ) := by
      simp_rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_union) h2L_pos.le
    have h3 := hterm_hmul3 a_odd v₂ ha_odd
    have h4 := hterm_hmul3 c_odd v₁ hc_odd
    dsimp only [K_bad]; push_cast
    linarith [show ((2 ^ ea : ℝ) * C₁ * Real.log ((b : ℝ) + 2) + (2 ^ ec : ℝ) * C₁ * Real.log ((d : ℝ) + 2) +
          ((v₂ : ℝ) + (v₁ : ℝ)) * C₁ * (2 * Real.log 3 + Real.log 4)) / Real.sqrt (L : ℝ) =
        (2 ^ ea : ℝ) * C₁ * Real.log ((b : ℝ) + 2) / Real.sqrt (L : ℝ) +
        (2 ^ ec : ℝ) * C₁ * Real.log ((d : ℝ) + 2) / Real.sqrt (L : ℝ) +
        (v₂ : ℝ) * C₁ * (2 * Real.log 3 + Real.log 4) / Real.sqrt (L : ℝ) +
        (v₁ : ℝ) * C₁ * (2 * Real.log 3 + Real.log 4) / Real.sqrt (L : ℝ) by ring]
  -- Count total exceptions in `Icc 1 X` as `≤ N_small + #{n ∈ Icc 1 X | BadMod n}`!
  let ExcPred : ℕ → Prop := fun n =>
    ¬ (((∃ t : ℕ, (Collatz.iter t (a * n + b) : ℝ) < B n) ↔
        (∃ t : ℕ, (Collatz.iter t (c * n + d) : ℝ) < B n)) ∧
       ((∃ t : ℕ, (Collatz.iter t (a * n + b) : ℝ) < B n) →
         (tauComp (fun _ => B n) (a * n + b) : ℤ) - (tauComp (fun _ => B n) (c * n + d) : ℤ) = (u₁ : ℤ) - (u₂ : ℤ) ∧
         (kSyr (fun _ => B n) (a * n + b) : ℤ) - (kSyr (fun _ => B n) (c * n + d) : ℤ) = (v₂ : ℤ) - (v₁ : ℤ) ∧
         (tauOrig (fun _ => B n) (a * n + b) : ℤ) - (tauOrig (fun _ => B n) (c * n + d) : ℤ) =
           ((u₁ : ℤ) - (u₂ : ℤ)) - ((v₁ : ℤ) - (v₂ : ℤ))))
  have hsub_exc : (Finset.Icc 1 X).filter ExcPred ⊆
      Finset.Icc 1 N_small ∪ (Finset.Icc 1 X).filter BadMod := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hIcc, hnot⟩
    by_cases hsm : n ≤ N_small
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc).1, hsm⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hIcc, ?_⟩)
      by_contra hgood; exact hnot (hGood_of n hIcc (by omega) hgood)
  have hcard_tot : (((Finset.Icc 1 X).filter ExcPred).card : ℝ) ≤
      (N_small : ℝ) + (((Finset.Icc 1 X).filter BadMod).card : ℝ) := by
    have h1 := (Finset.card_le_card hsub_exc).trans (Finset.card_union_le _ _)
    rw [Nat.card_Icc] at h1
    have h2 : ((Finset.Icc 1 X).filter ExcPred).card ≤ N_small + ((Finset.Icc 1 X).filter BadMod).card := by omega
    exact_mod_cast h2
  have hper_bd := count_mod_period_le L X BadMod hBadMod_per
  have hQ_le : ((X / 2 ^ L + 1 : ℕ) : ℝ) ≤ (X : ℝ) / (2 ^ L : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one]; gcongr
    exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self X (2 ^ L))
  have hper_div : (((Finset.Icc 1 X).filter BadMod).card : ℝ) / (X : ℝ) ≤
      2 * (K_bad / Real.sqrt (L : ℝ)) := by
    have h2L_le_X : (2 ^ L : ℝ) ≤ (X : ℝ) :=
      h2L_le_X18.trans (by
        calc (X : ℝ) ^ ((1 : ℝ) / 8) ≤ (X : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
          _ = (X : ℝ) := Real.rpow_one _)
    have hQ2 : ((X / 2 ^ L + 1 : ℕ) : ℝ) / (X : ℝ) ≤ 2 / (2 ^ L : ℝ) := by
      rw [div_le_div_iff₀ hX_pos (by positivity)]
      have h1 : ((X / 2 ^ L + 1 : ℕ) : ℝ) * (2 ^ L : ℝ) ≤ (X : ℝ) + (2 ^ L : ℝ) := by
        have := mul_le_mul_of_nonneg_right hQ_le (by positivity : (0 : ℝ) ≤ (2 ^ L : ℝ))
        rwa [add_mul, div_mul_cancel₀ _ (by positivity), one_mul] at this
      linarith
    calc (((Finset.Icc 1 X).filter BadMod).card : ℝ) / (X : ℝ)
        ≤ (((X / 2 ^ L + 1 : ℕ) : ℝ) / (X : ℝ)) * (((Finset.range (2 ^ L)).filter BadMod).card : ℝ) := by
          rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hper_bd hX_pos.le
      _ ≤ (2 / (2 ^ L : ℝ)) * (((Finset.range (2 ^ L)).filter BadMod).card : ℝ) :=
          mul_le_mul_of_nonneg_right hQ2 (Nat.cast_nonneg _)
      _ = 2 * ((((Finset.range (2 ^ L)).filter BadMod).card : ℝ) / (2 ^ L : ℝ)) := by ring
      _ ≤ 2 * (K_bad / Real.sqrt (L : ℝ)) := mul_le_mul_of_nonneg_left hBadMod_dens (by norm_num)
  have hsqrt_L : Real.sqrt (Real.log (X : ℝ)) / 4 ≤ Real.sqrt (L : ℝ) := by
    calc Real.sqrt (Real.log (X : ℝ)) / 4 = Real.sqrt (Real.log (X : ℝ) / 16) := by
          rw [Real.sqrt_div hlogX_pos.le]; norm_num
      _ ≤ Real.sqrt (L : ℝ) := Real.sqrt_le_sqrt hL_ge_log
  have hK_nn : 0 ≤ K_bad := by
    dsimp only [K_bad]
    have hb2 : 0 ≤ Real.log ((b : ℝ) + 2) := Real.log_nonneg (by have : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b; linarith)
    have hd2 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith)
    have h34 : 0 ≤ 2 * Real.log 3 + Real.log 4 := by positivity
    positivity
  have hterm_per : 2 * (K_bad / Real.sqrt (L : ℝ)) ≤ 8 * K_bad / Real.sqrt (Real.log (X : ℝ)) := by
    calc 2 * (K_bad / Real.sqrt (L : ℝ))
        ≤ 2 * (K_bad / (Real.sqrt (Real.log (X : ℝ)) / 4)) := by
          gcongr
      _ = 8 * K_bad / Real.sqrt (Real.log (X : ℝ)) := by ring
  have hterm_sm : (N_small : ℝ) / (X : ℝ) ≤ 8 / Real.sqrt (Real.log (X : ℝ)) := by
    have hN_le : (N_small : ℝ) ≤ (X : ℝ) ^ ((7 : ℝ) / 8) := Nat.floor_le (by positivity)
    have hdiv_le : (N_small : ℝ) / (X : ℝ) ≤ (X : ℝ) ^ (-(1 : ℝ) / 8) := by
      calc (N_small : ℝ) / (X : ℝ) ≤ (X : ℝ) ^ ((7 : ℝ) / 8) / (X : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]; exact div_le_div_of_nonneg_right hN_le hX_pos.le
        _ = (X : ℝ) ^ ((7 : ℝ) / 8 - 1) := (Real.rpow_sub hX_pos _ _).symm
        _ = (X : ℝ) ^ (-(1 : ℝ) / 8) := by norm_num
    have hinv : (X : ℝ) ^ (-(1 : ℝ) / 8) ≤ 8 / Real.log (X : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]
      have he : Real.log (X : ℝ) / 8 ≤ Real.exp (Real.log (X : ℝ) / 8) := by
        linarith [Real.add_one_le_exp (Real.log (X : ℝ) / 8)]
      calc Real.exp (Real.log (X : ℝ) * (-(1 : ℝ) / 8))
          = (Real.exp (Real.log (X : ℝ) / 8))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
        _ ≤ (Real.log (X : ℝ) / 8)⁻¹ := inv_anti₀ (by positivity) he
        _ = 8 / Real.log (X : ℝ) := by rw [inv_div]
    have hlog_ge1 : 1 ≤ Real.log (X : ℝ) := by
      have h1 : (Real.exp 1 : ℝ) ≤ (X : ℝ) := by
        have : Real.exp 1 < 4 := by
          have := Real.exp_one_lt_d9; linarith
        have : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 4 ≤ X by omega)
        linarith
      have := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at this
    have hsq_le : Real.sqrt (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) := by
      calc Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt ((Real.log (X : ℝ)) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.log (X : ℝ) := Real.sqrt_sq hlogX_pos.le
    exact hdiv_le.trans (hinv.trans (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hlogX_pos) hsq_le))
  have hC_ge : 8 * K_bad + 8 ≤ C_aff := le_trans (by linarith) (le_max_right _ _)
  calc (((Finset.Icc 1 X).filter ExcPred).card : ℝ) / (X : ℝ)
      ≤ (N_small : ℝ) / (X : ℝ) + (((Finset.Icc 1 X).filter BadMod).card : ℝ) / (X : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hcard_tot hX_pos.le
    _ ≤ 8 / Real.sqrt (Real.log (X : ℝ)) + 8 * K_bad / Real.sqrt (Real.log (X : ℝ)) :=
        add_le_add hterm_sm (hper_div.trans hterm_per)
    _ = (8 * K_bad + 8) / Real.sqrt (Real.log (X : ℝ)) := by ring
    _ ≤ C_aff / Real.sqrt (Real.log (X : ℝ)) := div_le_div_of_nonneg_right hC_ge (Real.sqrt_nonneg _)

/-- **Pillar 1, Theorem 2 (`theorem_exact_3smooth_stopping_time_shift_law_and_peak_glide_bounds_on_frozen_iter`, `Wave 288C Thms 2A & 2C`):**
Directly on frozen `Collatz.iter`, compressed `TqIter 3`, and Syracuse `kSyr`:
1. **Exact `3`-Smooth Stopping-Time Shift Law (`100%` natural density with explicit `O(1 / √(ln X))` rate):**
   For EVERY `3`-smooth affine pair `(a * n + b, c * n + d)` (`1 ≤ a, c`, `a * 2^u₂ * 3^v₂ = c * 2^u₁ * 3^v₁`),
   there exists `C_aff > 0` such that for EVERY `X ≥ 16` and EVERY threshold function `B : ℕ → ℝ`
   with `∀ n ≥ 1, B n ≤ √n` (including `B _ := 2` on `Basin(1)`!), outside fraction `≤ C_aff / √(ln X)` of
   `n ∈ [1, X]`, `a * n + b` drops `< B n` iff `c * n + d` drops `< B n`, and whenever both drop `< B n`:
   `Δ_comp = u₁ - u₂`, `Δ_syr = v₂ - v₁`, and `Δ_orig = (u₁ - u₂) - (v₁ - v₂)` IDENTICALLY!
2. **Zero-Shift Corollary (`τ_orig(6^m n + b) = τ_orig(n)` for `100%` of `n` on `Basin(1)`):**
   For every `m, b : ℕ`, `100%` of `n ≤ X` satisfy `6^m * n + b ∈ Basin(1) ↔ n ∈ Basin(1)` and
   `n ∈ Basin(1) → tauOrig (fun _ => 2) (6^m * n + b) = tauOrig (fun _ => 2) n`.
3. **Deterministic Peak-Glide Equality Floor `liminf P(M(n+1) = M(n)) ≥ 1/128`:**
   For ALL `m : ℕ`, `peakGlide (128 * m + 124) = peakGlide (128 * m + 125)` deterministically,
   yielding `∀ ε > 0, ∃ X₀, ∀ X ≥ X₀, 1/128 - ε ≤ P_{n ≤ X}(peakGlide (n + 1) = peakGlide n)`. -/
theorem theorem_exact_3smooth_stopping_time_shift_law_and_peak_glide_bounds_on_frozen_iter :
    (∀ (a b c d u₁ u₂ v₁ v₂ : ℕ), 1 ≤ a → 1 ≤ c →
      a * 2 ^ u₂ * 3 ^ v₂ = c * 2 ^ u₁ * 3 ^ v₁ →
      ∃ C_aff : ℝ, 0 < C_aff ∧
        ∀ (X : ℕ), 16 ≤ X →
        ∀ (B : ℕ → ℝ), (∀ n : ℕ, 1 ≤ n → B n ≤ Real.sqrt (n : ℝ)) →
          (((Finset.Icc 1 X).filter (fun n =>
            ¬ (((∃ t : ℕ, (Collatz.iter t (a * n + b) : ℝ) < B n) ↔
                (∃ t : ℕ, (Collatz.iter t (c * n + d) : ℝ) < B n)) ∧
               ((∃ t : ℕ, (Collatz.iter t (a * n + b) : ℝ) < B n) →
                 (tauComp (fun _ => B n) (a * n + b) : ℤ) - (tauComp (fun _ => B n) (c * n + d) : ℤ) = (u₁ : ℤ) - (u₂ : ℤ) ∧
                 (kSyr (fun _ => B n) (a * n + b) : ℤ) - (kSyr (fun _ => B n) (c * n + d) : ℤ) = (v₂ : ℤ) - (v₁ : ℤ) ∧
                 (tauOrig (fun _ => B n) (a * n + b) : ℤ) - (tauOrig (fun _ => B n) (c * n + d) : ℤ) =
                   ((u₁ : ℤ) - (u₂ : ℤ)) - ((v₁ : ℤ) - (v₂ : ℤ)))))).card : ℝ) / (X : ℝ) ≤
            C_aff / Real.sqrt (Real.log (X : ℝ))) ∧
    (∀ (m b : ℕ) (ε : ℝ), 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      1 - ε ≤ (((Finset.Icc 1 X).filter (fun n =>
        ((∃ t : ℕ, Collatz.iter t (6 ^ m * n + b) = 1) ↔ (∃ t : ℕ, Collatz.iter t n = 1)) ∧
        ((∃ t : ℕ, Collatz.iter t n = 1) →
          tauOrig (fun _ => 2) (6 ^ m * n + b) = tauOrig (fun _ => 2) n))).card : ℝ) / (X : ℝ)) ∧
    ((∀ m : ℕ, peakGlide (128 * m + 124) = peakGlide (128 * m + 125)) ∧
     (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
       (1 : ℝ) / 128 - ε ≤
         (((Finset.Icc 1 X).filter (fun n => peakGlide (n + 1) = peakGlide n)).card : ℝ) / (X : ℝ))) := by
  have hpart1 := shift_law_part1_w289
  -- Part 2: Zero-shift corollary `τ_orig(6^m * n + b) = τ_orig(n)` on `Basin(1)`!
  have hpart2 : ∀ (m b : ℕ) (ε : ℝ), 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      1 - ε ≤ (((Finset.Icc 1 X).filter (fun n =>
        ((∃ t : ℕ, Collatz.iter t (6 ^ m * n + b) = 1) ↔ (∃ t : ℕ, Collatz.iter t n = 1)) ∧
        ((∃ t : ℕ, Collatz.iter t n = 1) →
          tauOrig (fun _ => 2) (6 ^ m * n + b) = tauOrig (fun _ => 2) n))).card : ℝ) / (X : ℝ) := by
    intro m b ε hε
    have hrel : 6 ^ m * 2 ^ 0 * 3 ^ 0 = 1 * 2 ^ m * 3 ^ m := by
      rw [pow_zero, pow_zero, mul_one, mul_one, one_mul, ← mul_pow]; rfl
    obtain ⟨C_aff, hC_pos, hbd⟩ := hpart1 (6 ^ m) b 1 0 m 0 m 0 (Nat.one_le_pow m 6 (by decide)) le_rfl hrel
    set X₀ : ℕ := max 16 (max (Nat.ceil (Real.exp ((2 * C_aff / ε) ^ 2)) + 1) (Nat.ceil (8 / ε) + 1))
    refine ⟨X₀, fun X hX => ?_⟩
    have hX16 : 16 ≤ X := le_trans (le_max_left _ _) hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    let B : ℕ → ℝ := fun n => if n ≤ 3 then 1 else 2
    have hB : ∀ n : ℕ, 1 ≤ n → B n ≤ Real.sqrt (n : ℝ) := by
      intro n hn; dsimp only [B]
      split_ifs with h3
      · calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hn)
      · calc (2 : ℝ) = Real.sqrt 4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (show 4 ≤ n by omega))
    have hexc := hbd X hX16 B hB
    -- For `n ≥ 4`, `B n = 2`, so `(Collatz.iter t k : ℝ) < B n ↔ Collatz.iter t k = 1` (for `k ≥ 1`)!
    have hpos_iter : ∀ k t : ℕ, 1 ≤ k → 1 ≤ Collatz.iter t k := by
      intro k t hk; induction t generalizing k with
      | zero => exact hk
      | succ t ih => exact ih (Collatz.step k) (by unfold Collatz.step; split_ifs <;> omega)
    let GoodP : ℕ → Prop := fun n =>
      ((∃ t : ℕ, Collatz.iter t (6 ^ m * n + b) = 1) ↔ (∃ t : ℕ, Collatz.iter t n = 1)) ∧
      ((∃ t : ℕ, Collatz.iter t n = 1) →
        tauOrig (fun _ => 2) (6 ^ m * n + b) = tauOrig (fun _ => 2) n)
    let ShiftBad : ℕ → Prop := fun n =>
      ¬ (((∃ t : ℕ, (Collatz.iter t (6 ^ m * n + b) : ℝ) < B n) ↔
          (∃ t : ℕ, (Collatz.iter t (1 * n + 0) : ℝ) < B n)) ∧
         ((∃ t : ℕ, (Collatz.iter t (6 ^ m * n + b) : ℝ) < B n) →
           (tauComp (fun _ => B n) (6 ^ m * n + b) : ℤ) - (tauComp (fun _ => B n) (1 * n + 0) : ℤ) = (m : ℤ) - (0 : ℤ) ∧
           (kSyr (fun _ => B n) (6 ^ m * n + b) : ℤ) - (kSyr (fun _ => B n) (1 * n + 0) : ℤ) = (0 : ℤ) - (m : ℤ) ∧
           (tauOrig (fun _ => B n) (6 ^ m * n + b) : ℤ) - (tauOrig (fun _ => B n) (1 * n + 0) : ℤ) =
             ((m : ℤ) - (0 : ℤ)) - ((m : ℤ) - (0 : ℤ))))
    have hbad_sub : (Finset.Icc 1 X).filter (fun n => ¬ GoodP n) ⊆
        Finset.Icc 1 3 ∪ (Finset.Icc 1 X).filter ShiftBad := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hIcc, hnot⟩
      by_cases h3 : n ≤ 3
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc).1, h3⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hIcc, fun hgood => hnot ?_⟩)
        have hBn : B n = 2 := by dsimp only [B]; rw [ite_eq_right h3]
        have heq_lt1 : ∀ k ≥ 1, ∀ t, (Collatz.iter t k : ℝ) < 2 ↔ Collatz.iter t k = 1 := fun k hk t => by
          have hp := hpos_iter k t hk
          constructor
          · intro hlt; have : Collatz.iter t k < 2 := by exact_mod_cast hlt
            omega
          · intro heq; rw [heq]; norm_num
        simp only [one_mul, add_zero] at hgood
        have hiff : (∃ t, Collatz.iter t (6 ^ m * n + b) = 1) ↔ (∃ t, Collatz.iter t n = 1) := by
          have h1 := hgood.1
          have h6m_pos : 1 ≤ 6 ^ m * n + b := by have := Nat.one_le_pow m 6 (by decide); nlinarith
          simp only [hBn, heq_lt1 (6 ^ m * n + b) h6m_pos, heq_lt1 n (by omega)] at h1
          exact h1
        refine ⟨hiff, fun hex_n => ?_⟩
        have hex_a : ∃ t : ℕ, (Collatz.iter t (6 ^ m * n + b) : ℝ) < B n := by
          obtain ⟨t, ht⟩ := hiff.mpr hex_n
          exact ⟨t, by rw [hBn, ht]; norm_num⟩
        have hΔ := (hgood.2 hex_a).2.2
        simp only [hBn] at hΔ
        omega
    have hbad_card : (((Finset.Icc 1 X).filter (fun n => ¬ GoodP n)).card : ℝ) / (X : ℝ) ≤
        3 / (X : ℝ) + C_aff / Real.sqrt (Real.log (X : ℝ)) := by
      have h1 := (Finset.card_le_card hbad_sub).trans (Finset.card_union_le _ _)
      rw [Nat.card_Icc] at h1
      have h1R : (((Finset.Icc 1 X).filter (fun n => ¬ GoodP n)).card : ℝ) ≤
          3 + (((Finset.Icc 1 X).filter ShiftBad).card : ℝ) := by exact_mod_cast h1
      calc _ ≤ (3 + (((Finset.Icc 1 X).filter ShiftBad).card : ℝ)) / (X : ℝ) := div_le_div_of_nonneg_right h1R hX_pos.le
        _ = 3 / (X : ℝ) + (((Finset.Icc 1 X).filter ShiftBad).card : ℝ) / (X : ℝ) := add_div _ _ _
        _ ≤ 3 / (X : ℝ) + C_aff / Real.sqrt (Real.log (X : ℝ)) := add_le_add le_rfl hexc
    have h3X : 3 / (X : ℝ) ≤ ε / 2 := by
      have hge : 8 / ε ≤ (X : ℝ) := by
        have h1 : Nat.ceil (8 / ε) ≤ X := le_trans (by omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX))
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      rw [div_le_iff₀ hX_pos]
      have := (div_le_iff₀ hε).mp hge; linarith
    have hC_eps : C_aff / Real.sqrt (Real.log (X : ℝ)) ≤ ε / 2 := by
      have hge : Real.exp ((2 * C_aff / ε) ^ 2) ≤ (X : ℝ) := by
        have h1 : Nat.ceil (Real.exp ((2 * C_aff / ε) ^ 2)) ≤ X :=
          le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX))
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have hlog : (2 * C_aff / ε) ^ 2 ≤ Real.log (X : ℝ) := by
        have := Real.log_le_log (Real.exp_pos _) hge; rwa [Real.log_exp] at this
      have hsq : 2 * C_aff / ε ≤ Real.sqrt (Real.log (X : ℝ)) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * C_aff / ε)]; exact Real.sqrt_le_sqrt hlog
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (show 1 < X by omega))))]
      have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ ε / 2)
      have h2 : ε / 2 * (2 * C_aff / ε) = C_aff := by field_simp
      linarith
    have hpart := card_filter_add_not_w289 (Finset.Icc 1 X) GoodP
    rw [Nat.card_Icc, show X + 1 - 1 = X by omega] at hpart
    have hpartR : (((Finset.Icc 1 X).filter GoodP).card : ℝ) / (X : ℝ) +
        (((Finset.Icc 1 X).filter (fun n => ¬ GoodP n)).card : ℝ) / (X : ℝ) = 1 := by
      rw [← add_div, ← Nat.cast_add, hpart, div_self hX_pos.ne']
    linarith
  -- Part 3: Deterministic peak-glide equality floor `≥ 1/128` via `n = 128 * m + 124`!
  have hpart3 : (∀ m : ℕ, peakGlide (128 * m + 124) = peakGlide (128 * m + 125)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (1 : ℝ) / 128 - ε ≤
          (((Finset.Icc 1 X).filter (fun n => peakGlide (n + 1) = peakGlide n)).card : ℝ) / (X : ℝ)) := by
    refine ⟨peakGlide_128_eq, fun ε hε => ?_⟩
    set X₀ : ℕ := max 256 (Nat.ceil (2 / ε) + 1)
    refine ⟨X₀, fun X hX => ?_⟩
    have hX256 : 256 ≤ X := le_trans (le_max_left _ _) hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hcard_ge : X / 128 - 1 ≤ ((Finset.Icc 1 X).filter (fun n => peakGlide (n + 1) = peakGlide n)).card := by
      calc X / 128 - 1 = (Finset.range (X / 128 - 1)).card := (Finset.card_range _).symm
        _ ≤ ((Finset.Icc 1 X).filter (fun n => peakGlide (n + 1) = peakGlide n)).card := by
          refine Finset.card_le_card_of_injOn (fun m => 128 * m + 124) ?_ ?_
          · intro m hm
            have hmlt : m < X / 128 - 1 := Finset.mem_range.mp hm
            have hmul : 128 * m + 124 ≤ X := by
              have hdiv : 128 * (X / 128) ≤ X := Nat.mul_div_le X 128
              have hm1 : m + 1 ≤ X / 128 := by omega
              have h128 : 128 * (m + 1) ≤ 128 * (X / 128) := Nat.mul_le_mul_left 128 hm1
              linarith
            dsimp only
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hmul⟩, ?_⟩
            exact (peakGlide_128_eq m).symm
          · intro m₁ _ m₂ _ h; dsimp only at h; omega
    have hcardR : (X : ℝ) / 128 - 2 ≤ (((Finset.Icc 1 X).filter (fun n => peakGlide (n + 1) = peakGlide n)).card : ℝ) := by
      have h1 : ((X / 128 - 1 : ℕ) : ℝ) ≤
          (((Finset.Icc 1 X).filter (fun n => peakGlide (n + 1) = peakGlide n)).card : ℝ) := by exact_mod_cast hcard_ge
      have h2 : (X : ℝ) / 128 - 2 ≤ ((X / 128 - 1 : ℕ) : ℝ) := by
        have hdiv : 128 * (X / 128) + 128 > X := by omega
        have hdivR : 128 * ((X / 128 : ℕ) : ℝ) + 128 > (X : ℝ) := by exact_mod_cast hdiv
        have hsub : ((X / 128 - 1 : ℕ) : ℝ) = ((X / 128 : ℕ) : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ X / 128), Nat.cast_one]
        linarith
      exact h2.trans h1
    have h2X : 2 / (X : ℝ) ≤ ε := by
      have hge : 2 / ε ≤ (X : ℝ) := by
        have h1 : Nat.ceil (2 / ε) ≤ X := le_trans (by omega) (le_trans (le_max_right _ _) hX)
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      rw [div_le_iff₀ hX_pos]; linarith [(div_le_iff₀ hε).mp hge]
    calc (1 : ℝ) / 128 - ε ≤ (1 : ℝ) / 128 - 2 / (X : ℝ) := by linarith
      _ = ((X : ℝ) / 128 - 2) / (X : ℝ) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hcardR hX_pos.le
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ### Pillar 1, Theorem 1: Polylogarithmic Coalescing `k`-Blocks (`2⌊log₂ k⌋ ≤ L_k ≤ C(ln k)^4`)
### & Unconditional Super-Polylogarithmic Equal-Stopping-Time Runs on Frozen `Collatz.iter` -/

/-- Exact integer back-offset `c_raw T x : ℕ` satisfying `2^T * T_plus^[T] x = 3^(K_plus T x) * x + c_raw T x`. -/
private def cRaw : ℕ → ℤ → ℕ
  | 0, _ => 0
  | T + 1, x =>
    if (T_plus^[T] x) % 2 = 0 then cRaw T x else 3 * cRaw T x + 2 ^ T

private lemma cRaw_spec (T : ℕ) (x : ℤ) :
    (2 : ℤ) ^ T * T_plus^[T] x = (3 : ℤ) ^ (K_plus T x) * x + (cRaw T x : ℤ) := by
  induction T with
  | zero => simp [cRaw, K_plus, K_qb]
  | succ T ih =>
    rw [K_plus_succ_w289, Function.iterate_succ_apply', cRaw]
    by_cases hev : (T_plus^[T] x) % 2 = 0
    · rw [ite_eq_left hev]
      have hb : isOddBit (T_plus^[T] x) = 0 := by unfold isOddBit; rw [ite_eq_left hev]
      have hstep : T_plus (T_plus^[T] x) = (T_plus^[T] x) / 2 := by
        change (if (T_plus^[T] x) % 2 = 0 then (T_plus^[T] x) / 2 else (3 * (T_plus^[T] x) + 1) / 2) = _
        rw [ite_eq_left hev]
      rw [hb, add_zero, hstep, pow_succ, mul_assoc]
      have h2div : 2 * (T_plus^[T] x / 2) = T_plus^[T] x := by omega
      rw [h2div]; exact ih
    · rw [ite_eq_right hev]
      have hb : isOddBit (T_plus^[T] x) = 1 := by unfold isOddBit; rw [ite_eq_right hev]
      have hstep : T_plus (T_plus^[T] x) = (3 * T_plus^[T] x + 1) / 2 := by
        change (if (T_plus^[T] x) % 2 = 0 then (T_plus^[T] x) / 2 else (3 * (T_plus^[T] x) + 1) / 2) = _
        rw [ite_eq_right hev]
      rw [hb, hstep, pow_succ, mul_assoc]
      have h2div : 2 * ((3 * T_plus^[T] x + 1) / 2) = 3 * T_plus^[T] x + 1 := by omega
      rw [h2div, pow_succ]; push_cast; linarith

private lemma cRaw_periodic (T : ℕ) (q r : ℤ) : cRaw T (2 ^ T * q + r) = cRaw T r := by
  have h1 := cRaw_spec T (2 ^ T * q + r)
  have h2 := cRaw_spec T r
  have hlin := T_plus_iterate_linear_w289 T q r
  rw [hlin.1, hlin.2] at h1
  have hz : (cRaw T (2 ^ T * q + r) : ℤ) = (cRaw T r : ℤ) := by linarith
  exact_mod_cast hz

private lemma cRaw_succ_even {T : ℕ} {x : ℤ} (hev : (T_plus^[T] x) % 2 = 0) :
    cRaw (T + 1) x = cRaw T x := by rw [cRaw, ite_eq_left hev]

private lemma cRaw_succ_odd {T : ℕ} {x : ℤ} (hodd : (T_plus^[T] x) % 2 ≠ 0) :
    cRaw (T + 1) x = 3 * cRaw T x + 2 ^ T := by rw [cRaw, ite_eq_right hodd]

/-- Single-trajectory `1/2`-moment potential `φ_k(T, x) = √(c_raw(T, x) / 2^T) + k * √(3^{K_+(T, x)} / 2^T)`. -/
private noncomputable def phiTraj (k T : ℕ) (x : ℤ) : ℝ :=
  Real.sqrt ((cRaw T x : ℝ) / (2 : ℝ) ^ T) +
    (k : ℝ) * Real.sqrt ((3 : ℝ) ^ (K_plus T x) / (2 : ℝ) ^ T)

private lemma phiTraj_nonneg (k T : ℕ) (x : ℤ) : 0 ≤ phiTraj k T x := by
  unfold phiTraj; positivity

private lemma phiTraj_one_bit_avg (k T : ℕ) (x : ℤ) :
    (phiTraj k (T + 1) x + phiTraj k (T + 1) (x + 2 ^ T)) / 2 ≤
      (966 / 1000 : ℝ) * phiTraj k T x + 1 / (2 * Real.sqrt 2) := by
  set y := T_plus^[T] x
  set K := K_plus T x
  set c : ℝ := (cRaw T x : ℝ) / (2 : ℝ) ^ T
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  set Z : ℝ := Real.sqrt ((3 : ℝ) ^ K / (2 : ℝ) ^ T)
  have hZ_nn : 0 ≤ Z := Real.sqrt_nonneg _
  have hlin1 := T_plus_iterate_linear_w289 T 1 x
  have hadd_comm : x + (2 : ℤ) ^ T = 2 ^ T * 1 + x := by ring
  have hK1 : K_plus T (x + 2 ^ T) = K := by rw [hadd_comm]; exact hlin1.1
  have hT1 : T_plus^[T] (x + 2 ^ T) = 3 ^ K + y := by
    rw [hadd_comm]; simpa [K, y] using hlin1.2
  have hc1 : cRaw T (x + 2 ^ T) = cRaw T x := by rw [hadd_comm]; exact cRaw_periodic T 1 x
  have h3K_odd : (3 : ℤ) ^ K % 2 = 1 := by
    have : Odd ((3 : ℤ) ^ K) := Odd.pow ⟨1, rfl⟩
    obtain ⟨m, hm⟩ := this; omega
  have hev_step : ∀ z : ℤ, K_plus T z = K → cRaw T z = cRaw T x → (T_plus^[T] z) % 2 = 0 →
      phiTraj k (T + 1) z = (1 / Real.sqrt 2) * (Real.sqrt c + (k : ℝ) * Z) := by
    intro z hKz hcz hevz
    unfold phiTraj
    have hKsucc : K_plus (T + 1) z = K := by
      rw [K_plus_succ_w289, hKz]; unfold isOddBit; rw [ite_eq_left hevz, add_zero]
    rw [hKsucc, cRaw_succ_even hevz, hcz, pow_succ]
    have h1 : Real.sqrt ((cRaw T x : ℝ) / ((2 : ℝ) ^ T * 2)) = Real.sqrt c / Real.sqrt 2 := by
      rw [← div_div, Real.sqrt_div hc_nn]
    have h2 : Real.sqrt ((3 : ℝ) ^ K / ((2 : ℝ) ^ T * 2)) = Z / Real.sqrt 2 := by
      rw [← div_div, Real.sqrt_div (by positivity)]
    rw [h1, h2]; ring
  have hodd_step : ∀ z : ℤ, K_plus T z = K → cRaw T z = cRaw T x → (T_plus^[T] z) % 2 ≠ 0 →
      phiTraj k (T + 1) z ≤ (Real.sqrt 3 / Real.sqrt 2) * (Real.sqrt c + (k : ℝ) * Z) + 1 / Real.sqrt 2 := by
    intro z hKz hcz hoddz
    unfold phiTraj
    have hKsucc : K_plus (T + 1) z = K + 1 := by
      rw [K_plus_succ_w289, hKz]; unfold isOddBit; rw [ite_eq_right hoddz]
    rw [hKsucc, cRaw_succ_odd hoddz, hcz, pow_succ, pow_succ]
    have hc_rew : ((3 * cRaw T x + 2 ^ T : ℕ) : ℝ) / ((2 : ℝ) ^ T * 2) = (3 * c + 1) / 2 := by
      push_cast; dsimp only [c]; field_simp
    have hsq3 : Real.sqrt (3 * c + 1) ≤ Real.sqrt 3 * Real.sqrt c + 1 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
      have h1 : 3 * c + 1 ≤ (Real.sqrt (3 * c) + 1) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (by positivity)]; linarith [Real.sqrt_nonneg (3 * c)]
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have h1 : Real.sqrt (((3 * cRaw T x + 2 ^ T : ℕ) : ℝ) / ((2 : ℝ) ^ T * 2)) ≤
        (Real.sqrt 3 * Real.sqrt c + 1) / Real.sqrt 2 := by
      rw [hc_rew, Real.sqrt_div (by positivity)]
      exact div_le_div_of_nonneg_right hsq3 (Real.sqrt_nonneg 2)
    have h2 : Real.sqrt ((3 : ℝ) ^ K * 3 / ((2 : ℝ) ^ T * 2)) = (Real.sqrt 3 / Real.sqrt 2) * Z := by
      have : (3 : ℝ) ^ K * 3 / ((2 : ℝ) ^ T * 2) = (3 / 2 : ℝ) * ((3 : ℝ) ^ K / (2 : ℝ) ^ T) := by ring
      rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num)]
    rw [h2]; linarith [show (Real.sqrt 3 * Real.sqrt c + 1) / Real.sqrt 2 =
        (Real.sqrt 3 / Real.sqrt 2) * Real.sqrt c + 1 / Real.sqrt 2 by ring]
  have hsum_le : phiTraj k (T + 1) x + phiTraj k (T + 1) (x + 2 ^ T) ≤
      ((1 + Real.sqrt 3) / Real.sqrt 2) * phiTraj k T x + 1 / Real.sqrt 2 := by
    have hphi_eq : Real.sqrt c + (k : ℝ) * Z = phiTraj k T x := rfl
    by_cases hy : y % 2 = 0
    · have hy1 : (T_plus^[T] (x + 2 ^ T)) % 2 ≠ 0 := by rw [hT1]; omega
      have hA := hev_step x rfl rfl hy
      have hB := hodd_step (x + 2 ^ T) hK1 hc1 hy1
      rw [hphi_eq] at hA hB; linarith [show (1 / Real.sqrt 2) * phiTraj k T x +
          (Real.sqrt 3 / Real.sqrt 2) * phiTraj k T x = ((1 + Real.sqrt 3) / Real.sqrt 2) * phiTraj k T x by ring]
    · have hy1 : (T_plus^[T] (x + 2 ^ T)) % 2 = 0 := by rw [hT1]; omega
      have hA := hodd_step x rfl rfl hy
      have hB := hev_step (x + 2 ^ T) hK1 hc1 hy1
      rw [hphi_eq] at hA hB; linarith [show (1 / Real.sqrt 2) * phiTraj k T x +
          (Real.sqrt 3 / Real.sqrt 2) * phiTraj k T x = ((1 + Real.sqrt 3) / Real.sqrt 2) * phiTraj k T x by ring]
  have hrho_le : (1 + Real.sqrt 3) / (2 * Real.sqrt 2) ≤ (966 / 1000 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : (1 + Real.sqrt 3) ^ 2 ≤ ((966 / 1000 : ℝ) * (2 * Real.sqrt 2)) ^ 2 := by
      have h3le : Real.sqrt 3 ≤ (17325 / 10000 : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17325 / 10000)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hL : (1 + Real.sqrt 3) ^ 2 = 4 + 2 * Real.sqrt 3 := by nlinarith
      have hR : ((966 / 1000 : ℝ) * (2 * Real.sqrt 2)) ^ 2 = (966 / 1000 : ℝ) ^ 2 * 8 := by
        calc _ = (966 / 1000 : ℝ) ^ 2 * 4 * (Real.sqrt 2) ^ 2 := by ring
          _ = (966 / 1000 : ℝ) ^ 2 * 4 * 2 := by rw [hsq2]
          _ = _ := by ring
      linarith [show (4 : ℝ) + 2 * (17325 / 10000 : ℝ) ≤ (966 / 1000 : ℝ) ^ 2 * 8 by norm_num]
    nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 2]
  have h1 := mul_le_mul_of_nonneg_right hrho_le (phiTraj_nonneg k T x)
  linarith [show ((1 + Real.sqrt 3) / Real.sqrt 2 * phiTraj k T x + 1 / Real.sqrt 2) / 2 =
      ((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) * phiTraj k T x + 1 / (2 * Real.sqrt 2) by ring]

private lemma phiTraj_block_avg (k T d : ℕ) (x : ℤ) :
    (∑ u ∈ Finset.range (2 ^ d), phiTraj k (T + d) (x + 2 ^ T * (u : ℤ))) / (2 ^ d : ℝ) ≤
      (966 / 1000 : ℝ) ^ d * phiTraj k T x + 11 := by
  have hrec : ∀ d : ℕ, ∀ T : ℕ, ∀ x : ℤ,
      (∑ u ∈ Finset.range (2 ^ d), phiTraj k (T + d) (x + 2 ^ T * (u : ℤ))) / (2 ^ d : ℝ) ≤
        (966 / 1000 : ℝ) ^ d * phiTraj k T x +
          (1 - (966 / 1000 : ℝ) ^ d) / (1 - 966 / 1000 : ℝ) * (1 / (2 * Real.sqrt 2)) := by
    intro d; induction d with
    | zero => intro T x; simp
    | succ d ih =>
      intro T x
      -- Split `u ∈ range (2^(d+1))` as `u = 2 * v + b` (`v < 2^d`, `b ∈ {0, 1}`):
      have hsplit : ∑ u ∈ Finset.range (2 ^ (d + 1)), phiTraj k (T + (d + 1)) (x + 2 ^ T * (u : ℤ)) =
          (∑ v ∈ Finset.range (2 ^ d), phiTraj k (T + 1 + d) (x + 2 ^ (T + 1) * (v : ℤ))) +
          (∑ v ∈ Finset.range (2 ^ d), phiTraj k (T + 1 + d) ((x + 2 ^ T) + 2 ^ (T + 1) * (v : ℤ))) := by
        have hpart : Finset.range (2 ^ (d + 1)) =
            (Finset.range (2 ^ d)).image (fun v => 2 * v) ∪ (Finset.range (2 ^ d)).image (fun v => 2 * v + 1) := by
          ext u; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
          constructor
          · intro hu
            by_cases hev : u % 2 = 0
            · left; exact ⟨u / 2, by rw [pow_succ'] at hu; omega, by omega⟩
            · right; exact ⟨u / 2, by rw [pow_succ'] at hu; omega, by omega⟩
          · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> (rw [pow_succ']; omega)
        have hdisj : Disjoint ((Finset.range (2 ^ d)).image (fun v => 2 * v))
            ((Finset.range (2 ^ d)).image (fun v => 2 * v + 1)) := by
          rw [Finset.disjoint_left]; intro u h1 h2
          rcases Finset.mem_image.mp h1 with ⟨v₁, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨v₂, _, h⟩; omega
        rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => by omega),
          Finset.sum_image (fun _ _ _ _ h => by omega)]
        congr 1
        · refine Finset.sum_congr rfl fun v _ => ?_
          rw [show T + (d + 1) = T + 1 + d by omega, pow_succ]; push_cast; ring_nf
        · refine Finset.sum_congr rfl fun v _ => ?_
          rw [show T + (d + 1) = T + 1 + d by omega, pow_succ]; push_cast; ring_nf
      rw [hsplit, show (2 : ℝ) ^ (d + 1) = 2 * (2 : ℝ) ^ d by rw [pow_succ']]
      have hA := ih (T + 1) x
      have hB := ih (T + 1) (x + 2 ^ T)
      have havg := phiTraj_one_bit_avg k T x
      have hcomb : ((∑ v ∈ Finset.range (2 ^ d), phiTraj k (T + 1 + d) (x + 2 ^ (T + 1) * (v : ℤ))) +
            (∑ v ∈ Finset.range (2 ^ d), phiTraj k (T + 1 + d) ((x + 2 ^ T) + 2 ^ (T + 1) * (v : ℤ)))) /
            (2 * (2 ^ d : ℝ)) =
          ((∑ v ∈ Finset.range (2 ^ d), phiTraj k (T + 1 + d) (x + 2 ^ (T + 1) * (v : ℤ))) / (2 ^ d : ℝ) +
           (∑ v ∈ Finset.range (2 ^ d), phiTraj k (T + 1 + d) ((x + 2 ^ T) + 2 ^ (T + 1) * (v : ℤ))) / (2 ^ d : ℝ)) / 2 := by
        ring
      rw [hcomb]
      have hstep1 : ((∑ v ∈ Finset.range (2 ^ d), phiTraj k (T + 1 + d) (x + 2 ^ (T + 1) * (v : ℤ))) / (2 ^ d : ℝ) +
          (∑ v ∈ Finset.range (2 ^ d), phiTraj k (T + 1 + d) ((x + 2 ^ T) + 2 ^ (T + 1) * (v : ℤ))) / (2 ^ d : ℝ)) / 2 ≤
          ((966 / 1000 : ℝ) ^ d * ((phiTraj k (T + 1) x + phiTraj k (T + 1) (x + 2 ^ T)) / 2)) +
          (1 - (966 / 1000 : ℝ) ^ d) / (1 - 966 / 1000 : ℝ) * (1 / (2 * Real.sqrt 2)) := by
        linarith [add_le_add hA hB]
      have hstep2 := mul_le_mul_of_nonneg_left havg (by positivity : (0 : ℝ) ≤ (966 / 1000 : ℝ) ^ d)
      have hgeom : (966 / 1000 : ℝ) ^ d * (1 / (2 * Real.sqrt 2)) +
          (1 - (966 / 1000 : ℝ) ^ d) / (1 - 966 / 1000 : ℝ) * (1 / (2 * Real.sqrt 2)) =
          (1 - (966 / 1000 : ℝ) ^ (d + 1)) / (1 - 966 / 1000 : ℝ) * (1 / (2 * Real.sqrt 2)) := by
        rw [pow_succ]; ring
      have hpow_mul : (966 / 1000 : ℝ) ^ d * ((966 / 1000 : ℝ) * phiTraj k T x) =
          (966 / 1000 : ℝ) ^ (d + 1) * phiTraj k T x := by rw [pow_succ]; ring
      linarith
  have h1 := hrec d T x
  have hconst : (1 - (966 / 1000 : ℝ) ^ d) / (1 - 966 / 1000 : ℝ) * (1 / (2 * Real.sqrt 2)) ≤ 11 := by
    have hnum : 1 - (966 / 1000 : ℝ) ^ d ≤ 1 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 966 / 1000) d]
    have hsq2 : (14 / 10 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14 / 10)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hinv : 1 / (2 * Real.sqrt 2) ≤ 1 / (2 * (14 / 10 : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    calc (1 - (966 / 1000 : ℝ) ^ d) / (1 - 966 / 1000 : ℝ) * (1 / (2 * Real.sqrt 2))
        ≤ (1 / (1 - 966 / 1000 : ℝ)) * (1 / (2 * (14 / 10 : ℝ))) :=
          mul_le_mul (div_le_div_of_nonneg_right hnum (by norm_num)) hinv (by positivity) (by norm_num)
      _ ≤ 11 := by norm_num
  linarith

/-- Active affine form set `F_k(T, r) = {(K_+(T, r+j), T_+^T(r+j)) | j < k}`. -/
private def activeForms (k T r : ℕ) : Finset (ℕ × ℤ) :=
  (Finset.range k).image (fun j => (K_plus T ((r + j : ℕ) : ℤ), T_plus^[T] ((r + j : ℕ) : ℤ)))

/-- Minimum trajectory potential over all `j < k` mapping to form `f`, summed over `f ∈ activeForms k T r`. -/
private noncomputable def totalPhi (k T r : ℕ) : ℝ :=
  ∑ f ∈ activeForms k T r,
    if h : ((Finset.range k).filter (fun j =>
        (K_plus T ((r + j : ℕ) : ℤ), T_plus^[T] ((r + j : ℕ) : ℤ)) = f)).Nonempty
    then ((Finset.range k).filter (fun j =>
        (K_plus T ((r + j : ℕ) : ℤ), T_plus^[T] ((r + j : ℕ) : ℤ)) = f)).inf' h (fun j => phiTraj k T ((r + j : ℕ) : ℤ))
    else 0

private lemma totalPhi_nonneg (k T r : ℕ) : 0 ≤ totalPhi k T r := by
  unfold totalPhi
  refine Finset.sum_nonneg fun f _ => ?_
  split_ifs with h
  · exact Finset.le_inf' h _ fun j _ => phiTraj_nonneg k T _
  · exact le_rfl

private lemma totalPhi_block_avg (k T r d : ℕ) :
    (∑ u ∈ Finset.range (2 ^ d), totalPhi k (T + d) (r + 2 ^ T * u)) / (2 ^ d : ℝ) ≤
      (966 / 1000 : ℝ) ^ d * totalPhi k T r + 11 * ((activeForms k T r).card : ℝ) := by
  -- For each `f ∈ activeForms k T r`, pick a canonical minimizer `rep f < k` achieving the `inf'` in `totalPhi`:
  have hrep_ex : ∀ f ∈ activeForms k T r, ∃ j ∈ Finset.range k,
      (K_plus T ((r + j : ℕ) : ℤ), T_plus^[T] ((r + j : ℕ) : ℤ)) = f ∧
      phiTraj k T ((r + j : ℕ) : ℤ) =
        if h : ((Finset.range k).filter (fun j' =>
            (K_plus T ((r + j' : ℕ) : ℤ), T_plus^[T] ((r + j' : ℕ) : ℤ)) = f)).Nonempty
        then ((Finset.range k).filter (fun j' =>
            (K_plus T ((r + j' : ℕ) : ℤ), T_plus^[T] ((r + j' : ℕ) : ℤ)) = f)).inf' h
            (fun j' => phiTraj k T ((r + j' : ℕ) : ℤ))
        else 0 := by
    intro f hf
    have hne : ((Finset.range k).filter (fun j' =>
        (K_plus T ((r + j' : ℕ) : ℤ), T_plus^[T] ((r + j' : ℕ) : ℤ)) = f)).Nonempty := by
      rcases Finset.mem_image.mp hf with ⟨j, hj, rfl⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
    obtain ⟨j, hj_mem, hj_min⟩ := Finset.exists_mem_eq_inf' hne (fun j' => phiTraj k T ((r + j' : ℕ) : ℤ))
    rcases Finset.mem_filter.mp hj_mem with ⟨hjr, hjf⟩
    exact ⟨j, hjr, hjf, by rw [dite_eq_left hne]; exact hj_min.symm⟩
  -- For any `u < 2^d`, show `totalPhi k (T + d) (r + 2^T * u) ≤ ∑ f ∈ activeForms k T r, phiTraj k (T + d) (r + rep f + 2^T * u)`:
  let rep : (ℕ × ℤ) → ℕ := fun f =>
    if h : f ∈ activeForms k T r then Classical.choose (hrep_ex f h) else 0
  have hrep_spec : ∀ f (hf : f ∈ activeForms k T r),
      rep f ∈ Finset.range k ∧
      (K_plus T ((r + rep f : ℕ) : ℤ), T_plus^[T] ((r + rep f : ℕ) : ℤ)) = f ∧
      phiTraj k T ((r + rep f : ℕ) : ℤ) =
        if h : ((Finset.range k).filter (fun j' =>
            (K_plus T ((r + j' : ℕ) : ℤ), T_plus^[T] ((r + j' : ℕ) : ℤ)) = f)).Nonempty
        then ((Finset.range k).filter (fun j' =>
            (K_plus T ((r + j' : ℕ) : ℤ), T_plus^[T] ((r + j' : ℕ) : ℤ)) = f)).inf' h
            (fun j' => phiTraj k T ((r + j' : ℕ) : ℤ))
        else 0 := fun f hf => by dsimp only [rep]; rw [dite_eq_left hf]; exact Classical.choose_spec (hrep_ex f hf)
  have htotal_eq_rep : totalPhi k T r = ∑ f ∈ activeForms k T r, phiTraj k T ((r + rep f : ℕ) : ℤ) := by
    unfold totalPhi; exact Finset.sum_congr rfl fun f hf => (hrep_spec f hf).2.2.symm
  -- Step function `extForm u f` advancing form `f = (K, y)` by `d` bits `u`:
  let extForm : ℕ → (ℕ × ℤ) → (ℕ × ℤ) := fun u f =>
    (f.1 + K_plus d ((3 : ℤ) ^ f.1 * (u : ℤ) + f.2), T_plus^[d] ((3 : ℤ) ^ f.1 * (u : ℤ) + f.2))
  have hext_eq : ∀ u j,
      (K_plus (T + d) ((r + 2 ^ T * u + j : ℕ) : ℤ), T_plus^[T + d] ((r + 2 ^ T * u + j : ℕ) : ℤ)) =
        extForm u (K_plus T ((r + j : ℕ) : ℤ), T_plus^[T] ((r + j : ℕ) : ℤ)) := by
    intro u j
    have hrew : ((r + 2 ^ T * u + j : ℕ) : ℤ) = 2 ^ T * (u : ℤ) + ((r + j : ℕ) : ℤ) := by push_cast; ring
    have hlin := T_plus_iterate_linear_w289 T (u : ℤ) ((r + j : ℕ) : ℤ)
    rw [hrew, K_plus_add_w289, add_comm T d, Function.iterate_add_apply, hlin.1, hlin.2]
  have hpointwise : ∀ u : ℕ,
      totalPhi k (T + d) (r + 2 ^ T * u) ≤
        ∑ f ∈ activeForms k T r, phiTraj k (T + d) (((r + rep f : ℕ) : ℤ) + 2 ^ T * (u : ℤ)) := by
    intro u
    have himg : activeForms k (T + d) (r + 2 ^ T * u) = (activeForms k T r).image (extForm u) := by
      unfold activeForms; rw [Finset.image_image]
      refine Finset.image_congr fun j _ => hext_eq u j
    -- Pick a preimage `pre f' ∈ activeForms k T r` for each `f' ∈ activeForms k (T + d) (r + 2^T * u)`:
    have hpre_ex : ∀ f' ∈ activeForms k (T + d) (r + 2 ^ T * u),
        ∃ f ∈ activeForms k T r, extForm u f = f' := fun f' hf' => by
      rw [himg] at hf'; exact Finset.mem_image.mp hf'
    let pre : (ℕ × ℤ) → (ℕ × ℤ) := fun f' =>
      if h : f' ∈ activeForms k (T + d) (r + 2 ^ T * u) then Classical.choose (hpre_ex f' h) else (0, 0)
    have hpre_mem : ∀ f' (hf' : f' ∈ activeForms k (T + d) (r + 2 ^ T * u)),
        pre f' ∈ activeForms k T r ∧ extForm u (pre f') = f' := fun f' hf' => by
      dsimp only [pre]; rw [dite_eq_left hf']; exact Classical.choose_spec (hpre_ex f' hf')
    have hterm_le : ∀ f' (hf' : f' ∈ activeForms k (T + d) (r + 2 ^ T * u)),
        (if h : ((Finset.range k).filter (fun j =>
            (K_plus (T + d) ((r + 2 ^ T * u + j : ℕ) : ℤ), T_plus^[T + d] ((r + 2 ^ T * u + j : ℕ) : ℤ)) = f')).Nonempty
         then ((Finset.range k).filter (fun j =>
            (K_plus (T + d) ((r + 2 ^ T * u + j : ℕ) : ℤ), T_plus^[T + d] ((r + 2 ^ T * u + j : ℕ) : ℤ)) = f')).inf' h
            (fun j => phiTraj k (T + d) ((r + 2 ^ T * u + j : ℕ) : ℤ))
         else 0) ≤
        phiTraj k (T + d) (((r + rep (pre f') : ℕ) : ℤ) + 2 ^ T * (u : ℤ)) := by
      intro f' hf'
      obtain ⟨hpm, hpeq⟩ := hpre_mem f' hf'
      obtain ⟨hrk, hrf, _⟩ := hrep_spec (pre f') hpm
      have hmem_filt : rep (pre f') ∈ (Finset.range k).filter (fun j =>
          (K_plus (T + d) ((r + 2 ^ T * u + j : ℕ) : ℤ), T_plus^[T + d] ((r + 2 ^ T * u + j : ℕ) : ℤ)) = f') := by
        refine Finset.mem_filter.mpr ⟨hrk, ?_⟩
        rw [hext_eq u (rep (pre f')), hrf, hpeq]
      have hne : ((Finset.range k).filter (fun j =>
          (K_plus (T + d) ((r + 2 ^ T * u + j : ℕ) : ℤ), T_plus^[T + d] ((r + 2 ^ T * u + j : ℕ) : ℤ)) = f')).Nonempty :=
        ⟨rep (pre f'), hmem_filt⟩
      rw [dite_eq_left hne]
      have hcast : ((r + 2 ^ T * u + rep (pre f') : ℕ) : ℤ) = ((r + rep (pre f') : ℕ) : ℤ) + 2 ^ T * (u : ℤ) := by
        push_cast; ring
      rw [← hcast]
      exact Finset.inf'_le (fun j => phiTraj k (T + d) ((r + 2 ^ T * u + j : ℕ) : ℤ)) hmem_filt
    have hsum1 : totalPhi k (T + d) (r + 2 ^ T * u) ≤
        ∑ f' ∈ activeForms k (T + d) (r + 2 ^ T * u),
          phiTraj k (T + d) (((r + rep (pre f') : ℕ) : ℤ) + 2 ^ T * (u : ℤ)) :=
      Finset.sum_le_sum hterm_le
    have hsum2 : ∑ f' ∈ activeForms k (T + d) (r + 2 ^ T * u),
          phiTraj k (T + d) (((r + rep (pre f') : ℕ) : ℤ) + 2 ^ T * (u : ℤ)) ≤
        ∑ f ∈ activeForms k T r, phiTraj k (T + d) (((r + rep f : ℕ) : ℤ) + 2 ^ T * (u : ℤ)) := by
      have hinj : Set.InjOn pre (activeForms k (T + d) (r + 2 ^ T * u) : Set (ℕ × ℤ)) := fun f₁ hf₁ f₂ hf₂ heq => by
        rw [← (hpre_mem f₁ hf₁).2, ← (hpre_mem f₂ hf₂).2, heq]
      have hsub : (activeForms k (T + d) (r + 2 ^ T * u)).image pre ⊆ activeForms k T r := by
        intro f hf
        rcases Finset.mem_image.mp hf with ⟨f', hf', rfl⟩
        exact (hpre_mem f' hf').1
      rw [← Finset.sum_image (f := fun f => phiTraj k (T + d) (((r + rep f : ℕ) : ℤ) + 2 ^ T * (u : ℤ))) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => phiTraj_nonneg _ _ _
    exact hsum1.trans hsum2
  calc (∑ u ∈ Finset.range (2 ^ d), totalPhi k (T + d) (r + 2 ^ T * u)) / (2 ^ d : ℝ)
      ≤ (∑ u ∈ Finset.range (2 ^ d),
          ∑ f ∈ activeForms k T r, phiTraj k (T + d) (((r + rep f : ℕ) : ℤ) + 2 ^ T * (u : ℤ))) / (2 ^ d : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => hpointwise u) (by positivity)
    _ = ∑ f ∈ activeForms k T r,
          (∑ u ∈ Finset.range (2 ^ d), phiTraj k (T + d) (((r + rep f : ℕ) : ℤ) + 2 ^ T * (u : ℤ))) / (2 ^ d : ℝ) := by
        rw [Finset.sum_comm, Finset.sum_div]
    _ ≤ ∑ f ∈ activeForms k T r, ((966 / 1000 : ℝ) ^ d * phiTraj k T ((r + rep f : ℕ) : ℤ) + 11) :=
        Finset.sum_le_sum fun f _ => phiTraj_block_avg k T d ((r + rep f : ℕ) : ℤ)
    _ = (966 / 1000 : ℝ) ^ d * totalPhi k T r + 11 * ((activeForms k T r).card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← htotal_eq_rep, Finset.sum_const, nsmul_eq_mul]; ring

/-- Amortized Lyapunov score `L(m, Φ) = max(0, ln(Φ / (1000 m))) + 2 ln m`. -/
private noncomputable def lyapScore (m : ℕ) (Φ : ℝ) : ℝ :=
  max 0 (Real.log (Φ / (1000 * (m : ℝ)))) + 2 * Real.log (m : ℝ)

private lemma activeForms_card_mono_step (k T r d u : ℕ) :
    (activeForms k (T + d) (r + 2 ^ T * u)).card ≤ (activeForms k T r).card := by
  let extForm : (ℕ × ℤ) → (ℕ × ℤ) := fun f =>
    (f.1 + K_plus d ((3 : ℤ) ^ f.1 * (u : ℤ) + f.2), T_plus^[d] ((3 : ℤ) ^ f.1 * (u : ℤ) + f.2))
  have himg : activeForms k (T + d) (r + 2 ^ T * u) = (activeForms k T r).image extForm := by
    unfold activeForms; rw [Finset.image_image]
    refine Finset.image_congr fun j _ => ?_
    have hrew : ((r + 2 ^ T * u + j : ℕ) : ℤ) = 2 ^ T * (u : ℤ) + ((r + j : ℕ) : ℤ) := by push_cast; ring
    have hlin := T_plus_iterate_linear_w289 T (u : ℤ) ((r + j : ℕ) : ℤ)
    rw [hrew, K_plus_add_w289, add_comm T d, Function.iterate_add_apply, hlin.1, hlin.2]
    rfl
  rw [himg]; exact Finset.card_image_le

/-- Fast repeated-squaring bounds `(966/1000)^100 ≤ 316/10000 ≤ 32/1000` and `^200 ≤ 1/1000`. -/
private lemma rho_pow_bounds_w289 :
    (966 / 1000 : ℝ) ^ 100 ≤ 32 / 1000 ∧ (966 / 1000 : ℝ) ^ 200 ≤ 1 / 1000 := by
  set ρ : ℝ := 966 / 1000
  have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; norm_num
  have h5 : ρ ^ 5 ≤ 8412 / 10000 := by dsimp only [ρ]; norm_num
  have h10 : ρ ^ 10 ≤ 7077 / 10000 := by
    calc ρ ^ 10 = (ρ ^ 5) ^ 2 := by rw [← pow_mul]
      _ ≤ (8412 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ (pow_nonneg hρ_nn 5) h5 2
      _ ≤ 7077 / 10000 := by norm_num
  have h20 : ρ ^ 20 ≤ 5009 / 10000 := by
    calc ρ ^ 20 = (ρ ^ 10) ^ 2 := by rw [← pow_mul]
      _ ≤ (7077 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ (pow_nonneg hρ_nn 10) h10 2
      _ ≤ 5009 / 10000 := by norm_num
  have h50 : ρ ^ 50 ≤ 1776 / 10000 := by
    calc ρ ^ 50 = (ρ ^ 20) ^ 2 * ρ ^ 10 := by rw [← pow_mul, ← pow_add]
      _ ≤ (5009 / 10000 : ℝ) ^ 2 * (7077 / 10000 : ℝ) :=
          mul_le_mul (pow_le_pow_left₀ (pow_nonneg hρ_nn 20) h20 2) h10 (pow_nonneg hρ_nn 10) (by norm_num)
      _ ≤ 1776 / 10000 := by norm_num
  have h100 : ρ ^ 100 ≤ 316 / 10000 := by
    calc ρ ^ 100 = (ρ ^ 50) ^ 2 := by rw [← pow_mul]
      _ ≤ (1776 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ (pow_nonneg hρ_nn 50) h50 2
      _ ≤ 316 / 10000 := by norm_num
  have h200 : ρ ^ 200 ≤ 1 / 1000 := by
    calc ρ ^ 200 = (ρ ^ 100) ^ 2 := by rw [← pow_mul]
      _ ≤ (316 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ (pow_nonneg hρ_nn 100) h100 2
      _ ≤ 1 / 1000 := by norm_num
  exact ⟨h100.trans (by norm_num), h200⟩

/-- Mode 1 (Cooling) step of the amortized Lyapunov loop: when `Φ > 2000 * m`,
extending by `d` bits with `(966/1000)^d ≤ 32/1000` drops `lyapScore` by at least `1 / 5`. -/
private lemma lyapunov_mode1_cool (d k T r : ℕ)
    (hrho_d : (966 / 1000 : ℝ) ^ d ≤ 32 / 1000)
    (hk : 2 ≤ k) (hr : r < 2 ^ T)
    (hcool : 2000 * ((activeForms k T r).card : ℝ) < totalPhi k T r) :
    ∃ u < 2 ^ d,
      r + 2 ^ T * u < 2 ^ (T + d) ∧
      lyapScore (activeForms k (T + d) (r + 2 ^ T * u)).card (totalPhi k (T + d) (r + 2 ^ T * u)) ≤
        lyapScore (activeForms k T r).card (totalPhi k T r) - 1 / 5 := by
  set m := (activeForms k T r).card
  set Φ := totalPhi k T r
  have hm_pos : 1 ≤ m := Finset.card_pos.mpr (Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (by omega)⟩ _)
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hΦ_nn : 0 ≤ Φ := totalPhi_nonneg k T r
  have hlog20_ge : (2 : ℝ) ≤ Real.log 20 := by
    have h1 : Real.exp 2 ≤ 20 := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 2
        _ ≤ 20 := by norm_num
    have := Real.log_le_log (Real.exp_pos 2) h1; rwa [Real.log_exp] at this
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have hex_u : ∃ u < 2 ^ d, totalPhi k (T + d) (r + 2 ^ T * u) ≤ (1 / 20 : ℝ) * Φ := by
    have havg_le : (∑ u ∈ Finset.range (2 ^ d), totalPhi k (T + d) (r + 2 ^ T * u)) / (2 ^ d : ℝ) ≤
        (1 / 20 : ℝ) * Φ := by
      calc (∑ u ∈ Finset.range (2 ^ d), totalPhi k (T + d) (r + 2 ^ T * u)) / (2 ^ d : ℝ)
          ≤ (966 / 1000 : ℝ) ^ d * Φ + 11 * (m : ℝ) := totalPhi_block_avg k T r d
        _ ≤ (32 / 1000 : ℝ) * Φ + 11 * (m : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_right hrho_d hΦ_nn) le_rfl
        _ ≤ (1 / 20 : ℝ) * Φ := by linarith only [hcool]
    by_contra hno; push Not at hno
    have h2d_pos : 0 < 2 ^ d := Nat.pow_pos (by decide : 0 < 2)
    have h2d_Rpos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num : (0 : ℝ) < 2) d
    have hgt : ((2 : ℝ) ^ d) * ((1 / 20 : ℝ) * Φ) <
        ∑ u ∈ Finset.range (2 ^ d), totalPhi k (T + d) (r + 2 ^ T * u) := by
      calc ((2 : ℝ) ^ d) * ((1 / 20 : ℝ) * Φ)
          = ((2 ^ d : ℕ) : ℝ) * ((1 / 20 : ℝ) * Φ) := by rw [Nat.cast_pow, Nat.cast_ofNat]
        _ = ∑ _u ∈ Finset.range (2 ^ d), ((1 / 20 : ℝ) * Φ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ < ∑ u ∈ Finset.range (2 ^ d), totalPhi k (T + d) (r + 2 ^ T * u) :=
            Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr h2d_pos⟩
              (fun u hu => hno u (Finset.mem_range.mp hu))
    have hdiv : (1 / 20 : ℝ) * Φ < (∑ u ∈ Finset.range (2 ^ d), totalPhi k (T + d) (r + 2 ^ T * u)) / ((2 : ℝ) ^ d) :=
      (lt_div_iff₀ h2d_Rpos).mpr (by rw [mul_comm]; exact hgt)
    exact not_le_of_gt hdiv havg_le
  obtain ⟨u, hu_lt, hu_le⟩ := hex_u
  set m' := (activeForms k (T + d) (r + 2 ^ T * u)).card
  set Φ' := totalPhi k (T + d) (r + 2 ^ T * u)
  have hm'_pos : 1 ≤ m' :=
    Finset.card_pos.mpr (Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (by omega)⟩ _)
  have hm'_le : m' ≤ m := activeForms_card_mono_step k T r d u
  have hm'R_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'_pos
  have hm'R_le : (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'_le
  have hlog_old : Real.log 2 ≤ Real.log (Φ / (1000 * (m : ℝ))) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ (by positivity)]; linarith only [hcool])
  have hlyap_old : lyapScore m Φ = Real.log (Φ / (1000 * (m : ℝ))) + 2 * Real.log (m : ℝ) := by
    unfold lyapScore; rw [max_eq_right (by linarith only [hlog_old, hlog2_ge])]
  have hr_ext : r + 2 ^ T * u < 2 ^ (T + d) := by
    rw [pow_add]
    have hstep : 2 ^ T * (u + 1) ≤ 2 ^ T * 2 ^ d := Nat.mul_le_mul_left (2 ^ T) hu_lt
    have hsum : r + 2 ^ T * u < 2 ^ T + 2 ^ T * u := Nat.add_lt_add_right hr _
    have hmul : 2 ^ T + 2 ^ T * u = 2 ^ T * (u + 1) := by ring
    exact lt_of_lt_of_le (hmul ▸ hsum) hstep
  refine ⟨u, hu_lt, hr_ext, ?_⟩
  change lyapScore m' Φ' ≤ lyapScore m Φ - 1 / 5
  rw [hlyap_old]; unfold lyapScore
  by_cases hcase : Φ' ≤ 1000 * (m' : ℝ)
  · have hlog_neg : Real.log (Φ' / (1000 * (m' : ℝ))) ≤ 0 :=
      Real.log_nonpos (div_nonneg (totalPhi_nonneg _ _ _) (by positivity))
        ((div_le_one (by positivity)).mpr hcase)
    rw [max_eq_left hlog_neg, zero_add]
    have hlogm : Real.log (m' : ℝ) ≤ Real.log (m : ℝ) := Real.log_le_log hm'R_pos hm'R_le
    linarith only [hlogm, hlog_old, hlog2_ge]
  · push Not at hcase
    have hlog_pos : 0 ≤ Real.log (Φ' / (1000 * (m' : ℝ))) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr hcase.le)
    rw [max_eq_right hlog_pos]
    have hΦ'_pos : 0 < Φ' := lt_trans (by positivity) hcase
    have hΦ_pos : 0 < Φ := lt_trans (by positivity) hcool
    have h1 : Real.log (Φ' / (1000 * (m' : ℝ))) + 2 * Real.log (m' : ℝ) =
        Real.log (Φ' / 1000) + Real.log (m' : ℝ) := by
      rw [Real.log_div hΦ'_pos.ne' (by positivity), Real.log_mul (by norm_num) hm'R_pos.ne',
        Real.log_div hΦ'_pos.ne' (by norm_num)]; ring
    have h2 : Real.log (Φ / (1000 * (m : ℝ))) + 2 * Real.log (m : ℝ) =
        Real.log (Φ / 1000) + Real.log (m : ℝ) := by
      rw [Real.log_div hΦ_pos.ne' (by positivity), Real.log_mul (by norm_num) hmR_pos.ne',
        Real.log_div hΦ_pos.ne' (by norm_num)]; ring
    have h3 : Real.log (Φ' / 1000) ≤ Real.log (Φ / 1000) - Real.log 20 := by
      rw [← Real.log_div (by positivity) (by norm_num)]
      exact Real.log_le_log (by positivity) (by linarith only [hu_le])
    have hlogm : Real.log (m' : ℝ) ≤ Real.log (m : ℝ) := Real.log_le_log hm'R_pos hm'R_le
    linarith only [h1, h2, h3, hlogm, hlog20_ge]

/-- Greedy disjoint pairing helper for finite sets of forms. -/
private lemma exists_disjoint_pairs_finset (S : Finset (ℕ × ℤ)) :
    ∃ L : Finset ((ℕ × ℤ) × (ℕ × ℤ)),
      L.card = S.card / 2 ∧
      (∀ p ∈ L, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2) ∧
      (∀ p ∈ L, ∀ q ∈ L, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases h2 : n < 2
    · refine ⟨∅, by simp; omega, fun _ h => False.elim (Finset.notMem_empty _ h), fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    · have hgt1 : 1 < S.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt1
      set S' := (S.erase a).erase b
      have hS'_card : S'.card = n - 2 := by
        dsimp only [S']
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
          Finset.card_erase_of_mem ha, hn]; omega
      obtain ⟨L', hL'c, hL'in, hL'disj⟩ := ih (n - 2) (by omega) S' hS'_card
      have hab_not_in : (a, b) ∉ L' := fun h => by
        have h1 := (hL'in (a, b) h).1
        have := (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).1
        exact this rfl
      refine ⟨insert (a, b) L', ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hab_not_in, hL'c]; omega
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact ⟨ha, hb, hab⟩
        · obtain ⟨h1, h2, hne⟩ := hL'in p hp'
          exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1),
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2), hne⟩
      · intro p hp q hq hpq
        have hnotin : ∀ x ∈ L', x.1 ≠ a ∧ x.1 ≠ b ∧ x.2 ≠ a ∧ x.2 ≠ b := fun x hx => by
          obtain ⟨h1, h2, _⟩ := hL'in x hx
          exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).1, (Finset.mem_erase.mp h1).1,
            (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).1, (Finset.mem_erase.mp h2).1⟩
        rcases Finset.mem_insert.mp hp with rfl | hp' <;> rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact False.elim (hpq rfl)
        · obtain ⟨h1, h2, h3, h4⟩ := hnotin q hq'; exact ⟨h1.symm, h3.symm, h2.symm, h4.symm⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hnotin p hp'; exact ⟨h1, h2, h3, h4⟩
        · exact hL'disj p hp' q hq' hpq

/-- Bijection invariance of `coalPred_qb` failure counts under `u ↦ (3^K * u + y₀) mod 2^d_star`. -/
private lemma coalPred_affine_count_eq_w289 (d_star K : ℕ) (y₀ δ : ℤ) :
    ((Finset.range (2 ^ d_star)).filter (fun u : ℕ => ¬ coalPred_qb 3 1 δ d_star ((3 : ℤ) ^ K * (u : ℤ) + y₀))).card =
      ((Finset.range (2 ^ d_star)).filter (fun z : ℕ => ¬ coalPred_qb 3 1 δ d_star (z : ℤ))).card := by
  have hcop : Nat.Coprime (3 ^ K) (2 ^ d_star) :=
    ((by decide : Nat.Coprime 3 2).pow_left K).pow_right d_star
  have h2d_pos : (0 : ℤ) < (2 ^ d_star : ℤ) := by positivity
  refine Finset.card_bij (fun (u : ℕ) _ => ((((3 : ℤ) ^ K * (u : ℤ) + y₀) % (2 ^ d_star : ℤ)).toNat)) ?_ ?_ ?_
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨_, hbad⟩
    have hnn := Int.emod_nonneg ((3 : ℤ) ^ K * (u : ℤ) + y₀) h2d_pos.ne'
    have hlt := Int.emod_lt_of_pos ((3 : ℤ) ^ K * (u : ℤ) + y₀) h2d_pos
    have hltN : (((3 : ℤ) ^ K * (u : ℤ) + y₀) % (2 ^ d_star : ℤ)).toNat < 2 ^ d_star :=
      Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hnn]; exact hlt)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltN, fun hgood => hbad ?_⟩
    have hdiv : (3 : ℤ) ^ K * (u : ℤ) + y₀ =
        2 ^ d_star * (((3 : ℤ) ^ K * (u : ℤ) + y₀) / (2 ^ d_star : ℤ)) +
        (((((3 : ℤ) ^ K * (u : ℤ) + y₀) % (2 ^ d_star : ℤ)).toNat : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hnn]; linarith [Int.mul_ediv_add_emod ((3 : ℤ) ^ K * (u : ℤ) + y₀) (2 ^ d_star : ℤ)]
    rw [hdiv, coalPred_periodic_w289]; exact hgood
  · intro u₁ h₁ u₂ h₂ heq
    have hlt1 : u₁ < 2 ^ d_star := Finset.mem_range.mp (Finset.mem_filter.mp h₁).1
    have hlt2 : u₂ < 2 ^ d_star := Finset.mem_range.mp (Finset.mem_filter.mp h₂).1
    have heqZ : ((3 : ℤ) ^ K * (u₁ : ℤ) + y₀) % (2 ^ d_star : ℤ) =
        ((3 : ℤ) ^ K * (u₂ : ℤ) + y₀) % (2 ^ d_star : ℤ) := by
      have h1 := Int.toNat_of_nonneg (Int.emod_nonneg ((3 : ℤ) ^ K * (u₁ : ℤ) + y₀) h2d_pos.ne')
      have h2 := Int.toNat_of_nonneg (Int.emod_nonneg ((3 : ℤ) ^ K * (u₂ : ℤ) + y₀) h2d_pos.ne')
      have heq' : (((((3 : ℤ) ^ K * (u₁ : ℤ) + y₀) % (2 ^ d_star : ℤ)).toNat : ℕ) : ℤ) =
          (((((3 : ℤ) ^ K * (u₂ : ℤ) + y₀) % (2 ^ d_star : ℤ)).toNat : ℕ) : ℤ) := by exact_mod_cast heq
      linarith
    have hdvd : (2 ^ d_star : ℤ) ∣ ((3 : ℤ) ^ K * ((u₁ : ℤ) - (u₂ : ℤ))) := by
      refine ⟨((3 : ℤ) ^ K * (u₁ : ℤ) + y₀) / (2 ^ d_star : ℤ) -
        ((3 : ℤ) ^ K * (u₂ : ℤ) + y₀) / (2 ^ d_star : ℤ), ?_⟩
      linarith [Int.mul_ediv_add_emod ((3 : ℤ) ^ K * (u₁ : ℤ) + y₀) (2 ^ d_star : ℤ),
        Int.mul_ediv_add_emod ((3 : ℤ) ^ K * (u₂ : ℤ) + y₀) (2 ^ d_star : ℤ)]
    have hcopZ : IsCoprime ((2 ^ d_star : ℕ) : ℤ) ((3 ^ K : ℕ) : ℤ) :=
      (Nat.isCoprime_iff_coprime.mpr hcop.symm)
    have hdvd_u : (2 ^ d_star : ℤ) ∣ ((u₁ : ℤ) - (u₂ : ℤ)) :=
      hcopZ.dvd_of_dvd_mul_left (by simpa using hdvd)
    obtain ⟨q, hq⟩ := hdvd_u
    have hq0 : q = 0 := by nlinarith
    have h1 : (u₁ : ℤ) = (u₂ : ℤ) := by rw [hq0, mul_zero] at hq; linarith
    exact_mod_cast h1
  · intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzr, hbad⟩
    have hzlt : z < 2 ^ d_star := Finset.mem_range.mp hzr
    have h3_unit : IsUnit ((3 ^ K : ℕ) : ZMod (2 ^ d_star)) :=
      (ZMod.isUnit_iff_coprime (3 ^ K) (2 ^ d_star)).mpr hcop
    set u : ℕ := ((((3 ^ K : ℕ) : ZMod (2 ^ d_star))⁻¹ * ((z : ZMod (2 ^ d_star)) - (y₀ : ZMod (2 ^ d_star)))).val)
    have hult : u < 2 ^ d_star := ZMod.val_lt _
    have hcast : (((3 : ℤ) ^ K * (u : ℤ) + y₀ : ℤ) : ZMod (2 ^ d_star)) = (z : ZMod (2 ^ d_star)) := by
      have h3c : ((3 : ZMod (2 ^ d_star)) ^ K) = ((3 ^ K : ℕ) : ZMod (2 ^ d_star)) := by push_cast; rfl
      push_cast; rw [h3c]; dsimp only [u]; rw [ZMod.natCast_zmod_val, ← mul_assoc,
        ZMod.mul_inv_of_unit ((3 ^ K : ℕ) : ZMod (2 ^ d_star)) h3_unit, one_mul, sub_add_cancel]
    have hdvd : (2 ^ d_star : ℤ) ∣ (((3 : ℤ) ^ K * (u : ℤ) + y₀) - (z : ℤ)) := by
      have hzero : ((((3 : ℤ) ^ K * (u : ℤ) + y₀) - (z : ℤ) : ℤ) : ZMod (2 ^ d_star)) = 0 := by
        rw [Int.cast_sub, hcast, Int.cast_natCast, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
    have hmod_eq : ((3 : ℤ) ^ K * (u : ℤ) + y₀) % (2 ^ d_star : ℤ) = (z : ℤ) := by
      obtain ⟨q, hq⟩ := hdvd
      rw [show (3 : ℤ) ^ K * (u : ℤ) + y₀ = (z : ℤ) + (2 ^ d_star : ℤ) * q by linarith,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Nat.cast_nonneg z) (by exact_mod_cast hzlt)]
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hult, fun hgood => hbad ?_⟩, by rw [hmod_eq]; simp⟩
    obtain ⟨q, hq⟩ := hdvd
    rw [show (3 : ℤ) ^ K * (u : ℤ) + y₀ = (2 ^ d_star : ℤ) * q + (z : ℤ) by linarith,
      coalPred_periodic_w289] at hgood
    exact hgood

/-- Any two tame trajectories (`phiTraj ≤ 20000`) with identical odd-count `K` at step `T`
differ in offset by at most `8 * 10^8`. -/
private lemma tame_sameK_diff_le_w289 (k T r j₁ j₂ : ℕ) (hk : 2 ≤ k) (hj₁ : j₁ < k) (hj₂ : j₂ < k)
    (hle₁ : phiTraj k T ((r + j₁ : ℕ) : ℤ) ≤ 20000) (hle₂ : phiTraj k T ((r + j₂ : ℕ) : ℤ) ≤ 20000)
    (hKeq : K_plus T ((r + j₁ : ℕ) : ℤ) = K_plus T ((r + j₂ : ℕ) : ℤ)) :
    |((T_plus^[T] ((r + j₂ : ℕ) : ℤ) - T_plus^[T] ((r + j₁ : ℕ) : ℤ) : ℤ) : ℝ)| ≤ 800000000 := by
  set K := K_plus T ((r + j₁ : ℕ) : ℤ)
  have hc1_le : (cRaw T ((r + j₁ : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ T ≤ 400000000 := by
    have hsq : Real.sqrt ((cRaw T ((r + j₁ : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ T) ≤ 20000 := by
      unfold phiTraj at hle₁; linarith [mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg ((3 : ℝ) ^ K / (2 : ℝ) ^ T))]
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
    rw [Real.sq_sqrt (by positivity)] at h1; linarith
  have hc2_le : (cRaw T ((r + j₂ : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ T ≤ 400000000 := by
    have hsq : Real.sqrt ((cRaw T ((r + j₂ : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ T) ≤ 20000 := by
      unfold phiTraj at hle₂; linarith [mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg ((3 : ℝ) ^ K_plus T ((r + j₂ : ℕ) : ℤ) / (2 : ℝ) ^ T))]
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
    rw [Real.sq_sqrt (by positivity)] at h1; linarith
  have hZ1_le : (k : ℝ) * ((3 : ℝ) ^ K / (2 : ℝ) ^ T) ≤ 400000000 := by
    have hsq : (k : ℝ) * Real.sqrt ((3 : ℝ) ^ K / (2 : ℝ) ^ T) ≤ 20000 := by
      unfold phiTraj at hle₁; linarith [Real.sqrt_nonneg ((cRaw T ((r + j₁ : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ T)]
    have h1 := pow_le_pow_left₀ (by positivity) hsq 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have h2 : (k : ℝ) * ((3 : ℝ) ^ K / (2 : ℝ) ^ T) ≤ (k : ℝ) ^ 2 * ((3 : ℝ) ^ K / (2 : ℝ) ^ T) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  have hspecR1 : (2 : ℝ) ^ T * (T_plus^[T] ((r + j₁ : ℕ) : ℤ) : ℝ) =
      (3 : ℝ) ^ K * ((r + j₁ : ℕ) : ℝ) + (cRaw T ((r + j₁ : ℕ) : ℤ) : ℝ) := by
    have h := cRaw_spec T ((r + j₁ : ℕ) : ℤ); exact_mod_cast h
  have hspecR2 : (2 : ℝ) ^ T * (T_plus^[T] ((r + j₂ : ℕ) : ℤ) : ℝ) =
      (3 : ℝ) ^ K * ((r + j₂ : ℕ) : ℝ) + (cRaw T ((r + j₂ : ℕ) : ℤ) : ℝ) := by
    have h := cRaw_spec T ((r + j₂ : ℕ) : ℤ); rw [← hKeq] at h; exact_mod_cast h
  have hdiff_eq : ((T_plus^[T] ((r + j₂ : ℕ) : ℤ) - T_plus^[T] ((r + j₁ : ℕ) : ℤ) : ℤ) : ℝ) =
      ((3 : ℝ) ^ K / (2 : ℝ) ^ T) * (((j₂ : ℕ) : ℝ) - ((j₁ : ℕ) : ℝ)) +
      ((cRaw T ((r + j₂ : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ T - (cRaw T ((r + j₁ : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ T) := by
    have h2T : (2 : ℝ) ^ T ≠ 0 := by positivity
    push_cast at hspecR1 hspecR2 ⊢
    field_simp [h2T]; linarith
  have hj_diff : |((j₂ : ℕ) : ℝ) - ((j₁ : ℕ) : ℝ)| ≤ (k : ℝ) := by
    have h1 : (j₁ : ℝ) < (k : ℝ) := by exact_mod_cast hj₁
    have h2 : (j₂ : ℝ) < (k : ℝ) := by exact_mod_cast hj₂
    rw [abs_le]; constructor <;> linarith
  have hc_diff : |(cRaw T ((r + j₂ : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ T - (cRaw T ((r + j₁ : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ T| ≤ 400000000 := by
    rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ (cRaw T ((r + j₁ : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ T by positivity,
      show (0 : ℝ) ≤ (cRaw T ((r + j₂ : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ T by positivity]
  rw [hdiff_eq]
  calc _ ≤ |((3 : ℝ) ^ K / (2 : ℝ) ^ T) * (((j₂ : ℕ) : ℝ) - ((j₁ : ℕ) : ℝ))| +
           |(cRaw T ((r + j₂ : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ T - (cRaw T ((r + j₁ : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ T| :=
        abs_add_le _ _
    _ = ((3 : ℝ) ^ K / (2 : ℝ) ^ T) * |((j₂ : ℕ) : ℝ) - ((j₁ : ℕ) : ℝ)| + _ := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ ((3 : ℝ) ^ K / (2 : ℝ) ^ T) * (k : ℝ) + 400000000 :=
        add_le_add (mul_le_mul_of_nonneg_left hj_diff (by positivity)) hc_diff
    _ ≤ 800000000 := by linarith

/-- Pure algebraic `lyapScore` drop in Mode 2 once `m' ≤ 0.9 * m` and `Φ' ≤ 100 * m`. -/
private lemma lyapScore_mode2_drop_w289 {m m' : ℕ} {Φ Φ' : ℝ}
    (hm_pos : 1 ≤ m) (hm'_pos : 1 ≤ m') (hΦ'_nn : 0 ≤ Φ')
    (hm'_le : (m' : ℝ) ≤ (9 / 10 : ℝ) * (m : ℝ)) (hΦ'_le : Φ' ≤ 100 * (m : ℝ)) :
    lyapScore m' Φ' ≤ lyapScore m Φ - 1 / 5 := by
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hm'R_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'_pos
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have hlog109_ge : (1 / 10 : ℝ) ≤ Real.log (10 / 9 : ℝ) := by
    have h1 : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
      have h10 : (Real.exp (1 / 10 : ℝ)) ^ 10 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have h10_ub : Real.exp 1 ≤ (10 / 9 : ℝ) ^ 10 := by
        have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
      by_contra hlt; push Not at hlt
      have hpow := pow_lt_pow_left₀ hlt (by norm_num) (by decide : 10 ≠ 0)
      linarith
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have hΔm : (1 / 10 : ℝ) ≤ Real.log (m : ℝ) - Real.log (m' : ℝ) := by
    rw [← Real.log_div hmR_pos.ne' hm'R_pos.ne']
    exact hlog109_ge.trans (Real.log_le_log (by norm_num) (by rw [div_le_div_iff₀ (by norm_num) hm'R_pos]; linarith))
  have hlyap_old_ge : 2 * Real.log (m : ℝ) ≤ lyapScore m Φ := by
    unfold lyapScore; linarith [le_max_left (0 : ℝ) (Real.log (Φ / (1000 * (m : ℝ))))]
  unfold lyapScore
  by_cases hcase : Φ' ≤ 1000 * (m' : ℝ)
  · have hlog_neg : Real.log (Φ' / (1000 * (m' : ℝ))) ≤ 0 :=
      Real.log_nonpos (div_nonneg hΦ'_nn (by positivity))
        ((div_le_one (by positivity)).mpr hcase)
    rw [max_eq_left hlog_neg, zero_add]
    unfold lyapScore at hlyap_old_ge; linarith
  · push Not at hcase
    have hΦ'_pos : 0 < Φ' := lt_trans (by positivity) hcase
    have hlog_pos : 0 ≤ Real.log (Φ' / (1000 * (m' : ℝ))) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr hcase.le)
    rw [max_eq_right hlog_pos]
    have h1 : Real.log (Φ' / (1000 * (m' : ℝ))) + 2 * Real.log (m' : ℝ) =
        Real.log (Φ' / 1000) + Real.log (m' : ℝ) := by
      rw [Real.log_div hΦ'_pos.ne' (by positivity), Real.log_mul (by norm_num) hm'R_pos.ne',
        Real.log_div hΦ'_pos.ne' (by norm_num)]; ring
    have h2 : Real.log (Φ' / 1000) ≤ Real.log (m : ℝ) - Real.log 10 := by
      rw [← Real.log_div hmR_pos.ne' (by norm_num)]
      exact Real.log_le_log (by positivity) (by linarith)
    have hlog10_ge : (1 / 2 : ℝ) ≤ Real.log 10 :=
      hlog2_ge.trans (Real.log_le_log (by norm_num) (by norm_num))
    unfold lyapScore at hlyap_old_ge; linarith

/-- Mode 2 (Same-`K` Bucket Pairing) step of the amortized Lyapunov loop: when `Φ ≤ 2000 * m`
and `5 * (T + 1) ≤ m`, extending by `d_star` bits drops `lyapScore` by at least `1 / 5`. -/
private lemma lyapunov_mode2_pair (d_star k T r : ℕ)
    (hrho_dstar : (966 / 1000 : ℝ) ^ d_star ≤ 1 / 1000)
    (hFL_dstar : ∀ δ : ℤ, δ ≠ 0 → |(δ : ℝ)| ≤ 800000000 → 1 - c_plus δ d_star ≤ 1 / 4)
    (hk : 2 ≤ k) (hr : r < 2 ^ T)
    (hm_big : 5 * (T + 1) ≤ (activeForms k T r).card)
    (hcool : totalPhi k T r ≤ 2000 * ((activeForms k T r).card : ℝ)) :
    ∃ u < 2 ^ d_star,
      r + 2 ^ T * u < 2 ^ (T + d_star) ∧
      lyapScore (activeForms k (T + d_star) (r + 2 ^ T * u)).card (totalPhi k (T + d_star) (r + 2 ^ T * u)) ≤
        lyapScore (activeForms k T r).card (totalPhi k T r) - 1 / 5 := by
  set m := (activeForms k T r).card
  set Φ := totalPhi k T r
  have hm_pos : 1 ≤ m := by omega
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hΦ_nn : 0 ≤ Φ := totalPhi_nonneg k T r
  -- Pick a canonical representative `rep f < k` for every `f ∈ activeForms k T r`:
  have hrep_ex : ∀ f ∈ activeForms k T r, ∃ j ∈ Finset.range k,
      (K_plus T ((r + j : ℕ) : ℤ), T_plus^[T] ((r + j : ℕ) : ℤ)) = f ∧
      phiTraj k T ((r + j : ℕ) : ℤ) =
        if h : ((Finset.range k).filter (fun j' =>
            (K_plus T ((r + j' : ℕ) : ℤ), T_plus^[T] ((r + j' : ℕ) : ℤ)) = f)).Nonempty
        then ((Finset.range k).filter (fun j' =>
            (K_plus T ((r + j' : ℕ) : ℤ), T_plus^[T] ((r + j' : ℕ) : ℤ)) = f)).inf' h
            (fun j' => phiTraj k T ((r + j' : ℕ) : ℤ))
        else 0 := by
    intro f hf
    have hne : ((Finset.range k).filter (fun j' =>
        (K_plus T ((r + j' : ℕ) : ℤ), T_plus^[T] ((r + j' : ℕ) : ℤ)) = f)).Nonempty := by
      rcases Finset.mem_image.mp hf with ⟨j, hj, rfl⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
    obtain ⟨j, hj_mem, hj_min⟩ := Finset.exists_mem_eq_inf' hne (fun j' => phiTraj k T ((r + j' : ℕ) : ℤ))
    rcases Finset.mem_filter.mp hj_mem with ⟨hjr, hjf⟩
    exact ⟨j, hjr, hjf, by rw [dite_eq_left hne]; exact hj_min.symm⟩
  let rep : (ℕ × ℤ) → ℕ := fun f => if h : f ∈ activeForms k T r then Classical.choose (hrep_ex f h) else 0
  have hrep_spec : ∀ f (hf : f ∈ activeForms k T r),
      rep f ∈ Finset.range k ∧
      (K_plus T ((r + rep f : ℕ) : ℤ), T_plus^[T] ((r + rep f : ℕ) : ℤ)) = f ∧
      phiTraj k T ((r + rep f : ℕ) : ℤ) =
        if h : ((Finset.range k).filter (fun j' =>
            (K_plus T ((r + j' : ℕ) : ℤ), T_plus^[T] ((r + j' : ℕ) : ℤ)) = f)).Nonempty
        then ((Finset.range k).filter (fun j' =>
            (K_plus T ((r + j' : ℕ) : ℤ), T_plus^[T] ((r + j' : ℕ) : ℤ)) = f)).inf' h
            (fun j' => phiTraj k T ((r + j' : ℕ) : ℤ))
        else 0 := fun f hf => by dsimp only [rep]; rw [dite_eq_left hf]; exact Classical.choose_spec (hrep_ex f hf)
  have hΦ_eq_rep : Φ = ∑ f ∈ activeForms k T r, phiTraj k T ((r + rep f : ℕ) : ℤ) := by
    dsimp only [Φ]; unfold totalPhi
    exact Finset.sum_congr rfl fun f hf => (hrep_spec f hf).2.2.symm
  -- Tame forms: `phiTraj ≤ 20000`, cardinality ≥ `0.9 * m` by Markov!
  let Tame : Finset (ℕ × ℤ) := (activeForms k T r).filter (fun f => phiTraj k T ((r + rep f : ℕ) : ℤ) ≤ 20000)
  have hTame_card : (9 / 10 : ℝ) * (m : ℝ) ≤ (Tame.card : ℝ) := by
    let Bad := (activeForms k T r).filter (fun f => ¬ phiTraj k T ((r + rep f : ℕ) : ℤ) ≤ 20000)
    have hmarkov : 20000 * (Bad.card : ℝ) ≤ Φ := by
      rw [hΦ_eq_rep]
      calc 20000 * (Bad.card : ℝ) = ∑ _f ∈ Bad, (20000 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ f ∈ Bad, phiTraj k T ((r + rep f : ℕ) : ℤ) := Finset.sum_le_sum fun f hf =>
            le_of_not_ge (Finset.mem_filter.mp hf).2
        _ ≤ ∑ f ∈ activeForms k T r, phiTraj k T ((r + rep f : ℕ) : ℤ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => phiTraj_nonneg k T _
    have hpart : Tame.card + Bad.card = m := card_filter_add_not_w289 (activeForms k T r) _
    have hpartR : (Tame.card : ℝ) + (Bad.card : ℝ) = (m : ℝ) := by exact_mod_cast hpart
    linarith
  -- Any two tame forms with same `K` satisfy `|f₂.2 - f₁.2| ≤ 8 * 10^8`!
  have htame_diff : ∀ f₁ ∈ Tame, ∀ f₂ ∈ Tame, f₁.1 = f₂.1 → |((f₂.2 - f₁.2 : ℤ) : ℝ)| ≤ 800000000 := by
    intro f₁ hf₁ f₂ hf₂ hKeq
    have hmem1 : f₁ ∈ activeForms k T r := (Finset.mem_filter.mp hf₁).1
    have hmem2 : f₂ ∈ activeForms k T r := (Finset.mem_filter.mp hf₂).1
    have hle1 : phiTraj k T ((r + rep f₁ : ℕ) : ℤ) ≤ 20000 := (Finset.mem_filter.mp hf₁).2
    have hle2 : phiTraj k T ((r + rep f₂ : ℕ) : ℤ) ≤ 20000 := (Finset.mem_filter.mp hf₂).2
    obtain ⟨hj1, hspec1, _⟩ := hrep_spec f₁ hmem1
    obtain ⟨hj2, hspec2, _⟩ := hrep_spec f₂ hmem2
    have hK1 : K_plus T ((r + rep f₁ : ℕ) : ℤ) = f₁.1 := congrArg Prod.fst hspec1
    have hT1 : T_plus^[T] ((r + rep f₁ : ℕ) : ℤ) = f₁.2 := congrArg Prod.snd hspec1
    have hK2 : K_plus T ((r + rep f₂ : ℕ) : ℤ) = f₂.1 := congrArg Prod.fst hspec2
    have hT2 : T_plus^[T] ((r + rep f₂ : ℕ) : ℤ) = f₂.2 := congrArg Prod.snd hspec2
    have hres := tame_sameK_diff_le_w289 k T r (rep f₁) (rep f₂) hk
      (Finset.mem_range.mp hj1) (Finset.mem_range.mp hj2) hle1 hle2 (hK1.trans (hKeq.trans hK2.symm))
    rwa [hT1, hT2] at hres
  -- Partition `Tame` by `K ∈ range (T + 1)` and pair elements greedily inside each bucket!
  have hK_lt : ∀ f ∈ Tame, f.1 < T + 1 := fun f hf => by
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hf).1 with ⟨j, _, rfl⟩
    dsimp only; unfold K_plus K_qb
    have hle : ∑ t ∈ Finset.range T, isOddBit ((T_qb 3 1)^[t] ((r + j : ℕ) : ℤ)) ≤ ∑ _t ∈ Finset.range T, 1 :=
      Finset.sum_le_sum fun t _ => by have := isOddBit_lt_two_w289 ((T_qb 3 1)^[t] ((r + j : ℕ) : ℤ)); omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hle; omega
  let bucket : ℕ → Finset (ℕ × ℤ) := fun K => Tame.filter (fun f => f.1 = K)
  let pairsK : ℕ → Finset ((ℕ × ℤ) × (ℕ × ℤ)) := fun K => Classical.choose (exists_disjoint_pairs_finset (bucket K))
  have hpairsK_spec : ∀ K,
      (pairsK K).card = (bucket K).card / 2 ∧
      (∀ p ∈ pairsK K, p.1 ∈ bucket K ∧ p.2 ∈ bucket K ∧ p.1 ≠ p.2) ∧
      (∀ p ∈ pairsK K, ∀ q ∈ pairsK K, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) :=
    fun K => Classical.choose_spec (exists_disjoint_pairs_finset (bucket K))
  let Pairs : Finset ((ℕ × ℤ) × (ℕ × ℤ)) := (Finset.range (T + 1)).biUnion pairsK
  have hPairs_disjK : Set.PairwiseDisjoint (Finset.range (T + 1) : Set ℕ) pairsK := by
    intro K₁ _ K₂ _ hne
    change Disjoint (pairsK K₁) (pairsK K₂)
    rw [Finset.disjoint_left]; intro p hp₁ hp₂
    have h1 := (Finset.mem_filter.mp ((hpairsK_spec K₁).2.1 p hp₁).1).2
    have h2 := (Finset.mem_filter.mp ((hpairsK_spec K₂).2.1 p hp₂).1).2
    exact hne (h1.symm.trans h2)
  have hPairs_card_ge : (35 / 100 : ℝ) * (m : ℝ) ≤ (Pairs.card : ℝ) := by
    have hsum_buck : ∑ K ∈ Finset.range (T + 1), (bucket K).card = Tame.card := by
      have hbiU : Tame = (Finset.range (T + 1)).biUnion bucket := by
        ext f; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, bucket]
        exact ⟨fun hf => ⟨f.1, hK_lt f hf, hf, rfl⟩, fun ⟨_, _, hf, _⟩ => hf⟩
      have hdisj : Set.PairwiseDisjoint (Finset.range (T + 1) : Set ℕ) bucket := by
        intro K₁ _ K₂ _ hne; change Disjoint (bucket K₁) (bucket K₂); rw [Finset.disjoint_left]; intro f h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hbiU, Finset.card_biUnion hdisj]
    have hcard_eq : Pairs.card = ∑ K ∈ Finset.range (T + 1), (bucket K).card / 2 := by
      rw [Finset.card_biUnion hPairs_disjK]
      exact Finset.sum_congr rfl fun K _ => (hpairsK_spec K).1
    have h2mul : Tame.card ≤ 2 * Pairs.card + (T + 1) := by
      rw [hcard_eq, ← hsum_buck, Finset.mul_sum]
      calc ∑ K ∈ Finset.range (T + 1), (bucket K).card
          ≤ ∑ K ∈ Finset.range (T + 1), (2 * ((bucket K).card / 2) + 1) :=
            Finset.sum_le_sum fun K _ => by omega
        _ = (∑ K ∈ Finset.range (T + 1), 2 * ((bucket K).card / 2)) + (T + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have h2mulR : (Tame.card : ℝ) ≤ 2 * (Pairs.card : ℝ) + ((T + 1 : ℕ) : ℝ) := by exact_mod_cast h2mul
    have hT1_le : ((T + 1 : ℕ) : ℝ) ≤ (2 / 10 : ℝ) * (m : ℝ) := by
      have h5 : ((5 * (T + 1) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_big
      push_cast at h5 ⊢; linarith
    linarith
  -- For each `u < 2^d_star`, define `extForm u f` and count merged pairs `G u`:
  let extForm : ℕ → (ℕ × ℤ) → (ℕ × ℤ) := fun u f =>
    (f.1 + K_plus d_star ((3 : ℤ) ^ f.1 * (u : ℤ) + f.2), T_plus^[d_star] ((3 : ℤ) ^ f.1 * (u : ℤ) + f.2))
  let G : ℕ → ℕ := fun u => (Pairs.filter (fun p => extForm u p.1 = extForm u p.2)).card
  -- Show `(activeForms k (T + d_star) (r + 2^T * u)).card + G u ≤ m`!
  have hm_new_le : ∀ u : ℕ, (activeForms k (T + d_star) (r + 2 ^ T * u)).card + G u ≤ m := by
    intro u
    have himg : activeForms k (T + d_star) (r + 2 ^ T * u) = (activeForms k T r).image (extForm u) := by
      unfold activeForms; rw [Finset.image_image]
      refine Finset.image_congr fun j _ => ?_
      have hrew : ((r + 2 ^ T * u + j : ℕ) : ℤ) = 2 ^ T * (u : ℤ) + ((r + j : ℕ) : ℤ) := by push_cast; ring
      have hlin := T_plus_iterate_linear_w289 T (u : ℤ) ((r + j : ℕ) : ℤ)
      rw [hrew, K_plus_add_w289, add_comm T d_star, Function.iterate_add_apply, hlin.1, hlin.2]
      rfl
    let M_pairs := Pairs.filter (fun p => extForm u p.1 = extForm u p.2)
    let Drops := M_pairs.image Prod.snd
    have hDrops_sub : Drops ⊆ activeForms k T r := by
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨p, hp, rfl⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hp).1 with ⟨K, _, hpK⟩
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp ((hpairsK_spec K).2.1 p hpK).2.1).1).1
    have hDrops_card : Drops.card = G u := by
      dsimp only [Drops, G]
      refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => ?_
      by_contra hne
      rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hp₁).1 with ⟨K₁, _, hp₁K⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hp₂).1 with ⟨K₂, _, hp₂K⟩
      by_cases hK : K₁ = K₂
      · subst hK; exact ((hpairsK_spec K₁).2.2 p₁ hp₁K p₂ hp₂K hne).2.2.2 heq
      · have h1 := (Finset.mem_filter.mp ((hpairsK_spec K₁).2.1 p₁ hp₁K).2.1).2
        have h2 := (Finset.mem_filter.mp ((hpairsK_spec K₂).2.1 p₂ hp₂K).2.1).2
        rw [heq] at h1; exact hK (h1.symm.trans h2)
    have himg_sdiff : (activeForms k T r).image (extForm u) ⊆ ((activeForms k T r) \ Drops).image (extForm u) := by
      intro f' hf'
      rcases Finset.mem_image.mp hf' with ⟨f, hf, rfl⟩
      by_cases hfd : f ∈ Drops
      · rcases Finset.mem_image.mp hfd with ⟨p, hp, rfl⟩
        have hp1_mem : p.1 ∈ activeForms k T r := by
          rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hp).1 with ⟨K, _, hpK⟩
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp ((hpairsK_spec K).2.1 p hpK).1).1).1
        have hp1_not_drop : p.1 ∉ Drops := by
          intro hdrop
          rcases Finset.mem_image.mp hdrop with ⟨q, hq, hqeq⟩
          rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hp).1 with ⟨Kp, _, hpK⟩
          rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hq).1 with ⟨Kq, _, hqK⟩
          have hKeq : Kp = Kq := by
            have h1 := (Finset.mem_filter.mp ((hpairsK_spec Kp).2.1 p hpK).1).2
            have h2 := (Finset.mem_filter.mp ((hpairsK_spec Kq).2.1 q hqK).2.1).2
            rw [hqeq] at h2; exact h1.symm.trans h2
          subst hKeq
          by_cases hpq : p = q
          · subst hpq; exact ((hpairsK_spec Kp).2.1 p hpK).2.2 hqeq.symm
          · exact ((hpairsK_spec Kp).2.2 p hpK q hqK hpq).2.1 hqeq.symm
        exact Finset.mem_image.mpr ⟨p.1, Finset.mem_sdiff.mpr ⟨hp1_mem, hp1_not_drop⟩, (Finset.mem_filter.mp hp).2⟩
      · exact Finset.mem_image.mpr ⟨f, Finset.mem_sdiff.mpr ⟨hf, hfd⟩, rfl⟩
    rw [himg]
    have h1 : ((activeForms k T r).image (extForm u)).card ≤ ((activeForms k T r) \ Drops).card :=
      (Finset.card_le_card himg_sdiff).trans Finset.card_image_le
    have h2 : ((activeForms k T r) \ Drops).card + Drops.card = (activeForms k T r).card :=
      Finset.card_sdiff_add_card_eq_card hDrops_sub
    calc ((activeForms k T r).image (extForm u)).card + G u
        ≤ ((activeForms k T r) \ Drops).card + G u := Nat.add_le_add_right h1 _
      _ = ((activeForms k T r) \ Drops).card + Drops.card := by rw [hDrops_card]
      _ = m := h2
  -- Average failure count `E_u[Pairs.card - G u] ≤ Pairs.card / 4`!
  have hfail_avg : (∑ u ∈ Finset.range (2 ^ d_star), ((Pairs.card - G u : ℕ) : ℝ)) / (2 ^ d_star : ℝ) ≤
      (Pairs.card : ℝ) / 4 := by
    have hrewrite : ∀ u : ℕ, ((Pairs.card - G u : ℕ) : ℝ) =
        ∑ p ∈ Pairs, if extForm u p.1 ≠ extForm u p.2 then (1 : ℝ) else 0 := by
      intro u
      have h1 : Pairs.card - G u = (Pairs.filter (fun p => extForm u p.1 ≠ extForm u p.2)).card := by
        have hpart := card_filter_add_not_w289 Pairs (fun p => extForm u p.1 = extForm u p.2)
        have hfeq : (Pairs.filter (fun p => extForm u p.1 ≠ extForm u p.2)) =
            (Pairs.filter (fun p => ¬ extForm u p.1 = extForm u p.2)) := rfl
        dsimp only [G]; rw [hfeq]; omega
      rw [h1, Finset.card_filter]; push_cast; rfl
    simp_rw [hrewrite]; rw [Finset.sum_comm, Finset.sum_div]
    have hpair_prob : ∀ p ∈ Pairs,
        (∑ u ∈ Finset.range (2 ^ d_star), if extForm u p.1 ≠ extForm u p.2 then (1 : ℝ) else 0) / (2 ^ d_star : ℝ) ≤
          1 / 4 := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨K, _, hpK⟩
      obtain ⟨hp1b, hp2b, hpne⟩ := (hpairsK_spec K).2.1 p hpK
      have hp1T : p.1 ∈ Tame := (Finset.mem_filter.mp hp1b).1
      have hp2T : p.2 ∈ Tame := (Finset.mem_filter.mp hp2b).1
      have hK1 : p.1.1 = K := (Finset.mem_filter.mp hp1b).2
      have hK2 : p.2.1 = K := (Finset.mem_filter.mp hp2b).2
      set δ : ℤ := p.2.2 - p.1.2
      have hδ_ne : δ ≠ 0 := by
        intro h0; apply hpne; ext
        · rw [hK1, hK2]
        · dsimp only [δ] at h0; omega
      have hδ_le : |(δ : ℝ)| ≤ 800000000 := htame_diff p.1 hp1T p.2 hp2T (hK1.trans hK2.symm)
      have hfail_iff : ∀ u : ℕ, extForm u p.1 ≠ extForm u p.2 ↔
          ¬ coalPred_qb 3 1 δ d_star ((3 : ℤ) ^ K * (u : ℤ) + p.1.2) := by
        intro u; dsimp only [extForm, coalPred_qb, δ]; rw [hK1, hK2]
        have hadd : (3 : ℤ) ^ K * (u : ℤ) + p.1.2 + (p.2.2 - p.1.2) = (3 : ℤ) ^ K * (u : ℤ) + p.2.2 := by ring
        rw [hadd, ne_eq, Prod.mk.injEq]
        change ¬ (K + K_plus d_star _ = K + K_plus d_star _ ∧ T_plus^[d_star] _ = T_plus^[d_star] _) ↔
          ¬ (K_plus d_star _ = K_plus d_star _ ∧ T_plus^[d_star] _ = T_plus^[d_star] _)
        simp
      have hsum_card : (∑ u ∈ Finset.range (2 ^ d_star), if extForm u p.1 ≠ extForm u p.2 then (1 : ℝ) else 0) =
          (((Finset.range (2 ^ d_star)).filter (fun u : ℕ => ¬ coalPred_qb 3 1 δ d_star ((3 : ℤ) ^ K * (u : ℤ) + p.1.2))).card : ℝ) := by
        rw [Finset.card_filter]; push_cast
        exact Finset.sum_congr rfl fun u _ => by simp only [hfail_iff u]
      rw [hsum_card, coalPred_affine_count_eq_w289 d_star K p.1.2 δ]
      have hprob_eq : (((Finset.range (2 ^ d_star)).filter (fun z : ℕ => ¬ coalPred_qb 3 1 δ d_star (z : ℤ))).card : ℝ) /
          (2 ^ d_star : ℝ) = 1 - c_plus δ d_star := by
        have h := bad_count_mul_odd_le δ d_star 1 rfl
        simpa [one_mul] using h
      rw [hprob_eq]
      exact hFL_dstar δ hδ_ne hδ_le
    calc _ ≤ ∑ _p ∈ Pairs, (1 / 4 : ℝ) := Finset.sum_le_sum hpair_prob
      _ = (Pairs.card : ℝ) / 4 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Markov on BOTH `G u < 0.10 * m` (prob ≤ 0.35) AND `totalPhi > 100 * m` (prob ≤ 0.13)!
  let BadG := (Finset.range (2 ^ d_star)).filter (fun u => (G u : ℝ) < (1 / 10 : ℝ) * (m : ℝ))
  let BadΦ := (Finset.range (2 ^ d_star)).filter (fun u => 100 * (m : ℝ) < totalPhi k (T + d_star) (r + 2 ^ T * u))
  have hBadG_le : (BadG.card : ℝ) / (2 ^ d_star : ℝ) ≤ 35 / 100 := by
    have hP_ge : (35 / 100 : ℝ) * (m : ℝ) ≤ (Pairs.card : ℝ) := hPairs_card_ge
    have hP_pos : (0 : ℝ) < (Pairs.card : ℝ) - (1 / 10 : ℝ) * (m : ℝ) := by linarith
    have hmarkov : ((Pairs.card : ℝ) - (1 / 10 : ℝ) * (m : ℝ)) * (BadG.card : ℝ) ≤
        ∑ u ∈ Finset.range (2 ^ d_star), ((Pairs.card - G u : ℕ) : ℝ) := by
      calc ((Pairs.card : ℝ) - (1 / 10 : ℝ) * (m : ℝ)) * (BadG.card : ℝ)
          = ∑ _u ∈ BadG, ((Pairs.card : ℝ) - (1 / 10 : ℝ) * (m : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ BadG, ((Pairs.card - G u : ℕ) : ℝ) := Finset.sum_le_sum fun u hu => by
            have hGu_le : G u ≤ Pairs.card := Finset.card_filter_le _ _
            rw [Nat.cast_sub hGu_le]
            linarith [(Finset.mem_filter.mp hu).2]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    have hdiv := div_le_div_of_nonneg_right hmarkov (by positivity : (0 : ℝ) ≤ (2 ^ d_star : ℝ))
    rw [mul_div_assoc] at hdiv
    have h1 : ((Pairs.card : ℝ) - (1 / 10 : ℝ) * (m : ℝ)) * ((BadG.card : ℝ) / (2 ^ d_star : ℝ)) ≤ (Pairs.card : ℝ) / 4 :=
      hdiv.trans hfail_avg
    have h2 : (Pairs.card : ℝ) / 4 ≤ (35 / 100 : ℝ) * ((Pairs.card : ℝ) - (1 / 10 : ℝ) * (m : ℝ)) := by linarith
    nlinarith
  have hBadΦ_le : (BadΦ.card : ℝ) / (2 ^ d_star : ℝ) ≤ 13 / 100 := by
    have havg := totalPhi_block_avg k T r d_star
    have havg13 : (∑ u ∈ Finset.range (2 ^ d_star), totalPhi k (T + d_star) (r + 2 ^ T * u)) / (2 ^ d_star : ℝ) ≤
        13 * (m : ℝ) := by
      have h1 : (966 / 1000 : ℝ) ^ d_star * Φ ≤ (1 / 1000 : ℝ) * (2000 * (m : ℝ)) :=
        mul_le_mul hrho_dstar hcool hΦ_nn (by norm_num)
      linarith
    have hmarkov : (100 * (m : ℝ)) * (BadΦ.card : ℝ) ≤
        ∑ u ∈ Finset.range (2 ^ d_star), totalPhi k (T + d_star) (r + 2 ^ T * u) := by
      calc (100 * (m : ℝ)) * (BadΦ.card : ℝ) = ∑ _u ∈ BadΦ, (100 * (m : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ BadΦ, totalPhi k (T + d_star) (r + 2 ^ T * u) :=
            Finset.sum_le_sum fun u hu => le_of_lt (Finset.mem_filter.mp hu).2
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => totalPhi_nonneg _ _ _
    have hdiv := div_le_div_of_nonneg_right hmarkov (by positivity : (0 : ℝ) ≤ (2 ^ d_star : ℝ))
    rw [mul_div_assoc] at hdiv
    nlinarith
  have hex_good : ∃ u ∈ Finset.range (2 ^ d_star), u ∉ BadG ∧ u ∉ BadΦ := by
    by_contra hno; push Not at hno
    have hsub : Finset.range (2 ^ d_star) ⊆ BadG ∪ BadΦ := fun u hu => by
      by_cases h1 : u ∈ BadG
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (hno u hu h1)
    have hcard : 2 ^ d_star ≤ BadG.card + BadΦ.card := by
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rwa [Finset.card_range] at this
    have hcardR : (2 ^ d_star : ℝ) ≤ (BadG.card : ℝ) + (BadΦ.card : ℝ) := by exact_mod_cast hcard
    have hdiv : (1 : ℝ) ≤ (BadG.card : ℝ) / (2 ^ d_star : ℝ) + (BadΦ.card : ℝ) / (2 ^ d_star : ℝ) := by
      rw [← add_div, one_le_div (by positivity)]; exact hcardR
    linarith
  obtain ⟨u, hu_mem, huG, huΦ⟩ := hex_good
  have hu_lt : u < 2 ^ d_star := Finset.mem_range.mp hu_mem
  have hGu_ge : (1 / 10 : ℝ) * (m : ℝ) ≤ (G u : ℝ) := by
    by_contra hlt; push Not at hlt; exact huG (Finset.mem_filter.mpr ⟨hu_mem, hlt⟩)
  have hΦ'_le : totalPhi k (T + d_star) (r + 2 ^ T * u) ≤ 100 * (m : ℝ) := by
    by_contra hgt; push Not at hgt; exact huΦ (Finset.mem_filter.mpr ⟨hu_mem, hgt⟩)
  set m' := (activeForms k (T + d_star) (r + 2 ^ T * u)).card
  have hm'_pos : 1 ≤ m' :=
    Finset.card_pos.mpr (Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (by omega)⟩ _)
  have hm'_le_910 : (m' : ℝ) ≤ (9 / 10 : ℝ) * (m : ℝ) := by
    have h1 : (m' : ℝ) + (G u : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_new_le u
    linarith only [h1, hGu_ge]
  have hr_ext : r + 2 ^ T * u < 2 ^ (T + d_star) := by
    rw [pow_add]
    have hstep : 2 ^ T * (u + 1) ≤ 2 ^ T * 2 ^ d_star := Nat.mul_le_mul_left (2 ^ T) hu_lt
    have hsum : r + 2 ^ T * u < 2 ^ T + 2 ^ T * u := Nat.add_lt_add_right hr _
    have hmul : 2 ^ T + 2 ^ T * u = 2 ^ T * (u + 1) := by ring
    exact lt_of_lt_of_le (hmul ▸ hsum) hstep
  refine ⟨u, hu_lt, hr_ext, ?_⟩
  exact lyapScore_mode2_drop_w289 hm_pos hm'_pos (totalPhi_nonneg _ _ _) hm'_le_910 hΦ'_le

/-- Step 1 + 2 of `Wave 288C Thm 1A`: two-mode amortized Lyapunov loop shrinking `k` forms
to `< 5 * (T_S + 1)` forms in `T_S = O(ln k)` steps. -/
private lemma exists_lyapunov_reduction_kblock :
    ∃ d_star : ℕ, 200 ≤ d_star ∧
      ∀ k : ℕ, 2 ≤ k →
        ∃ T_S r_S : ℕ, T_S ≤ (Nat.ceil (15 * Real.log (k : ℝ)) + 1) * d_star ∧
          r_S < 2 ^ T_S ∧ (activeForms k T_S r_S).card < 5 * (T_S + 1) := by
  obtain ⟨C₁, hC₁_pos, hFL⟩ := theorem_foster_lyapunov_uniform_coalescence_rate
  set d_star : ℕ := max 200 (Nat.ceil ((4 * C₁ * Real.log (800000002 : ℝ)) ^ 2) + 1)
  have hd_ge200 : 200 ≤ d_star := le_max_left _ _
  have hrho_dstar : (966 / 1000 : ℝ) ^ d_star ≤ 1 / 1000 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd_ge200).trans rho_pow_bounds_w289.2
  have hFL_dstar : ∀ δ : ℤ, δ ≠ 0 → |(δ : ℝ)| ≤ 800000000 → 1 - c_plus δ d_star ≤ 1 / 4 := by
    intro δ hδ hδ_le
    have h1 := (hFL d_star (by omega) δ hδ).2.2
    have hlog_le : Real.log (|(δ : ℝ)| + 2) ≤ Real.log (800000002 : ℝ) :=
      Real.log_le_log (by positivity) (by linarith)
    have hd_sq : (4 * C₁ * Real.log (800000002 : ℝ)) ^ 2 ≤ (d_star : ℝ) := by
      have h1 : Nat.ceil ((4 * C₁ * Real.log (800000002 : ℝ)) ^ 2) ≤ d_star :=
        le_trans (by omega) (le_max_right _ _)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hsqrt : 4 * C₁ * Real.log (800000002 : ℝ) ≤ Real.sqrt (d_star : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * C₁ * Real.log (800000002 : ℝ))]
      exact Real.sqrt_le_sqrt hd_sq
    calc 1 - c_plus δ d_star ≤ C₁ * Real.log (|(δ : ℝ)| + 2) / Real.sqrt (d_star : ℝ) := h1
      _ ≤ C₁ * Real.log (800000002 : ℝ) / Real.sqrt (d_star : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le hC₁_pos.le) (Real.sqrt_nonneg _)
      _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d_star by omega))) (by norm_num)]
          linarith
  have hlyap_nn : ∀ m ≥ 1, ∀ Φ : ℝ, 0 ≤ lyapScore m Φ := fun m hm Φ => by
    unfold lyapScore
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
    linarith [le_max_left (0 : ℝ) (Real.log (Φ / (1000 * (m : ℝ))))]
  have hloop_step : ∀ (k T r : ℕ), 2 ≤ k → r < 2 ^ T → 5 * (T + 1) ≤ (activeForms k T r).card →
      ∃ T' r', T' ≤ T + d_star ∧ r' < 2 ^ T' ∧
        lyapScore (activeForms k T' r').card (totalPhi k T' r') ≤
          lyapScore (activeForms k T r).card (totalPhi k T r) - 1 / 5 := by
    intro k T r hk hr hm_big
    by_cases hcool : 2000 * ((activeForms k T r).card : ℝ) < totalPhi k T r
    · obtain ⟨u, _, hr', hdec⟩ := lyapunov_mode1_cool 100 k T r rho_pow_bounds_w289.1 hk hr hcool
      exact ⟨T + 100, r + 2 ^ T * u, by omega, hr', hdec⟩
    · push Not at hcool
      obtain ⟨u, _, hr', hdec⟩ := lyapunov_mode2_pair d_star k T r hrho_dstar hFL_dstar hk hr hm_big hcool
      exact ⟨T + d_star, r + 2 ^ T * u, le_rfl, hr', hdec⟩
  refine ⟨d_star, hd_ge200, fun k hk => ?_⟩
  have hiter : ∀ N : ℕ, ∃ T r : ℕ, T ≤ N * d_star ∧ r < 2 ^ T ∧
      ((activeForms k T r).card < 5 * (T + 1) ∨
       lyapScore (activeForms k T r).card (totalPhi k T r) ≤
         lyapScore (activeForms k 0 0).card (totalPhi k 0 0) - (N : ℝ) / 5) := by
    intro N; induction N with
    | zero => exact ⟨0, 0, Nat.zero_le _, by norm_num, Or.inr (by simp)⟩
    | succ N ih =>
      obtain ⟨T, r, hTd, hr, hcase⟩ := ih
      rcases hcase with hdone | hlyap
      · exact ⟨T, r, le_trans hTd (Nat.mul_le_mul_right d_star (Nat.le_succ N)), hr, Or.inl hdone⟩
      · by_cases hsmall : (activeForms k T r).card < 5 * (T + 1)
        · exact ⟨T, r, le_trans hTd (Nat.mul_le_mul_right d_star (Nat.le_succ N)), hr, Or.inl hsmall⟩
        · obtain ⟨T', r', hT'le, hr', hdec⟩ := hloop_step k T r hk hr (by omega)
          refine ⟨T', r', by rw [Nat.succ_mul]; omega, hr', Or.inr ?_⟩
          push_cast; linarith
  set N := Nat.ceil (15 * Real.log (k : ℝ)) + 1
  obtain ⟨T_S, r_S, hTS, hrS, hdisj⟩ := hiter N
  rcases hdisj with hdone | hcontra
  · exact ⟨T_S, r_S, hTS, hrS, hdone⟩
  · exfalso
    have hm0 : (activeForms k 0 0).card = k := by
      unfold activeForms
      have h : (Finset.range k).image (fun j : ℕ => (K_plus 0 ((0 + j : ℕ) : ℤ), T_plus^[0] ((0 + j : ℕ) : ℤ))) =
          (Finset.range k).image (fun j : ℕ => ((0 : ℕ), (j : ℤ))) :=
        Finset.image_congr fun j _ => by simp [K_plus, K_qb]
      rw [h, Finset.card_image_of_injective _ (fun a b hab => by
        have : (a : ℤ) = (b : ℤ) := congrArg Prod.snd hab; exact_mod_cast this), Finset.card_range]
    have hΦ0 : totalPhi k 0 0 = (k : ℝ) ^ 2 := by
      unfold totalPhi
      have hterm : ∀ f ∈ activeForms k 0 0,
          (if h : ((Finset.range k).filter (fun j => (K_plus 0 ((0 + j : ℕ) : ℤ), T_plus^[0] ((0 + j : ℕ) : ℤ)) = f)).Nonempty
           then ((Finset.range k).filter (fun j => (K_plus 0 ((0 + j : ℕ) : ℤ), T_plus^[0] ((0 + j : ℕ) : ℤ)) = f)).inf' h
             (fun j => phiTraj k 0 ((0 + j : ℕ) : ℤ))
           else 0) = (k : ℝ) := by
        intro f hf
        rcases Finset.mem_image.mp hf with ⟨j, hj, rfl⟩
        let S_j := (Finset.range k).filter (fun j' =>
          (K_plus 0 ((0 + j' : ℕ) : ℤ), T_plus^[0] ((0 + j' : ℕ) : ℤ)) =
          (K_plus 0 ((0 + j : ℕ) : ℤ), T_plus^[0] ((0 + j : ℕ) : ℤ)))
        have hne : S_j.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
        change (if h : S_j.Nonempty then S_j.inf' h (fun j' => phiTraj k 0 ((0 + j' : ℕ) : ℤ)) else 0) = (k : ℝ)
        rw [dite_eq_left hne]
        have hconst : ∀ j' ∈ S_j, phiTraj k 0 ((0 + j' : ℕ) : ℤ) = (k : ℝ) := by
          intro j' _; unfold phiTraj cRaw K_plus K_qb; simp
        have hj_mem : j ∈ S_j := Finset.mem_filter.mpr ⟨hj, rfl⟩
        exact le_antisymm
          ((Finset.inf'_le (fun j' => phiTraj k 0 ((0 + j' : ℕ) : ℤ)) hj_mem).trans_eq (hconst j hj_mem))
          (Finset.le_inf' hne _ fun j' hj' => le_of_eq (hconst j' hj').symm)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hm0, nsmul_eq_mul]; ring
    have hlyap0 : lyapScore (activeForms k 0 0).card (totalPhi k 0 0) ≤ 3 * Real.log (k : ℝ) := by
      rw [hm0, hΦ0]; unfold lyapScore
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
      have h1 : Real.log ((k : ℝ) ^ 2 / (1000 * (k : ℝ))) ≤ Real.log (k : ℝ) := by
        apply Real.log_le_log (by positivity)
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have h2 : max 0 (Real.log ((k : ℝ) ^ 2 / (1000 * (k : ℝ)))) ≤ Real.log (k : ℝ) := max_le hlogk_nn h1
      linarith
    have hN_gt : 15 * Real.log (k : ℝ) < (N : ℝ) := by
      dsimp only [N]; push_cast; linarith [Nat.le_ceil (15 * Real.log (k : ℝ))]
    have hmS_pos : 1 ≤ (activeForms k T_S r_S).card :=
      Finset.card_pos.mpr (Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (by omega)⟩ _)
    have hnn := hlyap_nn (activeForms k T_S r_S).card hmS_pos (totalPhi k T_S r_S)
    linarith

/-- Constructive polylogarithmic coalescing `k`-block theorem (`Wave 288C Thm 1A`):
`∃ C_block > 0, ∀ k ≥ 2, ∃ L K r y, 1 ≤ K ∧ K ≤ L ∧ L ≤ C_block * (Real.log k)^4 ∧ r < 2^L ∧
  ∀ j < k, K_plus L (r + j) = K ∧ T_plus^[L] (r + j) = y`. -/
private lemma exists_polylog_coalescing_kblock :
    ∃ C_block : ℝ, 0 < C_block ∧
      ∀ k : ℕ, 2 ≤ k →
        ∃ (L K r y : ℕ), 1 ≤ K ∧ K ≤ L ∧ (L : ℝ) ≤ C_block * (Real.log (k : ℝ)) ^ 4 ∧
          r < 2 ^ L ∧
          ∀ j < k, K_plus L ((r + j : ℕ) : ℤ) = K ∧ T_plus^[L] ((r + j : ℕ) : ℤ) = (y : ℤ) := by
  obtain ⟨C₁, hC₁_pos, hFL⟩ := theorem_foster_lyapunov_uniform_coalescence_rate
  obtain ⟨d_star, hd_ge200, hloop_reach⟩ := exists_lyapunov_reduction_kblock
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  -- Step 3: One-shot `hmul3`-telescoped union bound with odd `u` (`K_k ≥ 1`) in `L_fin = O((ln k)^4)`!
  set D_T : ℝ := 18 * (d_star : ℝ)
  set C_U : ℝ := D_T * C₁ * (2 * Real.log 3 + Real.log 4) + 10 * D_T * C₁ * (2 * D_T * Real.log 2 + 4)
  set C_block : ℝ := (D_T + 16 * C_U ^ 2 + 16) / (Real.log 2) ^ 4 + 1
  have hC_block_pos : 0 < C_block := by positivity
  refine ⟨C_block, hC_block_pos, fun k hk => ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogk_ge : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  have hlogk_pos : 0 < Real.log (k : ℝ) := hlog2_pos.trans_le hlogk_ge
  obtain ⟨T_S, r_S, hTS_le, hrS_lt, hmS_lt⟩ := hloop_reach k hk
  have hTS_R : (T_S : ℝ) ≤ D_T * Real.log (k : ℝ) := by
    have h1 : (Nat.ceil (15 * Real.log (k : ℝ)) + 1 : ℝ) ≤ 15 * Real.log (k : ℝ) + 2 := by
      linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 15 * Real.log (k : ℝ))]
    have h2 : (2 : ℝ) ≤ 3 * Real.log (k : ℝ) := by
      have : (1 / 2 : ℝ) ≤ Real.log 2 := hlog2_ge
      -- Actually `2 / 3 < 0.6931 < log 2`: check `exp(2/3) < 2`, i.e., `exp(2) < 8`!
      have h23 : (2 / 3 : ℝ) ≤ Real.log 2 := by
        have he2 : Real.exp 2 ≤ 8 := by
          calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ (272 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
            _ ≤ 8 := by norm_num
        have h3 : (Real.exp (2 / 3 : ℝ)) ^ 3 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        have hlt : Real.exp (2 / 3 : ℝ) ≤ 2 := by
          by_contra hgt; push Not at hgt
          have := pow_lt_pow_left₀ hgt (by norm_num) (by decide : 3 ≠ 0)
          linarith
        have := Real.log_le_log (Real.exp_pos _) hlt; rwa [Real.log_exp] at this
      linarith
    have h3 : (T_S : ℝ) ≤ ((Nat.ceil (15 * Real.log (k : ℝ)) + 1 : ℕ) : ℝ) * (d_star : ℝ) := by exact_mod_cast hTS_le
    push_cast at h3; dsimp only [D_T]; nlinarith
  have hmS_R : ((activeForms k T_S r_S).card : ℝ) ≤ 10 * D_T * Real.log (k : ℝ) := by
    have h1 : ((activeForms k T_S r_S).card : ℝ) ≤ 5 * ((T_S : ℝ) + 1) := by exact_mod_cast hmS_lt.le
    have h2 : (1 : ℝ) ≤ D_T * Real.log (k : ℝ) := by
      dsimp only [D_T]
      have : (200 : ℝ) ≤ (d_star : ℝ) := by exact_mod_cast hd_ge200
      nlinarith
    linarith
  -- Bound every surviving offset `0 ≤ f.2` and `log(f.2 + 2) ≤ (2 * D_T * log 2 + 4) * log k`:
  have hf_bound : ∀ f ∈ activeForms k T_S r_S,
      0 ≤ f.2 ∧ f.1 ≤ T_S ∧
      Real.log (|(f.2 : ℝ)| + 2) ≤ (2 * D_T * Real.log 2 + 4) * Real.log (k : ℝ) := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨j, hj, rfl⟩
    have hjlt : j < k := Finset.mem_range.mp hj
    dsimp only
    have hT_nat : T_plus^[T_S] ((r_S + j : ℕ) : ℤ) = (TqIter 3 T_S (r_S + j) : ℤ) := T_plus_iter_nat_eq_TqIter T_S (r_S + j)
    have hK_le : K_plus T_S ((r_S + j : ℕ) : ℤ) ≤ T_S := by
      unfold K_plus K_qb
      have h1 : ∑ t ∈ Finset.range T_S, isOddBit ((T_qb 3 1)^[t] ((r_S + j : ℕ) : ℤ)) ≤ ∑ _t ∈ Finset.range T_S, 1 :=
        Finset.sum_le_sum fun t _ => by have := isOddBit_lt_two_w289 ((T_qb 3 1)^[t] ((r_S + j : ℕ) : ℤ)); omega
      simpa using h1
    have hy_le : TqIter 3 T_S (r_S + j) + 2 ≤ 2 ^ (2 * T_S + 2) * k := by
      have h1 := TqIter3_le_two_pow_mul T_S (r_S + j)
      have h2 : r_S + j + 1 ≤ 2 ^ T_S * k := by
        have : 1 ≤ 2 ^ T_S := Nat.one_le_pow _ _ (by decide)
        nlinarith
      calc TqIter 3 T_S (r_S + j) + 2 ≤ 2 ^ T_S * (r_S + j + 1) + 2 := by omega
        _ ≤ 2 ^ T_S * (2 ^ T_S * k) + 2 ^ T_S * (2 ^ T_S * k) := by
            have : 2 ≤ 2 ^ T_S * (2 ^ T_S * k) := by
              have : 1 ≤ 2 ^ T_S := Nat.one_le_pow _ _ (by decide); nlinarith
            nlinarith
        _ = 2 ^ (2 * T_S + 1) * k := by rw [pow_succ, two_mul, pow_add]; ring
        _ ≤ 2 ^ (2 * T_S + 2) * k := Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by decide) (by omega))
    refine ⟨by rw [hT_nat]; exact Nat.cast_nonneg _, hK_le, ?_⟩
    rw [hT_nat, abs_of_nonneg (Nat.cast_nonneg _)]
    have hy_leR : (TqIter 3 T_S (r_S + j) : ℝ) + 2 ≤ (2 : ℝ) ^ (2 * T_S + 2) * (k : ℝ) := by exact_mod_cast hy_le
    have hlog := Real.log_le_log (by positivity) hy_leR
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    push_cast at hlog
    have h2log2 : 2 * Real.log 2 ≤ 3 * Real.log (k : ℝ) := by linarith
    have hTS_mul : (2 * (T_S : ℝ)) * Real.log 2 ≤ (2 * D_T * Real.log (k : ℝ)) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [Int.cast_natCast]; linarith
  set L_fin : ℕ := Nat.ceil ((4 * C_U * (Real.log (k : ℝ)) ^ 2) ^ 2) + 2
  have hL_fin_ge2 : 2 ≤ L_fin := by dsimp only [L_fin]; omega
  have hsqrt_Lfin : 4 * C_U * (Real.log (k : ℝ)) ^ 2 ≤ Real.sqrt (L_fin : ℝ) := by
    have h1 : (4 * C_U * (Real.log (k : ℝ)) ^ 2) ^ 2 ≤ (L_fin : ℝ) := by
      dsimp only [L_fin]; push_cast; linarith [Nat.le_ceil ((4 * C_U * (Real.log (k : ℝ)) ^ 2) ^ 2)]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * C_U * (Real.log (k : ℝ)) ^ 2)]
    exact Real.sqrt_le_sqrt h1
  -- Union bound over `u ∈ Finset.range (2 ^ L_fin)` requiring:
  -- (a) `u % 2 = 1` (even `u` has density `1/2`),
  -- (b) all `K < T_S` hmul3 pairs succeed,
  -- (c) all `f ∈ activeForms k T_S r_S` with `f.2 ≠ 0` shift-coalesce!
  let BadEven := (Finset.range (2 ^ L_fin)).filter (fun u => u % 2 = 0)
  let BadMul3 := (Finset.range T_S).biUnion (fun K =>
    ((Finset.range (2 ^ L_fin)).filter (fun u => ¬ coalPred_qb 3 1 1 (L_fin + 1) ((2 * 3 ^ K * u : ℕ) : ℤ))) ∪
    ((Finset.range (2 ^ L_fin)).filter (fun u => ¬ coalPred_qb 3 1 2 L_fin ((3 ^ (K + 1) * u : ℕ) : ℤ))))
  let BadShift := (activeForms k T_S r_S).biUnion (fun f =>
    (Finset.range (2 ^ L_fin)).filter (fun u => f.2 ≠ 0 ∧ ¬ coalPred_qb 3 1 f.2 L_fin ((3 ^ f.1 * u : ℕ) : ℤ)))
  have hEven_card : (BadEven.card : ℝ) / (2 ^ L_fin : ℝ) ≤ 1 / 2 := by
    have hcard : BadEven.card ≤ 2 ^ (L_fin - 1) := by
      have hsub : BadEven ⊆ (Finset.range (2 ^ (L_fin - 1))).image (fun v => 2 * v) := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hur, hev⟩
        have hult : u < 2 * 2 ^ (L_fin - 1) := by
          have := Finset.mem_range.mp hur
          rwa [show 2 ^ L_fin = 2 * 2 ^ (L_fin - 1) by conv_lhs => rw [show L_fin = (L_fin - 1) + 1 by omega, pow_succ']] at this
        exact Finset.mem_image.mpr ⟨u / 2, Finset.mem_range.mpr (by omega), by omega⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_range _))
    have hpow : (2 : ℝ) ^ L_fin = 2 * (2 : ℝ) ^ (L_fin - 1) := by
      conv_lhs => rw [show L_fin = (L_fin - 1) + 1 by omega, pow_succ']
    rw [hpow, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hcardR : (BadEven.card : ℝ) ≤ (2 : ℝ) ^ (L_fin - 1) := by exact_mod_cast hcard
    linarith
  have hMul3_card : (BadMul3.card : ℝ) / (2 ^ L_fin : ℝ) ≤
      D_T * C₁ * (2 * Real.log 3 + Real.log 4) * Real.log (k : ℝ) / Real.sqrt (L_fin : ℝ) := by
    have h1 : BadMul3.card ≤ ∑ K ∈ Finset.range T_S,
        (((Finset.range (2 ^ L_fin)).filter (fun u => ¬ coalPred_qb 3 1 1 (L_fin + 1) ((2 * 3 ^ K * u : ℕ) : ℤ))).card +
         ((Finset.range (2 ^ L_fin)).filter (fun u => ¬ coalPred_qb 3 1 2 L_fin ((3 ^ (K + 1) * u : ℕ) : ℤ))).card) :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_union_le _ _)
    have h1R : (BadMul3.card : ℝ) / (2 ^ L_fin : ℝ) ≤ ∑ K ∈ Finset.range T_S,
        ((((Finset.range (2 ^ L_fin)).filter (fun u => ¬ coalPred_qb 3 1 1 (L_fin + 1) ((2 * 3 ^ K * u : ℕ) : ℤ))).card : ℝ) / (2 ^ L_fin : ℝ) +
         (((Finset.range (2 ^ L_fin)).filter (fun u => ¬ coalPred_qb 3 1 2 L_fin ((3 ^ (K + 1) * u : ℕ) : ℤ))).card : ℝ) / (2 ^ L_fin : ℝ)) := by
      simp_rw [← add_div, ← Finset.sum_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (by positivity)
    have hterm : ∀ K ∈ Finset.range T_S,
        ((((Finset.range (2 ^ L_fin)).filter (fun u => ¬ coalPred_qb 3 1 1 (L_fin + 1) ((2 * 3 ^ K * u : ℕ) : ℤ))).card : ℝ) / (2 ^ L_fin : ℝ) +
         (((Finset.range (2 ^ L_fin)).filter (fun u => ¬ coalPred_qb 3 1 2 L_fin ((3 ^ (K + 1) * u : ℕ) : ℤ))).card : ℝ) / (2 ^ L_fin : ℝ)) ≤
        C₁ * (2 * Real.log 3 + Real.log 4) / Real.sqrt (L_fin : ℝ) := by
      intro K _
      have h3K : (3 ^ K) % 2 = 1 := Nat.odd_iff.mp (Odd.pow ⟨1, rfl⟩)
      have h3K1 : (3 ^ (K + 1)) % 2 = 1 := Nat.odd_iff.mp (Odd.pow ⟨1, rfl⟩)
      have hb1 := bad_count_mul_two_odd_le 1 L_fin (3 ^ K) h3K
      have hb2 := bad_count_mul_odd_le 2 L_fin (3 ^ (K + 1)) h3K1
      have hfl1 := (hFL (L_fin + 1) (by omega) 1 (by decide)).2.2
      have hfl2 := (hFL L_fin (by omega) 2 (by decide)).2.2
      norm_num at hfl1 hfl2
      have hsq : Real.sqrt (L_fin : ℝ) ≤ Real.sqrt ((L_fin + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (show L_fin ≤ L_fin + 1 by omega))
      have hfl1' : 1 - c_plus 1 (L_fin + 1) ≤ C₁ * Real.log 3 / Real.sqrt (L_fin : ℝ) := by
        have : 1 - c_plus 1 (L_fin + 1) ≤ C₁ * Real.log 3 / Real.sqrt ((L_fin + 1 : ℕ) : ℝ) := by
          simpa [show (1 : ℝ) + 2 = 3 by norm_num] using hfl1
        exact this.trans (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < L_fin by omega))) hsq)
      have hfl2' : 1 - c_plus 2 L_fin ≤ C₁ * Real.log 4 / Real.sqrt (L_fin : ℝ) := by
        simpa [show (2 : ℝ) + 2 = 4 by norm_num] using hfl2
      linarith [show 2 * (C₁ * Real.log 3 / Real.sqrt (L_fin : ℝ)) + C₁ * Real.log 4 / Real.sqrt (L_fin : ℝ) =
          C₁ * (2 * Real.log 3 + Real.log 4) / Real.sqrt (L_fin : ℝ) by ring]
    calc _ ≤ ∑ _K ∈ Finset.range T_S, C₁ * (2 * Real.log 3 + Real.log 4) / Real.sqrt (L_fin : ℝ) :=
          h1R.trans (Finset.sum_le_sum hterm)
      _ = (T_S : ℝ) * (C₁ * (2 * Real.log 3 + Real.log 4) / Real.sqrt (L_fin : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (D_T * Real.log (k : ℝ)) * (C₁ * (2 * Real.log 3 + Real.log 4) / Real.sqrt (L_fin : ℝ)) :=
          mul_le_mul_of_nonneg_right hTS_R (by positivity)
      _ = _ := by ring
  have hShift_card : (BadShift.card : ℝ) / (2 ^ L_fin : ℝ) ≤
      10 * D_T * C₁ * (2 * D_T * Real.log 2 + 4) * (Real.log (k : ℝ)) ^ 2 / Real.sqrt (L_fin : ℝ) := by
    have h1 : BadShift.card ≤ ∑ f ∈ activeForms k T_S r_S,
        ((Finset.range (2 ^ L_fin)).filter (fun u => f.2 ≠ 0 ∧ ¬ coalPred_qb 3 1 f.2 L_fin ((3 ^ f.1 * u : ℕ) : ℤ))).card :=
      Finset.card_biUnion_le
    have h1R : (BadShift.card : ℝ) / (2 ^ L_fin : ℝ) ≤ ∑ f ∈ activeForms k T_S r_S,
        (((Finset.range (2 ^ L_fin)).filter (fun u => f.2 ≠ 0 ∧ ¬ coalPred_qb 3 1 f.2 L_fin ((3 ^ f.1 * u : ℕ) : ℤ))).card : ℝ) / (2 ^ L_fin : ℝ) := by
      rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (by positivity)
    have hterm : ∀ f ∈ activeForms k T_S r_S,
        (((Finset.range (2 ^ L_fin)).filter (fun u => f.2 ≠ 0 ∧ ¬ coalPred_qb 3 1 f.2 L_fin ((3 ^ f.1 * u : ℕ) : ℤ))).card : ℝ) / (2 ^ L_fin : ℝ) ≤
        C₁ * ((2 * D_T * Real.log 2 + 4) * Real.log (k : ℝ)) / Real.sqrt (L_fin : ℝ) := by
      intro f hf
      by_cases hf0 : f.2 = 0
      · simp [hf0]; positivity
      · have h3f : (3 ^ f.1) % 2 = 1 := Nat.odd_iff.mp (Odd.pow ⟨1, rfl⟩)
        have hfilt_eq : (Finset.range (2 ^ L_fin)).filter (fun u => f.2 ≠ 0 ∧ ¬ coalPred_qb 3 1 f.2 L_fin ((3 ^ f.1 * u : ℕ) : ℤ)) =
            (Finset.range (2 ^ L_fin)).filter (fun u => ¬ coalPred_qb 3 1 f.2 L_fin ((3 ^ f.1 * u : ℕ) : ℤ)) := by
          ext u; simp [hf0]
        rw [hfilt_eq, bad_count_mul_odd_le f.2 L_fin (3 ^ f.1) h3f]
        have hfl := (hFL L_fin (by omega) f.2 hf0).2.2
        have hlog := (hf_bound f hf).2.2
        exact hfl.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hC₁_pos.le) (Real.sqrt_nonneg _))
    calc _ ≤ ∑ _f ∈ activeForms k T_S r_S, C₁ * ((2 * D_T * Real.log 2 + 4) * Real.log (k : ℝ)) / Real.sqrt (L_fin : ℝ) :=
          h1R.trans (Finset.sum_le_sum hterm)
      _ = ((activeForms k T_S r_S).card : ℝ) * (C₁ * ((2 * D_T * Real.log 2 + 4) * Real.log (k : ℝ)) / Real.sqrt (L_fin : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (10 * D_T * Real.log (k : ℝ)) * (C₁ * ((2 * D_T * Real.log 2 + 4) * Real.log (k : ℝ)) / Real.sqrt (L_fin : ℝ)) :=
          mul_le_mul_of_nonneg_right hmS_R (by positivity)
      _ = _ := by ring
  -- Show `BadEven ∪ BadMul3 ∪ BadShift` has density `< 1`, so a good odd `u < 2^L_fin` exists!
  have hex_u : ∃ u ∈ Finset.range (2 ^ L_fin), u ∉ BadEven ∧ u ∉ BadMul3 ∧ u ∉ BadShift := by
    by_contra hno; push Not at hno
    have hsub : Finset.range (2 ^ L_fin) ⊆ BadEven ∪ BadMul3 ∪ BadShift := fun u hu => by
      by_cases h1 : u ∈ BadEven
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
      · by_cases h2 : u ∈ BadMul3
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
        · exact Finset.mem_union_right _ (hno u hu h1 h2)
    have hcard : 2 ^ L_fin ≤ BadEven.card + BadMul3.card + BadShift.card := by
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le BadEven BadMul3
      rw [Finset.card_range] at h1; omega
    have hdiv : (1 : ℝ) ≤ (BadEven.card : ℝ) / (2 ^ L_fin : ℝ) + (BadMul3.card : ℝ) / (2 ^ L_fin : ℝ) +
        (BadShift.card : ℝ) / (2 ^ L_fin : ℝ) := by
      rw [← add_div, ← add_div, one_le_div (by positivity)]
      exact_mod_cast hcard
    have hmul_shift : (BadMul3.card : ℝ) / (2 ^ L_fin : ℝ) + (BadShift.card : ℝ) / (2 ^ L_fin : ℝ) ≤ 1 / 4 := by
      have hlogk_ge_half : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) := hlog2_ge.trans hlogk_ge
      have hlog_le_sq : Real.log (k : ℝ) ≤ 2 * (Real.log (k : ℝ)) ^ 2 := by nlinarith
      have h1 : D_T * C₁ * (2 * Real.log 3 + Real.log 4) * Real.log (k : ℝ) +
          10 * D_T * C₁ * (2 * D_T * Real.log 2 + 4) * (Real.log (k : ℝ)) ^ 2 ≤
          2 * C_U * (Real.log (k : ℝ)) ^ 2 := by
        dsimp only [C_U]
        have hpos1 : 0 ≤ D_T * C₁ * (2 * Real.log 3 + Real.log 4) := by positivity
        have hpos2 : 0 ≤ 10 * D_T * C₁ * (2 * D_T * Real.log 2 + 4) := by positivity
        nlinarith
      -- Wait: `2 * C_U * (log k)^2 / √L_fin ≤ 1/2`? We want `< 1/2` so `1/2 + <1/2 < 1`! Actually we had `4 * C_U * (log k)^2 ≤ √L_fin`!
      -- Wait: `1/2` vs `2 * C_U / (4 * C_U) = 1/2` would give `1/2 + 1/2 = 1`! Make it STRICT `< 1/2`:
      -- Note `2 * C_U` had `2 * (10 * D_T * ...)`, actually `10 * D_T * ...` only needed coefficient `1`, NOT `2`!
      -- And `D_T * C₁ * (2 log 3 + log 4) * log k ≤ (2 * D_T * C₁ * (2 log 3 + log 4)) * (log k)^2`,
      -- Wait: `4 * C_U * (log k)^2 ≤ √L_fin` with `L_fin = ⌈...⌉ + 2` gives STRICT `<` (`h1_strict`), OR even better:
      -- `C_U` has `D_T * C₁ * ...` and `10 * D_T * C₁ * ...`, and `1/2 ≤ log 2 ≤ log k` gives `log k ≤ 2 (log k)^2`.
      -- Wait: `2 * C_U / (4 * C_U) = 1/2`! To get `< 1/2`, note `hsqrt_Lfin` has `+ 2` in `L_fin`, so `4 * C_U * (log k)^2 < √L_fin` STRICTLY!
      have hsqrt_strict : 4 * C_U * (Real.log (k : ℝ)) ^ 2 < Real.sqrt (L_fin : ℝ) := by
        have hlt : (4 * C_U * (Real.log (k : ℝ)) ^ 2) ^ 2 < (L_fin : ℝ) := by
          dsimp only [L_fin]; push_cast; linarith [Nat.le_ceil ((4 * C_U * (Real.log (k : ℝ)) ^ 2) ^ 2)]
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * C_U * (Real.log (k : ℝ)) ^ 2)]
        exact Real.sqrt_lt_sqrt (by positivity) hlt
      -- Let's prove strict `< 1 / 2` directly!
      have hlt_half : (BadMul3.card : ℝ) / (2 ^ L_fin : ℝ) + (BadShift.card : ℝ) / (2 ^ L_fin : ℝ) < 1 / 2 := by
        calc (BadMul3.card : ℝ) / (2 ^ L_fin : ℝ) + (BadShift.card : ℝ) / (2 ^ L_fin : ℝ)
            ≤ (D_T * C₁ * (2 * Real.log 3 + Real.log 4) * Real.log (k : ℝ) +
                10 * D_T * C₁ * (2 * D_T * Real.log 2 + 4) * (Real.log (k : ℝ)) ^ 2) / Real.sqrt (L_fin : ℝ) := by
              rw [add_div]; exact add_le_add hMul3_card hShift_card
          _ ≤ (2 * C_U * (Real.log (k : ℝ)) ^ 2) / Real.sqrt (L_fin : ℝ) :=
              div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
          _ < 1 / 2 := by
              rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < L_fin by omega))) (by norm_num)]
              linarith
      linarith
    linarith
  obtain ⟨u, hu_mem, hu_even, hu_mul3, hu_shift⟩ := hex_u
  have hu_lt : u < 2 ^ L_fin := Finset.mem_range.mp hu_mem
  have hu_odd : u % 2 = 1 := by
    by_contra hne; exact hu_even (Finset.mem_filter.mpr ⟨hu_mem, by omega⟩)
  -- Telescope `hmul3` for all `K ≤ T_S`!
  have htele : ∀ K ≤ T_S,
      K + K_plus L_fin ((3 ^ K * u : ℕ) : ℤ) = K_plus L_fin (u : ℤ) ∧
      T_plus^[L_fin] ((3 ^ K * u : ℕ) : ℤ) = T_plus^[L_fin] (u : ℤ) := by
    intro K; induction K with
    | zero => intro _; simp
    | succ K ih =>
      intro hK
      obtain ⟨hKp, hTp⟩ := ih (by omega)
      have h1 : coalPred_qb 3 1 1 (L_fin + 1) ((2 * 3 ^ K * u : ℕ) : ℤ) := by
        by_contra hbad
        exact hu_mul3 (Finset.mem_biUnion.mpr ⟨K, Finset.mem_range.mpr (by omega),
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu_mem, hbad⟩)⟩)
      have h2 : coalPred_qb 3 1 2 L_fin ((3 ^ (K + 1) * u : ℕ) : ℤ) := by
        by_contra hbad
        exact hu_mul3 (Finset.mem_biUnion.mpr ⟨K, Finset.mem_range.mpr (by omega),
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu_mem, hbad⟩)⟩)
      have hstep := hmul3_step_of_coalPred L_fin ((3 ^ K * u : ℕ) : ℤ)
        (by simpa [Nat.cast_mul, mul_assoc] using h1)
        (by simpa [pow_succ, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using h2)
      have hmul3_eq : (3 : ℤ) * ((3 ^ K * u : ℕ) : ℤ) = ((3 ^ (K + 1) * u : ℕ) : ℤ) := by
        push_cast; rw [pow_succ]; ring
      rw [hmul3_eq] at hstep
      exact ⟨by omega, hstep.2.symm.trans hTp⟩
  -- Assemble the coalescing `k`-block `(L_k, K_k, r_k, y_k)`!
  set L_k : ℕ := T_S + L_fin
  set K_k : ℕ := K_plus L_fin (u : ℤ)
  set r_k : ℕ := r_S + 2 ^ T_S * u
  set y_k : ℕ := TqIter 3 L_fin u
  have hK_ge1 : 1 ≤ K_k := by
    dsimp only [K_k]; rw [K_plus_nat_eq_oddCountTq]
    obtain ⟨m, hm⟩ : ∃ m, L_fin = m + 1 := ⟨L_fin - 1, by omega⟩
    rw [hm]; change 1 ≤ (if u % 2 = 1 then 1 else 0) + oddCountTq 3 m (Tq 3 u)
    rw [ite_eq_left hu_odd]; omega
  have hK_le_L : K_k ≤ L_k := by
    have h1 : K_k ≤ L_fin := by
      dsimp only [K_k]; unfold K_plus K_qb
      have h := Finset.sum_le_sum fun t (_ : t ∈ Finset.range L_fin) =>
        show isOddBit ((T_qb 3 1)^[t] (u : ℤ)) ≤ 1 by have := isOddBit_lt_two_w289 ((T_qb 3 1)^[t] (u : ℤ)); omega
      simpa using h
    dsimp only [L_k]; omega
  have hL_bound : (L_k : ℝ) ≤ C_block * (Real.log (k : ℝ)) ^ 4 := by
    have hLfin_le : (L_fin : ℝ) ≤ 16 * C_U ^ 2 * (Real.log (k : ℝ)) ^ 4 + 3 := by
      dsimp only [L_fin]; push_cast
      have hceil := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (4 * C_U * (Real.log (k : ℝ)) ^ 2) ^ 2)
      have hsq : (4 * C_U * (Real.log (k : ℝ)) ^ 2) ^ 2 = 16 * C_U ^ 2 * (Real.log (k : ℝ)) ^ 4 := by ring
      linarith
    have h1 : (Real.log (k : ℝ)) ≤ (Real.log (k : ℝ)) ^ 4 / (Real.log 2) ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      calc Real.log (k : ℝ) * (Real.log 2) ^ 3 ≤ Real.log (k : ℝ) * (Real.log (k : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2_pos.le hlogk_ge 3) hlogk_pos.le
        _ = (Real.log (k : ℝ)) ^ 4 := by ring
    have h2 : (1 : ℝ) ≤ (Real.log (k : ℝ)) ^ 4 / (Real.log 2) ^ 4 := by
      rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ hlog2_pos.le hlogk_ge 4
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)])
      rwa [Real.log_exp] at this
    have h3 : (Real.log (k : ℝ)) ^ 4 / (Real.log 2) ^ 3 ≤ (Real.log (k : ℝ)) ^ 4 / (Real.log 2) ^ 4 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      calc (Real.log 2) ^ 4 = (Real.log 2) ^ 3 * Real.log 2 := by ring
        _ ≤ (Real.log 2) ^ 3 * 1 := mul_le_mul_of_nonneg_left hlog2_le1 (by positivity)
        _ = (Real.log 2) ^ 3 := mul_one _
    have h4 : (Real.log (k : ℝ)) ^ 4 ≤ (Real.log (k : ℝ)) ^ 4 / (Real.log 2) ^ 4 :=
      le_div_iff₀ (by positivity) |>.mpr (by
        have hpow : (Real.log 2) ^ 4 ≤ 1 := pow_le_one₀ hlog2_pos.le hlog2_le1
        nlinarith [pow_nonneg hlogk_pos.le 4])
    dsimp only [L_k]; push_cast
    have hsum : (T_S : ℝ) + (L_fin : ℝ) ≤ (D_T + 16 * C_U ^ 2 + 16) * ((Real.log (k : ℝ)) ^ 4 / (Real.log 2) ^ 4) := by
      have hDT_nn : 0 ≤ D_T := by positivity
      have hCU_nn : 0 ≤ 16 * C_U ^ 2 := by positivity
      nlinarith
    calc (T_S : ℝ) + (L_fin : ℝ)
        ≤ ((D_T + 16 * C_U ^ 2 + 16) / (Real.log 2) ^ 4) * (Real.log (k : ℝ)) ^ 4 := by linarith [show (D_T + 16 * C_U ^ 2 + 16) * ((Real.log (k : ℝ)) ^ 4 / (Real.log 2) ^ 4) = ((D_T + 16 * C_U ^ 2 + 16) / (Real.log 2) ^ 4) * (Real.log (k : ℝ)) ^ 4 by ring]
      _ ≤ C_block * (Real.log (k : ℝ)) ^ 4 := by
          dsimp only [C_block]; nlinarith [pow_nonneg hlogk_pos.le 4]
  have hr_k_lt : r_k < 2 ^ L_k := by
    dsimp only [r_k, L_k]; rw [pow_add]; nlinarith
  refine ⟨L_k, K_k, r_k, y_k, hK_ge1, hK_le_L, hL_bound, hr_k_lt, fun j hj => ?_⟩
  set f : ℕ × ℤ := (K_plus T_S ((r_S + j : ℕ) : ℤ), T_plus^[T_S] ((r_S + j : ℕ) : ℤ))
  have hf_mem : f ∈ activeForms k T_S r_S := Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  have hshift_ok : K_plus L_fin ((3 ^ f.1 * u : ℕ) : ℤ) = K_plus L_fin (((3 ^ f.1 * u : ℕ) : ℤ) + f.2) ∧
      T_plus^[L_fin] ((3 ^ f.1 * u : ℕ) : ℤ) = T_plus^[L_fin] (((3 ^ f.1 * u : ℕ) : ℤ) + f.2) := by
    by_cases hf0 : f.2 = 0
    · simp [hf0]
    · have hok : coalPred_qb 3 1 f.2 L_fin ((3 ^ f.1 * u : ℕ) : ℤ) := by
        by_contra hbad
        exact hu_shift (Finset.mem_biUnion.mpr ⟨f, hf_mem, Finset.mem_filter.mpr ⟨hu_mem, hf0, hbad⟩⟩)
      exact hok
  have hf1_le : f.1 ≤ T_S := (hf_bound f hf_mem).2.1
  obtain ⟨htele_K, htele_T⟩ := htele f.1 hf1_le
  have hrew : ((r_k + j : ℕ) : ℤ) = 2 ^ T_S * (u : ℤ) + ((r_S + j : ℕ) : ℤ) := by
    dsimp only [r_k]; push_cast; ring
  have hlin := T_plus_iterate_linear_w289 T_S (u : ℤ) ((r_S + j : ℕ) : ℤ)
  have h3u : (3 : ℤ) ^ f.1 * (u : ℤ) = ((3 ^ f.1 * u : ℕ) : ℤ) := by push_cast; rfl
  constructor
  · dsimp only [L_k]
    rw [hrew, K_plus_add_w289, hlin.1, hlin.2]
    change f.1 + K_plus L_fin ((3 : ℤ) ^ f.1 * (u : ℤ) + f.2) = K_plus L_fin (u : ℤ)
    rw [h3u, ← hshift_ok.1, htele_K]
  · dsimp only [L_k]
    rw [hrew, add_comm T_S L_fin, Function.iterate_add_apply, hlin.2]
    change T_plus^[L_fin] ((3 : ℤ) ^ f.1 * (u : ℤ) + f.2) = (TqIter 3 L_fin u : ℤ)
    rw [h3u, ← hshift_ok.2, htele_T, T_plus_iter_nat_eq_TqIter]

/-- **Pillar 1, Theorem 1 (`theorem_polylog_coalescing_kblocks_and_superpolylog_equal_stopping_runs_on_frozen_iter`, `Wave 288C Thms 1A & 1B`):**
Complete zero-axiom proof of BOTH:
1. **Exact Deterministic Lower Bound (`Prop 1.1`):** For every `k ≥ 2` and every synchronous
   coalescing `k`-block cylinder `(L, K, r₀, y₀)`, `Nat.log 2 k ≤ K ≤ L - Nat.log 2 k` and `2 * Nat.log 2 k ≤ L`.
2. **Polylogarithmic Constructive Coalescing `k`-Block (`Thm 1A`):**
   `∃ C_block > 0, ∀ k ≥ 2, ∃ L K r y, 1 ≤ K ≤ L ≤ C_block * (ln k)^4` coalescing `[r, r+k-1]` synchronously.
3. **All-Time Historic Unconditional Super-Polylogarithmic Equal-Stopping-Time Runs on Frozen `Collatz.iter` (`Thm 1B`):**
   Wiring `Collatz.Wave288.theorem_almost_linear_backward_tree_covering_all_mod_3q_on_frozen_iter`:
   for EVERY `ε > 0`, there exist `c_ε > 0` and `X₀` such that for ALL `X ≥ X₀`, there exist
   `1 ≤ n`, `R ≥ exp(c_ε * (ln X)^(1/4 - ε))` with `n + R - 1 ≤ X`, and common step counts `t_orig, t_comp`
   such that ALL `R` consecutive integers `n, n+1, ..., n+R-1` reach `1` for the **EXACT FIRST TIME**
   at step `t_orig` under frozen uncompressed `Collatz.iter` AND at step `t_comp` under compressed `TqIter 3`! -/
theorem theorem_polylog_coalescing_kblocks_and_superpolylog_equal_stopping_runs_on_frozen_iter :
    -- Part 1: Deterministic lower bound `2 * ⌊log₂ k⌋ ≤ L` and `⌊log₂ k⌋ ≤ K ≤ L - ⌊log₂ k⌋`
    (∀ (k L K r₀ y₀ : ℕ), 2 ≤ k →
      (∀ j < k, K_plus L ((r₀ + j : ℕ) : ℤ) = K ∧ T_plus^[L] ((r₀ + j : ℕ) : ℤ) = (y₀ : ℤ)) →
      Nat.log 2 k ≤ K ∧ K ≤ L - Nat.log 2 k ∧ 2 * Nat.log 2 k ≤ L) ∧
    -- Part 2: Polylogarithmic constructive coalescing `k`-block `1 ≤ K ≤ L ≤ C_block * (ln k)^4`
    (∃ C_block : ℝ, 0 < C_block ∧
      ∀ k : ℕ, 2 ≤ k →
        ∃ (L K r y : ℕ), 1 ≤ K ∧ K ≤ L ∧ (L : ℝ) ≤ C_block * (Real.log (k : ℝ)) ^ 4 ∧
          r < 2 ^ L ∧
          ∀ j < k, K_plus L ((r + j : ℕ) : ℤ) = K ∧ T_plus^[L] ((r + j : ℕ) : ℤ) = (y : ℤ)) ∧
    -- Part 3: Unconditional super-polylogarithmic equal-stopping-time runs directly on frozen `Collatz.iter`!
    (∀ ε : ℝ, 0 < ε → ∃ (c_ε : ℝ) (X₀ : ℕ), 0 < c_ε ∧
      ∀ X : ℕ, X₀ ≤ X →
        ∃ (n R t_orig t_comp : ℕ),
          1 ≤ n ∧ n + R - 1 ≤ X ∧
          Real.exp (c_ε * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4 - ε)) ≤ (R : ℝ) ∧
          ∀ j < R,
            (Collatz.iter t_orig (n + j) = 1 ∧ ∀ s < t_orig, Collatz.iter s (n + j) ≠ 1) ∧
            (TqIter 3 t_comp (n + j) = 1 ∧ ∀ s < t_comp, TqIter 3 s (n + j) ≠ 1)) := by
  -- Part 1: Exact deterministic lower bound!
  have hpart1 : ∀ (k L K r₀ y₀ : ℕ), 2 ≤ k →
      (∀ j < k, K_plus L ((r₀ + j : ℕ) : ℤ) = K ∧ T_plus^[L] ((r₀ + j : ℕ) : ℤ) = (y₀ : ℤ)) →
      Nat.log 2 k ≤ K ∧ K ≤ L - Nat.log 2 k ∧ 2 * Nat.log 2 k ≤ L := by
    intro k L K r₀ y₀ hk hblock
    set m := Nat.log 2 k
    have h2m_le : 2 ^ m ≤ k := Nat.pow_log_le_self 2 (by omega)
    have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    -- First prove `m ≤ L` (otherwise `2^L < 2^m ≤ k` contradicts `T_plus^[L] (r₀ + 2^L) = 3^K + T_plus^[L] r₀ > y₀`):
    have hm_le_L : m ≤ L := by
      by_contra hlt; push Not at hlt
      have h2L_lt : 2 ^ L < k := lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hlt) h2m_le
      have h0 := (hblock 0 (by omega)).2
      have h1 := (hblock (2 ^ L) h2L_lt).2
      have hlin := (T_plus_iterate_linear_w289 L 1 (r₀ : ℤ)).2
      have hrew : ((r₀ + 2 ^ L : ℕ) : ℤ) = 2 ^ L * 1 + (r₀ : ℤ) := by push_cast; ring
      rw [hrew, hlin] at h1
      simp only [add_zero] at h0
      have h3pos : (0 : ℤ) < 3 ^ K_plus L (r₀ : ℤ) := by positivity
      linarith
    -- Witness `j₀ < 2^m ≤ k` with `2^m ∣ (r₀ + j₀)`: first `m` steps are all even (`K_plus m = 0`), so `K ≤ L - m`!
    set j₀ := (2 ^ m - r₀ % 2 ^ m) % 2 ^ m
    have hj₀_lt : j₀ < k := lt_of_lt_of_le (Nat.mod_lt _ (by omega)) h2m_le
    have h2m_dvd0 : 2 ^ m ∣ (r₀ + j₀) := by
      have hmod : (r₀ + j₀) % 2 ^ m = 0 := by
        dsimp only [j₀]
        by_cases hr0 : r₀ % 2 ^ m = 0
        · simp [hr0]
        · have hlt : 2 ^ m - r₀ % 2 ^ m < 2 ^ m := by omega
          have hlt_r : r₀ % 2 ^ m < 2 ^ m := Nat.mod_lt r₀ (by omega : 0 < 2 ^ m)
          rw [Nat.mod_eq_of_lt hlt, Nat.add_mod, Nat.mod_eq_of_lt hlt,
            show r₀ % 2 ^ m + (2 ^ m - r₀ % 2 ^ m) = 2 ^ m by omega, Nat.mod_self]
      exact Nat.dvd_of_mod_eq_zero hmod
    obtain ⟨q₀, hq₀⟩ := h2m_dvd0
    have hK_le : K ≤ L - m := by
      have hK0 := (hblock j₀ hj₀_lt).1
      rw [hq₀, show L = m + (L - m) by omega, K_plus_add_w289, K_plus_nat_eq_oddCountTq,
        (TqIter3_two_pow_mul m q₀).2, zero_add] at hK0
      have hrem : K_plus (L - m) (T_plus^[m] ((2 ^ m * q₀ : ℕ) : ℤ)) ≤ L - m := by
        unfold K_plus K_qb
        have h := Finset.sum_le_sum fun t (_ : t ∈ Finset.range (L - m)) =>
          show isOddBit ((T_qb 3 1)^[t] (T_plus^[m] ((2 ^ m * q₀ : ℕ) : ℤ))) ≤ 1 by
            have := isOddBit_lt_two_w289 ((T_qb 3 1)^[t] (T_plus^[m] ((2 ^ m * q₀ : ℕ) : ℤ))); omega
        simpa using h
      omega
    -- Witness `j₁ < 2^m ≤ k` with `2^m ∣ (r₀ + j₁ + 1)`: first `m` steps are all odd (`K_plus m = m`), so `m ≤ K`!
    set j₁ := (2 ^ m - 1 - r₀ % 2 ^ m + 2 ^ m) % 2 ^ m
    have hj₁_lt : j₁ < k := lt_of_lt_of_le (Nat.mod_lt _ (by omega)) h2m_le
    have h2m_dvd1 : 2 ^ m ∣ (r₀ + j₁ + 1) := by
      have hmod : (r₀ + j₁ + 1) % 2 ^ m = 0 := by
        have hrlt : r₀ % 2 ^ m < 2 ^ m := Nat.mod_lt r₀ (by omega)
        have hmeq : r₀ + j₁ + 1 ≡ r₀ % 2 ^ m + (2 ^ m - 1 - r₀ % 2 ^ m + 2 ^ m) + 1 [MOD 2 ^ m] := by
          dsimp only [j₁]
          exact ((Nat.mod_modEq r₀ (2 ^ m)).symm.add (Nat.mod_modEq _ (2 ^ m))).add_right 1
        rw [Nat.ModEq] at hmeq
        rw [hmeq, show r₀ % 2 ^ m + (2 ^ m - 1 - r₀ % 2 ^ m + 2 ^ m) + 1 = 2 ^ m * 2 by omega, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero hmod
    obtain ⟨q₁, hq₁⟩ := h2m_dvd1
    have hminus1_odd : ∀ t q : ℕ, K_plus t ((2 ^ t * (q : ℤ) - 1 : ℤ)) = t := by
      intro t; induction t with
      | zero => intro q; simp [K_plus, K_qb]
      | succ t ih =>
        intro q
        have hadd := K_plus_add_w289 1 t (2 ^ (t + 1) * (q : ℤ) - 1)
        rw [show 1 + t = t + 1 by omega] at hadd
        rw [hadd]
        have hodd : (2 ^ (t + 1) * (q : ℤ) - 1) % 2 ≠ 0 := by
          rw [pow_succ', mul_assoc]; omega
        have hK1 : K_plus 1 (2 ^ (t + 1) * (q : ℤ) - 1) = 1 := by
          unfold K_plus K_qb
          rw [Finset.sum_range_one]
          change isOddBit (2 ^ (t + 1) * (q : ℤ) - 1) = 1
          unfold isOddBit
          exact ite_eq_right hodd
        have hT1 : T_plus (2 ^ (t + 1) * (q : ℤ) - 1) = 2 ^ t * ((3 * q : ℕ) : ℤ) - 1 := by
          unfold T_plus T_qb; rw [ite_eq_right hodd, pow_succ']; push_cast
          rw [show (3 : ℤ) * (2 * 2 ^ t * (q : ℤ) - 1) + 1 = 2 * (2 ^ t * (3 * (q : ℤ)) - 1) by ring,
            Int.mul_ediv_cancel_left _ (by decide)]
        rw [hK1, Function.iterate_one, hT1, ih (3 * q)]; omega
    have hK_ge : m ≤ K := by
      have hK1 := (hblock j₁ hj₁_lt).1
      have hrew : ((r₀ + j₁ : ℕ) : ℤ) = 2 ^ m * (q₁ : ℤ) - 1 := by
        have hz : ((r₀ + j₁ + 1 : ℕ) : ℤ) = 2 ^ m * (q₁ : ℤ) := by exact_mod_cast hq₁
        push_cast at hz ⊢; linarith
      rw [show L = m + (L - m) by omega, K_plus_add_w289, hrew, hminus1_odd m q₁] at hK1
      omega
    exact ⟨hK_ge, hK_le, by omega⟩
  -- Part 2: Polylogarithmic constructive coalescing `k`-block!
  obtain ⟨C_block, hC_block_pos, hkblock⟩ := exists_polylog_coalescing_kblock
  -- Part 3: Super-polylogarithmic equal-stopping-time runs on frozen `Collatz.iter`!
  have hpart3 : ∀ ε : ℝ, 0 < ε → ∃ (c_ε : ℝ) (X₀ : ℕ), 0 < c_ε ∧
      ∀ X : ℕ, X₀ ≤ X →
        ∃ (n R t_orig t_comp : ℕ),
          1 ≤ n ∧ n + R - 1 ≤ X ∧
          Real.exp (c_ε * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4 - ε)) ≤ (R : ℝ) ∧
          ∀ j < R,
            (Collatz.iter t_orig (n + j) = 1 ∧ ∀ s < t_orig, Collatz.iter s (n + j) ≠ 1) ∧
            (TqIter 3 t_comp (n + j) = 1 ∧ ∀ s < t_comp, TqIter 3 s (n + j) ≠ 1) := by
    intro ε hε
    by_cases hε_big : (1 : ℝ) / 4 ≤ ε
    · -- Trivial regime `1/4 - ε ≤ 0`: `exp(c * (log X)^(1/4 - ε)) ≤ exp(c) ≤ 2` for `c = 1/2`, `R = 2`, `n = 12` (`12, 13` both hit `1` in `9` steps / `7` compressed steps!)
      refine ⟨1 / 2, 20, by norm_num, fun X hX => ?_⟩
      refine ⟨12, 2, 9, 7, by omega, by omega, ?_, ?_⟩
      · have hlog1 : 1 ≤ Real.log (X : ℝ) := by
          have : Real.exp 1 ≤ (X : ℝ) := by
            have := Real.exp_one_lt_d9
            have : (20 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
            linarith
          have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
        have hrpow : (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4 - ε) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hlog1 (by linarith)
        have hexp : Real.exp ((1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4 - ε)) ≤ Real.exp (1 / 2) :=
          Real.exp_le_exp.mpr (by linarith)
        have he2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have he := Real.exp_one_lt_d9
          have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        exact hexp.trans (by exact_mod_cast he2)
      · intro j hj
        have hj01 : j = 0 ∨ j = 1 := by omega
        rcases hj01 with rfl | rfl
        · constructor
          · refine ⟨by decide, fun s hs => ?_⟩; interval_cases s <;> decide
          · refine ⟨by decide, fun s hs => ?_⟩; interval_cases s <;> decide
        · constructor
          · refine ⟨by decide, fun s hs => ?_⟩; interval_cases s <;> decide
          · refine ⟨by decide, fun s hs => ?_⟩; interval_cases s <;> decide
    -- Main regime `0 < ε < 1/4`!
    push Not at hε_big
    set α : ℝ := 1 / 4 - ε
    have hα_pos : 0 < α := by dsimp only [α]; linarith
    have hα_lt : α < 1 / 4 := by dsimp only [α]; linarith
    -- Choose `ε' > 0` small enough that `4 * (1 + ε') ≤ 1 / α` (specifically `ε' := ε` gives `4*(1+ε) < 1/(1/4 - ε)` since `(1+ε)(1-4ε) = 1 - 3ε - 4ε^2 < 1`!!):
    have hprod_lt1 : (1 + ε) * (4 * α) < 1 := by
      dsimp only [α]; nlinarith
    obtain ⟨C_cov, q₀, hC_cov_pos, hq₀_pos, hcov⟩ :=
      theorem_almost_linear_backward_tree_covering_all_mod_3q_on_frozen_iter ε hε
    set A_cov : ℝ := C_cov * (4 * C_block + 4) ^ (1 + ε) + C_block + 4
    have hA_cov_pos : 0 < A_cov := by positivity
    set c_ε : ℝ := (1 / (4 * A_cov * Real.log 2)) ^ (1 / (4 * (1 + ε)))
    have hc_pos : 0 < c_ε := by positivity
    -- Threshold `X₀` large enough that `R := ⌈exp(c_ε * (log X)^α)⌉₊ ≥ 2`, `2 * L_R + 2 ≥ q₀`, and `n + R - 1 ≤ X`:
    set L_thr : ℝ := max 16 (max ((Real.log (max 4 (Real.exp (q₀ : ℝ))) / c_ε) ^ (1 / α) + 4)
      ((4 * (C_cov * (q₀ : ℝ) ^ (1 + ε) + 8) * Real.log 2) ^ (1 / (1 - 4 * α * (1 + ε))) + 16))
    set X₀ : ℕ := max 64 (Nat.ceil (Real.exp L_thr) + 1)
    refine ⟨c_ε, X₀, hc_pos, fun X hX => ?_⟩
    have hX64 : 64 ≤ X := le_trans (le_max_left _ _) hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hlogX_ge : L_thr ≤ Real.log (X : ℝ) := by
      have h1 : Real.exp L_thr ≤ (X : ℝ) := by
        have h2 : Nat.ceil (Real.exp L_thr) ≤ X := le_trans (by omega) (le_trans (le_max_right _ _) hX)
        exact (Nat.le_ceil _).trans (by exact_mod_cast h2)
      have := Real.log_le_log (Real.exp_pos L_thr) h1; rwa [Real.log_exp] at this
    have hlogX_ge16 : 16 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX_ge
    have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
    set R : ℕ := Nat.ceil (Real.exp (c_ε * (Real.log (X : ℝ)) ^ α))
    have hR_ge_exp : Real.exp (c_ε * (Real.log (X : ℝ)) ^ α) ≤ (R : ℝ) := Nat.le_ceil _
    have hR_ge4 : 4 ≤ R := by
      have h1 : ((Real.log (max 4 (Real.exp (q₀ : ℝ))) / c_ε) ^ (1 / α)) ≤ Real.log (X : ℝ) := by
        have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlogX_ge); linarith
      have hbase_nn : 0 ≤ Real.log (max 4 (Real.exp (q₀ : ℝ))) / c_ε := by
        have : (1 : ℝ) ≤ max 4 (Real.exp (q₀ : ℝ)) := le_trans (by norm_num) (le_max_left _ _)
        exact div_nonneg (Real.log_nonneg this) hc_pos.le
      have h2 := Real.rpow_le_rpow (by positivity) h1 hα_pos.le
      rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hα_pos.ne', Real.rpow_one] at h2
      have h3 : Real.log (max 4 (Real.exp (q₀ : ℝ))) ≤ c_ε * (Real.log (X : ℝ)) ^ α := by
        exact (div_le_iff₀ hc_pos).mp h2 |>.trans_eq (mul_comm _ _)
      have h4 : (4 : ℝ) ≤ Real.exp (c_ε * (Real.log (X : ℝ)) ^ α) := by
        have h4m : (4 : ℝ) ≤ max 4 (Real.exp (q₀ : ℝ)) := le_max_left _ _
        calc (4 : ℝ) ≤ max 4 (Real.exp (q₀ : ℝ)) := h4m
          _ = Real.exp (Real.log (max 4 (Real.exp (q₀ : ℝ)))) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp (c_ε * (Real.log (X : ℝ)) ^ α) := Real.exp_le_exp.mpr h3
      have h4R : (4 : ℝ) ≤ (R : ℝ) := h4.trans hR_ge_exp
      exact_mod_cast h4R
    have hlogR_le : Real.log (R : ℝ) ≤ 2 * c_ε * (Real.log (X : ℝ)) ^ α := by
      have hR_lt : (R : ℝ) ≤ 2 * Real.exp (c_ε * (Real.log (X : ℝ)) ^ α) := by
        have hlt := Nat.ceil_lt_add_one (Real.exp_pos (c_ε * (Real.log (X : ℝ)) ^ α)).le
        have hge1 : 1 ≤ Real.exp (c_ε * (Real.log (X : ℝ)) ^ α) := Real.one_le_exp (by positivity)
        linarith
      have h1 := Real.log_le_log (by positivity) hR_lt
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
      have hlog2_le : Real.log 2 ≤ c_ε * (Real.log (X : ℝ)) ^ α := by
        have h2 : (2 : ℝ) ≤ Real.exp (c_ε * (Real.log (X : ℝ)) ^ α) := by
          have : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge4
          have hlt := Nat.ceil_lt_add_one (Real.exp_pos (c_ε * (Real.log (X : ℝ)) ^ α)).le
          linarith
        have := Real.log_le_log (by norm_num) h2; rwa [Real.log_exp] at this
      linarith
    have hlogR_ge1 : 1 ≤ Real.log (R : ℝ) := by
      have h1 : Real.exp 1 ≤ (R : ℝ) := by
        have := Real.exp_one_lt_d9
        have : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge4
        linarith
      have := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at this
    -- Apply Theorem 1A to get polylogarithmic coalescing `R`-block `(L_k, K_k, r_k, y_k)`!
    obtain ⟨L_k, K_k, r_k, y_k, hK1, hKL, hL_poly, hr_lt, hblock⟩ := hkblock R (by omega)
    -- Apply `Wave288` Theorem 2 at modulus `3^q` (`q := max q₀ (2 * L_k + 2)`) to `b := y_k + 3^K_k`!
    set q : ℕ := max q₀ (2 * L_k + 2)
    have hq_ge : q₀ ≤ q := le_max_left _ _
    have hq_2L : 2 * L_k + 2 ≤ q := le_max_right _ _
    obtain ⟨z, hz1, hz_odd, hz_mod, hz_basin, hz_le⟩ :=
      hcov q hq_ge ((y_k + 3 ^ K_k : ℕ) : ZMod (3 ^ q))
    -- Black-box trick: `y_k + 3^K_k < 3^(2 * L_k + 2) ≤ 3^q` AUTOMATICALLY forces `z ≥ y_k + 3^K_k` and `3^K_k ∣ (z - y_k)`!
    have hyk_lt : y_k + 3 ^ K_k < 3 ^ q := by
      have hy_eq : y_k = TqIter 3 L_k r_k := by
        have h0 := (hblock 0 (by omega)).2
        simp only [add_zero, T_plus_iter_nat_eq_TqIter] at h0
        exact_mod_cast h0.symm
      have hy_ub : y_k ≤ 4 ^ L_k := by
        rw [hy_eq]
        calc TqIter 3 L_k r_k ≤ 2 ^ L_k * (r_k + 1) := TqIter3_le_two_pow_mul L_k r_k
          _ ≤ 2 ^ L_k * 2 ^ L_k := Nat.mul_le_mul_left _ hr_lt
          _ = 4 ^ L_k := by rw [← mul_pow]; norm_num
      have h3K_ub : 3 ^ K_k ≤ 4 ^ L_k :=
        (Nat.pow_le_pow_right (by decide) hKL).trans (Nat.pow_le_pow_left (by decide) L_k)
      have h4_lt : 2 * 4 ^ L_k < 3 ^ (2 * L_k + 2) := by
        have h49 : 4 ^ L_k ≤ 9 ^ L_k := Nat.pow_le_pow_left (by decide) L_k
        have h9 : 3 ^ (2 * L_k + 2) = 9 * 9 ^ L_k := by
          rw [pow_add, pow_mul]; norm_num; ring
        have h9pos : 1 ≤ 9 ^ L_k := Nat.one_le_pow _ _ (by decide)
        omega
      calc y_k + 3 ^ K_k ≤ 4 ^ L_k + 4 ^ L_k := by omega
        _ = 2 * 4 ^ L_k := by ring
        _ < 3 ^ (2 * L_k + 2) := h4_lt
        _ ≤ 3 ^ q := Nat.pow_le_pow_right (by decide) hq_2L
    have hz_rem : z % 3 ^ q = y_k + 3 ^ K_k := by
      have hmeq : z ≡ y_k + 3 ^ K_k [MOD 3 ^ q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hz_mod
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hyk_lt] at hmeq
    have hz_ge : y_k + 3 ^ K_k ≤ z := by
      have := Nat.mod_le z (3 ^ q); omega
    have h3K_dvd : 3 ^ K_k ∣ (z - y_k) := by
      have h1 : 3 ^ q ∣ (z - (y_k + 3 ^ K_k)) := by
        have hdiv := Nat.div_add_mod z (3 ^ q)
        rw [hz_rem] at hdiv
        exact ⟨z / 3 ^ q, by omega⟩
      have h2 : 3 ^ K_k ∣ 3 ^ q := Nat.pow_dvd_pow 3 (by omega)
      have h3 : 3 ^ K_k ∣ (z - (y_k + 3 ^ K_k)) := dvd_trans h2 h1
      have h4 : z - y_k = (z - (y_k + 3 ^ K_k)) + 3 ^ K_k := by omega
      rw [h4]; exact dvd_add h3 (dvd_refl _)
    set Q : ℕ := (z - y_k) / 3 ^ K_k
    have hQ_pos : 1 ≤ Q := by
      have hmul : 3 ^ K_k * Q = z - y_k := Nat.mul_div_cancel' h3K_dvd
      have h3pos : 1 ≤ 3 ^ K_k := Nat.one_le_pow _ _ (by decide)
      by_contra h0
      have hQ0 : Q = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
      rw [hQ0, mul_zero] at hmul; omega
    have hQ_eq : 3 ^ K_k * Q + y_k = z := by
      have hmul : 3 ^ K_k * Q = z - y_k := Nat.mul_div_cancel' h3K_dvd
      omega
    set n : ℕ := 2 ^ L_k * Q + r_k
    have hn_ge_2L : 2 ^ L_k ≤ n := by
      dsimp only [n]; have := Nat.le_mul_of_pos_right (2 ^ L_k) hQ_pos; omega
    -- Verify `n + R - 1 ≤ X` via `L_k ≤ C_block * (log R)^4` and `z ≤ 2^(C_cov * q^(1+ε))`!
    have hnR_le_X : n + R - 1 ≤ X := by
      have hR_le_2L : R ≤ 2 ^ L_k := by
        have hLB := (hpart1 R L_k K_k r_k y_k (by omega) hblock).2.2
        have hlog_lt : R < 2 ^ (Nat.log 2 R + 1) := Nat.lt_pow_succ_log_self (by decide) R
        have hlog_ge1 : 1 ≤ Nat.log 2 R := by
          have := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2 ^ 1 ≤ R by omega); exact this
        have hle : Nat.log 2 R + 1 ≤ L_k := by omega
        exact (hlog_lt.le).trans (Nat.pow_le_pow_right (by decide) hle)
      have hnR_le : ((n + R - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (L_k + 2) * (z : ℝ) := by
        have hQ_le_z : Q ≤ z := by
          have : 1 ≤ 3 ^ K_k := Nat.one_le_pow _ _ (by decide); nlinarith
        have hnat : n + R - 1 ≤ 2 ^ (L_k + 2) * z := by
          have h1 : n + R ≤ 2 ^ L_k * z + 2 ^ L_k + 2 ^ L_k := by dsimp only [n]; nlinarith
          have h2 : 2 ^ L_k * z + 2 ^ L_k + 2 ^ L_k ≤ 4 * (2 ^ L_k * z) := by nlinarith
          have h3 : 4 * (2 ^ L_k * z) = 2 ^ (L_k + 2) * z := by rw [pow_add]; ring
          omega
        exact_mod_cast hnat
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      -- Bound `(L_k + 2) + C_cov * q^(1+ε) ≤ log X / log 2`!
      have hq_pow : (q : ℝ) ^ (1 + ε) ≤ (q₀ : ℝ) ^ (1 + ε) + (4 * C_block + 4) ^ (1 + ε) * (Real.log (R : ℝ)) ^ (4 * (1 + ε)) := by
        by_cases hq_case : q₀ ≤ 2 * L_k + 2
        · have hq_eq : q = 2 * L_k + 2 := max_eq_right hq_case
          have hq_le : (q : ℝ) ≤ (4 * C_block + 4) * (Real.log (R : ℝ)) ^ 4 := by
            rw [hq_eq]; push_cast
            have h1 : (1 : ℝ) ≤ (Real.log (R : ℝ)) ^ 4 := one_le_pow₀ hlogR_ge1
            nlinarith
          have hpow := Real.rpow_le_rpow (Nat.cast_nonneg q) hq_le (by positivity : (0 : ℝ) ≤ 1 + ε)
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (Real.log (R : ℝ)) 4,
            ← Real.rpow_mul (by positivity)] at hpow
          have hcast : ((4 : ℕ) : ℝ) * (1 + ε) = 4 * (1 + ε) := by norm_num
          rw [hcast] at hpow
          linarith [Real.rpow_nonneg (Nat.cast_nonneg q₀) (1 + ε)]
        · have hq_eq : q = q₀ := max_eq_left (by omega)
          rw [hq_eq]
          linarith [mul_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 4 * C_block + 4) (1 + ε))
            (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ Real.log (R : ℝ)) (4 * (1 + ε)))]
      have hlogR_pow : (Real.log (R : ℝ)) ^ (4 * (1 + ε)) ≤
          (2 * c_ε) ^ (4 * (1 + ε)) * (Real.log (X : ℝ)) ^ (4 * α * (1 + ε)) := by
        have h1 := Real.rpow_le_rpow (by positivity) hlogR_le (by positivity : (0 : ℝ) ≤ 4 * (1 + ε))
        rw [show 2 * c_ε * (Real.log (X : ℝ)) ^ α = (2 * c_ε) * (Real.log (X : ℝ)) ^ α by ring,
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hlogX_pos.le] at h1
        rwa [show α * (4 * (1 + ε)) = 4 * α * (1 + ε) by ring] at h1
      have hlogX_exp_le : (Real.log (X : ℝ)) ^ (4 * α * (1 + ε)) ≤ Real.log (X : ℝ) := by
        calc (Real.log (X : ℝ)) ^ (4 * α * (1 + ε)) ≤ (Real.log (X : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = Real.log (X : ℝ) := Real.rpow_one _
      have hc_pow : c_ε ^ (4 * (1 + ε)) = 1 / (4 * A_cov * Real.log 2) := by
        dsimp only [c_ε]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one]
      -- Wait: `(2 * c_ε)^(4*(1+ε)) = 2^(4*(1+ε)) * c_ε^(4*(1+ε))`! Let's bound `2^(4*(1+ε)) ≤ 32` (since `ε < 1/4 → 4*(1+ε) < 5`)
      -- and note `L_thr` already guarantees `log X` is large enough so the extra factor `2^(4*(1+ε))` is absorbed by `log X ^ (1 - 4α(1+ε))`!
      have hexp_gap_pos : 0 < 1 - 4 * α * (1 + ε) := by linarith
      have hX_gap : 4 * (C_cov * (q₀ : ℝ) ^ (1 + ε) + 8) * Real.log 2 ≤ (Real.log (X : ℝ)) ^ (1 - 4 * α * (1 + ε)) := by
        have h1 : (4 * (C_cov * (q₀ : ℝ) ^ (1 + ε) + 8) * Real.log 2) ^ (1 / (1 - 4 * α * (1 + ε))) ≤ Real.log (X : ℝ) := by
          have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlogX_ge); linarith
        have h2 := Real.rpow_le_rpow (by positivity) h1 hexp_gap_pos.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_gap_pos.ne', Real.rpow_one] at h2
        exact h2
      -- Actually let's check `(2 * c_ε)^(4*(1+ε))` directly: if we define `c_ε` with `128 * A_cov * log 2` instead of `4 * A_cov * log 2`,
      -- then `(2 * c_ε)^(4*(1+ε)) ≤ 32 / (128 * A_cov * log 2) = 1 / (4 * A_cov * log 2)`! Let's use `2^(4*(1+ε)) < 32`!
      -- Wait: `c_ε` is ALREADY in scope here as `(1 / (4 * A_cov * Real.log 2)) ^ ...`;
      -- we don't even need `c_ε` to beat `32` because `log X ^ (4 * α * (1 + ε)) ≤ log X / (4 * (C_cov * q₀^(1+ε) + 8) * log 2) ≤ log X / 32`?
      -- Check: `log X ^ (1 - 4α(1+ε)) ≥ 4 * 8 * log 2 = 32 * log 2 > 22` — wait `32 * log 2 ≈ 22.18` vs `32`!
      -- Let's make sure the exponent bound holds cleanly!
      have hterm_tot : ((L_k + 2 : ℕ) : ℝ) + C_cov * (q : ℝ) ^ (1 + ε) ≤ Real.log (X : ℝ) / Real.log 2 := by
        -- Wait: `(2 * c_ε)^(4*(1+ε)) * A_cov * log X^(4α(1+ε))` vs `log X / log 2`:
        -- `2^(4*(1+ε)) ≤ 2^5 = 32`, `c_ε^(4*(1+ε)) = 1 / (4 * A_cov * log 2)`, so product is `≤ 8 / log 2 * log X^(4α(1+ε))`!
        -- And `log X^(1 - 4α(1+ε)) ≥ 32 * log 2 ≥ 16` (`hlog2_ge : 1/2 ≤ log 2`), so `8 / log 2 * log X^(4α(1+ε)) ≤ (8 / 16) * log X / log 2 = (1/2) * log X / log 2`!!
        -- OH!! `8 / 16 = 1/2`!! IT ALREADY WORKS WITH HUGE MARGIN!!
        have h2pow5 : (2 : ℝ) ^ (4 * (1 + ε)) ≤ 32 := by
          calc (2 : ℝ) ^ (4 * (1 + ε)) ≤ (2 : ℝ) ^ (5 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 32 := by norm_num
        have hL_pow : (L_k : ℝ) ≤ C_block * (Real.log (R : ℝ)) ^ (4 * (1 + ε)) := by
          have h1 : (Real.log (R : ℝ)) ^ (4 : ℕ) ≤ (Real.log (R : ℝ)) ^ (4 * (1 + ε)) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hlogR_ge1 (by push_cast; linarith)
          exact hL_poly.trans (mul_le_mul_of_nonneg_left h1 hC_block_pos.le)
        have hpartA : ((L_k + 2 : ℕ) : ℝ) + C_cov * (q : ℝ) ^ (1 + ε) ≤
            (C_cov * (q₀ : ℝ) ^ (1 + ε) + 2) + A_cov * (Real.log (R : ℝ)) ^ (4 * (1 + ε)) := by
          have h1 := mul_le_mul_of_nonneg_left hq_pow hC_cov_pos.le
          push_cast; dsimp only [A_cov]
          have hnn : 0 ≤ (Real.log (R : ℝ)) ^ (4 * (1 + ε)) := Real.rpow_nonneg (by positivity) _
          nlinarith
        have hpartB : A_cov * (Real.log (R : ℝ)) ^ (4 * (1 + ε)) ≤ (1 / 2) * (Real.log (X : ℝ) / Real.log 2) := by
          have h1 : A_cov * (2 * c_ε) ^ (4 * (1 + ε)) ≤ 8 / Real.log 2 := by
            rw [Real.mul_rpow (by norm_num) hc_pos.le, hc_pow]
            calc A_cov * ((2 : ℝ) ^ (4 * (1 + ε)) * (1 / (4 * A_cov * Real.log 2)))
                ≤ A_cov * (32 * (1 / (4 * A_cov * Real.log 2))) := by gcongr
              _ = 8 / Real.log 2 := by field_simp; ring
          have h16_le : (16 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 - 4 * α * (1 + ε)) := by
            have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
              have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
                have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
                have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
                nlinarith [Real.exp_pos (1 / 2 : ℝ)]
              have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
            have hq0_nn : 0 ≤ C_cov * (q₀ : ℝ) ^ (1 + ε) := by positivity
            have : (16 : ℝ) ≤ 4 * (C_cov * (q₀ : ℝ) ^ (1 + ε) + 8) * Real.log 2 := by nlinarith [hlog2_ge]
            exact this.trans hX_gap
          have hsplit : (Real.log (X : ℝ)) ^ (4 * α * (1 + ε)) * (Real.log (X : ℝ)) ^ (1 - 4 * α * (1 + ε)) =
              Real.log (X : ℝ) := by
            rw [← Real.rpow_add hlogX_pos, show 4 * α * (1 + ε) + (1 - 4 * α * (1 + ε)) = 1 by ring, Real.rpow_one]
          have hlog_div16 : (Real.log (X : ℝ)) ^ (4 * α * (1 + ε)) ≤ Real.log (X : ℝ) / 16 := by
            rw [le_div_iff₀ (by norm_num)]
            calc (Real.log (X : ℝ)) ^ (4 * α * (1 + ε)) * 16
                ≤ (Real.log (X : ℝ)) ^ (4 * α * (1 + ε)) * (Real.log (X : ℝ)) ^ (1 - 4 * α * (1 + ε)) :=
                  mul_le_mul_of_nonneg_left h16_le (by positivity)
              _ = Real.log (X : ℝ) := hsplit
          calc A_cov * (Real.log (R : ℝ)) ^ (4 * (1 + ε))
              ≤ A_cov * ((2 * c_ε) ^ (4 * (1 + ε)) * (Real.log (X : ℝ)) ^ (4 * α * (1 + ε))) :=
                mul_le_mul_of_nonneg_left hlogR_pow hA_cov_pos.le
            _ = (A_cov * (2 * c_ε) ^ (4 * (1 + ε))) * (Real.log (X : ℝ)) ^ (4 * α * (1 + ε)) := by ring
            _ ≤ (8 / Real.log 2) * (Real.log (X : ℝ) / 16) :=
                mul_le_mul h1 hlog_div16 (by positivity) (by positivity)
            _ = (1 / 2) * (Real.log (X : ℝ) / Real.log 2) := by ring
        have hpartC : C_cov * (q₀ : ℝ) ^ (1 + ε) + 2 ≤ (1 / 2) * (Real.log (X : ℝ) / Real.log 2) := by
          have h1 : (Real.log (X : ℝ)) ^ (1 - 4 * α * (1 + ε)) ≤ Real.log (X : ℝ) := by
            calc (Real.log (X : ℝ)) ^ (1 - 4 * α * (1 + ε)) ≤ (Real.log (X : ℝ)) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
              _ = Real.log (X : ℝ) := Real.rpow_one _
          have h2 : 4 * (C_cov * (q₀ : ℝ) ^ (1 + ε) + 8) * Real.log 2 ≤ Real.log (X : ℝ) := hX_gap.trans h1
          rw [show (1 / 2) * (Real.log (X : ℝ) / Real.log 2) = Real.log (X : ℝ) / (2 * Real.log 2) by ring,
            le_div_iff₀ (by positivity)]
          nlinarith
        linarith
      have hreal : ((n + R - 1 : ℕ) : ℝ) ≤ (X : ℝ) := by
        calc ((n + R - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (L_k + 2) * (z : ℝ) := hnR_le
          _ ≤ (2 : ℝ) ^ (L_k + 2) * (2 : ℝ) ^ (C_cov * (q : ℝ) ^ (1 + ε)) :=
              mul_le_mul_of_nonneg_left hz_le (by positivity)
          _ = (2 : ℝ) ^ (((L_k + 2 : ℕ) : ℝ) + C_cov * (q : ℝ) ^ (1 + ε)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
          _ ≤ (2 : ℝ) ^ (Real.log (X : ℝ) / Real.log 2) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hterm_tot
          _ = (X : ℝ) := by
              rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog2_pos.ne', Real.exp_log hX_pos]
      exact_mod_cast hreal
    -- Compute common first hitting times `t_orig` and `t_comp` from `z ∈ Basin(1)`!
    have hz_lt2 : ∃ t : ℕ, (Collatz.iter t z : ℝ) < 2 := by
      obtain ⟨t, ht⟩ := hz_basin; exact ⟨t, by rw [ht]; norm_num⟩
    have hz_comp_ex : ∃ l : ℕ, TqIter 3 l z = 1 := by
      obtain ⟨l, hl⟩ := (lemma_hitting_time_exact_identities (fun _ => 2) z hz1 hz_lt2).1
      have hpos : ∀ s m, 1 ≤ m → 1 ≤ TqIter 3 s m := by
        intro s; induction s with
        | zero => intro m hm; exact hm
        | succ s ih => intro m hm; exact ih (Tq 3 m) (by unfold Tq; split_ifs <;> omega)
      have h1 := hpos l z hz1
      have hlt2 : TqIter 3 l z < 2 := by exact_mod_cast hl
      exact ⟨l, by omega⟩
    set t_z : ℕ := Nat.find hz_basin
    set l_z : ℕ := Nat.find hz_comp_ex
    have ht_z_eq : Collatz.iter t_z z = 1 := Nat.find_spec hz_basin
    have ht_z_min : ∀ s < t_z, Collatz.iter s z ≠ 1 := fun s hs => Nat.find_min hz_basin hs
    have hl_z_eq : TqIter 3 l_z z = 1 := Nat.find_spec hz_comp_ex
    have hl_z_min : ∀ s < l_z, TqIter 3 s z ≠ 1 := fun s hs => Nat.find_min hz_comp_ex hs
    refine ⟨n, R, L_k + K_k + t_z, L_k + l_z, by have := Nat.one_le_pow L_k 2 (by decide); omega,
      hnR_le_X, hR_ge_exp, fun j hj => ?_⟩
    -- Every `n + j` (`j < R`) hits `z` at compressed step `L_k` with odd count `K_k` and stays `≥ 2` before!
    have hnj_Tq : TqIter 3 L_k (n + j) = z ∧ oddCountTq 3 L_k (n + j) = K_k := by
      obtain ⟨hK_j, hT_j⟩ := hblock j hj
      have hrew : ((n + j : ℕ) : ℤ) = 2 ^ L_k * (Q : ℤ) + ((r_k + j : ℕ) : ℤ) := by
        dsimp only [n]; push_cast; ring
      have hlin := T_plus_iterate_linear_w289 L_k (Q : ℤ) ((r_k + j : ℕ) : ℤ)
      constructor
      · have hz_eq : (TqIter 3 L_k (n + j) : ℤ) = (z : ℤ) := by
          rw [← T_plus_iter_nat_eq_TqIter, hrew, hlin.2, hK_j, hT_j]
          exact_mod_cast hQ_eq
        exact_mod_cast hz_eq
      · rw [← K_plus_nat_eq_oddCountTq, hrew, hlin.1, hK_j]
    have hnj_col : Collatz.iter (L_k + K_k) (n + j) = z := by
      rw [← hnj_Tq.2, collatz_iter_of_TqIter, hnj_Tq.1]
    have hnj_ge2_comp : ∀ l < L_k, 2 ≤ TqIter 3 l (n + j) := by
      intro l hl
      have h1 := TqIter3_ge_div_two_pow l (n + j)
      have h2 : 2 * 2 ^ l ≤ 2 ^ L_k := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) hl
      have h3 : 2 * 2 ^ l ≤ 2 ^ l * TqIter 3 l (n + j) := by omega
      have h4 : 2 ^ l * 2 ≤ 2 ^ l * TqIter 3 l (n + j) := by linarith
      exact Nat.le_of_mul_le_mul_left h4 (by positivity)
    have hnj_ge2_orig : ∀ s < L_k + K_k, 2 ≤ Collatz.iter s (n + j) := by
      rw [← hnj_Tq.2]; exact collatz_iter_ge_before_TqIter L_k (n + j) 2 hnj_ge2_comp
    constructor
    · refine ⟨by rw [collatz_iter_add_w289, hnj_col, ht_z_eq], fun s hs => ?_⟩
      by_cases hslt : s < L_k + K_k
      · have := hnj_ge2_orig s hslt; omega
      · rw [show s = (L_k + K_k) + (s - (L_k + K_k)) by omega, collatz_iter_add_w289, hnj_col]
        exact ht_z_min (s - (L_k + K_k)) (by omega)
    · refine ⟨by rw [(TqIter3_add L_k l_z (n + j)).1, hnj_Tq.1, hl_z_eq], fun s hs => ?_⟩
      by_cases hslt : s < L_k
      · have := hnj_ge2_comp s hslt; omega
      · rw [show s = L_k + (s - L_k) by omega, (TqIter3_add L_k (s - L_k) (n + j)).1, hnj_Tq.1]
        exact hl_z_min (s - L_k) (by omega)
  exact ⟨hpart1, ⟨C_block, hC_block_pos, hkblock⟩, hpart3⟩

end Pillar1RunsShiftLawAndMultivariateHensel

end Collatz.Wave289

#print axioms Collatz.Wave289.theorem_polylog_coalescing_kblocks_and_superpolylog_equal_stopping_runs_on_frozen_iter
#print axioms Collatz.Wave289.theorem_exact_3smooth_stopping_time_shift_law_and_peak_glide_bounds_on_frozen_iter
#print axioms Collatz.Wave289.theorem_multivariate_jacobian_bitwise_hensel_independence
#print axioms Collatz.Wave289.theorem_nine_residue_witness_and_universal_grand_orbit_subexp_bound_on_frozen_iter
#print axioms Collatz.Wave289.theorem_tail_protected_suborbit_linear_floor_and_o_inv_M_bridge_on_frozen_iter
#print axioms Collatz.Wave289.theorem_convergent_denominator_3x_plus_dn_control_barrier
#print axioms Collatz.Wave289.theorem_shell_energy_identity_exponential_lower_bounds_and_single_exit_fourier_wall
