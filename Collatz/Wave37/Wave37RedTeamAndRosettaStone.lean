import Mathlib.Data.List.TFAE
import Collatz.Statement
import Collatz.Wave33.GlobalPotentialAndModNineEquivalences
import Collatz.Wave34.DecoupledEscapeEnergyAndCycleProjection
import Collatz.Wave35.RootArrivalSaturationAndPairTrichotomy
import Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly
import Collatz.Wave36.CycleFinitenessBarriersAndConwayBoundary

/-!
# Wave 37B — Master Global-Equivalences Rosetta Stone, Unconditional Quintic Entropy Floor, & Elimination Filter Tests 18–20

This module delivers the formal kernel-verified counterpart to the Wave 37B adversarial
red-team audit of Waves 30A–36B:

1. **Pillar 1 — Master Global-Equivalences Rosetta Stone (Directly on Frozen `Collatz.Conjecture`):**
   - `collatz_global_equivalences_rosetta_stone`: a single 9-way `List.TFAE` theorem uniting all
     nine kernel-verified global characterizations of frozen `Collatz.Conjecture` across Waves 33A,
     34A, 35A, 35B, and 36B.
   - `collatz_no_divergence_rosetta_stone`: 6-way `List.TFAE` equivalence for the complete
     No-Divergence half.
   - `collatz_no_nontrivial_cycles_rosetta_stone`: 4-way `List.TFAE` equivalence for the complete
     No-Nontrivial-Cycles half.
   - `collatz_rosetta_stone_decoupled_bridge`: direct conjunction packaging the No-Divergence +
     No-Nontrivial-Cycles split with all eight `Collatz.Conjecture ↔ P_i` equivalences.

2. **Pillar 2 — Test 19: 100% Unconditional Quintic (`5x + 1`) Syracuse Entropy Floor:**
   - Closes Wave 35B's conditional caveat (`quintic_syracuse_entropy_floor_of_entropy_inequalities`)
     by constructing the actual finite quintic Syracuse offset distribution `quinticPMF n` on
     `ZMod (5 ^ n)`, proving unconditionally `quintic_offset_entropy_le_n_log_four`
     (`H_n ≤ n log 4`), `quintic_conditional_entropy_tv_chord_bound`
     (`log 5 - (H_{n+1} - H_n) ≤ (5 log 5 / 8) τ_n^(5)`), `quintic_tv_antitone`
     (`τ_{n+1}^(5) ≤ τ_n^(5)`), and `quintic_syracuse_entropy_floor_unconditional`:
     `∀ n, 8 log(5/4) / (5 log 5) ≤ quinticFineScaleTV n` (strictly positive!).

3. **Pillar 3 — Elimination Filter Tests 18 & 20:**
   - Test 18 (`martingale_moment_conservation_barrier`): explicit `3^n`-periodic nonnegative
     mean-`1` ternary-martingale densities agreeing with `syrDensity` through depth `13`,
     with exponential fine-scale `L¹` decay, uniform finite `L^q` bounds for every `q ≥ 1`,
     and exact scalar conservation `Γ̃_n = D̃_n - (1/2) log(4/3)`, yet `lim Γ̃_n < 0`.
   - Test 20 (`decoupled_phase_flow_countermodel`): explicit coalescing phase-flow model
     decoupling the forward ray from the ternary coordinate while satisfying every local
     phase-slice law (`P(t-1) - P(t) = q(t)`, `∑ |q(t)| < ∞`, `P(t) → 0` as `t → +∞`,
     `P(t) → F > 0` as `t → -∞`, `2/7 ≤ P(t-1)/P(t) ≤ 11/7`, `μ_t({x}) ≤ 3/4`).
-/

namespace Collatz.Wave37.Wave37RedTeamAndRosettaStone

set_option maxHeartbeats 800000

open Filter Topology BigOperators
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes hiding oddCount
open Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler
open Collatz.Wave31.DivergentSummabilityAndAffineDefects
open Collatz.Wave33.GlobalPotentialAndModNineEquivalences
open Collatz.Wave34.DecoupledEscapeEnergyAndCycleProjection
open Collatz.Wave35.RootArrivalSaturationAndPairTrichotomy
open Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly
open Collatz.Wave36.CycleFinitenessBarriersAndConwayBoundary

/-! ## Pillar 1 — Master Global-Equivalences Rosetta Stone -/

section Pillar1RosettaStone

/-- **Pillar 1.1 — Master 9-Way Global-Equivalences Rosetta Stone:**
All nine kernel-verified global characterizations across Waves 33A, 34A, 35A, 35B, and 36B
are pairwise equivalent to frozen `Collatz.Conjecture` (`Collatz/Statement.lean`). -/
theorem collatz_global_equivalences_rosetta_stone :
    List.TFAE [
      -- (1) Frozen Collatz.Conjecture (Collatz/Statement.lean)
      Collatz.Conjecture,
      -- (2) Mod-9 signed sublinear test (Wave 33A)
      (∀ ε : ℚ, 0 < ε → ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∀ f : ℕ → ℕ, Test H f →
        6 * modNineB f - modThreeM f ≤ ε * (H : ℚ)),
      -- (3) Decoupled ℓ² escape-energy + cycle-projection vanishing (Wave 34A)
      (Tendsto escapeEnergy atTop (nhds 0) ∧ Tendsto cycleEnergy atTop (nhds 0)),
      -- (4) Single-scalar Root-Arrival Saturation A_n → (1/2) log(4/3) (Wave 35A)
      Tendsto rootArrival atTop (nhds ((1 / 2 : ℝ) * Real.log (4 / 3))),
      -- (5) Pair-Collision sublinear growth P_n / n → 0 (Wave 35A)
      Tendsto (fun n : ℕ => pairCollision n / (n : ℝ)) atTop (nhds 0),
      -- (6) Pair-Collision first-difference vanishing P_{n+1} - P_n → 0 (Wave 35A)
      Tendsto (fun n : ℕ => pairCollision (n + 1) - pairCollision n) atTop (nhds 0),
      -- (7) Stopping-time-free arithmetic operators ker B = {0} ∧ ker J = {0} (Wave 35B)
      ((∀ f : ℕ → ℝ, Summable (fun n => (f n) ^ 2) →
          (∀ r ≥ 1, 2 * f (2 * r) = f r) →
          (∀ r ≥ 1, 2 * f (2 * r - 1) = 3 * f (3 * r - 1)) → ∀ n ≥ 1, f n = 0) ∧
       (∀ j : ℕ → ℝ, Summable (fun n => |j n|) → j 0 = 0 → j 1 = 0 →
          (∀ m ≥ 1, j m = j (2 * m) + if m % 3 = 2 then j ((2 * m - 1) / 3) else 0) →
          ∀ m ≥ 1, j m = 0)),
      -- (8) Electrical-Network Poincaré ‖f‖_∞² ≤ C · E(f) (Wave 35B)
      (∃ C : ℝ, ∀ f : ℕ → ℝ, f 1 = 0 →
        BddAbove (Set.range (fun n => |f n|)) →
        Summable (fun n : ℕ => if n > 1 then (n : ℝ) * (f n - f (T n)) ^ 2 else 0) →
        ∀ n ≥ 1, (f n) ^ 2 ≤ C * dirichletEnergy T f),
      -- (9) De Mol's 3-symbol, deletion-2 tag system halting (Wave 36B)
      (∀ n : ℕ, 1 ≤ n → ∃ w : List DeMolSym, DeMolReaches (List.replicate n .α) w ∧ DeMolHalting w)
    ] := by
  have h12 : Collatz.Conjecture ↔ _ := mod9_signed_sublinear_iff_conjecture.symm
  have h13 : Collatz.Conjecture ↔ _ := collatz_conjecture_iff_escape_and_cycle_energy_vanish
  have h14 : Collatz.Conjecture ↔ _ := root_arrival_saturation_iff_conjecture
  have h15 : Collatz.Conjecture ↔ _ := collatz_conjecture_iff_pair_collision_sublinear
  have h16 : Collatz.Conjecture ↔ _ := collatz_conjecture_iff_pair_collision_diff_vanishes
  have h17 : Collatz.Conjecture ↔ _ := combined_arithmetic_operators_iff_conjecture
  have h18 : Collatz.Conjecture ↔ _ := electrical_poincare_iff_conjecture
  have h19 : Collatz.Conjecture ↔ _ := collatz_conjecture_iff_de_mol_tag_halting.2
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_have 1 ↔ 4 := h14
  tfae_have 1 ↔ 5 := h15
  tfae_have 1 ↔ 6 := h16
  tfae_have 1 ↔ 7 := h17
  tfae_have 1 ↔ 8 := h18
  tfae_have 1 ↔ 9 := h19
  tfae_finish

/-- **Pillar 1.2 — Complete 6-Way No-Divergence Rosetta Stone:**
All six kernel-verified characterizations of boundedness of all positive Collatz orbits
are pairwise equivalent directly on frozen `Collatz.iter`. -/
theorem collatz_no_divergence_rosetta_stone :
    List.TFAE [
      -- (1) All positive orbits are bounded (canonical No-Divergence)
      (∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n))),
      -- (2) Escape energy vanishes: ℰ_n → 0 (Wave 34A)
      Tendsto escapeEnergy atTop (nhds 0),
      -- (3) Harmonic defect vanishes: Γ_n → 0 (Wave 35A)
      Tendsto gammaDefect atTop (nhds 0),
      -- (4) Cancellation-free moving spike vanishes: J_n → 0 (Wave 35A)
      Tendsto movingSpike atTop (nhds 0),
      -- (5) Stopping-time-free divergence operator is injective: ker B = {0} (Wave 35B)
      (∀ f : ℕ → ℝ, Summable (fun n => (f n) ^ 2) →
        (∀ r ≥ 1, 2 * f (2 * r) = f r) →
        (∀ r ≥ 1, 2 * f (2 * r - 1) = 3 * f (3 * r - 1)) → ∀ n ≥ 1, f n = 0),
      -- (6) Sublinear stationary trace liminf along every aperiodic odd orbit (Wave 35A)
      (∀ x : ℕ, x % 2 = 1 → (∀ j k : ℕ, 0 < k → syrOdd x (j + k) ≠ syrOdd x j) →
        liminf (fun t : ℕ => syrLimit (syrOdd x t) / (syrOdd x t : ℝ)) atTop = 0)
    ] := by
  tfae_have 1 ↔ 2 := escape_energy_vanishes_iff_all_orbits_bounded.symm
  tfae_have 1 ↔ 3 := gammaDefect_vanishes_iff_all_orbits_bounded.symm
  tfae_have 1 ↔ 4 := moving_spike_vanishes_iff_all_orbits_bounded.symm
  tfae_have 1 ↔ 5 := div_operator_injective_iff_all_orbits_bounded.symm
  tfae_have 1 ↔ 6 := all_orbits_bounded_iff_aperiodic_sublinear_liminf
  tfae_finish

/-- **Pillar 1.3 — Complete 4-Way No-Nontrivial-Cycles Rosetta Stone:**
All four kernel-verified characterizations of the absence of nontrivial positive cycles
are pairwise equivalent directly on frozen `Collatz.iter`. -/
theorem collatz_no_nontrivial_cycles_rosetta_stone :
    List.TFAE [
      -- (1) No nontrivial positive cycles on frozen Collatz.iter
      (∀ x : ℕ, 0 < x → (∃ k : ℕ, 0 < k ∧ Collatz.iter k x = x) → x = 1 ∨ x = 2 ∨ x = 4),
      -- (2) Cycle-projection ℓ² energy vanishes: ‖W_n‖² → 0 (Wave 34A)
      Tendsto cycleEnergy atTop (nhds 0),
      -- (3) Late-loss detector vanishes: Λ_n → 0 (Wave 35A)
      Tendsto lateLoss atTop (nhds 0),
      -- (4) Stopping-time-free conserved-current operator is injective: ker J = {0} (Wave 35B)
      (∀ j : ℕ → ℝ, Summable (fun n => |j n|) → j 0 = 0 → j 1 = 0 →
        (∀ m ≥ 1, j m = j (2 * m) + if m % 3 = 2 then j ((2 * m - 1) / 3) else 0) →
        ∀ m ≥ 1, j m = 0)
    ] := by
  have h12 : (∀ x : ℕ, 0 < x → (∃ k : ℕ, 0 < k ∧ Collatz.iter k x = x) → x = 1 ∨ x = 2 ∨ x = 4) ↔
      Tendsto cycleEnergy atTop (nhds 0) :=
    cycle_projection_vanishes_iff_no_nontrivial_cycles.2.1.symm
  have h23 : Tendsto cycleEnergy atTop (nhds 0) ↔ Tendsto lateLoss atTop (nhds 0) :=
    cycle_projection_vanishes_iff_no_nontrivial_cycles.1.trans
      no_nontrivial_cycles_iff_lateLoss_vanishes
  have h14 := conserved_current_injective_iff_no_nontrivial_cycles.symm
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 1 ↔ 4 := h14
  tfae_finish

/-- **Pillar 1.4 — Decoupled Conjecture Bridge:**
`Collatz.Conjecture` splits cleanly into the No-Divergence half and the No-Nontrivial-Cycles
half, and simultaneously matches every global reformulation in the Rosetta Stone. -/
theorem collatz_rosetta_stone_decoupled_bridge :
    (Collatz.Conjecture ↔
      (∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n))) ∧
      (∀ x : ℕ, 0 < x → (∃ k : ℕ, 0 < k ∧ Collatz.iter k x = x) → x = 1 ∨ x = 2 ∨ x = 4)) ∧
    (Collatz.Conjecture ↔ Tendsto gammaDefect atTop (nhds 0) ∧ Tendsto lateLoss atTop (nhds 0)) ∧
    (Collatz.Conjecture ↔ Tendsto movingSpike atTop (nhds 0) ∧ Tendsto lateLoss atTop (nhds 0)) := by
  refine ⟨conjecture_iff_bounded_and_no_nontrivial_cycles, ?_, ?_⟩
  · rw [conjecture_iff_bounded_and_no_nontrivial_cycles]
    exact and_congr gammaDefect_vanishes_iff_all_orbits_bounded.symm
      (cycle_projection_vanishes_iff_no_nontrivial_cycles.2.1.symm.trans
        (cycle_projection_vanishes_iff_no_nontrivial_cycles.1.trans
          no_nontrivial_cycles_iff_lateLoss_vanishes))
  · rw [conjecture_iff_bounded_and_no_nontrivial_cycles]
    exact and_congr moving_spike_vanishes_iff_all_orbits_bounded.symm
      (cycle_projection_vanishes_iff_no_nontrivial_cycles.2.1.symm.trans
        (cycle_projection_vanishes_iff_no_nontrivial_cycles.1.trans
          no_nontrivial_cycles_iff_lateLoss_vanishes))

end Pillar1RosettaStone

/-! ## Pillar 2 — Test 19: 100% Unconditional Quintic (`5x + 1`) Syracuse Entropy Floor -/

section Pillar2QuinticEntropyFloor

/-- Natural projection `ZMod (5 ^ (n + 1)) → ZMod (5 ^ n)`. -/
def quinticProj (n : ℕ) : ZMod (5 ^ (n + 1)) →+* ZMod (5 ^ n) :=
  ZMod.castHom (pow_dvd_pow 5 (Nat.le_succ n)) (ZMod (5 ^ n))

/-- One-step affine quintic Syracuse forward map on `ZMod (5 ^ n)` with 2-adic wait `k + 1`
(`a = k + 1 ≥ 1`): `x ↦ 2^{-(k+1)} (5 x + 1) mod 5^{n+1}`. -/
noncomputable def quinticStep (n k : ℕ) (x : ZMod (5 ^ n)) : ZMod (5 ^ (n + 1)) :=
  ((2 : ZMod (5 ^ (n + 1)))⁻¹) ^ (k + 1) * (5 * (x.val : ZMod (5 ^ (n + 1))) + 1)

private lemma coprime_two_five_pow (n : ℕ) : Nat.Coprime 2 (5 ^ n) :=
  (by decide : Nat.Coprime 2 5).pow_right n

private lemma two_mul_inv_zmod_five_pow (n : ℕ) :
    (2 : ZMod (5 ^ n)) * (2 : ZMod (5 ^ n))⁻¹ = 1 :=
  ZMod.mul_inv_of_unit 2 ((ZMod.isUnit_iff_coprime 2 (5 ^ n)).2 (coprime_two_five_pow n))

private lemma two_pow_mul_inv_pow (n m : ℕ) :
    (2 : ZMod (5 ^ n)) ^ m * ((2 : ZMod (5 ^ n))⁻¹) ^ m = 1 := by
  rw [← mul_pow, two_mul_inv_zmod_five_pow, one_pow]

private lemma inv_pow_mul_two_pow (n m : ℕ) :
    ((2 : ZMod (5 ^ n))⁻¹) ^ m * (2 : ZMod (5 ^ n)) ^ m = 1 := by
  rw [mul_comm, two_pow_mul_inv_pow]

private lemma quinticProj_inv_two (n : ℕ) :
    quinticProj n (2 : ZMod (5 ^ (n + 1)))⁻¹ = (2 : ZMod (5 ^ n))⁻¹ := by
  have h1 : (2 : ZMod (5 ^ n)) * quinticProj n (2 : ZMod (5 ^ (n + 1)))⁻¹ = 1 := by
    have h := congrArg (quinticProj n) (two_mul_inv_zmod_five_pow (n + 1))
    simpa [map_mul, map_ofNat, map_one] using h
  calc quinticProj n (2 : ZMod (5 ^ (n + 1)))⁻¹
      = 1 * quinticProj n (2 : ZMod (5 ^ (n + 1)))⁻¹ := (one_mul _).symm
    _ = ((2 : ZMod (5 ^ n))⁻¹ * (2 : ZMod (5 ^ n))) * quinticProj n (2 : ZMod (5 ^ (n + 1)))⁻¹ := by
        rw [mul_comm (2 : ZMod (5 ^ n))⁻¹, two_mul_inv_zmod_five_pow]
    _ = (2 : ZMod (5 ^ n))⁻¹ * ((2 : ZMod (5 ^ n)) * quinticProj n (2 : ZMod (5 ^ (n + 1)))⁻¹) := by
        ring
    _ = (2 : ZMod (5 ^ n))⁻¹ := by rw [h1, mul_one]

private lemma quinticProj_quinticStep (n k : ℕ) (x : ZMod (5 ^ (n + 1))) :
    quinticProj (n + 1) (quinticStep (n + 1) k x) = quinticStep n k (quinticProj n x) := by
  unfold quinticStep
  simp only [map_mul, map_pow, map_add, map_ofNat, map_one, map_natCast, quinticProj_inv_two]
  congr 2
  have hmod : (quinticProj n x).val = x.val % (5 ^ n) := by
    have hcast : quinticProj n x = ((x.val : ℕ) : ZMod (5 ^ n)) := by
      unfold quinticProj
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    rw [hcast, ZMod.val_natCast]
  have h5dvd : 5 * (x.val % 5 ^ n) ≡ 5 * x.val [MOD 5 ^ (n + 1)] := by
    have h1 : x.val % 5 ^ n ≡ x.val [MOD 5 ^ n] := Nat.mod_modEq x.val (5 ^ n)
    have h2 : 5 * (x.val % 5 ^ n) ≡ 5 * x.val [MOD 5 * 5 ^ n] := Nat.ModEq.mul_left' 5 h1
    simpa [pow_succ'] using h2
  rw [hmod]
  have hzeq : ((5 * (x.val % 5 ^ n) : ℕ) : ZMod (5 ^ (n + 1))) =
      ((5 * x.val : ℕ) : ZMod (5 ^ (n + 1))) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).2 h5dvd
  push_cast at hzeq
  exact hzeq.symm

private lemma quinticStep_injective_x (n k : ℕ) : Function.Injective (quinticStep n k) := by
  intro x₁ x₂ h
  have hmul := congrArg (fun z : ZMod (5 ^ (n + 1)) => (2 : ZMod (5 ^ (n + 1))) ^ (k + 1) * z) h
  dsimp only [quinticStep] at hmul
  rw [← mul_assoc, two_pow_mul_inv_pow, one_mul, ← mul_assoc, two_pow_mul_inv_pow, one_mul] at hmul
  have h5 : (5 : ZMod (5 ^ (n + 1))) * (x₁.val : ZMod (5 ^ (n + 1))) =
      (5 : ZMod (5 ^ (n + 1))) * (x₂.val : ZMod (5 ^ (n + 1))) := add_right_cancel hmul
  have hcast : ((5 * x₁.val : ℕ) : ZMod (5 ^ (n + 1))) = ((5 * x₂.val : ℕ) : ZMod (5 ^ (n + 1))) := by
    simpa [Nat.cast_mul] using h5
  have hmod : 5 * x₁.val ≡ 5 * x₂.val [MOD 5 ^ (n + 1)] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).1 hcast
  have hmod' : x₁.val ≡ x₂.val [MOD 5 ^ n] := by
    rw [pow_succ'] at hmod
    exact Nat.ModEq.mul_left_cancel' (by norm_num : (5 : ℕ) ≠ 0) hmod
  have hlt1 : x₁.val < 5 ^ n := x₁.val_lt
  have hlt2 : x₂.val < 5 ^ n := x₂.val_lt
  have hval : x₁.val = x₂.val := by
    have := hmod'
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at this
    exact this
  exact ZMod.val_injective (5 ^ n) hval

private lemma quinticStep_exists_preimage_iff (n k : ℕ) (w : ZMod (5 ^ (n + 2))) :
    (∃ x : ZMod (5 ^ (n + 1)), quinticStep (n + 1) k x = w) ↔
    (∃ u : ZMod (5 ^ n), quinticStep n k u = quinticProj (n + 1) w) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨quinticProj n x, by rw [← quinticProj_quinticStep, hx]⟩
  · rintro ⟨u, hu⟩
    -- `2^(k+1) * w ≡ 1 (mod 5)` because `2^(k+1) * quinticProj w = 5 * u + 1`
    have hmul : (2 : ZMod (5 ^ (n + 1))) ^ (k + 1) * quinticProj (n + 1) w =
        5 * (u.val : ZMod (5 ^ (n + 1))) + 1 := by
      rw [← hu]; unfold quinticStep
      rw [← mul_assoc, two_pow_mul_inv_pow, one_mul]
    set z : ZMod (5 ^ (n + 2)) := (2 : ZMod (5 ^ (n + 2))) ^ (k + 1) * w - 1
    have hproj_z : quinticProj (n + 1) z = 5 * (u.val : ZMod (5 ^ (n + 1))) := by
      dsimp only [z]
      simp only [map_sub, map_mul, map_pow, map_ofNat, map_one, hmul, add_sub_cancel_right]
    have h5dvd_z : 5 ∣ z.val := by
      have hcast : ((z.val : ℕ) : ZMod (5 ^ (n + 1))) = ((5 * u.val : ℕ) : ZMod (5 ^ (n + 1))) := by
        have h1 : quinticProj (n + 1) z = ((z.val : ℕ) : ZMod (5 ^ (n + 1))) := by
          unfold quinticProj; rw [ZMod.castHom_apply, ZMod.cast_eq_val]
        rw [← h1, hproj_z]; push_cast; rfl
      have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).1 hcast
      have h5 : 5 ∣ 5 ^ (n + 1) := dvd_pow_self 5 (Nat.succ_ne_zero n)
      have hmod5 : z.val ≡ 5 * u.val [MOD 5] := hmod.of_dvd h5
      rw [Nat.ModEq] at hmod5
      omega
    refine ⟨((z.val / 5 : ℕ) : ZMod (5 ^ (n + 1))), ?_⟩
    have hlt : z.val / 5 < 5 ^ (n + 1) := by
      have hzlt : z.val < 5 * 5 ^ (n + 1) := by
        have h := z.val_lt
        simpa [pow_succ'] using h
      omega
    have hval_eq : (((z.val / 5 : ℕ) : ZMod (5 ^ (n + 1)))).val = z.val / 5 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    unfold quinticStep
    rw [hval_eq]
    have h5mul : (5 : ZMod (5 ^ (n + 2))) * ((z.val / 5 : ℕ) : ZMod (5 ^ (n + 2))) = z := by
      have hnat : 5 * (z.val / 5) = z.val := Nat.mul_div_cancel' h5dvd_z
      calc (5 : ZMod (5 ^ (n + 2))) * ((z.val / 5 : ℕ) : ZMod (5 ^ (n + 2)))
          = ((5 * (z.val / 5) : ℕ) : ZMod (5 ^ (n + 2))) := by push_cast; rfl
        _ = (z.val : ZMod (5 ^ (n + 2))) := by rw [hnat]
        _ = z := ZMod.natCast_zmod_val z
    rw [h5mul]
    dsimp only [z]
    rw [sub_add_cancel, ← mul_assoc, inv_pow_mul_two_pow, one_mul]

/-- Geometric wait probability `2^{-(k+1)}` for `k : ℕ`. -/
noncomputable def geomWeight (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 1)

private lemma geomWeight_nonneg (k : ℕ) : 0 ≤ geomWeight k := by
  unfold geomWeight; positivity

private lemma geomWeight_pos (k : ℕ) : 0 < geomWeight k := by
  unfold geomWeight; positivity

private lemma hasSum_geomWeight : HasSum geomWeight 1 := by
  have h := hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  have hmul := h.mul_left (1 / 2 : ℝ)
  have h1 : (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 := by norm_num
  rw [h1] at hmul
  refine hmul.congr_fun fun k => ?_
  unfold geomWeight
  rw [pow_succ']

private lemma summable_geomWeight : Summable geomWeight := hasSum_geomWeight.summable

private lemma tsum_geomWeight : ∑' k : ℕ, geomWeight k = 1 := hasSum_geomWeight.tsum_eq

private lemma hasSum_geomWeight_mul_succ :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * geomWeight k) 2 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => mul_nonneg (Nat.cast_nonneg _) (geomWeight_nonneg k))]
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * geomWeight k =
      2 - ((N : ℝ) + 2) * (1 / 2 : ℝ) ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      unfold geomWeight
      push_cast
      rw [pow_succ]
      ring
  simp_rw [hpart]
  have hzero : Tendsto (fun N : ℕ => ((N : ℝ) + 2) * (1 / 2 : ℝ) ^ N) atTop (nhds 0) := by
    have hbound : ∀ N : ℕ, ((N : ℝ) + 2) * (1 / 2 : ℝ) ^ N ≤ 4 * (3 / 4 : ℝ) ^ N := by
      intro N
      have hpow : ((N : ℝ) + 2) ≤ 4 * (3 / 2 : ℝ) ^ N := by
        induction N with
        | zero => norm_num
        | succ n ih =>
          have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          push_cast
          rw [pow_succ]
          nlinarith
      calc ((N : ℝ) + 2) * (1 / 2 : ℝ) ^ N
          ≤ (4 * (3 / 2 : ℝ) ^ N) * (1 / 2 : ℝ) ^ N :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = 4 * ((3 / 2 : ℝ) * (1 / 2 : ℝ)) ^ N := by rw [mul_assoc, ← mul_pow]
        _ = 4 * (3 / 4 : ℝ) ^ N := by norm_num
    refine squeeze_zero (fun N => by positivity) hbound ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)).const_mul (4 : ℝ)
  simpa using tendsto_const_nhds.sub hzero

/-- Exact quintic Syracuse transfer pushforward operator `P_{n+1}` on functions `ZMod (5^n) → ℝ`. -/
noncomputable def quinticPush (n : ℕ) (f : ZMod (5 ^ n) → ℝ) (y : ZMod (5 ^ (n + 1))) : ℝ :=
  ∑ x : ZMod (5 ^ n), ∑' k : ℕ, if quinticStep n k x = y then geomWeight k * f x else 0

/-- Exact finite quintic (`5x + 1`) Syracuse offset distribution `μ_n^(5)` on `ZMod (5 ^ n)`. -/
noncomputable def quinticPMF : (n : ℕ) → ZMod (5 ^ n) → ℝ
  | 0, _ => 1
  | n + 1, y => quinticPush n (quinticPMF n) y

/-- Haar-normalized quintic Syracuse density `ρ_n^(5)(y) = 5^n μ_n^(5)(y)` on `ZMod (5 ^ n)`. -/
noncomputable def quinticDensity (n : ℕ) (y : ZMod (5 ^ n)) : ℝ :=
  (5 : ℝ) ^ n * quinticPMF n y

/-- Discrete Shannon entropy `H_n = - ∑_{y ∈ ZMod (5^n)} μ_n^(5)(y) log μ_n^(5)(y)`. -/
noncomputable def quinticEntropy (n : ℕ) : ℝ :=
  - ∑ y : ZMod (5 ^ n), quinticPMF n y * Real.log (quinticPMF n y)

/-- Fine-scale total variation distance `τ_n^(5) = ⟨|ρ_{n+1}^(5) - ρ_n^(5)|⟩` on `ZMod (5^{n+1})`. -/
noncomputable def quinticFineScaleTV (n : ℕ) : ℝ :=
  (1 / (5 : ℝ) ^ (n + 1)) *
    ∑ y : ZMod (5 ^ (n + 1)), |quinticDensity (n + 1) y - quinticDensity n (quinticProj n y)|

private lemma summable_quinticPush_term (n : ℕ) (f : ZMod (5 ^ n) → ℝ) (x : ZMod (5 ^ n))
    (y : ZMod (5 ^ (n + 1))) :
    Summable (fun k : ℕ => if quinticStep n k x = y then geomWeight k * f x else 0) := by
  refine Summable.of_norm_bounded (g := fun k => geomWeight k * |f x|)
    (summable_geomWeight.mul_right |f x|) (fun k => ?_)
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (geomWeight_nonneg k)]
  · rw [norm_zero]; exact mul_nonneg (geomWeight_nonneg k) (abs_nonneg _)

private lemma quinticPush_linear_sub (n : ℕ) (f g : ZMod (5 ^ n) → ℝ) (y : ZMod (5 ^ (n + 1))) :
    quinticPush n (fun x => f x - g x) y = quinticPush n f y - quinticPush n g y := by
  unfold quinticPush
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← (summable_quinticPush_term n f x y).tsum_sub (summable_quinticPush_term n g x y)]
  refine tsum_congr fun k => ?_
  split_ifs <;> ring

private lemma quinticPush_sum_eq (n : ℕ) (f : ZMod (5 ^ n) → ℝ) :
    ∑ y : ZMod (5 ^ (n + 1)), quinticPush n f y = ∑ x : ZMod (5 ^ n), f x := by
  unfold quinticPush
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Summable.tsum_finsetSum (fun y _ => summable_quinticPush_term n f x y)]
  have hinner : ∀ k : ℕ,
      (∑ y : ZMod (5 ^ (n + 1)), if quinticStep n k x = y then geomWeight k * f x else 0) =
        geomWeight k * f x := fun k => by simp
  simp_rw [hinner]
  rw [tsum_mul_right, tsum_geomWeight, one_mul]

private lemma quinticPush_abs_sum_le (n : ℕ) (f : ZMod (5 ^ n) → ℝ) :
    ∑ y : ZMod (5 ^ (n + 1)), |quinticPush n f y| ≤ ∑ x : ZMod (5 ^ n), |f x| := by
  calc ∑ y : ZMod (5 ^ (n + 1)), |quinticPush n f y|
      ≤ ∑ y : ZMod (5 ^ (n + 1)), quinticPush n (fun x => |f x|) y := by
        refine Finset.sum_le_sum fun y _ => ?_
        unfold quinticPush
        calc |∑ x : ZMod (5 ^ n), ∑' k : ℕ, if quinticStep n k x = y then geomWeight k * f x else 0|
            ≤ ∑ x : ZMod (5 ^ n), |∑' k : ℕ, if quinticStep n k x = y then geomWeight k * f x else 0| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x : ZMod (5 ^ n), ∑' k : ℕ, |if quinticStep n k x = y then geomWeight k * f x else 0| := by
              refine Finset.sum_le_sum fun x _ => ?_
              have habs : Summable (fun k : ℕ =>
                  ‖if quinticStep n k x = y then geomWeight k * f x else 0‖) :=
                (summable_quinticPush_term n f x y).norm
              simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm habs
          _ = ∑ x : ZMod (5 ^ n), ∑' k : ℕ, if quinticStep n k x = y then geomWeight k * |f x| else 0 := by
              refine Finset.sum_congr rfl fun x _ => tsum_congr fun k => ?_
              split_ifs
              · rw [abs_mul, abs_of_nonneg (geomWeight_nonneg k)]
              · simp
    _ = ∑ x : ZMod (5 ^ n), |f x| := quinticPush_sum_eq n (fun x => |f x|)

/-- **Pillar 2.1:** `quinticPMF n` is a genuine probability mass function on `ZMod (5 ^ n)`. -/
theorem quinticPMF_nonneg_and_sum_one (n : ℕ) :
    (∀ y : ZMod (5 ^ n), 0 ≤ quinticPMF n y) ∧ ∑ y : ZMod (5 ^ n), quinticPMF n y = 1 := by
  induction n with
  | zero =>
    constructor
    · intro _; simp [quinticPMF]
    · simp [quinticPMF]
  | succ n ih =>
    constructor
    · intro y
      unfold quinticPMF quinticPush
      refine Finset.sum_nonneg fun x _ => tsum_nonneg fun k => ?_
      split_ifs
      · exact mul_nonneg (geomWeight_nonneg k) (ih.1 x)
      · exact le_rfl
    · change ∑ y : ZMod (5 ^ (n + 1)), quinticPush n (quinticPMF n) y = 1
      rw [quinticPush_sum_eq, ih.2]

private lemma quinticPMF_nonneg (n : ℕ) (y : ZMod (5 ^ n)) : 0 ≤ quinticPMF n y :=
  (quinticPMF_nonneg_and_sum_one n).1 y

private lemma quinticPMF_le_one (n : ℕ) (y : ZMod (5 ^ n)) : quinticPMF n y ≤ 1 := by
  have hsum := (quinticPMF_nonneg_and_sum_one n).2
  have hle : quinticPMF n y ≤ ∑ z : ZMod (5 ^ n), quinticPMF n z :=
    Finset.single_le_sum (fun z _ => quinticPMF_nonneg n z) (Finset.mem_univ y)
  linarith

private lemma zmod_five_pow_zero_eq (x : ZMod (5 ^ 0)) : x = 0 := by
  have : Subsingleton (ZMod (5 ^ 0)) := by change Subsingleton (ZMod 1); infer_instance
  exact Subsingleton.elim x 0

/-- **Pillar 2.2:** Exact projective marginal consistency of `quinticPMF`:
the projection `ZMod (5^{n+1}) → ZMod (5^n)` pushes `μ_{n+1}^(5)` exactly onto `μ_n^(5)`. -/
theorem quinticPMF_marginal :
    ∀ (n : ℕ) (z : ZMod (5 ^ n)),
      ∑ y ∈ Finset.univ.filter (fun y : ZMod (5 ^ (n + 1)) => quinticProj n y = z),
        quinticPMF (n + 1) y = quinticPMF n z
  | 0, z => by
    have hz : z = 0 := zmod_five_pow_zero_eq z
    subst hz
    have hfilt : Finset.univ.filter (fun y : ZMod (5 ^ 1) => quinticProj 0 y = 0) = Finset.univ := by
      ext y; simp [zmod_five_pow_zero_eq]
    rw [hfilt, (quinticPMF_nonneg_and_sum_one 1).2]
    rfl
  | n + 1, z => by
    change ∑ y ∈ Finset.univ.filter (fun y : ZMod (5 ^ (n + 2)) => quinticProj (n + 1) y = z),
      quinticPush (n + 1) (quinticPMF (n + 1)) y = quinticPush n (quinticPMF n) z
    unfold quinticPush
    rw [Finset.sum_comm]
    have hstep : ∀ x : ZMod (5 ^ (n + 1)),
        (∑ y ∈ Finset.univ.filter (fun y : ZMod (5 ^ (n + 2)) => quinticProj (n + 1) y = z),
          ∑' k : ℕ, if quinticStep (n + 1) k x = y then geomWeight k * quinticPMF (n + 1) x else 0) =
        ∑' k : ℕ, if quinticStep n k (quinticProj n x) = z then
          geomWeight k * quinticPMF (n + 1) x else 0 := by
      intro x
      rw [← Summable.tsum_finsetSum (fun y _ => summable_quinticPush_term (n + 1) (quinticPMF (n + 1)) x y)]
      refine tsum_congr fun k => ?_
      rw [Finset.sum_ite_eq]
      simp [quinticProj_quinticStep]
    simp_rw [hstep]
    -- Group `x : ZMod (5^(n+1))` by `u = quinticProj n x : ZMod (5^n)`
    rw [← Finset.sum_fiberwise_of_maps_to (g := quinticProj n)
      (t := (Finset.univ : Finset (ZMod (5 ^ n)))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hpull : ∀ x ∈ Finset.univ.filter (fun x : ZMod (5 ^ (n + 1)) => quinticProj n x = u),
        (∑' k : ℕ, if quinticStep n k (quinticProj n x) = z then
          geomWeight k * quinticPMF (n + 1) x else 0) =
        (∑' k : ℕ, if quinticStep n k u = z then geomWeight k else 0) * quinticPMF (n + 1) x := by
      intro x hx
      have hxu : quinticProj n x = u := (Finset.mem_filter.1 hx).2
      rw [hxu, ← tsum_mul_right]
      refine tsum_congr fun k => by split_ifs <;> ring
    rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum, quinticPMF_marginal n u, ← tsum_mul_right]
    refine tsum_congr fun k => by split_ifs <;> ring

private lemma quinticPush_lifted_eq (n : ℕ) (w : ZMod (5 ^ (n + 2))) :
    quinticPush (n + 1) (fun x => (1 / 5 : ℝ) * quinticPMF n (quinticProj n x)) w =
      (1 / 5 : ℝ) * quinticPMF (n + 1) (quinticProj (n + 1) w) := by
  unfold quinticPush
  change (∑ x : ZMod (5 ^ (n + 1)), ∑' k : ℕ,
      if quinticStep (n + 1) k x = w then geomWeight k * ((1 / 5 : ℝ) * quinticPMF n (quinticProj n x)) else 0) =
    (1 / 5 : ℝ) * ∑ u : ZMod (5 ^ n), ∑' k : ℕ,
      if quinticStep n k u = quinticProj (n + 1) w then geomWeight k * quinticPMF n u else 0
  rw [Finset.mul_sum]
  rw [← Summable.tsum_finsetSum (fun x _ => summable_quinticPush_term (n + 1)
    (fun x => (1 / 5 : ℝ) * quinticPMF n (quinticProj n x)) x w)]
  have hrhs : (∑ u : ZMod (5 ^ n), (1 / 5 : ℝ) * ∑' k : ℕ,
      if quinticStep n k u = quinticProj (n + 1) w then geomWeight k * quinticPMF n u else 0) =
      ∑' k : ℕ, ∑ u : ZMod (5 ^ n),
        if quinticStep n k u = quinticProj (n + 1) w then
          (1 / 5 : ℝ) * (geomWeight k * quinticPMF n u) else 0 := by
    have hs : ∀ u : ZMod (5 ^ n), Summable (fun k : ℕ =>
        if quinticStep n k u = quinticProj (n + 1) w then
          (1 / 5 : ℝ) * (geomWeight k * quinticPMF n u) else 0) := by
      intro u
      refine ((summable_quinticPush_term n (quinticPMF n) u (quinticProj (n + 1) w)).mul_left (1 / 5 : ℝ)).congr fun k => ?_
      split_ifs <;> ring
    have hrhs1 : (∑ u : ZMod (5 ^ n), (1 / 5 : ℝ) * ∑' k : ℕ,
        if quinticStep n k u = quinticProj (n + 1) w then geomWeight k * quinticPMF n u else 0) =
        ∑ u : ZMod (5 ^ n), ∑' k : ℕ,
          if quinticStep n k u = quinticProj (n + 1) w then
            (1 / 5 : ℝ) * (geomWeight k * quinticPMF n u) else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun k => by split_ifs <;> ring
    rw [hrhs1, ← Summable.tsum_finsetSum (fun u _ => hs u)]
  rw [hrhs]
  refine tsum_congr fun k => ?_
  by_cases hex : ∃ x : ZMod (5 ^ (n + 1)), quinticStep (n + 1) k x = w
  · rcases hex with ⟨x₀, hx₀⟩
    have hu₀ : quinticStep n k (quinticProj n x₀) = quinticProj (n + 1) w := by
      rw [← quinticProj_quinticStep, hx₀]
    rw [Finset.sum_eq_single x₀, Finset.sum_eq_single (quinticProj n x₀)]
    · simp [hx₀, hu₀]; ring
    · intro u _ hne
      simp [show ¬ quinticStep n k u = quinticProj (n + 1) w from
        fun hu => hne (quinticStep_injective_x n k (hu.trans hu₀.symm))]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hne
      simp [show ¬ quinticStep (n + 1) k x = w from
        fun hx => hne (quinticStep_injective_x (n + 1) k (hx.trans hx₀.symm))]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hnou : ¬ ∃ u : ZMod (5 ^ n), quinticStep n k u = quinticProj (n + 1) w := by
      rwa [← quinticStep_exists_preimage_iff]
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro u _; simp [show ¬ quinticStep n k u = quinticProj (n + 1) w from fun hu => hnou ⟨u, hu⟩]
    · intro x _; simp [show ¬ quinticStep (n + 1) k x = w from fun hx => hex ⟨x, hx⟩]

private lemma quinticFineScaleTV_eq_pmf (n : ℕ) :
    quinticFineScaleTV n =
      ∑ y : ZMod (5 ^ (n + 1)), |quinticPMF (n + 1) y - (1 / 5 : ℝ) * quinticPMF n (quinticProj n y)| := by
  unfold quinticFineScaleTV quinticDensity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h5pos : (0 : ℝ) < (5 : ℝ) ^ (n + 1) := by positivity
  rw [← abs_of_pos (show 0 < 1 / (5 : ℝ) ^ (n + 1) by positivity), ← abs_mul]
  congr 1
  rw [pow_succ]
  field_simp [h5pos.ne']

/-- **Pillar 2.3 — Exact Level-1 Quintic Syracuse Density:**
`ρ_1^(5)` on `(0, 1, 2, 3, 4) ∈ ZMod 5` equals `(0, 1/3, 2/3, 8/3, 4/3)`. -/
theorem quinticDensity_one_values :
    quinticDensity 1 0 = 0 ∧
    quinticDensity 1 1 = 1 / 3 ∧
    quinticDensity 1 2 = 2 / 3 ∧
    quinticDensity 1 3 = 8 / 3 ∧
    quinticDensity 1 4 = 4 / 3 := by
  have hinv2 : (2 : ZMod 5)⁻¹ = 3 := by
    have h23 : (2 : ZMod 5) * 3 = 1 := by decide
    calc (2 : ZMod 5)⁻¹ = (2 : ZMod 5)⁻¹ * 1 := (mul_one _).symm
      _ = (2 : ZMod 5)⁻¹ * ((2 : ZMod 5) * 3) := by rw [h23]
      _ = ((2 : ZMod 5)⁻¹ * 2) * 3 := by ring
      _ = 1 * 3 := by rw [mul_comm (2 : ZMod 5)⁻¹, two_mul_inv_zmod_five_pow 1]
      _ = 3 := one_mul 3
  have hstep0 : ∀ k : ℕ, quinticStep 0 k 0 = (3 : ZMod 5) ^ (k + 1) := by
    intro k; unfold quinticStep; simp [hinv2]
  have hpmf : ∀ y : ZMod 5,
      quinticPMF 1 y = ∑' k : ℕ, if (3 : ZMod 5) ^ (k + 1) = y then geomWeight k else 0 := by
    intro y
    change quinticPush 0 (quinticPMF 0) y = _
    unfold quinticPush
    have huniv : (Finset.univ : Finset (ZMod (5 ^ 0))) = {0} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ 0, fun x _ => zmod_five_pow_zero_eq x⟩
    rw [huniv, Finset.sum_singleton]
    refine tsum_congr fun k => ?_
    simp [quinticPMF, hstep0]
  have hpow4 : ∀ k : ℕ, (3 : ZMod 5) ^ (k + 1) = (3 : ZMod 5) ^ ((k % 4) + 1) := by
    intro k
    have h4 : (3 : ZMod 5) ^ 4 = 1 := by decide
    have hdiv : k + 1 = 4 * (k / 4) + (k % 4 + 1) := by omega
    rw [hdiv, pow_add, pow_mul, h4, one_pow, one_mul]
  have hgeom4 : ∀ r : ℕ, r < 4 →
      HasSum (fun m : ℕ => geomWeight (4 * m + r)) ((1 / 2 : ℝ) ^ (r + 1) * (16 / 15 : ℝ)) := by
    intro r _
    have h := hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 16 by norm_num) (show (1 / 16 : ℝ) < 1 by norm_num)
    have hmul := h.mul_left ((1 / 2 : ℝ) ^ (r + 1))
    have h16 : (1 - (1 / 16 : ℝ))⁻¹ = 16 / 15 := by norm_num
    rw [h16] at hmul
    refine hmul.congr_fun fun m => ?_
    unfold geomWeight
    have hexp : 4 * m + r + 1 = (r + 1) + 4 * m := by omega
    rw [hexp, pow_add, pow_mul]
    norm_num
  have hclass : ∀ (y : ZMod 5) (r : ℕ) (hr : r < 4),
      (∀ k : ℕ, (3 : ZMod 5) ^ (k + 1) = y ↔ k % 4 = r) →
      quinticPMF 1 y = (1 / 2 : ℝ) ^ (r + 1) * (16 / 15 : ℝ) := by
    intro y r hr hiff
    rw [hpmf]
    have hsum_eq : HasSum (fun k : ℕ => if (3 : ZMod 5) ^ (k + 1) = y then geomWeight k else 0)
        ((1 / 2 : ℝ) ^ (r + 1) * (16 / 15 : ℝ)) := by
      have hinj : Function.Injective (fun m : ℕ => 4 * m + r) := fun a b h => by dsimp at h; omega
      have hcomp : (fun m : ℕ => if (3 : ZMod 5) ^ ((4 * m + r) + 1) = y then geomWeight (4 * m + r) else 0) =
          fun m : ℕ => geomWeight (4 * m + r) := by
        funext m
        simp [show (3 : ZMod 5) ^ (4 * m + r + 1) = y by rw [hiff]; omega]
      refine (hinj.hasSum_iff (f := fun k : ℕ => if (3 : ZMod 5) ^ (k + 1) = y then geomWeight k else 0) ?_).1 ?_
      · intro k hne
        have hmod : k % 4 ≠ r := fun hm => hne ⟨k / 4, by dsimp; omega⟩
        simp [show ¬ (3 : ZMod 5) ^ (k + 1) = y by rw [hiff]; exact hmod]
      · simpa only [Function.comp_def, hcomp] using hgeom4 r hr
    exact hsum_eq.tsum_eq
  have h0 : quinticPMF 1 0 = 0 := by
    rw [hpmf]
    have hzero : ∀ k : ℕ, (if (3 : ZMod 5) ^ (k + 1) = 0 then geomWeight k else 0) = 0 := by
      intro k
      have hne : (3 : ZMod 5) ^ (k + 1) ≠ 0 := by
        rw [hpow4]
        have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num)
        interval_cases (k % 4) <;> decide
      simp [hne]
    simp_rw [hzero]
    exact tsum_zero
  have h3 : quinticPMF 1 3 = (1 / 2 : ℝ) ^ 1 * (16 / 15 : ℝ) := by
    refine hclass 3 0 (by norm_num) fun k => ?_
    rw [hpow4]; have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num); interval_cases (k % 4) <;> decide
  have h4 : quinticPMF 1 4 = (1 / 2 : ℝ) ^ 2 * (16 / 15 : ℝ) := by
    refine hclass 4 1 (by norm_num) fun k => ?_
    rw [hpow4]; have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num); interval_cases (k % 4) <;> decide
  have h2 : quinticPMF 1 2 = (1 / 2 : ℝ) ^ 3 * (16 / 15 : ℝ) := by
    refine hclass 2 2 (by norm_num) fun k => ?_
    rw [hpow4]; have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num); interval_cases (k % 4) <;> decide
  have h1 : quinticPMF 1 1 = (1 / 2 : ℝ) ^ 4 * (16 / 15 : ℝ) := by
    refine hclass 1 3 (by norm_num) fun k => ?_
    rw [hpow4]; have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num); interval_cases (k % 4) <;> decide
  unfold quinticDensity
  rw [h0, h1, h2, h3, h4]
  norm_num

/-- **Pillar 2.4 — Unconditional Entropy Upper Bound (`H_n ≤ n log 4`):**
Every quintic Syracuse step injects at most one geometric wait of entropy `2 log 2 = log 4`. -/
theorem quintic_offset_entropy_le_n_log_four (n : ℕ) :
    quinticEntropy n ≤ (n : ℝ) * Real.log 4 := by
  induction n with
  | zero =>
    unfold quinticEntropy
    have huniv : (Finset.univ : Finset (ZMod (5 ^ 0))) = {0} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ 0, fun x _ => zmod_five_pow_zero_eq x⟩
    rw [huniv, Finset.sum_singleton]
    simp [quinticPMF]
  | succ n ih =>
    suffices hstep : quinticEntropy (n + 1) ≤ quinticEntropy n + Real.log 4 by
      push_cast; linarith
    -- For each `y`, `- μ_{n+1}(y) log μ_{n+1}(y) ≤ ∑_x ∑'_k (- w_{x,k,y} log w_{x,k,y})`
    have hterm_summable : ∀ (x : ZMod (5 ^ n)) (y : ZMod (5 ^ (n + 1))),
        Summable (fun k : ℕ =>
          if quinticStep n k x = y then
            -(geomWeight k * quinticPMF n x) * Real.log (geomWeight k * quinticPMF n x)
          else 0) := by
      intro x y
      have hdom : Summable (fun k : ℕ =>
          geomWeight k * quinticPMF n x * (((k + 1 : ℕ) : ℝ) * Real.log 2) +
          geomWeight k * (-quinticPMF n x * Real.log (quinticPMF n x))) := by
        have h1 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * geomWeight k * (quinticPMF n x * Real.log 2)) :=
          hasSum_geomWeight_mul_succ.summable.mul_right _
        have h2 : Summable (fun k : ℕ => geomWeight k * (-quinticPMF n x * Real.log (quinticPMF n x))) :=
          summable_geomWeight.mul_right _
        refine (h1.add h2).congr fun k => by ring
      refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hdom
      · split_ifs
        · have hw0 : 0 ≤ geomWeight k * quinticPMF n x :=
            mul_nonneg (geomWeight_nonneg k) (quinticPMF_nonneg n x)
          have hw1 : geomWeight k * quinticPMF n x ≤ 1 := by
            have hg1 : geomWeight k ≤ 1 := by unfold geomWeight; exact pow_le_one₀ (by norm_num) (by norm_num)
            exact (mul_le_of_le_one_left (quinticPMF_nonneg n x) hg1).trans (quinticPMF_le_one n x)
          have hlog : Real.log (geomWeight k * quinticPMF n x) ≤ 0 := Real.log_nonpos hw0 hw1
          nlinarith
        · exact le_rfl
      · have hdom_nn : 0 ≤ geomWeight k * quinticPMF n x * (((k + 1 : ℕ) : ℝ) * Real.log 2) +
            geomWeight k * (-quinticPMF n x * Real.log (quinticPMF n x)) := by
          have h1 : 0 ≤ geomWeight k * quinticPMF n x * (((k + 1 : ℕ) : ℝ) * Real.log 2) := by
            have := geomWeight_nonneg k; have := quinticPMF_nonneg n x
            have : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            positivity
          have h2 : 0 ≤ geomWeight k * (-quinticPMF n x * Real.log (quinticPMF n x)) := by
            have hlog := Real.log_nonpos (quinticPMF_nonneg n x) (quinticPMF_le_one n x)
            have hneg : 0 ≤ -quinticPMF n x * Real.log (quinticPMF n x) := by
              nlinarith [quinticPMF_nonneg n x, hlog]
            exact mul_nonneg (geomWeight_nonneg k) hneg
          linarith
        split_ifs
        · by_cases hx0 : quinticPMF n x = 0
          · simp [hx0]
          · have hxpos : 0 < quinticPMF n x := lt_of_le_of_ne (quinticPMF_nonneg n x) (Ne.symm hx0)
            rw [Real.log_mul (geomWeight_pos k).ne' hxpos.ne']
            have hlg : Real.log (geomWeight k) = -(((k + 1 : ℕ) : ℝ) * Real.log 2) := by
              unfold geomWeight
              rw [Real.log_pow, one_div, Real.log_inv]
              ring
            rw [hlg]
            linarith
        · exact hdom_nn
    have hpoint : ∀ y : ZMod (5 ^ (n + 1)),
        -quinticPMF (n + 1) y * Real.log (quinticPMF (n + 1) y) ≤
          ∑ x : ZMod (5 ^ n), ∑' k : ℕ,
            if quinticStep n k x = y then
              -(geomWeight k * quinticPMF n x) * Real.log (geomWeight k * quinticPMF n x)
            else 0 := by
      intro y
      by_cases hy0 : quinticPMF (n + 1) y = 0
      · rw [hy0, neg_zero, zero_mul]
        refine Finset.sum_nonneg fun x _ => tsum_nonneg fun k => ?_
        split_ifs
        · have hw0 := mul_nonneg (geomWeight_nonneg k) (quinticPMF_nonneg n x)
          have hg1 : geomWeight k ≤ 1 := by unfold geomWeight; exact pow_le_one₀ (by norm_num) (by norm_num)
          have hw1 : geomWeight k * quinticPMF n x ≤ 1 :=
            (mul_le_of_le_one_left (quinticPMF_nonneg n x) hg1).trans (quinticPMF_le_one n x)
          have hlog := Real.log_nonpos hw0 hw1
          nlinarith
        · exact le_rfl
      · have hypos : 0 < quinticPMF (n + 1) y := lt_of_le_of_ne (quinticPMF_nonneg (n + 1) y) (Ne.symm hy0)
        have hmul : -quinticPMF (n + 1) y * Real.log (quinticPMF (n + 1) y) =
            ∑ x : ZMod (5 ^ n), ∑' k : ℕ,
              if quinticStep n k x = y then
                -(geomWeight k * quinticPMF n x) * Real.log (quinticPMF (n + 1) y)
              else 0 := by
          calc -quinticPMF (n + 1) y * Real.log (quinticPMF (n + 1) y)
              = -(quinticPush n (quinticPMF n) y) * Real.log (quinticPMF (n + 1) y) := rfl
            _ = ∑ x : ZMod (5 ^ n),
                  -(∑' k : ℕ, if quinticStep n k x = y then geomWeight k * quinticPMF n x else 0) *
                    Real.log (quinticPMF (n + 1) y) := by
                  unfold quinticPush
                  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun x _ => by ring
            _ = ∑ x : ZMod (5 ^ n), ∑' k : ℕ,
                  if quinticStep n k x = y then
                    -(geomWeight k * quinticPMF n x) * Real.log (quinticPMF (n + 1) y)
                  else 0 := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [neg_mul, ← tsum_mul_right, ← tsum_neg]
                  refine tsum_congr fun k => by split_ifs <;> ring
        rw [hmul]
        refine Finset.sum_le_sum fun x _ => ?_
        have hs1 : Summable (fun k : ℕ =>
            if quinticStep n k x = y then
              -(geomWeight k * quinticPMF n x) * Real.log (quinticPMF (n + 1) y)
            else 0) := by
          refine ((summable_quinticPush_term n (quinticPMF n) x y).mul_right
            (-Real.log (quinticPMF (n + 1) y))).congr fun k => by split_ifs <;> ring
        refine Summable.tsum_le_tsum (fun k => ?_) hs1 (hterm_summable x y)
        split_ifs with hxy
        · by_cases hx0 : quinticPMF n x = 0
          · simp [hx0]
          · have hwpos : 0 < geomWeight k * quinticPMF n x :=
              mul_pos (geomWeight_pos k) (lt_of_le_of_ne (quinticPMF_nonneg n x) (Ne.symm hx0))
            have hwle : geomWeight k * quinticPMF n x ≤ quinticPMF (n + 1) y := by
              have h1 : geomWeight k * quinticPMF n x ≤
                  ∑' j : ℕ, if quinticStep n j x = y then geomWeight j * quinticPMF n x else 0 := by
                have hle := Summable.le_tsum (summable_quinticPush_term n (quinticPMF n) x y) k (fun j _ => by
                  split_ifs
                  · exact mul_nonneg (geomWeight_nonneg j) (quinticPMF_nonneg n x)
                  · exact le_rfl)
                simpa [hxy] using hle
              have h2 : (∑' j : ℕ, if quinticStep n j x = y then geomWeight j * quinticPMF n x else 0) ≤
                  ∑ x' : ZMod (5 ^ n), ∑' j : ℕ,
                    if quinticStep n j x' = y then geomWeight j * quinticPMF n x' else 0 :=
                Finset.single_le_sum
                  (f := fun x' : ZMod (5 ^ n) =>
                    ∑' j : ℕ, if quinticStep n j x' = y then geomWeight j * quinticPMF n x' else 0)
                  (fun x' _ => tsum_nonneg fun j => by
                    split_ifs
                    · exact mul_nonneg (geomWeight_nonneg j) (quinticPMF_nonneg n x')
                    · exact le_rfl)
                  (Finset.mem_univ x)
              exact h1.trans h2
            have hlog : Real.log (geomWeight k * quinticPMF n x) ≤ Real.log (quinticPMF (n + 1) y) :=
              Real.log_le_log hwpos hwle
            nlinarith
        · exact le_rfl
    unfold quinticEntropy
    rw [← Finset.sum_neg_distrib]
    have hsum1 : (∑ y : ZMod (5 ^ (n + 1)), -(quinticPMF (n + 1) y * Real.log (quinticPMF (n + 1) y))) ≤
        ∑ y : ZMod (5 ^ (n + 1)), ∑ x : ZMod (5 ^ n), ∑' k : ℕ,
          if quinticStep n k x = y then
            -(geomWeight k * quinticPMF n x) * Real.log (geomWeight k * quinticPMF n x)
          else 0 := by
      refine Finset.sum_le_sum fun y _ => ?_
      simpa [neg_mul] using hpoint y
    have hsum2 : (∑ y : ZMod (5 ^ (n + 1)), ∑ x : ZMod (5 ^ n), ∑' k : ℕ,
          if quinticStep n k x = y then
            -(geomWeight k * quinticPMF n x) * Real.log (geomWeight k * quinticPMF n x)
          else 0) =
        (- ∑ x : ZMod (5 ^ n), quinticPMF n x * Real.log (quinticPMF n x)) + Real.log 4 := by
      rw [Finset.sum_comm]
      have hinner : ∀ x : ZMod (5 ^ n),
          (∑ y : ZMod (5 ^ (n + 1)), ∑' k : ℕ,
            if quinticStep n k x = y then
              -(geomWeight k * quinticPMF n x) * Real.log (geomWeight k * quinticPMF n x)
            else 0) =
          quinticPMF n x * Real.log 4 - quinticPMF n x * Real.log (quinticPMF n x) := by
        intro x
        rw [← Summable.tsum_finsetSum (fun y _ => hterm_summable x y)]
        have hcol : ∀ k : ℕ,
            (∑ y : ZMod (5 ^ (n + 1)),
              if quinticStep n k x = y then
                -(geomWeight k * quinticPMF n x) * Real.log (geomWeight k * quinticPMF n x)
              else 0) =
            -(geomWeight k * quinticPMF n x) * Real.log (geomWeight k * quinticPMF n x) :=
          fun k => by simp
        simp_rw [hcol]
        by_cases hx0 : quinticPMF n x = 0
        · simp [hx0]
        · have hxpos : 0 < quinticPMF n x := lt_of_le_of_ne (quinticPMF_nonneg n x) (Ne.symm hx0)
          have hsplit : ∀ k : ℕ,
              -(geomWeight k * quinticPMF n x) * Real.log (geomWeight k * quinticPMF n x) =
              ((k + 1 : ℕ) : ℝ) * geomWeight k * (quinticPMF n x * Real.log 2) +
              geomWeight k * (-quinticPMF n x * Real.log (quinticPMF n x)) := by
            intro k
            rw [Real.log_mul (geomWeight_pos k).ne' hxpos.ne']
            have hlg : Real.log (geomWeight k) = -(((k + 1 : ℕ) : ℝ) * Real.log 2) := by
              unfold geomWeight; rw [Real.log_pow, one_div, Real.log_inv]; ring
            rw [hlg]; ring
          simp_rw [hsplit]
          rw [(hasSum_geomWeight_mul_succ.summable.mul_right _).tsum_add
            (summable_geomWeight.mul_right _)]
          rw [tsum_mul_right, hasSum_geomWeight_mul_succ.tsum_eq,
              tsum_mul_right, tsum_geomWeight]
          have hlog4 : Real.log 4 = 2 * Real.log 2 := by
            have : (4 : ℝ) = 2 ^ 2 := by norm_num
            rw [this, Real.log_pow]; norm_num
          rw [hlog4]; ring
      simp_rw [hinner]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (quinticPMF_nonneg_and_sum_one n).2, one_mul]
      ring
    linarith

private lemma mul_log_five_mul_chord_bound {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u * Real.log (5 * u) ≤ (5 * Real.log 5 / 4) * max (u - 1 / 5) 0 := by
  by_cases hle : u ≤ 1 / 5
  · have h5u0 : 0 ≤ 5 * u := by linarith
    have h5u1 : 5 * u ≤ 1 := by linarith
    have hlog : Real.log (5 * u) ≤ 0 := Real.log_nonpos h5u0 h5u1
    have hmax : max (u - 1 / 5) 0 = 0 := max_eq_right (by linarith)
    rw [hmax, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hu0 hlog
  · have hlt : 1 / 5 < u := not_le.1 hle
    have hpos : 0 < u := by linarith
    have hmax : max (u - 1 / 5) 0 = u - 1 / 5 := max_eq_left (by linarith)
    rw [hmax]
    -- Elementary convexity of `u ↦ u log u` via `Real.log_le_sub_one_of_pos`:
    -- Set `t = 5/4 * (1 - u) ∈ [0, 1]`, `1 - t = 5/4 * (u - 1/5) ∈ [0, 1]`,
    -- `t * (1/5) + (1 - t) * 1 = u`.
    have h1 : Real.log (5 * u) ≤ 5 * u - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hpos
    have hcomb : ((1 - u) / 4) * Real.log (5 * u) + (5 / 4 * (u - 1 / 5)) * Real.log u ≤ 0 := by
      have h1' : ((1 - u) / 4) * Real.log (5 * u) ≤ ((1 - u) / 4) * (5 * u - 1) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h2' : (5 / 4 * (u - 1 / 5)) * Real.log u ≤ (5 / 4 * (u - 1 / 5)) * (u - 1) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      linarith
    have hlog5u : Real.log (5 * u) = Real.log 5 + Real.log u :=
      Real.log_mul (by norm_num) hpos.ne'
    -- Rewrite `hcomb` using `log u = log (5u) - log 5`
    have hlu : Real.log u = Real.log (5 * u) - Real.log 5 := by linarith
    rw [hlu] at hcomb
    linarith

/-- **Pillar 2.5 — Unconditional Conditional-Entropy vs Fine-Scale TV Chord Bound:**
`log 5 - (H_{n+1} - H_n) ≤ (5 log 5 / 8) τ_n^(5)` for every `n : ℕ`. -/
theorem quintic_conditional_entropy_tv_chord_bound (n : ℕ) :
    Real.log 5 - (quinticEntropy (n + 1) - quinticEntropy n) ≤
      (5 * Real.log 5 / 8) * quinticFineScaleTV n := by
  rw [quinticFineScaleTV_eq_pmf]
  -- Group both sides by fibers `quinticProj n y = z`
  have hlhs : Real.log 5 - (quinticEntropy (n + 1) - quinticEntropy n) =
      ∑ z : ZMod (5 ^ n),
        ∑ y ∈ Finset.univ.filter (fun y : ZMod (5 ^ (n + 1)) => quinticProj n y = z),
          if quinticPMF n z = 0 then 0 else
            quinticPMF n z * ((quinticPMF (n + 1) y / quinticPMF n z) *
              Real.log (5 * (quinticPMF (n + 1) y / quinticPMF n z))) := by
    unfold quinticEntropy
    have hlog5 : Real.log 5 = ∑ z : ZMod (5 ^ n), quinticPMF n z * Real.log 5 := by
      rw [← Finset.sum_mul, (quinticPMF_nonneg_and_sum_one n).2, one_mul]
    rw [hlog5]
    -- Group `∑ y : ZMod (5^(n+1))` by `quinticProj n y = z`
    have hgroup : (∑ y : ZMod (5 ^ (n + 1)), quinticPMF (n + 1) y * Real.log (quinticPMF (n + 1) y)) =
        ∑ z : ZMod (5 ^ n),
          ∑ y ∈ Finset.univ.filter (fun y : ZMod (5 ^ (n + 1)) => quinticProj n y = z),
            quinticPMF (n + 1) y * Real.log (quinticPMF (n + 1) y) :=
      (Finset.sum_fiberwise_of_maps_to (g := quinticProj n)
        (t := (Finset.univ : Finset (ZMod (5 ^ n)))) (fun _ _ => Finset.mem_univ _)
        (fun y => quinticPMF (n + 1) y * Real.log (quinticPMF (n + 1) y))).symm
    rw [hgroup]
    have hsub : (∑ z : ZMod (5 ^ n), quinticPMF n z * Real.log 5) -
        (- (∑ z : ZMod (5 ^ n), ∑ y ∈ Finset.univ.filter (fun y : ZMod (5 ^ (n + 1)) => quinticProj n y = z),
            quinticPMF (n + 1) y * Real.log (quinticPMF (n + 1) y)) -
         - (∑ z : ZMod (5 ^ n), quinticPMF n z * Real.log (quinticPMF n z))) =
        ∑ z : ZMod (5 ^ n),
          (quinticPMF n z * Real.log 5 +
           (∑ y ∈ Finset.univ.filter (fun y : ZMod (5 ^ (n + 1)) => quinticProj n y = z),
              quinticPMF (n + 1) y * Real.log (quinticPMF (n + 1) y)) -
           quinticPMF n z * Real.log (quinticPMF n z)) := by
      simp only [sub_neg_eq_add]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    rw [hsub]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : quinticPMF n z = 0
    · have hy0 : ∀ y ∈ Finset.univ.filter (fun y : ZMod (5 ^ (n + 1)) => quinticProj n y = z),
          quinticPMF (n + 1) y = 0 := by
        intro y hy
        have hmarg := quinticPMF_marginal n z
        rw [hz] at hmarg
        have hle : quinticPMF (n + 1) y ≤
            ∑ y' ∈ Finset.univ.filter (fun y' : ZMod (5 ^ (n + 1)) => quinticProj n y' = z),
              quinticPMF (n + 1) y' :=
          Finset.single_le_sum (fun y' _ => quinticPMF_nonneg (n + 1) y') hy
        linarith [quinticPMF_nonneg (n + 1) y]
      rw [Finset.sum_eq_zero (fun y hy => by rw [hy0 y hy]; simp),
          Finset.sum_eq_zero (fun y hy => by simp [hz]), hz]
      simp
    · have hzpos : 0 < quinticPMF n z := lt_of_le_of_ne (quinticPMF_nonneg n z) (Ne.symm hz)
      have hmarg := quinticPMF_marginal n z
      have hterm : ∀ y ∈ Finset.univ.filter (fun y : ZMod (5 ^ (n + 1)) => quinticProj n y = z),
          (if quinticPMF n z = 0 then 0 else
            quinticPMF n z * ((quinticPMF (n + 1) y / quinticPMF n z) *
              Real.log (5 * (quinticPMF (n + 1) y / quinticPMF n z)))) =
          quinticPMF (n + 1) y * Real.log 5 +
          quinticPMF (n + 1) y * Real.log (quinticPMF (n + 1) y) -
          quinticPMF (n + 1) y * Real.log (quinticPMF n z) := by
        intro y _
        simp only [hz, ↓reduceIte]
        by_cases hy0 : quinticPMF (n + 1) y = 0
        · simp [hy0]
        · have hypos : 0 < quinticPMF (n + 1) y :=
            lt_of_le_of_ne (quinticPMF_nonneg (n + 1) y) (Ne.symm hy0)
          have hdiv : 0 < quinticPMF (n + 1) y / quinticPMF n z := div_pos hypos hzpos
          rw [Real.log_mul (by norm_num) hdiv.ne', Real.log_div hypos.ne' hzpos.ne']
          field_simp [hzpos.ne']
          ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← Finset.sum_mul, hmarg]
  rw [hlhs]
  have hrhs : (∑ y : ZMod (5 ^ (n + 1)), |quinticPMF (n + 1) y - (1 / 5 : ℝ) * quinticPMF n (quinticProj n y)|) =
      ∑ z : ZMod (5 ^ n),
        ∑ y ∈ Finset.univ.filter (fun y : ZMod (5 ^ (n + 1)) => quinticProj n y = z),
          |quinticPMF (n + 1) y - (1 / 5 : ℝ) * quinticPMF n z| := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := quinticProj n)
      (t := (Finset.univ : Finset (ZMod (5 ^ n)))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y hy => ?_
    rw [(Finset.mem_filter.1 hy).2]
  rw [hrhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hz : quinticPMF n z = 0
  · rw [Finset.sum_eq_zero (fun y _ => by simp [hz])]
    exact mul_nonneg (by have := Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num); positivity)
      (Finset.sum_nonneg fun y _ => abs_nonneg _)
  · have hzpos : 0 < quinticPMF n z := lt_of_le_of_ne (quinticPMF_nonneg n z) (Ne.symm hz)
    have hcard : (Finset.univ.filter (fun y : ZMod (5 ^ (n + 1)) => quinticProj n y = z)).card = 5 := by
      -- Map `r : Fin 5 ↦ ((z.val + r.val * 5^n : ℕ) : ZMod (5^(n+1)))` is a bijection onto the fiber
      have hbij : Finset.univ.filter (fun y : ZMod (5 ^ (n + 1)) => quinticProj n y = z) =
          (Finset.range 5).image (fun r : ℕ => ((z.val + r * 5 ^ n : ℕ) : ZMod (5 ^ (n + 1)))) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hy
          have hmod : y.val % 5 ^ n = z.val := by
            have hcast : quinticProj n y = ((y.val : ℕ) : ZMod (5 ^ n)) := by
              unfold quinticProj; rw [ZMod.castHom_apply, ZMod.cast_eq_val]
            rw [← hy, hcast, ZMod.val_natCast]
          refine ⟨y.val / 5 ^ n, ?_, ?_⟩
          · have hylt : y.val < 5 ^ n * 5 := by
              have h := y.val_lt
              simpa [pow_succ] using h
            exact Nat.div_lt_of_lt_mul (by linarith)
          · have hnat : z.val + y.val / 5 ^ n * 5 ^ n = y.val := by
              rw [← hmod]; linarith [Nat.div_add_mod y.val (5 ^ n)]
            rw [hnat, ZMod.natCast_zmod_val]
        · rintro ⟨r, hr, rfl⟩
          unfold quinticProj
          rw [ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow 5 (Nat.le_succ n))]
          have h5n0 : ((5 ^ n : ℕ) : ZMod (5 ^ n)) = 0 := ZMod.natCast_self (5 ^ n)
          simp only [Nat.cast_add, Nat.cast_mul, h5n0, mul_zero, add_zero, ZMod.natCast_zmod_val]
      rw [hbij, Finset.card_image_of_injOn]
      · simp
      · intro r₁ hr₁ r₂ hr₂ heq
        simp only [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
        have hlt1 : z.val + r₁ * 5 ^ n < 5 ^ (n + 1) := by
          have := z.val_lt; rw [pow_succ]; nlinarith
        have hlt2 : z.val + r₂ * 5 ^ n < 5 ^ (n + 1) := by
          have := z.val_lt; rw [pow_succ]; nlinarith
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2] at hv
        have h5p : 0 < 5 ^ n := by positivity
        nlinarith
    have hsum_zero : ∑ y ∈ Finset.univ.filter (fun y : ZMod (5 ^ (n + 1)) => quinticProj n y = z),
        (quinticPMF (n + 1) y - (1 / 5 : ℝ) * quinticPMF n z) = 0 := by
      rw [Finset.sum_sub_distrib, quinticPMF_marginal n z, Finset.sum_const, hcard]
      simp
    have hpos_eq_half_abs :
        ∑ y ∈ Finset.univ.filter (fun y : ZMod (5 ^ (n + 1)) => quinticProj n y = z),
          max (quinticPMF (n + 1) y - (1 / 5 : ℝ) * quinticPMF n z) 0 =
        (1 / 2 : ℝ) * ∑ y ∈ Finset.univ.filter (fun y : ZMod (5 ^ (n + 1)) => quinticProj n y = z),
          |quinticPMF (n + 1) y - (1 / 5 : ℝ) * quinticPMF n z| := by
      have hpt : ∀ a : ℝ, max a 0 = (a + |a|) / 2 := fun a => by
        rcases le_total a 0 with h | h
        · rw [max_eq_right h, abs_of_nonpos h]; ring
        · rw [max_eq_left h, abs_of_nonneg h]; ring
      simp_rw [hpt, ← Finset.sum_div, Finset.sum_add_distrib, hsum_zero, zero_add]
      ring
    calc ∑ y ∈ Finset.univ.filter (fun y : ZMod (5 ^ (n + 1)) => quinticProj n y = z),
            (if quinticPMF n z = 0 then 0 else
              quinticPMF n z * ((quinticPMF (n + 1) y / quinticPMF n z) *
                Real.log (5 * (quinticPMF (n + 1) y / quinticPMF n z))))
        ≤ ∑ y ∈ Finset.univ.filter (fun y : ZMod (5 ^ (n + 1)) => quinticProj n y = z),
            (5 * Real.log 5 / 4) * max (quinticPMF (n + 1) y - (1 / 5 : ℝ) * quinticPMF n z) 0 := by
          refine Finset.sum_le_sum fun y hy => ?_
          simp only [hz, ↓reduceIte]
          have hu0 : 0 ≤ quinticPMF (n + 1) y / quinticPMF n z :=
            div_nonneg (quinticPMF_nonneg (n + 1) y) hzpos.le
          have hu1 : quinticPMF (n + 1) y / quinticPMF n z ≤ 1 := by
            rw [div_le_one hzpos]
            have hle : quinticPMF (n + 1) y ≤
                ∑ y' ∈ Finset.univ.filter (fun y' : ZMod (5 ^ (n + 1)) => quinticProj n y' = z),
                  quinticPMF (n + 1) y' :=
              Finset.single_le_sum (fun y' _ => quinticPMF_nonneg (n + 1) y') hy
            rwa [quinticPMF_marginal n z] at hle
          have hch := mul_log_five_mul_chord_bound hu0 hu1
          have hmul := mul_le_mul_of_nonneg_left hch hzpos.le
          have hmax_mul : quinticPMF n z * max (quinticPMF (n + 1) y / quinticPMF n z - 1 / 5) 0 =
              max (quinticPMF (n + 1) y - (1 / 5 : ℝ) * quinticPMF n z) 0 := by
            rw [mul_max_of_nonneg _ _ hzpos.le]
            congr 1
            · field_simp [hzpos.ne']
            · ring
          calc quinticPMF n z * ((quinticPMF (n + 1) y / quinticPMF n z) *
                  Real.log (5 * (quinticPMF (n + 1) y / quinticPMF n z)))
              ≤ quinticPMF n z * ((5 * Real.log 5 / 4) *
                  max (quinticPMF (n + 1) y / quinticPMF n z - 1 / 5) 0) := hmul
            _ = (5 * Real.log 5 / 4) * (quinticPMF n z *
                  max (quinticPMF (n + 1) y / quinticPMF n z - 1 / 5) 0) := by ring
            _ = (5 * Real.log 5 / 4) * max (quinticPMF (n + 1) y - (1 / 5 : ℝ) * quinticPMF n z) 0 := by
                rw [hmax_mul]
      _ = (5 * Real.log 5 / 4) *
            ∑ y ∈ Finset.univ.filter (fun y : ZMod (5 ^ (n + 1)) => quinticProj n y = z),
              max (quinticPMF (n + 1) y - (1 / 5 : ℝ) * quinticPMF n z) 0 := by
          rw [← Finset.mul_sum]
      _ = (5 * Real.log 5 / 8) *
            ∑ y ∈ Finset.univ.filter (fun y : ZMod (5 ^ (n + 1)) => quinticProj n y = z),
              |quinticPMF (n + 1) y - (1 / 5 : ℝ) * quinticPMF n z| := by
          rw [hpos_eq_half_abs]; ring

/-- **Pillar 2.6 — Transfer Contraction (`τ_{n+1}^(5) ≤ τ_n^(5)`):**
The quintic fine-scale total variation distance is unconditionally antitone in depth. -/
theorem quintic_tv_antitone (n m : ℕ) (hnm : n ≤ m) :
    quinticFineScaleTV m ≤ quinticFineScaleTV n := by
  have hstep : ∀ k : ℕ, quinticFineScaleTV (k + 1) ≤ quinticFineScaleTV k := by
    intro k
    rw [quinticFineScaleTV_eq_pmf (k + 1), quinticFineScaleTV_eq_pmf k]
    have hdiff : ∀ w : ZMod (5 ^ (k + 2)),
        quinticPMF (k + 2) w - (1 / 5 : ℝ) * quinticPMF (k + 1) (quinticProj (k + 1) w) =
        quinticPush (k + 1) (fun x => quinticPMF (k + 1) x - (1 / 5 : ℝ) * quinticPMF k (quinticProj k x)) w := by
      intro w
      rw [quinticPush_linear_sub, quinticPush_lifted_eq]
      rfl
    simp_rw [hdiff]
    exact quinticPush_abs_sum_le (k + 1) _
  induction m with
  | zero =>
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hnm
    subst hn0; exact le_rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
    · exact le_rfl
    · exact (hstep m).trans (ih (Nat.lt_succ_iff.1 hlt))

/-- **Pillar 2.7 (Test 19 — 100% Unconditional Quintic Syracuse Entropy Floor):**
Closes Wave 35B's conditional caveat by proving unconditionally for the actual quintic (`5x + 1`)
Syracuse distribution on `ZMod (5^n)` that its fine-scale total variation distance satisfies the
strictly positive uniform floor `τ_n^(5) ≥ 8 log(5/4) / (5 log 5) > 0` for EVERY `n : ℕ`. -/
theorem quintic_syracuse_entropy_floor_unconditional :
    0 < 8 * Real.log (5 / 4) / (5 * Real.log 5) ∧
    ∀ n : ℕ, 8 * Real.log (5 / 4) / (5 * Real.log 5) ≤ quinticFineScaleTV n :=
  ⟨quintic_entropy_floor_constant.1,
   quintic_syracuse_entropy_floor_of_entropy_inequalities
     quinticEntropy quinticFineScaleTV
     quintic_offset_entropy_le_n_log_four
     quintic_conditional_entropy_tv_chord_bound
     quintic_tv_antitone⟩

end Pillar2QuinticEntropyFloor

/-! ## Pillar 3A — Test 18: Ternary-Martingale Moment & Conservation Countermodel -/

section Pillar3Test18MartingaleBarrier

/-- Elementary ternary-martingale basis bump `b_{n, y}(x)` on `ℕ` (for `y < 3^n`):
takes `+1` on `x ≡ y (mod 3^{n+1})`, `-1/2` on the two other mod-`3^{n+1}` children of `y (mod 3^n)`,
and `0` elsewhere. -/
noncomputable def martBump (n y x : ℕ) : ℝ :=
  if x % 3 ^ (n + 1) = y % 3 ^ (n + 1) then 1
  else if x % 3 ^ n = y % 3 ^ n then -(1 / 2 : ℝ)
  else 0

private lemma martBump_periodic (n y x : ℕ) :
    martBump n y (x + 3 ^ (n + 1)) = martBump n y x := by
  unfold martBump
  have h1 : (x + 3 ^ (n + 1)) % 3 ^ (n + 1) = x % 3 ^ (n + 1) := Nat.add_mod_right x (3 ^ (n + 1))
  have h2 : (x + 3 ^ (n + 1)) % 3 ^ n = x % 3 ^ n := by
    rw [pow_succ, Nat.add_mul_mod_self_left]
  rw [h1, h2]

private lemma martBump_abs_le_one (n y x : ℕ) : |martBump n y x| ≤ 1 := by
  unfold martBump; split_ifs <;> norm_num

private lemma martBump_martingale_sum (n y x : ℕ) :
    martBump n y x + martBump n y (x + 3 ^ n) + martBump n y (x + 2 * 3 ^ n) = 0 := by
  have hq : 0 < 3 ^ n := by positivity
  have hm1 : (x + 3 ^ n) % 3 ^ n = x % 3 ^ n := Nat.add_mod_right x (3 ^ n)
  have hm2 : (x + 2 * 3 ^ n) % 3 ^ n = x % 3 ^ n := Nat.add_mul_mod_self_right x 2 (3 ^ n)
  unfold martBump
  rw [hm1, hm2]
  by_cases hbase : x % 3 ^ n = y % 3 ^ n
  · -- Write `x % 3^{n+1} = r + q_x * 3^n` and `y % 3^{n+1} = r + q_y * 3^n` with `q_x, q_y ∈ {0, 1, 2}`
    have hdivx : x % 3 ^ (n + 1) = x % 3 ^ n + ((x % 3 ^ (n + 1)) / 3 ^ n) * 3 ^ n := by
      have hsub : (x % 3 ^ (n + 1)) % 3 ^ n = x % 3 ^ n :=
        Nat.mod_mod_of_dvd x (dvd_pow_self 3 (Nat.succ_ne_zero n) |>.trans (by rfl) |> fun _ => pow_dvd_pow 3 (Nat.le_succ n))
      linarith [Nat.div_add_mod (x % 3 ^ (n + 1)) (3 ^ n)]
    have hdivy : y % 3 ^ (n + 1) = y % 3 ^ n + ((y % 3 ^ (n + 1)) / 3 ^ n) * 3 ^ n := by
      have hsub : (y % 3 ^ (n + 1)) % 3 ^ n = y % 3 ^ n :=
        Nat.mod_mod_of_dvd y (pow_dvd_pow 3 (Nat.le_succ n))
      linarith [Nat.div_add_mod (y % 3 ^ (n + 1)) (3 ^ n)]
    set qx := (x % 3 ^ (n + 1)) / 3 ^ n
    set qy := (y % 3 ^ (n + 1)) / 3 ^ n
    have hqx3 : qx < 3 := by
      have hlt : x % 3 ^ (n + 1) < 3 ^ n * 3 := by simpa [pow_succ] using Nat.mod_lt x (by positivity : 0 < 3 ^ (n + 1))
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hqy3 : qy < 3 := by
      have hlt : y % 3 ^ (n + 1) < 3 ^ n * 3 := by simpa [pow_succ] using Nat.mod_lt y (by positivity : 0 < 3 ^ (n + 1))
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hstep1 : (x + 3 ^ n) % 3 ^ (n + 1) = x % 3 ^ n + ((qx + 1) % 3) * 3 ^ n := by
      have h3lt : 3 ^ n < 3 ^ (n + 1) := by rw [pow_succ]; nlinarith
      have hmod1 : (x + 3 ^ n) % 3 ^ (n + 1) = (x % 3 ^ (n + 1) + 3 ^ n) % 3 ^ (n + 1) := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt h3lt]
      rw [hmod1, hdivx]
      have hrm : x % 3 ^ n < 3 ^ n := Nat.mod_lt x hq
      interval_cases qx
      · rw [Nat.mod_eq_of_lt (by rw [pow_succ]; nlinarith)]; ring
      · rw [Nat.mod_eq_of_lt (by rw [pow_succ]; nlinarith)]; ring
      · have heq : x % 3 ^ n + 2 * 3 ^ n + 3 ^ n = x % 3 ^ n + 3 ^ (n + 1) := by rw [pow_succ]; ring
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by rw [pow_succ]; nlinarith)]; simp
    have hstep2 : (x + 2 * 3 ^ n) % 3 ^ (n + 1) = x % 3 ^ n + ((qx + 2) % 3) * 3 ^ n := by
      have h23lt : 2 * 3 ^ n < 3 ^ (n + 1) := by rw [pow_succ]; nlinarith
      have hmod2 : (x + 2 * 3 ^ n) % 3 ^ (n + 1) = (x % 3 ^ (n + 1) + 2 * 3 ^ n) % 3 ^ (n + 1) := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt h23lt]
      rw [hmod2, hdivx]
      have hrm : x % 3 ^ n < 3 ^ n := Nat.mod_lt x hq
      interval_cases qx
      · rw [Nat.mod_eq_of_lt (by rw [pow_succ]; nlinarith)]; ring
      · have heq : x % 3 ^ n + 1 * 3 ^ n + 2 * 3 ^ n = x % 3 ^ n + 3 ^ (n + 1) := by rw [pow_succ]; ring
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by rw [pow_succ]; nlinarith)]; simp
      · have heq : x % 3 ^ n + 2 * 3 ^ n + 2 * 3 ^ n = (x % 3 ^ n + 3 ^ n) + 3 ^ (n + 1) := by rw [pow_succ]; ring
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by rw [pow_succ]; nlinarith)]; ring
    have heq0 : (x % 3 ^ (n + 1) = y % 3 ^ (n + 1)) ↔ qx = qy := by
      rw [hdivx, hdivy, hbase]
      constructor
      · intro h; nlinarith
      · intro h; rw [h]
    have heq1 : ((x + 3 ^ n) % 3 ^ (n + 1) = y % 3 ^ (n + 1)) ↔ (qx + 1) % 3 = qy := by
      rw [hstep1, hdivy, hbase]
      constructor
      · intro h; nlinarith
      · intro h; rw [h]
    have heq2 : ((x + 2 * 3 ^ n) % 3 ^ (n + 1) = y % 3 ^ (n + 1)) ↔ (qx + 2) % 3 = qy := by
      rw [hstep2, hdivy, hbase]
      constructor
      · intro h; nlinarith
      · intro h; rw [h]
    simp only [hbase, ↓reduceIte, heq0, heq1, heq2]
    interval_cases qx <;> interval_cases qy <;> norm_num
  · have hne0 : x % 3 ^ (n + 1) ≠ y % 3 ^ (n + 1) := fun h => hbase <| by
      rw [← Nat.mod_mod_of_dvd x (pow_dvd_pow 3 (Nat.le_succ n)),
          ← Nat.mod_mod_of_dvd y (pow_dvd_pow 3 (Nat.le_succ n)), h]
    have hne1 : (x + 3 ^ n) % 3 ^ (n + 1) ≠ y % 3 ^ (n + 1) := fun h => hbase <| by
      rw [← hm1, ← Nat.mod_mod_of_dvd (x + 3 ^ n) (pow_dvd_pow 3 (Nat.le_succ n)),
          ← Nat.mod_mod_of_dvd y (pow_dvd_pow 3 (Nat.le_succ n)), h]
    have hne2 : (x + 2 * 3 ^ n) % 3 ^ (n + 1) ≠ y % 3 ^ (n + 1) := fun h => hbase <| by
      rw [← hm2, ← Nat.mod_mod_of_dvd (x + 2 * 3 ^ n) (pow_dvd_pow 3 (Nat.le_succ n)),
          ← Nat.mod_mod_of_dvd y (pow_dvd_pow 3 (Nat.le_succ n)), h]
    simp [hbase, hne0, hne1, hne2]

private lemma martBump_sum_range (n y : ℕ) :
    ∑ x ∈ Finset.range (3 ^ (n + 1)), martBump n y x = 0 := by
  have hsplit : ∑ x ∈ Finset.range (3 ^ (n + 1)), martBump n y x =
      ∑ r ∈ Finset.range (3 ^ n),
        (martBump n y r + martBump n y (r + 3 ^ n) + martBump n y (r + 2 * 3 ^ n)) := by
    have h3 : 3 ^ (n + 1) = 3 ^ n + 3 ^ n + 3 ^ n := by rw [pow_succ]; ring
    rw [h3, Finset.sum_range_add, Finset.sum_range_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : 3 ^ n + r = r + 3 ^ n := by ring
    have h2 : 3 ^ n + 3 ^ n + r = r + 2 * 3 ^ n := by ring
    rw [h1, h2]
  rw [hsplit]
  exact Finset.sum_eq_zero fun r _ => martBump_martingale_sum n y r

private lemma martBump_l1_sum_range (n y : ℕ) (hy : y < 3 ^ n) :
    ∑ x ∈ Finset.range (3 ^ (n + 1)), |martBump n y x| = 2 := by
  have h3 : 3 ^ (n + 1) = 3 ^ n + 3 ^ n + 3 ^ n := by rw [pow_succ]; ring
  have hsplit : ∑ x ∈ Finset.range (3 ^ (n + 1)), |martBump n y x| =
      ∑ r ∈ Finset.range (3 ^ n),
        (|martBump n y r| + |martBump n y (r + 3 ^ n)| + |martBump n y (r + 2 * 3 ^ n)|) := by
    rw [h3, Finset.sum_range_add, Finset.sum_range_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : 3 ^ n + r = r + 3 ^ n := by ring
    have h2 : 3 ^ n + 3 ^ n + r = r + 2 * 3 ^ n := by ring
    rw [h1, h2]
  rw [hsplit, Finset.sum_eq_single y]
  · have hlt0 : y < 3 ^ (n + 1) := by rw [pow_succ]; nlinarith
    have hlt1 : y + 3 ^ n < 3 ^ (n + 1) := by rw [pow_succ]; nlinarith
    have hlt2 : y + 2 * 3 ^ n < 3 ^ (n + 1) := by rw [pow_succ]; nlinarith
    have h3pos : 0 < 3 ^ n := by positivity
    have hne1 : y + 3 ^ n ≠ y := by omega
    have hne2 : y + 2 * 3 ^ n ≠ y := by omega
    have h1 : martBump n y y = 1 := by unfold martBump; simp
    have h2 : martBump n y (y + 3 ^ n) = -(1 / 2 : ℝ) := by
      unfold martBump
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt0, Nat.add_mod_right]
      simp only [hne1, ↓reduceIte]
    have h3' : martBump n y (y + 2 * 3 ^ n) = -(1 / 2 : ℝ) := by
      unfold martBump
      rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt0, Nat.add_mul_mod_self_right]
      simp only [hne2, ↓reduceIte]
    rw [h1, h2, h3']; norm_num
  · intro r hr hne
    have hrlt : r < 3 ^ n := Finset.mem_range.1 hr
    have hmod : r % 3 ^ n ≠ y % 3 ^ n := by rw [Nat.mod_eq_of_lt hrlt, Nat.mod_eq_of_lt hy]; exact hne
    have hne0 : r % 3 ^ (n + 1) ≠ y % 3 ^ (n + 1) := fun h => hmod <| by
      rw [← Nat.mod_mod_of_dvd r (pow_dvd_pow 3 (Nat.le_succ n)),
          ← Nat.mod_mod_of_dvd y (pow_dvd_pow 3 (Nat.le_succ n)), h]
    have hne1 : (r + 3 ^ n) % 3 ^ (n + 1) ≠ y % 3 ^ (n + 1) := fun h => hmod <| by
      rw [← Nat.add_mod_right r (3 ^ n),
          ← Nat.mod_mod_of_dvd (r + 3 ^ n) (pow_dvd_pow 3 (Nat.le_succ n)),
          ← Nat.mod_mod_of_dvd y (pow_dvd_pow 3 (Nat.le_succ n)), h]
    have hne2 : (r + 2 * 3 ^ n) % 3 ^ (n + 1) ≠ y % 3 ^ (n + 1) := fun h => hmod <| by
      rw [← Nat.add_mul_mod_self_right r 2 (3 ^ n),
          ← Nat.mod_mod_of_dvd (r + 2 * 3 ^ n) (pow_dvd_pow 3 (Nat.le_succ n)),
          ← Nat.mod_mod_of_dvd y (pow_dvd_pow 3 (Nat.le_succ n)), h]
    unfold martBump
    rw [Nat.add_mod_right, Nat.add_mul_mod_self_right]
    simp [hmod, hne0, hne1, hne2]
  · intro h; exact absurd (Finset.mem_range.2 hy) h

/-- Period-`m` grouped harmonic sum of `martBump n y` over odd `x ∈ [6·3^n·m, 6·3^n·(m+1))`. -/
noncomputable def bumpHarmPeriod (n y m : ℕ) : ℝ :=
  1 / ((y + 6 * 3 ^ n * m : ℕ) : ℝ) -
  (1 / 2 : ℝ) / ((y + 2 * 3 ^ n + 6 * 3 ^ n * m : ℕ) : ℝ) -
  (1 / 2 : ℝ) / ((y + 4 * 3 ^ n + 6 * 3 ^ n * m : ℕ) : ℝ)

/-- Total harmonic sum `A_{n, y} = ∑_{m ≥ 0} bumpHarmPeriod n y m`. -/
noncomputable def bumpHarm (n y : ℕ) : ℝ :=
  ∑' m : ℕ, bumpHarmPeriod n y m

/-- Total defect sum `B_{n, y} = ∑'_{x odd} b_{n, y}(x) / (x (3 x + 1))`. -/
noncomputable def bumpDefect (n y : ℕ) : ℝ :=
  ∑' x : ℕ, if x % 2 = 1 then martBump n y x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0

private lemma bumpHarmPeriod_bounds (n y m : ℕ) (hy0 : 0 < y) :
    0 < bumpHarmPeriod n y m ∧
    bumpHarmPeriod n y m ≤
      1 / ((y + 6 * 3 ^ n * m : ℕ) : ℝ) - 1 / ((y + 6 * 3 ^ n * (m + 1) : ℕ) : ℝ) := by
  unfold bumpHarmPeriod
  set a : ℝ := ((y + 6 * 3 ^ n * m : ℕ) : ℝ)
  set b : ℝ := ((y + 2 * 3 ^ n + 6 * 3 ^ n * m : ℕ) : ℝ)
  set c : ℝ := ((y + 4 * 3 ^ n + 6 * 3 ^ n * m : ℕ) : ℝ)
  set d : ℝ := ((y + 6 * 3 ^ n * (m + 1) : ℕ) : ℝ)
  have h3p : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a, b]; push_cast; linarith
  have hbc : b < c := by dsimp [b, c]; push_cast; linarith
  have hcd : c < d := by dsimp [c, d]; push_cast; linarith
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  have hd : 0 < d := hc.trans hcd
  have h1 : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha hab
  have h2 : 1 / c < 1 / a := one_div_lt_one_div_of_lt ha (hab.trans hbc)
  have h3 : 1 / d < 1 / b := one_div_lt_one_div_of_lt hb (hbc.trans hcd)
  have h4 : 1 / d < 1 / c := one_div_lt_one_div_of_lt hc hcd
  constructor
  · have : (1 / 2 : ℝ) / b = (1 / 2 : ℝ) * (1 / b) := by ring
    have : (1 / 2 : ℝ) / c = (1 / 2 : ℝ) * (1 / c) := by ring
    linarith
  · have : (1 / 2 : ℝ) / b = (1 / 2 : ℝ) * (1 / b) := by ring
    have : (1 / 2 : ℝ) / c = (1 / 2 : ℝ) * (1 / c) := by ring
    linarith

private lemma summable_bumpHarmPeriod (n y : ℕ) (hy0 : 0 < y) :
    Summable (bumpHarmPeriod n y) := by
  have htele : HasSum (fun m : ℕ =>
      1 / ((y + 6 * 3 ^ n * m : ℕ) : ℝ) - 1 / ((y + 6 * 3 ^ n * (m + 1) : ℕ) : ℝ))
      (1 / (y : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ M : ℕ, ∑ m ∈ Finset.range M,
          (1 / ((y + 6 * 3 ^ n * m : ℕ) : ℝ) - 1 / ((y + 6 * 3 ^ n * (m + 1) : ℕ) : ℝ)) =
          1 / (y : ℝ) - 1 / ((y + 6 * 3 ^ n * M : ℕ) : ℝ) := by
        intro M
        induction M with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ih]; ring
      simp_rw [hpart]
      have hzero : Tendsto (fun M : ℕ => 1 / ((y + 6 * 3 ^ n * M : ℕ) : ℝ)) atTop (nhds 0) := by
        refine squeeze_zero (fun M => by positivity) (fun M => ?_)
          (tendsto_one_div_add_atTop_nhds_zero_nat)
        have hle : (M : ℝ) + 1 ≤ ((y + 6 * 3 ^ n * M : ℕ) : ℝ) := by
          have h3 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num)
          have hnat : M + 1 ≤ y + 6 * 3 ^ n * M := by nlinarith
          exact_mod_cast hnat
        exact one_div_le_one_div_of_le (by positivity) hle
      simpa using tendsto_const_nhds.sub hzero
    · intro m
      have hlt : ((y + 6 * 3 ^ n * m : ℕ) : ℝ) ≤ ((y + 6 * 3 ^ n * (m + 1) : ℕ) : ℝ) := by
        have hnat : y + 6 * 3 ^ n * m ≤ y + 6 * 3 ^ n * (m + 1) := by
          rw [Nat.mul_succ]; omega
        exact_mod_cast hnat
      have hpos : (0 : ℝ) < ((y + 6 * 3 ^ n * m : ℕ) : ℝ) := by positivity
      linarith [one_div_le_one_div_of_le hpos hlt]
  exact Summable.of_nonneg_of_le (fun m => (bumpHarmPeriod_bounds n y m hy0).1.le)
    (fun m => (bumpHarmPeriod_bounds n y m hy0).2) htele.summable

private lemma bumpHarm_bounds (n y : ℕ) (hy0 : 0 < y) (hylt : y < 3 ^ n) :
    2 / (3 * (y : ℝ)) ≤ bumpHarm n y ∧ bumpHarm n y ≤ 1 / (y : ℝ) := by
  have hs := summable_bumpHarmPeriod n y hy0
  constructor
  · have h0 : bumpHarmPeriod n y 0 ≤ bumpHarm n y :=
      Summable.le_tsum hs 0 (fun m _ => (bumpHarmPeriod_bounds n y m hy0).1.le)
    have hcalc : 2 / (3 * (y : ℝ)) ≤ bumpHarmPeriod n y 0 := by
      unfold bumpHarmPeriod
      simp only [mul_zero, add_zero]
      have hyr : (0 : ℝ) < (y : ℝ) := by positivity
      have h3r : (y : ℝ) < (3 ^ n : ℕ) := by exact_mod_cast hylt
      have h1 : (1 / 2 : ℝ) / ((y + 4 * 3 ^ n : ℕ) : ℝ) ≤ (1 / 2 : ℝ) / ((y + 2 * 3 ^ n : ℕ) : ℝ) := by
        have hle : ((y + 2 * 3 ^ n : ℕ) : ℝ) ≤ ((y + 4 * 3 ^ n : ℕ) : ℝ) := by
          exact_mod_cast (show y + 2 * 3 ^ n ≤ y + 4 * 3 ^ n by omega)
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hle
      have h2 : 1 / ((y + 2 * 3 ^ n : ℕ) : ℝ) ≤ 1 / (3 * (y : ℝ)) := by
        have hle : 3 * (y : ℝ) ≤ ((y + 2 * 3 ^ n : ℕ) : ℝ) := by
          exact_mod_cast (show 3 * y ≤ y + 2 * 3 ^ n by omega)
        exact one_div_le_one_div_of_le (by positivity) hle
      have h3 : (1 / 2 : ℝ) / ((y + 2 * 3 ^ n : ℕ) : ℝ) + (1 / 2 : ℝ) / ((y + 2 * 3 ^ n : ℕ) : ℝ) =
          1 / ((y + 2 * 3 ^ n : ℕ) : ℝ) := by ring
      have h4 : 1 / (y : ℝ) - 1 / (3 * (y : ℝ)) = 2 / (3 * (y : ℝ)) := by field_simp [hyr.ne']; ring
      linarith
    exact hcalc.trans h0
  · have hpart : ∀ M : ℕ, ∑ m ∈ Finset.range M, bumpHarmPeriod n y m ≤ 1 / (y : ℝ) := by
      intro M
      calc ∑ m ∈ Finset.range M, bumpHarmPeriod n y m
          ≤ ∑ m ∈ Finset.range M,
              (1 / ((y + 6 * 3 ^ n * m : ℕ) : ℝ) - 1 / ((y + 6 * 3 ^ n * (m + 1) : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun m _ => (bumpHarmPeriod_bounds n y m hy0).2
        _ = 1 / (y : ℝ) - 1 / ((y + 6 * 3 ^ n * M : ℕ) : ℝ) := by
            induction M with
            | zero => simp
            | succ k ih => rw [Finset.sum_range_succ, ih]; ring
        _ ≤ 1 / (y : ℝ) := by
            have : (0 : ℝ) ≤ 1 / ((y + 6 * 3 ^ n * M : ℕ) : ℝ) := by positivity
            linarith
    exact hs.tsum_le_of_sum_range_le hpart

private lemma bumpHarm_period_block_eq (n y m : ℕ) (hyo : y % 2 = 1) (hylt : y < 3 ^ n) :
    (∑ r ∈ Finset.range (6 * 3 ^ n),
      let x := 6 * 3 ^ n * m + r
      if x % 2 = 1 then martBump n y x / (x : ℝ) else 0) = bumpHarmPeriod n y m := by
  set Q := 3 ^ n
  have hQpos : 0 < Q := by positivity
  have h3odd : Q % 2 = 1 := by dsimp [Q]; rw [Nat.pow_mod]; simp
  have hr0 : y < 6 * Q := by omega
  have hr1 : y + 2 * Q < 6 * Q := by omega
  have hr2 : y + 4 * Q < 6 * Q := by omega
  have h6m_even : (6 * Q * m) % 2 = 0 := by
    have : 6 * Q * m = 2 * (3 * Q * m) := by ring
    rw [this]; omega
  have hzero : ∀ r ∈ Finset.range (6 * Q), r ≠ y → r ≠ y + 2 * Q → r ≠ y + 4 * Q →
      (if (6 * Q * m + r) % 2 = 1 then martBump n y (6 * Q * m + r) / ((6 * Q * m + r : ℕ) : ℝ) else 0) = 0 := by
    intro r hr hne0 hne1 hne2
    have hrlt : r < 6 * Q := Finset.mem_range.1 hr
    split_ifs with hodd
    · have hrodd : r % 2 = 1 := by omega
      have hrmod : r % Q ≠ y := by
        intro heq
        have hqlt : r / Q < 6 := Nat.div_lt_of_lt_mul (by linarith)
        have hrdecomp : r = Q * (r / Q) + y := by rw [← heq]; exact (Nat.div_add_mod r Q).symm
        interval_cases hq : r / Q
        · exact hne0 (by omega)
        · omega
        · exact hne1 (by omega)
        · omega
        · exact hne2 (by omega)
        · omega
      have hmodn : (6 * Q * m + r) % Q ≠ y % Q := by
        have h1 : (6 * Q * m + r) % Q = r % Q := by
          have : 6 * Q * m + r = r + (6 * m) * Q := by ring
          rw [this, Nat.add_mul_mod_self_right]
        rw [h1, Nat.mod_eq_of_lt hylt]
        exact hrmod
      have hmodn1 : (6 * Q * m + r) % 3 ^ (n + 1) ≠ y % 3 ^ (n + 1) := fun h => hmodn <| by
        rw [← Nat.mod_mod_of_dvd (6 * Q * m + r) (pow_dvd_pow 3 (Nat.le_succ n)),
            ← Nat.mod_mod_of_dvd y (pow_dvd_pow 3 (Nat.le_succ n)), h]
      unfold martBump
      simp [Q, hmodn, hmodn1]
    · rfl
  have hsub : ({y, y + 2 * Q, y + 4 * Q} : Finset ℕ) ⊆ Finset.range (6 * Q) := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> exact Finset.mem_range.2 (by omega)
  rw [← Finset.sum_subset hsub]
  · have hd0 : y ∉ ({y + 2 * Q, y + 4 * Q} : Finset ℕ) := by simp; omega
    have hd1 : y + 2 * Q ∉ ({y + 4 * Q} : Finset ℕ) := by simp; omega
    rw [Finset.sum_insert hd0, Finset.sum_insert hd1, Finset.sum_singleton]
    have hm0 : (6 * Q * m + y) % 2 = 1 := by omega
    have hm1 : (6 * Q * m + (y + 2 * Q)) % 2 = 1 := by omega
    have hm2 : (6 * Q * m + (y + 4 * Q)) % 2 = 1 := by omega
    have hb0 : martBump n y (6 * Q * m + y) = 1 := by
      unfold martBump
      have h1 : (6 * Q * m + y) % 3 ^ (n + 1) = y % 3 ^ (n + 1) := by
        have : 6 * Q * m + y = y + (2 * m) * 3 ^ (n + 1) := by dsimp [Q]; rw [pow_succ]; ring
        rw [this, Nat.add_mul_mod_self_right]
      simp [h1]
    have hb1 : martBump n y (6 * Q * m + (y + 2 * Q)) = -(1 / 2 : ℝ) := by
      unfold martBump
      have h1 : (6 * Q * m + (y + 2 * Q)) % 3 ^ (n + 1) = (y + 2 * Q) % 3 ^ (n + 1) := by
        have : 6 * Q * m + (y + 2 * Q) = (y + 2 * Q) + (2 * m) * 3 ^ (n + 1) := by dsimp [Q]; rw [pow_succ]; ring
        rw [this, Nat.add_mul_mod_self_right]
      have hlt1 : y + 2 * Q < 3 ^ (n + 1) := by dsimp [Q]; rw [pow_succ]; omega
      have hlt0 : y < 3 ^ (n + 1) := by rw [pow_succ]; omega
      have hne : (6 * Q * m + (y + 2 * Q)) % 3 ^ (n + 1) ≠ y % 3 ^ (n + 1) := by
        rw [h1, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt0]; omega
      have hmod : (6 * Q * m + (y + 2 * Q)) % 3 ^ n = y % 3 ^ n := by
        have : 6 * Q * m + (y + 2 * Q) = y + (6 * m + 2) * 3 ^ n := by dsimp [Q]; ring
        rw [this, Nat.add_mul_mod_self_right]
      simp [hne, hmod]
    have hb2 : martBump n y (6 * Q * m + (y + 4 * Q)) = -(1 / 2 : ℝ) := by
      unfold martBump
      have h1 : (6 * Q * m + (y + 4 * Q)) % 3 ^ (n + 1) = (y + Q) % 3 ^ (n + 1) := by
        have : 6 * Q * m + (y + 4 * Q) = (y + Q) + (2 * m + 1) * 3 ^ (n + 1) := by dsimp [Q]; rw [pow_succ]; ring
        rw [this, Nat.add_mul_mod_self_right]
      have hlt1 : y + Q < 3 ^ (n + 1) := by dsimp [Q]; rw [pow_succ]; omega
      have hlt0 : y < 3 ^ (n + 1) := by rw [pow_succ]; omega
      have hne : (6 * Q * m + (y + 4 * Q)) % 3 ^ (n + 1) ≠ y % 3 ^ (n + 1) := by
        rw [h1, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt0]; omega
      have hmod : (6 * Q * m + (y + 4 * Q)) % 3 ^ n = y % 3 ^ n := by
        have : 6 * Q * m + (y + 4 * Q) = y + (6 * m + 4) * 3 ^ n := by dsimp [Q]; ring
        rw [this, Nat.add_mul_mod_self_right]
      simp [hne, hmod]
    simp only [hm0, hm1, hm2, ↓reduceIte, hb0, hb1, hb2]
    unfold bumpHarmPeriod
    have he0 : 6 * Q * m + y = y + 6 * 3 ^ n * m := by dsimp [Q]; ring
    have he1 : 6 * Q * m + (y + 2 * Q) = y + 2 * 3 ^ n + 6 * 3 ^ n * m := by dsimp [Q]; ring
    have he2 : 6 * Q * m + (y + 4 * Q) = y + 4 * 3 ^ n + 6 * 3 ^ n * m := by dsimp [Q]; ring
    rw [he0, he1, he2]
    ring
  · intro r hr hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hzero r hr hnot.1 hnot.2.1 hnot.2.2

private lemma martBump_harmonic_partial_sum_tendsto (n y : ℕ) (hyo : y % 2 = 1) (hylt : y < 3 ^ n) :
    Tendsto (fun X : ℕ => ∑ x ∈ Finset.range X, if x % 2 = 1 then martBump n y x / (x : ℝ) else 0)
      atTop (nhds (bumpHarm n y)) := by
  have hy0 : 0 < y := by omega
  set P := 6 * 3 ^ n
  have hPpos : 0 < P := by positivity
  have hblocks : ∀ M : ℕ,
      (∑ x ∈ Finset.range (P * M), if x % 2 = 1 then martBump n y x / (x : ℝ) else 0) =
      ∑ m ∈ Finset.range M, bumpHarmPeriod n y m := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
      congr 1
      exact bumpHarm_period_block_eq n y k hyo hylt
  have hmain : Tendsto (fun X : ℕ => ∑ m ∈ Finset.range (X / P), bumpHarmPeriod n y m)
      atTop (nhds (bumpHarm n y)) := by
    have hdiv : Tendsto (fun X : ℕ => X / P) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨b * P, fun X hX => (Nat.le_div_iff_mul_le hPpos).2 hX⟩
    exact ((summable_bumpHarmPeriod n y hy0).hasSum.tendsto_sum_nat).comp hdiv
  have hrem : Tendsto (fun X : ℕ =>
      (∑ x ∈ Finset.range X, if x % 2 = 1 then martBump n y x / (x : ℝ) else 0) -
      (∑ m ∈ Finset.range (X / P), bumpHarmPeriod n y m)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ X : ℕ, P ≤ X →
        ‖(∑ x ∈ Finset.range X, if x % 2 = 1 then martBump n y x / (x : ℝ) else 0) -
         (∑ m ∈ Finset.range (X / P), bumpHarmPeriod n y m)‖ ≤ (P : ℝ) / ((X / P : ℕ) : ℝ) := by
      intro X hXP
      have hdiv_pos : 0 < X / P := Nat.div_pos hXP hPpos
      have hXeq : X = P * (X / P) + X % P := (Nat.div_add_mod X P).symm
      rw [← hblocks (X / P)]
      have hsplit : (∑ x ∈ Finset.range X, if x % 2 = 1 then martBump n y x / (x : ℝ) else 0) =
          (∑ x ∈ Finset.range (P * (X / P)), if x % 2 = 1 then martBump n y x / (x : ℝ) else 0) +
          (∑ r ∈ Finset.range (X % P),
            if (P * (X / P) + r) % 2 = 1 then martBump n y (P * (X / P) + r) / ((P * (X / P) + r : ℕ) : ℝ) else 0) := by
        conv_lhs => rw [hXeq]
        rw [Finset.sum_range_add]
      rw [hsplit, add_sub_cancel_left, Real.norm_eq_abs]
      calc |∑ r ∈ Finset.range (X % P),
              if (P * (X / P) + r) % 2 = 1 then martBump n y (P * (X / P) + r) / ((P * (X / P) + r : ℕ) : ℝ) else 0|
          ≤ ∑ r ∈ Finset.range (X % P),
              |if (P * (X / P) + r) % 2 = 1 then martBump n y (P * (X / P) + r) / ((P * (X / P) + r : ℕ) : ℝ) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.range (X % P), 1 / ((X / P : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun r _ => ?_
            split_ifs
            · rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ ((P * (X / P) + r : ℕ) : ℝ) from Nat.cast_nonneg _)]
              have hnum : |martBump n y (P * (X / P) + r)| ≤ 1 := martBump_abs_le_one n y _
              have hden : ((X / P : ℕ) : ℝ) ≤ ((P * (X / P) + r : ℕ) : ℝ) := by
                have hP1 : 1 ≤ P := by omega
                have : X / P ≤ P * (X / P) + r := by nlinarith
                exact_mod_cast this
              calc |martBump n y (P * (X / P) + r)| / ((P * (X / P) + r : ℕ) : ℝ)
                  ≤ 1 / ((P * (X / P) + r : ℕ) : ℝ) :=
                    div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
                _ ≤ 1 / ((X / P : ℕ) : ℝ) :=
                    one_div_le_one_div_of_le (by positivity) hden
            · rw [abs_zero]; positivity
        _ = ((X % P : ℕ) : ℝ) * (1 / ((X / P : ℕ) : ℝ)) := by simp
        _ ≤ (P : ℝ) * (1 / ((X / P : ℕ) : ℝ)) := by
            have hlt : ((X % P : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast (Nat.mod_lt X hPpos).le
            exact mul_le_mul_of_nonneg_right hlt (by positivity)
        _ = (P : ℝ) / ((X / P : ℕ) : ℝ) := by ring
    refine squeeze_zero_norm' (a := fun X => (P : ℝ) / ((X / P : ℕ) : ℝ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop P] with X hX
      simpa [Real.norm_eq_abs] using hbound X hX
    · have hdiv : Tendsto (fun X : ℕ => X / P) atTop atTop :=
        tendsto_atTop_atTop.2 fun b => ⟨b * P, fun X hX => (Nat.le_div_iff_mul_le hPpos).2 hX⟩
      have hinv0 : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (nhds 0) := by
        have h : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (nhds 0) := tendsto_one_div_atTop_nhds_zero_nat
        simpa only [one_div] using h
      have hinv : Tendsto (fun k : ℕ => (P : ℝ) * (k : ℝ)⁻¹) atTop (nhds ((P : ℝ) * 0)) :=
        hinv0.const_mul (P : ℝ)
      simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using hinv.comp hdiv
  simpa using hmain.add hrem

private lemma summable_martBump_defect (n y : ℕ) :
    Summable (fun x : ℕ => if x % 2 = 1 then martBump n y x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0) := by
  have hsq : Summable (fun x : ℕ => (1 : ℝ) / ((x : ℝ) ^ 2)) := by
    simp [Real.summable_nat_pow_inv]
  refine Summable.of_norm_bounded hsq fun x => ?_
  split_ifs with hx
  · have hx0 : 1 ≤ x := by omega
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (x : ℝ) * (3 * (x : ℝ) + 1) by positivity)]
    have hnum := martBump_abs_le_one n y x
    have hden : (x : ℝ) ^ 2 ≤ (x : ℝ) * (3 * (x : ℝ) + 1) := by nlinarith
    calc |martBump n y x| / ((x : ℝ) * (3 * (x : ℝ) + 1))
        ≤ 1 / ((x : ℝ) * (3 * (x : ℝ) + 1)) := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ 1 / (x : ℝ) ^ 2 := one_div_le_one_div_of_le (by positivity) hden
  · rw [norm_zero]; positivity

private lemma bumpDefect_bounds (n y : ℕ) (hyo : y % 2 = 1) (hylt : y < 3 ^ n) :
    0 < bumpDefect n y ∧ bumpDefect n y ≤ 1 / ((y : ℝ) * (3 * (y : ℝ) + 1)) := by
  have hy0 : 0 < y := by omega
  set P := 6 * 3 ^ n
  have hPpos : 0 < P := by positivity
  set f : ℕ → ℝ := fun x => if x % 2 = 1 then martBump n y x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0
  set g : ℕ → ℝ := fun m =>
    1 / (((y + P * m : ℕ) : ℝ) * (3 * ((y + P * m : ℕ) : ℝ) + 1)) -
    (1 / 2 : ℝ) / (((y + 2 * 3 ^ n + P * m : ℕ) : ℝ) * (3 * ((y + 2 * 3 ^ n + P * m : ℕ) : ℝ) + 1)) -
    (1 / 2 : ℝ) / (((y + 4 * 3 ^ n + P * m : ℕ) : ℝ) * (3 * ((y + 4 * 3 ^ n + P * m : ℕ) : ℝ) + 1))
  have hphi_lt : ∀ a b : ℝ, 0 < a → a < b → 1 / (b * (3 * b + 1)) < 1 / (a * (3 * a + 1)) := by
    intro a b ha hab
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  have hg_bounds : ∀ m : ℕ, 0 < g m ∧
      g m ≤ 1 / (((y + P * m : ℕ) : ℝ) * (3 * ((y + P * m : ℕ) : ℝ) + 1)) -
            1 / (((y + P * (m + 1) : ℕ) : ℝ) * (3 * ((y + P * (m + 1) : ℕ) : ℝ) + 1)) := by
    intro m
    dsimp [g]
    set a : ℝ := ((y + P * m : ℕ) : ℝ)
    set b : ℝ := ((y + 2 * 3 ^ n + P * m : ℕ) : ℝ)
    set c : ℝ := ((y + 4 * 3 ^ n + P * m : ℕ) : ℝ)
    set d : ℝ := ((y + P * (m + 1) : ℕ) : ℝ)
    have h3p : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
    have ha : 0 < a := by dsimp [a]; positivity
    have hab : a < b := by dsimp [a, b, P]; push_cast; linarith
    have hbc : b < c := by dsimp [b, c, P]; push_cast; linarith
    have hcd : c < d := by dsimp [c, d, P]; push_cast; linarith
    have h1 := hphi_lt a b ha hab
    have h2 := hphi_lt a c ha (hab.trans hbc)
    have h3 := hphi_lt b d (ha.trans hab) (hbc.trans hcd)
    have h4 := hphi_lt c d (ha.trans (hab.trans hbc)) hcd
    have hdiv1 : (1 / 2 : ℝ) / (b * (3 * b + 1)) = (1 / 2 : ℝ) * (1 / (b * (3 * b + 1))) := by ring
    have hdiv2 : (1 / 2 : ℝ) / (c * (3 * c + 1)) = (1 / 2 : ℝ) * (1 / (c * (3 * c + 1))) := by ring
    constructor <;> linarith
  have hblock : ∀ m : ℕ, (∑ r ∈ Finset.range P, f (P * m + r)) = g m := by
    intro m
    set Q := 3 ^ n
    have hQpos : 0 < Q := by positivity
    have h3odd : Q % 2 = 1 := by dsimp [Q]; rw [Nat.pow_mod]; simp
    have hPm_even : (P * m) % 2 = 0 := by
      have : P * m = 2 * (3 * 3 ^ n * m) := by dsimp [P]; ring
      rw [this]; omega
    have hsub : ({y, y + 2 * Q, y + 4 * Q} : Finset ℕ) ⊆ Finset.range P := by
      intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> exact Finset.mem_range.2 (by dsimp [P, Q]; omega)
    rw [← Finset.sum_subset hsub]
    · have hd0 : y ∉ ({y + 2 * Q, y + 4 * Q} : Finset ℕ) := by simp; omega
      have hd1 : y + 2 * Q ∉ ({y + 4 * Q} : Finset ℕ) := by simp; omega
      rw [Finset.sum_insert hd0, Finset.sum_insert hd1, Finset.sum_singleton]
      dsimp [f, g]
      have hm0 : (P * m + y) % 2 = 1 := by omega
      have hm1 : (P * m + (y + 2 * Q)) % 2 = 1 := by omega
      have hm2 : (P * m + (y + 4 * Q)) % 2 = 1 := by omega
      have hb0 : martBump n y (P * m + y) = 1 := by
        unfold martBump
        have h1 : (P * m + y) % 3 ^ (n + 1) = y % 3 ^ (n + 1) := by
          have : P * m + y = y + (2 * m) * 3 ^ (n + 1) := by dsimp [P]; rw [pow_succ]; ring
          rw [this, Nat.add_mul_mod_self_right]
        simp [h1]
      have hb1 : martBump n y (P * m + (y + 2 * Q)) = -(1 / 2 : ℝ) := by
        unfold martBump
        have h1 : (P * m + (y + 2 * Q)) % 3 ^ (n + 1) = (y + 2 * Q) % 3 ^ (n + 1) := by
          have : P * m + (y + 2 * Q) = (y + 2 * Q) + (2 * m) * 3 ^ (n + 1) := by dsimp [P, Q]; rw [pow_succ]; ring
          rw [this, Nat.add_mul_mod_self_right]
        have hlt1 : y + 2 * Q < 3 ^ (n + 1) := by dsimp [Q]; rw [pow_succ]; omega
        have hlt0 : y < 3 ^ (n + 1) := by rw [pow_succ]; omega
        have hne : (P * m + (y + 2 * Q)) % 3 ^ (n + 1) ≠ y % 3 ^ (n + 1) := by
          rw [h1, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt0]; omega
        have hmod : (P * m + (y + 2 * Q)) % 3 ^ n = y % 3 ^ n := by
          have : P * m + (y + 2 * Q) = y + (6 * m + 2) * 3 ^ n := by dsimp [P, Q]; ring
          rw [this, Nat.add_mul_mod_self_right]
        simp [hne, hmod]
      have hb2 : martBump n y (P * m + (y + 4 * Q)) = -(1 / 2 : ℝ) := by
        unfold martBump
        have h1 : (P * m + (y + 4 * Q)) % 3 ^ (n + 1) = (y + Q) % 3 ^ (n + 1) := by
          have : P * m + (y + 4 * Q) = (y + Q) + (2 * m + 1) * 3 ^ (n + 1) := by dsimp [P, Q]; rw [pow_succ]; ring
          rw [this, Nat.add_mul_mod_self_right]
        have hlt1 : y + Q < 3 ^ (n + 1) := by dsimp [Q]; rw [pow_succ]; omega
        have hlt0 : y < 3 ^ (n + 1) := by rw [pow_succ]; omega
        have hne : (P * m + (y + 4 * Q)) % 3 ^ (n + 1) ≠ y % 3 ^ (n + 1) := by
          rw [h1, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt0]; omega
        have hmod : (P * m + (y + 4 * Q)) % 3 ^ n = y % 3 ^ n := by
          have : P * m + (y + 4 * Q) = y + (6 * m + 4) * 3 ^ n := by dsimp [P, Q]; ring
          rw [this, Nat.add_mul_mod_self_right]
        simp [hne, hmod]
      simp only [hm0, hm1, hm2, ↓reduceIte, hb0, hb1, hb2]
      have he0 : P * m + y = y + P * m := by ring
      have he1 : P * m + (y + 2 * Q) = y + 2 * 3 ^ n + P * m := by dsimp [Q]; ring
      have he2 : P * m + (y + 4 * Q) = y + 4 * 3 ^ n + P * m := by dsimp [Q]; ring
      rw [he0, he1, he2]; ring
    · intro r hr hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hrlt : r < 6 * Q := Finset.mem_range.1 hr
      dsimp [f]
      split_ifs with hodd
      · have hrodd : r % 2 = 1 := by omega
        have hrmod : r % Q ≠ y := by
          intro heq
          have hqlt : r / Q < 6 := Nat.div_lt_of_lt_mul (by linarith)
          have hrdecomp : r = Q * (r / Q) + y := by rw [← heq]; exact (Nat.div_add_mod r Q).symm
          interval_cases hq : r / Q <;> omega
        have hmodn : (P * m + r) % Q ≠ y % Q := by
          have h1 : (P * m + r) % Q = r % Q := by
            have : P * m + r = r + (6 * m) * Q := by dsimp [P, Q]; ring
            rw [this, Nat.add_mul_mod_self_right]
          rw [h1, Nat.mod_eq_of_lt hylt]; exact hrmod
        have hmodn1 : (P * m + r) % 3 ^ (n + 1) ≠ y % 3 ^ (n + 1) := fun h => hmodn <| by
          rw [← Nat.mod_mod_of_dvd (P * m + r) (pow_dvd_pow 3 (Nat.le_succ n)),
              ← Nat.mod_mod_of_dvd y (pow_dvd_pow 3 (Nat.le_succ n)), h]
        unfold martBump; simp [Q, hmodn, hmodn1]
      · rfl
  have hpart : ∀ M : ℕ, (∑ x ∈ Finset.range (P * M), f x) = ∑ m ∈ Finset.range M, g m := by
    intro M
    induction M with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, hblock]
  have htend : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, g m) atTop (nhds (bumpDefect n y)) := by
    have hmul : Tendsto (fun M : ℕ => P * M) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨b, fun M hM => by nlinarith⟩
    have hsum : Tendsto (fun X : ℕ => ∑ x ∈ Finset.range X, f x) atTop (nhds (bumpDefect n y)) :=
      (summable_martBump_defect n y).hasSum.tendsto_sum_nat
    simpa only [Function.comp_def, hpart] using hsum.comp hmul
  constructor
  · have hge : ∀ M : ℕ, 1 ≤ M → g 0 ≤ ∑ m ∈ Finset.range M, g m := by
      intro M hM
      have h0 : 0 ∈ Finset.range M := Finset.mem_range.2 (by omega)
      exact Finset.single_le_sum (fun m _ => (hg_bounds m).1.le) h0
    have hle : g 0 ≤ bumpDefect n y :=
      ge_of_tendsto htend (eventually_atTop.2 ⟨1, hge⟩)
    exact (hg_bounds 0).1.trans_le hle
  · have hle : ∀ M : ℕ, ∑ m ∈ Finset.range M, g m ≤ 1 / ((y : ℝ) * (3 * (y : ℝ) + 1)) := by
      intro M
      calc ∑ m ∈ Finset.range M, g m
          ≤ ∑ m ∈ Finset.range M,
              (1 / (((y + P * m : ℕ) : ℝ) * (3 * ((y + P * m : ℕ) : ℝ) + 1)) -
               1 / (((y + P * (m + 1) : ℕ) : ℝ) * (3 * ((y + P * (m + 1) : ℕ) : ℝ) + 1))) :=
            Finset.sum_le_sum fun m _ => (hg_bounds m).2
        _ = 1 / ((y : ℝ) * (3 * (y : ℝ) + 1)) -
            1 / (((y + P * M : ℕ) : ℝ) * (3 * ((y + P * M : ℕ) : ℝ) + 1)) := by
            induction M with
            | zero => simp
            | succ k ih => rw [Finset.sum_range_succ, ih]; ring
        _ ≤ 1 / ((y : ℝ) * (3 * (y : ℝ) + 1)) := by
            have : (0 : ℝ) ≤ 1 / (((y + P * M : ℕ) : ℝ) * (3 * ((y + P * M : ℕ) : ℝ) + 1)) := by positivity
            linarith
    exact le_of_tendsto htend (Eventually.of_forall hle)

private lemma bumpDefect_div_bumpHarm_le (n y : ℕ) (hyo : y % 2 = 1) (hylt : y < 3 ^ n) :
    bumpDefect n y / bumpHarm n y ≤ 1 / (2 * (y : ℝ)) := by
  have hy0 : 0 < y := by omega
  have hA := bumpHarm_bounds n y hy0 hylt
  have hB := bumpDefect_bounds n y hyo hylt
  have hApos : 0 < bumpHarm n y := (by positivity : (0 : ℝ) < 2 / (3 * (y : ℝ))).trans_le hA.1
  calc bumpDefect n y / bumpHarm n y
      ≤ (1 / ((y : ℝ) * (3 * (y : ℝ) + 1))) / (2 / (3 * (y : ℝ))) :=
        div_le_div₀ (by positivity) hB.2 (by positivity) hA.1
    _ = 3 / (2 * (3 * (y : ℝ) + 1)) := by
        have hyr : (y : ℝ) ≠ 0 := by positivity
        field_simp [hyr]
    _ ≤ 1 / (2 * (y : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

private lemma twoVal_spec_37b {n : ℕ} (hn : 0 < n) :
    2 ^ twoVal n * (n / 2 ^ twoVal n) = n ∧ (n / 2 ^ twoVal n) % 2 = 1 := by
  have htwo : ∀ m : ℕ, 0 < m → twoVal (2 * m) = twoVal m + 1 := by
    intro m hm
    obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨2 * m - 1, by omega⟩
    rw [hk]; conv_lhs => unfold twoVal
    have hev : (k + 1) % 2 = 0 := by omega
    have hdiv : (k + 1) / 2 = m := by omega
    simp [hev, hdiv]
  have hodd : ∀ m : ℕ, m % 2 = 1 → twoVal m = 0 := by
    intro m hm
    cases m with
    | zero => omega
    | succ k =>
      unfold twoVal
      have hne : (k + 1) % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with hev | hmod1
    · set m := n / 2
      have hm_pos : 0 < m := by omega
      have hn_eq : n = 2 * m := by omega
      have htv : twoVal n = twoVal m + 1 := by rw [hn_eq]; exact htwo m hm_pos
      have ⟨h1, h2⟩ := ih m (by omega) hm_pos
      have hdiv : n / 2 ^ twoVal n = m / 2 ^ twoVal m := by
        rw [htv, pow_succ', hn_eq, Nat.mul_div_mul_left _ _ (by decide)]
      exact ⟨by rw [hdiv, htv, pow_succ', mul_assoc, h1, hn_eq], by rwa [hdiv]⟩
    · have htv : twoVal n = 0 := hodd n hmod1
      simp [htv, hmod1]

private lemma syr_and_val_of_eq {x v y : ℕ} (hyo : y % 2 = 1) (heq : 2 ^ v * y = 3 * x + 1) :
    syr x = y ∧ syrVal x = v := by
  have hspec : 2 ^ syrVal x * syr x = 3 * x + 1 ∧ syr x % 2 = 1 :=
    twoVal_spec_37b (Nat.succ_pos (3 * x))
  have hmul : 2 ^ syrVal x * syr x = 2 ^ v * y := hspec.1.trans heq.symm
  have hveq : syrVal x = v := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : 2 ^ (v - syrVal x) * y = syr x := by
        have h1 : 2 ^ v = 2 ^ syrVal x * 2 ^ (v - syrVal x) := by
          rw [← pow_add, Nat.add_sub_cancel' hlt.le]
        rw [h1, mul_assoc] at hmul
        exact (Nat.mul_left_cancel (by positivity) hmul).symm
      have h2dvd : 2 ∣ 2 ^ (v - syrVal x) := dvd_pow_self 2 (by omega)
      have hodd := hspec.2
      rw [← hsub] at hodd
      rcases h2dvd with ⟨c, hc⟩
      rw [hc, mul_assoc] at hodd
      omega
    · have hsub : 2 ^ (syrVal x - v) * syr x = y := by
        have h1 : 2 ^ syrVal x = 2 ^ v * 2 ^ (syrVal x - v) := by
          rw [← pow_add, Nat.add_sub_cancel' hgt.le]
        rw [h1, mul_assoc] at hmul
        exact Nat.mul_left_cancel (by positivity) hmul
      have h2dvd : 2 ∣ 2 ^ (syrVal x - v) := dvd_pow_self 2 (by omega)
      rw [← hsub] at hyo
      rcases h2dvd with ⟨c, hc⟩
      rw [hc, mul_assoc] at hyo
      omega
  rw [hveq] at hmul
  exact ⟨Nat.mul_left_cancel (by positivity) hmul, hveq⟩

private lemma syrOdd_succ_37b (x k : ℕ) : syrOdd x (k + 1) = syr (syrOdd x k) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change syrOdd (syr x) (k + 1) = syr (syrOdd (syr x) k)
    exact ih (syr x)

private lemma rDiscProd_div_eq_three_pow_div_two_pow {x y : ℕ} (hx : x % 2 = 1) :
    ∀ (k S : ℕ), syrOdd x k = y →
      (∑ i ∈ Finset.range k, syrVal (syrOdd x i)) = S →
      rDiscProd x k / (x : ℝ) = (3 : ℝ) ^ k / ((2 : ℝ) ^ S * (y : ℝ)) := by
  intro k
  induction k generalizing y with
  | zero =>
    intro S hy hS
    simp only [Finset.range_zero, Finset.sum_empty] at hS
    subst hS
    have hxy : x = y := by simpa [syrOdd, syrIter, syrCIter] using hy
    subst hxy
    simp [rDiscProd]
  | succ k ih =>
    intro S hy hS
    set z := syrOdd x k
    have hz_odd : z % 2 = 1 := by
      dsimp only [z]
      clear hy hS ih
      induction k with
      | zero => simpa [syrOdd, syrIter, syrCIter] using hx
      | succ m ihm =>
        rw [syrOdd_succ_37b]
        exact (twoVal_spec_37b (Nat.succ_pos _)).2
    have hsucc : syrOdd x (k + 1) = syr z := syrOdd_succ_37b x k
    have hyz : syr z = y := hsucc.symm.trans hy
    have hspec := twoVal_spec_37b (Nat.succ_pos (3 * z))
    have h2z : 2 ^ syrVal z * y = 3 * z + 1 := by rw [← hyz]; exact hspec.1
    have hSsplit : (∑ i ∈ Finset.range k, syrVal (syrOdd x i)) + syrVal z = S := by
      rw [← Finset.sum_range_succ]; exact hS
    have hih := ih (y := z) (∑ i ∈ Finset.range k, syrVal (syrOdd x i)) rfl rfl
    have hprod : rDiscProd x (k + 1) = rDiscProd x k * rDisc z := by
      unfold rDiscProd; rw [Finset.prod_range_succ]
    rw [hprod, mul_div_right_comm, hih]
    unfold rDisc
    have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
    have hypos : (0 : ℝ) < (y : ℝ) := by
      have : y % 2 = 1 := by rw [← hyz]; exact hspec.2
      exact_mod_cast (show 0 < y by omega)
    have h2zr : (2 : ℝ) ^ syrVal z * (y : ℝ) = 3 * (z : ℝ) + 1 := by exact_mod_cast h2z
    rw [← h2zr, ← hSsplit, pow_succ, pow_add]
    field_simp [hzpos.ne', hypos.ne']

/-- **Pillar 3A.1 — Certified 10-Term Lower Bound `1 / 10 ≤ syrDensity 13 1`:**
Direct kernel verification via Wave 35A's `syrRecip_eq_tsum_preimages` on the ten explicit
ancestors `{1, 3, 7, 9, 39, 5, 11, 15, 19, 25}` reaching `1` within 13 Syracuse steps. -/
theorem syrDensity_thirteen_one_ge_one_tenth :
    (1 / 10 : ℝ) ≤ syrDensity 13 1 := by
  have hsum := syrRecip_eq_tsum_preimages 13 (y := 1) (by norm_num)
  simp only [Nat.cast_one, div_one] at hsum
  set S : Finset ℕ := {1, 3, 7, 9, 39, 5, 11, 15, 19, 25}
  have hle : ∑ x ∈ S,
      (if x % 2 = 1 ∧ syrOdd x 13 = 1 then rDiscProd x 13 / (x : ℝ) else 0) ≤
      syrDensity 13 1 :=
    sum_le_hasSum S (fun x _ => by
      split_ifs
      · unfold rDiscProd
        have hprod : 0 ≤ ∏ i ∈ Finset.range 13, rDisc (syrOdd x i) :=
          Finset.prod_nonneg fun i _ => by unfold rDisc; positivity
        exact div_nonneg hprod (Nat.cast_nonneg _)
      · exact le_rfl) hsum
  -- Exact one-step transitions for the 20 visited odd vertices
  have t1 : syr 1 = 1 ∧ syrVal 1 = 2 := syr_and_val_of_eq (by norm_num) (by norm_num)
  have t3 : syr 3 = 5 ∧ syrVal 3 = 1 := syr_and_val_of_eq (by norm_num) (by norm_num)
  have t5 : syr 5 = 1 ∧ syrVal 5 = 4 := syr_and_val_of_eq (by norm_num) (by norm_num)
  have t7 : syr 7 = 11 ∧ syrVal 7 = 1 := syr_and_val_of_eq (by norm_num) (by norm_num)
  have t9 : syr 9 = 7 ∧ syrVal 9 = 2 := syr_and_val_of_eq (by norm_num) (by norm_num)
  have t11 : syr 11 = 17 ∧ syrVal 11 = 1 := syr_and_val_of_eq (by norm_num) (by norm_num)
  have t13 : syr 13 = 5 ∧ syrVal 13 = 3 := syr_and_val_of_eq (by norm_num) (by norm_num)
  have t15 : syr 15 = 23 ∧ syrVal 15 = 1 := syr_and_val_of_eq (by norm_num) (by norm_num)
  have t17 : syr 17 = 13 ∧ syrVal 17 = 2 := syr_and_val_of_eq (by norm_num) (by norm_num)
  have t19 : syr 19 = 29 ∧ syrVal 19 = 1 := syr_and_val_of_eq (by norm_num) (by norm_num)
  have t23 : syr 23 = 35 ∧ syrVal 23 = 1 := syr_and_val_of_eq (by norm_num) (by norm_num)
  have t25 : syr 25 = 19 ∧ syrVal 25 = 2 := syr_and_val_of_eq (by norm_num) (by norm_num)
  have t29 : syr 29 = 11 ∧ syrVal 29 = 3 := syr_and_val_of_eq (by norm_num) (by norm_num)
  have t35 : syr 35 = 53 ∧ syrVal 35 = 1 := syr_and_val_of_eq (by norm_num) (by norm_num)
  have t39 : syr 39 = 59 ∧ syrVal 39 = 1 := syr_and_val_of_eq (by norm_num) (by norm_num)
  have t53 : syr 53 = 5 ∧ syrVal 53 = 5 := syr_and_val_of_eq (by norm_num) (by norm_num)
  have t59 : syr 59 = 89 ∧ syrVal 59 = 1 := syr_and_val_of_eq (by norm_num) (by norm_num)
  have t67 : syr 67 = 101 ∧ syrVal 67 = 1 := syr_and_val_of_eq (by norm_num) (by norm_num)
  have t89 : syr 89 = 67 ∧ syrVal 89 = 2 := syr_and_val_of_eq (by norm_num) (by norm_num)
  have t101 : syr 101 = 19 ∧ syrVal 101 = 4 := syr_and_val_of_eq (by norm_num) (by norm_num)
  have hstep : ∀ x k, syrOdd x (k + 1) = syr (syrOdd x k) := syrOdd_succ_37b
  have hzero : ∀ x, syrOdd x 0 = x := fun x => rfl
  -- Helper: once an orbit hits `1` at step `k ≤ 13`, it stays at `1` with valuation `2`
  have h1stay : ∀ m, syrOdd 1 m = 1 := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [hstep, ih, t1.1]
  have hshift : ∀ x a b, syrOdd x (a + b) = syrOdd (syrOdd x a) b := fun x a b => by
    induction b with
    | zero => rfl
    | succ b ih => rw [← Nat.add_assoc, hstep, ih, hstep]
  have heval : ∀ (x Sval : ℕ), x % 2 = 1 → syrOdd x 13 = 1 →
      (∑ i ∈ Finset.range 13, syrVal (syrOdd x i)) = Sval →
      (if x % 2 = 1 ∧ syrOdd x 13 = 1 then rDiscProd x 13 / (x : ℝ) else 0) =
        (3 : ℝ) ^ 13 / (2 : ℝ) ^ Sval := by
    intro x Sval hxo h13 hSval
    simp only [hxo, h13, and_self, ↓reduceIte]
    have h := rDiscProd_div_eq_three_pow_div_two_pow hxo 13 Sval h13 hSval
    simpa using h
  have hv1 := heval 1 26 (by norm_num) (h1stay 13) (by simp [h1stay, t1.2])
  have hv5 : (if 5 % 2 = 1 ∧ syrOdd 5 13 = 1 then rDiscProd 5 13 / ((5 : ℕ) : ℝ) else 0) = (3 : ℝ) ^ 13 / (2 : ℝ) ^ 28 := by
    have h1 : syrOdd 5 1 = 1 := by rw [hstep, hzero, t5.1]
    have hall : ∀ k, 1 ≤ k → syrOdd 5 k = 1 := fun k hk => by
      have : k = 1 + (k - 1) := by omega
      rw [this, hshift, h1, h1stay]
    refine heval 5 28 (by norm_num) (hall 13 (by norm_num)) ?_
    simp [Finset.sum_range_succ, hzero, hall, t5.2, t1.2]
  have hv3 : (if 3 % 2 = 1 ∧ syrOdd 3 13 = 1 then rDiscProd 3 13 / ((3 : ℕ) : ℝ) else 0) = (3 : ℝ) ^ 13 / (2 : ℝ) ^ 27 := by
    have h1 : syrOdd 3 1 = 5 := by rw [hstep, hzero, t3.1]
    have h2 : syrOdd 3 2 = 1 := by rw [hstep, h1, t5.1]
    have hall : ∀ k, 2 ≤ k → syrOdd 3 k = 1 := fun k hk => by
      have : k = 2 + (k - 2) := by omega
      rw [this, hshift, h2, h1stay]
    refine heval 3 27 (by norm_num) (hall 13 (by norm_num)) ?_
    simp [Finset.sum_range_succ, hzero, h1, hall, t3.2, t5.2, t1.2]
  have hv11 : (if 11 % 2 = 1 ∧ syrOdd 11 13 = 1 then rDiscProd 11 13 / ((11 : ℕ) : ℝ) else 0) = (3 : ℝ) ^ 13 / (2 : ℝ) ^ 28 := by
    have h1 : syrOdd 11 1 = 17 := by rw [hstep, hzero, t11.1]
    have h2 : syrOdd 11 2 = 13 := by rw [hstep, h1, t17.1]
    have h3 : syrOdd 11 3 = 5 := by rw [hstep, h2, t13.1]
    have h4 : syrOdd 11 4 = 1 := by rw [hstep, h3, t5.1]
    have hall : ∀ k, 4 ≤ k → syrOdd 11 k = 1 := fun k hk => by
      have : k = 4 + (k - 4) := by omega
      rw [this, hshift, h4, h1stay]
    refine heval 11 28 (by norm_num) (hall 13 (by norm_num)) ?_
    simp [Finset.sum_range_succ, hzero, h1, h2, h3, hall, t11.2, t17.2, t13.2, t5.2, t1.2]
  have hv7 : (if 7 % 2 = 1 ∧ syrOdd 7 13 = 1 then rDiscProd 7 13 / ((7 : ℕ) : ℝ) else 0) = (3 : ℝ) ^ 13 / (2 : ℝ) ^ 27 := by
    have h1 : syrOdd 7 1 = 11 := by rw [hstep, hzero, t7.1]
    have h2 : syrOdd 7 2 = 17 := by rw [hstep, h1, t11.1]
    have h3 : syrOdd 7 3 = 13 := by rw [hstep, h2, t17.1]
    have h4 : syrOdd 7 4 = 5 := by rw [hstep, h3, t13.1]
    have h5 : syrOdd 7 5 = 1 := by rw [hstep, h4, t5.1]
    have hall : ∀ k, 5 ≤ k → syrOdd 7 k = 1 := fun k hk => by
      have : k = 5 + (k - 5) := by omega
      rw [this, hshift, h5, h1stay]
    refine heval 7 27 (by norm_num) (hall 13 (by norm_num)) ?_
    simp [Finset.sum_range_succ, hzero, h1, h2, h3, h4, hall, t7.2, t11.2, t17.2, t13.2, t5.2, t1.2]
  have hv9 : (if 9 % 2 = 1 ∧ syrOdd 9 13 = 1 then rDiscProd 9 13 / ((9 : ℕ) : ℝ) else 0) = (3 : ℝ) ^ 13 / (2 : ℝ) ^ 27 := by
    have h1 : syrOdd 9 1 = 7 := by rw [hstep, hzero, t9.1]
    have h2 : syrOdd 9 2 = 11 := by rw [hstep, h1, t7.1]
    have h3 : syrOdd 9 3 = 17 := by rw [hstep, h2, t11.1]
    have h4 : syrOdd 9 4 = 13 := by rw [hstep, h3, t17.1]
    have h5 : syrOdd 9 5 = 5 := by rw [hstep, h4, t13.1]
    have h6 : syrOdd 9 6 = 1 := by rw [hstep, h5, t5.1]
    have hall : ∀ k, 6 ≤ k → syrOdd 9 k = 1 := fun k hk => by
      have : k = 6 + (k - 6) := by omega
      rw [this, hshift, h6, h1stay]
    refine heval 9 27 (by norm_num) (hall 13 (by norm_num)) ?_
    simp [Finset.sum_range_succ, hzero, h1, h2, h3, h4, h5, hall, t9.2, t7.2, t11.2, t17.2, t13.2, t5.2, t1.2]
  have hv15 : (if 15 % 2 = 1 ∧ syrOdd 15 13 = 1 then rDiscProd 15 13 / ((15 : ℕ) : ℝ) else 0) = (3 : ℝ) ^ 13 / (2 : ℝ) ^ 28 := by
    have h1 : syrOdd 15 1 = 23 := by rw [hstep, hzero, t15.1]
    have h2 : syrOdd 15 2 = 35 := by rw [hstep, h1, t23.1]
    have h3 : syrOdd 15 3 = 53 := by rw [hstep, h2, t35.1]
    have h4 : syrOdd 15 4 = 5 := by rw [hstep, h3, t53.1]
    have h5 : syrOdd 15 5 = 1 := by rw [hstep, h4, t5.1]
    have hall : ∀ k, 5 ≤ k → syrOdd 15 k = 1 := fun k hk => by
      have : k = 5 + (k - 5) := by omega
      rw [this, hshift, h5, h1stay]
    refine heval 15 28 (by norm_num) (hall 13 (by norm_num)) ?_
    simp [Finset.sum_range_succ, hzero, h1, h2, h3, h4, hall, t15.2, t23.2, t35.2, t53.2, t5.2, t1.2]
  have hv19 : (if 19 % 2 = 1 ∧ syrOdd 19 13 = 1 then rDiscProd 19 13 / ((19 : ℕ) : ℝ) else 0) = (3 : ℝ) ^ 13 / (2 : ℝ) ^ 28 := by
    have h1 : syrOdd 19 1 = 29 := by rw [hstep, hzero, t19.1]
    have h2 : syrOdd 19 2 = 11 := by rw [hstep, h1, t29.1]
    have h3 : syrOdd 19 3 = 17 := by rw [hstep, h2, t11.1]
    have h4 : syrOdd 19 4 = 13 := by rw [hstep, h3, t17.1]
    have h5 : syrOdd 19 5 = 5 := by rw [hstep, h4, t13.1]
    have h6 : syrOdd 19 6 = 1 := by rw [hstep, h5, t5.1]
    have hall : ∀ k, 6 ≤ k → syrOdd 19 k = 1 := fun k hk => by
      have : k = 6 + (k - 6) := by omega
      rw [this, hshift, h6, h1stay]
    refine heval 19 28 (by norm_num) (hall 13 (by norm_num)) ?_
    simp [Finset.sum_range_succ, hzero, h1, h2, h3, h4, h5, hall, t19.2, t29.2, t11.2, t17.2, t13.2, t5.2, t1.2]
  have hv25 : (if 25 % 2 = 1 ∧ syrOdd 25 13 = 1 then rDiscProd 25 13 / ((25 : ℕ) : ℝ) else 0) = (3 : ℝ) ^ 13 / (2 : ℝ) ^ 28 := by
    have h1 : syrOdd 25 1 = 19 := by rw [hstep, hzero, t25.1]
    have h2 : syrOdd 25 2 = 29 := by rw [hstep, h1, t19.1]
    have h3 : syrOdd 25 3 = 11 := by rw [hstep, h2, t29.1]
    have h4 : syrOdd 25 4 = 17 := by rw [hstep, h3, t11.1]
    have h5 : syrOdd 25 5 = 13 := by rw [hstep, h4, t17.1]
    have h6 : syrOdd 25 6 = 5 := by rw [hstep, h5, t13.1]
    have h7 : syrOdd 25 7 = 1 := by rw [hstep, h6, t5.1]
    have hall : ∀ k, 7 ≤ k → syrOdd 25 k = 1 := fun k hk => by
      have : k = 7 + (k - 7) := by omega
      rw [this, hshift, h7, h1stay]
    refine heval 25 28 (by norm_num) (hall 13 (by norm_num)) ?_
    simp [Finset.sum_range_succ, hzero, h1, h2, h3, h4, h5, h6, hall, t25.2, t19.2, t29.2, t11.2, t17.2, t13.2, t5.2, t1.2]
  have hv39 : (if 39 % 2 = 1 ∧ syrOdd 39 13 = 1 then rDiscProd 39 13 / ((39 : ℕ) : ℝ) else 0) = (3 : ℝ) ^ 13 / (2 : ℝ) ^ 27 := by
    have h1 : syrOdd 39 1 = 59 := by rw [hstep, hzero, t39.1]
    have h2 : syrOdd 39 2 = 89 := by rw [hstep, h1, t59.1]
    have h3 : syrOdd 39 3 = 67 := by rw [hstep, h2, t89.1]
    have h4 : syrOdd 39 4 = 101 := by rw [hstep, h3, t67.1]
    have h5 : syrOdd 39 5 = 19 := by rw [hstep, h4, t101.1]
    have h6 : syrOdd 39 6 = 29 := by rw [hstep, h5, t19.1]
    have h7 : syrOdd 39 7 = 11 := by rw [hstep, h6, t29.1]
    have h8 : syrOdd 39 8 = 17 := by rw [hstep, h7, t11.1]
    have h9 : syrOdd 39 9 = 13 := by rw [hstep, h8, t17.1]
    have h10 : syrOdd 39 10 = 5 := by rw [hstep, h9, t13.1]
    have h11 : syrOdd 39 11 = 1 := by rw [hstep, h10, t5.1]
    have hall : ∀ k, 11 ≤ k → syrOdd 39 k = 1 := fun k hk => by
      have : k = 11 + (k - 11) := by omega
      rw [this, hshift, h11, h1stay]
    refine heval 39 27 (by norm_num) (hall 13 (by norm_num)) ?_
    simp [Finset.sum_range_succ, hzero, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hall,
      t39.2, t59.2, t89.2, t67.2, t101.2, t19.2, t29.2, t11.2, t17.2, t13.2, t5.2, t1.2]
  have hSsum : (∑ x ∈ S, if x % 2 = 1 ∧ syrOdd x 13 = 1 then rDiscProd x 13 / (x : ℝ) else 0) =
      (17 : ℝ) * (3 : ℝ) ^ 13 / (2 : ℝ) ^ 28 := by
    dsimp only [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hv1, hv3, hv7, hv9, hv39, hv5, hv11, hv15, hv19, hv25]
    norm_num
  have h10 : (1 / 10 : ℝ) ≤ (17 : ℝ) * (3 : ℝ) ^ 13 / (2 : ℝ) ^ 28 := by norm_num
  linarith

/-- Prefix-free base-3 code using 3 ternary digits per binary bit + terminator digit `2`:
gives pairwise disjoint `3`-adic cylinders with cubic lower bound and quintic upper bound. -/
def code27 : ℕ → ℕ × ℕ
  | 0 => (2, 1)
  | j + 1 =>
    let p := code27 (j / 2)
    (j % 2 + 27 * p.1, p.2 + 3)

private lemma code27_lt_pow (j : ℕ) : (code27 j).1 < 3 ^ (code27 j).2 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    cases j with
    | zero => simp [code27]
    | succ k =>
      have hk : k / 2 < k + 1 := by omega
      have hih := ih (k / 2) hk
      simp only [code27]
      have hpow : 3 ^ ((code27 (k / 2)).2 + 3) = 27 * 3 ^ (code27 (k / 2)).2 := by
        rw [pow_add]; ring
      rw [hpow]
      omega

private lemma code27_len_le (j : ℕ) : (code27 j).2 ≤ 3 * j + 1 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    cases j with
    | zero => simp [code27]
    | succ k =>
      have hk : k / 2 < k + 1 := by omega
      have hih := ih (k / 2) hk
      simp only [code27]
      omega

private lemma code27_bounds (j : ℕ) :
    (j + 1) ^ 3 ≤ 8 * (code27 j).1 ∧ (code27 j).1 ≤ 3 * (j + 1) ^ 5 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    cases j with
    | zero => simp [code27]
    | succ k =>
      have hk : k / 2 < k + 1 := by omega
      have hih := ih (k / 2) hk
      simp only [code27]
      set q := k / 2
      have hkq : k + 2 ≤ 2 * (q + 1) + 1 := by omega
      have hkq_lo : 2 * q + 1 ≤ k + 1 := by omega
      have heq3 : (k + 1 + 1) ^ 3 = (k + 2) ^ 3 := by ring
      have heq5 : (k + 1 + 1) ^ 5 = (k + 2) ^ 5 := by ring
      rw [heq3, heq5]
      constructor
      · have hcube : (k + 2) ^ 3 ≤ 27 * (q + 1) ^ 3 := by
          have h1 : k + 2 ≤ 3 * (q + 1) := by omega
          calc (k + 2) ^ 3 ≤ (3 * (q + 1)) ^ 3 := Nat.pow_le_pow_left h1 3
            _ = 27 * (q + 1) ^ 3 := by ring
        have hmul : 27 * (q + 1) ^ 3 ≤ 27 * (8 * (code27 q).1) := Nat.mul_le_mul_left 27 hih.1
        omega
      · have h2 : 2 * (q + 1) ≤ k + 2 := by omega
        have hpow5 : 32 * (q + 1) ^ 5 ≤ (k + 2) ^ 5 := by
          calc 32 * (q + 1) ^ 5 = (2 * (q + 1)) ^ 5 := by ring
            _ ≤ (k + 2) ^ 5 := Nat.pow_le_pow_left h2 5
        have hqpos : 1 ≤ (q + 1) ^ 5 := Nat.one_le_pow 5 (q + 1) (by omega)
        have hbit : k % 2 ≤ 1 := by omega
        nlinarith [hih.2]

private lemma code27_prefix_free {i j : ℕ} (hij : i ≠ j) :
    (code27 i).1 % 3 ^ min (code27 i).2 (code27 j).2 ≠
    (code27 j).1 % 3 ^ min (code27 i).2 (code27 j).2 := by
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ k =>
        simp only [code27]
        have hmin : min 1 ((code27 (k / 2)).2 + 3) = 1 := by omega
        rw [hmin, pow_one]
        omega
    | succ a =>
      cases j with
      | zero =>
        simp only [code27]
        have hmin : min ((code27 (a / 2)).2 + 3) 1 = 1 := by omega
        rw [hmin, pow_one]
        omega
      | succ b =>
        intro heq
        simp only [code27] at heq
        have hmin : min ((code27 (a / 2)).2 + 3) ((code27 (b / 2)).2 + 3) =
            min (code27 (a / 2)).2 (code27 (b / 2)).2 + 3 := by omega
        rw [hmin, pow_add] at heq
        have h27 : (3 : ℕ) ^ 3 = 27 := by norm_num
        rw [h27] at heq
        have hmod27 : (a % 2 + 27 * (code27 (a / 2)).1) % 27 =
            (b % 2 + 27 * (code27 (b / 2)).1) % 27 := by
          have hdvd : 27 ∣ 3 ^ min (code27 (a / 2)).2 (code27 (b / 2)).2 * 27 := dvd_mul_left 27 _
          rw [← Nat.mod_mod_of_dvd _ hdvd, heq, Nat.mod_mod_of_dvd _ hdvd]
        have hbit : a % 2 = b % 2 := by omega
        have hdiv : (code27 (a / 2)).1 % 3 ^ min (code27 (a / 2)).2 (code27 (b / 2)).2 =
            (code27 (b / 2)).1 % 3 ^ min (code27 (a / 2)).2 (code27 (b / 2)).2 := by
          have hmul_eq :
              (a % 2 + 27 * (code27 (a / 2)).1) / 27 % 3 ^ min (code27 (a / 2)).2 (code27 (b / 2)).2 =
              (b % 2 + 27 * (code27 (b / 2)).1) / 27 % 3 ^ min (code27 (a / 2)).2 (code27 (b / 2)).2 := by
            have hd1 : ∀ u m : ℕ, (u / 27) % m = (u % (m * 27)) / 27 := by
              intro u m
              rw [mul_comm, Nat.mod_mul_right_div_self]
            rw [hd1, hd1, heq]
          have ha_div : (a % 2 + 27 * (code27 (a / 2)).1) / 27 = (code27 (a / 2)).1 := by omega
          have hb_div : (b % 2 + 27 * (code27 (b / 2)).1) / 27 = (code27 (b / 2)).1 := by omega
          rw [ha_div, hb_div] at hmul_eq
          exact hmul_eq
        have hne_half : a / 2 ≠ b / 2 := fun h => hij (by omega)
        exact ih (a / 2) (by omega) hne_half hdiv

/-- Target odd residues `y_0 = 1`, `y_{j+1} = 5 + 2 · 3^{13} · (code27 j).1` for the Test 18
ternary-martingale countermodel. -/
def targetY : ℕ → ℕ
  | 0 => 1
  | j + 1 => 5 + 2 * 3 ^ 13 * (code27 j).1

private lemma targetY_odd (j : ℕ) : targetY j % 2 = 1 := by
  cases j with
  | zero => simp [targetY]
  | succ k => simp [targetY]; omega

private lemma targetY_pos (j : ℕ) : 0 < targetY j := by
  have := targetY_odd j; omega

private lemma targetY_succ_mod_thirteen (j : ℕ) : targetY (j + 1) % 3 ^ 13 = 5 := by
  change (5 + 2 * 3 ^ 13 * (code27 j).1) % 3 ^ 13 = 5
  have : 5 + 2 * 3 ^ 13 * (code27 j).1 = 5 + (2 * (code27 j).1) * 3 ^ 13 := by ring
  rw [this, Nat.add_mul_mod_self_right]
  decide

private lemma targetY_succ_bounds (j : ℕ) :
    3 ^ 13 * (j + 1) ^ 3 ≤ 4 * targetY (j + 1) ∧
    targetY (j + 1) ≤ 7 * 3 ^ 13 * (j + 1) ^ 5 ∧
    targetY (j + 1) < 3 ^ (14 + (code27 j).2) := by
  have hb := code27_bounds j
  have hlt := code27_lt_pow j
  unfold targetY
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · have h1 : 1 ≤ (j + 1) ^ 5 := Nat.one_le_pow 5 (j + 1) (by omega)
    nlinarith
  · have hpow : 3 ^ (14 + (code27 j).2) = 3 * 3 ^ 13 * 3 ^ (code27 j).2 := by
      rw [pow_add]; ring
    rw [hpow]
    have h1 : 1 ≤ 3 ^ (code27 j).2 := Nat.one_le_pow _ 3 (by norm_num)
    nlinarith

private lemma targetY_succ_disjoint {i j : ℕ} (hij : i ≠ j) :
    targetY (i + 1) % 3 ^ (13 + min (code27 i).2 (code27 j).2) ≠
    targetY (j + 1) % 3 ^ (13 + min (code27 i).2 (code27 j).2) := by
  intro heq
  set m := min (code27 i).2 (code27 j).2
  have hdiv : ∀ k : ℕ, (targetY (k + 1) % 3 ^ (13 + m)) / 3 ^ 13 = (2 * (code27 k).1) % 3 ^ m := by
    intro k
    change (5 + 2 * 3 ^ 13 * (code27 k).1) % 3 ^ (13 + m) / 3 ^ 13 = (2 * (code27 k).1) % 3 ^ m
    rw [pow_add, Nat.mod_mul_right_div_self]
    have hq : (5 + 2 * 3 ^ 13 * (code27 k).1) / 3 ^ 13 = 2 * (code27 k).1 := by
      have : 5 + 2 * 3 ^ 13 * (code27 k).1 = 5 + (2 * (code27 k).1) * 3 ^ 13 := by ring
      rw [this, Nat.add_mul_div_right _ _ (by positivity)]
      have : 5 / 3 ^ 13 = 0 := by decide
      omega
    rw [hq]
  have h2eq : (2 * (code27 i).1) % 3 ^ m = (2 * (code27 j).1) % 3 ^ m := by
    rw [← hdiv i, ← hdiv j, heq]
  have hmod : 2 * (code27 i).1 ≡ 2 * (code27 j).1 [MOD 3 ^ m] := h2eq
  have hcop : Nat.Coprime 2 (3 ^ m) := (by decide : Nat.Coprime 2 3).pow_right m
  have hcancel : (code27 i).1 ≡ (code27 j).1 [MOD 3 ^ m] :=
    Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
  exact code27_prefix_free hij hcancel

private lemma syrDensity_periodic (n x : ℕ) : syrDensity n (x + 3 ^ n) = syrDensity n x := by
  unfold syrDensity
  have hcast : ((x + 3 ^ n : ℕ) : ZMod (3 ^ n)) = (x : ZMod (3 ^ n)) := by simp
  rw [hcast]

private lemma syrDensity_haar_mean_one (n : ℕ) :
    (∑ r ∈ Finset.range (3 ^ n), syrDensity n r) / (3 ^ n : ℝ) = 1 := by
  have hsum : ∑ r ∈ Finset.range (3 ^ n), syrDensity n r = (3 : ℝ) ^ n := by
    have hbij : ∑ r ∈ Finset.range (3 ^ n), syrDensity n r =
        ∑ z : ZMod (3 ^ n), syrDensityMod n z := by
      have hcard : 0 < 3 ^ n := by positivity
      refine (Finset.sum_bij (fun r _ => (r : ZMod (3 ^ n))) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_)
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 : r₁ < 3 ^ n := Finset.mem_range.1 hr₁
        have h2 : r₂ < 3 ^ n := Finset.mem_range.1 hr₂
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1, ZMod.val_natCast, Nat.mod_eq_of_lt h2] at hv
        exact hv
      · intro z _
        exact ⟨z.val, Finset.mem_range.2 z.val_lt, ZMod.natCast_zmod_val z⟩
      · intro r _; rfl
    rw [hbij]
    unfold syrDensityMod
    rw [← Finset.mul_sum, Collatz.Theory.syrLaw_sum_one n, mul_one]
  rw [hsum, div_self (by positivity)]

private lemma syrDensity_martingale (n x : ℕ) :
    (syrDensity (n + 1) x + syrDensity (n + 1) (x + 3 ^ n) + syrDensity (n + 1) (x + 2 * 3 ^ n)) / 3 =
      syrDensity n x := by
  have hproj := Collatz.Theory.syrLaw_proj n (x : ZMod (3 ^ n))
  have hfiber : Finset.univ.filter (fun y : ZMod (3 ^ (n + 1)) => Collatz.Theory.syrProj n y = (x : ZMod (3 ^ n))) =
      {((x : ℕ) : ZMod (3 ^ (n + 1))), ((x + 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))),
       ((x + 2 * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1)))} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    have hproj_val : ∀ z : ZMod (3 ^ (n + 1)), Collatz.Theory.syrProj n z = (z.val : ZMod (3 ^ n)) := by
      intro z
      unfold Collatz.Theory.syrProj
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    constructor
    · intro hy
      rw [hproj_val] at hy
      have hmod : y.val % 3 ^ n = x % 3 ^ n := by
        have hv := congrArg ZMod.val hy
        rw [ZMod.val_natCast, ZMod.val_natCast] at hv
        exact hv
      have hxlt : x % 3 ^ n < 3 ^ n := Nat.mod_lt x (by positivity)
      have hylt : y.val < 3 ^ (n + 1) := y.val_lt
      have hq3 : y.val / 3 ^ n < 3 := by
        have : y.val < 3 ^ n * 3 := by simpa [pow_succ] using hylt
        exact Nat.div_lt_of_lt_mul (by linarith)
      have hydecomp : y.val = y.val / 3 ^ n * 3 ^ n + x % 3 ^ n := by
        rw [← hmod]; linarith [Nat.div_add_mod y.val (3 ^ n)]
      have hqx : x % 3 ^ (n + 1) / 3 ^ n < 3 := by
        have : x % 3 ^ (n + 1) < 3 ^ n * 3 := by
          simpa [pow_succ] using Nat.mod_lt x (by positivity : 0 < 3 ^ (n + 1))
        exact Nat.div_lt_of_lt_mul (by linarith)
      have hxdecomp : x % 3 ^ (n + 1) = (x % 3 ^ (n + 1) / 3 ^ n) * 3 ^ n + x % 3 ^ n := by
        have hsub : (x % 3 ^ (n + 1)) % 3 ^ n = x % 3 ^ n :=
          Nat.mod_mod_of_dvd x (pow_dvd_pow 3 (Nat.le_succ n))
        linarith [Nat.div_add_mod (x % 3 ^ (n + 1)) (3 ^ n)]
      have hcast_eq : ∀ a : ℕ, ((x + a * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) =
          (((x % 3 ^ (n + 1) / 3 ^ n + a) % 3 * 3 ^ n + x % 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) := by
        intro a
        rw [ZMod.natCast_eq_natCast_iff]
        have h1 : x + a * 3 ^ n ≡ x % 3 ^ (n + 1) + a * 3 ^ n [MOD 3 ^ (n + 1)] :=
          (Nat.mod_modEq x (3 ^ (n + 1))).symm.add_right (a * 3 ^ n)
        rw [hxdecomp] at h1
        have h2 : (x % 3 ^ (n + 1) / 3 ^ n) * 3 ^ n + x % 3 ^ n + a * 3 ^ n =
            (x % 3 ^ (n + 1) / 3 ^ n + a) * 3 ^ n + x % 3 ^ n := by ring
        rw [h2] at h1
        have h3 : (x % 3 ^ (n + 1) / 3 ^ n + a) * 3 ^ n ≡
            ((x % 3 ^ (n + 1) / 3 ^ n + a) % 3) * 3 ^ n [MOD 3 ^ (n + 1)] := by
          have hm : (x % 3 ^ (n + 1) / 3 ^ n + a) ≡ (x % 3 ^ (n + 1) / 3 ^ n + a) % 3 [MOD 3] :=
            (Nat.mod_modEq _ 3).symm
          have hm' := Nat.ModEq.mul_right' (3 ^ n) hm
          simpa [pow_succ'] using hm'
        exact h1.trans (h3.add_right (x % 3 ^ n))
      have h0 : ((x : ℕ) : ZMod (3 ^ (n + 1))) =
          (((x % 3 ^ (n + 1) / 3 ^ n + 0) % 3 * 3 ^ n + x % 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) := by
        simpa using hcast_eq 0
      have h1 : ((x + 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) =
          (((x % 3 ^ (n + 1) / 3 ^ n + 1) % 3 * 3 ^ n + x % 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) := by
        simpa using hcast_eq 1
      have h2 : ((x + 2 * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) =
          (((x % 3 ^ (n + 1) / 3 ^ n + 2) % 3 * 3 ^ n + x % 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) := by
        simpa using hcast_eq 2
      have hy_cast : y = ((y.val / 3 ^ n * 3 ^ n + x % 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) := by
        rw [← hydecomp, ZMod.natCast_zmod_val]
      rw [hy_cast, h0, h1, h2]
      set qy := y.val / 3 ^ n
      set qx := x % 3 ^ (n + 1) / 3 ^ n
      interval_cases qy <;> interval_cases qx <;> simp
    · rintro (rfl | rfl | rfl)
      · unfold Collatz.Theory.syrProj; rw [ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow 3 (Nat.le_succ n))]
      · unfold Collatz.Theory.syrProj
        rw [ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow 3 (Nat.le_succ n))]
        simp
      · unfold Collatz.Theory.syrProj
        rw [ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow 3 (Nat.le_succ n))]
        simp
  have hsum_eq : (∑ y : ZMod (3 ^ (n + 1)),
      if Collatz.Theory.syrProj n y = (x : ZMod (3 ^ n)) then Collatz.Theory.syrLaw (n + 1) y else 0) =
      Collatz.Theory.syrLaw (n + 1) (x : ZMod (3 ^ (n + 1))) +
      Collatz.Theory.syrLaw (n + 1) ((x + 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) +
      Collatz.Theory.syrLaw (n + 1) ((x + 2 * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) := by
    rw [← Finset.sum_filter, hfiber]
    have hd01 : ((x : ℕ) : ZMod (3 ^ (n + 1))) ≠ ((x + 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) := by
      intro h
      have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).1 h
      have hlt : 0 < 3 ^ n := by positivity
      have hmod' : (x + 0) % 3 ^ (n + 1) = (x + 3 ^ n) % 3 ^ (n + 1) := hmod
      have hsub : 3 ^ (n + 1) ∣ 3 ^ n := by
        have := (Nat.modEq_iff_dvd' (by omega : x ≤ x + 3 ^ n)).1 hmod
        simpa using this
      have := Nat.le_of_dvd (by positivity) hsub
      rw [pow_succ] at this; omega
    have hd02 : ((x : ℕ) : ZMod (3 ^ (n + 1))) ≠ ((x + 2 * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) := by
      intro h
      have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).1 h
      have hsub : 3 ^ (n + 1) ∣ 2 * 3 ^ n := by
        have := (Nat.modEq_iff_dvd' (by omega : x ≤ x + 2 * 3 ^ n)).1 hmod
        simpa using this
      have := Nat.le_of_dvd (by positivity) hsub
      rw [pow_succ] at this; omega
    have hd12 : ((x + 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) ≠ ((x + 2 * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) := by
      intro h
      have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).1 h
      have hsub : 3 ^ (n + 1) ∣ 3 ^ n := by
        have := (Nat.modEq_iff_dvd' (by omega : x + 3 ^ n ≤ x + 2 * 3 ^ n)).1 hmod
        have heq : x + 2 * 3 ^ n - (x + 3 ^ n) = 3 ^ n := by omega
        rwa [heq] at this
      have := Nat.le_of_dvd (by positivity) hsub
      rw [pow_succ] at this; omega
    have hnot0 : ((x : ℕ) : ZMod (3 ^ (n + 1))) ∉
        ({((x + 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))), ((x + 2 * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1)))} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hd01, hd02⟩
    have hnot1 : ((x + 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) ∉
        ({((x + 2 * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1)))} : Finset _) := by
      simp only [Finset.mem_singleton]; exact hd12
    rw [Finset.sum_insert hnot0, Finset.sum_insert hnot1, Finset.sum_singleton]
    ring
  rw [hsum_eq] at hproj
  unfold syrDensity syrDensityMod
  rw [pow_succ]
  calc ((3 : ℝ) ^ n * 3 * Collatz.Theory.syrLaw (n + 1) ↑x +
        (3 : ℝ) ^ n * 3 * Collatz.Theory.syrLaw (n + 1) ↑(x + 3 ^ n) +
        (3 : ℝ) ^ n * 3 * Collatz.Theory.syrLaw (n + 1) ↑(x + 2 * 3 ^ n)) / 3
      = (3 : ℝ) ^ n * (Collatz.Theory.syrLaw (n + 1) ↑x +
          Collatz.Theory.syrLaw (n + 1) ↑(x + 3 ^ n) +
          Collatz.Theory.syrLaw (n + 1) ↑(x + 2 * 3 ^ n)) := by ring
    _ = (3 : ℝ) ^ n * Collatz.Theory.syrLaw n ↑x := by rw [hproj]


private noncomputable def martBeta : ℝ :=
  Classical.choose syracuse_density_uniform_unit_floor

private lemma martBeta_pos : 0 < martBeta :=
  (Classical.choose_spec syracuse_density_uniform_unit_floor).1

private lemma martBeta_le_syrDensity_13_5 : martBeta ≤ syrDensity 13 5 := by
  have hspec := (Classical.choose_spec syracuse_density_uniform_unit_floor).2
  have hndvd : ¬ 3 ∣ ((5 : ZMod (3 ^ 13)).val) := by decide
  exact hspec 13 (by norm_num) (5 : ZMod (3 ^ 13)) hndvd

private noncomputable def martL0 : ℕ :=
  max 10 (Classical.choose (exists_nat_gt ((7 * (3 : ℝ) ^ 13 / 6) / martBeta)))

private lemma martL0_ge_ten : 10 ≤ martL0 := le_max_left _ _

private lemma martL0_pow_bound : 7 * (3 : ℝ) ^ 13 * (1 / 6 : ℝ) ≤ (3 : ℝ) ^ martL0 * martBeta := by
  have hraw : (7 * (3 : ℝ) ^ 13 / 6) / martBeta <
      ((Classical.choose (exists_nat_gt ((7 * (3 : ℝ) ^ 13 / 6) / martBeta)) : ℕ) : ℝ) :=
    Classical.choose_spec (exists_nat_gt ((7 * (3 : ℝ) ^ 13 / 6) / martBeta))
  have h3n : (martL0 : ℝ) ≤ (3 : ℝ) ^ martL0 := by
    have : martL0 ≤ 3 ^ martL0 := by
      induction martL0 with
      | zero => norm_num
      | succ k ih =>
        have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
        rw [pow_succ]; omega
    exact_mod_cast this
  have hmax : Classical.choose (exists_nat_gt ((7 * (3 : ℝ) ^ 13 / 6) / martBeta)) ≤ martL0 :=
    le_max_right 10 _
  have hgt : (7 * (3 : ℝ) ^ 13 / 6) / martBeta ≤ (martL0 : ℝ) :=
    hraw.le.trans (Nat.cast_le.2 hmax)
  have hmul := (div_le_iff₀ martBeta_pos).1 (hgt.trans h3n)
  linarith

private noncomputable def martEpochLen (j : ℕ) : ℕ :=
  martL0 + 5 * (Nat.log 2 (j + 1) + 1)

private noncomputable def martEpochStart : ℕ → ℕ
  | 0 => 15
  | j + 1 => martEpochStart j + martEpochLen j

private lemma martEpochLen_ge_ten (j : ℕ) : 10 ≤ martEpochLen j := by
  unfold martEpochLen; have := martL0_ge_ten; omega

private lemma martEpochLen_ub (j : ℕ) : martEpochLen j ≤ (martL0 + 10) * (j + 1) := by
  unfold martEpochLen
  have hlog : Nat.log 2 (j + 1) ≤ j := by
    have h1 : Nat.log 2 (j + 1) < j + 1 := Nat.log_lt_self 2 (by omega)
    omega
  nlinarith

private lemma martEpochStart_strictMono : StrictMono martEpochStart :=
  strictMono_nat_of_lt_succ fun j => by
    change martEpochStart j < martEpochStart j + martEpochLen j
    have := martEpochLen_ge_ten j; omega

private lemma martEpochStart_ge (j : ℕ) : 15 + 10 * j ≤ martEpochStart j := by
  induction j with
  | zero => simp [martEpochStart]
  | succ k ih =>
    change 15 + 10 * (k + 1) ≤ martEpochStart k + martEpochLen k
    have := martEpochLen_ge_ten k; omega

private lemma martEpochStart_ub (j : ℕ) : martEpochStart j ≤ 15 + (martL0 + 10) * (j + 1) ^ 2 := by
  induction j with
  | zero => simp [martEpochStart]
  | succ m ih =>
    change martEpochStart m + martEpochLen m ≤ 15 + (martL0 + 10) * (m + 2) ^ 2
    have := martEpochLen_ub m; nlinarith

private lemma martEpoch_exists (n : ℕ) (hn : 15 ≤ n) :
    ∃ j : ℕ, martEpochStart j ≤ n ∧ n < martEpochStart (j + 1) := by
  classical
  have hbd : ∃ k : ℕ, n < martEpochStart k := ⟨n + 1, by have := martEpochStart_ge (n + 1); omega⟩
  let k := Nat.find hbd
  have hk_lt : n < martEpochStart k := Nat.find_spec hbd
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hk_lt; change n < 15 at hk_lt; omega
  refine ⟨k - 1, ?_, ?_⟩
  · exact not_lt.1 (Nat.find_min hbd (show k - 1 < k by omega))
  · simpa [Nat.sub_add_cancel hk_pos] using hk_lt

private noncomputable def martEpochOf (n : ℕ) : ℕ :=
  if h : 15 ≤ n then Classical.choose (martEpoch_exists n h) else 0

private lemma martEpochOf_spec {n : ℕ} (hn : 15 ≤ n) :
    martEpochStart (martEpochOf n) ≤ n ∧ n < martEpochStart (martEpochOf n + 1) := by
  unfold martEpochOf; simp only [hn, ↓reduceDIte]; exact Classical.choose_spec (martEpoch_exists n hn)

private lemma martEpochOf_eq {n j : ℕ} (hlo : martEpochStart j ≤ n) (hhi : n < martEpochStart (j + 1)) :
    martEpochOf n = j := by
  have hn15 : 15 ≤ n := (show 15 ≤ martEpochStart j by have := martEpochStart_ge j; omega).trans hlo
  have hsp := martEpochOf_spec hn15
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : martEpochStart (martEpochOf n + 1) ≤ martEpochStart j :=
      martEpochStart_strictMono.monotone (by omega)
    omega
  · have hle : martEpochStart (j + 1) ≤ martEpochStart (martEpochOf n) :=
      martEpochStart_strictMono.monotone (by omega)
    omega

private lemma martCode_depth_le_start (j : ℕ) : 14 + (code27 j).2 ≤ martEpochStart j := by
  have := code27_len_le j; have := martEpochStart_ge j; omega

private lemma martTarget_lt_pow {n j : ℕ} (hjn : martEpochStart j ≤ n) : targetY (j + 1) < 3 ^ n := by
  have h1 := (targetY_succ_bounds j).2.2
  have h2 : 14 + (code27 j).2 ≤ n := (martCode_depth_le_start j).trans hjn
  exact h1.trans_le (Nat.pow_le_pow_right (by norm_num) h2)

private lemma martTarget_active_lt_pow {n : ℕ} (hn : 15 ≤ n) : targetY (martEpochOf n) < 3 ^ n := by
  have hsp := martEpochOf_spec hn
  cases hj : martEpochOf n with
  | zero =>
    change 1 < 3 ^ n
    have : 3 ^ 1 ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega); omega
  | succ j' =>
    rw [hj] at hsp
    have hprev : martEpochStart j' ≤ n :=
      (martEpochStart_strictMono.monotone (Nat.le_succ j')).trans hsp.1
    exact martTarget_lt_pow hprev

private noncomputable def martStepState (k : ℕ) (st : (ℕ → ℝ) × ℝ) : (ℕ → ℝ) × ℝ :=
  let n := k + 13
  let ρ := st.1
  let δ := st.2
  if k < 2 then
    let amp₁ := δ / bumpHarm n 1
    (fun x => ρ x + amp₁ * martBump n 1 x, δ - amp₁ * bumpDefect n 1)
  else
    let j := martEpochOf n
    let y₁ := targetY j
    let y₂ := targetY (j + 1)
    let amp₂ := min (2 * ρ y₂) (((3 / 4 : ℝ) * δ) / bumpHarm n y₂)
    let amp₁ := (δ - amp₂ * bumpHarm n y₂) / bumpHarm n y₁
    (fun x => ρ x + amp₁ * martBump n y₁ x + amp₂ * martBump n y₂ x,
     δ - amp₁ * bumpDefect n y₁ - amp₂ * bumpDefect n y₂)

private noncomputable def martStateSeq : ℕ → (ℕ → ℝ) × ℝ
  | 0 => (syrDensity 13, -gammaDefect 13)
  | k + 1 => martStepState k (martStateSeq k)

/-- Explicit ternary-martingale countermodel density sequence `ρ̃_n` (Test 18). -/
noncomputable def martRho (n : ℕ) : ℕ → ℝ :=
  if n ≤ 13 then syrDensity n else (martStateSeq (n - 13)).1

/-- Defect sum `D̃_n = ∑'_{x odd} ρ̃_n(x) / (x (3 x + 1))` of the Test 18 countermodel. -/
noncomputable def martDefect (n : ℕ) : ℝ :=
  ∑' x : ℕ, if x % 2 = 1 then martRho n x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0

private noncomputable def martDelta (k : ℕ) : ℝ := (martStateSeq k).2

private noncomputable def martAmp1 (k : ℕ) : ℝ :=
  if k < 2 then (martStateSeq k).2 / bumpHarm (k + 13) 1
  else
    let j := martEpochOf (k + 13)
    let y₁ := targetY j
    let y₂ := targetY (j + 1)
    let amp₂ := min (2 * (martStateSeq k).1 y₂) (((3 / 4 : ℝ) * (martStateSeq k).2) / bumpHarm (k + 13) y₂)
    ((martStateSeq k).2 - amp₂ * bumpHarm (k + 13) y₂) / bumpHarm (k + 13) y₁

private noncomputable def martAmp2 (k : ℕ) : ℝ :=
  if k < 2 then 0
  else
    let j := martEpochOf (k + 13)
    let y₂ := targetY (j + 1)
    min (2 * (martStateSeq k).1 y₂) (((3 / 4 : ℝ) * (martStateSeq k).2) / bumpHarm (k + 13) y₂)

private lemma martRho_le13 {n : ℕ} (hn : n ≤ 13) (x : ℕ) : martRho n x = syrDensity n x := by
  unfold martRho; simp only [hn, ↓reduceIte]

private lemma martRho_ge13 (k x : ℕ) : martRho (k + 13) x = (martStateSeq k).1 x := by
  cases k with
  | zero => unfold martRho martStateSeq; simp
  | succ m =>
    unfold martRho
    have hnot : ¬ (m + 1 + 13 ≤ 13) := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]

private lemma martStateSeq_succ_warmup {k : ℕ} (hk : k < 2) :
    (martStateSeq (k + 1)).1 =
      (fun x => (martStateSeq k).1 x + martAmp1 k * martBump (k + 13) 1 x) ∧
    (martStateSeq (k + 1)).2 = (martStateSeq k).2 - martAmp1 k * bumpDefect (k + 13) 1 := by
  change (martStepState k (martStateSeq k)).1 = _ ∧ (martStepState k (martStateSeq k)).2 = _
  unfold martStepState martAmp1
  simp only [hk, ↓reduceIte, and_self]

private lemma martStateSeq_succ_epoch {k : ℕ} (hk : ¬ k < 2) :
    (martStateSeq (k + 1)).1 =
      (fun x => (martStateSeq k).1 x +
        martAmp1 k * martBump (k + 13) (targetY (martEpochOf (k + 13))) x +
        martAmp2 k * martBump (k + 13) (targetY (martEpochOf (k + 13) + 1)) x) ∧
    (martStateSeq (k + 1)).2 =
      (martStateSeq k).2 - martAmp1 k * bumpDefect (k + 13) (targetY (martEpochOf (k + 13))) -
        martAmp2 k * bumpDefect (k + 13) (targetY (martEpochOf (k + 13) + 1)) := by
  change (martStepState k (martStateSeq k)).1 = _ ∧ (martStepState k (martStateSeq k)).2 = _
  unfold martStepState martAmp1 martAmp2
  simp only [hk, ↓reduceIte, and_self]

private lemma martPeriodic_summable_defect {n : ℕ} {f : ℕ → ℝ}
    (hfnn : ∀ x, 0 ≤ f x) (hfper : ∀ x, f (x + 3 ^ n) = f x) :
    Summable (fun x : ℕ => if x % 2 = 1 then f x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0) := by
  have hmod : ∀ x : ℕ, f x = f (x % 3 ^ n) := by
    intro x
    have hdiv : ∀ q r : ℕ, f (r + q * 3 ^ n) = f r := by
      intro q r; induction q with
      | zero => simp
      | succ q' ihq => rw [Nat.succ_mul, ← add_assoc, hfper, ihq]
    have hx : x = x % 3 ^ n + (x / 3 ^ n) * 3 ^ n := by linarith [Nat.div_add_mod x (3 ^ n)]
    conv_lhs => rw [hx]
    exact hdiv (x / 3 ^ n) (x % 3 ^ n)
  set M : ℝ := ∑ r ∈ Finset.range (3 ^ n), f r
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun r _ => hfnn r
  have hM : ∀ x, f x ≤ M := fun x => by
    rw [hmod x]
    exact Finset.single_le_sum (fun r _ => hfnn r) (Finset.mem_range.2 (Nat.mod_lt x (by positivity)))
  have hsq0 : Summable (fun x : ℕ => (1 : ℝ) / (x : ℝ) ^ 2) := by simp [Real.summable_nat_pow_inv]
  refine Summable.of_nonneg_of_le (fun x => ?_) (fun x => ?_) (hsq0.mul_left M)
  · split_ifs
    · exact div_nonneg (hfnn x) (by positivity)
    · exact le_rfl
  · split_ifs with hx
    · have hx1 : 1 ≤ x := by omega
      have hden : (x : ℝ) ^ 2 ≤ (x : ℝ) * (3 * (x : ℝ) + 1) := by nlinarith
      calc f x / ((x : ℝ) * (3 * (x : ℝ) + 1))
          ≤ M / ((x : ℝ) * (3 * (x : ℝ) + 1)) := div_le_div_of_nonneg_right (hM x) (by positivity)
        _ = M * (1 / ((x : ℝ) * (3 * (x : ℝ) + 1))) := by ring
        _ ≤ M * (1 / (x : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hden) hM0
    · positivity

private lemma martBump_add_nonneg {n y : ℕ} {f : ℕ → ℝ} {a : ℝ}
    (hfnn : ∀ x, 0 ≤ f x) (hfper : ∀ x, f (x + 3 ^ n) = f x) (ha0 : 0 ≤ a) (hale : a ≤ 2 * f y)
    (x : ℕ) : 0 ≤ f x + a * martBump n y x := by
  unfold martBump
  split_ifs with h1 h2
  · linarith [hfnn x]
  · have hmod : ∀ z : ℕ, f z = f (z % 3 ^ n) := by
      intro z
      have hdiv : ∀ q r : ℕ, f (r + q * 3 ^ n) = f r := by
        intro q r; induction q with
        | zero => simp
        | succ q' ihq => rw [Nat.succ_mul, ← add_assoc, hfper, ihq]
      have hz : z = z % 3 ^ n + (z / 3 ^ n) * 3 ^ n := by linarith [Nat.div_add_mod z (3 ^ n)]
      conv_lhs => rw [hz]
      exact hdiv (z / 3 ^ n) (z % 3 ^ n)
    have hfxy : f x = f y := by rw [hmod x, h2, ← hmod y]
    rw [hfxy]; linarith
  · linarith [hfnn x]

private lemma martBump_zero_of_mod_ne {n y x : ℕ} (hne : x % 3 ^ n ≠ y % 3 ^ n) :
    martBump n y x = 0 := by
  have hne1 : x % 3 ^ (n + 1) ≠ y % 3 ^ (n + 1) := fun h => hne <| by
    rw [← Nat.mod_mod_of_dvd x (pow_dvd_pow 3 (Nat.le_succ n)),
        ← Nat.mod_mod_of_dvd y (pow_dvd_pow 3 (Nat.le_succ n)), h]
  unfold martBump; simp [hne, hne1]

private lemma martTarget_disjoint_mod {n j₁ j₂ : ℕ} (hne : j₁ ≠ j₂)
    (h1 : j₁ = 0 ∨ martEpochStart (j₁ - 1) ≤ n) (h2 : j₂ = 0 ∨ martEpochStart (j₂ - 1) ≤ n)
    (hn13 : 13 ≤ n) :
    targetY j₁ % 3 ^ n ≠ targetY j₂ % 3 ^ n := by
  intro heq
  cases j₁ with
  | zero =>
    cases j₂ with
    | zero => exact hne rfl
    | succ a =>
      have hdvd : 3 ^ 13 ∣ 3 ^ n := pow_dvd_pow 3 hn13
      have h15 : 1 % 3 ^ 13 = targetY (a + 1) % 3 ^ 13 := by
        rw [← Nat.mod_mod_of_dvd 1 hdvd, ← Nat.mod_mod_of_dvd (targetY (a + 1)) hdvd]
        exact congrArg (· % 3 ^ 13) heq
      rw [targetY_succ_mod_thirteen a] at h15
      exact absurd h15 (by decide)
  | succ a =>
    cases j₂ with
    | zero =>
      have hdvd : 3 ^ 13 ∣ 3 ^ n := pow_dvd_pow 3 hn13
      have h51 : targetY (a + 1) % 3 ^ 13 = 1 % 3 ^ 13 := by
        rw [← Nat.mod_mod_of_dvd (targetY (a + 1)) hdvd, ← Nat.mod_mod_of_dvd 1 hdvd]
        exact congrArg (· % 3 ^ 13) heq
      rw [targetY_succ_mod_thirteen a] at h51
      exact absurd h51 (by decide)
    | succ b =>
      have hab : a ≠ b := fun h => hne (by omega)
      have ha : martEpochStart a ≤ n := by
        rcases h1 with h | h
        · omega
        · simpa only [Nat.add_sub_cancel] using h
      have hdep : 13 + min (code27 a).2 (code27 b).2 ≤ n := by
        have := martCode_depth_le_start a; omega
      have hdvd : 3 ^ (13 + min (code27 a).2 (code27 b).2) ∣ 3 ^ n := pow_dvd_pow 3 hdep
      have hcol : targetY (a + 1) % 3 ^ (13 + min (code27 a).2 (code27 b).2) =
          targetY (b + 1) % 3 ^ (13 + min (code27 a).2 (code27 b).2) := by
        rw [← Nat.mod_mod_of_dvd _ hdvd, heq, Nat.mod_mod_of_dvd _ hdvd]
      exact targetY_succ_disjoint hab hcol

private lemma martInv (k : ℕ) :
    (∀ x : ℕ, 0 ≤ (martStateSeq k).1 x) ∧
    (∀ x : ℕ, (martStateSeq k).1 (x + 3 ^ (k + 13)) = (martStateSeq k).1 x) ∧
    ((∑ r ∈ Finset.range (3 ^ (k + 13)), (martStateSeq k).1 r) / (3 ^ (k + 13) : ℝ) = 1) ∧
    (0 < (martStateSeq k).2 ∧ (martStateSeq k).2 ≤ 1 / 6) ∧
    (martDefect (k + 13) = (1 / 2 : ℝ) * Real.log (4 / 3) - (martStateSeq k).2) ∧
    (∀ j : ℕ, k + 13 ≤ martEpochStart j → ∀ x : ℕ,
      x % 3 ^ (13 + (code27 j).2) = targetY (j + 1) % 3 ^ (13 + (code27 j).2) →
      (martStateSeq k).1 x = syrDensity 13 5) ∧
    (k < 2 → (1 / 10 : ℝ) ≤ (martStateSeq k).1 1) ∧
    (2 ≤ k → (3 / 4 : ℝ) * (martStateSeq k).2 * (targetY (martEpochOf (k + 13)) : ℝ) ≤
      (martStateSeq k).1 (targetY (martEpochOf (k + 13)))) ∧
    (∀ j : ℕ, martEpochStart j ≤ k + 13 → k + 13 ≤ martEpochStart (j + 1) →
      (3 / 4 : ℝ) * (martStateSeq k).2 * (targetY (j + 1) : ℝ) ≤ (martStateSeq k).1 (targetY (j + 1)) ∨
      (3 : ℝ) ^ (k + 13 - martEpochStart j) * martBeta ≤ (martStateSeq k).1 (targetY (j + 1))) := by
  induction k with
  | zero =>
    have hδ13_pos : 0 < -gammaDefect 13 := neg_pos.2 gammaDefect_thirteen_neg
    have hδ13_le : -gammaDefect 13 ≤ 1 / 6 := by
      have hlog : Real.log (4 / 3) ≤ 1 / 3 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num); linarith
      have hDnn : 0 ≤ harmonicDefectSum 13 := by
        rw [harmonicDefectSum_eq]
        refine tsum_nonneg fun x => ?_
        split_ifs
        · exact div_nonneg (syrDensity_nonneg 13 x) (by positivity)
        · exact le_rfl
      unfold gammaDefect; linarith
    refine ⟨fun x => syrDensity_nonneg 13 x, fun x => syrDensity_periodic 13 x,
            syrDensity_haar_mean_one 13, ⟨hδ13_pos, hδ13_le⟩, ?_, ?_, ?_, fun h => by omega, ?_⟩
    · have hD : martDefect 13 = harmonicDefectSum 13 := by
        unfold martDefect; rw [harmonicDefectSum_eq]
        exact tsum_congr fun x => by simp [martRho_le13 (le_refl 13)]
      rw [hD]; change harmonicDefectSum 13 = (1 / 2 : ℝ) * Real.log (4 / 3) - (-gammaDefect 13)
      unfold gammaDefect; ring
    · intro j _ x hx
      have h13 : x % 3 ^ 13 = 5 := by
        have hdvd : 3 ^ 13 ∣ 3 ^ (13 + (code27 j).2) := pow_dvd_pow 3 (by omega)
        rw [← Nat.mod_mod_of_dvd x hdvd, hx, Nat.mod_mod_of_dvd _ hdvd, targetY_succ_mod_thirteen]
      change syrDensity 13 x = syrDensity 13 5
      unfold syrDensity
      have hcast : (x : ZMod (3 ^ 13)) = ((5 : ℕ) : ZMod (3 ^ 13)) := by
        rw [ZMod.natCast_eq_natCast_iff]
        show x % 3 ^ 13 = 5 % 3 ^ 13
        rw [h13]; decide
      rw [hcast]
    · intro _; exact syrDensity_thirteen_one_ge_one_tenth
    · intro j hlo; have := martEpochStart_ge j; omega
  | succ k ih =>
    rcases ih with ⟨hnn, hper, hmean, ⟨hδpos, hδle⟩, hDeq, huntouch, hwarm, hact, hpump⟩
    set n := k + 13
    have hρ_sum := martPeriodic_summable_defect hnn hper
    have hper_lift : ∀ x : ℕ, (martStateSeq k).1 (x + 3 ^ (n + 1)) = (martStateSeq k).1 x := by
      intro x; have h3 : x + 3 ^ (n + 1) = x + 3 ^ n + 3 ^ n + 3 ^ n := by rw [pow_succ]; ring
      rw [h3, hper, hper, hper]
    have hmean_lift : ∑ r ∈ Finset.range (3 ^ (n + 1)), (martStateSeq k).1 r = (3 : ℝ) ^ (n + 1) := by
      have h3 : 3 ^ (n + 1) = 3 ^ n + 3 ^ n + 3 ^ n := by rw [pow_succ]; ring
      have hsum_k : ∑ r ∈ Finset.range (3 ^ n), (martStateSeq k).1 r = (3 : ℝ) ^ n := by
        have := hmean; rwa [div_eq_iff (by positivity), one_mul] at this
      rw [h3, Finset.sum_range_add, Finset.sum_range_add]
      have hs1 : ∑ r ∈ Finset.range (3 ^ n), (martStateSeq k).1 (3 ^ n + r) = (3 : ℝ) ^ n := by
        rw [Finset.sum_congr rfl fun r _ => by rw [add_comm, hper], hsum_k]
      have hs2 : ∑ r ∈ Finset.range (3 ^ n), (martStateSeq k).1 (3 ^ n + 3 ^ n + r) = (3 : ℝ) ^ n := by
        rw [Finset.sum_congr rfl fun r _ => by
          have : 3 ^ n + 3 ^ n + r = r + 3 ^ n + 3 ^ n := by ring
          rw [this, hper, hper], hsum_k]
      rw [hsum_k, hs1, hs2, pow_succ]; ring
    by_cases hk2 : k < 2
    · rcases martStateSeq_succ_warmup hk2 with ⟨hρ_eq, hδ_eq⟩
      have h1lt : 1 < 3 ^ n := by
        have : 3 ^ 1 ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega); omega
      have hA1 := bumpHarm_bounds n 1 (by norm_num) h1lt
      have hB1 := bumpDefect_bounds n 1 (by norm_num) h1lt
      have hBA1 := bumpDefect_div_bumpHarm_le n 1 (by norm_num) h1lt
      have hA1pos : 0 < bumpHarm n 1 := (by norm_num : (0 : ℝ) < 2 / (3 * (1 : ℕ))).trans_le hA1.1
      have hamp_eq : martAmp1 k = (martStateSeq k).2 / bumpHarm n 1 := by
        unfold martAmp1; simp only [hk2, ↓reduceIte]; rfl
      have hamp0 : 0 ≤ martAmp1 k := by rw [hamp_eq]; exact div_nonneg hδpos.le hA1pos.le
      have hA1_910 : (9 / 10 : ℝ) ≤ bumpHarm n 1 := by
        have h0 : bumpHarmPeriod n 1 0 ≤ bumpHarm n 1 :=
          Summable.le_tsum (summable_bumpHarmPeriod n 1 (by norm_num)) 0
            (fun m _ => (bumpHarmPeriod_bounds n 1 m (by norm_num)).1.le)
        have h3n_ge : (100 : ℝ) ≤ (3 : ℝ) ^ n := by
          have : 3 ^ 5 ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h243 : 100 ≤ 3 ^ 5 := by decide
          exact_mod_cast h243.trans this
        unfold bumpHarmPeriod at h0
        simp only [mul_zero, add_zero] at h0
        have h1 : (1 / 2 : ℝ) / ((1 + 2 * 3 ^ n : ℕ) : ℝ) ≤ 1 / 400 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast; linarith
        have h2 : (1 / 2 : ℝ) / ((1 + 4 * 3 ^ n : ℕ) : ℝ) ≤ 1 / 800 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast; linarith
        have h3 : (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
        linarith
      have hamp_le : martAmp1 k ≤ 2 * (martStateSeq k).1 1 := by
        rw [hamp_eq]
        have h10 := hwarm hk2
        have hdiv : (martStateSeq k).2 / bumpHarm n 1 ≤ (1 / 6 : ℝ) / (9 / 10 : ℝ) :=
          div_le_div₀ (by norm_num) hδle (by norm_num) hA1_910
        linarith
      have hδ_next_pos : 0 < (martStateSeq (k + 1)).2 := by
        rw [hδ_eq, hamp_eq]
        have h1 : ((martStateSeq k).2 / bumpHarm n 1) * bumpDefect n 1 =
            (martStateSeq k).2 * (bumpDefect n 1 / bumpHarm n 1) := by ring
        rw [h1]
        have h2 : bumpDefect n 1 / bumpHarm n 1 ≤ 1 / 2 := by simpa using hBA1
        nlinarith
      have hδ_next_le : (martStateSeq (k + 1)).2 ≤ (martStateSeq k).2 := by
        rw [hδ_eq]; linarith [mul_nonneg hamp0 hB1.1.le]
      refine ⟨fun x => by rw [hρ_eq]; exact martBump_add_nonneg hnn hper hamp0 hamp_le x,
              fun x => by
                change (martStateSeq (k + 1)).1 (x + 3 ^ (n + 1)) = (martStateSeq (k + 1)).1 x
                rw [hρ_eq]; dsimp only; rw [hper_lift, martBump_periodic],
              ?_, ⟨hδ_next_pos, hδ_next_le.trans hδle⟩, ?_, ?_, ?_, ?_, ?_⟩
      · change (∑ r ∈ Finset.range (3 ^ (n + 1)), (martStateSeq (k + 1)).1 r) / (3 : ℝ) ^ (n + 1) = 1
        rw [hρ_eq]; dsimp only
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmean_lift, martBump_sum_range, mul_zero,
            add_zero, div_self (by positivity)]
      · have hDnext : martDefect (k + 1 + 13) = martDefect (k + 13) + martAmp1 k * bumpDefect n 1 := by
          have hDk : martDefect (k + 13) =
              ∑' x : ℕ, if x % 2 = 1 then (martStateSeq k).1 x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0 := by
            unfold martDefect; exact tsum_congr fun x => by rw [martRho_ge13 k x]
          rw [hDk]
          unfold martDefect bumpDefect
          have hc : ∀ x : ℕ, (if x % 2 = 1 then martRho (k + 1 + 13) x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0) =
              (if x % 2 = 1 then (martStateSeq k).1 x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0) +
              martAmp1 k * (if x % 2 = 1 then martBump n 1 x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0) := by
            intro x; rw [martRho_ge13 (k + 1) x, hρ_eq]; dsimp only; split_ifs <;> ring
          simp_rw [hc]
          rw [hρ_sum.tsum_add ((summable_martBump_defect n 1).mul_left _), tsum_mul_left]
        rw [hDnext, hDeq, hδ_eq]; ring
      · intro j _ x hx
        rw [hρ_eq]; dsimp only
        have h13 : x % 3 ^ 13 = 5 := by
          have hdvd : 3 ^ 13 ∣ 3 ^ (13 + (code27 j).2) := pow_dvd_pow 3 (by omega)
          rw [← Nat.mod_mod_of_dvd x hdvd, hx, Nat.mod_mod_of_dvd _ hdvd, targetY_succ_mod_thirteen]
        have hne_n : x % 3 ^ n ≠ 1 % 3 ^ n := by
          intro h
          have hdvd : 3 ^ 13 ∣ 3 ^ n := pow_dvd_pow 3 (by omega)
          have h51 : x % 3 ^ 13 = 1 % 3 ^ 13 := by
            rw [← Nat.mod_mod_of_dvd x hdvd, h, Nat.mod_mod_of_dvd 1 hdvd]
          rw [h13] at h51; exact absurd h51 (by decide)
        rw [martBump_zero_of_mod_ne hne_n, mul_zero, add_zero]
        exact huntouch j (by have := martEpochStart_ge j; omega) x hx
      · intro _; rw [hρ_eq]; dsimp only
        have hmb1 : martBump n 1 1 = 1 := by unfold martBump; simp
        rw [hmb1, mul_one]; linarith [hwarm hk2]
      · intro hk2'
        have hn15 : k + 1 + 13 = 15 := by omega
        have hj0 : martEpochOf (k + 1 + 13) = 0 := by
          rw [hn15]
          exact martEpochOf_eq (by simp [martEpochStart])
            (by change 15 < 15 + martEpochLen 0; have := martEpochLen_ge_ten 0; omega)
        rw [hj0, hρ_eq]; dsimp only
        change (3 / 4 : ℝ) * (martStateSeq (k + 1)).2 * ((1 : ℕ) : ℝ) ≤
          (martStateSeq k).1 1 + martAmp1 k * martBump n 1 1
        have hmb1 : martBump n 1 1 = 1 := by unfold martBump; simp
        have hamp_ge : (martStateSeq k).2 ≤ martAmp1 k := by
          rw [hamp_eq, le_div_iff₀ hA1pos]
          have hbh1 : bumpHarm n 1 ≤ 1 := by simpa using hA1.2
          exact mul_le_of_le_one_right hδpos.le hbh1
        rw [hmb1, mul_one]; norm_num; linarith [hnn 1, hδ_next_le]
      · intro j hlo hhi
        have hj0 : j = 0 := by by_contra hne; have := martEpochStart_ge j; omega
        subst hj0
        have hsub0 : k + 1 + 13 - martEpochStart 0 = 0 := by simp [martEpochStart]; omega
        rw [hsub0, pow_zero, one_mul, hρ_eq]; dsimp only; right
        have hne_n : targetY 1 % 3 ^ n ≠ 1 % 3 ^ n := by
          intro h
          have hdvd : 3 ^ 13 ∣ 3 ^ n := pow_dvd_pow 3 (by omega)
          have h51 : targetY 1 % 3 ^ 13 = 1 % 3 ^ 13 := by
            rw [← Nat.mod_mod_of_dvd _ hdvd, h, Nat.mod_mod_of_dvd 1 hdvd]
          rw [targetY_succ_mod_thirteen 0] at h51; exact absurd h51 (by decide)
        rw [martBump_zero_of_mod_ne hne_n, mul_zero, add_zero,
            huntouch 0 (by simp [martEpochStart]; omega) (targetY 1) rfl]
        exact martBeta_le_syrDensity_13_5
    · -- Main epoch step `2 ≤ k` (`n = k + 13 ≥ 15`)
      have hk2ge : 2 ≤ k := not_lt.1 hk2
      have hn15 : 15 ≤ n := by omega
      rcases martStateSeq_succ_epoch hk2 with ⟨hρ_eq, hδ_eq⟩
      set j := martEpochOf n
      have hj_spec : martEpochStart j ≤ n ∧ n < martEpochStart (j + 1) := martEpochOf_spec hn15
      set y₁ := targetY j
      set y₂ := targetY (j + 1)
      have hy₁_lt : y₁ < 3 ^ n := martTarget_active_lt_pow hn15
      have hy₂_lt : y₂ < 3 ^ n := martTarget_lt_pow hj_spec.1
      have hdisj : y₁ % 3 ^ n ≠ y₂ % 3 ^ n :=
        martTarget_disjoint_mod (by omega)
          (by
            cases hj_eq : j with
            | zero => exact Or.inl rfl
            | succ j' =>
              exact Or.inr ((martEpochStart_strictMono.monotone (show j' ≤ j' + 1 by omega)).trans (by rw [← hj_eq]; exact hj_spec.1)))
          (Or.inr (by simpa using hj_spec.1)) (by omega)
      have hA1 := bumpHarm_bounds n y₁ (targetY_pos j) hy₁_lt
      have hA2 := bumpHarm_bounds n y₂ (targetY_pos (j + 1)) hy₂_lt
      have hB1 := bumpDefect_bounds n y₁ (targetY_odd j) hy₁_lt
      have hB2 := bumpDefect_bounds n y₂ (targetY_odd (j + 1)) hy₂_lt
      have hBA1 := bumpDefect_div_bumpHarm_le n y₁ (targetY_odd j) hy₁_lt
      have hBA2 := bumpDefect_div_bumpHarm_le n y₂ (targetY_odd (j + 1)) hy₂_lt
      have hA1pos : 0 < bumpHarm n y₁ :=
        (div_pos (by norm_num) (mul_pos (by norm_num) (Nat.cast_pos.2 (targetY_pos j)))).trans_le hA1.1
      have hA2pos : 0 < bumpHarm n y₂ :=
        (div_pos (by norm_num) (mul_pos (by norm_num) (Nat.cast_pos.2 (targetY_pos (j + 1))))).trans_le hA2.1
      have ha2_def : martAmp2 k = min (2 * (martStateSeq k).1 y₂) (((3 / 4 : ℝ) * (martStateSeq k).2) / bumpHarm n y₂) := by
        unfold martAmp2; simp only [hk2, ↓reduceIte]; rfl
      have ha1_def : martAmp1 k = ((martStateSeq k).2 - martAmp2 k * bumpHarm n y₂) / bumpHarm n y₁ := by
        unfold martAmp1; simp only [hk2, ↓reduceIte, ha2_def]; rfl
      have ha₂_nn : 0 ≤ martAmp2 k := by rw [ha2_def]; exact le_min (by linarith [hnn y₂]) (by positivity)
      have ha₂_le_rho : martAmp2 k ≤ 2 * (martStateSeq k).1 y₂ := by rw [ha2_def]; exact min_le_left _ _
      have ha₂_le_bud : martAmp2 k * bumpHarm n y₂ ≤ (3 / 4 : ℝ) * (martStateSeq k).2 := by
        rw [ha2_def]; exact (le_div_iff₀ hA2pos).1 (min_le_right _ _)
      have hs₁_le : (martStateSeq k).2 - martAmp2 k * bumpHarm n y₂ ≤ (martStateSeq k).2 := by
        linarith [mul_nonneg ha₂_nn hA2pos.le]
      have ha₁_nn : 0 ≤ martAmp1 k := by rw [ha1_def]; exact div_nonneg (by linarith) hA1pos.le
      have ha₁_le_rho : martAmp1 k ≤ 2 * (martStateSeq k).1 y₁ := by
        have hact_k := hact hk2ge
        have h1 : martAmp1 k ≤ (martStateSeq k).2 / bumpHarm n y₁ := by
          rw [ha1_def]; exact div_le_div_of_nonneg_right hs₁_le hA1pos.le
        have h2 : (martStateSeq k).2 / bumpHarm n y₁ ≤ (3 / 2 : ℝ) * (martStateSeq k).2 * (y₁ : ℝ) := by
          rw [div_le_iff₀ hA1pos]
          have hy1pos : (0 : ℝ) < (y₁ : ℝ) := by exact_mod_cast targetY_pos j
          have hmul := mul_le_mul_of_nonneg_left hA1.1 (by positivity : 0 ≤ (3 / 2 : ℝ) * (martStateSeq k).2 * (y₁ : ℝ))
          have heq : (3 / 2 : ℝ) * (martStateSeq k).2 * (y₁ : ℝ) * (2 / (3 * (y₁ : ℝ))) = (martStateSeq k).2 := by
            field_simp [hy1pos.ne']
          linarith
        linarith
      have hδ_next_pos : 0 < (martStateSeq (k + 1)).2 := by
        rw [hδ_eq]
        have hdrop1 : martAmp1 k * bumpDefect n y₁ ≤ (1 / 2 : ℝ) * ((martStateSeq k).2 - martAmp2 k * bumpHarm n y₂) := by
          have heq : martAmp1 k * bumpDefect n y₁ =
              ((martStateSeq k).2 - martAmp2 k * bumpHarm n y₂) * (bumpDefect n y₁ / bumpHarm n y₁) := by
            rw [ha1_def]; ring
          rw [heq]
          have hle1 : bumpDefect n y₁ / bumpHarm n y₁ ≤ 1 / 2 :=
            hBA1.trans (by
              rw [div_le_div_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.2 (targetY_pos j))) (by norm_num)]
              have : (1 : ℝ) ≤ (y₁ : ℝ) := by exact_mod_cast targetY_pos j
              linarith)
          have hsub_nn : 0 ≤ (martStateSeq k).2 - martAmp2 k * bumpHarm n y₂ := by linarith [ha₂_le_bud]
          have hmul := mul_le_mul_of_nonneg_left hle1 hsub_nn
          linarith
        have hdrop2 : martAmp2 k * bumpDefect n y₂ ≤ (1 / 2 : ℝ) * (martAmp2 k * bumpHarm n y₂) := by
          have heq : martAmp2 k * bumpDefect n y₂ = (martAmp2 k * bumpHarm n y₂) * (bumpDefect n y₂ / bumpHarm n y₂) := by
            field_simp [hA2pos.ne']
          rw [heq]
          have hle2 : bumpDefect n y₂ / bumpHarm n y₂ ≤ 1 / 2 :=
            hBA2.trans (by
              rw [div_le_div_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.2 (targetY_pos (j + 1)))) (by norm_num)]
              have : (1 : ℝ) ≤ (y₂ : ℝ) := by exact_mod_cast targetY_pos (j + 1)
              linarith)
          have hm2_nn : 0 ≤ martAmp2 k * bumpHarm n y₂ := mul_nonneg ha₂_nn hA2pos.le
          have hmul := mul_le_mul_of_nonneg_left hle2 hm2_nn
          linarith
        linarith
      have hδ_next_le : (martStateSeq (k + 1)).2 ≤ (martStateSeq k).2 := by
        rw [hδ_eq]; linarith [mul_nonneg ha₁_nn hB1.1.le, mul_nonneg ha₂_nn hB2.1.le]
      have hnn_next : ∀ x : ℕ, 0 ≤ (martStateSeq (k + 1)).1 x := by
        intro x; rw [hρ_eq]; dsimp only
        by_cases hx1 : x % 3 ^ n = y₁ % 3 ^ n
        · have hx2 : x % 3 ^ n ≠ y₂ % 3 ^ n := by rw [hx1]; exact hdisj
          rw [martBump_zero_of_mod_ne hx2, mul_zero, add_zero]
          exact martBump_add_nonneg hnn hper ha₁_nn ha₁_le_rho x
        · rw [martBump_zero_of_mod_ne hx1, mul_zero, add_zero]
          exact martBump_add_nonneg hnn hper ha₂_nn ha₂_le_rho x
      have hmb12 : martBump n y₁ y₂ = 0 := martBump_zero_of_mod_ne hdisj.symm
      have hmb21 : martBump n y₂ y₁ = 0 := martBump_zero_of_mod_ne hdisj
      have hpump_after :
          (3 / 4 : ℝ) * (martStateSeq (k + 1)).2 * (y₂ : ℝ) ≤ (martStateSeq (k + 1)).1 y₂ ∨
          (3 : ℝ) ^ (k + 1 + 13 - martEpochStart j) * martBeta ≤ (martStateSeq (k + 1)).1 y₂ := by
        rw [hρ_eq]; dsimp only
        have hmb22 : martBump n y₂ y₂ = 1 := by unfold martBump; simp
        rw [hmb12, mul_zero, add_zero, hmb22, mul_one]
        rcases hpump j hj_spec.1 hj_spec.2.le with hready | hgrow
        · left
          have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_next_le (by norm_num : (0 : ℝ) ≤ 3 / 4))
            (Nat.cast_nonneg (α := ℝ) y₂)
          linarith
        · by_cases hbr : 2 * (martStateSeq k).1 y₂ ≤ ((3 / 4 : ℝ) * (martStateSeq k).2) / bumpHarm n y₂
          · right
            have ha2eq : martAmp2 k = 2 * (martStateSeq k).1 y₂ := by rw [ha2_def]; exact min_eq_left hbr
            rw [ha2eq]
            have hexp : k + 1 + 13 - martEpochStart j = (k + 13 - martEpochStart j) + 1 := by
              have := hj_spec.1; omega
            rw [hexp, pow_succ]; linarith
          · left
            have ha2eq : martAmp2 k = ((3 / 4 : ℝ) * (martStateSeq k).2) / bumpHarm n y₂ := by
              rw [ha2_def]; exact min_eq_right (not_le.1 hbr).le
            have ha2ge : (3 / 4 : ℝ) * (martStateSeq k).2 * (y₂ : ℝ) ≤ martAmp2 k := by
              rw [ha2eq, le_div_iff₀ hA2pos]
              have hy2pos : (0 : ℝ) < (y₂ : ℝ) := by exact_mod_cast targetY_pos (j + 1)
              have hmul := mul_le_mul_of_nonneg_left hA2.2 (by positivity : 0 ≤ (3 / 4 : ℝ) * (martStateSeq k).2 * (y₂ : ℝ))
              have heq : (3 / 4 : ℝ) * (martStateSeq k).2 * (y₂ : ℝ) * (1 / (y₂ : ℝ)) = (3 / 4 : ℝ) * (martStateSeq k).2 := by
                field_simp [hy2pos.ne']
              linarith
            have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_next_le (by norm_num : (0 : ℝ) ≤ 3 / 4))
              (Nat.cast_nonneg (α := ℝ) y₂)
            linarith [hnn y₂]
      have hpump_end : k + 1 + 13 = martEpochStart (j + 1) →
          (3 / 4 : ℝ) * (martStateSeq (k + 1)).2 * (y₂ : ℝ) ≤ (martStateSeq (k + 1)).1 y₂ := by
        intro hend
        rcases hpump_after with hr | hg
        · exact hr
        · have hsub : k + 1 + 13 - martEpochStart j = martEpochLen j := by
            rw [hend]; change martEpochStart j + martEpochLen j - martEpochStart j = martEpochLen j; omega
          rw [hsub] at hg
          have hpow_ge : (3 / 4 : ℝ) * (1 / 6 : ℝ) * (y₂ : ℝ) ≤ (3 : ℝ) ^ (martEpochLen j) * martBeta := by
            have hy2ub : (y₂ : ℝ) ≤ 7 * (3 : ℝ) ^ 13 * ((j + 1 : ℕ) : ℝ) ^ 5 := by
              exact_mod_cast (targetY_succ_bounds j).2.1
            have hlog_pow : ((j + 1 : ℕ) : ℝ) ^ 5 ≤ (3 : ℝ) ^ (5 * (Nat.log 2 (j + 1) + 1)) := by
              have h2lt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (j + 1)
              have h3le : j + 1 ≤ 3 ^ (Nat.log 2 (j + 1) + 1) :=
                h2lt.le.trans (Nat.pow_le_pow_left (by norm_num) _)
              have h5 : (j + 1) ^ 5 ≤ (3 ^ (Nat.log 2 (j + 1) + 1)) ^ 5 := Nat.pow_le_pow_left h3le 5
              rw [← pow_mul, mul_comm] at h5; exact_mod_cast h5
            have hlen : (3 : ℝ) ^ (martEpochLen j) = (3 : ℝ) ^ martL0 * (3 : ℝ) ^ (5 * (Nat.log 2 (j + 1) + 1)) := by
              unfold martEpochLen; rw [pow_add]
            rw [hlen]
            calc (3 / 4 : ℝ) * (1 / 6 : ℝ) * (y₂ : ℝ)
                ≤ (3 / 4 : ℝ) * (1 / 6 : ℝ) * (7 * (3 : ℝ) ^ 13 * ((j + 1 : ℕ) : ℝ) ^ 5) :=
                  mul_le_mul_of_nonneg_left hy2ub (by norm_num)
              _ ≤ (7 * (3 : ℝ) ^ 13 * (1 / 6 : ℝ)) * ((j + 1 : ℕ) : ℝ) ^ 5 := by
                  have hnn5 : (0 : ℝ) ≤ (3 : ℝ) ^ 13 * ((j + 1 : ℕ) : ℝ) ^ 5 := by positivity
                  linarith
              _ ≤ ((3 : ℝ) ^ martL0 * martBeta) * (3 : ℝ) ^ (5 * (Nat.log 2 (j + 1) + 1)) :=
                  mul_le_mul martL0_pow_bound hlog_pow (by positivity) (mul_nonneg (by positivity) martBeta_pos.le)
              _ = (3 : ℝ) ^ martL0 * (3 : ℝ) ^ (5 * (Nat.log 2 (j + 1) + 1)) * martBeta := by ring
          have hδb : (3 / 4 : ℝ) * (martStateSeq (k + 1)).2 * (y₂ : ℝ) ≤ (3 / 4 : ℝ) * (1 / 6 : ℝ) * (y₂ : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hδ_next_le.trans hδle) (by norm_num : (0 : ℝ) ≤ 3 / 4))
              (Nat.cast_nonneg (α := ℝ) y₂)
          exact (hδb.trans hpow_ge).trans hg
      have huntouch_next : ∀ j' : ℕ, k + 1 + 13 ≤ martEpochStart j' → ∀ x : ℕ,
          x % 3 ^ (13 + (code27 j').2) = targetY (j' + 1) % 3 ^ (13 + (code27 j').2) →
          (martStateSeq (k + 1)).1 x = syrDensity 13 5 := by
        intro j' hj' x hx
        rw [hρ_eq]; dsimp only
        have hjj' : j < j' := by
          by_contra hle
          have := martEpochStart_strictMono.monotone (not_lt.1 hle)
          have := hj_spec.1; omega
        have hne1 : x % 3 ^ n ≠ y₁ % 3 ^ n := by
          intro heq
          dsimp only [y₁] at heq
          cases hj_eq : j with
          | zero =>
            rw [hj_eq] at heq
            have hdvd1 : 3 ^ 13 ∣ 3 ^ n := pow_dvd_pow 3 (by omega)
            have hdvd2 : 3 ^ 13 ∣ 3 ^ (13 + (code27 j').2) := pow_dvd_pow 3 (by omega)
            have h5 : x % 3 ^ 13 = 5 := by
              rw [← Nat.mod_mod_of_dvd x hdvd2, hx, Nat.mod_mod_of_dvd _ hdvd2, targetY_succ_mod_thirteen]
            have h1 : x % 3 ^ 13 = 1 % 3 ^ 13 := by
              change x % 3 ^ n = 1 % 3 ^ n at heq
              rw [← Nat.mod_mod_of_dvd x hdvd1, heq, Nat.mod_mod_of_dvd 1 hdvd1]
            rw [h5] at h1; exact absurd h1 (by decide)
          | succ j0 =>
            rw [hj_eq] at heq hjj'
            have hdep1 : 13 + min (code27 j0).2 (code27 j').2 ≤ n := by
              have := martCode_depth_le_start j0
              have : martEpochStart j0 ≤ n :=
                (martEpochStart_strictMono.monotone (show j0 ≤ j0 + 1 by omega)).trans (by rw [← hj_eq]; exact hj_spec.1)
              omega
            have hdep2 : 13 + min (code27 j0).2 (code27 j').2 ≤ 13 + (code27 j').2 := by omega
            have hcol : targetY (j0 + 1) % 3 ^ (13 + min (code27 j0).2 (code27 j').2) =
                targetY (j' + 1) % 3 ^ (13 + min (code27 j0).2 (code27 j').2) := by
              rw [← Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hdep1), ← heq,
                  Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hdep1),
                  ← Nat.mod_mod_of_dvd x (pow_dvd_pow 3 hdep2), hx,
                  Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hdep2)]
            exact targetY_succ_disjoint (by omega : j0 ≠ j') hcol
        have hne2 : x % 3 ^ n ≠ y₂ % 3 ^ n := by
          intro heq
          have hdep1 : 13 + min (code27 j).2 (code27 j').2 ≤ n := by
            have := martCode_depth_le_start j; have := hj_spec.1; omega
          have hdep2 : 13 + min (code27 j).2 (code27 j').2 ≤ 13 + (code27 j').2 := by omega
          have hcol : targetY (j + 1) % 3 ^ (13 + min (code27 j).2 (code27 j').2) =
              targetY (j' + 1) % 3 ^ (13 + min (code27 j).2 (code27 j').2) := by
            rw [← Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hdep1), ← heq,
                Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hdep1),
                ← Nat.mod_mod_of_dvd x (pow_dvd_pow 3 hdep2), hx,
                Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hdep2)]
          exact targetY_succ_disjoint (by omega : j ≠ j') hcol
        rw [martBump_zero_of_mod_ne hne1, martBump_zero_of_mod_ne hne2, mul_zero, mul_zero, add_zero, add_zero]
        exact huntouch j' (by omega) x hx
      refine ⟨hnn_next,
              fun x => by
                change (martStateSeq (k + 1)).1 (x + 3 ^ (n + 1)) = (martStateSeq (k + 1)).1 x
                rw [hρ_eq]; dsimp only; rw [hper_lift, martBump_periodic, martBump_periodic],
              ?_, ⟨hδ_next_pos, hδ_next_le.trans hδle⟩, ?_, huntouch_next, fun h => by omega, ?_, ?_⟩
      · change (∑ r ∈ Finset.range (3 ^ (n + 1)), (martStateSeq (k + 1)).1 r) / (3 : ℝ) ^ (n + 1) = 1
        rw [hρ_eq]; dsimp only
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hmean_lift, martBump_sum_range, martBump_sum_range, mul_zero, mul_zero, add_zero, add_zero,
            div_self (by positivity)]
      · have hDnext : martDefect (k + 1 + 13) =
            martDefect (k + 13) + martAmp1 k * bumpDefect n y₁ + martAmp2 k * bumpDefect n y₂ := by
          have hDk : martDefect (k + 13) =
              ∑' x : ℕ, if x % 2 = 1 then (martStateSeq k).1 x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0 := by
            unfold martDefect; exact tsum_congr fun x => by rw [martRho_ge13 k x]
          rw [hDk]
          unfold martDefect bumpDefect
          have hc : ∀ x : ℕ, (if x % 2 = 1 then martRho (k + 1 + 13) x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0) =
              ((if x % 2 = 1 then (martStateSeq k).1 x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0) +
               martAmp1 k * (if x % 2 = 1 then martBump n y₁ x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0)) +
              martAmp2 k * (if x % 2 = 1 then martBump n y₂ x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0) := by
            intro x; rw [martRho_ge13 (k + 1) x, hρ_eq]; dsimp only; split_ifs <;> ring
          simp_rw [hc]
          rw [(hρ_sum.add ((summable_martBump_defect n y₁).mul_left _)).tsum_add
              ((summable_martBump_defect n y₂).mul_left _),
              hρ_sum.tsum_add ((summable_martBump_defect n y₁).mul_left _),
              tsum_mul_left, tsum_mul_left]
        rw [hDnext, hDeq, hδ_eq]; ring
      · intro _
        by_cases hsame : n + 1 < martEpochStart (j + 1)
        · have heq_ep : martEpochOf (k + 1 + 13) = j := martEpochOf_eq (by omega) hsame
          rw [heq_ep, hρ_eq]; dsimp only
          have hmb11 : martBump n y₁ y₁ = 1 := by unfold martBump; simp
          rw [hmb11, hmb21, mul_one, mul_zero, add_zero]
          have hact_k := hact hk2ge
          have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_next_le (by norm_num : (0 : ℝ) ≤ 3 / 4))
            (Nat.cast_nonneg (α := ℝ) y₁)
          linarith
        · have hend : n + 1 = martEpochStart (j + 1) := by have := hj_spec.2; omega
          have heq_ep : martEpochOf (k + 1 + 13) = j + 1 :=
            martEpochOf_eq (by omega) (by rw [hend]; change martEpochStart (j + 1) < martEpochStart (j + 1) + martEpochLen (j + 1); have := martEpochLen_ge_ten (j + 1); omega)
          rw [heq_ep]; exact hpump_end hend
      · intro j' hlo hhi
        by_cases hj'eq : j' = j
        · subst hj'eq; exact hpump_after
        · have hend : n + 1 = martEpochStart (j + 1) := by
            by_contra hne
            have hlt : n + 1 < martEpochStart (j + 1) := by have := hj_spec.2; omega
            rcases lt_or_gt_of_ne hj'eq with h1 | h2
            · have := martEpochStart_strictMono.monotone (show j' + 1 ≤ j by omega); have := hj_spec.1; omega
            · have := martEpochStart_strictMono.monotone (show j + 1 ≤ j' by omega); omega
          have hj'succ : j' = j + 1 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with h1 | h2
            · have := martEpochStart_strictMono.monotone (show j' + 1 ≤ j by omega); have := hj_spec.1; omega
            · have := martEpochStart_strictMono h2; omega
          subst hj'succ; right
          have hsub0 : k + 1 + 13 - martEpochStart (j + 1) = 0 := by omega
          rw [hsub0, pow_zero, one_mul, huntouch_next (j + 1) (by omega) (targetY (j + 2)) rfl]
          exact martBeta_le_syrDensity_13_5

private lemma martAmp_bounds (k : ℕ) :
    0 ≤ martAmp1 k ∧ martAmp1 k ≤ 14 * (3 : ℝ) ^ 13 * ((k + 14 : ℕ) : ℝ) ^ 5 ∧
    0 ≤ martAmp2 k ∧ martAmp2 k ≤ 14 * (3 : ℝ) ^ 13 * ((k + 14 : ℕ) : ℝ) ^ 5 := by
  rcases martInv k with ⟨hnn, _, _, ⟨hδpos, hδle⟩, _, _, _, _, _⟩
  by_cases hk2 : k < 2
  · have h1lt : 1 < 3 ^ (k + 13) := by
      have : 3 ^ 1 ≤ 3 ^ (k + 13) := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    have hA1 := bumpHarm_bounds (k + 13) 1 (by norm_num) h1lt
    have hA1pos : 0 < bumpHarm (k + 13) 1 := (by norm_num : (0 : ℝ) < 2 / (3 * (1 : ℕ))).trans_le hA1.1
    unfold martAmp1 martAmp2; simp only [hk2, ↓reduceIte]
    refine ⟨div_nonneg hδpos.le hA1pos.le, ?_, le_rfl, by positivity⟩
    have hdiv : (martStateSeq k).2 / bumpHarm (k + 13) 1 ≤ (1 / 6 : ℝ) / (2 / 3 : ℝ) :=
      div_le_div₀ (by norm_num) hδle (by norm_num) (by simpa using hA1.1)
    have hbig : (1 : ℝ) ≤ ((k + 14 : ℕ) : ℝ) ^ 5 := by exact_mod_cast Nat.one_le_pow 5 (k + 14) (by omega)
    nlinarith
  · have hn15 : 15 ≤ k + 13 := by omega
    set j := martEpochOf (k + 13)
    have hj_spec : martEpochStart j ≤ k + 13 ∧ k + 13 < martEpochStart (j + 1) := martEpochOf_spec hn15
    have hj_le : j + 1 ≤ k + 14 := by have := martEpochStart_ge j; omega
    have hy1lt : targetY j < 3 ^ (k + 13) := martTarget_active_lt_pow hn15
    have hy2lt : targetY (j + 1) < 3 ^ (k + 13) := martTarget_lt_pow hj_spec.1
    have hA1 := bumpHarm_bounds (k + 13) (targetY j) (targetY_pos j) hy1lt
    have hA2 := bumpHarm_bounds (k + 13) (targetY (j + 1)) (targetY_pos (j + 1)) hy2lt
    have hA1pos : 0 < bumpHarm (k + 13) (targetY j) :=
      (div_pos (by norm_num) (mul_pos (by norm_num) (Nat.cast_pos.2 (targetY_pos j)))).trans_le hA1.1
    have hA2pos : 0 < bumpHarm (k + 13) (targetY (j + 1)) :=
      (div_pos (by norm_num) (mul_pos (by norm_num) (Nat.cast_pos.2 (targetY_pos (j + 1))))).trans_le hA2.1
    have ha2_eq : martAmp2 k = min (2 * (martStateSeq k).1 (targetY (j + 1)))
        (((3 / 4 : ℝ) * (martStateSeq k).2) / bumpHarm (k + 13) (targetY (j + 1))) := by
      unfold martAmp2; simp only [hk2, ↓reduceIte]; rfl
    have ha1_eq : martAmp1 k = ((martStateSeq k).2 - martAmp2 k * bumpHarm (k + 13) (targetY (j + 1))) /
        bumpHarm (k + 13) (targetY j) := by
      unfold martAmp1; simp only [hk2, ↓reduceIte, ha2_eq]; rfl
    have ha₂_nn : 0 ≤ martAmp2 k := by rw [ha2_eq]; exact le_min (by linarith [hnn (targetY (j + 1))]) (by positivity)
    have ha₂_bud : martAmp2 k * bumpHarm (k + 13) (targetY (j + 1)) ≤ (3 / 4 : ℝ) * (martStateSeq k).2 := by
      rw [ha2_eq]; exact (le_div_iff₀ hA2pos).1 (min_le_right _ _)
    have hy₂_ub : (targetY (j + 1) : ℝ) ≤ 7 * (3 : ℝ) ^ 13 * ((k + 14 : ℕ) : ℝ) ^ 5 := by
      have h1 := (targetY_succ_bounds j).2.1
      have h2 := Nat.pow_le_pow_left hj_le 5
      exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
    have hy₁_ub : (targetY j : ℝ) ≤ 7 * (3 : ℝ) ^ 13 * ((k + 14 : ℕ) : ℝ) ^ 5 := by
      cases hj_eq : j with
      | zero =>
        change (1 : ℝ) ≤ 7 * (3 : ℝ) ^ 13 * ((k + 14 : ℕ) : ℝ) ^ 5
        have h1 : (1 : ℝ) ≤ ((k + 14 : ℕ) : ℝ) ^ 5 := by exact_mod_cast Nat.one_le_pow 5 (k + 14) (by omega)
        have h2 : (1 : ℝ) ≤ 7 * (3 : ℝ) ^ 13 := by norm_num
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ (7 * (3 : ℝ) ^ 13) * ((k + 14 : ℕ) : ℝ) ^ 5 := mul_le_mul h2 h1 (by positivity) (by positivity)
      | succ j' =>
        have h1 := (targetY_succ_bounds j').2.1
        have h2 := Nat.pow_le_pow_left (show j' + 1 ≤ k + 14 by rw [← hj_eq]; omega) 5
        exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
    have ha₂_ub : martAmp2 k ≤ 14 * (3 : ℝ) ^ 13 * ((k + 14 : ℕ) : ℝ) ^ 5 := by
      have h1 : martAmp2 k ≤ ((3 / 4 : ℝ) * (martStateSeq k).2) / bumpHarm (k + 13) (targetY (j + 1)) := by
        rw [ha2_eq]; exact min_le_right _ _
      have h2 : ((3 / 4 : ℝ) * (martStateSeq k).2) / bumpHarm (k + 13) (targetY (j + 1)) ≤
          (3 / 4 : ℝ) * (1 / 6 : ℝ) / (2 / (3 * (targetY (j + 1) : ℝ))) :=
        div_le_div₀ (by positivity) (by linarith)
          (div_pos (by norm_num) (mul_pos (by norm_num) (Nat.cast_pos.2 (targetY_pos (j + 1))))) hA2.1
      have h3 : (3 / 4 : ℝ) * (1 / 6 : ℝ) / (2 / (3 * (targetY (j + 1) : ℝ))) =
          (3 / 16 : ℝ) * (targetY (j + 1) : ℝ) := by
        have hy2p : (0 : ℝ) < (targetY (j + 1) : ℝ) := by exact_mod_cast targetY_pos (j + 1)
        field_simp [hy2p.ne']; ring
      have h4 : (3 / 16 : ℝ) * (targetY (j + 1) : ℝ) ≤ 2 * (targetY (j + 1) : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (targetY (j + 1))]
      have h5 : 2 * (targetY (j + 1) : ℝ) ≤ 14 * (3 : ℝ) ^ 13 * ((k + 14 : ℕ) : ℝ) ^ 5 := by linarith
      exact h1.trans (h2.trans (by linarith))
    have ha₁_nn : 0 ≤ martAmp1 k := by rw [ha1_eq]; exact div_nonneg (by linarith) hA1pos.le
    have ha₁_ub : martAmp1 k ≤ 14 * (3 : ℝ) ^ 13 * ((k + 14 : ℕ) : ℝ) ^ 5 := by
      rw [ha1_eq]
      have hs1 : (martStateSeq k).2 - martAmp2 k * bumpHarm (k + 13) (targetY (j + 1)) ≤ 1 / 6 := by
        linarith [mul_nonneg ha₂_nn hA2pos.le]
      have h2 : ((martStateSeq k).2 - martAmp2 k * bumpHarm (k + 13) (targetY (j + 1))) /
          bumpHarm (k + 13) (targetY j) ≤ (1 / 6 : ℝ) / (2 / (3 * (targetY j : ℝ))) :=
        div_le_div₀ (by positivity) hs1
          (div_pos (by norm_num) (mul_pos (by norm_num) (Nat.cast_pos.2 (targetY_pos j)))) hA1.1
      have h3 : (1 / 6 : ℝ) / (2 / (3 * (targetY j : ℝ))) = (1 / 4 : ℝ) * (targetY j : ℝ) := by
        have hy1p : (0 : ℝ) < (targetY j : ℝ) := by exact_mod_cast targetY_pos j
        field_simp [hy1p.ne']; ring
      have h4 : (1 / 4 : ℝ) * (targetY j : ℝ) ≤ 2 * (targetY j : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (targetY j)]
      have h5 : 2 * (targetY j : ℝ) ≤ 14 * (3 : ℝ) ^ 13 * ((k + 14 : ℕ) : ℝ) ^ 5 := by linarith
      exact h2.trans (by linarith)
    exact ⟨ha₁_nn, ha₁_ub, ha₂_nn, ha₂_ub⟩

private lemma mart_l1_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∑ r ∈ Finset.range (3 ^ (n + 1)), |martRho (n + 1) r - martRho n r|) / (3 ^ (n + 1) : ℝ) ≤
        C * (1 / 2 : ℝ) ^ n := by
  have hpoly_exp : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 5 ≤ 1000000 * (3 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      by_cases hk : k < 12
      · interval_cases k <;> norm_num
      · have hk12 : 12 ≤ k := not_lt.1 hk
        have hstep : ((k + 2 : ℕ) : ℝ) ^ 5 ≤ (3 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 5 := by
          set m : ℝ := ((k - 12 : ℕ) : ℝ)
          have hm0 : 0 ≤ m := Nat.cast_nonneg _
          have hk1 : ((k + 1 : ℕ) : ℝ) = m + 13 := by
            have hnat : k + 1 = (k - 12) + 13 := by omega
            dsimp [m]; exact_mod_cast hnat
          have hk2 : ((k + 2 : ℕ) : ℝ) = m + 14 := by
            have hnat : k + 2 = (k - 12) + 14 := by omega
            dsimp [m]; exact_mod_cast hnat
          rw [hk1, hk2]
          have hdiff : (3 / 2 : ℝ) * (m + 13) ^ 5 - (m + 14) ^ 5 =
              (1 / 2 : ℝ) * m ^ 5 + (55 / 2 : ℝ) * m ^ 4 + (575 : ℝ) * m ^ 3 +
              (5515 : ℝ) * m ^ 2 + (44255 / 2 : ℝ) * m + (38231 / 2 : ℝ) := by ring
          have hpos : 0 ≤ (1 / 2 : ℝ) * m ^ 5 + (55 / 2 : ℝ) * m ^ 4 + (575 : ℝ) * m ^ 3 +
              (5515 : ℝ) * m ^ 2 + (44255 / 2 : ℝ) * m + (38231 / 2 : ℝ) := by positivity
          linarith
        calc ((k + 1 + 1 : ℕ) : ℝ) ^ 5
            ≤ (3 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 5 := hstep
          _ ≤ (3 / 2 : ℝ) * (1000000 * (3 / 2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = 1000000 * (3 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  refine ⟨56 * (3 : ℝ) ^ 13 * 1000000, by positivity, fun n => ?_⟩
  by_cases hn : n < 13
  · have hle2 : (∑ r ∈ Finset.range (3 ^ (n + 1)), |martRho (n + 1) r - martRho n r|) / (3 ^ (n + 1) : ℝ) ≤ 2 := by
      have htri : ∑ r ∈ Finset.range (3 ^ (n + 1)), |martRho (n + 1) r - martRho n r| ≤
          ∑ r ∈ Finset.range (3 ^ (n + 1)), (martRho (n + 1) r + martRho n r) := by
        refine Finset.sum_le_sum fun r _ => ?_
        have h1 : 0 ≤ martRho (n + 1) r := by rw [martRho_le13 (by omega)]; exact syrDensity_nonneg _ _
        have h2 : 0 ≤ martRho n r := by rw [martRho_le13 (by omega)]; exact syrDensity_nonneg _ _
        rw [abs_le]; constructor <;> linarith
      have hs1 : ∑ r ∈ Finset.range (3 ^ (n + 1)), martRho (n + 1) r = (3 : ℝ) ^ (n + 1) := by
        rw [Finset.sum_congr rfl fun r _ => martRho_le13 (by omega) r]
        have := syrDensity_haar_mean_one (n + 1); rwa [div_eq_iff (by positivity), one_mul] at this
      have hs2 : ∑ r ∈ Finset.range (3 ^ (n + 1)), martRho n r = (3 : ℝ) ^ (n + 1) := by
        rw [Finset.sum_congr rfl fun r _ => martRho_le13 (by omega) r]
        have h3 : 3 ^ (n + 1) = 3 ^ n + 3 ^ n + 3 ^ n := by rw [pow_succ]; ring
        have hsn : ∑ r ∈ Finset.range (3 ^ n), syrDensity n r = (3 : ℝ) ^ n := by
          have := syrDensity_haar_mean_one n; rwa [div_eq_iff (by positivity), one_mul] at this
        rw [h3, Finset.sum_range_add, Finset.sum_range_add]
        have ha : ∑ r ∈ Finset.range (3 ^ n), syrDensity n (3 ^ n + r) = (3 : ℝ) ^ n := by
          rw [Finset.sum_congr rfl fun r _ => by rw [add_comm, syrDensity_periodic], hsn]
        have hb : ∑ r ∈ Finset.range (3 ^ n), syrDensity n (3 ^ n + 3 ^ n + r) = (3 : ℝ) ^ n := by
          rw [Finset.sum_congr rfl fun r _ => by
            have : 3 ^ n + 3 ^ n + r = r + 3 ^ n + 3 ^ n := by ring
            rw [this, syrDensity_periodic, syrDensity_periodic], hsn]
        rw [hsn, ha, hb, pow_succ]; ring
      rw [Finset.sum_add_distrib, hs1, hs2] at htri
      rw [div_le_iff₀ (by positivity)]; linarith
    have hpow : (1 / 2 : ℝ) ^ 13 ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hnum : (2 : ℝ) ≤ 56 * (3 : ℝ) ^ 13 * 1000000 * (1 / 2 : ℝ) ^ 13 := by norm_num
    nlinarith
  · set k := n - 13
    have hnk : n = k + 13 := by omega
    have hnk1 : n + 1 = (k + 1) + 13 := by omega
    have hamp := martAmp_bounds k
    have hsum_abs : ∑ r ∈ Finset.range (3 ^ (n + 1)), |martRho (n + 1) r - martRho n r| ≤
        56 * (3 : ℝ) ^ 13 * ((n + 1 : ℕ) : ℝ) ^ 5 := by
      by_cases hk2 : k < 2
      · have h1lt : 1 < 3 ^ n := by
          have : 3 ^ 1 ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega); omega
        have hdiff : ∀ r, |martRho (n + 1) r - martRho n r| = martAmp1 k * |martBump n 1 r| := by
          intro r; rw [hnk1, martRho_ge13 (k + 1) r, hnk, martRho_ge13 k r, (martStateSeq_succ_warmup hk2).1]
          dsimp only; rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hamp.1]
        simp_rw [hdiff, ← Finset.mul_sum, martBump_l1_sum_range n 1 h1lt]
        have hkeq : k + 14 = n + 1 := by omega
        rw [hkeq] at hamp; nlinarith [hamp.2.1]
      · have hn15 : 15 ≤ n := by omega
        have hj_spec := martEpochOf_spec hn15
        have hy1lt : targetY (martEpochOf n) < 3 ^ n := martTarget_active_lt_pow hn15
        have hy2lt : targetY (martEpochOf n + 1) < 3 ^ n := martTarget_lt_pow hj_spec.1
        have hdiff : ∀ r, |martRho (n + 1) r - martRho n r| ≤
            martAmp1 k * |martBump n (targetY (martEpochOf n)) r| +
            martAmp2 k * |martBump n (targetY (martEpochOf n + 1)) r| := by
          intro r; rw [hnk1, martRho_ge13 (k + 1) r, hnk, martRho_ge13 k r, (martStateSeq_succ_epoch hk2).1]
          dsimp only; simp only [← hnk]
          have : (martStateSeq k).1 r + martAmp1 k * martBump n (targetY (martEpochOf n)) r +
              martAmp2 k * martBump n (targetY (martEpochOf n + 1)) r - (martStateSeq k).1 r =
              martAmp1 k * martBump n (targetY (martEpochOf n)) r +
              martAmp2 k * martBump n (targetY (martEpochOf n + 1)) r := by ring
          rw [this]
          calc |martAmp1 k * martBump n (targetY (martEpochOf n)) r +
                martAmp2 k * martBump n (targetY (martEpochOf n + 1)) r|
              ≤ |martAmp1 k * martBump n (targetY (martEpochOf n)) r| +
                |martAmp2 k * martBump n (targetY (martEpochOf n + 1)) r| := abs_add_le _ _
            _ = martAmp1 k * |martBump n (targetY (martEpochOf n)) r| +
                martAmp2 k * |martBump n (targetY (martEpochOf n + 1)) r| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hamp.1, abs_of_nonneg hamp.2.2.1]
        calc ∑ r ∈ Finset.range (3 ^ (n + 1)), |martRho (n + 1) r - martRho n r|
            ≤ ∑ r ∈ Finset.range (3 ^ (n + 1)),
                (martAmp1 k * |martBump n (targetY (martEpochOf n)) r| +
                 martAmp2 k * |martBump n (targetY (martEpochOf n + 1)) r|) :=
              Finset.sum_le_sum fun r _ => hdiff r
          _ = martAmp1 k * 2 + martAmp2 k * 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                  martBump_l1_sum_range n _ hy1lt, martBump_l1_sum_range n _ hy2lt]
          _ ≤ 56 * (3 : ℝ) ^ 13 * ((n + 1 : ℕ) : ℝ) ^ 5 := by
              have hkeq : k + 14 = n + 1 := by omega
              rw [hkeq] at hamp; nlinarith [hamp.2.1, hamp.2.2.2]
    calc (∑ r ∈ Finset.range (3 ^ (n + 1)), |martRho (n + 1) r - martRho n r|) / (3 ^ (n + 1) : ℝ)
        ≤ (56 * (3 : ℝ) ^ 13 * ((n + 1 : ℕ) : ℝ) ^ 5) / (3 : ℝ) ^ (n + 1) :=
          div_le_div_of_nonneg_right hsum_abs (by positivity)
      _ ≤ (56 * (3 : ℝ) ^ 13 * (1000000 * (3 / 2 : ℝ) ^ n)) / (3 : ℝ) ^ (n + 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hpoly_exp n) (by positivity)) (by positivity)
      _ = (56 * (3 : ℝ) ^ 13 * 1000000 / 3) * (1 / 2 : ℝ) ^ n := by
          have hpow : (3 / 2 : ℝ) ^ n / (3 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by
            rw [← div_pow]; norm_num
          rw [pow_succ]; calc
            56 * (3 : ℝ) ^ 13 * (1000000 * (3 / 2 : ℝ) ^ n) / ((3 : ℝ) ^ n * 3)
              = (56 * (3 : ℝ) ^ 13 * 1000000 / 3) * ((3 / 2 : ℝ) ^ n / (3 : ℝ) ^ n) := by ring
            _ = (56 * (3 : ℝ) ^ 13 * 1000000 / 3) * (1 / 2 : ℝ) ^ n := by rw [hpow]
      _ ≤ 56 * (3 : ℝ) ^ 13 * 1000000 * (1 / 2 : ℝ) ^ n := by
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
          nlinarith [show (0 : ℝ) ≤ 56 * (3 : ℝ) ^ 13 * 1000000 by positivity]

private lemma mart_lq_bound (q : ℝ) (hq1 : 1 ≤ q) :
    ∃ C_q : ℝ, ∀ n : ℕ,
      (∑ r ∈ Finset.range (3 ^ n), (martRho n r) ^ q) / (3 ^ n : ℝ) ≤ C_q := by
  set T1 : ℕ := martEpochStart 1
  have hT1_ge : 15 ≤ T1 := by have := martEpochStart_ge 1; omega
  set M0 : ℝ := (2 : ℝ) ^ 13 + ∑ k ∈ Finset.range (T1 - 13), (martAmp1 k + martAmp2 k)
  have hM0_ge : (2 : ℝ) ^ 13 ≤ M0 := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (T1 - 13), (martAmp1 k + martAmp2 k) :=
      Finset.sum_nonneg fun k _ => add_nonneg (martAmp_bounds k).1 (martAmp_bounds k).2.2.1
    dsimp [M0]; linarith
  set K0 : ℝ := 56 * (3 : ℝ) ^ 13 * ((16 + (martL0 + 10) : ℝ) ^ 6)
  have hK0_pos : 0 < K0 := by positivity
  let B : ℕ → ℝ := fun j => M0 + K0 * ((j + 3 : ℕ) : ℝ) ^ 12
  have hB_pos : ∀ j, 0 < B j := fun j => by dsimp [B]; positivity
  -- Pointwise cylinder bound
  have hpoint : ∀ (n x : ℕ),
      martRho n x ≤ M0 ∨
      ∃ j : ℕ, martEpochStart j < n ∧
        x % 3 ^ (martEpochStart j) = targetY (j + 1) % 3 ^ (martEpochStart j) ∧
        martRho n x ≤ B j := by
    intro n x
    by_cases hn13 : n ≤ 13
    · left; rw [martRho_le13 hn13 x]
      exact (syrDensity_le_two_pow n x).trans ((pow_le_pow_right₀ (by norm_num) hn13).trans hM0_ge)
    · by_cases hhit : ∃ j : ℕ, martEpochStart j < n ∧
          x % 3 ^ (martEpochStart j) = targetY (j + 1) % 3 ^ (martEpochStart j)
      · rcases hhit with ⟨j₀, hj₀_lt, hj₀_mod⟩
        right; refine ⟨j₀, hj₀_lt, hj₀_mod, ?_⟩
        have hcyl : x % 3 ^ (13 + (code27 j₀).2) = targetY (j₀ + 1) % 3 ^ (13 + (code27 j₀).2) := by
          have hdvd : 3 ^ (13 + (code27 j₀).2) ∣ 3 ^ (martEpochStart j₀) :=
            pow_dvd_pow 3 (by have := martCode_depth_le_start j₀; omega)
          rw [← Nat.mod_mod_of_dvd x hdvd, hj₀_mod, Nat.mod_mod_of_dvd _ hdvd]
        have hstep_le : ∀ k : ℕ, (martStateSeq k).1 x ≤
            (2 : ℝ) ^ 13 + ∑ m ∈ (Finset.range k).filter (fun m =>
              martEpochStart j₀ ≤ m + 13 ∧ m + 13 < martEpochStart (j₀ + 2)),
              (martAmp1 m + martAmp2 m) := by
          intro k
          induction k with
          | zero => simp [martStateSeq]; exact syrDensity_le_two_pow 13 x
          | succ m ihm =>
            have hampm := martAmp_bounds m
            have hdiff : (martStateSeq (m + 1)).1 x - (martStateSeq m).1 x ≤
                if martEpochStart j₀ ≤ m + 13 ∧ m + 13 < martEpochStart (j₀ + 2) then
                  martAmp1 m + martAmp2 m
                else 0 := by
              by_cases hin : martEpochStart j₀ ≤ m + 13 ∧ m + 13 < martEpochStart (j₀ + 2)
              · simp only [hin, and_self, ↓reduceIte]
                by_cases hm2 : m < 2
                · rw [(martStateSeq_succ_warmup hm2).1]; dsimp only
                  have hb := (abs_le.1 (martBump_abs_le_one (m + 13) 1 x)).2
                  have ha1 : martAmp1 m * martBump (m + 13) 1 x ≤ martAmp1 m := by nlinarith [hampm.1]
                  linarith [hampm.2.2.1]
                · rw [(martStateSeq_succ_epoch hm2).1]; dsimp only
                  have hb1 := (abs_le.1 (martBump_abs_le_one (m + 13) (targetY (martEpochOf (m + 13))) x)).2
                  have hb2 := (abs_le.1 (martBump_abs_le_one (m + 13) (targetY (martEpochOf (m + 13) + 1)) x)).2
                  have ha1 : martAmp1 m * martBump (m + 13) (targetY (martEpochOf (m + 13))) x ≤ martAmp1 m := by
                    nlinarith [hampm.1]
                  have ha2 : martAmp2 m * martBump (m + 13) (targetY (martEpochOf (m + 13) + 1)) x ≤ martAmp2 m := by
                    nlinarith [hampm.2.2.1]
                  linarith
              · simp only [hin, ↓reduceIte]
                by_cases hm2 : m < 2
                · rw [(martStateSeq_succ_warmup hm2).1]; dsimp only
                  have h13 : x % 3 ^ 13 = 5 := by
                    have hdvd : 3 ^ 13 ∣ 3 ^ (13 + (code27 j₀).2) := pow_dvd_pow 3 (by omega)
                    rw [← Nat.mod_mod_of_dvd x hdvd, hcyl, Nat.mod_mod_of_dvd _ hdvd, targetY_succ_mod_thirteen]
                  have hne : x % 3 ^ (m + 13) ≠ 1 % 3 ^ (m + 13) := by
                    intro heq
                    have hdvd : 3 ^ 13 ∣ 3 ^ (m + 13) := pow_dvd_pow 3 (by omega)
                    have h51 : x % 3 ^ 13 = 1 % 3 ^ 13 := by
                      rw [← Nat.mod_mod_of_dvd x hdvd, heq, Nat.mod_mod_of_dvd 1 hdvd]
                    rw [h13] at h51; exact absurd h51 (by decide)
                  rw [martBump_zero_of_mod_ne hne]; linarith
                · rw [(martStateSeq_succ_epoch hm2).1]; dsimp only
                  set j := martEpochOf (m + 13)
                  have hj_spec : martEpochStart j ≤ m + 13 ∧ m + 13 < martEpochStart (j + 1) :=
                    martEpochOf_spec (show 15 ≤ m + 13 by omega)
                  have hj_ne0 : j ≠ j₀ := by
                    intro heq
                    have h1 : martEpochStart j₀ ≤ m + 13 := by rw [← heq]; exact hj_spec.1
                    have h2 : m + 13 < martEpochStart (j₀ + 2) := by
                      have := hj_spec.2; rw [heq] at this
                      exact this.trans_le (martEpochStart_strictMono.monotone (Nat.le_succ _))
                    exact hin ⟨h1, h2⟩
                  have hj_ne1 : j ≠ j₀ + 1 := by
                    intro heq
                    have h1 : martEpochStart j₀ ≤ m + 13 :=
                      (martEpochStart_strictMono.monotone (show j₀ ≤ j₀ + 1 by omega)).trans (by rw [← heq]; exact hj_spec.1)
                    have h2 : m + 13 < martEpochStart (j₀ + 2) := by
                      have := hj_spec.2; rwa [heq] at this
                    exact hin ⟨h1, h2⟩
                  have hne1 : x % 3 ^ (m + 13) ≠ targetY j % 3 ^ (m + 13) := by
                    intro heq
                    cases hj_case : j with
                    | zero =>
                      have hdvd1 : 3 ^ 13 ∣ 3 ^ (m + 13) := pow_dvd_pow 3 (by omega)
                      have hdvd2 : 3 ^ 13 ∣ 3 ^ (13 + (code27 j₀).2) := pow_dvd_pow 3 (by omega)
                      have h5 : x % 3 ^ 13 = 5 := by
                        rw [← Nat.mod_mod_of_dvd x hdvd2, hcyl, Nat.mod_mod_of_dvd _ hdvd2, targetY_succ_mod_thirteen]
                      have h1 : x % 3 ^ 13 = 1 % 3 ^ 13 := by
                        rw [hj_case] at heq
                        change x % 3 ^ (m + 13) = 1 % 3 ^ (m + 13) at heq
                        rw [← Nat.mod_mod_of_dvd x hdvd1, heq, Nat.mod_mod_of_dvd 1 hdvd1]
                      rw [h5] at h1; exact absurd h1 (by decide)
                    | succ j' =>
                      rw [hj_case] at heq hj_spec hj_ne1
                      have hdep1 : 13 + min (code27 j').2 (code27 j₀).2 ≤ m + 13 := by
                        have h1 := martCode_depth_le_start j'
                        have h2 : martEpochStart j' ≤ m + 13 :=
                          (martEpochStart_strictMono.monotone (Nat.le_succ j')).trans hj_spec.1
                        omega
                      have hdep2 : 13 + min (code27 j').2 (code27 j₀).2 ≤ 13 + (code27 j₀).2 := by omega
                      have hcol : targetY (j' + 1) % 3 ^ (13 + min (code27 j').2 (code27 j₀).2) =
                          targetY (j₀ + 1) % 3 ^ (13 + min (code27 j').2 (code27 j₀).2) := by
                        rw [← Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hdep1), ← heq,
                            Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hdep1),
                            ← Nat.mod_mod_of_dvd x (pow_dvd_pow 3 hdep2), hcyl,
                            Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hdep2)]
                      exact targetY_succ_disjoint (by omega : j' ≠ j₀) hcol
                  have hne2 : x % 3 ^ (m + 13) ≠ targetY (j + 1) % 3 ^ (m + 13) := by
                    intro heq
                    have hdep1 : 13 + min (code27 j).2 (code27 j₀).2 ≤ m + 13 := by
                      have := martCode_depth_le_start j; have := hj_spec.1; omega
                    have hdep2 : 13 + min (code27 j).2 (code27 j₀).2 ≤ 13 + (code27 j₀).2 := by omega
                    have hcol : targetY (j + 1) % 3 ^ (13 + min (code27 j).2 (code27 j₀).2) =
                        targetY (j₀ + 1) % 3 ^ (13 + min (code27 j).2 (code27 j₀).2) := by
                      rw [← Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hdep1), ← heq,
                          Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hdep1),
                          ← Nat.mod_mod_of_dvd x (pow_dvd_pow 3 hdep2), hcyl,
                          Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hdep2)]
                    exact targetY_succ_disjoint hj_ne0 hcol
                  rw [martBump_zero_of_mod_ne hne1, martBump_zero_of_mod_ne hne2]; linarith
            rw [Finset.range_add_one, Finset.filter_insert]
            by_cases hin : martEpochStart j₀ ≤ m + 13 ∧ m + 13 < martEpochStart (j₀ + 2)
            · simp only [hin, and_self, ↓reduceIte] at hdiff ⊢
              rw [Finset.sum_insert (by simp)]; linarith
            · simp only [hin, ↓reduceIte] at hdiff ⊢; linarith
        have hnk : n = (n - 13) + 13 := by omega
        rw [hnk, martRho_ge13 (n - 13) x]
        have hle1 := hstep_le (n - 13)
        set F := (Finset.range (n - 13)).filter (fun m =>
          martEpochStart j₀ ≤ m + 13 ∧ m + 13 < martEpochStart (j₀ + 2))
        have hF_card : F.card ≤ martEpochLen j₀ + martEpochLen (j₀ + 1) := by
          have hsub : F ⊆ Finset.Ico (martEpochStart j₀ - 13) (martEpochStart (j₀ + 2) - 13) := by
            intro m hm; have hm' := (Finset.mem_filter.1 hm).2
            exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
          have h1 := Finset.card_le_card hsub; rw [Nat.card_Ico] at h1
          have h2 : martEpochStart (j₀ + 2) = martEpochStart j₀ + martEpochLen j₀ + martEpochLen (j₀ + 1) := rfl
          have h3 : 13 ≤ martEpochStart j₀ := by have := martEpochStart_ge j₀; omega
          omega
        have hterm_ub : ∀ m ∈ F, martAmp1 m + martAmp2 m ≤
            28 * (3 : ℝ) ^ 13 * ((16 + (martL0 + 10) : ℝ) * ((j₀ + 3 : ℕ) : ℝ) ^ 2) ^ 5 := by
          intro m hm
          have hampm := martAmp_bounds m
          have hmhi : m + 13 < martEpochStart (j₀ + 2) := (Finset.mem_filter.1 hm).2.2
          have hub := martEpochStart_ub (j₀ + 2)
          have hm14 : ((m + 14 : ℕ) : ℝ) ≤ (16 + (martL0 + 10) : ℝ) * ((j₀ + 3 : ℕ) : ℝ) ^ 2 := by
            have hub' : martEpochStart (j₀ + 2) ≤ 15 + (martL0 + 10) * (j₀ + 3) ^ 2 := by
              simpa [Nat.add_assoc] using hub
            have h1 : m + 14 ≤ 15 + (martL0 + 10) * (j₀ + 3) ^ 2 := by omega
            have h2 : 1 ≤ (j₀ + 3) ^ 2 := Nat.one_le_pow 2 (j₀ + 3) (by omega)
            have h3 : 15 + (martL0 + 10) * (j₀ + 3) ^ 2 ≤ (16 + (martL0 + 10)) * (j₀ + 3) ^ 2 := by nlinarith
            exact_mod_cast h1.trans h3
          have hpow5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm14 5
          nlinarith [hampm.2.1, hampm.2.2.2]
        have hsum_ub : ∑ m ∈ F, (martAmp1 m + martAmp2 m) ≤ K0 * ((j₀ + 3 : ℕ) : ℝ) ^ 12 := by
          calc ∑ m ∈ F, (martAmp1 m + martAmp2 m)
              ≤ (F.card : ℝ) * (28 * (3 : ℝ) ^ 13 * ((16 + (martL0 + 10) : ℝ) * ((j₀ + 3 : ℕ) : ℝ) ^ 2) ^ 5) := by
                simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm_ub
            _ ≤ (2 * (16 + (martL0 + 10) : ℝ) * ((j₀ + 3 : ℕ) : ℝ) ^ 2) *
                  (28 * (3 : ℝ) ^ 13 * ((16 + (martL0 + 10) : ℝ) * ((j₀ + 3 : ℕ) : ℝ) ^ 2) ^ 5) := by
                have h1 := martEpochLen_ub j₀; have h2 := martEpochLen_ub (j₀ + 1)
                have hcard_r : (F.card : ℝ) ≤ 2 * (16 + (martL0 + 10) : ℝ) * ((j₀ + 3 : ℕ) : ℝ) ^ 2 := by
                  exact_mod_cast (show F.card ≤ 2 * (16 + (martL0 + 10)) * (j₀ + 3) ^ 2 by nlinarith)
                exact mul_le_mul_of_nonneg_right hcard_r (by positivity)
            _ = K0 * ((j₀ + 3 : ℕ) : ℝ) ^ 12 := by dsimp [K0]; ring
        dsimp [B]; linarith
      · left
        have hnk : n = (n - 13) + 13 := by omega
        rw [hnk, martRho_ge13 (n - 13) x]
        have hstep_le : ∀ k : ℕ, k ≤ n - 13 →
            (martStateSeq k).1 x ≤ (2 : ℝ) ^ 13 + ∑ m ∈ Finset.range (min k (T1 - 13)), (martAmp1 m + martAmp2 m) := by
          intro k hk
          induction k with
          | zero => simp [martStateSeq]; exact syrDensity_le_two_pow 13 x
          | succ m ihm =>
            have ihm' := ihm (by omega)
            by_cases hmT : m < T1 - 13
            · have hmin1 : min (m + 1) (T1 - 13) = m + 1 := by omega
              have hmin0 : min m (T1 - 13) = m := by omega
              rw [hmin1, Finset.sum_range_succ]; rw [hmin0] at ihm'
              have hampm := martAmp_bounds m
              have hinc : (martStateSeq (m + 1)).1 x - (martStateSeq m).1 x ≤ martAmp1 m + martAmp2 m := by
                by_cases hm2 : m < 2
                · rw [(martStateSeq_succ_warmup hm2).1]; dsimp only
                  have hb := (abs_le.1 (martBump_abs_le_one (m + 13) 1 x)).2
                  nlinarith [hampm.1, hampm.2.2.1]
                · rw [(martStateSeq_succ_epoch hm2).1]; dsimp only
                  have hb1 := (abs_le.1 (martBump_abs_le_one (m + 13) (targetY (martEpochOf (m + 13))) x)).2
                  have hb2 := (abs_le.1 (martBump_abs_le_one (m + 13) (targetY (martEpochOf (m + 13) + 1)) x)).2
                  nlinarith [hampm.1, hampm.2.2.1]
              linarith
            · have hmin1 : min (m + 1) (T1 - 13) = T1 - 13 := by omega
              have hmin0 : min m (T1 - 13) = T1 - 13 := by omega
              rw [hmin1]; rw [hmin0] at ihm'
              have hm2 : ¬ (m < 2) := by omega
              set j := martEpochOf (m + 13)
              have hj_spec : martEpochStart j ≤ m + 13 ∧ m + 13 < martEpochStart (j + 1) :=
                martEpochOf_spec (show 15 ≤ m + 13 by omega)
              have hj1 : 1 ≤ j := by
                by_contra h0; have hj0 : j = 0 := by omega
                have hlt := hj_spec.2; rw [hj0] at hlt
                change m + 13 < martEpochStart 1 at hlt; dsimp [T1] at hmT; omega
              have hno_pos : ∀ y : ℕ, x % 3 ^ (m + 13 + 1) ≠ y % 3 ^ (m + 13 + 1) → martBump (m + 13) y x ≤ 0 := by
                intro y hne; unfold martBump; simp only [hne, ↓reduceIte]; split_ifs <;> norm_num
              have hne1 : x % 3 ^ (m + 13 + 1) ≠ targetY j % 3 ^ (m + 13 + 1) := by
                intro heq; set j' := j - 1; have hj_eq : j = j' + 1 := by omega
                have h1 : martEpochStart j' ≤ martEpochStart j := martEpochStart_strictMono.monotone (by omega)
                have h2 := hj_spec.1
                have hstart_lt : martEpochStart j' < n := by omega
                have hdep : martEpochStart j' ≤ m + 13 + 1 := by omega
                have hmod : x % 3 ^ (martEpochStart j') = targetY (j' + 1) % 3 ^ (martEpochStart j') := by
                  rw [← hj_eq, ← Nat.mod_mod_of_dvd x (pow_dvd_pow 3 hdep), heq,
                      Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hdep)]
                exact hhit ⟨j', hstart_lt, hmod⟩
              have hne2 : x % 3 ^ (m + 13 + 1) ≠ targetY (j + 1) % 3 ^ (m + 13 + 1) := by
                intro heq
                have h2 := hj_spec.1
                have hstart_lt : martEpochStart j < n := by omega
                have hdep : martEpochStart j ≤ m + 13 + 1 := by omega
                have hmod : x % 3 ^ (martEpochStart j) = targetY (j + 1) % 3 ^ (martEpochStart j) := by
                  rw [← Nat.mod_mod_of_dvd x (pow_dvd_pow 3 hdep), heq,
                      Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hdep)]
                exact hhit ⟨j, hstart_lt, hmod⟩
              have hdec : (martStateSeq (m + 1)).1 x ≤ (martStateSeq m).1 x := by
                rw [(martStateSeq_succ_epoch hm2).1]; dsimp only
                have hampm := martAmp_bounds m
                nlinarith [hampm.1, hampm.2.2.1, hno_pos (targetY j) hne1, hno_pos (targetY (j + 1)) hne2]
              exact hdec.trans ihm'
        have hle := hstep_le (n - 13) le_rfl
        have hsum_le : ∑ m ∈ Finset.range (min (n - 13) (T1 - 13)), (martAmp1 m + martAmp2 m) ≤
            ∑ m ∈ Finset.range (T1 - 13), (martAmp1 m + martAmp2 m) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_right _ _))
            fun m _ _ => add_nonneg (martAmp_bounds m).1 (martAmp_bounds m).2.2.1
        dsimp [M0]; linarith
  -- Summability of `(B j)^q / 3^(martEpochStart j)`
  set p : ℕ := Nat.ceil q
  have hqp : q ≤ (p : ℝ) := Nat.le_ceil q
  have hB_summable : Summable (fun j : ℕ => (B j) ^ q / (3 : ℝ) ^ (martEpochStart j)) := by
    have hdom : Summable (fun j : ℕ => (1 + (B j) ^ p) * ((1 / 3 : ℝ) ^ 10) ^ j) := by
      have hr : ‖((1 / 3 : ℝ) ^ 10)‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; norm_num
      have hgeom := summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 3 : ℝ) ^ 10 < 1)
      have hpoly_sum : Summable (fun j : ℕ => ((j : ℝ) + 3) ^ (12 * p) * ((1 / 3 : ℝ) ^ 10) ^ j) := by
        have hshift := summable_pow_mul_geometric_of_norm_lt_one (12 * p) hr
        have hcomp := (summable_nat_add_iff 3).2 hshift
        refine (hcomp.mul_left (((3 : ℝ) ^ 10) ^ 3)).congr fun j => ?_
        push_cast; rw [pow_add]
        have hinv : ((3 : ℝ) ^ 10) ^ 3 * ((1 / 3 : ℝ) ^ 10) ^ 3 = 1 := by norm_num
        calc ((3 : ℝ) ^ 10) ^ 3 * (((j : ℝ) + 3) ^ (12 * p) * (((1 / 3 : ℝ) ^ 10) ^ j * ((1 / 3 : ℝ) ^ 10) ^ 3))
            = (((3 : ℝ) ^ 10) ^ 3 * ((1 / 3 : ℝ) ^ 10) ^ 3) * (((j : ℝ) + 3) ^ (12 * p) * ((1 / 3 : ℝ) ^ 10) ^ j) := by ring
          _ = ((j : ℝ) + 3) ^ (12 * p) * ((1 / 3 : ℝ) ^ 10) ^ j := by rw [hinv, one_mul]
      refine Summable.of_nonneg_of_le (fun j => by have := hB_pos j; positivity) (fun j => ?_)
        (hgeom.add (hpoly_sum.mul_left ((M0 + K0) ^ p)))
      have hBle : B j ≤ (M0 + K0) * ((j : ℝ) + 3) ^ 12 := by
        have h1 : (1 : ℝ) ≤ ((j : ℝ) + 3) ^ 12 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
        dsimp [B]; push_cast; nlinarith [hM0_ge]
      have hBp : (B j) ^ p ≤ (M0 + K0) ^ p * ((j : ℝ) + 3) ^ (12 * p) := by
        calc (B j) ^ p ≤ ((M0 + K0) * ((j : ℝ) + 3) ^ 12) ^ p := pow_le_pow_left₀ (hB_pos j).le hBle p
          _ = (M0 + K0) ^ p * ((j : ℝ) + 3) ^ (12 * p) := by rw [mul_pow, ← pow_mul]
      have hgp : (0 : ℝ) ≤ ((1 / 3 : ℝ) ^ 10) ^ j := by positivity
      nlinarith
    refine Summable.of_nonneg_of_le (fun j => by have := hB_pos j; positivity) (fun j => ?_) hdom
    have hrpow_le : (B j) ^ q ≤ 1 + (B j) ^ p := by
      by_cases h1 : B j ≤ 1
      · linarith [Real.rpow_le_one (hB_pos j).le h1 (show 0 ≤ q by linarith), pow_nonneg (hB_pos j).le p]
      · have := Real.rpow_le_rpow_of_exponent_le (not_le.1 h1).le hqp
        rw [Real.rpow_natCast] at this; linarith
    have h3pow : (1 / 3 : ℝ) ^ (martEpochStart j) ≤ ((1 / 3 : ℝ) ^ 10) ^ j := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := martEpochStart_ge j; omega)
    calc (B j) ^ q / (3 : ℝ) ^ (martEpochStart j)
        = (B j) ^ q * (1 / 3 : ℝ) ^ (martEpochStart j) := by rw [one_div, inv_pow, div_eq_mul_inv]
      _ ≤ (1 + (B j) ^ p) * ((1 / 3 : ℝ) ^ 10) ^ j :=
          mul_le_mul hrpow_le h3pow (by positivity) (by have := hB_pos j; positivity)
  refine ⟨M0 ^ q + ∑' j : ℕ, (B j) ^ q / (3 : ℝ) ^ (martEpochStart j), fun n => ?_⟩
  have hρ_nn : ∀ r : ℕ, 0 ≤ martRho n r := fun r => by
    by_cases hn : n ≤ 13
    · rw [martRho_le13 hn r]; exact syrDensity_nonneg n r
    · have hk : n = (n - 13) + 13 := by omega
      rw [hk, martRho_ge13 (n - 13) r]; exact (martInv (n - 13)).1 r
  have hr_bound : ∀ r ∈ Finset.range (3 ^ n),
      (martRho n r) ^ q ≤ M0 ^ q + ∑ j ∈ (Finset.range n).filter (fun j => martEpochStart j < n),
        if r % 3 ^ (martEpochStart j) = targetY (j + 1) % 3 ^ (martEpochStart j) then (B j) ^ q else 0 := by
    intro r _
    rcases hpoint n r with hleM0 | ⟨j₀, hj₀_lt, hj₀_mod, hleB⟩
    · have h1 := Real.rpow_le_rpow (hρ_nn r) hleM0 (show 0 ≤ q by linarith)
      have h2 : 0 ≤ ∑ j ∈ (Finset.range n).filter (fun j => martEpochStart j < n),
          if r % 3 ^ (martEpochStart j) = targetY (j + 1) % 3 ^ (martEpochStart j) then (B j) ^ q else 0 :=
        Finset.sum_nonneg fun j _ => by
          split_ifs
          · exact Real.rpow_nonneg (hB_pos j).le q
          · exact le_rfl
      linarith
    · have hj₀_in : j₀ ∈ (Finset.range n).filter (fun j => martEpochStart j < n) :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := martEpochStart_ge j₀; omega), hj₀_lt⟩
      have h1 := Real.rpow_le_rpow (hρ_nn r) hleB (show 0 ≤ q by linarith)
      have h2 : (B j₀) ^ q ≤ ∑ j ∈ (Finset.range n).filter (fun j => martEpochStart j < n),
          if r % 3 ^ (martEpochStart j) = targetY (j + 1) % 3 ^ (martEpochStart j) then (B j) ^ q else 0 := by
        have hle := Finset.single_le_sum
          (f := fun j => if r % 3 ^ (martEpochStart j) = targetY (j + 1) % 3 ^ (martEpochStart j) then (B j) ^ q else 0)
          (fun j _ => by
            split_ifs
            · exact Real.rpow_nonneg (hB_pos j).le q
            · exact le_rfl) hj₀_in
        simpa [hj₀_mod] using hle
      linarith [Real.rpow_nonneg (by linarith : 0 ≤ M0) q]
  have hcount_mod : ∀ (d a : ℕ), d ≤ n →
      ((Finset.range (3 ^ n)).filter (fun r => r % 3 ^ d = a % 3 ^ d)).card = 3 ^ (n - d) := by
    intro d a hdn
    have hbij : (Finset.range (3 ^ n)).filter (fun r => r % 3 ^ d = a % 3 ^ d) =
        (Finset.range (3 ^ (n - d))).image (fun m => a % 3 ^ d + m * 3 ^ d) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hrlt, hrmod⟩
        refine ⟨r / 3 ^ d, ?_, ?_⟩
        · have h3n : 3 ^ n = 3 ^ d * 3 ^ (n - d) := by rw [← pow_add, Nat.add_sub_cancel' hdn]
          rw [h3n] at hrlt; exact Nat.div_lt_of_lt_mul (by linarith)
        · rw [← hrmod]; linarith [Nat.div_add_mod r (3 ^ d)]
      · rintro ⟨m, hmlt, rfl⟩
        refine ⟨?_, by rw [Nat.add_mul_mod_self_right, Nat.mod_mod]⟩
        have h3n : 3 ^ n = 3 ^ (n - d) * 3 ^ d := by rw [← pow_add, Nat.sub_add_cancel hdn]
        have hrem : a % 3 ^ d < 3 ^ d := Nat.mod_lt a (by positivity)
        rw [h3n]
        calc a % 3 ^ d + m * 3 ^ d < 3 ^ d + m * 3 ^ d := Nat.add_lt_add_right hrem _
          _ = (m + 1) * 3 ^ d := by ring
          _ ≤ 3 ^ (n - d) * 3 ^ d := Nat.mul_le_mul_right _ hmlt
    rw [hbij, Finset.card_image_of_injOn]
    · simp
    · intro m₁ _ m₂ _ heq; dsimp only at heq
      exact Nat.eq_of_mul_eq_mul_right (by positivity) (Nat.add_left_cancel heq)
  calc (∑ r ∈ Finset.range (3 ^ n), (martRho n r) ^ q) / (3 ^ n : ℝ)
      ≤ (∑ r ∈ Finset.range (3 ^ n), (M0 ^ q + ∑ j ∈ (Finset.range n).filter (fun j => martEpochStart j < n),
          if r % 3 ^ (martEpochStart j) = targetY (j + 1) % 3 ^ (martEpochStart j) then (B j) ^ q else 0)) / (3 ^ n : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum hr_bound) (by positivity)
    _ = M0 ^ q + ∑ j ∈ (Finset.range n).filter (fun j => martEpochStart j < n),
          (B j) ^ q / (3 : ℝ) ^ (martEpochStart j) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Finset.sum_comm, add_div]
        push_cast
        rw [mul_div_cancel_left₀ _ (by positivity), Finset.sum_div]
        congr 1; refine Finset.sum_congr rfl fun j hj => ?_
        have hdn : martEpochStart j ≤ n := (Finset.mem_filter.1 hj).2.le
        rw [← Finset.sum_filter, Finset.sum_const, hcount_mod (martEpochStart j) (targetY (j + 1)) hdn, nsmul_eq_mul]
        have h3n : (3 : ℝ) ^ n = (3 : ℝ) ^ (n - martEpochStart j) * (3 : ℝ) ^ (martEpochStart j) := by
          rw [← pow_add, Nat.sub_add_cancel hdn]
        rw [h3n]
        have h1 : (3 : ℝ) ^ (n - martEpochStart j) ≠ 0 := by positivity
        have h2 : (3 : ℝ) ^ (martEpochStart j) ≠ 0 := by positivity
        push_cast; field_simp [h1, h2]
    _ ≤ M0 ^ q + ∑' j : ℕ, (B j) ^ q / (3 : ℝ) ^ (martEpochStart j) := by
        linarith [hB_summable.sum_le_tsum ((Finset.range n).filter (fun j => martEpochStart j < n))
          (fun j _ => by have := hB_pos j; positivity)]

private lemma mart_conservation (n : ℕ) :
    Tendsto (fun X : ℕ => ∑ x ∈ Finset.range X, if x % 2 = 1 then (martRho (n + 1) x - martRho n x) / (x : ℝ) else 0)
      atTop (nhds (-(martDefect n - (1 / 2 : ℝ) * Real.log (4 / 3)))) := by
  by_cases hn : n < 13
  · have hDeq : martDefect n = harmonicDefectSum n := by
      unfold martDefect; rw [harmonicDefectSum_eq]
      exact tsum_congr fun x => by simp [martRho_le13 (by omega : n ≤ 13)]
    have hcongr : (fun X : ℕ => ∑ x ∈ Finset.range X, if x % 2 = 1 then (martRho (n + 1) x - martRho n x) / (x : ℝ) else 0) =
        (fun X : ℕ => ∑ x ∈ Finset.range X, syrRecipDiff n x) := by
      funext X; refine Finset.sum_congr rfl fun x _ => ?_
      unfold syrRecipDiff syrDiff
      rw [martRho_le13 (by omega) x, martRho_le13 (by omega) x]
    rw [hcongr, hDeq]; exact syrRecipDiff_partial_sum_tendsto n
  · set k := n - 13
    have hnk : n = k + 13 := by omega
    have hnk1 : n + 1 = (k + 1) + 13 := by omega
    have htarget : -(martDefect n - (1 / 2 : ℝ) * Real.log (4 / 3)) = (martStateSeq k).2 := by
      rw [hnk, (martInv k).2.2.2.2.1]; ring
    rw [htarget]
    by_cases hk2 : k < 2
    · have h1lt : 1 < 3 ^ n := by
        have : 3 ^ 1 ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega); omega
      have hA1 := bumpHarm_bounds n 1 (by norm_num) h1lt
      have hA1pos : 0 < bumpHarm n 1 := (by norm_num : (0 : ℝ) < 2 / (3 * (1 : ℕ))).trans_le hA1.1
      have hcongr : (fun X : ℕ => ∑ x ∈ Finset.range X, if x % 2 = 1 then (martRho (n + 1) x - martRho n x) / (x : ℝ) else 0) =
          (fun X : ℕ => martAmp1 k * ∑ x ∈ Finset.range X, if x % 2 = 1 then martBump n 1 x / (x : ℝ) else 0) := by
        funext X; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [hnk1, martRho_ge13 (k + 1) x, hnk, martRho_ge13 k x, (martStateSeq_succ_warmup hk2).1]
        dsimp only; rw [← hnk]; split_ifs <;> ring
      rw [hcongr]
      have hlim := (martBump_harmonic_partial_sum_tendsto n 1 (by norm_num) h1lt).const_mul (martAmp1 k)
      have hval : martAmp1 k * bumpHarm n 1 = (martStateSeq k).2 := by
        unfold martAmp1; simp only [hk2, ↓reduceIte, ← hnk]; exact div_mul_cancel₀ _ hA1pos.ne'
      rwa [hval] at hlim
    · have hn15 : 15 ≤ n := by omega
      have hj_spec := martEpochOf_spec hn15
      set j := martEpochOf n
      have hy1lt : targetY j < 3 ^ n := martTarget_active_lt_pow hn15
      have hy2lt : targetY (j + 1) < 3 ^ n := martTarget_lt_pow hj_spec.1
      have hA1 := bumpHarm_bounds n (targetY j) (targetY_pos j) hy1lt
      have hA1pos : 0 < bumpHarm n (targetY j) :=
        (div_pos (by norm_num) (mul_pos (by norm_num) (Nat.cast_pos.2 (targetY_pos j)))).trans_le hA1.1
      have hcongr : (fun X : ℕ => ∑ x ∈ Finset.range X, if x % 2 = 1 then (martRho (n + 1) x - martRho n x) / (x : ℝ) else 0) =
          (fun X : ℕ =>
            martAmp1 k * (∑ x ∈ Finset.range X, if x % 2 = 1 then martBump n (targetY j) x / (x : ℝ) else 0) +
            martAmp2 k * (∑ x ∈ Finset.range X, if x % 2 = 1 then martBump n (targetY (j + 1)) x / (x : ℝ) else 0)) := by
        funext X; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hnk1, martRho_ge13 (k + 1) x, hnk, martRho_ge13 k x, (martStateSeq_succ_epoch hk2).1]
        dsimp only; simp only [← hnk, j]; split_ifs <;> ring
      rw [hcongr]
      have hlim := ((martBump_harmonic_partial_sum_tendsto n (targetY j) (targetY_odd j) hy1lt).const_mul (martAmp1 k)).add
        ((martBump_harmonic_partial_sum_tendsto n (targetY (j + 1)) (targetY_odd (j + 1)) hy2lt).const_mul (martAmp2 k))
      have hval : martAmp1 k * bumpHarm n (targetY j) + martAmp2 k * bumpHarm n (targetY (j + 1)) = (martStateSeq k).2 := by
        have ha2 : martAmp2 k = min (2 * (martStateSeq k).1 (targetY (j + 1)))
            (((3 / 4 : ℝ) * (martStateSeq k).2) / bumpHarm n (targetY (j + 1))) := by
          unfold martAmp2; simp only [hk2, ↓reduceIte, ← hnk, j]
        have ha1 : martAmp1 k = ((martStateSeq k).2 - martAmp2 k * bumpHarm n (targetY (j + 1))) /
            bumpHarm n (targetY j) := by
          unfold martAmp1; simp only [hk2, ↓reduceIte, ← hnk, j, ha2]
        rw [ha1, div_mul_cancel₀ _ hA1pos.ne']; ring
      rwa [hval] at hlim

private lemma mart_neg_limit :
    ∃ L : ℝ, L < 0 ∧ Tendsto (fun n : ℕ => martDefect n - (1 / 2 : ℝ) * Real.log (4 / 3)) atTop (nhds L) := by
  have hδ_anti : Antitone martDelta := antitone_nat_of_succ_le fun k => by
    have hamp := martAmp_bounds k
    unfold martDelta
    by_cases hk2 : k < 2
    · rw [(martStateSeq_succ_warmup hk2).2]
      have h1lt : 1 < 3 ^ (k + 13) := by
        have : 3 ^ 1 ≤ 3 ^ (k + 13) := Nat.pow_le_pow_right (by norm_num) (by omega); omega
      linarith [mul_nonneg hamp.1 (bumpDefect_bounds (k + 13) 1 (by norm_num) h1lt).1.le]
    · rw [(martStateSeq_succ_epoch hk2).2]
      have hn15 : 15 ≤ k + 13 := by omega
      have hB1 := bumpDefect_bounds (k + 13) (targetY (martEpochOf (k + 13))) (targetY_odd _) (martTarget_active_lt_pow hn15)
      have hB2 := bumpDefect_bounds (k + 13) (targetY (martEpochOf (k + 13) + 1)) (targetY_odd _)
        (martTarget_lt_pow (martEpochOf_spec hn15).1)
      linarith [mul_nonneg hamp.1 hB1.1.le, mul_nonneg hamp.2.2.1 hB2.1.le]
  have hexp_le : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 → Real.exp (-2 * r) ≤ 1 - r := by
    intro r hr0 hr1
    set u := 2 * r
    have hquad : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
      have h3 := Real.sum_le_exp_of_nonneg (show 0 ≤ u by linarith) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h3; linarith
    have hprod : 1 ≤ Real.exp u * (1 - r) := by
      have h1 : (1 + u + u ^ 2 / 2) * (1 - r) = 1 + r - 2 * r ^ 3 := by dsimp [u]; ring
      have hr2 : 2 * r ^ 2 ≤ 1 / 2 := by nlinarith
      have h2 : 1 ≤ 1 + r - 2 * r ^ 3 := by nlinarith
      linarith [mul_le_mul_of_nonneg_right hquad (show 0 ≤ 1 - r by linarith)]
    have hneg : -2 * r = -u := by dsimp [u]; ring
    rw [hneg, Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀' (Real.exp_pos u)).2 hprod
  set k₁ : ℕ := martEpochStart 1 - 13
  have hk₁_pos : 0 < martDelta k₁ := (martInv k₁).2.2.2.1.1
  let rRate : ℕ → ℝ := fun k => 2 / ((3 : ℝ) ^ 13 * ((martEpochOf (k + 13) : ℕ) : ℝ) ^ 3)
  have hstep_ratio : ∀ m : ℕ, martDelta (k₁ + m) * Real.exp (-2 * rRate (k₁ + m)) ≤ martDelta (k₁ + m + 1) := by
    intro m
    set k := k₁ + m
    have h13 : martEpochStart 1 ≤ k + 13 := by have := martEpochStart_ge 1; omega
    have hk2 : ¬ (k < 2) := by have := martEpochStart_ge 1; omega
    have hn15 : 15 ≤ k + 13 := by have := martEpochStart_ge 1; omega
    set j := martEpochOf (k + 13)
    have hj_spec : martEpochStart j ≤ k + 13 ∧ k + 13 < martEpochStart (j + 1) := martEpochOf_spec hn15
    have hj1 : 1 ≤ j := by
      by_contra h0; have hj0 : j = 0 := by omega
      have hlt := hj_spec.2; rw [hj0] at hlt
      change k + 13 < martEpochStart 1 at hlt; omega
    have hy1_lb : (3 : ℝ) ^ 13 * (j : ℝ) ^ 3 ≤ 4 * (targetY j : ℝ) := by
      set j' := j - 1; have hj_eq : j = j' + 1 := by omega
      rw [hj_eq]; exact_mod_cast (targetY_succ_bounds j').1
    have hy2_lb : (3 : ℝ) ^ 13 * (j : ℝ) ^ 3 ≤ 4 * (targetY (j + 1) : ℝ) := by
      have h1 := (targetY_succ_bounds j).1
      have h2 := Nat.pow_le_pow_left (Nat.le_succ j) 3
      exact_mod_cast (Nat.mul_le_mul_left (3 ^ 13) h2).trans h1
    have hy1lt := martTarget_active_lt_pow hn15
    have hy2lt := martTarget_lt_pow hj_spec.1
    have hBA1 := bumpDefect_div_bumpHarm_le (k + 13) (targetY j) (targetY_odd j) hy1lt
    have hBA2 := bumpDefect_div_bumpHarm_le (k + 13) (targetY (j + 1)) (targetY_odd (j + 1)) hy2lt
    have hA1 := bumpHarm_bounds (k + 13) (targetY j) (targetY_pos j) hy1lt
    have hA2 := bumpHarm_bounds (k + 13) (targetY (j + 1)) (targetY_pos (j + 1)) hy2lt
    have hA2pos : 0 < bumpHarm (k + 13) (targetY (j + 1)) :=
      (div_pos (by norm_num) (mul_pos (by norm_num) (Nat.cast_pos.2 (targetY_pos (j + 1))))).trans_le hA2.1
    have hr_ge1 : 1 / (2 * (targetY j : ℝ)) ≤ rRate k := by
      dsimp [rRate, j]
      rw [div_le_div_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.2 (targetY_pos j))) (by positivity)]; linarith
    have hr_ge2 : 1 / (2 * (targetY (j + 1) : ℝ)) ≤ rRate k := by
      dsimp [rRate, j]
      rw [div_le_div_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.2 (targetY_pos (j + 1)))) (by positivity)]; linarith
    have hr_half : rRate k ≤ 1 / 2 := by
      dsimp [rRate]
      have hj3 : (1 : ℝ) ≤ ((j : ℕ) : ℝ) ^ 3 := by exact_mod_cast Nat.one_le_pow 3 j hj1
      rw [div_le_iff₀ (by positivity)]; nlinarith [show (4 : ℝ) ≤ (3 : ℝ) ^ 13 by norm_num]
    have hδpos : 0 < martDelta k := (martInv k).2.2.2.1.1
    have hamp := martAmp_bounds k
    have hdrop : martDelta k * (1 - rRate k) ≤ martDelta (k + 1) := by
      unfold martDelta
      rw [(martStateSeq_succ_epoch hk2).2]
      set s₂ := martAmp2 k * bumpHarm (k + 13) (targetY (j + 1))
      set s₁ := (martStateSeq k).2 - s₂
      have hs2_nn : 0 ≤ s₂ := mul_nonneg hamp.2.2.1 hA2pos.le
      have ha2_eq : martAmp2 k = min (2 * (martStateSeq k).1 (targetY (j + 1)))
          (((3 / 4 : ℝ) * (martStateSeq k).2) / bumpHarm (k + 13) (targetY (j + 1))) := by
        unfold martAmp2; simp only [hk2, ↓reduceIte]; rfl
      have ha1_eq : martAmp1 k = s₁ / bumpHarm (k + 13) (targetY j) := by
        unfold martAmp1; simp only [hk2, ↓reduceIte]; rw [← ha2_eq]
      have hs1_nn : 0 ≤ s₁ := by
        have hbud : s₂ ≤ (3 / 4 : ℝ) * (martStateSeq k).2 := by
          dsimp [s₂]; rw [ha2_eq]; exact (le_div_iff₀ hA2pos).1 (min_le_right _ _)
        dsimp [s₁]; linarith
      have h1 : martAmp1 k * bumpDefect (k + 13) (targetY j) ≤ s₁ * rRate k := by
        rw [ha1_eq, div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hBA1.trans hr_ge1) hs1_nn
      have h2 : martAmp2 k * bumpDefect (k + 13) (targetY (j + 1)) ≤ s₂ * rRate k := by
        have heq : martAmp2 k * bumpDefect (k + 13) (targetY (j + 1)) =
            s₂ * (bumpDefect (k + 13) (targetY (j + 1)) / bumpHarm (k + 13) (targetY (j + 1))) := by
          dsimp [s₂]; field_simp [hA2pos.ne']
        rw [heq]; exact mul_le_mul_of_nonneg_left (hBA2.trans hr_ge2) hs2_nn
      dsimp [s₁, s₂] at h1 h2; linarith
    exact (mul_le_mul_of_nonneg_left (hexp_le (rRate k) (by dsimp [rRate]; positivity) hr_half) hδpos.le).trans hdrop
  have hr_sum_bdd : ∃ S : ℝ, ∀ m : ℕ, ∑ i ∈ Finset.range m, rRate (k₁ + i) ≤ S := by
    have hsq0 : Summable (fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2) := by simp [Real.summable_nat_pow_inv]
    have hsq := hsq0.mul_left (4 * (martL0 + 10 : ℝ) / (3 : ℝ) ^ 13)
    refine ⟨∑' j : ℕ, (4 * (martL0 + 10 : ℝ) / (3 : ℝ) ^ 13) * ((1 : ℝ) / (j : ℝ) ^ 2), fun m => ?_⟩
    have hmaps : ∀ i ∈ Finset.range m, martEpochOf (k₁ + i + 13) ∈ Finset.range (m + 2) := by
      intro i hi
      have him := Finset.mem_range.1 hi
      have hsp := martEpochOf_spec (show 15 ≤ k₁ + i + 13 by have := martEpochStart_ge 1; omega)
      have hj_le : martEpochOf (k₁ + i + 13) ≤ i + 1 := by
        by_contra hgt
        have hstep_ge : ∀ t : ℕ, martEpochStart 1 + 10 * t ≤ martEpochStart (1 + t) := by
          intro t; induction t with
          | zero => simp
          | succ t' iht =>
            change martEpochStart 1 + 10 * (t' + 1) ≤ martEpochStart (1 + t') + martEpochLen (1 + t')
            have := martEpochLen_ge_ten (1 + t'); omega
        have h3 := hstep_ge (i + 1)
        have h4 := martEpochStart_strictMono.monotone (show 1 + (i + 1) ≤ martEpochOf (k₁ + i + 13) by omega)
        have h5 := hsp.1
        have : k₁ + 13 = martEpochStart 1 := by have := martEpochStart_ge 1; omega
        omega
      exact Finset.mem_range.2 (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => martEpochOf (k₁ + i + 13)) hmaps]
    refine (Finset.sum_le_sum fun j _ => ?_).trans
      (hsq.sum_le_tsum (Finset.range (m + 2)) fun j _ => by positivity)
    by_cases hj0 : j = 0
    · subst hj0
      have hempty : (Finset.range m).filter (fun i => martEpochOf (k₁ + i + 13) = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ heq
        have hsp := martEpochOf_spec (show 15 ≤ k₁ + i + 13 by have := martEpochStart_ge 1; omega)
        rw [heq] at hsp
        have hk1eq : k₁ + 13 = martEpochStart 1 := by have := martEpochStart_ge 1; omega
        have hlt : k₁ + i + 13 < martEpochStart 1 := hsp.2
        omega
      rw [hempty, Finset.sum_empty]; positivity
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hcard : ((Finset.range m).filter (fun i => martEpochOf (k₁ + i + 13) = j)).card ≤ martEpochLen j := by
        have hsub : (Finset.range m).filter (fun i => martEpochOf (k₁ + i + 13) = j) ⊆
            Finset.Ico (martEpochStart j - martEpochStart 1) (martEpochStart (j + 1) - martEpochStart 1) := by
          intro i hi
          have heq := (Finset.mem_filter.1 hi).2
          have hsp := martEpochOf_spec (show 15 ≤ k₁ + i + 13 by have := martEpochStart_ge 1; omega)
          rw [heq] at hsp
          have hk1eq : k₁ + 13 = martEpochStart 1 := by have := martEpochStart_ge 1; omega
          have hle1 : martEpochStart 1 ≤ martEpochStart j := martEpochStart_strictMono.monotone hj1
          exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
        have h1 := Finset.card_le_card hsub; rw [Nat.card_Ico] at h1
        have hle1 : martEpochStart 1 ≤ martEpochStart j := martEpochStart_strictMono.monotone hj1
        have hnext : martEpochStart (j + 1) = martEpochStart j + martEpochLen j := rfl
        omega
      have hconst : ∀ i ∈ (Finset.range m).filter (fun i => martEpochOf (k₁ + i + 13) = j),
          rRate (k₁ + i) = 2 / ((3 : ℝ) ^ 13 * (j : ℝ) ^ 3) := fun i hi => by
        dsimp [rRate]; rw [(Finset.mem_filter.1 hi).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hlen_ub : martEpochLen j ≤ 2 * (martL0 + 10) * j := by
        have h1 := martEpochLen_ub j; nlinarith
      have hcard_r : (((Finset.range m).filter (fun i => martEpochOf (k₁ + i + 13) = j)).card : ℝ) ≤
          2 * (martL0 + 10 : ℝ) * (j : ℝ) := by exact_mod_cast hcard.trans hlen_ub
      calc (((Finset.range m).filter (fun i => martEpochOf (k₁ + i + 13) = j)).card : ℝ) *
            (2 / ((3 : ℝ) ^ 13 * (j : ℝ) ^ 3))
          ≤ (2 * (martL0 + 10 : ℝ) * (j : ℝ)) * (2 / ((3 : ℝ) ^ 13 * (j : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_right hcard_r (by positivity)
        _ = (4 * (martL0 + 10 : ℝ) / (3 : ℝ) ^ 13) * ((1 : ℝ) / (j : ℝ) ^ 2) := by
            have hjr : (j : ℝ) ≠ 0 := by exact_mod_cast hj0
            field_simp [hjr]; ring
  rcases hr_sum_bdd with ⟨S, hS⟩
  have hδ_floor : ∀ m : ℕ, martDelta k₁ * Real.exp (-2 * S) ≤ martDelta (k₁ + m) := by
    have hind : ∀ m : ℕ, martDelta k₁ * Real.exp (-2 * ∑ i ∈ Finset.range m, rRate (k₁ + i)) ≤ martDelta (k₁ + m) := by
      intro m; induction m with
      | zero => simp
      | succ t iht =>
        rw [Finset.sum_range_succ, mul_add, Real.exp_add, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_right iht (Real.exp_pos _).le).trans (hstep_ratio t)
    intro m
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hS m])) hk₁_pos.le).trans (hind m)
  have hδ_bdd : BddBelow (Set.range martDelta) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (martInv k).2.2.2.1.1.le⟩
  have hδ_tendsto := tendsto_atTop_ciInf hδ_anti hδ_bdd
  have hinf_pos : 0 < ⨅ k : ℕ, martDelta k := by
    have hge : martDelta k₁ * Real.exp (-2 * S) ≤ ⨅ k : ℕ, martDelta k := le_ciInf fun k => by
      by_cases hk : k ≤ k₁
      · exact (hδ_floor 0).trans (by simpa using hδ_anti hk)
      · have heq : k = k₁ + (k - k₁) := by omega
        rw [heq]; exact hδ_floor (k - k₁)
    exact (mul_pos hk₁_pos (Real.exp_pos _)).trans_le hge
  refine ⟨-(⨅ k : ℕ, martDelta k), neg_lt_zero.2 hinf_pos, ?_⟩
  have hshift : Tendsto (fun k : ℕ => martDefect (k + 13) - (1 / 2 : ℝ) * Real.log (4 / 3))
      atTop (nhds (-(⨅ k : ℕ, martDelta k))) := by
    have hEq : (fun k : ℕ => martDefect (k + 13) - (1 / 2 : ℝ) * Real.log (4 / 3)) = fun k => -martDelta k := by
      funext k; unfold martDelta; rw [(martInv k).2.2.2.2.1]; ring
    rw [hEq]; exact hδ_tendsto.neg
  exact (tendsto_add_atTop_iff_nat 13).1 hshift

/-- **Pillar 3A.2 (Test 18 — Martingale Moment & Scalar-Conservation Barrier):**
Our explicit ternary-martingale densities `martRho` and defects `martDefect` satisfy ALL SEVEN
properties simultaneously: agreeing with `syrDensity` through depth `13`, nonnegative `3^n`-periodic
Haar mean `1`, exact ternary martingale property, exponential fine-scale `L¹` decay, uniform finite
`L^q` bounds for every `q ≥ 1`, and exact scalar conservation `Γ̃_n = D̃_n - (1/2) log(4/3)`,
yet `lim_{n → ∞} Γ̃_n < 0` strictly! -/
theorem martingale_moment_conservation_barrier :
    (∀ n : ℕ, martDefect n = ∑' x : ℕ, if x % 2 = 1 then martRho n x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0) ∧
    (∀ n ≤ 13, ∀ x : ℕ, martRho n x = syrDensity n x) ∧
    (∀ n x : ℕ, 0 ≤ martRho n x) ∧
    (∀ n x : ℕ, martRho n (x + 3 ^ n) = martRho n x) ∧
    (∀ n : ℕ, (∑ r ∈ Finset.range (3 ^ n), martRho n r) / (3 ^ n : ℝ) = 1) ∧
    (∀ n x : ℕ, (martRho (n + 1) x + martRho (n + 1) (x + 3 ^ n) + martRho (n + 1) (x + 2 * 3 ^ n)) / 3 = martRho n x) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∑ r ∈ Finset.range (3 ^ (n + 1)), |martRho (n + 1) r - martRho n r|) / (3 ^ (n + 1) : ℝ) ≤
        C * (1 / 2 : ℝ) ^ n) ∧
    (∀ q : ℝ, 1 ≤ q → ∃ C_q : ℝ, ∀ n : ℕ,
      (∑ r ∈ Finset.range (3 ^ n), (martRho n r) ^ q) / (3 ^ n : ℝ) ≤ C_q) ∧
    (∀ n : ℕ, Tendsto
      (fun X : ℕ => ∑ x ∈ Finset.range X, if x % 2 = 1 then (martRho (n + 1) x - martRho n x) / (x : ℝ) else 0)
      atTop (nhds (-(martDefect n - (1 / 2 : ℝ) * Real.log (4 / 3))))) ∧
    (∃ L : ℝ, L < 0 ∧ Tendsto (fun n : ℕ => martDefect n - (1 / 2 : ℝ) * Real.log (4 / 3)) atTop (nhds L)) := by
  refine ⟨fun _ => rfl, fun n hn x => martRho_le13 hn x, ?_, ?_, ?_, ?_,
          mart_l1_decay, mart_lq_bound, mart_conservation, mart_neg_limit⟩
  · intro n x
    by_cases hn : n ≤ 13
    · rw [martRho_le13 hn x]; exact syrDensity_nonneg n x
    · have hk : n = (n - 13) + 13 := by omega
      rw [hk, martRho_ge13 (n - 13) x]; exact (martInv (n - 13)).1 x
  · intro n x
    by_cases hn : n ≤ 13
    · rw [martRho_le13 hn, martRho_le13 hn]; exact syrDensity_periodic n x
    · have hk : n = (n - 13) + 13 := by omega
      rw [hk, martRho_ge13 (n - 13), martRho_ge13 (n - 13)]; exact (martInv (n - 13)).2.1 x
  · intro n
    by_cases hn : n ≤ 13
    · rw [Finset.sum_congr rfl fun r _ => martRho_le13 hn r]; exact syrDensity_haar_mean_one n
    · have hk : n = (n - 13) + 13 := by omega
      rw [hk, Finset.sum_congr rfl fun r _ => martRho_ge13 (n - 13) r]; exact (martInv (n - 13)).2.2.1
  · intro n x
    by_cases hn : n + 1 ≤ 13
    · rw [martRho_le13 hn, martRho_le13 hn, martRho_le13 hn, martRho_le13 (by omega)]
      exact syrDensity_martingale n x
    · set k := n - 13
      have hnk : n = k + 13 := by omega
      have hnk1 : n + 1 = (k + 1) + 13 := by omega
      rw [hnk1, martRho_ge13 (k + 1), martRho_ge13 (k + 1), martRho_ge13 (k + 1), hnk, martRho_ge13 k]
      have hper := (martInv k).2.1
      have h2per : (martStateSeq k).1 (x + 2 * 3 ^ (k + 13)) = (martStateSeq k).1 x := by
        have : x + 2 * 3 ^ (k + 13) = x + 3 ^ (k + 13) + 3 ^ (k + 13) := by ring
        rw [this, hper, hper]
      by_cases hk2 : k < 2
      · rw [(martStateSeq_succ_warmup hk2).1]; dsimp only
        have hm := martBump_martingale_sum (k + 13) 1 x
        have hmul : martAmp1 k * (martBump (k + 13) 1 x + martBump (k + 13) 1 (x + 3 ^ (k + 13)) +
            martBump (k + 13) 1 (x + 2 * 3 ^ (k + 13))) = 0 := by rw [hm, mul_zero]
        rw [hper, h2per]; linarith
      · rw [(martStateSeq_succ_epoch hk2).1]; dsimp only
        have hm1 := martBump_martingale_sum (k + 13) (targetY (martEpochOf (k + 13))) x
        have hm2 := martBump_martingale_sum (k + 13) (targetY (martEpochOf (k + 13) + 1)) x
        have hmul1 : martAmp1 k * (martBump (k + 13) (targetY (martEpochOf (k + 13))) x +
            martBump (k + 13) (targetY (martEpochOf (k + 13))) (x + 3 ^ (k + 13)) +
            martBump (k + 13) (targetY (martEpochOf (k + 13))) (x + 2 * 3 ^ (k + 13))) = 0 := by
          rw [hm1, mul_zero]
        have hmul2 : martAmp2 k * (martBump (k + 13) (targetY (martEpochOf (k + 13) + 1)) x +
            martBump (k + 13) (targetY (martEpochOf (k + 13) + 1)) (x + 3 ^ (k + 13)) +
            martBump (k + 13) (targetY (martEpochOf (k + 13) + 1)) (x + 2 * 3 ^ (k + 13))) = 0 := by
          rw [hm2, mul_zero]
        rw [hper, h2per]; linarith

end Pillar3Test18MartingaleBarrier

/-! ## Pillar 3B — Test 20: Decoupled Coalescing Phase-Flow Countermodel -/

section Pillar3Test20DecoupledPhaseFlow

/-- Nodes of the decoupled coalescing phase-flow countermodel:
- `ray s` (`s : ℕ`): unrolled `-5 → -7 → -5` forward ray at integer phase `s`,
  with alternating exponents `1, 2` and ray weights obeying `w(s + 2) = (8/9) w(s)`.
- `branch s j k x`: an odd integer `x` sitting `k + 1` steps upstream of `ray s` along
  off-ray inverse branch `j` rooted at seed `decSeed s j ∈ {1, 3, 5}` (so `syrOdd x k = decSeed s j`). -/
inductive DecoupledNode : Type
  | ray (s : ℕ)
  | branch (s j k x : ℕ)
  deriving DecidableEq

/-- Odd root seed in `{1, 3, 5}` for off-ray branch `(s, j)`, matching the cyclic mod-`3`
residue progression of a genuine Syracuse inverse fiber (`2 + j mod 3` for even `s`,
`1 + j mod 3` for odd `s`). -/
def decSeed (s j : ℕ) : ℕ :=
  match (if s % 2 = 0 then 2 + j else 1 + j) % 3 with
  | 0 => 3
  | 1 => 1
  | _ => 5

/-- Admissibility predicate for nodes of the decoupled coalescing phase-flow model.
For `s = 0`, all `j ≥ 0` are off-ray preimages of `ray 0`; for `s ≥ 1`, `j = 0` is occupied
by `ray (s - 1)` and `j ≥ 1` are off-ray branches. -/
def decValid : DecoupledNode → Prop
  | .ray _ => True
  | .branch s j k x => (s = 0 ∨ 1 ≤ j) ∧ x % 2 = 1 ∧ syrOdd x k = decSeed s j

instance (u : DecoupledNode) : Decidable (decValid u) := by
  cases u <;> unfold decValid <;> infer_instance

/-- One-step forward evolution of the decoupled coalescing phase-flow model. -/
def decStep : DecoupledNode → DecoupledNode
  | .ray s => .ray (s + 1)
  | .branch s _j 0 _ => .ray s
  | .branch s j (k + 1) x => .branch s j k (syr x)

/-- Integer phase coordinate `p(u) ∈ ℤ`, advancing by `+1` under every step. -/
def decPhase : DecoupledNode → ℤ
  | .ray s => (s : ℤ)
  | .branch s _ k _ => (s : ℤ) - 1 - (k : ℤ)

/-- Mod-`3` residue coordinate `r(u) ∈ ZMod 3`, alternating `1, 2, 1, 2, ...` along the ray
and following `x mod 3` on every off-ray branch. -/
def decRes : DecoupledNode → ZMod 3
  | .ray s => if s % 2 = 0 then 1 else 2
  | .branch _ _ _ x => (x : ZMod 3)

/-- Local inverse-fiber weight multiplier determined by `decRes u ∈ ZMod 3`:
`0` for `0 mod 3`, `1` for `1 mod 3`, `2` for `2 mod 3`. -/
def decResFactor (u : DecoupledNode) : ℝ :=
  if decRes u = 0 then 0 else if decRes u = 1 then 1 else 2

/-- Ray weight along the unrolled `-5 → -7 → -5` cycle (`w(2m) = (8/9)^m`, `w(2m+1) = (2/3)(8/9)^m`). -/
noncomputable def rayWeight (s : ℕ) : ℝ :=
  (if s % 2 = 0 then 1 else 2 / 3) * (8 / 9 : ℝ) ^ (s / 2)

/-- Root weight of off-ray branch `(s, j)` directly upstream of `ray s`. -/
noncomputable def branchRootWeight (s j : ℕ) : ℝ :=
  (if s % 2 = 0 then 3 / (4 : ℝ) ^ (j + 1) else 3 / (2 * (4 : ℝ) ^ j)) * rayWeight s

/-- Exact positive inverse-transfer weight of every node in `DecoupledNode`. -/
noncomputable def decWeight : DecoupledNode → ℝ
  | .ray s => rayWeight s
  | .branch s j k x =>
      branchRootWeight s j * ((3 : ℝ) ^ k / (2 : ℝ) ^ (∑ i ∈ Finset.range k, syrVal (syrOdd x i)))

/-- Total weight of all valid nodes at integer phase `t : ℤ`. -/
noncomputable def decSliceMass (t : ℤ) : ℝ :=
  ∑' u : DecoupledNode, if decValid u ∧ decPhase u = t then decWeight u else 0

/-- Total signed ternary mass `q(t) = ∑_{u ∈ S_t} (decResFactor u - 1) * w(u)` at phase `t : ℤ`. -/
noncomputable def decSignedMass (t : ℤ) : ℝ :=
  ∑' u : DecoupledNode, if decValid u ∧ decPhase u = t then (decResFactor u - 1) * decWeight u else 0

/-- Normalized unweighted phase-slice probability of node `u` at phase `t`. -/
noncomputable def decSliceProb (t : ℤ) (u : DecoupledNode) : ℝ :=
  decWeight u / decSliceMass t

private lemma decSeed_odd (s j : ℕ) : decSeed s j % 2 = 1 := by
  unfold decSeed
  have hlt : (if s % 2 = 0 then 2 + j else 1 + j) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases ((if s % 2 = 0 then 2 + j else 1 + j) % 3) <;> decide

private lemma decSeed_pos (s j : ℕ) : 0 < decSeed s j := by
  have := decSeed_odd s j; omega

private lemma rayWeight_pos (s : ℕ) : 0 < rayWeight s := by
  unfold rayWeight; split_ifs <;> positivity

private lemma rayWeight_step_even {s : ℕ} (hs : s % 2 = 0) :
    rayWeight (s + 1) = (2 / 3 : ℝ) * rayWeight s := by
  unfold rayWeight
  have h1 : (s + 1) % 2 ≠ 0 := by omega
  have h2 : (s + 1) / 2 = s / 2 := by omega
  simp only [hs, h1, h2, ↓reduceIte]; ring

private lemma rayWeight_step_odd {s : ℕ} (hs : s % 2 = 1) :
    rayWeight (s + 1) = (4 / 3 : ℝ) * rayWeight s := by
  unfold rayWeight
  have h1 : (s + 1) % 2 = 0 := by omega
  have h2 : s % 2 ≠ 0 := by omega
  have h3 : (s + 1) / 2 = s / 2 + 1 := by omega
  simp only [h1, h2, h3, ↓reduceIte, pow_succ]; ring

private lemma branchRootWeight_pos (s j : ℕ) : 0 < branchRootWeight s j := by
  unfold branchRootWeight; have := rayWeight_pos s; split_ifs <;> positivity

private lemma decWeight_pos (u : DecoupledNode) : 0 < decWeight u := by
  cases u with
  | ray s => exact rayWeight_pos s
  | branch s j k x =>
    unfold decWeight; exact mul_pos (branchRootWeight_pos s j) (by positivity)

private lemma decStep_valid {u : DecoupledNode} (hu : decValid u) : decValid (decStep u) := by
  cases u with
  | ray s => trivial
  | branch s j k x =>
    cases k with
    | zero => trivial
    | succ k' =>
      rcases hu with ⟨hsj, _, hodd⟩
      exact ⟨hsj, (twoVal_spec_37b (Nat.succ_pos (3 * x))).2, hodd⟩

private lemma decPhase_step (u : DecoupledNode) : decPhase (decStep u) = decPhase u + 1 := by
  cases u with
  | ray s => simp [decStep, decPhase]
  | branch s j k x =>
    cases k <;> simp [decStep, decPhase]; omega

private lemma decStep_iter_phase (u : DecoupledNode) (m : ℕ) :
    decPhase (decStep^[m] u) = decPhase u + (m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', decPhase_step, ih]; push_cast; ring

private lemma decStep_iter_ray (s m : ℕ) : decStep^[m] (.ray s) = .ray (s + m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl

private lemma decStep_iter_branch_hit (s j k x : ℕ) :
    decStep^[k + 1] (.branch s j k x) = .ray s := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (syr x)

private lemma decResFactor_branch_sub_one (s j k x : ℕ) :
    decResFactor (.branch s j k x) - 1 = chi3 x := by
  unfold decResFactor decRes chi3
  have hmod : x % 3 < 3 := Nat.mod_lt x (by norm_num)
  have h0 : ((x : ZMod 3) = 0) ↔ x % 3 = 0 := by
    rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  have h1 : ((x : ZMod 3) = 1) ↔ x % 3 = 1 := by
    have : (1 : ZMod 3) = ((1 : ℕ) : ZMod 3) := by norm_num
    rw [this, ZMod.natCast_eq_natCast_iff]
    change x % 3 = 1 % 3 ↔ x % 3 = 1
    simp
  interval_cases hm : x % 3
  · have h0' : (x : ZMod 3) = 0 := h0.2 rfl
    simp [h0']
  · have h1' : (x : ZMod 3) = 1 := h1.2 rfl
    simp [h1']
  · have h0' : (x : ZMod 3) ≠ 0 := fun h => by have := h0.1 h; omega
    have h1' : (x : ZMod 3) ≠ 1 := fun h => by have := h1.1 h; omega
    simp [h0', h1']; norm_num

private lemma syrDensity_hasSum_preimages (k : ℕ) {z : ℕ} (hz : z % 2 = 1) :
    HasSum (fun x : ℕ =>
      if x % 2 = 1 ∧ syrOdd x k = z then
        (3 : ℝ) ^ k / (2 : ℝ) ^ (∑ i ∈ Finset.range k, syrVal (syrOdd x i))
      else 0) (syrDensity k z) := by
  have hrec := (syrRecip_eq_tsum_preimages k hz).mul_left (z : ℝ)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hval : (z : ℝ) * (syrDensity k z / (z : ℝ)) = syrDensity k z := mul_div_cancel₀ _ hz_pos.ne'
  rw [hval] at hrec
  refine hrec.congr_fun fun x => ?_
  by_cases hx : x % 2 = 1 ∧ syrOdd x k = z
  · simp only [hx, and_self, ↓reduceIte]
    have hdisc := rDiscProd_div_eq_three_pow_div_two_pow hx.1 k
      (∑ i ∈ Finset.range k, syrVal (syrOdd x i)) hx.2 rfl
    rw [hdisc]; field_simp [hz_pos.ne']
  · simp [hx]

private lemma syrDensity_diff_hasSum_preimages (k : ℕ) {z : ℕ} (hz : z % 2 = 1) :
    HasSum (fun x : ℕ =>
      if x % 2 = 1 ∧ syrOdd x k = z then
        chi3 x * ((3 : ℝ) ^ k / (2 : ℝ) ^ (∑ i ∈ Finset.range k, syrVal (syrOdd x i)))
      else 0) (syrDensity (k + 1) z - syrDensity k z) := by
  have hrec := (syrRecipDiff_eq_tsum_chi3 k hz).mul_left (z : ℝ)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hval : (z : ℝ) * ((syrDensity (k + 1) z - syrDensity k z) / (z : ℝ)) =
      syrDensity (k + 1) z - syrDensity k z := mul_div_cancel₀ _ hz_pos.ne'
  rw [hval] at hrec
  refine hrec.congr_fun fun x => ?_
  by_cases hx : x % 2 = 1 ∧ syrOdd x k = z
  · simp only [hx, and_self, ↓reduceIte]
    have hdisc := rDiscProd_div_eq_three_pow_div_two_pow hx.1 k
      (∑ i ∈ Finset.range k, syrVal (syrOdd x i)) hx.2 rfl
    rw [hdisc]; field_simp [hz_pos.ne']
  · simp [hx]

/-- Exact closed-form branch mass `∑_{j} branchRootWeight s j * syrDensity k (decSeed s j)`. -/
private noncomputable def branchMass (s k : ℕ) : ℝ :=
  if s = 0 then
    (4 / 21 : ℝ) * syrDensity k 3 + (1 / 21 : ℝ) * syrDensity k 1 + (16 / 21 : ℝ) * syrDensity k 5
  else if s % 2 = 0 then
    rayWeight s * ((4 / 21 : ℝ) * syrDensity k 3 + (1 / 21 : ℝ) * syrDensity k 1 + (1 / 84 : ℝ) * syrDensity k 5)
  else
    rayWeight s * ((2 / 21 : ℝ) * syrDensity k 3 + (1 / 42 : ℝ) * syrDensity k 1 + (8 / 21 : ℝ) * syrDensity k 5)

private lemma hasSum_mod3_geom (r : ℕ) (a : ℕ → ℝ) (ha : ∀ m, a (3 * m + r) = a r) :
    HasSum (fun m : ℕ => a (3 * m + r) / (4 : ℝ) ^ (3 * m + r)) ((64 / 63 : ℝ) * (a r / (4 : ℝ) ^ r)) := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 64) (by norm_num : (1 / 64 : ℝ) < 1)).mul_left
    (a r / (4 : ℝ) ^ r)
  have hval : (a r / (4 : ℝ) ^ r) * (1 - 1 / 64 : ℝ)⁻¹ = (64 / 63 : ℝ) * (a r / (4 : ℝ) ^ r) := by ring
  rw [hval] at hg
  refine hg.congr_fun fun m => ?_
  rw [ha m, pow_add, pow_mul]
  have h64 : ((4 : ℝ) ^ 3) = 64 := by norm_num
  rw [h64, one_div, inv_pow]; ring

private lemma branchMass_hasSum_j (s k : ℕ) :
    HasSum (fun j : ℕ =>
      if s = 0 ∨ 1 ≤ j then branchRootWeight s j * syrDensity k (decSeed s j) else 0)
      (branchMass s k) := by
  let f : ℕ → ℝ := fun j => if s = 0 ∨ 1 ≤ j then branchRootWeight s j * syrDensity k (decSeed s j) else 0
  have hper : ∀ r m : ℕ, decSeed s (3 * m + r + 1) = decSeed s (r + 1) := fun r m => by
    unfold decSeed
    split_ifs <;> · congr 1; omega
  have hshift : HasSum (fun j : ℕ => f (j + 1)) (branchMass s k - f 0) := by
    let e : ℕ × Fin 3 ≃ ℕ :=
      { toFun := fun p => 3 * p.1 + p.2.1
        invFun := fun n => (n / 3, ⟨n % 3, Nat.mod_lt n (by norm_num)⟩)
        left_inv := fun ⟨m, ⟨r, hr⟩⟩ => by ext <;> dsimp <;> omega
        right_inv := fun n => by dsimp; omega }
    rw [← e.hasSum_iff]
    let c0 : ℝ := if s % 2 = 0 then 3 / 16 else 3 / 8
    have hfin : ∀ r : Fin 3, HasSum (fun m : ℕ => f (3 * m + r.1 + 1))
        ((64 / 63 : ℝ) * (c0 * rayWeight s * syrDensity k (decSeed s (r.1 + 1)) / (4 : ℝ) ^ r.1)) := fun r => by
      have hg := hasSum_mod3_geom r.1 (fun n => c0 * rayWeight s * syrDensity k (decSeed s (n + 1)))
        (fun m => by rw [hper r.1 m])
      refine hg.congr_fun fun m => ?_
      dsimp [f, branchRootWeight, c0]
      simp only [show s = 0 ∨ 1 ≤ 3 * m + r.1 + 1 by omega, ↓reduceIte]
      have hpow1 : (4 : ℝ) ^ (3 * m + r.1 + 1 + 1) = 16 * (4 : ℝ) ^ (3 * m + r.1) := by
        rw [show 3 * m + r.1 + 1 + 1 = (3 * m + r.1) + 2 by omega, pow_add]; norm_num; ring
      have hpow2 : (4 : ℝ) ^ (3 * m + r.1 + 1) = 4 * (4 : ℝ) ^ (3 * m + r.1) := by
        rw [pow_succ]; ring
      split_ifs
      · rw [hpow1]; ring
      · rw [hpow2]; ring
    have hprod := hasSum_sum (s := Finset.univ) fun r : Fin 3 => fun _ => hfin r
    have hsum_eq : ∑ r : Fin 3,
        (64 / 63 : ℝ) * (c0 * rayWeight s * syrDensity k (decSeed s (r.1 + 1)) / (4 : ℝ) ^ r.1) =
        branchMass s k - f 0 := by
      rw [Fin.sum_univ_three]
      dsimp [f, c0, branchMass, branchRootWeight, decSeed]
      by_cases hs0 : s = 0
      · subst hs0; simp [rayWeight]; ring
      · by_cases hse : s % 2 = 0
        · simp [hs0, hse]; ring
        · simp [hs0, hse]; ring
    rw [hsum_eq] at hprod
    have hnn : ∀ p : ℕ × Fin 3, 0 ≤ f (e p + 1) := fun p => by
      dsimp [f]; split_ifs
      · exact mul_nonneg (branchRootWeight_pos _ _).le (syrDensity_nonneg _ _)
      · exact le_rfl
    have hsumm : Summable (fun p : ℕ × Fin 3 => f (e p + 1)) := by
      have hswap : Summable (fun p : Fin 3 × ℕ => f (3 * p.2 + p.1.1 + 1)) :=
        (summable_prod_of_nonneg (fun p => hnn (p.2, p.1))).2 ⟨fun r => (hfin r).summable, (hasSum_fintype _).summable⟩
      exact hswap.comp_injective Prod.swap_injective
    have hts := hsumm.hasSum
    have heq_ts : ∑' p : ℕ × Fin 3, f (e p + 1) = branchMass s k - f 0 := by
      rw [hsumm.tsum_prod' (fun _ => (hasSum_fintype _).summable)]
      rw [← hprod.tsum_eq]
      exact tsum_congr fun m => by simp [e]
    rwa [heq_ts] at hts
  have hadd := (hasSum_nat_add_iff' 1 (f := f)).1 (by simpa [Finset.sum_range_one] using hshift)
  simpa [sub_add_cancel] using hadd

private lemma branchMass_nonneg (s k : ℕ) : 0 ≤ branchMass s k := by
  unfold branchMass; have := rayWeight_pos s
  split_ifs <;> positivity [syrDensity_nonneg k 1, syrDensity_nonneg k 3, syrDensity_nonneg k 5]

private lemma branchMass_diff_hasSum_j (s k : ℕ) :
    HasSum (fun j : ℕ =>
      if s = 0 ∨ 1 ≤ j then
        branchRootWeight s j * (syrDensity (k + 1) (decSeed s j) - syrDensity k (decSeed s j))
      else 0) (branchMass s (k + 1) - branchMass s k) := by
  refine ((branchMass_hasSum_j s (k + 1)).sub (branchMass_hasSum_j s k)).congr_fun fun j => ?_
  split_ifs <;> ring

private lemma rayWeight_summable : Summable rayWeight := by
  have hdom : Summable (fun s : ℕ => (8 / 9 : ℝ) ^ (s / 2)) := by
    have hhalf : ∀ s : ℕ, (8 / 9 : ℝ) ^ (s / 2) ≤ (9 / 8 : ℝ) * (Real.sqrt (8 / 9)) ^ s := by
      intro s
      have hsq : Real.sqrt (8 / 9) ^ 2 = 8 / 9 := Real.sq_sqrt (by norm_num)
      have h1 : (Real.sqrt (8 / 9)) ^ (2 * (s / 2)) = (8 / 9 : ℝ) ^ (s / 2) := by
        rw [pow_mul, hsq]
      rcases Nat.even_or_odd' s with ⟨m, rfl | rfl⟩
      · have : (2 * m) / 2 = m := by omega
        rw [this, pow_mul, hsq]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 9) m]
      · have : (2 * m + 1) / 2 = m := by omega
        rw [this, pow_succ, pow_mul, hsq]
        have hsqrt_ge : (8 / 9 : ℝ) ≤ Real.sqrt (8 / 9) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8 / 9)]
          exact Real.sqrt_le_sqrt (by norm_num)
        have hm0 : (0 : ℝ) ≤ (8 / 9 : ℝ) ^ m := by positivity
        nlinarith
    have hlt1 : Real.sqrt (8 / 9) < 1 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    exact Summable.of_nonneg_of_le (fun _ => by positivity) hhalf
      ((summable_geometric_of_lt_one (Real.sqrt_nonneg _) hlt1).mul_left _)
  refine Summable.of_nonneg_of_le (fun s => (rayWeight_pos s).le) (fun s => ?_) hdom
  unfold rayWeight
  split_ifs
  · linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 9) (s / 2)]
  · nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 9) (s / 2)]

private lemma syrDensity_uniform_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, ∀ z ∈ ({1, 3, 5} : Finset ℕ), syrDensity k z ≤ M := by
  have hs1 := syracuse_density_pointwise_abs_summable (show 1 % 2 = 1 by decide)
  have hs3 := syracuse_density_pointwise_abs_summable (show 3 % 2 = 1 by decide)
  have hs5 := syracuse_density_pointwise_abs_summable (show 5 % 2 = 1 by decide)
  refine ⟨1 + (∑' n, |syrDensity (n + 1) 1 - syrDensity n 1|) +
      (∑' n, |syrDensity (n + 1) 3 - syrDensity n 3|) +
      (∑' n, |syrDensity (n + 1) 5 - syrDensity n 5|), by positivity, fun k z hz => ?_⟩
  have htel : ∀ y : ℕ, syrDensity k y ≤ 1 + ∑ n ∈ Finset.range k, |syrDensity (n + 1) y - syrDensity n y| := by
    intro y; induction k with
    | zero => simp [syrDensity_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have habs : syrDensity (m + 1) y - syrDensity m y ≤ |syrDensity (m + 1) y - syrDensity m y| := le_abs_self _
      linarith
  have ht1 : 0 ≤ ∑' n, |syrDensity (n + 1) 1 - syrDensity n 1| := tsum_nonneg fun _ => abs_nonneg _
  have ht3 : 0 ≤ ∑' n, |syrDensity (n + 1) 3 - syrDensity n 3| := tsum_nonneg fun _ => abs_nonneg _
  have ht5 : 0 ≤ ∑' n, |syrDensity (n + 1) 5 - syrDensity n 5| := tsum_nonneg fun _ => abs_nonneg _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · linarith [htel 1, hs1.sum_le_tsum (Finset.range k) (fun _ _ => abs_nonneg _)]
  · linarith [htel 3, hs3.sum_le_tsum (Finset.range k) (fun _ _ => abs_nonneg _)]
  · linarith [htel 5, hs5.sum_le_tsum (Finset.range k) (fun _ _ => abs_nonneg _)]

private lemma branchMass_le_mul_rayWeight :
    ∃ M : ℝ, 0 < M ∧ ∀ s k : ℕ, branchMass s k ≤ M * rayWeight s := by
  rcases syrDensity_uniform_bound with ⟨M, hM, hMb⟩
  refine ⟨M, hM, fun s k => ?_⟩
  have h1 := hMb k 1 (by simp)
  have h3 := hMb k 3 (by simp)
  have h5 := hMb k 5 (by simp)
  unfold branchMass
  by_cases hs0 : s = 0
  · subst hs0; simp only [↓reduceIte, rayWeight]; norm_num; linarith
  · simp only [hs0, ↓reduceIte]
    have hrp := (rayWeight_pos s).le
    split_ifs <;> nlinarith

private lemma decSliceMass_closed (t : ℤ) :
    HasSum (fun u : DecoupledNode => if decValid u ∧ decPhase u = t then decWeight u else 0)
      ((if 0 ≤ t then rayWeight t.toNat else 0) +
        ∑' s : ℕ, if t < (s : ℤ) then branchMass s ((s - 1 - t).toNat) else 0) := by
  let e : ℕ ⊕ ((s : ℕ) × (j : ℕ) × (k : ℕ) × ℕ) ≃ DecoupledNode :=
    { toFun := fun v => match v with
        | .inl s => .ray s
        | .inr ⟨s, j, k, x⟩ => .branch s j k x
      invFun := fun u => match u with
        | .ray s => .inl s
        | .branch s j k x => .inr ⟨s, j, k, x⟩
      left_inv := fun v => by rcases v with s | ⟨s, j, k, x⟩ <;> rfl
      right_inv := fun u => by cases u <;> rfl }
  rw [← e.hasSum_iff]
  apply HasSum.sum
  · -- Ray part
    have hray : (fun s : ℕ => if decValid (.ray s) ∧ decPhase (.ray s) = t then decWeight (.ray s) else 0) =
        (fun s : ℕ => if 0 ≤ t ∧ s = t.toNat then rayWeight s else 0) := by
      funext s; simp only [decValid, decPhase, decWeight, true_and]
      by_cases h : (s : ℤ) = t
      · have h0 : 0 ≤ t := by omega
        have hs : s = t.toNat := by omega
        simp [h0, hs]
      · have hnot : ¬ (0 ≤ t ∧ s = t.toNat) := by omega
        simp [h, hnot]
    change HasSum (fun s : ℕ => if decValid (.ray s) ∧ decPhase (.ray s) = t then decWeight (.ray s) else 0) _
    rw [hray]
    by_cases h0 : 0 ≤ t
    · simp only [h0, true_and, ↓reduceIte]
      exact (hasSum_ite_eq t.toNat (rayWeight t.toNat)).congr_fun fun s => by
        by_cases h : s = t.toNat <;> simp [h]
    · simp only [h0, false_and, ↓reduceIte]; exact hasSum_zero
  · -- Branch part: triple sigma `(s, j, k, x)`
    have hnn : ∀ p : (s : ℕ) × (j : ℕ) × (k : ℕ) × ℕ,
        0 ≤ (if decValid (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) ∧ decPhase (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) = t
             then decWeight (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) else 0) :=
      fun p => by split_ifs; exact (decWeight_pos _).le; exact le_rfl
    have hdom_s : Summable (fun s : ℕ => if t < (s : ℤ) then branchMass s ((s - 1 - t).toNat) else 0) := by
      rcases branchMass_le_mul_rayWeight with ⟨M, _, hM⟩
      refine Summable.of_nonneg_of_le (fun s => by split_ifs; exact branchMass_nonneg _ _; exact le_rfl)
        (fun s => ?_) (rayWeight_summable.mul_left M)
      split_ifs
      · exact hM s _
      · exact mul_nonneg (by positivity) (rayWeight_pos s).le
    -- Evaluate each `(s, j)` fiber over `(k, x)`, then sum over `j` and `s`
    have hinner_sj : ∀ s j : ℕ,
        Summable (fun r : (k : ℕ) × ℕ =>
          if decValid (.branch s j r.1 r.2) ∧ decPhase (.branch s j r.1 r.2) = t
          then decWeight (.branch s j r.1 r.2) else 0) ∧
        (∑' r : (k : ℕ) × ℕ,
          if decValid (.branch s j r.1 r.2) ∧ decPhase (.branch s j r.1 r.2) = t
          then decWeight (.branch s j r.1 r.2) else 0) =
        if t < (s : ℤ) ∧ (s = 0 ∨ 1 ≤ j) then
          branchRootWeight s j * syrDensity ((s - 1 - t).toNat) (decSeed s j)
        else 0 := fun s j => by
      have hxk : ∀ k : ℕ, HasSum (fun x : ℕ =>
          if decValid (.branch s j k x) ∧ decPhase (.branch s j k x) = t
          then decWeight (.branch s j k x) else 0)
          (if t < (s : ℤ) ∧ k = (s - 1 - t).toNat ∧ (s = 0 ∨ 1 ≤ j) then
            branchRootWeight s j * syrDensity k (decSeed s j) else 0) := fun k => by
        by_cases hcond : t < (s : ℤ) ∧ k = (s - 1 - t).toNat ∧ (s = 0 ∨ 1 ≤ j)
        · rcases hcond with ⟨hts, rfl, hsj⟩
          simp only [hts, hsj, and_self, ↓reduceIte]
          refine ((syrDensity_hasSum_preimages ((s - 1 - t).toNat) (decSeed_odd s j)).mul_left (branchRootWeight s j)).congr_fun fun x => ?_
          have hph : decPhase (.branch s j ((s - 1 - t).toNat) x) = t := by dsimp [decPhase]; omega
          dsimp [decValid, decWeight]; simp only [hsj, hph, true_and, and_true]; split_ifs <;> ring
        · simp only [hcond, ↓reduceIte]
          have hzero : (fun x : ℕ => if decValid (.branch s j k x) ∧ decPhase (.branch s j k x) = t
              then decWeight (.branch s j k x) else 0) = fun _ => 0 := by
            funext x; dsimp [decValid, decPhase]
            have : ¬ (((s = 0 ∨ 1 ≤ j) ∧ x % 2 = 1 ∧ syrOdd x k = decSeed s j) ∧ (s : ℤ) - 1 - (k : ℤ) = t) := by
              intro h; exact hcond ⟨by omega, by omega, h.1.1⟩
            simp [this]
          rw [hzero]; exact hasSum_zero
      have houter_k : HasSum (fun k : ℕ => ∑' x : ℕ,
          if decValid (.branch s j k x) ∧ decPhase (.branch s j k x) = t
          then decWeight (.branch s j k x) else 0)
          (if t < (s : ℤ) ∧ (s = 0 ∨ 1 ≤ j) then
            branchRootWeight s j * syrDensity ((s - 1 - t).toNat) (decSeed s j) else 0) := by
        have hcongr : (fun k : ℕ => ∑' x : ℕ, if decValid (.branch s j k x) ∧ decPhase (.branch s j k x) = t
            then decWeight (.branch s j k x) else 0) =
            (fun k : ℕ => if k = (s - 1 - t).toNat then
              (if t < (s : ℤ) ∧ (s = 0 ∨ 1 ≤ j) then
                branchRootWeight s j * syrDensity ((s - 1 - t).toNat) (decSeed s j) else 0) else 0) := by
          funext k; rw [(hxk k).tsum_eq]
          by_cases h1 : k = (s - 1 - t).toNat
          · subst h1; by_cases h2 : t < (s : ℤ) ∧ (s = 0 ∨ 1 ≤ j) <;> simp [h2]
          · simp [h1]
        rw [hcongr]; exact hasSum_ite_eq _ _
      have hs_sig : Summable (fun r : (k : ℕ) × ℕ =>
          if decValid (.branch s j r.1 r.2) ∧ decPhase (.branch s j r.1 r.2) = t
          then decWeight (.branch s j r.1 r.2) else 0) :=
        (summable_sigma_of_nonneg (fun r => hnn ⟨s, j, r⟩)).2 ⟨fun k => (hxk k).summable, houter_k.summable⟩
      exact ⟨hs_sig, by rw [hs_sig.tsum_sigma' (fun k => (hxk k).summable), houter_k.tsum_eq]⟩
    have hinner_s : ∀ s : ℕ,
        Summable (fun q : (j : ℕ) × (k : ℕ) × ℕ =>
          if decValid (.branch s q.1 q.2.1 q.2.2) ∧ decPhase (.branch s q.1 q.2.1 q.2.2) = t
          then decWeight (.branch s q.1 q.2.1 q.2.2) else 0) ∧
        (∑' q : (j : ℕ) × (k : ℕ) × ℕ,
          if decValid (.branch s q.1 q.2.1 q.2.2) ∧ decPhase (.branch s q.1 q.2.1 q.2.2) = t
          then decWeight (.branch s q.1 q.2.1 q.2.2) else 0) =
        if t < (s : ℤ) then branchMass s ((s - 1 - t).toNat) else 0 := fun s => by
      have houter_j : HasSum (fun j : ℕ => ∑' r : (k : ℕ) × ℕ,
          if decValid (.branch s j r.1 r.2) ∧ decPhase (.branch s j r.1 r.2) = t
          then decWeight (.branch s j r.1 r.2) else 0)
          (if t < (s : ℤ) then branchMass s ((s - 1 - t).toNat) else 0) := by
        simp_rw [fun j => (hinner_sj s j).2]
        by_cases hts : t < (s : ℤ)
        · simp only [hts, true_and, ↓reduceIte]; exact branchMass_hasSum_j s ((s - 1 - t).toNat)
        · simp only [hts, false_and, ↓reduceIte]; exact hasSum_zero
      have hs_sig : Summable (fun q : (j : ℕ) × (k : ℕ) × ℕ =>
          if decValid (.branch s q.1 q.2.1 q.2.2) ∧ decPhase (.branch s q.1 q.2.1 q.2.2) = t
          then decWeight (.branch s q.1 q.2.1 q.2.2) else 0) :=
        (summable_sigma_of_nonneg (fun q => hnn ⟨s, q⟩)).2 ⟨fun j => (hinner_sj s j).1, houter_j.summable⟩
      exact ⟨hs_sig, by rw [hs_sig.tsum_sigma' (fun j => (hinner_sj s j).1), houter_j.tsum_eq]⟩
    have hs_tot : Summable (fun p : (s : ℕ) × (j : ℕ) × (k : ℕ) × ℕ =>
        if decValid (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) ∧ decPhase (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) = t
        then decWeight (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) else 0) :=
      (summable_sigma_of_nonneg hnn).2
        ⟨fun s => (hinner_s s).1, hdom_s.congr fun s => ((hinner_s s).2).symm⟩
    have hts := hs_tot.hasSum
    have heq_tot : (∑' p : (s : ℕ) × (j : ℕ) × (k : ℕ) × ℕ,
        if decValid (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) ∧ decPhase (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) = t
        then decWeight (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) else 0) =
        ∑' s : ℕ, if t < (s : ℤ) then branchMass s ((s - 1 - t).toNat) else 0 := by
      rw [hs_tot.tsum_sigma' (fun s => (hinner_s s).1)]
      exact tsum_congr fun s => (hinner_s s).2
    rwa [heq_tot] at hts

private lemma decSliceMass_eq (t : ℤ) :
    decSliceMass t = (if 0 ≤ t then rayWeight t.toNat else 0) +
      ∑' s : ℕ, if t < (s : ℤ) then branchMass s ((s - 1 - t).toNat) else 0 :=
  (decSliceMass_closed t).tsum_eq

private lemma decSignedMass_eq (t : ℤ) :
    decSignedMass t = (if 0 ≤ t ∧ t.toNat % 2 = 1 then rayWeight t.toNat else 0) +
      ∑' s : ℕ, if t < (s : ℤ) then
        (branchMass s ((s - t).toNat) - branchMass s ((s - 1 - t).toNat)) else 0 := by
  -- Use `decSliceMass_closed` summability to justify `Summable` of the signed weight over `DecoupledNode`
  have hs_abs : Summable (fun u : DecoupledNode =>
      if decValid u ∧ decPhase u = t then (decResFactor u - 1) * decWeight u else 0) := by
    refine Summable.of_norm_bounded (decSliceMass_closed t).summable fun u => ?_
    rw [Real.norm_eq_abs]
    by_cases hu : decValid u ∧ decPhase u = t
    · simp only [hu, and_self, ↓reduceIte, abs_mul, abs_of_pos (decWeight_pos u)]
      have hfac : |decResFactor u - 1| ≤ 1 := by
        unfold decResFactor; split_ifs <;> norm_num
      nlinarith [decWeight_pos u]
    · simp [hu]
  -- Evaluate via `e : ℕ ⊕ ((s : ℕ) × (j : ℕ) × (k : ℕ) × ℕ) ≃ DecoupledNode`
  let e : ℕ ⊕ ((s : ℕ) × (j : ℕ) × (k : ℕ) × ℕ) ≃ DecoupledNode :=
    { toFun := fun v => match v with
        | .inl s => .ray s
        | .inr ⟨s, j, k, x⟩ => .branch s j k x
      invFun := fun u => match u with
        | .ray s => .inl s
        | .branch s j k x => .inr ⟨s, j, k, x⟩
      left_inv := fun v => by rcases v with s | ⟨s, j, k, x⟩ <;> rfl
      right_inv := fun u => by cases u <;> rfl }
  have hsum_e := (e.hasSum_iff).2 hs_abs.hasSum
  have hray : HasSum (fun s : ℕ =>
      if decValid (.ray s) ∧ decPhase (.ray s) = t then (decResFactor (.ray s) - 1) * decWeight (.ray s) else 0)
      (if 0 ≤ t ∧ t.toNat % 2 = 1 then rayWeight t.toNat else 0) := by
    have hcongr : (fun s : ℕ =>
        if decValid (.ray s) ∧ decPhase (.ray s) = t then (decResFactor (.ray s) - 1) * decWeight (.ray s) else 0) =
        (fun s : ℕ => if s = t.toNat then (if 0 ≤ t ∧ t.toNat % 2 = 1 then rayWeight t.toNat else 0) else 0) := by
      funext s; simp only [decValid, decPhase, decWeight, decResFactor, decRes, true_and]
      by_cases hst : (s : ℤ) = t
      · have h0 : 0 ≤ t := by omega
        have hs : s = t.toNat := by omega
        subst hs; simp only [hst, h0, true_and, ↓reduceIte]
        by_cases hev : t.toNat % 2 = 0
        · simp [hev]
        · have hodd : t.toNat % 2 = 1 := by omega
          have h20 : (2 : ZMod 3) ≠ 0 := by decide
          have h21 : (2 : ZMod 3) ≠ 1 := by decide
          simp [hodd, h20, h21]; norm_num
      · by_cases hs : s = t.toNat
        · have h0 : ¬ 0 ≤ t := by omega
          simp [hs, h0]
        · simp [hst, hs]
    rw [hcongr]; exact hasSum_ite_eq _ _
  have hbranch_s : Summable (fun p : (s : ℕ) × (j : ℕ) × (k : ℕ) × ℕ =>
      if decValid (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) ∧ decPhase (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) = t
      then (decResFactor (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) - 1) * decWeight (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) else 0) :=
    (hs_abs.comp_injective e.injective).comp_injective Sum.inr_injective
  have hbranch_sum : HasSum (fun p : (s : ℕ) × (j : ℕ) × (k : ℕ) × ℕ =>
      if decValid (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) ∧ decPhase (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) = t
      then (decResFactor (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) - 1) * decWeight (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) else 0)
      (∑' s : ℕ, if t < (s : ℤ) then
        (branchMass s ((s - t).toNat) - branchMass s ((s - 1 - t).toNat)) else 0) := by
    have hsigma := hbranch_s.hasSum
    have heq_ts : (∑' p : (s : ℕ) × (j : ℕ) × (k : ℕ) × ℕ,
        if decValid (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) ∧ decPhase (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) = t
        then (decResFactor (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) - 1) * decWeight (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) else 0) =
        ∑' s : ℕ, if t < (s : ℤ) then
          (branchMass s ((s - t).toNat) - branchMass s ((s - 1 - t).toNat)) else 0 := by
      rw [hbranch_s.tsum_sigma' (fun s => hbranch_s.sigma_factor s)]
      refine tsum_congr fun s => ?_
      have hs_s := hbranch_s.sigma_factor s
      by_cases hts : t < (s : ℤ)
      · simp only [hts, ↓reduceIte]
        have hk1 : (s - t).toNat = (s - 1 - t).toNat + 1 := by omega
        rw [hk1]
        rw [hs_s.tsum_sigma' (fun j => hs_s.sigma_factor j)]
        rw [← (branchMass_diff_hasSum_j s ((s - 1 - t).toNat)).tsum_eq]
        refine tsum_congr fun j => ?_
        have hs_j := hs_s.sigma_factor j
        rw [hs_j.tsum_sigma' (fun k => hs_j.sigma_factor k)]
        have hxk : ∀ k : ℕ, (∑' x : ℕ,
            if decValid (.branch s j k x) ∧ decPhase (.branch s j k x) = t
            then (decResFactor (.branch s j k x) - 1) * decWeight (.branch s j k x) else 0) =
            if k = (s - 1 - t).toNat then
              (if s = 0 ∨ 1 ≤ j then
                branchRootWeight s j * (syrDensity ((s - 1 - t).toNat + 1) (decSeed s j) - syrDensity ((s - 1 - t).toNat) (decSeed s j)) else 0)
            else 0 := fun k => by
          by_cases hcond : k = (s - 1 - t).toNat ∧ (s = 0 ∨ 1 ≤ j)
          · rcases hcond with ⟨rfl, hsj⟩
            simp only [hsj, ↓reduceIte]
            refine (((syrDensity_diff_hasSum_preimages ((s - 1 - t).toNat) (decSeed_odd s j)).mul_left (branchRootWeight s j)).congr_fun fun x => ?_).tsum_eq
            have hph : decPhase (.branch s j ((s - 1 - t).toNat) x) = t := by dsimp [decPhase]; omega
            rw [decResFactor_branch_sub_one]; dsimp [decValid, decWeight]
            simp only [hsj, hph, true_and, and_true]; split_ifs <;> ring
          · have hzero : (fun x : ℕ => if decValid (.branch s j k x) ∧ decPhase (.branch s j k x) = t
                then (decResFactor (.branch s j k x) - 1) * decWeight (.branch s j k x) else 0) = fun _ => 0 := by
              funext x; dsimp [decValid, decPhase]
              have : ¬ (((s = 0 ∨ 1 ≤ j) ∧ x % 2 = 1 ∧ syrOdd x k = decSeed s j) ∧ (s : ℤ) - 1 - (k : ℤ) = t) := by
                intro h; exact hcond ⟨by omega, h.1.1⟩
              simp [this]
            rw [hzero, tsum_zero]
            by_cases h1 : k = (s - 1 - t).toNat <;> simp_all
        simp_rw [hxk]; exact (hasSum_ite_eq _ _).tsum_eq
      · simp only [hts, ↓reduceIte]
        have hzero : (fun q : (j : ℕ) × (k : ℕ) × ℕ =>
            if decValid (.branch s q.1 q.2.1 q.2.2) ∧ decPhase (.branch s q.1 q.2.1 q.2.2) = t
            then (decResFactor (.branch s q.1 q.2.1 q.2.2) - 1) * decWeight (.branch s q.1 q.2.1 q.2.2) else 0) = fun _ => 0 := by
          funext q; have hph : decPhase (.branch s q.1 q.2.1 q.2.2) ≠ t := by dsimp [decPhase]; omega
          simp [hph]
        rw [hzero, tsum_zero]
    rwa [heq_ts] at hsigma
  exact (HasSum.unique hsum_e (hray.sum hbranch_sum))

private lemma branchMass_zero_eval (s : ℕ) :
    branchMass s 0 = (if s = 0 then 1 else if s % 2 = 0 then 1 / 4 else 1 / 2) * rayWeight s := by
  unfold branchMass
  simp only [syrDensity_zero]
  by_cases hs0 : s = 0
  · subst hs0; simp [rayWeight]; ring
  · by_cases hse : s % 2 = 0 <;> simp [hs0, hse] <;> ring

private lemma decSliceMass_conservation (t : ℤ) :
    decSliceMass (t - 1) - decSliceMass t = decSignedMass t := by
  rw [decSliceMass_eq (t - 1), decSliceMass_eq t, decSignedMass_eq t]
  have hs_cur : Summable (fun s : ℕ => if t < (s : ℤ) then branchMass s ((s - 1 - t).toNat) else 0) := by
    rcases branchMass_le_mul_rayWeight with ⟨M, _, hM⟩
    exact Summable.of_nonneg_of_le (fun s => by split_ifs; exact branchMass_nonneg _ _; exact le_rfl)
      (fun s => by split_ifs; exact hM s _; exact mul_nonneg (by positivity) (rayWeight_pos s).le)
      (rayWeight_summable.mul_left M)
  have hs_prev : Summable (fun s : ℕ => if t < (s : ℤ) then branchMass s ((s - t).toNat) else 0) := by
    rcases branchMass_le_mul_rayWeight with ⟨M, _, hM⟩
    exact Summable.of_nonneg_of_le (fun s => by split_ifs; exact branchMass_nonneg _ _; exact le_rfl)
      (fun s => by split_ifs; exact hM s _; exact mul_nonneg (by positivity) (rayWeight_pos s).le)
      (rayWeight_summable.mul_left M)
  -- Split `∑' s, if t - 1 < s then branchMass s ((s - t).toNat)` into `s = t.toNat` (if `0 ≤ t`) plus `t < s`
  have hsplit : (∑' s : ℕ, if t - 1 < (s : ℤ) then branchMass s ((s - 1 - (t - 1)).toNat) else 0) =
      (if 0 ≤ t then branchMass t.toNat 0 else 0) +
      ∑' s : ℕ, if t < (s : ℤ) then branchMass s ((s - t).toNat) else 0 := by
    have hcongr : (fun s : ℕ => if t - 1 < (s : ℤ) then branchMass s ((s - 1 - (t - 1)).toNat) else 0) =
        (fun s : ℕ => (if s = t.toNat then (if 0 ≤ t then branchMass t.toNat 0 else 0) else 0) +
          (if t < (s : ℤ) then branchMass s ((s - t).toNat) else 0)) := by
      funext s
      have heq : s - 1 - (t - 1) = (s : ℤ) - t := by ring
      rw [heq]
      by_cases hst : (s : ℤ) = t
      · have h0 : 0 ≤ t := by omega
        have hs : s = t.toNat := by omega
        simp [hs, h0]
      · by_cases hlt : t < (s : ℤ)
        · have hlt' : t - 1 < (s : ℤ) := by omega
          by_cases hs : s = t.toNat
          · have h0 : ¬ 0 ≤ t := by omega
            simp [hs, h0]
          · simp [hlt, hlt', hs]
        · have hnlt' : ¬ t - 1 < (s : ℤ) := by omega
          by_cases hs : s = t.toNat
          · have h0 : ¬ 0 ≤ t := by omega
            simp [hs, h0]
          · simp [hlt, hnlt', hs]
    rw [hcongr, (hasSum_ite_eq _ _).summable.tsum_add hs_prev, (hasSum_ite_eq _ _).tsum_eq]
  rw [hsplit]
  have hdiff_sum : (∑' s : ℕ, if t < (s : ℤ) then branchMass s ((s - t).toNat) else 0) -
      (∑' s : ℕ, if t < (s : ℤ) then branchMass s ((s - 1 - t).toNat) else 0) =
      ∑' s : ℕ, if t < (s : ℤ) then (branchMass s ((s - t).toNat) - branchMass s ((s - 1 - t).toNat)) else 0 := by
    rw [← hs_prev.tsum_sub hs_cur]
    exact tsum_congr fun s => by split_ifs <;> ring
  have hray_bal : (if 0 ≤ t - 1 then rayWeight (t - 1).toNat else 0) +
      (if 0 ≤ t then branchMass t.toNat 0 else 0) -
      (if 0 ≤ t then rayWeight t.toNat else 0) =
      if 0 ≤ t ∧ t.toNat % 2 = 1 then rayWeight t.toNat else 0 := by
    by_cases h0 : 0 ≤ t
    · by_cases ht0 : t = 0
      · subst ht0; simp [branchMass_zero_eval]
      · have h0' : 0 ≤ t - 1 := by omega
        have hs_pos : 0 < t.toNat := by omega
        have hs_eq : t.toNat = (t - 1).toNat + 1 := by omega
        have hs_ne0 : t.toNat ≠ 0 := by omega
        simp only [h0, h0', true_and, ↓reduceIte, branchMass_zero_eval, hs_ne0]
        by_cases hev : t.toNat % 2 = 0
        · have hodd_prev : (t - 1).toNat % 2 = 1 := by omega
          have hstep := rayWeight_step_odd hodd_prev
          rw [← hs_eq] at hstep
          simp only [hev, ↓reduceIte, show (0 : ℕ) ≠ 1 by decide]; linarith
        · have hev_prev : (t - 1).toNat % 2 = 0 := by omega
          have hodd : t.toNat % 2 = 1 := by omega
          have hstep := rayWeight_step_even hev_prev
          rw [← hs_eq] at hstep
          simp only [hodd, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]; linarith
    · have h1 : ¬ 1 ≤ t := by omega
      simp [h0, h1]
  linarith

private lemma decSignedMass_abs_summable : Summable (fun t : ℤ => |decSignedMass t|) := by
  have h1 := syracuse_density_pointwise_abs_summable (show 1 % 2 = 1 by decide)
  have h3 := syracuse_density_pointwise_abs_summable (show 3 % 2 = 1 by decide)
  have h5 := syracuse_density_pointwise_abs_summable (show 5 % 2 = 1 by decide)
  -- Define nonnegative `B(s, k) := |branchMass s (k + 1) - branchMass s k|`
  let B : ℕ × ℕ → ℝ := fun p => |branchMass p.1 (p.2 + 1) - branchMass p.1 p.2|
  have hB_le : ∀ s k : ℕ, B (s, k) ≤ rayWeight s *
      (|syrDensity (k + 1) 3 - syrDensity k 3| + |syrDensity (k + 1) 1 - syrDensity k 1| +
       |syrDensity (k + 1) 5 - syrDensity k 5|) := fun s k => by
    dsimp [B]; unfold branchMass
    have hrp := (rayWeight_pos s).le
    by_cases hs0 : s = 0
    · subst hs0; simp only [↓reduceIte, rayWeight]; norm_num
      have hfac : ((4 / 21 : ℝ) * syrDensity (k + 1) 3 + (1 / 21 : ℝ) * syrDensity (k + 1) 1 +
          (16 / 21 : ℝ) * syrDensity (k + 1) 5) -
          ((4 / 21 : ℝ) * syrDensity k 3 + (1 / 21 : ℝ) * syrDensity k 1 +
          (16 / 21 : ℝ) * syrDensity k 5) =
          (4 / 21 : ℝ) * (syrDensity (k + 1) 3 - syrDensity k 3) +
          (1 / 21 : ℝ) * (syrDensity (k + 1) 1 - syrDensity k 1) +
          (16 / 21 : ℝ) * (syrDensity (k + 1) 5 - syrDensity k 5) := by ring
      rw [hfac]
      have htri : |(4 / 21 : ℝ) * (syrDensity (k + 1) 3 - syrDensity k 3) +
          (1 / 21 : ℝ) * (syrDensity (k + 1) 1 - syrDensity k 1) +
          (16 / 21 : ℝ) * (syrDensity (k + 1) 5 - syrDensity k 5)| ≤
          |(4 / 21 : ℝ) * (syrDensity (k + 1) 3 - syrDensity k 3)| +
          |(1 / 21 : ℝ) * (syrDensity (k + 1) 1 - syrDensity k 1)| +
          |(16 / 21 : ℝ) * (syrDensity (k + 1) 5 - syrDensity k 5)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 21),
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 21), abs_of_pos (by norm_num : (0 : ℝ) < 16 / 21)] at htri
      linarith [abs_nonneg (syrDensity (k + 1) 3 - syrDensity k 3),
        abs_nonneg (syrDensity (k + 1) 1 - syrDensity k 1),
        abs_nonneg (syrDensity (k + 1) 5 - syrDensity k 5)]
    · simp only [hs0, ↓reduceIte]
      split_ifs
      · have hfac : rayWeight s * ((4 / 21 : ℝ) * syrDensity (k + 1) 3 + (1 / 21 : ℝ) * syrDensity (k + 1) 1 +
            (1 / 84 : ℝ) * syrDensity (k + 1) 5) -
            rayWeight s * ((4 / 21 : ℝ) * syrDensity k 3 + (1 / 21 : ℝ) * syrDensity k 1 +
            (1 / 84 : ℝ) * syrDensity k 5) =
            rayWeight s * ((4 / 21 : ℝ) * (syrDensity (k + 1) 3 - syrDensity k 3) +
              (1 / 21 : ℝ) * (syrDensity (k + 1) 1 - syrDensity k 1) +
              (1 / 84 : ℝ) * (syrDensity (k + 1) 5 - syrDensity k 5)) := by ring
        rw [hfac, abs_mul, abs_of_nonneg hrp]
        refine mul_le_mul_of_nonneg_left ?_ hrp
        have htri : |(4 / 21 : ℝ) * (syrDensity (k + 1) 3 - syrDensity k 3) +
            (1 / 21 : ℝ) * (syrDensity (k + 1) 1 - syrDensity k 1) +
            (1 / 84 : ℝ) * (syrDensity (k + 1) 5 - syrDensity k 5)| ≤
            |(4 / 21 : ℝ) * (syrDensity (k + 1) 3 - syrDensity k 3)| +
            |(1 / 21 : ℝ) * (syrDensity (k + 1) 1 - syrDensity k 1)| +
            |(1 / 84 : ℝ) * (syrDensity (k + 1) 5 - syrDensity k 5)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 21),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 21), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 84)] at htri
        linarith [abs_nonneg (syrDensity (k + 1) 3 - syrDensity k 3),
          abs_nonneg (syrDensity (k + 1) 1 - syrDensity k 1),
          abs_nonneg (syrDensity (k + 1) 5 - syrDensity k 5)]
      · have hfac : rayWeight s * ((2 / 21 : ℝ) * syrDensity (k + 1) 3 + (1 / 42 : ℝ) * syrDensity (k + 1) 1 +
            (8 / 21 : ℝ) * syrDensity (k + 1) 5) -
            rayWeight s * ((2 / 21 : ℝ) * syrDensity k 3 + (1 / 42 : ℝ) * syrDensity k 1 +
            (8 / 21 : ℝ) * syrDensity k 5) =
            rayWeight s * ((2 / 21 : ℝ) * (syrDensity (k + 1) 3 - syrDensity k 3) +
              (1 / 42 : ℝ) * (syrDensity (k + 1) 1 - syrDensity k 1) +
              (8 / 21 : ℝ) * (syrDensity (k + 1) 5 - syrDensity k 5)) := by ring
        rw [hfac, abs_mul, abs_of_nonneg hrp]
        refine mul_le_mul_of_nonneg_left ?_ hrp
        have htri : |(2 / 21 : ℝ) * (syrDensity (k + 1) 3 - syrDensity k 3) +
            (1 / 42 : ℝ) * (syrDensity (k + 1) 1 - syrDensity k 1) +
            (8 / 21 : ℝ) * (syrDensity (k + 1) 5 - syrDensity k 5)| ≤
            |(2 / 21 : ℝ) * (syrDensity (k + 1) 3 - syrDensity k 3)| +
            |(1 / 42 : ℝ) * (syrDensity (k + 1) 1 - syrDensity k 1)| +
            |(8 / 21 : ℝ) * (syrDensity (k + 1) 5 - syrDensity k 5)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 21),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 42), abs_of_pos (by norm_num : (0 : ℝ) < 8 / 21)] at htri
        linarith [abs_nonneg (syrDensity (k + 1) 3 - syrDensity k 3),
          abs_nonneg (syrDensity (k + 1) 1 - syrDensity k 1),
          abs_nonneg (syrDensity (k + 1) 5 - syrDensity k 5)]
  have hB_summ : Summable B := by
    let D : ℕ → ℝ := fun k =>
      |syrDensity (k + 1) 3 - syrDensity k 3| + |syrDensity (k + 1) 1 - syrDensity k 1| +
      |syrDensity (k + 1) 5 - syrDensity k 5|
    have hD_nn : ∀ k, 0 ≤ D k := fun k => add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    have hD_summ : Summable D := (h3.add h1).add h5
    have hprod_rwD : Summable (fun p : ℕ × ℕ => rayWeight p.1 * D p.2) :=
      rayWeight_summable.mul_of_nonneg hD_summ (fun s => (rayWeight_pos s).le) hD_nn
    exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => hB_le p.1 p.2) hprod_rwD
  -- Reindex `ℤ × ℕ` into `ℕ × ℕ` on `{q | q.1 < q.2}`
  have hprod_B : Summable (fun q : ℤ × ℕ => if q.1 < (q.2 : ℤ) then B (q.2, (q.2 - 1 - q.1).toNat) else 0) := by
    let ψ : {q : ℤ × ℕ // q.1 < (q.2 : ℤ)} → ℕ × ℕ := fun q => (q.1.2, (q.1.2 - 1 - q.1.1).toNat)
    have hψ : Function.Injective ψ := fun ⟨⟨t₁, s₁⟩, h₁⟩ ⟨⟨t₂, s₂⟩, h₂⟩ heq => by
      simp only [ψ, Prod.mk.injEq] at heq; ext <;> dsimp <;> omega
    have hcomp : Summable ((fun q : ℤ × ℕ => B (q.2, (q.2 - 1 - q.1).toNat)) ∘
        (Subtype.val : {q : ℤ × ℕ // q.1 < (q.2 : ℤ)} → ℤ × ℕ)) := hB_summ.comp_injective hψ
    exact (summable_subtype_iff_indicator (s := {q : ℤ × ℕ | q.1 < (q.2 : ℤ)}).1 hcomp).congr fun q => by
      by_cases h : q.1 < (q.2 : ℤ) <;> simp [Set.indicator, h]
  have hdom_branch : Summable (fun t : ℤ => ∑' s : ℕ, if t < (s : ℤ) then B (s, (s - 1 - t).toNat) else 0) :=
    ((summable_prod_of_nonneg (fun q => by split_ifs; exact abs_nonneg _; exact le_rfl)).1 hprod_B).2
  have hdom_ray : Summable (fun t : ℤ => if 0 ≤ t ∧ t.toNat % 2 = 1 then rayWeight t.toNat else 0) := by
    let ι : {t : ℤ // 0 ≤ t} → ℕ := fun t => t.1.toNat
    have hι : Function.Injective ι := fun ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ heq =>
      Subtype.ext (by
        have h1 : 0 ≤ t₁ := h₁
        have h2 : 0 ≤ t₂ := h₂
        have he : t₁.toNat = t₂.toNat := heq
        change t₁ = t₂; omega)
    have hcomp : Summable ((fun t : ℤ => rayWeight t.toNat) ∘
        (Subtype.val : {t : ℤ // 0 ≤ t} → ℤ)) := rayWeight_summable.comp_injective hι
    refine Summable.of_nonneg_of_le (fun t => by split_ifs; exact (rayWeight_pos _).le; exact le_rfl) (fun t => ?_)
      (summable_subtype_iff_indicator (s := {t : ℤ | 0 ≤ t}).1 hcomp)
    by_cases h0 : 0 ≤ t
    · simp only [Set.indicator, Set.mem_ofPred_eq, h0, true_and, ↓reduceIte]
      split_ifs; exact le_rfl; exact (rayWeight_pos _).le
    · simp [Set.indicator, h0]
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun t => ?_) (hdom_ray.add hdom_branch)
  rw [decSignedMass_eq t]
  have htri : |(if 0 ≤ t ∧ t.toNat % 2 = 1 then rayWeight t.toNat else 0) +
      ∑' s : ℕ, if t < (s : ℤ) then (branchMass s ((s - t).toNat) - branchMass s ((s - 1 - t).toNat)) else 0| ≤
      (if 0 ≤ t ∧ t.toNat % 2 = 1 then rayWeight t.toNat else 0) +
      |∑' s : ℕ, if t < (s : ℤ) then (branchMass s ((s - t).toNat) - branchMass s ((s - 1 - t).toNat)) else 0| := by
    have hrnn : 0 ≤ if 0 ≤ t ∧ t.toNat % 2 = 1 then rayWeight t.toNat else 0 := by
      split_ifs; exact (rayWeight_pos _).le; exact le_rfl
    linarith [abs_add_le (if 0 ≤ t ∧ t.toNat % 2 = 1 then rayWeight t.toNat else 0)
      (∑' s : ℕ, if t < (s : ℤ) then (branchMass s ((s - t).toNat) - branchMass s ((s - 1 - t).toNat)) else 0),
      abs_of_nonneg hrnn]
  have hts_abs : |∑' s : ℕ, if t < (s : ℤ) then (branchMass s ((s - t).toNat) - branchMass s ((s - 1 - t).toNat)) else 0| ≤
      ∑' s : ℕ, if t < (s : ℤ) then B (s, (s - 1 - t).toNat) else 0 := by
    have hsB_t : Summable (fun s : ℕ => if t < (s : ℤ) then B (s, (s - 1 - t).toNat) else 0) :=
      ((summable_prod_of_nonneg (fun q => by split_ifs; exact abs_nonneg _; exact le_rfl)).1 hprod_B).1 t
    have hnorm := norm_tsum_le_tsum_norm (f := fun s : ℕ =>
        if t < (s : ℤ) then (branchMass s ((s - t).toNat) - branchMass s ((s - 1 - t).toNat)) else 0)
      (hsB_t.congr fun s => by
        rw [Real.norm_eq_abs]; by_cases h : t < (s : ℤ)
        · simp only [h, ↓reduceIte, B, show (s - t).toNat = (s - 1 - t).toNat + 1 by omega]
        · simp [h])
    have hnorm' : |∑' s : ℕ, if t < (s : ℤ) then (branchMass s ((s - t).toNat) - branchMass s ((s - 1 - t).toNat)) else 0| ≤
        ∑' s : ℕ, |if t < (s : ℤ) then (branchMass s ((s - t).toNat) - branchMass s ((s - 1 - t).toNat)) else 0| := by
      simpa only [Real.norm_eq_abs] using hnorm
    refine hnorm'.trans (le_of_eq ?_)
    refine tsum_congr fun s => ?_
    by_cases h : t < (s : ℤ)
    · simp only [h, ↓reduceIte, B, show (s - t).toNat = (s - 1 - t).toNat + 1 by omega]
    · simp [h]
  linarith

private lemma decSliceMass_forward_summable_and_tendsto_zero :
    Summable (fun t : ℕ => decSliceMass (t : ℤ)) ∧
    Tendsto (fun t : ℕ => decSliceMass (t : ℤ)) atTop (nhds 0) := by
  rcases branchMass_le_mul_rayWeight with ⟨M, hM, hMb⟩
  have hle : ∀ t : ℕ, decSliceMass (t : ℤ) ≤ rayWeight t + M * ∑' k : ℕ, rayWeight (t + 1 + k) := fun t => by
    rw [decSliceMass_eq (t : ℤ)]
    simp only [Nat.cast_nonneg, Int.toNat_natCast, ↓reduceIte]
    have hshift : (∑' s : ℕ, if (t : ℤ) < (s : ℤ) then branchMass s ((s - 1 - (t : ℤ)).toNat) else 0) =
        ∑' k : ℕ, branchMass (t + 1 + k) k := by
      have hs_b : Summable (fun s : ℕ => if (t : ℤ) < (s : ℤ) then branchMass s ((s - 1 - (t : ℤ)).toNat) else 0) :=
        Summable.of_nonneg_of_le (fun s => by split_ifs; exact branchMass_nonneg _ _; exact le_rfl)
          (fun s => by split_ifs; exact hMb s _; exact mul_nonneg hM.le (rayWeight_pos s).le)
          (rayWeight_summable.mul_left M)
      have hsub := hs_b.sum_add_tsum_nat_add (t + 1)
      have hfin0 : ∑ s ∈ Finset.range (t + 1),
          (if (t : ℤ) < (s : ℤ) then branchMass s ((s - 1 - (t : ℤ)).toNat) else 0) = 0 :=
        Finset.sum_eq_zero fun s hs => by
          have hlt : s < t + 1 := Finset.mem_range.1 hs
          simp [show ¬ (t : ℤ) < (s : ℤ) by omega]
      rw [hfin0, zero_add] at hsub
      rw [← hsub]
      refine tsum_congr fun k => ?_
      simp only [show (t : ℤ) < ((k + (t + 1) : ℕ) : ℤ) by omega, ↓reduceIte]
      have h1 : k + (t + 1) = t + 1 + k := by omega
      have h2 : (((k + (t + 1) : ℕ) : ℤ) - 1 - (t : ℤ)).toNat = k := by omega
      rw [h2, h1]
    rw [hshift, ← tsum_mul_left]
    have hts : Summable (fun k : ℕ => M * rayWeight (t + 1 + k)) :=
      ((summable_nat_add_iff (t + 1)).2 rayWeight_summable).congr (fun k => by ring_nf) |>.mul_left M
    have hts_b : Summable (fun k : ℕ => branchMass (t + 1 + k) k) :=
      Summable.of_nonneg_of_le (fun k => branchMass_nonneg _ _) (fun k => hMb _ _) hts
    linarith [hts_b.tsum_le_tsum (fun k => hMb (t + 1 + k) k) hts]
  have htail_le : ∀ t : ℕ, (∑' k : ℕ, rayWeight (t + 1 + k)) ≤ 23 * (8 / 9 : ℝ) ^ (t / 2) := fun t => by
    have hbound : ∀ k : ℕ, rayWeight (t + 1 + k) ≤ (8 / 9 : ℝ) ^ (t / 2) * (9 / 8 : ℝ) * (Real.sqrt (8 / 9)) ^ k := by
      intro k
      have hrw : rayWeight (t + 1 + k) ≤ (8 / 9 : ℝ) ^ ((t + 1 + k) / 2) := by
        unfold rayWeight; split_ifs
        · linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 9) ((t + 1 + k) / 2)]
        · nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 9) ((t + 1 + k) / 2)]
      have hdiv : t / 2 + k / 2 ≤ (t + 1 + k) / 2 := by omega
      have hpow : (8 / 9 : ℝ) ^ ((t + 1 + k) / 2) ≤ (8 / 9 : ℝ) ^ (t / 2 + k / 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hdiv
      have hk : (8 / 9 : ℝ) ^ (k / 2) ≤ (9 / 8 : ℝ) * (Real.sqrt (8 / 9)) ^ k := by
        have hsq : Real.sqrt (8 / 9) ^ 2 = 8 / 9 := Real.sq_sqrt (by norm_num)
        rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
        · have : (2 * m) / 2 = m := by omega
          rw [this, pow_mul, hsq]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 9) m]
        · have : (2 * m + 1) / 2 = m := by omega
          rw [this, pow_succ, pow_mul, hsq]
          have hsg : (8 / 9 : ℝ) ≤ Real.sqrt (8 / 9) := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8 / 9)]; exact Real.sqrt_le_sqrt (by norm_num)
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 9) m]
      calc rayWeight (t + 1 + k) ≤ (8 / 9 : ℝ) ^ (t / 2 + k / 2) := hrw.trans hpow
        _ = (8 / 9 : ℝ) ^ (t / 2) * (8 / 9 : ℝ) ^ (k / 2) := pow_add _ _ _
        _ ≤ (8 / 9 : ℝ) ^ (t / 2) * ((9 / 8 : ℝ) * (Real.sqrt (8 / 9)) ^ k) :=
            mul_le_mul_of_nonneg_left hk (by positivity)
        _ = (8 / 9 : ℝ) ^ (t / 2) * (9 / 8 : ℝ) * (Real.sqrt (8 / 9)) ^ k := by ring
    have hlt1 : Real.sqrt (8 / 9) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hgeom := (hasSum_geometric_of_lt_one (Real.sqrt_nonneg _) hlt1).mul_left ((8 / 9 : ℝ) ^ (t / 2) * (9 / 8 : ℝ))
    have hts_rw : Summable (fun k : ℕ => rayWeight (t + 1 + k)) :=
      ((summable_nat_add_iff (t + 1)).2 rayWeight_summable).congr (fun k => by ring_nf)
    have hle1 := (hts_rw.tsum_le_tsum hbound hgeom.summable).trans_eq hgeom.tsum_eq
    have hinv : (1 - Real.sqrt (8 / 9))⁻¹ ≤ 20 := by
      have hsq : Real.sqrt (8 / 9) ≤ 19 / 20 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hpos : 0 < 1 - Real.sqrt (8 / 9) := by linarith
      rw [inv_le_iff_one_le_mul₀' hpos]; linarith
    have hge : (8 / 9 : ℝ) ^ (t / 2) * (9 / 8 : ℝ) * (1 - Real.sqrt (8 / 9))⁻¹ ≤
        (8 / 9 : ℝ) ^ (t / 2) * (9 / 8 : ℝ) * 20 :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    have hnn89 : (0 : ℝ) ≤ (8 / 9 : ℝ) ^ (t / 2) := by positivity
    linarith
  have h89_summ : Summable (fun t : ℕ => (8 / 9 : ℝ) ^ (t / 2)) := by
    have hdom : Summable (fun t : ℕ => (9 / 8 : ℝ) * (Real.sqrt (8 / 9)) ^ t) :=
      (summable_geometric_of_lt_one (Real.sqrt_nonneg _) (by rw [Real.sqrt_lt' (by norm_num)]; norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun t => ?_) hdom
    have hsq : Real.sqrt (8 / 9) ^ 2 = 8 / 9 := Real.sq_sqrt (by norm_num)
    rcases Nat.even_or_odd' t with ⟨m, rfl | rfl⟩
    · have : (2 * m) / 2 = m := by omega
      rw [this, pow_mul, hsq]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 9) m]
    · have : (2 * m + 1) / 2 = m := by omega
      rw [this, pow_succ, pow_mul, hsq]
      have hsg : (8 / 9 : ℝ) ≤ Real.sqrt (8 / 9) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8 / 9)]; exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 9) m]
  have hsumm : Summable (fun t : ℕ => decSliceMass (t : ℤ)) := by
    refine Summable.of_nonneg_of_le (fun t => by unfold decSliceMass; exact tsum_nonneg fun u => by split_ifs; exact (decWeight_pos u).le; exact le_rfl)
      (fun t => by
        have h1 := hle t
        have h2 := htail_le t
        nlinarith) (rayWeight_summable.add (h89_summ.mul_left (23 * M)))
  exact ⟨hsumm, hsumm.tendsto_atTop_zero⟩

private lemma decSliceMass_backward_limit :
    ∃ F : ℝ, 0 < F ∧ Tendsto (fun m : ℕ => decSliceMass (-(m : ℤ))) atTop (nhds F) := by
  let branchLim : ℕ → ℝ := fun s =>
    if s = 0 then (1 / 21 : ℝ) * syrLimit 1 + (16 / 21 : ℝ) * syrLimit 5
    else if s % 2 = 0 then rayWeight s * ((1 / 21 : ℝ) * syrLimit 1 + (1 / 84 : ℝ) * syrLimit 5)
    else rayWeight s * ((1 / 42 : ℝ) * syrLimit 1 + (8 / 21 : ℝ) * syrLimit 5)
  rcases syracuse_density_pointwise_limit_exists with ⟨hlim_all, hlim3, ⟨β, hβ_pos, hβ_lb⟩⟩
  have hlim1 := (hlim_all 1 (by decide)).1
  have hlim5 := (hlim_all 5 (by decide)).1
  have hlim3_0 : Tendsto (fun k : ℕ => syrDensity k 3) atTop (nhds 0) := by
    rw [← hlim3 3 (by decide) (by decide)]; exact (hlim_all 3 (by decide)).1
  rcases branchMass_le_mul_rayWeight with ⟨M, hM, hMb⟩
  have hdom : Summable (fun s : ℕ => M * rayWeight s) := rayWeight_summable.mul_left M
  have hshift_tend : Tendsto (fun m : ℕ => decSliceMass (-((m + 1 : ℕ) : ℤ))) atTop (nhds (∑' s : ℕ, branchLim s)) := by
    have hEq : (fun m : ℕ => decSliceMass (-((m + 1 : ℕ) : ℤ))) =
        fun m : ℕ => ∑' s : ℕ, branchMass s (s + m) := by
      funext m; rw [decSliceMass_eq]
      have hneg : ¬ (0 : ℤ) ≤ -((m + 1 : ℕ) : ℤ) := by omega
      simp only [hneg, ↓reduceIte, zero_add]
      refine tsum_congr fun s => ?_
      have hlt : -((m + 1 : ℕ) : ℤ) < (s : ℤ) := by omega
      simp only [hlt, ↓reduceIte]
      congr 1; omega
    rw [hEq]
    refine tendsto_tsum_of_dominated_convergence hdom (fun s => ?_) (Eventually.of_forall fun m s => ?_)
    · have hl1 : Tendsto (fun m : ℕ => syrDensity (s + m) 1) atTop (nhds (syrLimit 1)) := by
        simpa [Function.comp_def, Nat.add_comm] using hlim1.comp (tendsto_add_atTop_nat s)
      have hl3 : Tendsto (fun m : ℕ => syrDensity (s + m) 3) atTop (nhds 0) := by
        simpa [Function.comp_def, Nat.add_comm] using hlim3_0.comp (tendsto_add_atTop_nat s)
      have hl5 : Tendsto (fun m : ℕ => syrDensity (s + m) 5) atTop (nhds (syrLimit 5)) := by
        simpa [Function.comp_def, Nat.add_comm] using hlim5.comp (tendsto_add_atTop_nat s)
      dsimp [branchMass, branchLim]
      split_ifs
      · simpa using (((hl3.const_mul (4 / 21 : ℝ)).add (hl1.const_mul (1 / 21 : ℝ))).add (hl5.const_mul (16 / 21 : ℝ)))
      · simpa using (((hl3.const_mul (4 / 21 : ℝ)).add (hl1.const_mul (1 / 21 : ℝ))).add
          (hl5.const_mul (1 / 84 : ℝ))).const_mul (rayWeight s)
      · simpa using (((hl3.const_mul (2 / 21 : ℝ)).add (hl1.const_mul (1 / 42 : ℝ))).add
          (hl5.const_mul (8 / 21 : ℝ))).const_mul (rayWeight s)
    · rw [Real.norm_eq_abs, abs_of_nonneg (branchMass_nonneg s (s + m))]; exact hMb s (s + m)
  have hLim_summ : Summable branchLim := by
    refine Summable.of_nonneg_of_le (fun s => ?_) (fun s => ?_) hdom
    · dsimp [branchLim]; have := rayWeight_pos s; have := (hlim_all 1 (by decide)).2; have := (hlim_all 5 (by decide)).2
      split_ifs <;> positivity
    · exact le_of_tendsto (by
        have hl1 : Tendsto (fun m : ℕ => syrDensity (s + m) 1) atTop (nhds (syrLimit 1)) := by
          simpa [Function.comp_def, Nat.add_comm] using hlim1.comp (tendsto_add_atTop_nat s)
        have hl3 : Tendsto (fun m : ℕ => syrDensity (s + m) 3) atTop (nhds 0) := by
          simpa [Function.comp_def, Nat.add_comm] using hlim3_0.comp (tendsto_add_atTop_nat s)
        have hl5 : Tendsto (fun m : ℕ => syrDensity (s + m) 5) atTop (nhds (syrLimit 5)) := by
          simpa [Function.comp_def, Nat.add_comm] using hlim5.comp (tendsto_add_atTop_nat s)
        dsimp [branchMass, branchLim]
        split_ifs
        · simpa using (((hl3.const_mul (4 / 21 : ℝ)).add (hl1.const_mul (1 / 21 : ℝ))).add (hl5.const_mul (16 / 21 : ℝ)))
        · simpa using (((hl3.const_mul (4 / 21 : ℝ)).add (hl1.const_mul (1 / 21 : ℝ))).add
            (hl5.const_mul (1 / 84 : ℝ))).const_mul (rayWeight s)
        · simpa using (((hl3.const_mul (2 / 21 : ℝ)).add (hl1.const_mul (1 / 42 : ℝ))).add
            (hl5.const_mul (8 / 21 : ℝ))).const_mul (rayWeight s))
        (Eventually.of_forall fun m => hMb s (s + m))
  have hF_pos : 0 < ∑' s : ℕ, branchLim s := by
    have h0 : branchLim 0 ≤ ∑' s : ℕ, branchLim s :=
      hLim_summ.le_tsum 0 fun s _ => by
        dsimp [branchLim]; have := rayWeight_pos s; have := (hlim_all 1 (by decide)).2; have := (hlim_all 5 (by decide)).2
        split_ifs <;> positivity
    have h1 := hβ_lb 1 (by decide) (by decide)
    have h5 := (hlim_all 5 (by decide)).2
    have h0pos : 0 < branchLim 0 := by dsimp [branchLim]; linarith
    exact h0pos.trans_le h0
  exact ⟨∑' s : ℕ, branchLim s, hF_pos, (tendsto_add_atTop_iff_nat 1).1 hshift_tend⟩

private lemma syrDensity_two_ratio_bounds {y : ℕ} (hy : y % 2 = 1) :
    (2 / 7 : ℝ) * syrDensity 1 y ≤ syrDensity 2 y ∧ syrDensity 2 y ≤ (11 / 7 : ℝ) * syrDensity 1 y := by
  by_cases h3 : 3 ∣ y
  · rw [syrDensity_zero_of_dvd_three (by norm_num) h3, syrDensity_zero_of_dvd_three (by norm_num) h3]
    constructor <;> norm_num
  · -- Use `syrDensity_step_exp 1 hy` and period-6 grouping (`2^6 ≡ 1 mod 9`)
    have hstep := syrDensity_step_exp 1 hy
    let g : ℕ → ℝ := fun a => if (2 ^ (a + 1) * y) % 3 = 1 then syrDensity 1 ((2 ^ (a + 1) * y - 1) / 3) else 0
    have hg_per : ∀ m r : ℕ, g (6 * m + r) = g r := fun m r => by
      dsimp [g]
      have hpow : 2 ^ (6 * m + r + 1) % 9 = 2 ^ (r + 1) % 9 := by
        have h6 : 2 ^ (6 * m) % 9 = 1 := by
          rw [pow_mul, Nat.pow_mod]; norm_num
        rw [show 6 * m + r + 1 = 6 * m + (r + 1) by omega, pow_add, Nat.mul_mod, h6, one_mul, Nat.mod_mod]
      have h9 : (2 ^ (6 * m + r + 1) * y) % 9 = (2 ^ (r + 1) * y) % 9 := by
        rw [Nat.mul_mod, hpow, ← Nat.mul_mod]
      have h3m : (2 ^ (6 * m + r + 1) * y) % 3 = (2 ^ (r + 1) * y) % 3 := by
        have := congrArg (· % 3) h9
        simpa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] using this
      rw [h3m]
      split_ifs with h1
      · rw [syrDensity_one_eq, syrDensity_one_eq]
        have hpos1 : 1 ≤ 2 ^ (6 * m + r + 1) * y := Nat.mul_pos (by positivity) (by omega)
        have hpos2 : 1 ≤ 2 ^ (r + 1) * y := Nat.mul_pos (by positivity) (by omega)
        have hdiv : ((2 ^ (6 * m + r + 1) * y - 1) / 3) % 3 = ((2 ^ (r + 1) * y - 1) / 3) % 3 := by omega
        rw [hdiv]
      · rfl
    have hsum6 : syrDensity 2 y = (64 / 63 : ℝ) * ∑ r ∈ Finset.range 6, (3 / (2 : ℝ) ^ (r + 1)) * g r := by
      have hshift : HasSum (fun a : ℕ => (3 / (2 : ℝ) ^ (a + 1)) * g a) (syrDensity 2 y) := by
        have h0 := (hasSum_nat_add_iff' 1).2 hstep
        simp only [Finset.sum_range_one, show ¬ (1 ≤ 0 ∧ (2 ^ 0 * y) % 3 = 1) by omega, ↓reduceIte, sub_zero] at h0
        refine h0.congr_fun fun a => ?_
        dsimp [g]; simp only [show 1 ≤ a + 1 by omega, true_and]; split_ifs <;> ring
      have hfin : ∀ r : Fin 6, HasSum (fun m : ℕ => (3 / (2 : ℝ) ^ (6 * m + r.1 + 1)) * g (6 * m + r.1))
          ((64 / 63 : ℝ) * ((3 / (2 : ℝ) ^ (r.1 + 1)) * g r.1)) := fun r => by
        have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 64) (by norm_num : (1 / 64 : ℝ) < 1)).mul_left
          ((3 / (2 : ℝ) ^ (r.1 + 1)) * g r.1)
        have hv : ((3 / (2 : ℝ) ^ (r.1 + 1)) * g r.1) * (1 - 1 / 64 : ℝ)⁻¹ =
            (64 / 63 : ℝ) * ((3 / (2 : ℝ) ^ (r.1 + 1)) * g r.1) := by ring
        rw [hv] at hg
        refine hg.congr_fun fun m => ?_
        rw [hg_per m r.1, show 6 * m + r.1 + 1 = 6 * m + (r.1 + 1) by omega, pow_add, pow_mul]
        have h64 : (2 : ℝ) ^ 6 = 64 := by norm_num
        rw [h64, one_div, inv_pow]; ring
      let e : Fin 6 × ℕ ≃ ℕ :=
        { toFun := fun p => 6 * p.2 + p.1.1
          invFun := fun n => (⟨n % 6, Nat.mod_lt n (by norm_num)⟩, n / 6)
          left_inv := fun ⟨⟨r, hr⟩, m⟩ => by ext <;> dsimp <;> omega
          right_inv := fun n => by dsimp; omega }
      have hprod_sum : HasSum (fun p : Fin 6 × ℕ => (3 / (2 : ℝ) ^ (e p + 1)) * g (e p))
          (∑ r : Fin 6, (64 / 63 : ℝ) * ((3 / (2 : ℝ) ^ (r.1 + 1)) * g r.1)) := by
        have hnn : ∀ p : Fin 6 × ℕ, 0 ≤ (3 / (2 : ℝ) ^ (e p + 1)) * g (e p) := fun p => by
          dsimp [g]; split_ifs
          · exact mul_nonneg (by positivity) (syrDensity_nonneg _ _)
          · simp
        have hsumm : Summable (fun p : Fin 6 × ℕ => (3 / (2 : ℝ) ^ (e p + 1)) * g (e p)) :=
          (summable_prod_of_nonneg hnn).2 ⟨fun r => (hfin r).summable, (hasSum_fintype _).summable⟩
        have hs := hsumm.hasSum
        have hts : ∑' p : Fin 6 × ℕ, (3 / (2 : ℝ) ^ (e p + 1)) * g (e p) =
            ∑ r : Fin 6, (64 / 63 : ℝ) * ((3 / (2 : ℝ) ^ (r.1 + 1)) * g r.1) := by
          rw [hsumm.tsum_prod' (fun r => (hfin r).summable), tsum_fintype]
          exact Finset.sum_congr rfl fun r _ => (hfin r).tsum_eq
        rwa [hts] at hs
      have huniq := HasSum.unique ((e.hasSum_iff).2 hshift) hprod_sum
      rw [huniq, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun r => (3 / (2 : ℝ) ^ (r + 1)) * g r) 6]
    rw [hsum6, syrDensity_one_eq y]
    -- Compute `g r` for `r = 0..5` depending only on `y % 9`
    have hlt9 : y % 9 < 9 := Nat.mod_lt y (by norm_num)
    have hgr : ∀ r : ℕ, g r = if (2 ^ (r + 1) * (y % 9)) % 3 = 1 then
        (if ((2 ^ (r + 1) * (y % 9) - 1) / 3) % 3 = 0 then 0
         else if ((2 ^ (r + 1) * (y % 9) - 1) / 3) % 3 = 1 then 1 else 2) else 0 := fun r => by
      dsimp [g]
      have h9 : (2 ^ (r + 1) * y) % 9 = (2 ^ (r + 1) * (y % 9)) % 9 := by
        rw [Nat.mul_mod, Nat.mul_mod (2 ^ (r + 1)) (y % 9), Nat.mod_mod y 9]
      have h3m : (2 ^ (r + 1) * y) % 3 = (2 ^ (r + 1) * (y % 9)) % 3 := by
        have h1 := congrArg (· % 3) h9
        rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9), Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] at h1
      rw [h3m]
      by_cases h1 : (2 ^ (r + 1) * (y % 9)) % 3 = 1
      · simp only [h1, ↓reduceIte]
        rw [syrDensity_one_eq]
        have hy9 : 1 ≤ y % 9 := by
          by_contra h0; exact h3 (Nat.dvd_of_mod_eq_zero (by omega))
        have hpos1 : 1 ≤ 2 ^ (r + 1) * y := Nat.mul_pos (by positivity) (by omega)
        have hpos2 : 1 ≤ 2 ^ (r + 1) * (y % 9) := Nat.mul_pos (by positivity) hy9
        have hdiv : ((2 ^ (r + 1) * y - 1) / 3) % 3 = ((2 ^ (r + 1) * (y % 9) - 1) / 3) % 3 := by omega
        rw [hdiv]
      · simp only [h1, ↓reduceIte]
    have hy3 : y % 3 = (y % 9) % 3 := (Nat.mod_mod_of_dvd y (by decide : 3 ∣ 9)).symm
    rw [hy3]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hgr]
    interval_cases h : y % 9
    · exfalso; exact h3 (Nat.dvd_of_mod_eq_zero (by omega))
    · norm_num
    · norm_num
    · exfalso; exact h3 (Nat.dvd_of_mod_eq_zero (by omega))
    · norm_num
    · norm_num
    · exfalso; exact h3 (Nat.dvd_of_mod_eq_zero (by omega))
    · norm_num
    · norm_num

private lemma syrDensity_step_ratio_bounds (k : ℕ) {y : ℕ} (hy : y % 2 = 1) :
    (2 / 7 : ℝ) * syrDensity (k + 1) y ≤ syrDensity (k + 2) y ∧
    syrDensity (k + 2) y ≤ (11 / 7 : ℝ) * syrDensity (k + 1) y := by
  induction k generalizing y with
  | zero => exact syrDensity_two_ratio_bounds hy
  | succ k ih =>
    have h1 := syrDensity_step (k + 1) hy
    have h2 := syrDensity_step (k + 2) hy
    constructor
    · refine hasSum_le (fun x => ?_) (h1.mul_left (2 / 7 : ℝ)) h2
      by_cases hx : x % 2 = 1 ∧ syr x = y
      · simp only [hx, and_self, ↓reduceIte]
        have := (ih hx.1).1
        have hpos : (0 : ℝ) ≤ 3 / (2 : ℝ) ^ syrVal x := by positivity
        nlinarith
      · simp [hx]
    · refine hasSum_le (fun x => ?_) h2 (h1.mul_left (11 / 7 : ℝ))
      by_cases hx : x % 2 = 1 ∧ syr x = y
      · simp only [hx, and_self, ↓reduceIte]
        have := (ih hx.1).2
        have hpos : (0 : ℝ) ≤ 3 / (2 : ℝ) ^ syrVal x := by positivity
        nlinarith
      · simp [hx]

private lemma branchMass_step_ratio_bounds (s k : ℕ) :
    (2 / 7 : ℝ) * branchMass s k ≤ branchMass s (k + 1) ∧
    branchMass s (k + 1) ≤ (11 / 7 : ℝ) * branchMass s k := by
  cases k with
  | zero =>
    have h3 : syrDensity 1 3 = 0 := syrDensity_zero_of_dvd_three (by norm_num) (by decide)
    have h1 : syrDensity 1 1 = 1 := by rw [syrDensity_one_eq]; norm_num
    have h5 : syrDensity 1 5 = 2 := by rw [syrDensity_one_eq]; norm_num
    unfold branchMass
    simp only [syrDensity_zero, h3, h1, h5]
    have hrp := (rayWeight_pos s).le
    split_ifs <;> constructor <;> nlinarith
  | succ m =>
    have h1 := syrDensity_step_ratio_bounds m (show 1 % 2 = 1 by decide)
    have h3 := syrDensity_step_ratio_bounds m (show 3 % 2 = 1 by decide)
    have h5 := syrDensity_step_ratio_bounds m (show 5 % 2 = 1 by decide)
    unfold branchMass
    have hrp := (rayWeight_pos s).le
    split_ifs <;> constructor <;> nlinarith

private lemma decSliceMass_pos (t : ℤ) : 0 < decSliceMass t := by
  rw [decSliceMass_eq t]
  have hs_summ : Summable (fun s : ℕ => if t < (s : ℤ) then branchMass s ((s - 1 - t).toNat) else 0) := by
    rcases branchMass_le_mul_rayWeight with ⟨M, hM, hMb⟩
    exact Summable.of_nonneg_of_le (fun s => by split_ifs; exact branchMass_nonneg _ _; exact le_rfl)
      (fun s => by split_ifs; exact hMb s _; exact mul_nonneg hM.le (rayWeight_pos s).le)
      (rayWeight_summable.mul_left M)
  by_cases h0 : 0 ≤ t
  · simp only [h0, ↓reduceIte]
    have hts : 0 ≤ ∑' s : ℕ, if t < (s : ℤ) then branchMass s ((s - 1 - t).toNat) else 0 :=
      tsum_nonneg fun s => by split_ifs; exact branchMass_nonneg _ _; exact le_rfl
    linarith [rayWeight_pos t.toNat]
  · simp only [h0, ↓reduceIte, zero_add]
    have h0le := hs_summ.le_tsum 0 fun s _ => by split_ifs; exact branchMass_nonneg _ _; exact le_rfl
    have hlt0 : t < ((0 : ℕ) : ℤ) := by omega
    simp only [hlt0, ↓reduceIte] at h0le
    set k0 : ℕ := (((0 : ℕ) : ℤ) - 1 - t).toNat
    have h1pos : 0 < syrDensity k0 1 := by
      cases hk : k0 with
      | zero => rw [syrDensity_zero]; norm_num
      | succ m =>
        rcases syracuse_density_uniform_unit_floor with ⟨β, hβ, hβ_lb⟩
        have := hβ_lb (m + 1) (by omega) ((1 : ℕ) : ZMod (3 ^ (m + 1))) (by
          have h1lt : 1 < 3 ^ (m + 1) := by have : 3 ^ 1 ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega); omega
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1lt]; decide)
        exact hβ.trans_le this
    have hbm0 : 0 < branchMass 0 k0 := by
      unfold branchMass; simp only [↓reduceIte]
      have h3nn := syrDensity_nonneg k0 3
      have h5nn := syrDensity_nonneg k0 5
      linarith
    exact hbm0.trans_le h0le

private lemma decSliceMass_ratio_bounds (t : ℤ) :
    2 / 7 ≤ decSliceMass (t - 1) / decSliceMass t ∧
    decSliceMass (t - 1) / decSliceMass t ≤ 11 / 7 := by
  have hpos := decSliceMass_pos t
  rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
  rw [decSliceMass_eq (t - 1), decSliceMass_eq t]
  have hs_summ : ∀ u : ℤ, Summable (fun s : ℕ => if u < (s : ℤ) then branchMass s ((s - 1 - u).toNat) else 0) := by
    intro u; rcases branchMass_le_mul_rayWeight with ⟨M, hM, hMb⟩
    exact Summable.of_nonneg_of_le (fun s => by split_ifs; exact branchMass_nonneg _ _; exact le_rfl)
      (fun s => by split_ifs; exact hMb s _; exact mul_nonneg hM.le (rayWeight_pos s).le)
      (rayWeight_summable.mul_left M)
  have hts_tail : ∀ N : ℤ, t ≤ N →
      (2 / 7 : ℝ) * (∑' s : ℕ, if N < (s : ℤ) then branchMass s ((s - 1 - t).toNat) else 0) ≤
        (∑' s : ℕ, if N < (s : ℤ) then branchMass s ((s - 1 - (t - 1)).toNat) else 0) ∧
      (∑' s : ℕ, if N < (s : ℤ) then branchMass s ((s - 1 - (t - 1)).toNat) else 0) ≤
        (11 / 7 : ℝ) * (∑' s : ℕ, if N < (s : ℤ) then branchMass s ((s - 1 - t).toNat) else 0) := by
    intro N hN
    have hs1 : Summable (fun s : ℕ => if N < (s : ℤ) then branchMass s ((s - 1 - t).toNat) else 0) :=
      Summable.of_nonneg_of_le (fun s => by split_ifs; exact branchMass_nonneg _ _; exact le_rfl)
        (fun s => by split_ifs with h1 h2; exact le_rfl; omega; exact branchMass_nonneg _ _; exact le_rfl) (hs_summ t)
    have hs2 : Summable (fun s : ℕ => if N < (s : ℤ) then branchMass s ((s - 1 - (t - 1)).toNat) else 0) :=
      Summable.of_nonneg_of_le (fun s => by split_ifs; exact branchMass_nonneg _ _; exact le_rfl)
        (fun s => by split_ifs with h1 h2; exact le_rfl; omega; exact branchMass_nonneg _ _; exact le_rfl) (hs_summ (t - 1))
    constructor
    · rw [← tsum_mul_left]
      exact (hs1.mul_left _).tsum_le_tsum (fun s => by
        by_cases h : N < (s : ℤ)
        · simp only [h, ↓reduceIte, show (s - 1 - (t - 1)).toNat = (s - 1 - t).toNat + 1 by omega]
          exact (branchMass_step_ratio_bounds s _).1
        · simp [h]) hs2
    · rw [← tsum_mul_left]
      exact hs2.tsum_le_tsum (fun s => by
        by_cases h : N < (s : ℤ)
        · simp only [h, ↓reduceIte, show (s - 1 - (t - 1)).toNat = (s - 1 - t).toNat + 1 by omega]
          exact (branchMass_step_ratio_bounds s _).2
        · simp [h]) (hs1.mul_left _)
  -- Helper to peel off `s = a` from `if u < s`
  have hpeel : ∀ (u : ℤ) (a : ℕ), u = (a : ℤ) → ∀ kfn : ℕ → ℝ,
      Summable (fun s : ℕ => if (a : ℤ) - 1 < (s : ℤ) then kfn s else 0) →
      (∑' s : ℕ, if (a : ℤ) - 1 < (s : ℤ) then kfn s else 0) =
      kfn a + ∑' s : ℕ, if (a : ℤ) < (s : ℤ) then kfn s else 0 := by
    intro _ a _ kfn hs
    have hsplit : (fun s : ℕ => if (a : ℤ) - 1 < (s : ℤ) then kfn s else 0) =
        fun s : ℕ => (if s = a then kfn a else 0) + (if (a : ℤ) < (s : ℤ) then kfn s else 0) := by
      funext s
      by_cases hsa : s = a
      · subst hsa; simp
      · by_cases hlt : (a : ℤ) < (s : ℤ)
        · simp [hsa, hlt, show (a : ℤ) - 1 < (s : ℤ) by omega]
        · simp [hsa, hlt, show ¬ (a : ℤ) - 1 < (s : ℤ) by omega]
    have htail_s : Summable (fun s : ℕ => if (a : ℤ) < (s : ℤ) then kfn s else 0) := by
      have hsub := hs.sub (hasSum_ite_eq a (kfn a)).summable
      refine hsub.congr fun s => ?_
      rw [congrFun hsplit s]; ring
    rw [hsplit, (hasSum_ite_eq a (kfn a)).summable.tsum_add htail_s, (hasSum_ite_eq a (kfn a)).tsum_eq]
  by_cases h0 : 0 ≤ t
  · have ht_eq : t = (t.toNat : ℤ) := by omega
    by_cases ht0 : t = 0
    · subst ht0
      simp only [show ¬ (0 : ℤ) ≤ 0 - 1 by decide, show (0 : ℤ) ≤ 0 by decide, ↓reduceIte, zero_add]
      have hp := hpeel 0 0 rfl (fun s => branchMass s (((s : ℤ) - 1 - (0 - 1)).toNat)) (by simpa using hs_summ (0 - 1))
      rw [show ((0 : ℕ) : ℤ) = 0 from rfl] at hp
      rw [hp]
      have h00 : branchMass 0 (((0 : ℤ) - 1 - (0 - 1)).toNat) = rayWeight 0 := by
        simp [branchMass_zero_eval]
      have htail := hts_tail 0 le_rfl
      have hr0 := rayWeight_pos 0
      have h0nat : Int.toNat 0 = 0 := rfl
      rw [h00, h0nat]; constructor <;> linarith [htail.1, htail.2]
    · set s₀ := t.toNat
      have hs₀_pos : 1 ≤ s₀ := by omega
      have h0' : 0 ≤ t - 1 := by omega
      simp only [h0, h0', ↓reduceIte]
      have hp_prev := hpeel t s₀ ht_eq (fun s => branchMass s (((s : ℤ) - 1 - (t - 1)).toNat))
        (by rw [← ht_eq]; exact hs_summ (t - 1))
      rw [← ht_eq] at hp_prev
      rw [hp_prev]
      have hb0 : branchMass s₀ ((t - 1 - (t - 1)).toNat) = branchMass s₀ 0 := by
        congr 1; omega
      rw [hb0, branchMass_zero_eval]
      by_cases hev : s₀ % 2 = 0
      · have hodd : (t - 1).toNat % 2 = 1 := by omega
        have hstep := rayWeight_step_odd hodd
        have hsucc : (t - 1).toNat + 1 = s₀ := by omega
        rw [hsucc] at hstep
        have hne0 : s₀ ≠ 0 := by omega
        simp only [hne0, hev, ↓reduceIte]
        have htail := hts_tail t le_rfl
        have hrp := rayWeight_pos s₀
        constructor <;> linarith [htail.1, htail.2]
      · -- Odd `s₀ ≥ 1`: peel off `s = s₀ + 1` as well so the grouped `(s₀, s₀+1)` ratio is exact `11/7`!
        have hev_prev : (t - 1).toNat % 2 = 0 := by omega
        have hstep_prev := rayWeight_step_even hev_prev
        have hsucc_prev : (t - 1).toNat + 1 = s₀ := by omega
        rw [hsucc_prev] at hstep_prev
        have hodd_s₀ : s₀ % 2 = 1 := by omega
        have hstep_next := rayWeight_step_odd hodd_s₀
        have hp_prev2 := hpeel (t + 1) (s₀ + 1) (by omega)
          (fun s => branchMass s ((s - 1 - (t - 1)).toNat))
          (by
            have h1 : ((s₀ + 1 : ℕ) : ℤ) - 1 = t := by omega
            rw [h1]
            exact Summable.of_nonneg_of_le (fun s => by split_ifs; exact branchMass_nonneg _ _; exact le_rfl)
              (fun s => by split_ifs with h1 h2; exact le_rfl; omega; exact branchMass_nonneg _ _; exact le_rfl)
              (hs_summ (t - 1)))
        have hp_cur2 := hpeel (t + 1) (s₀ + 1) (by omega)
          (fun s => branchMass s ((s - 1 - t).toNat))
          (by
            have h1 : ((s₀ + 1 : ℕ) : ℤ) - 1 = t := by omega
            rw [h1]; exact hs_summ t)
        have h1 : ((s₀ + 1 : ℕ) : ℤ) - 1 = t := by omega
        rw [h1] at hp_prev2 hp_cur2
        rw [hp_prev2, hp_cur2]
        have hb1_prev : branchMass (s₀ + 1) ((t - (t - 1)).toNat) =
            (1 / 14 : ℝ) * rayWeight (s₀ + 1) := by
          have hk : (t - (t - 1)).toNat = 1 := by omega
          rw [hk]; unfold branchMass
          have h3 : syrDensity 1 3 = 0 := syrDensity_zero_of_dvd_three (by norm_num) (by decide)
          have h1d : syrDensity 1 1 = 1 := by rw [syrDensity_one_eq]; norm_num
          have h5 : syrDensity 1 5 = 2 := by rw [syrDensity_one_eq]; norm_num
          simp only [Nat.succ_ne_zero, show (s₀ + 1) % 2 = 0 by omega, ↓reduceIte, h3, h1d, h5]; ring
        have hb0_cur : branchMass (s₀ + 1) ((t - t).toNat) =
            (1 / 4 : ℝ) * rayWeight (s₀ + 1) := by
          have hk : (t - t).toNat = 0 := by omega
          rw [hk, branchMass_zero_eval]
          simp [show (s₀ + 1) % 2 = 0 by omega]
        rw [hb1_prev, hb0_cur]
        have hne0 : s₀ ≠ 0 := by omega
        simp only [hne0, hev, ↓reduceIte]
        have htail := hts_tail ((s₀ + 1 : ℕ) : ℤ) (by omega)
        have hrp := rayWeight_pos s₀
        constructor <;> linarith [htail.1, htail.2]
  · -- Negative `t < 0`: both ray indicators are `0`, and `t - 1 < s ↔ t < s` on `s : ℕ`
    have h0' : ¬ 0 ≤ t - 1 := by omega
    simp only [h0, h0', ↓reduceIte, zero_add]
    have hcongr : (fun s : ℕ => if t - 1 < (s : ℤ) then branchMass s ((s - 1 - (t - 1)).toNat) else 0) =
        fun s : ℕ => if t < (s : ℤ) then branchMass s ((s - 1 - (t - 1)).toNat) else 0 := by
      funext s; simp only [show t - 1 < (s : ℤ) by omega, show t < (s : ℤ) by omega, ↓reduceIte]
    rw [hcongr]
    exact hts_tail t le_rfl

/-- Geometric sibling sequence `syrSib x 0 = x`, `syrSib x (r + 1) = 4 * syrSib x r + 1`:
all siblings share the same `syr` image with `syrVal (syrSib x r) = syrVal x + 2 * r`. -/
private def syrSib (x : ℕ) : ℕ → ℕ
  | 0 => x
  | r + 1 => 4 * syrSib x r + 1

private lemma syrSib_strictMono (x : ℕ) : StrictMono (syrSib x) :=
  strictMono_nat_of_lt_succ fun r => by dsimp [syrSib]; omega

private lemma syrSib_props {x : ℕ} (hx : x % 2 = 1) (r : ℕ) :
    syrSib x r % 2 = 1 ∧ syr (syrSib x r) = syr x ∧ syrVal (syrSib x r) = syrVal x + 2 * r := by
  induction r with
  | zero => simp [syrSib, hx]
  | succ r ih =>
    rcases ih with ⟨ho, hs, hv⟩
    have ho' : syrSib x (r + 1) % 2 = 1 := by dsimp [syrSib]; omega
    have heq : 2 ^ (syrVal x + 2 * (r + 1)) * syr x = 3 * syrSib x (r + 1) + 1 := by
      have hspec := (twoVal_spec_37b (Nat.succ_pos (3 * syrSib x r))).1
      change 2 ^ syrVal (syrSib x r) * syr (syrSib x r) = 3 * syrSib x r + 1 at hspec
      rw [hs, hv] at hspec
      have h4 : 3 * syrSib x (r + 1) + 1 = 4 * (3 * syrSib x r + 1) := by dsimp [syrSib]; ring
      rw [h4, ← hspec]
      have : 2 ^ (syrVal x + 2 * (r + 1)) = 4 * 2 ^ (syrVal x + 2 * r) := by
        rw [show syrVal x + 2 * (r + 1) = (syrVal x + 2 * r) + 2 by omega, pow_add]; ring
      rw [this]; ring
    have hres := syr_and_val_of_eq (twoVal_spec_37b (Nat.succ_pos (3 * x))).2 heq
    exact ⟨ho', hres.1, hres.2⟩

private lemma decSliceProb_le_three_fourths (t : ℤ) (u : DecoupledNode)
    (hu : decValid u) (hp : decPhase u = t) :
    decSliceProb t u ≤ 3 / 4 := by
  unfold decSliceProb
  rw [div_le_iff₀ (decSliceMass_pos t)]
  cases u with
  | ray s =>
    have ht : t = (s : ℤ) := hp.symm
    subst ht
    rw [decSliceMass_eq (s : ℤ)]
    simp only [Nat.cast_nonneg, Int.toNat_natCast, ↓reduceIte, decWeight]
    have hs_summ : Summable (fun s' : ℕ => if (s : ℤ) < (s' : ℤ) then branchMass s' ((s' - 1 - (s : ℤ)).toNat) else 0) := by
      rcases branchMass_le_mul_rayWeight with ⟨M, hM, hMb⟩
      exact Summable.of_nonneg_of_le (fun s' => by split_ifs; exact branchMass_nonneg _ _; exact le_rfl)
        (fun s' => by split_ifs; exact hMb s' _; exact mul_nonneg hM.le (rayWeight_pos s').le)
        (rayWeight_summable.mul_left M)
    have hge := hs_summ.le_tsum (s + 1) fun s' _ => by split_ifs; exact branchMass_nonneg _ _; exact le_rfl
    simp only [show (s : ℤ) < ((s + 1 : ℕ) : ℤ) by omega,
      show (((s + 1 : ℕ) : ℤ) - 1 - (s : ℤ)).toNat = 0 by omega, ↓reduceIte, branchMass_zero_eval,
      Nat.succ_ne_zero] at hge
    by_cases hev : s % 2 = 0
    · have hodd : (s + 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceIte] at hge
      rw [rayWeight_step_even hev] at hge
      linarith
    · have hodd : s % 2 = 1 := by omega
      have hev1 : (s + 1) % 2 = 0 := by omega
      simp only [hev1, ↓reduceIte] at hge
      rw [rayWeight_step_odd hodd] at hge
      linarith
  | branch s j k x =>
    rcases hu with ⟨hsj, hxo, hodd⟩
    have hts : t < (s : ℤ) := by dsimp [decPhase] at hp; omega
    have hk_eq : k = (s - 1 - t).toNat := by dsimp [decPhase] at hp; omega
    have hbm_le : branchMass s k ≤ decSliceMass t := by
      rw [decSliceMass_eq t]
      have hs_summ : Summable (fun s' : ℕ => if t < (s' : ℤ) then branchMass s' ((s' - 1 - t).toNat) else 0) := by
        rcases branchMass_le_mul_rayWeight with ⟨M, hM, hMb⟩
        exact Summable.of_nonneg_of_le (fun s' => by split_ifs; exact branchMass_nonneg _ _; exact le_rfl)
          (fun s' => by split_ifs; exact hMb s' _; exact mul_nonneg hM.le (rayWeight_pos s').le)
          (rayWeight_summable.mul_left M)
      have hge := hs_summ.le_tsum s fun s' _ => by split_ifs; exact branchMass_nonneg _ _; exact le_rfl
      simp only [hts, ← hk_eq, ↓reduceIte] at hge
      have hrnn : 0 ≤ if 0 ≤ t then rayWeight t.toNat else 0 := by
        split_ifs; exact (rayWeight_pos _).le; exact le_rfl
      linarith
    cases k with
    | zero =>
      -- `decWeight (branch s j 0 x) = branchRootWeight s j ≤ (3 / 4) * branchMass s 0`
      have hdw : decWeight (.branch s j 0 x) = branchRootWeight s j := by simp [decWeight]
      rw [hdw]
      have hle_bm : branchRootWeight s j ≤ (3 / 4 : ℝ) * branchMass s 0 := by
        rw [branchMass_zero_eval s]; unfold branchRootWeight
        have hrp := (rayWeight_pos s).le
        by_cases hs0 : s = 0
        · subst hs0; simp only [↓reduceIte, show 0 % 2 = 0 by decide]
          have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (j + 1) := by
            have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
            simpa using this
          have hdiv : 3 / (4 : ℝ) ^ (j + 1) ≤ 3 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4
          nlinarith
        · have hj1 : 1 ≤ j := hsj.resolve_left hs0
          simp only [hs0, ↓reduceIte]
          by_cases hse : s % 2 = 0
          · simp only [hse, ↓reduceIte]
            have h4 : (16 : ℝ) ≤ (4 : ℝ) ^ (j + 1) := by
              have : (4 : ℝ) ^ 2 ≤ (4 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
              norm_num at this; exact this
            have hdiv : 3 / (4 : ℝ) ^ (j + 1) ≤ 3 / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4
            nlinarith
          · simp only [hse, ↓reduceIte]
            have h4 : (8 : ℝ) ≤ 2 * (4 : ℝ) ^ j := by
              have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj1
              linarith
            have hdiv : 3 / (2 * (4 : ℝ) ^ j) ≤ 3 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4
            nlinarith
      linarith
    | succ m =>
      -- Every sibling `syrSib x r` (`r ≥ 0`) lands on `decSeed s j` at depth `m + 1` with weight `4^(-r) * w(x)`
      set w0 : ℝ := (3 : ℝ) ^ (m + 1) / (2 : ℝ) ^ (∑ i ∈ Finset.range (m + 1), syrVal (syrOdd x i))
      have hw0_pos : 0 < w0 := by positivity
      have hgeom := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left w0
      have h43 : w0 * (1 - 1 / 4 : ℝ)⁻¹ = (4 / 3 : ℝ) * w0 := by ring
      rw [h43] at hgeom
      have hsum_pre := syrDensity_hasSum_preimages (m + 1) (decSeed_odd s j)
      have hsib_term : ∀ r : ℕ,
          (if syrSib x r % 2 = 1 ∧ syrOdd (syrSib x r) (m + 1) = decSeed s j then
            (3 : ℝ) ^ (m + 1) / (2 : ℝ) ^ (∑ i ∈ Finset.range (m + 1), syrVal (syrOdd (syrSib x r) i))
          else 0) = w0 * (1 / 4 : ℝ) ^ r := fun r => by
        rcases syrSib_props hxo r with ⟨hro, hrs, hrv⟩
        have hstep_all : ∀ i : ℕ, syrOdd (syrSib x r) (i + 1) = syrOdd x (i + 1) := fun i => by
          show syrOdd (syr (syrSib x r)) i = syrOdd (syr x) i
          rw [hrs]
        have hhit : syrOdd (syrSib x r) (m + 1) = decSeed s j := by rw [hstep_all m, hodd]
        have hsum_eq : ∑ i ∈ Finset.range (m + 1), syrVal (syrOdd (syrSib x r) i) =
            (∑ i ∈ Finset.range (m + 1), syrVal (syrOdd x i)) + 2 * r := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          have htail : ∑ i ∈ Finset.range m, syrVal (syrOdd (syrSib x r) (i + 1)) =
              ∑ i ∈ Finset.range m, syrVal (syrOdd x (i + 1)) :=
            Finset.sum_congr rfl fun i _ => by rw [hstep_all i]
          rw [htail]; change _ + syrVal (syrSib x r) = _ + syrVal x + 2 * r; rw [hrv]; ring
        simp only [hro, hhit, and_self, ↓reduceIte, hsum_eq, pow_add, pow_mul]
        dsimp [w0]; have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
        rw [h4, one_div, inv_pow]; ring
      have h43_le : (4 / 3 : ℝ) * w0 ≤ syrDensity (m + 1) (decSeed s j) := by
        have hpart : ∀ N : ℕ, ∑ r ∈ Finset.range N, w0 * (1 / 4 : ℝ) ^ r ≤ syrDensity (m + 1) (decSeed s j) := fun N => by
          have heq_img : ∑ r ∈ Finset.range N, w0 * (1 / 4 : ℝ) ^ r =
              ∑ y ∈ (Finset.range N).image (syrSib x),
                (if y % 2 = 1 ∧ syrOdd y (m + 1) = decSeed s j then
                  (3 : ℝ) ^ (m + 1) / (2 : ℝ) ^ (∑ i ∈ Finset.range (m + 1), syrVal (syrOdd y i))
                else 0) := by
            rw [Finset.sum_image (syrSib_strictMono x).injective.injOn]
            exact Finset.sum_congr rfl fun r _ => (hsib_term r).symm
          rw [heq_img]
          exact hsum_pre.summable.sum_le_tsum _ (fun y _ => by split_ifs <;> positivity) |>.trans_eq hsum_pre.tsum_eq
        exact le_of_tendsto hgeom.tendsto_sum_nat (Eventually.of_forall hpart)
      have hj_le : branchRootWeight s j * syrDensity (m + 1) (decSeed s j) ≤ branchMass s (m + 1) := by
        have h := (branchMass_hasSum_j s (m + 1)).summable.le_tsum j fun j' _ => by
          split_ifs; exact mul_nonneg (branchRootWeight_pos _ _).le (syrDensity_nonneg _ _); exact le_rfl
        simpa [hsj, (branchMass_hasSum_j s (m + 1)).tsum_eq] using h
      have hdw : decWeight (.branch s j (m + 1) x) = branchRootWeight s j * w0 := rfl
      rw [hdw]
      have hbrp := (branchRootWeight_pos s j).le
      nlinarith

private lemma decWeight_fiber_hasSum (u : DecoupledNode) (hu : decValid u) :
    HasSum (fun v : DecoupledNode => if decValid v ∧ decStep v = u then decWeight v else 0)
      (decResFactor u * decWeight u) := by
  cases u with
  | ray s =>
    -- Preimages of `ray s` are `ray (s - 1)` (if `s ≥ 1`) plus `branch s j 0 (decSeed s j)` (`s = 0 ∨ 1 ≤ j`)
    have hb0 : HasSum (fun j : ℕ => if s = 0 ∨ 1 ≤ j then branchRootWeight s j else 0)
        (branchMass s 0) := by
      simpa only [syrDensity_zero, mul_one] using branchMass_hasSum_j s 0
    have hfac : decResFactor (.ray s) * decWeight (.ray s) =
        (if 1 ≤ s then rayWeight (s - 1) else 0) + branchMass s 0 := by
      rw [branchMass_zero_eval s]; unfold decResFactor decRes decWeight
      by_cases hs0 : s = 0
      · subst hs0; simp
      · have hs1 : 1 ≤ s := by omega
        simp only [hs0, hs1, ↓reduceIte]
        by_cases hse : s % 2 = 0
        · have hodd : (s - 1) % 2 = 1 := by omega
          have hstep := rayWeight_step_odd hodd
          rw [Nat.sub_add_cancel hs1] at hstep
          simp only [hse, ↓reduceIte, show (1 : ZMod 3) ≠ 0 by decide]; linarith
        · have hev : (s - 1) % 2 = 0 := by omega
          have hstep := rayWeight_step_even hev
          rw [Nat.sub_add_cancel hs1] at hstep
          simp only [hse, ↓reduceIte, show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]; linarith
    rw [hfac]
    let e : ℕ ⊕ ((s' : ℕ) × (j : ℕ) × (k : ℕ) × ℕ) ≃ DecoupledNode :=
      { toFun := fun v => match v with | .inl s' => .ray s' | .inr ⟨s', j, k, x⟩ => .branch s' j k x
        invFun := fun v => match v with | .ray s' => .inl s' | .branch s' j k x => .inr ⟨s', j, k, x⟩
        left_inv := fun v => by rcases v with s' | ⟨s', j, k, x⟩ <;> rfl
        right_inv := fun v => by cases v <;> rfl }
    rw [← e.hasSum_iff]
    apply HasSum.sum
    · have hray : (fun s' : ℕ => if decValid (.ray s') ∧ decStep (.ray s') = .ray s then decWeight (.ray s') else 0) =
          fun s' : ℕ => if s' = s - 1 then (if 1 ≤ s then rayWeight (s - 1) else 0) else 0 := by
        funext s'; simp only [decValid, decStep, decWeight, true_and, DecoupledNode.ray.injEq]
        by_cases h1 : 1 ≤ s
        · by_cases hEq : s' + 1 = s
          · simp [h1, show s' = s - 1 by omega]
          · simp [hEq, show s' ≠ s - 1 by omega]
        · have hs0 : s = 0 := by omega
          simp [hs0]
      change HasSum (fun s' : ℕ => if decValid (.ray s') ∧ decStep (.ray s') = .ray s then decWeight (.ray s') else 0) _
      rw [hray]; exact hasSum_ite_eq _ _
    · have hbr : HasSum (fun j : ℕ => if s = 0 ∨ 1 ≤ j then branchRootWeight s j else 0) (branchMass s 0) := hb0
      have hdom : HasSum (fun p : (s' : ℕ) × (j : ℕ) × (k : ℕ) × ℕ =>
          if decValid (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) ∧ decStep (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) = .ray s
          then decWeight (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) else 0) (branchMass s 0) := by
        let ι : ℕ → (s' : ℕ) × (j : ℕ) × (k : ℕ) × ℕ := fun j => ⟨s, j, 0, decSeed s j⟩
        have hι : Function.Injective ι := fun j₁ j₂ h => by
          have := congrArg (fun p => p.2.1) h; exact this
        have hsupp : ∀ p : (s' : ℕ) × (j : ℕ) × (k : ℕ) × ℕ,
            p ∉ Set.range ι →
            (if decValid (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) ∧ decStep (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) = .ray s
             then decWeight (.branch p.1 p.2.1 p.2.2.1 p.2.2.2) else 0) = 0 := by
          rintro ⟨s', j, k, x⟩ hnot
          have hfalse : ¬ (decValid (.branch s' j k x) ∧ decStep (.branch s' j k x) = .ray s) := by
            rintro ⟨⟨hsj, hxo, hodd⟩, hstep⟩
            cases k with
            | zero =>
              simp only [decStep, DecoupledNode.ray.injEq] at hstep
              subst hstep; simp only [syrOdd] at hodd; subst hodd
              exact hnot ⟨j, rfl⟩
            | succ k' => simp [decStep] at hstep
          simp [hfalse]
        rw [← hasSum_subtype_iff_of_support_subset (s := Set.range ι) (fun p hp => by
          by_contra hnot; exact hp (hsupp p hnot))]
        let eι : ℕ ≃ Set.range ι := Equiv.ofInjective ι hι
        rw [← eι.hasSum_iff]
        refine hbr.congr_fun fun j => ?_
        dsimp [eι, ι, decValid, decStep, decWeight]
        have h0 : syrOdd (decSeed s j) 0 = decSeed s j := rfl
        simp [decSeed_odd s j, h0]
      exact hdom
  | branch s j k x =>
    -- Preimages of `branch s j k x` are `branch s j (k + 1) x'` with `x' % 2 = 1 ∧ syr x' = x`
    rcases hu with ⟨hsj, hxo, hodd⟩
    have hstep1 := syrDensity_step 0 hxo
    have hfac1 : syrDensity 1 x = decResFactor (.branch s j k x) := by
      have h1 := decResFactor_branch_sub_one s j k x
      have h2 := syrDiff_zero_eq_chi3 x
      unfold syrDiff at h2; rw [syrDensity_zero] at h2; linarith
    have hfib : HasSum (fun x' : ℕ =>
        if x' % 2 = 1 ∧ syr x' = x then decWeight (.branch s j (k + 1) x') else 0)
        (decResFactor (.branch s j k x) * decWeight (.branch s j k x)) := by
      have hm := hstep1.mul_right (decWeight (.branch s j k x))
      rw [hfac1] at hm
      refine hm.congr_fun fun x' => ?_
      by_cases hx' : x' % 2 = 1 ∧ syr x' = x
      · simp only [hx', and_self, ↓reduceIte, syrDensity_zero, mul_one, decWeight]
        have hsum_k : ∑ i ∈ Finset.range (k + 1), syrVal (syrOdd x' i) =
            (∑ i ∈ Finset.range k, syrVal (syrOdd x i)) + syrVal x' := by
          rw [Finset.sum_range_succ']
          have hsh : ∀ i : ℕ, syrOdd x' (i + 1) = syrOdd x i := fun i => by
            show syrOdd (syr x') i = syrOdd x i; rw [hx'.2]
          simp_rw [hsh]; rfl
        rw [hsum_k, pow_succ, pow_add]; ring
      · simp [hx']
    let ι : ℕ → DecoupledNode := fun x' => .branch s j (k + 1) x'
    have hι : Function.Injective ι := fun _ _ h => by injection h
    have hsupp : ∀ v : DecoupledNode, v ∉ Set.range ι →
        (if decValid v ∧ decStep v = .branch s j k x then decWeight v else 0) = 0 := by
      intro v hnot
      have hfalse : ¬ (decValid v ∧ decStep v = .branch s j k x) := by
        rintro ⟨_, hstep⟩
        cases v with
        | ray s' => simp [decStep] at hstep
        | branch s' j' k' x' =>
          cases k' with
          | zero => simp [decStep] at hstep
          | succ k'' =>
            simp only [decStep, DecoupledNode.branch.injEq] at hstep
            rcases hstep with ⟨rfl, rfl, rfl, _⟩
            exact hnot ⟨x', rfl⟩
      simp [hfalse]
    rw [← hasSum_subtype_iff_of_support_subset (s := Set.range ι) (fun v hv => by
      by_contra hnot; exact hv (hsupp v hnot))]
    let eι : ℕ ≃ Set.range ι := Equiv.ofInjective ι hι
    rw [← eι.hasSum_iff]
    refine hfib.congr_fun fun x' => ?_
    dsimp [eι, ι, decValid, decStep]
    by_cases hx' : x' % 2 = 1 ∧ syr x' = x
    · have hsh : syrOdd x' (k + 1) = decSeed s j := by
        show syrOdd (syr x') k = decSeed s j; rw [hx'.2, hodd]
      simp [hx', hsj, hsh]
    · have hfalse : ¬ (((s = 0 ∨ 1 ≤ j) ∧ x' % 2 = 1 ∧ syrOdd x' (k + 1) = decSeed s j) ∧ syr x' = x) := by
        rintro ⟨⟨_, ho, _⟩, hs⟩; exact hx' ⟨ho, hs⟩
      simp [hx', hfalse]

/-- **Pillar 3B (Test 20 — Decoupled Coalescing Phase-Flow Countermodel):**
Our explicit `DecoupledNode` dynamical system decouples the forward ray from the ternary
coordinate yet satisfies ALL local phase-slice rigidity laws simultaneously:
1. Forward invariance, exact `+1` phase advance, strict aperiodicity, and synchronous coalescence.
2. Strictly positive weights obeying the exact Syracuse inverse-fiber transfer identity at every node.
3. Exact phase-slice conservation `P(t - 1) - P(t) = q(t)` with absolutely summable `∑_{t : ℤ} |q(t)| < ∞`.
4. Forward decay `P(t) → 0` (and `∑_{t ≥ 0} P(t) < ∞`) as `t → +∞`, paired with a strictly
   positive backward escape floor `P(-m) → F > 0` as `m → +∞`.
5. Universal two-sided step-ratio bounds `2 / 7 ≤ P(t - 1) / P(t) ≤ 11 / 7` for every `t : ℤ`.
6. Universal atom cap `μ_t({u}) ≤ 3 / 4` for every valid node `u` on every slice `t : ℤ`.

This formally proves that purely local phase-flow rigidity (without the simultaneous diagonal
integer embedding coupling the binary and ternary coordinates) cannot rule out divergence! -/
theorem decoupled_phase_flow_countermodel :
    (∀ u : DecoupledNode, decValid u → decValid (decStep u)) ∧
    (∀ u : DecoupledNode, decPhase (decStep u) = decPhase u + 1) ∧
    (∀ u : DecoupledNode, ∀ m : ℕ, 0 < m → decStep^[m] u ≠ u) ∧
    (∀ u v : DecoupledNode, decValid u → decValid v → decPhase u = decPhase v →
      ∃ m : ℕ, decStep^[m] u = decStep^[m] v) ∧
    (∀ u : DecoupledNode, decValid u → 0 < decWeight u) ∧
    (∀ u : DecoupledNode, decValid u →
      HasSum (fun v : DecoupledNode => if decValid v ∧ decStep v = u then decWeight v else 0)
        (decResFactor u * decWeight u)) ∧
    (∀ t : ℤ, 0 < decSliceMass t) ∧
    (∀ t : ℤ, decSliceMass (t - 1) - decSliceMass t = decSignedMass t) ∧
    Summable (fun t : ℤ => |decSignedMass t|) ∧
    (Summable (fun t : ℕ => decSliceMass (t : ℤ)) ∧
      Tendsto (fun t : ℕ => decSliceMass (t : ℤ)) atTop (nhds 0)) ∧
    (∃ F : ℝ, 0 < F ∧ Tendsto (fun m : ℕ => decSliceMass (-(m : ℤ))) atTop (nhds F)) ∧
    (∀ t : ℤ, 2 / 7 ≤ decSliceMass (t - 1) / decSliceMass t ∧
      decSliceMass (t - 1) / decSliceMass t ≤ 11 / 7) ∧
    (∀ t : ℤ, ∀ u : DecoupledNode, decValid u → decPhase u = t → decSliceProb t u ≤ 3 / 4) := by
  refine ⟨fun _ hu => decStep_valid hu, decPhase_step, ?_, ?_, fun u _ => decWeight_pos u,
          decWeight_fiber_hasSum, decSliceMass_pos, decSliceMass_conservation,
          decSignedMass_abs_summable, decSliceMass_forward_summable_and_tendsto_zero,
          decSliceMass_backward_limit, decSliceMass_ratio_bounds, decSliceProb_le_three_fourths⟩
  · intro u m hm heq
    have hp := congrArg decPhase heq
    rw [decStep_iter_phase] at hp; omega
  · intro u v _ _ hph
    -- Wait `m` large enough that both `u` and `v` have merged onto `ray`
    have hreach : ∀ w : DecoupledNode, ∃ M : ℕ, ∀ m ≥ M, decStep^[m] w = .ray ((decPhase w + m).toNat) := by
      intro w; cases w with
      | ray s =>
        refine ⟨0, fun m _ => ?_⟩
        rw [decStep_iter_ray]; dsimp [decPhase]; rw [← Int.natCast_add, Int.toNat_natCast]
      | branch s j k x =>
        refine ⟨k + 1, fun m hm => ?_⟩
        have hm_eq : m = (m - (k + 1)) + (k + 1) := by omega
        rw [hm_eq, Function.iterate_add_apply, decStep_iter_branch_hit, decStep_iter_ray]
        dsimp [decPhase]; congr 1; omega
    rcases hreach u with ⟨M₁, hM₁⟩
    rcases hreach v with ⟨M₂, hM₂⟩
    refine ⟨max M₁ M₂, ?_⟩
    rw [hM₁ _ (le_max_left _ _), hM₂ _ (le_max_right _ _), hph]

end Pillar3Test20DecoupledPhaseFlow

/-! ## Wave 37B Master Capstone -/

/-- **Wave 37B Master Capstone:** Packages Pillar 1 (the 9-way Global-Equivalences Rosetta Stone,
6-way No-Divergence Rosetta Stone, and 4-way No-Nontrivial-Cycles Rosetta Stone directly on frozen
`Collatz.Conjecture`), Pillar 2 (Test 19: 100% unconditional quintic Syracuse entropy floor
`8 log(5/4) / (5 log 5) ≤ τ_n^(5)`), and Pillar 3 (Test 18 martingale moment-conservation barrier
and Test 20 decoupled coalescing phase-flow countermodel) in a single axiom-clean theorem. -/
theorem wave37b_rosetta_stone_and_tests_18_to_20_master :
    (Collatz.Conjecture ↔
      (∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k => Collatz.iter k n))) ∧
      (∀ x : ℕ, 0 < x → (∃ k : ℕ, 0 < k ∧ Collatz.iter k x = x) → x = 1 ∨ x = 2 ∨ x = 4)) ∧
    (0 < 8 * Real.log (5 / 4) / (5 * Real.log 5) ∧
      ∀ n : ℕ, 8 * Real.log (5 / 4) / (5 * Real.log 5) ≤ quinticFineScaleTV n) ∧
    (∃ L : ℝ, L < 0 ∧ Tendsto (fun n : ℕ => martDefect n - (1 / 2 : ℝ) * Real.log (4 / 3)) atTop (nhds L)) ∧
    (∀ t : ℤ, decSliceMass (t - 1) - decSliceMass t = decSignedMass t) ∧
    (∃ F : ℝ, 0 < F ∧ Tendsto (fun m : ℕ => decSliceMass (-(m : ℤ))) atTop (nhds F)) ∧
    (∀ t : ℤ, 2 / 7 ≤ decSliceMass (t - 1) / decSliceMass t ∧
      decSliceMass (t - 1) / decSliceMass t ≤ 11 / 7) ∧
    (∀ t : ℤ, ∀ u : DecoupledNode, decValid u → decPhase u = t → decSliceProb t u ≤ 3 / 4) := by
  exact ⟨collatz_rosetta_stone_decoupled_bridge.1,
    quintic_syracuse_entropy_floor_unconditional,
    martingale_moment_conservation_barrier.2.2.2.2.2.2.2.2.2,
    decoupled_phase_flow_countermodel.2.2.2.2.2.2.2.1,
    decoupled_phase_flow_countermodel.2.2.2.2.2.2.2.2.2.2.1,
    decoupled_phase_flow_countermodel.2.2.2.2.2.2.2.2.2.2.2.1,
    decoupled_phase_flow_countermodel.2.2.2.2.2.2.2.2.2.2.2.2⟩

end Collatz.Wave37.Wave37RedTeamAndRosettaStone

#print axioms Collatz.Wave37.Wave37RedTeamAndRosettaStone.collatz_global_equivalences_rosetta_stone
#print axioms Collatz.Wave37.Wave37RedTeamAndRosettaStone.collatz_no_divergence_rosetta_stone
#print axioms Collatz.Wave37.Wave37RedTeamAndRosettaStone.collatz_no_nontrivial_cycles_rosetta_stone
#print axioms Collatz.Wave37.Wave37RedTeamAndRosettaStone.collatz_rosetta_stone_decoupled_bridge
#print axioms Collatz.Wave37.Wave37RedTeamAndRosettaStone.quinticPMF_nonneg_and_sum_one
#print axioms Collatz.Wave37.Wave37RedTeamAndRosettaStone.quinticPMF_marginal
#print axioms Collatz.Wave37.Wave37RedTeamAndRosettaStone.quinticDensity_one_values
#print axioms Collatz.Wave37.Wave37RedTeamAndRosettaStone.quintic_offset_entropy_le_n_log_four
#print axioms Collatz.Wave37.Wave37RedTeamAndRosettaStone.quintic_conditional_entropy_tv_chord_bound
#print axioms Collatz.Wave37.Wave37RedTeamAndRosettaStone.quintic_tv_antitone
#print axioms Collatz.Wave37.Wave37RedTeamAndRosettaStone.quintic_syracuse_entropy_floor_unconditional
#print axioms Collatz.Wave37.Wave37RedTeamAndRosettaStone.syrDensity_thirteen_one_ge_one_tenth
#print axioms Collatz.Wave37.Wave37RedTeamAndRosettaStone.martingale_moment_conservation_barrier
#print axioms Collatz.Wave37.Wave37RedTeamAndRosettaStone.decoupled_phase_flow_countermodel
#print axioms Collatz.Wave37.Wave37RedTeamAndRosettaStone.wave37b_rosetta_stone_and_tests_18_to_20_master
