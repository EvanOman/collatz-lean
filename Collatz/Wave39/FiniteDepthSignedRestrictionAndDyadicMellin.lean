import Collatz.Wave38.SliceEquidistributionAtomicDimensionAndElevenWayRosetta

/-!
# Wave 39A — Single-Period Fourier & Source Identities, Certified `Δ_0, Δ_1, Δ_2 < 0`, Test-18 Exponential Blowup, Early-Tail Vanishing, Finite-Depth Signed Restriction Equivalence, & Demodulated Dyadic Mellin Atomic Transform

`Collatz.Conjecture` remains **open**. Every theorem in this module is kernel-verified directly
against frozen `Collatz.iter` (`Collatz/Statement.lean`) with ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, ZERO custom axioms, zero warnings, and strictly targeted imports.

## Pillar 1 — Exact Single-Period Identities, Certified Infinite-Depth Enclosures, & Test-18 Blowup
1. Exact backward-tree identity (`single_period_increment_backward_tree_eq`), exact localized
   source decomposition with vanishing exterior term for `n > k`
   (`single_period_increment_source_decomp`), and exact odd-sampled Dirichlet-kernel Fourier
   identity on `ZMod (3 ^ (n + 1))` (`single_period_increment_fourier_eq`).
2. Certified infinite-depth enclosures (`period_excess_certified_neg_0_1_2`) via Wave 35A's
   global harmonic conservation `∑'_{y odd} h(y) / (y (3y + 1)) ≤ (1 / 2) log(4 / 3)` and exact
   forward-closed entrance-flow maxima `4`, `35 / 4`, `27041 / 512`:
   `-1/2 < Δ_0 < -21/100`, `-1/2 < Δ_1 < -29/100`, `-1/2 < Δ_2 < -7/100`.
3. Exponential blowup on Wave 37B's Test-18 ternary-martingale countermodel
   (`test18_martingale_period_excess_exp_blowup`):
   `∃ c > 0, ∃ k₀, ∀ k ≥ k₀, c * k * 2^{k/3} ≤ test18PeriodExcess k`, hence
   `Tendsto test18PeriodExcess atTop atTop`.

## Pillar 2 — Early-Tail Absolute Vanishing (`n ≤ B_k + C`) & Finite-Depth Signed Restriction Equivalence
1. `source_l1_first_moment_summable`: `Summable (fun m => (m + 1) * sourceL1Norm m)` via
   arbitrary-power fine-scale mixing (`tao_prop_1_14` with exponent `4`).
2. `early_primitive_tail_abs_vanishes`: with `B_k = ⌊log(2 · 3^k) / log(3/2)⌋`, for every `C : ℕ`,
   `(1 / (2 · 3^k)) ∑_{n = k}^{B_k + C} ∑_{y < 2 · 3^k odd} |ρ_{n+1}(y) - ρ_n(y)| → 0`.
3. `finite_depth_signed_restriction_iff_all_orbits_bounded`: exact 3-way equivalence on frozen
   `Collatz.iter` between boundedness of all positive orbits, `signedWindowMax k → 0`, and
   `liminf_{k → ∞} sup_{j ∈ [k - ⌊√k⌋, k]} signedWindowMax j = 0`.

## Pillar 3 — Demodulated Dyadic Mellin Atomic Transform & Wiener High-Frequency Criterion
1. `dyadic_mellin_tendsto_atomic_fourier`: at dyadic frequencies `τ_ℓ = 2πℓ / log 2`,
   `dyadicMellin n ℓ → atomicFourierCoeff ℓ` for every `ℓ : ℤ`, with
   `atomicFourierCoeff 0 = ∑'_{B : DivComp} divFlux B`.
2. `dyadic_mellin_wiener_orthogonality` &
   `dyadic_mellin_high_freq_decay_implies_all_orbits_bounded`:
   discrete Cesàro/Wiener orthogonality yields that high-frequency decay
   `‖atomicFourierCoeff ℓ‖ → 0` as `ℓ → ∞` implies all positive orbits of `Collatz.iter` are
   bounded.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave39.FiniteDepthSignedRestrictionAndDyadicMellin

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
open Filter Topology
open scoped BigOperators Classical

/-! ## Section 0: Shared Elementary Syracuse Helpers -/

section Helpers39A

private theorem twoVal_of_odd_39a {n : ℕ} (h : n % 2 = 1) : twoVal n = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    unfold twoVal
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

private theorem twoVal_two_mul_39a {n : ℕ} (hn : 0 < n) : twoVal (2 * n) = twoVal n + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  rw [hm]
  conv_lhs => unfold twoVal
  have hev : (m + 1) % 2 = 0 := by omega
  have hdiv : (m + 1) / 2 = n := by omega
  simp [hev, hdiv]

private theorem twoVal_spec_39a {n : ℕ} (hn : 0 < n) :
    2 ^ twoVal n * (n / 2 ^ twoVal n) = n ∧ (n / 2 ^ twoVal n) % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hev : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm_pos : 0 < m := by omega
      have hsub := ih m (by omega) hm_pos
      rw [twoVal_two_mul_39a hm_pos, pow_succ']
      have hdiv : 2 * m / (2 * 2 ^ twoVal m) = m / 2 ^ twoVal m :=
        Nat.mul_div_mul_left m (2 ^ twoVal m) (by decide)
      rw [hdiv]
      exact ⟨by rw [mul_assoc, hsub.1], hsub.2⟩
    · have hodd : n % 2 = 1 := by omega
      rw [twoVal_of_odd_39a hodd]
      simpa using hodd

private theorem twoVal_unique_39a {n a y : ℕ} (hy : y % 2 = 1) (h : 2 ^ a * y = n) :
    twoVal n = a ∧ n / 2 ^ a = y := by
  have hy_pos : 0 < y := by omega
  have hdiv : n / 2 ^ a = y := by rw [← h, Nat.mul_div_right y (by positivity)]
  have hval : ∀ k : ℕ, twoVal (2 ^ k * y) = k := by
    intro k
    induction k with
    | zero => simpa using twoVal_of_odd_39a hy
    | succ k ih => rw [pow_succ', mul_assoc, twoVal_two_mul_39a (by positivity), ih]
  rw [← h, hval a]
  exact ⟨rfl, by simpa [h] using hdiv⟩

private theorem syr_spec_39a (x : ℕ) :
    2 ^ syrVal x * syr x = 3 * x + 1 ∧ syr x % 2 = 1 :=
  twoVal_spec_39a (Nat.succ_pos (3 * x))

private theorem syr_eq_of_mul_39a {x v y : ℕ} (hy : y % 2 = 1) (h : 2 ^ v * y = 3 * x + 1) :
    syr x = y := by
  have hu := twoVal_unique_39a hy h
  change (3 * x + 1) / 2 ^ twoVal (3 * x + 1) = y
  rw [hu.1, hu.2]

private theorem syrVal_pos_39a {x : ℕ} (hx : x % 2 = 1) : 1 ≤ syrVal x := by
  obtain ⟨m, hm⟩ : ∃ m, 3 * x + 1 = 2 * m := ⟨(3 * x + 1) / 2, by omega⟩
  have hm_pos : 0 < m := by omega
  change 1 ≤ twoVal (3 * x + 1)
  rw [hm, twoVal_two_mul_39a hm_pos]
  omega

private theorem syr_add_one_le_39a {x : ℕ} (hx : x % 2 = 1) :
    (syr x : ℝ) + 1 ≤ (3 / 2 : ℝ) * ((x : ℝ) + 1) := by
  have hsp := (syr_spec_39a x).1
  have hv := syrVal_pos_39a hx
  have h2 : 2 ≤ 2 ^ syrVal x :=
    le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hv)
  have h1 : 2 * syr x ≤ 3 * x + 1 := by nlinarith
  have h1r : 2 * (syr x : ℝ) ≤ 3 * (x : ℝ) + 1 := by exact_mod_cast h1
  linarith

private theorem syr_add_one_le_five_sixths_of_val_ge_two_39a {x : ℕ} (hx : x % 2 = 1)
    (hv : 2 ≤ syrVal x) :
    (syr x : ℝ) + 1 ≤ (5 / 6 : ℝ) * ((3 / 2 : ℝ) * ((x : ℝ) + 1)) := by
  have hsp := (syr_spec_39a x).1
  have h4 : 4 ≤ 2 ^ syrVal x :=
    le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hv)
  have h1 : 4 * syr x ≤ 3 * x + 1 := by nlinarith
  have h1r : 4 * (syr x : ℝ) ≤ 3 * (x : ℝ) + 1 := by exact_mod_cast h1
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  linarith

private theorem syrOdd_zero_39a (x : ℕ) : syrOdd x 0 = x := rfl

private theorem syrOdd_add_39a (x a b : ℕ) :
    syrOdd x (a + b) = syrOdd (syrOdd x a) b := by
  induction a generalizing x with
  | zero => simp [syrOdd, Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter]
  | succ a ih => rw [Nat.succ_add]; exact ih (syr x)

private theorem syrOdd_succ_39a (x k : ℕ) :
    syrOdd x (k + 1) = syr (syrOdd x k) := by
  simpa [syrOdd, Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter] using syrOdd_add_39a x k 1

private theorem syrOdd_odd_39a {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    syrOdd x k % 2 = 1 := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [syrOdd_succ_39a]; exact (syr_spec_39a _).2

private theorem syrOdd_pos_39a {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    0 < syrOdd x k := by
  have := syrOdd_odd_39a hx k; omega

private theorem syrOdd_add_one_le_39a {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    (syrOdd x k : ℝ) + 1 ≤ (3 / 2 : ℝ) ^ k * ((x : ℝ) + 1) := by
  induction k with
  | zero => simp [syrOdd_zero_39a]
  | succ k ih =>
    rw [syrOdd_succ_39a, pow_succ']
    calc (syr (syrOdd x k) : ℝ) + 1
        ≤ (3 / 2 : ℝ) * ((syrOdd x k : ℝ) + 1) := syr_add_one_le_39a (syrOdd_odd_39a hx k)
      _ ≤ (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ k * ((x : ℝ) + 1)) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ k * ((x : ℝ) + 1) := by ring

private theorem syrOdd_le_two_pow_mul_39a {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    syrOdd x k ≤ 2 ^ k * x := by
  induction k with
  | zero => simp [syrOdd_zero_39a]
  | succ k ih =>
    rw [syrOdd_succ_39a]
    have hstep : syr (syrOdd x k) ≤ 2 * syrOdd x k := by
      have h1 := syr_add_one_le_39a (syrOdd_odd_39a hx k)
      have hpos : (1 : ℝ) ≤ (syrOdd x k : ℝ) := by exact_mod_cast syrOdd_pos_39a hx k
      have hreal : (syr (syrOdd x k) : ℝ) ≤ 2 * (syrOdd x k : ℝ) := by linarith
      exact_mod_cast hreal
    calc syr (syrOdd x k) ≤ 2 * syrOdd x k := hstep
      _ ≤ 2 * (2 ^ k * x) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) * x := by rw [pow_succ']; ring

/-- Every odd Syracuse orbit encounters valuation `≥ 2` infinitely often. -/
private theorem exists_syrVal_ge_two_after {z : ℕ} (hz : z % 2 = 1) (t : ℕ) :
    ∃ j ≥ t, 2 ≤ syrVal (syrOdd z j) := by
  set x := syrOdd z t
  have hx : x % 2 = 1 := syrOdd_odd_39a hz t
  -- If `syrVal (syrOdd x i) = 1` for all `i < K`, then `2^K * (syrOdd x K + 1) = 3^K * (x + 1)`.
  have hrun : ∀ K : ℕ, (∀ i < K, syrVal (syrOdd x i) = 1) →
      2 ^ K * (syrOdd x K + 1) = 3 ^ K * (x + 1) := by
    intro K
    induction K with
    | zero => intro _; simp [syrOdd_zero_39a]
    | succ K ih =>
      intro hall
      have hK := ih fun i hi => hall i (by omega)
      have hval := hall K (Nat.lt_succ_self K)
      have hsp := (syr_spec_39a (syrOdd x K)).1
      rw [hval, pow_one, ← syrOdd_succ_39a] at hsp
      have hstep : 2 * (syrOdd x (K + 1) + 1) = 3 * (syrOdd x K + 1) := by omega
      calc 2 ^ (K + 1) * (syrOdd x (K + 1) + 1)
          = 2 ^ K * (2 * (syrOdd x (K + 1) + 1)) := by rw [pow_succ]; ring
        _ = 2 ^ K * (3 * (syrOdd x K + 1)) := by rw [hstep]
        _ = 3 * (2 ^ K * (syrOdd x K + 1)) := by ring
        _ = 3 * (3 ^ K * (x + 1)) := by rw [hK]
        _ = 3 ^ (K + 1) * (x + 1) := by rw [pow_succ']; ring
  by_contra hnone
  push Not at hnone
  have hall : ∀ i < x + 1, syrVal (syrOdd x i) = 1 := by
    intro i _
    have hlt := hnone (t + i) (by omega)
    rw [syrOdd_add_39a] at hlt
    change syrVal (syrOdd x i) < 2 at hlt
    have hv := syrVal_pos_39a (syrOdd_odd_39a hx i)
    omega
  have heq := hrun (x + 1) hall
  have hdvd_prod : 2 ^ (x + 1) ∣ 3 ^ (x + 1) * (x + 1) := ⟨syrOdd x (x + 1) + 1, heq.symm⟩
  have hcop : Nat.Coprime (2 ^ (x + 1)) (3 ^ (x + 1)) :=
    (show Nat.Coprime 2 3 by decide).pow (x + 1) (x + 1)
  have hdvd : 2 ^ (x + 1) ∣ x + 1 := hcop.dvd_of_dvd_mul_left hdvd_prod
  have hle : 2 ^ (x + 1) ≤ x + 1 := Nat.le_of_dvd (Nat.succ_pos x) hdvd
  have hgt : x + 1 < 2 ^ (x + 1) := Nat.lt_two_pow_self
  omega

/-- Along every odd Syracuse orbit, `(U^t z + 1) / (3/2)^t → 0` monotonically. -/
private theorem syrOdd_add_one_div_three_halves_tendsto_zero {z : ℕ} (hz : z % 2 = 1) :
    Tendsto (fun t : ℕ => ((syrOdd z t : ℝ) + 1) / (3 / 2 : ℝ) ^ t) atTop (nhds 0) := by
  let a : ℕ → ℝ := fun t => ((syrOdd z t : ℝ) + 1) / (3 / 2 : ℝ) ^ t
  have ha_nn : ∀ t, 0 ≤ a t := fun t => by dsimp [a]; positivity
  have ha_anti : Antitone a := by
    refine antitone_nat_of_succ_le fun t => ?_
    dsimp [a]
    rw [syrOdd_succ_39a, pow_succ']
    have h1 := syr_add_one_le_39a (syrOdd_odd_39a hz t)
    have hden : (0 : ℝ) < (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ t := by positivity
    rw [div_le_div_iff₀ hden (by positivity)]
    have hpow : (0 : ℝ) < (3 / 2 : ℝ) ^ t := by positivity
    nlinarith
  have ha_drop : ∀ N : ℕ, ∃ T : ℕ, a T ≤ (5 / 6 : ℝ) ^ N * a 0 := by
    intro N
    induction N with
    | zero => exact ⟨0, by simp⟩
    | succ N ih =>
      rcases ih with ⟨T, hT⟩
      obtain ⟨j, hjT, hjv⟩ := exists_syrVal_ge_two_after hz T
      refine ⟨j + 1, ?_⟩
      have hstep : a (j + 1) ≤ (5 / 6 : ℝ) * a j := by
        dsimp [a]
        rw [syrOdd_succ_39a, pow_succ']
        have h1 := syr_add_one_le_five_sixths_of_val_ge_two_39a (syrOdd_odd_39a hz j) hjv
        have hden : (0 : ℝ) < (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ j := by positivity
        rw [div_le_iff₀ hden]
        calc (syr (syrOdd z j) : ℝ) + 1
            ≤ (5 / 6 : ℝ) * ((3 / 2 : ℝ) * ((syrOdd z j : ℝ) + 1)) := h1
          _ = (5 / 6 : ℝ) * (((syrOdd z j : ℝ) + 1) / (3 / 2 : ℝ) ^ j) *
                ((3 / 2 : ℝ) * (3 / 2 : ℝ) ^ j) := by
                field_simp [show (3 / 2 : ℝ) ^ j ≠ 0 by positivity]
      calc a (j + 1) ≤ (5 / 6 : ℝ) * a j := hstep
        _ ≤ (5 / 6 : ℝ) * a T := mul_le_mul_of_nonneg_left (ha_anti hjT) (by norm_num)
        _ ≤ (5 / 6 : ℝ) * ((5 / 6 : ℝ) ^ N * a 0) := mul_le_mul_of_nonneg_left hT (by norm_num)
        _ = (5 / 6 : ℝ) ^ (N + 1) * a 0 := by rw [pow_succ']; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow0 : Tendsto (fun N : ℕ => (5 / 6 : ℝ) ^ N * a 0) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 5 / 6) (by norm_num)).mul_const (a 0)
  obtain ⟨N, hN⟩ := (tendsto_order.mp hpow0).2 ε hε |>.exists
  obtain ⟨T, hT⟩ := ha_drop N
  refine ⟨T, fun t ht => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn t)]
  exact ((ha_anti ht).trans hT).trans_lt hN

private theorem rDisc_nonneg_39a (x : ℕ) : 0 ≤ rDisc x := by
  unfold rDisc; positivity

private theorem rDisc_le_one_39a (x : ℕ) : rDisc x ≤ 1 := by
  unfold rDisc; rw [div_le_one (by positivity)]; linarith

private theorem rDiscProd_nonneg_39a (x k : ℕ) : 0 ≤ rDiscProd x k := by
  unfold rDiscProd; exact Finset.prod_nonneg fun _ _ => rDisc_nonneg_39a _

private theorem rDiscProd_le_one_39a (x k : ℕ) : rDiscProd x k ≤ 1 := by
  induction k with
  | zero => simp [rDiscProd]
  | succ k ih =>
    unfold rDiscProd at ih ⊢
    rw [Finset.prod_range_succ]
    exact (mul_le_of_le_one_right (rDiscProd_nonneg_39a x k) (rDisc_le_one_39a _)).trans ih

private theorem locSource_eq_zero_of_ge_39a {m z : ℕ} (hz : 3 ^ (m + 1) ≤ z) :
    locSource m z = 0 := by
  have h1 : ∀ y : ℕ, 3 ^ (m + 1) ≤ y → locSource m y = 0 := by
    intro y hy
    unfold locSource
    have hA : discPush (extCut m) y = syrRecipDiff (m + 1) y := by
      have hdiff : discPush (syrRecipDiff m) y - discPush (extCut m) y = 0 := by
        have hstep := syrRecipDiff_step_hasSum m y
        have h0 : ∀ x : ℕ, (if x % 2 = 1 ∧ syr x = y then rDisc x * syrRecipDiff m x else 0) =
            (if x % 2 = 1 ∧ syr x = y then rDisc x * extCut m x else 0) := by
          intro x; split_ifs with hx
          · have hlt : 3 ^ m ≤ x := by
              have hle := syr_add_one_le_39a hx.1
              rw [hx.2] at hle
              have hyr : (3 : ℝ) ^ (m + 1) ≤ (y : ℝ) := by exact_mod_cast hy
              have h3m : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
              have hxr : (3 : ℝ) ^ m ≤ (x : ℝ) := by rw [pow_succ] at hyr; linarith
              exact_mod_cast hxr
            simp [extCut, hlt]
          · rfl
        have h1' : discPush (syrRecipDiff m) y = discPush (extCut m) y := by
          unfold discPush; exact tsum_congr h0
        linarith
      linarith [syrRecipDiff_step m y]
    rw [hA]
    unfold extCut
    simp [hy]
  exact h1 z hz

private theorem locSource_eq_zero_of_even_39a {m z : ℕ} (hz : z % 2 ≠ 1) :
    locSource m z = 0 := by
  unfold locSource discPush extCut syrRecipDiff
  have h1 : (∑' x : ℕ, if x % 2 = 1 ∧ syr x = z then rDisc x * (if 3 ^ m ≤ x then if x % 2 = 1 then syrDiff m x / (x : ℝ) else 0 else 0) else 0) = 0 := by
    have hfn : (fun x : ℕ => if x % 2 = 1 ∧ syr x = z then rDisc x * (if 3 ^ m ≤ x then if x % 2 = 1 then syrDiff m x / (x : ℝ) else 0 else 0) else 0) = fun _ => 0 := by
      funext x
      by_cases h : x % 2 = 1 ∧ syr x = z
      · exfalso; exact hz (h.2 ▸ (syr_spec_39a x).2)
      · simp [h]
    rw [hfn, tsum_zero]
  rw [h1]
  simp [hz]

private theorem tendsto_finset_sum_39a {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset α) {f : α → ℕ → β} {a : α → β}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun n : ℕ => ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert x s hxs ih =>
    simp_rw [Finset.sum_insert hxs]
    exact (h x (Finset.mem_insert_self x s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem tendsto_tsum_tail_zero_39a {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun M : ℕ => ∑' k : ℕ, f (k + M)) atTop (nhds 0) := by
  have h := tendsto_const_nhds (x := ∑' n : ℕ, f n) |>.sub hf.hasSum.tendsto_sum_nat
  rw [sub_self] at h
  exact h.congr fun M => by linarith [hf.sum_add_tsum_nat_add M]

end Helpers39A

/-! ## Section 1: Pillar 1A — Exact Single-Period Backward-Tree, Source, & Fourier Identities -/

section Pillar1ASinglePeriodIdentities

/-- Normalized single-period linear test weight `φ_k(y) = (y / (2 * 3^k)) * 1_{y odd, y < 2 * 3^k}`. -/
noncomputable def periodTest (k y : ℕ) : ℝ :=
  if y % 2 = 1 ∧ y < 2 * 3 ^ k then (y : ℝ) / (2 * (3 : ℝ) ^ k) else 0

/-- Exact single-period depth increment
`W_{k, n} = (1 / (2 * 3^k)) * ∑_{y < 2 * 3^k odd} (ρ_{n+1}(y) - ρ_n(y))`. -/
noncomputable def singlePeriodInc (k n : ℕ) : ℝ :=
  (1 / (2 * (3 : ℝ) ^ k)) * ∑ y ∈ oddBelow (2 * 3 ^ k), (syrDensity (n + 1) y - syrDensity n y)

theorem periodTest_nonneg (k y : ℕ) : 0 ≤ periodTest k y := by
  unfold periodTest; split_ifs <;> positivity

theorem periodTest_le_one (k y : ℕ) : periodTest k y ≤ 1 := by
  unfold periodTest; split_ifs with h
  · rw [div_le_one (by positivity)]
    exact_mod_cast h.2.le
  · norm_num

theorem singlePeriodInc_eq_sum_syrRecipDiff (k n : ℕ) :
    singlePeriodInc k n = ∑ y ∈ oddBelow (2 * 3 ^ k), syrRecipDiff n y * periodTest k y := by
  unfold singlePeriodInc
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hmem := Finset.mem_filter.mp hy
  have hy_lt : y < 2 * 3 ^ k := Finset.mem_range.mp hmem.1
  have hy_odd : y % 2 = 1 := hmem.2
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
  unfold syrRecipDiff syrDiff periodTest
  simp only [hy_odd, hy_lt, and_self, ↓reduceIte]
  field_simp [hy_pos.ne', show (2 * (3 : ℝ) ^ k) ≠ 0 by positivity]

/-- Exact series identity `Δ_k = ∑_{j ≥ 0} W_{k, k + j}`. -/
theorem periodExcess_eq_tsum_singlePeriodInc (k : ℕ) :
    HasSum (fun j : ℕ => singlePeriodInc k (k + j)) (periodExcess k) := by
  have hpt : ∀ y ∈ oddBelow (2 * 3 ^ k),
      HasSum (fun j : ℕ => syrDensity (k + j + 1) y - syrDensity (k + j) y)
        (syrLimit y - syrDensity k y) := by
    intro y hy
    have hy_odd : y % 2 = 1 := (Finset.mem_filter.mp hy).2
    have habs := syracuse_density_pointwise_abs_summable hy_odd
    have hsum : Summable (fun n : ℕ => syrDensity (n + 1) y - syrDensity n y) :=
      Summable.of_norm (by simpa only [Real.norm_eq_abs] using habs)
    have hshift : Summable (fun j : ℕ => syrDensity (k + j + 1) y - syrDensity (k + j) y) := by
      have h1 := (summable_nat_add_iff k).mpr hsum
      exact h1.congr fun j => by rw [Nat.add_comm j k]
    have hpart : ∀ N : ℕ,
        ∑ j ∈ Finset.range N, (syrDensity (k + j + 1) y - syrDensity (k + j) y) =
          syrDensity (k + N) y - syrDensity k y := by
      intro N
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    have htend : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N,
        (syrDensity (k + j + 1) y - syrDensity (k + j) y)) atTop
        (nhds (syrLimit y - syrDensity k y)) := by
      simp_rw [hpart]
      have hlim : Tendsto (fun N : ℕ => syrDensity (k + N) y) atTop (nhds (syrLimit y)) :=
        ((syracuse_density_pointwise_limit_exists.1 y hy_odd).1.comp
          (tendsto_add_atTop_nat k)).congr fun N => by dsimp only [Function.comp_apply]; rw [Nat.add_comm N k]
      exact hlim.sub tendsto_const_nhds
    exact hshift.hasSum_iff_tendsto_nat.mpr htend
  have htot := (hasSum_sum hpt).mul_left (1 / (2 * (3 : ℝ) ^ k))
  simpa only [singlePeriodInc, periodExcess, Finset.mul_sum] using htot

/-- **Pillar 1.1a — Exact Backward-Tree Identity (`single_period_increment_backward_tree_eq`):**
`W_{k, n} = ∑'_{x odd, U^n x < 2 * 3^k} (χ_3(x) * R_n(x) / x) * (U^n x / (2 * 3^k))`. -/
theorem single_period_increment_backward_tree_eq (k n : ℕ) :
    HasSum
      (fun x : ℕ =>
        if x % 2 = 1 ∧ syrOdd x n < 2 * 3 ^ k then
          (chi3 x * rDiscProd x n / (x : ℝ)) * ((syrOdd x n : ℝ) / (2 * (3 : ℝ) ^ k))
        else 0)
      (singlePeriodInc k n) ∧
    singlePeriodInc k n =
      ∑' x : ℕ,
        if x % 2 = 1 ∧ syrOdd x n < 2 * 3 ^ k then
          (chi3 x * rDiscProd x n / (x : ℝ)) * ((syrOdd x n : ℝ) / (2 * (3 : ℝ) ^ k))
        else 0 := by
  have hfib : ∀ y ∈ oddBelow (2 * 3 ^ k),
      HasSum
        (fun x : ℕ =>
          if x % 2 = 1 ∧ syrOdd x n = y then
            (chi3 x * rDiscProd x n / (x : ℝ)) * ((y : ℝ) / (2 * (3 : ℝ) ^ k))
          else 0)
        ((1 / (2 * (3 : ℝ) ^ k)) * (syrDensity (n + 1) y - syrDensity n y)) := by
    intro y hy
    have hy_odd : y % 2 = 1 := (Finset.mem_filter.mp hy).2
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
    have h1 := (syrRecipDiff_eq_tsum_chi3 n hy_odd).mul_right ((y : ℝ) / (2 * (3 : ℝ) ^ k))
    have hrhs : (syrDensity (n + 1) y - syrDensity n y) / (y : ℝ) * ((y : ℝ) / (2 * (3 : ℝ) ^ k)) =
        (1 / (2 * (3 : ℝ) ^ k)) * (syrDensity (n + 1) y - syrDensity n y) := by
      field_simp [hy_pos.ne', show (2 * (3 : ℝ) ^ k) ≠ 0 by positivity]
    rw [hrhs] at h1
    refine h1.congr_fun fun x => ?_
    split_ifs
    · ring
    · simp
  have hsum := hasSum_sum hfib
  rw [← Finset.mul_sum] at hsum
  have hcongr :
      HasSum
        (fun x : ℕ =>
          if x % 2 = 1 ∧ syrOdd x n < 2 * 3 ^ k then
            (chi3 x * rDiscProd x n / (x : ℝ)) * ((syrOdd x n : ℝ) / (2 * (3 : ℝ) ^ k))
          else 0)
        (singlePeriodInc k n) := by
    refine hsum.congr_fun fun x => ?_
    by_cases hx : x % 2 = 1 ∧ syrOdd x n < 2 * 3 ^ k
    · have hmem : syrOdd x n ∈ oddBelow (2 * 3 ^ k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx.2, syrOdd_odd_39a hx.1 n⟩
      simp only [hx, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single (syrOdd x n)]
      · simp
      · intro y _ hne; simp [Ne.symm hne]
      · intro hnot; exact False.elim (hnot hmem)
    · simp only [hx, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun y hy => ?_
      split_ifs with h
      · exfalso
        have hlt : y < 2 * 3 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
        exact hx ⟨h.1, h.2.symm ▸ hlt⟩
      · rfl
  exact ⟨hcongr, hcongr.tsum_eq.symm⟩

/-- **Pillar 1.1b — Exact Source Decomposition (`single_period_increment_source_decomp`):**
`W_{k, n} = ⟨E_n, φ_k⟩ + ∑_{m < n} ∑_{z < 3^{m+1}} g_m(z) R_{n-1-m}(z) φ_k(U^{n-1-m} z)`
(and identically as `∑'_z`), with the exterior term `⟨E_n, φ_k⟩ = 0` for every `n > k`! -/
theorem single_period_increment_source_decomp (k n : ℕ) :
    singlePeriodInc k n =
      (∑ y ∈ oddBelow (2 * 3 ^ k), extCut n y * periodTest k y) +
      ∑ m ∈ Finset.range n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
        locSource m z * rDiscProd z (n - 1 - m) * periodTest k (syrOdd z (n - 1 - m)) ∧
    singlePeriodInc k n =
      (∑ y ∈ oddBelow (2 * 3 ^ k), extCut n y * periodTest k y) +
      ∑ m ∈ Finset.range n, ∑' z : ℕ,
        locSource m z * rDiscProd z (n - 1 - m) * periodTest k (syrOdd z (n - 1 - m)) ∧
    (k < n → ∑ y ∈ oddBelow (2 * 3 ^ k), extCut n y * periodTest k y = 0) := by
  have hmain :
      singlePeriodInc k n =
        (∑ y ∈ oddBelow (2 * 3 ^ k), extCut n y * periodTest k y) +
        ∑ m ∈ Finset.range n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
          locSource m z * rDiscProd z (n - 1 - m) * periodTest k (syrOdd z (n - 1 - m)) := by
    rw [singlePeriodInc_eq_sum_syrRecipDiff]
    have hsplit : ∑ y ∈ oddBelow (2 * 3 ^ k), syrRecipDiff n y * periodTest k y =
        (∑ y ∈ oddBelow (2 * 3 ^ k), extCut n y * periodTest k y) +
        ∑ m ∈ Finset.range n, ∑ y ∈ oddBelow (2 * 3 ^ k),
          discPushIter (n - 1 - m) (locSource m) y * periodTest k y := by
      simp_rw [syrRecipDiff_decomp, add_mul, Finset.sum_mul]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
    rw [hsplit]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    have hiter : ∀ y, discPushIter (n - 1 - m) (locSource m) y =
        ∑ z ∈ Finset.range (3 ^ (m + 1)),
          if z % 2 = 1 ∧ syrOdd z (n - 1 - m) = y then rDiscProd z (n - 1 - m) * locSource m z else 0 :=
      fun y => discPushIter_eq_sum_of_support_lt (fun z hz => locSource_eq_zero_of_ge_39a hz)
        (fun z hz => locSource_eq_zero_of_even_39a hz) (n - 1 - m) y
    simp_rw [hiter, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z % 2 = 1
    · by_cases hlt : syrOdd z (n - 1 - m) < 2 * 3 ^ k
      · have hmem : syrOdd z (n - 1 - m) ∈ oddBelow (2 * 3 ^ k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, syrOdd_odd_39a hz _⟩
        rw [Finset.sum_eq_single (syrOdd z (n - 1 - m))]
        · simp only [hz, and_self, ↓reduceIte]; ring
        · intro y _ hne; simp [Ne.symm hne]
        · intro hnot; exact False.elim (hnot hmem)
      · have hzero_t : periodTest k (syrOdd z (n - 1 - m)) = 0 := by
          unfold periodTest; simp [hlt]
        rw [hzero_t, mul_zero]
        refine Finset.sum_eq_zero fun y hy => ?_
        have hylt : y < 2 * 3 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
        split_ifs with h
        · exfalso; exact hlt (h.2.symm ▸ hylt)
        · ring
    · rw [locSource_eq_zero_of_even_39a hz, zero_mul, zero_mul]
      refine Finset.sum_eq_zero fun y _ => by simp [hz]
  have htsum :
      (∑ m ∈ Finset.range n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
        locSource m z * rDiscProd z (n - 1 - m) * periodTest k (syrOdd z (n - 1 - m))) =
      ∑ m ∈ Finset.range n, ∑' z : ℕ,
        locSource m z * rDiscProd z (n - 1 - m) * periodTest k (syrOdd z (n - 1 - m)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    symm
    refine tsum_eq_sum fun z hz => ?_
    rw [Finset.mem_range, not_lt] at hz
    rw [locSource_eq_zero_of_ge_39a hz, zero_mul, zero_mul]
  have hext : k < n → ∑ y ∈ oddBelow (2 * 3 ^ k), extCut n y * periodTest k y = 0 := by
    intro hkn
    refine Finset.sum_eq_zero fun y hy => ?_
    have hylt : y < 2 * 3 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    have hpow : 2 * 3 ^ k < 3 ^ n := by
      have h1 : 3 ^ (k + 1) ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ'] at h1
      have h3k : 0 < 3 ^ k := by positivity
      omega
    have hnot : ¬ 3 ^ n ≤ y := by omega
    simp [extCut, hnot]
  exact ⟨hmain, htsum ▸ hmain, hext⟩

/-- Complex exponential character `e(t) = exp(2π i t)`. -/
noncomputable def cExp (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

private theorem cExp_add (a b : ℝ) : cExp (a + b) = cExp a * cExp b := by
  unfold cExp; push_cast; rw [← Complex.exp_add]; congr 1; ring

private theorem cExp_zero : cExp 0 = 1 := by
  unfold cExp; simp

private theorem cExp_nat_mul (j : ℕ) (t : ℝ) : cExp ((j : ℝ) * t) = (cExp t) ^ j := by
  induction j with
  | zero => simp [cExp_zero]
  | succ j ih =>
    push_cast
    rw [add_mul, one_mul, cExp_add, ih, pow_succ]

private theorem cExp_int_eq_one (m : ℤ) : cExp (m : ℝ) = 1 := by
  unfold cExp
  have h1 : 2 * ↑Real.pi * Complex.I * ((m : ℝ) : ℂ) = (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h1]
  exact Complex.exp_int_mul_two_pi_mul_I m

private theorem cExp_eq_one_iff_int (t : ℝ) : cExp t = 1 ↔ ∃ m : ℤ, t = (m : ℝ) := by
  unfold cExp
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      have h1 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero two_ne_zero h1) Complex.I_ne_zero
    have heq : (t : ℂ) = (m : ℂ) := mul_left_cancel₀ hpi (by linear_combination hm)
    exact_mod_cast heq
  · rintro ⟨m, rfl⟩
    exact ⟨m, by push_cast; ring⟩

/-- Normalized Fourier coefficient on `ZMod P`:
`f̂(ξ) = (1 / P) * ∑_{x : ZMod P} f(x) * e(-ξ x / P)`. -/
noncomputable def fourierCoeffMod (P : ℕ) [NeZero P] (f : ZMod P → ℝ) (ξ : ZMod P) : ℂ :=
  (1 / (P : ℂ)) * ∑ x : ZMod P, (f x : ℂ) * cExp (-((ξ.val * x.val : ℕ) : ℝ) / (P : ℝ))

private theorem sum_cExp_zmod_eq (P : ℕ) [NeZero P] (d : ZMod P) :
    ∑ ξ : ZMod P, cExp (((ξ.val * d.val : ℕ) : ℝ) / (P : ℝ)) =
      if d = 0 then (P : ℂ) else 0 := by
  have hPpos : 0 < P := NeZero.pos P
  have hsum_range : ∑ ξ : ZMod P, cExp (((ξ.val * d.val : ℕ) : ℝ) / (P : ℝ)) =
      ∑ j ∈ Finset.range P, (cExp ((d.val : ℝ) / (P : ℝ))) ^ j := by
    rw [← Fin.sum_univ_eq_sum_range]
    let e : Fin P → ZMod P := fun j => (j.1 : ZMod P)
    have he_bij : Function.Bijective e :=
      (Fintype.bijective_iff_injective_and_card e).mpr
        ⟨fun a b hab => by
          have hm := (ZMod.natCast_eq_natCast_iff a.1 b.1 P).mp hab
          rw [Nat.ModEq, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at hm
          exact Fin.ext hm,
         by simp [ZMod.card]⟩
    rw [← Fintype.sum_bijective e he_bij _ _ (fun j => rfl)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hval : (e j).val = j.1 := by dsimp [e]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt j.2]
    rw [hval, ← cExp_nat_mul]
    congr 1; push_cast; ring
  rw [hsum_range]
  split_ifs with hd0
  · subst hd0
    simp [ZMod.val_zero, cExp_zero]
  · have hne1 : cExp ((d.val : ℝ) / (P : ℝ)) ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := (cExp_eq_one_iff_int _).mp h1
      have hdm : (d.val : ℝ) = (m : ℝ) * (P : ℝ) := by
        have hPr : (P : ℝ) ≠ 0 := by positivity
        field_simp [hPr] at hm; linarith
      have hd_lt : d.val < P := d.val_lt
      have hd_pos : 0 < d.val := by
        by_contra h0
        have hd0' : d.val = 0 := by omega
        exact hd0 (by rw [← ZMod.natCast_zmod_val d, hd0']; simp)
      have hm_gt0 : (0 : ℝ) < (m : ℝ) := by
        have hPr : (0 : ℝ) < (P : ℝ) := by positivity
        have hdr : (0 : ℝ) < (d.val : ℝ) := by exact_mod_cast hd_pos
        nlinarith
      have hm_lt1 : (m : ℝ) < 1 := by
        have hPr : (0 : ℝ) < (P : ℝ) := by positivity
        have hdr : (d.val : ℝ) < (P : ℝ) := by exact_mod_cast hd_lt
        nlinarith
      have hm1 : 1 ≤ m := by exact_mod_cast (show (0 : ℤ) < m by exact_mod_cast hm_gt0)
      have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith
    rw [geom_sum_eq hne1]
    have hpow1 : (cExp ((d.val : ℝ) / (P : ℝ))) ^ P = 1 := by
      rw [← cExp_nat_mul]
      have hPr : (P : ℝ) ≠ 0 := by positivity
      have heq : (P : ℝ) * ((d.val : ℝ) / (P : ℝ)) = ((d.val : ℤ) : ℝ) := by
        field_simp [hPr]; norm_cast
      rw [heq, cExp_int_eq_one]
    rw [hpow1, sub_self, zero_div]

private theorem fourier_inversion_zmod (P : ℕ) [NeZero P] (f : ZMod P → ℝ) (y : ℕ) :
    (f (y : ZMod P) : ℂ) =
      ∑ ξ : ZMod P, fourierCoeffMod P f ξ * cExp (((ξ.val * y : ℕ) : ℝ) / (P : ℝ)) := by
  have hPpos : 0 < P := NeZero.pos P
  have hPne : (P : ℂ) ≠ 0 := by exact_mod_cast hPpos.ne'
  unfold fourierCoeffMod
  have hexp : ∀ ξ : ZMod P,
      ((1 / (P : ℂ)) * ∑ x : ZMod P, (f x : ℂ) * cExp (-((ξ.val * x.val : ℕ) : ℝ) / (P : ℝ))) *
        cExp (((ξ.val * y : ℕ) : ℝ) / (P : ℝ)) =
      ∑ x : ZMod P, (f x : ℂ) * (1 / (P : ℂ)) *
        cExp (((ξ.val * (((y : ZMod P) - x).val) : ℕ) : ℝ) / (P : ℝ)) := by
    intro ξ
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hmul_c : cExp (-((ξ.val * x.val : ℕ) : ℝ) / (P : ℝ)) *
        cExp (((ξ.val * y : ℕ) : ℝ) / (P : ℝ)) =
        cExp (((ξ.val * ((y : ZMod P) - x).val : ℕ) : ℝ) / (P : ℝ)) := by
      rw [← cExp_add]
      set d : ZMod P := (y : ZMod P) - x
      have hmod : ((y : ℤ) - (x.val : ℤ)) ≡ (d.val : ℤ) [ZMOD (P : ℤ)] := by
        have h1 : (((y : ℤ) - (x.val : ℤ) : ℤ) : ZMod P) = ((d.val : ℤ) : ZMod P) := by
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        exact (ZMod.intCast_eq_intCast_iff _ _ _).mp h1
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod
      have hq' : (y : ℤ) - (x.val : ℤ) = (d.val : ℤ) - (P : ℤ) * q := by linarith
      have hdiff : -((ξ.val * x.val : ℕ) : ℝ) / (P : ℝ) + ((ξ.val * y : ℕ) : ℝ) / (P : ℝ) =
          ((ξ.val * d.val : ℕ) : ℝ) / (P : ℝ) + ((-(ξ.val : ℤ) * q : ℤ) : ℝ) := by
        have hPr : (P : ℝ) ≠ 0 := by exact_mod_cast hPpos.ne'
        have hqr : (y : ℝ) - (x.val : ℝ) = (d.val : ℝ) - (P : ℝ) * (q : ℝ) := by exact_mod_cast hq'
        field_simp [hPr]
        push_cast
        nlinarith
      rw [hdiff, cExp_add, cExp_int_eq_one, mul_one]
    calc (1 / (P : ℂ)) * ((f x : ℂ) * cExp (-((ξ.val * x.val : ℕ) : ℝ) / (P : ℝ)) *
          cExp (((ξ.val * y : ℕ) : ℝ) / (P : ℝ)))
        = (f x : ℂ) * (1 / (P : ℂ)) * (cExp (-((ξ.val * x.val : ℕ) : ℝ) / (P : ℝ)) *
          cExp (((ξ.val * y : ℕ) : ℝ) / (P : ℝ))) := by ring
      _ = (f x : ℂ) * (1 / (P : ℂ)) *
          cExp (((ξ.val * ((y : ZMod P) - x).val : ℕ) : ℝ) / (P : ℝ)) := by rw [hmul_c]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (y : ZMod P)]
  · rw [← Finset.mul_sum, sub_self, sum_cExp_zmod_eq]
    simp only [↓reduceIte]
    field_simp [hPne]
  · intro x _ hne
    rw [← Finset.mul_sum, sum_cExp_zmod_eq]
    have hsub : (y : ZMod P) - x ≠ 0 := sub_ne_zero.mpr hne.symm
    simp [hsub]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- **Pillar 1.1c — Exact Odd-Sampled Dirichlet-Kernel Fourier Identity (`single_period_increment_fourier_eq`):**
On `P = 3^{n+1}`, the ternary martingale property sets `d̂_n(ξ) = 0` for `3 ∣ ξ` and
`d̂_n(ξ) = ρ̂_{n+1}(ξ)` for `3 ∤ ξ`, yielding the exact odd-sampled Dirichlet-kernel formula for
`W_{k, n}`! -/
theorem single_period_increment_fourier_eq (k n : ℕ) :
    let P := 3 ^ (n + 1)
    let dMod : ZMod P → ℝ := fun z => syrDensityMod (n + 1) z - syrDensityMod n (coarseProj n 1 z)
    (∀ ξ : ZMod P, 3 ∣ ξ.val → fourierCoeffMod P dMod ξ = 0) ∧
    (∀ ξ : ZMod P, ¬ 3 ∣ ξ.val → fourierCoeffMod P dMod ξ = fourierCoeffMod P (syrDensityMod (n + 1)) ξ) ∧
    ((singlePeriodInc k n : ℂ) =
      (1 / (2 * (3 : ℂ) ^ k)) *
        ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod P => ¬ 3 ∣ ξ.val),
          fourierCoeffMod P (syrDensityMod (n + 1)) ξ *
            cExp ((ξ.val : ℝ) / (P : ℝ)) *
            ((1 - cExp (((2 * 3 ^ k * ξ.val : ℕ) : ℝ) / (P : ℝ))) /
             (1 - cExp (((2 * ξ.val : ℕ) : ℝ) / (P : ℝ))))) := by
  intro P dMod
  have : NeZero P := ⟨by positivity⟩
  have hPpos : 0 < P := by positivity
  have h3n_pos : 0 < 3 ^ n := by positivity
  -- Helper: every fiber of `coarseProj n 1` has `∑ dMod = 0`
  have hfiber_sum_zero : ∀ u : ZMod (3 ^ n),
      ∑ x ∈ Finset.univ.filter (fun x : ZMod P => coarseProj n 1 x = u), dMod x = 0 := by
    intro u
    have hproj := Collatz.Theory.syrLaw_proj n u
    have hcard : (Finset.univ.filter (fun x : ZMod P => coarseProj n 1 x = u)).card = 3 := by
      have hbi : Finset.univ.filter (fun x : ZMod P => coarseProj n 1 x = u) =
          (Finset.range 3).image (fun t => ((u.val + t * 3 ^ n : ℕ) : ZMod P)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hx
          have hmod : x.val % 3 ^ n = u.val := by
            have h1 : (x.val : ZMod (3 ^ n)) = u := by
              rw [← hx]; unfold coarseProj; conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
            have hv := congrArg ZMod.val h1; rwa [ZMod.val_natCast] at hv
          refine ⟨x.val / 3 ^ n, ?_, ?_⟩
          · have hxlt : x.val < 3 * 3 ^ n := by
              have h := x.val_lt; change x.val < 3 ^ (n + 1) at h; rw [pow_succ'] at h; exact h
            exact (Nat.div_lt_iff_lt_mul h3n_pos).mpr hxlt
          · have hdm := Nat.mod_add_div x.val (3 ^ n)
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
      have hlt1 : u.val + t₁ * 3 ^ n < P := by dsimp [P]; rw [pow_succ']; nlinarith
      have hlt2 : u.val + t₂ * 3 ^ n < P := by dsimp [P]; rw [pow_succ']; nlinarith
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
      nlinarith
    have hsum1 : ∑ x ∈ Finset.univ.filter (fun x : ZMod P => coarseProj n 1 x = u),
        syrDensityMod (n + 1) x = 3 * syrDensityMod n u := by
      unfold syrDensityMod
      rw [← Finset.mul_sum, pow_succ]
      have heq_law : ∑ x ∈ Finset.univ.filter (fun x : ZMod P => coarseProj n 1 x = u),
          Collatz.Theory.syrLaw (n + 1) x = Collatz.Theory.syrLaw n u := by
        rw [← hproj, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rfl
      rw [heq_law]; ring
    have hsum2 : ∑ x ∈ Finset.univ.filter (fun x : ZMod P => coarseProj n 1 x = u),
        syrDensityMod n (coarseProj n 1 x) = 3 * syrDensityMod n u := by
      calc ∑ x ∈ Finset.univ.filter (fun x : ZMod P => coarseProj n 1 x = u),
            syrDensityMod n (coarseProj n 1 x)
          = ∑ _x ∈ Finset.univ.filter (fun x : ZMod P => coarseProj n 1 x = u),
              syrDensityMod n u := Finset.sum_congr rfl fun x hx => congrArg _ (Finset.mem_filter.mp hx).2
        _ = 3 * syrDensityMod n u := by rw [Finset.sum_const, hcard]; norm_num
    dsimp [dMod]
    rw [Finset.sum_sub_distrib, hsum1, hsum2, sub_self]
  -- (1) `3 ∣ ξ.val → d̂_n(ξ) = 0`
  have hd_zero : ∀ ξ : ZMod P, 3 ∣ ξ.val → fourierCoeffMod P dMod ξ = 0 := by
    intro ξ ⟨q, hq⟩
    unfold fourierCoeffMod
    rw [← Finset.sum_fiberwise Finset.univ (coarseProj n 1)]
    have hfib0 : ∀ u : ZMod (3 ^ n),
        ∑ x ∈ Finset.univ.filter (fun x : ZMod P => coarseProj n 1 x = u),
          (dMod x : ℂ) * cExp (-((ξ.val * x.val : ℕ) : ℝ) / (P : ℝ)) = 0 := by
      intro u
      have hconst : ∀ x ∈ Finset.univ.filter (fun x : ZMod P => coarseProj n 1 x = u),
          cExp (-((ξ.val * x.val : ℕ) : ℝ) / (P : ℝ)) =
            cExp (-((q * u.val : ℕ) : ℝ) / ((3 ^ n : ℕ) : ℝ)) := by
        intro x hx
        have hxu := (Finset.mem_filter.mp hx).2
        have hmod : x.val % 3 ^ n = u.val := by
          have h1 : (x.val : ZMod (3 ^ n)) = u := by
            rw [← hxu]; unfold coarseProj; conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
          have hv := congrArg ZMod.val h1; rwa [ZMod.val_natCast] at hv
        set r := x.val / 3 ^ n
        have hdm : x.val = u.val + r * 3 ^ n := by
          have := Nat.mod_add_div x.val (3 ^ n); rw [hmod, mul_comm (3 ^ n)] at this; exact this.symm
        have hdiff : -((ξ.val * x.val : ℕ) : ℝ) / (P : ℝ) =
            -((q * u.val : ℕ) : ℝ) / ((3 ^ n : ℕ) : ℝ) + ((-(q * r : ℤ) : ℤ) : ℝ) := by
          have h3nr : ((3 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
          have hPr : (P : ℝ) = 3 * ((3 ^ n : ℕ) : ℝ) := by dsimp [P]; push_cast; rw [pow_succ']
          rw [hq, hdm, hPr]
          field_simp [h3nr]
          push_cast; ring
        rw [hdiff, cExp_add, cExp_int_eq_one, mul_one]
      calc ∑ x ∈ Finset.univ.filter (fun x : ZMod P => coarseProj n 1 x = u),
            (dMod x : ℂ) * cExp (-((ξ.val * x.val : ℕ) : ℝ) / (P : ℝ))
          = ∑ x ∈ Finset.univ.filter (fun x : ZMod P => coarseProj n 1 x = u),
              (dMod x : ℂ) * cExp (-((q * u.val : ℕ) : ℝ) / ((3 ^ n : ℕ) : ℝ)) :=
            Finset.sum_congr rfl fun x hx => by rw [hconst x hx]
        _ = (∑ x ∈ Finset.univ.filter (fun x : ZMod P => coarseProj n 1 x = u), (dMod x : ℂ)) *
              cExp (-((q * u.val : ℕ) : ℝ) / ((3 ^ n : ℕ) : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ = 0 := by
            have h0 : (∑ x ∈ Finset.univ.filter (fun x : ZMod P => coarseProj n 1 x = u), (dMod x : ℂ)) = 0 := by
              rw [← Complex.ofReal_sum, hfiber_sum_zero u, Complex.ofReal_zero]
            rw [h0, zero_mul]
    rw [Finset.sum_eq_zero fun u _ => hfib0 u, mul_zero]
  -- (2) `¬ 3 ∣ ξ.val → d̂_n(ξ) = ρ̂_{n+1}(ξ)`
  have hd_eq : ∀ ξ : ZMod P, ¬ 3 ∣ ξ.val →
      fourierCoeffMod P dMod ξ = fourierCoeffMod P (syrDensityMod (n + 1)) ξ := by
    intro ξ hnd
    have hcoarse0 : fourierCoeffMod P (fun x => syrDensityMod n (coarseProj n 1 x)) ξ = 0 := by
      unfold fourierCoeffMod
      rw [← Finset.sum_fiberwise Finset.univ (coarseProj n 1)]
      have hfib0 : ∀ u : ZMod (3 ^ n),
          ∑ x ∈ Finset.univ.filter (fun x : ZMod P => coarseProj n 1 x = u),
            ((syrDensityMod n (coarseProj n 1 x) : ℝ) : ℂ) *
              cExp (-((ξ.val * x.val : ℕ) : ℝ) / (P : ℝ)) = 0 := by
        intro u
        have hbi : Finset.univ.filter (fun x : ZMod P => coarseProj n 1 x = u) =
            (Finset.range 3).image (fun t => ((u.val + t * 3 ^ n : ℕ) : ZMod P)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
          constructor
          · intro hx
            have hmod : x.val % 3 ^ n = u.val := by
              have h1 : (x.val : ZMod (3 ^ n)) = u := by
                rw [← hx]; unfold coarseProj; conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
              have hv := congrArg ZMod.val h1; rwa [ZMod.val_natCast] at hv
            refine ⟨x.val / 3 ^ n, ?_, ?_⟩
            · have hxlt : x.val < 3 * 3 ^ n := by
                have h := x.val_lt; change x.val < 3 ^ (n + 1) at h; rw [pow_succ'] at h; exact h
              exact (Nat.div_lt_iff_lt_mul h3n_pos).mpr hxlt
            · have hdm := Nat.mod_add_div x.val (3 ^ n)
              rw [hmod, mul_comm (3 ^ n)] at hdm; rw [hdm, ZMod.natCast_zmod_val]
          · rintro ⟨t, _, rfl⟩
            unfold coarseProj; rw [map_natCast]
            have h0 : ((t * 3 ^ n : ℕ) : ZMod (3 ^ n)) = 0 := by
              rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
            rw [Nat.cast_add, h0, add_zero, ZMod.natCast_zmod_val]
        have hinj : Set.InjOn (fun t : ℕ => ((u.val + t * 3 ^ n : ℕ) : ZMod P)) (Finset.range 3 : Set ℕ) := by
          intro t₁ ht₁ t₂ ht₂ heq
          simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
          have hu_lt : u.val < 3 ^ n := u.val_lt
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt (by dsimp [P]; rw [pow_succ']; nlinarith),
              ZMod.val_natCast_of_lt (by dsimp [P]; rw [pow_succ']; nlinarith)] at hv
          nlinarith
        have hconst : ∑ x ∈ Finset.univ.filter (fun x : ZMod P => coarseProj n 1 x = u),
            ((syrDensityMod n (coarseProj n 1 x) : ℝ) : ℂ) *
              cExp (-((ξ.val * x.val : ℕ) : ℝ) / (P : ℝ)) =
            (syrDensityMod n u : ℂ) *
              ∑ x ∈ Finset.univ.filter (fun x : ZMod P => coarseProj n 1 x = u),
                cExp (-((ξ.val * x.val : ℕ) : ℝ) / (P : ℝ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
        rw [hconst, hbi, Finset.sum_image hinj]
        have hphase : ∑ t ∈ Finset.range 3,
            cExp (-((ξ.val * (((u.val + t * 3 ^ n : ℕ) : ZMod P).val) : ℕ) : ℝ) / (P : ℝ)) =
            cExp (-((ξ.val * u.val : ℕ) : ℝ) / (P : ℝ)) *
              ∑ t ∈ Finset.range 3, (cExp (-((ξ.val : ℝ) / 3))) ^ t := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht => ?_
          have hu_lt : u.val < 3 ^ n := u.val_lt
          have ht3 : t < 3 := Finset.mem_range.mp ht
          have hval : (((u.val + t * 3 ^ n : ℕ) : ZMod P).val) = u.val + t * 3 ^ n :=
            ZMod.val_natCast_of_lt (by dsimp [P]; rw [pow_succ']; nlinarith)
          rw [hval, ← cExp_nat_mul, ← cExp_add]
          congr 1
          have hPr : (P : ℝ) = 3 * ((3 ^ n : ℕ) : ℝ) := by dsimp [P]; push_cast; rw [pow_succ']
          have h3nr : ((3 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
          rw [hPr]; field_simp [h3nr]; push_cast; ring
        rw [hphase]
        have hne1 : cExp (-((ξ.val : ℝ) / 3)) ≠ 1 := by
          intro h1
          obtain ⟨m, hm⟩ := (cExp_eq_one_iff_int _).mp h1
          have h3m : -(ξ.val : ℤ) = 3 * m := by
            have : -(ξ.val : ℝ) = 3 * (m : ℝ) := by linarith
            exact_mod_cast this
          exact hnd ⟨(-m).toNat, by omega⟩
        have hgeom : ∑ t ∈ Finset.range 3, (cExp (-((ξ.val : ℝ) / 3))) ^ t = 0 := by
          rw [geom_sum_eq hne1, ← cExp_nat_mul]
          have h3 : ((3 : ℕ) : ℝ) * -((ξ.val : ℝ) / 3) = ((-(ξ.val : ℤ) : ℤ) : ℝ) := by push_cast; ring
          rw [h3, cExp_int_eq_one, sub_self, zero_div]
        rw [hgeom, mul_zero, mul_zero]
      rw [Finset.sum_eq_zero fun u _ => hfib0 u, mul_zero]
    have hlin : fourierCoeffMod P dMod ξ =
        fourierCoeffMod P (syrDensityMod (n + 1)) ξ -
        fourierCoeffMod P (fun x => syrDensityMod n (coarseProj n 1 x)) ξ := by
      unfold fourierCoeffMod dMod
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_; push_cast; ring
    rw [hlin, hcoarse0, sub_zero]
  -- (3) Sum Fourier inversion over `oddBelow (2 * 3 ^ k)` via `j ↦ 2 * j + 1`
  have hodd_eq : oddBelow (2 * 3 ^ k) = (Finset.range (3 ^ k)).image (fun j : ℕ => 2 * j + 1) := by
    ext y; simp only [oddBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hy, hodd⟩; exact ⟨y / 2, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, by omega⟩
  have h2j_inj : Set.InjOn (fun j : ℕ => 2 * j + 1) (Finset.range (3 ^ k) : Set ℕ) := by
    intro a _ b _ h; dsimp at h; omega
  have hW_c : (singlePeriodInc k n : ℂ) =
      (1 / (2 * (3 : ℂ) ^ k)) *
        ∑ j ∈ Finset.range (3 ^ k), (dMod ((2 * j + 1 : ℕ) : ZMod P) : ℂ) := by
    unfold singlePeriodInc
    push_cast
    congr 1
    rw [hodd_eq, Finset.sum_image h2j_inj]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [dMod, syrDensity]
    have hcast1 : ((2 * j + 1 : ℕ) : ZMod P) = 2 * (j : ZMod P) + 1 := by push_cast; rfl
    have hcast2 : ((2 * j + 1 : ℕ) : ZMod (3 ^ n)) = 2 * (j : ZMod (3 ^ n)) + 1 := by push_cast; rfl
    have hproj : coarseProj n 1 (2 * (j : ZMod P) + 1) = 2 * (j : ZMod (3 ^ n)) + 1 := by
      simp [map_add, map_mul, map_ofNat, map_one, map_natCast]
    rw [hcast1, hcast2, hproj, Complex.ofReal_sub]
  refine ⟨hd_zero, hd_eq, ?_⟩
  rw [hW_c]
  congr 1
  simp_rw [fourier_inversion_zmod P dMod]
  rw [Finset.sum_comm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ξ : ZMod P => ¬ 3 ∣ ξ.val)]
  have hdiv0 : ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod P => ¬ ¬ 3 ∣ ξ.val),
      ∑ j ∈ Finset.range (3 ^ k),
        fourierCoeffMod P dMod ξ * cExp (((ξ.val * (2 * j + 1) : ℕ) : ℝ) / (P : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun ξ hξ => ?_
    have h3 := not_not.mp (Finset.mem_filter.mp hξ).2
    rw [hd_zero ξ h3]
    simp
  rw [hdiv0, add_zero]
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  have hnd : ¬ 3 ∣ ξ.val := (Finset.mem_filter.mp hξ).2
  rw [hd_eq ξ hnd, ← Finset.mul_sum, mul_assoc]
  congr 1
  have hfactor : ∑ j ∈ Finset.range (3 ^ k),
      cExp (((ξ.val * (2 * j + 1) : ℕ) : ℝ) / (P : ℝ)) =
      cExp ((ξ.val : ℝ) / (P : ℝ)) *
        ∑ j ∈ Finset.range (3 ^ k), (cExp (((2 * ξ.val : ℕ) : ℝ) / (P : ℝ))) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← cExp_nat_mul, ← cExp_add]
    congr 1; push_cast; ring
  rw [hfactor]
  congr 1
  have hne1 : cExp (((2 * ξ.val : ℕ) : ℝ) / (P : ℝ)) ≠ 1 := by
    intro h1
    obtain ⟨m, hm⟩ := (cExp_eq_one_iff_int _).mp h1
    have hPr : (P : ℝ) ≠ 0 := by positivity
    have h2ξ : (2 * ξ.val : ℝ) = (m : ℝ) * (P : ℝ) := by
      have : ((2 * ξ.val : ℕ) : ℝ) = (m : ℝ) * (P : ℝ) := by field_simp [hPr] at hm; linarith
      simpa using this
    have h2ξz : (2 * ξ.val : ℤ) = m * (P : ℤ) := by exact_mod_cast h2ξ
    have h3dvdP : (3 : ℤ) ∣ (P : ℤ) := by
      have : 3 ∣ P := dvd_pow_self 3 (Nat.succ_ne_zero n)
      exact_mod_cast this
    have h3dvd : 3 ∣ 2 * ξ.val := by
      have h1' : (3 : ℤ) ∣ (2 * ξ.val : ℤ) := by rw [h2ξz]; exact dvd_mul_of_dvd_right h3dvdP m
      exact_mod_cast h1'
    exact hnd ((show Nat.Coprime 3 2 by decide).dvd_of_dvd_mul_left h3dvd)
  rw [geom_sum_eq hne1]
  have hpow : (cExp (((2 * ξ.val : ℕ) : ℝ) / (P : ℝ))) ^ (3 ^ k) =
      cExp (((2 * 3 ^ k * ξ.val : ℕ) : ℝ) / (P : ℝ)) := by
    rw [← cExp_nat_mul]
    congr 1; push_cast; ring
  rw [hpow]
  have hneg : (cExp (((2 * 3 ^ k * ξ.val : ℕ) : ℝ) / (P : ℝ)) - 1) /
      (cExp (((2 * ξ.val : ℕ) : ℝ) / (P : ℝ)) - 1) =
      (1 - cExp (((2 * 3 ^ k * ξ.val : ℕ) : ℝ) / (P : ℝ))) /
      (1 - cExp (((2 * ξ.val : ℕ) : ℝ) / (P : ℝ))) := by
    have hden1 : cExp (((2 * ξ.val : ℕ) : ℝ) / (P : ℝ)) - 1 ≠ 0 := sub_ne_zero.mpr hne1
    have hden2 : 1 - cExp (((2 * ξ.val : ℕ) : ℝ) / (P : ℝ)) ≠ 0 := sub_ne_zero.mpr hne1.symm
    field_simp [hden1, hden2]; ring
  exact hneg

end Pillar1ASinglePeriodIdentities

/-! ## Section 2: Pillar 1B — Certified Infinite-Depth Enclosures (`Δ_0, Δ_1, Δ_2 < 0`) -/

section Pillar1BCertifiedEnclosures

/-- Certified rational upper bound `Real.log (4 / 3) < 2877 / 10000` via the 5-term Taylor lower
bound on `Real.exp (2877 / 10000)`. -/
private theorem log_four_thirds_lt_certified : Real.log (4 / 3 : ℝ) < 2877 / 10000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2877 / 10000 by norm_num) 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  norm_num at hsum ⊢
  linarith

/-- Finite-set harmonic defect inequality from Wave 35A's `global_harmonic_conservation`:
for any finite set `S` of odd integers, `∑_{y ∈ S} h(y) / (y (3y + 1)) ≤ (1 / 2) log(4 / 3)`. -/
private theorem finset_harmonicDefect_le_half_log (S : Finset ℕ) (hS : ∀ y ∈ S, y % 2 = 1) :
    ∑ y ∈ S, syrRecipLimit y / (3 * (y : ℝ) + 1) ≤ (1 / 2 : ℝ) * Real.log (4 / 3) := by
  have hcons := global_harmonic_conservation
  have hdiv_nn : 0 ≤ ∑' B : DivComp, divFlux B := tsum_nonneg fun B => (divFlux_pos B).le
  have hlim_le : harmonicDefectLim ≤ (1 / 2 : ℝ) * Real.log (4 / 3) := by linarith
  have h1sub : ∀ y : ℕ, 1 - rDisc y = 1 / (3 * (y : ℝ) + 1) := fun y => by
    unfold rDisc; field_simp [show (3 * (y : ℝ) + 1) ≠ 0 by positivity]; ring
  have hlamLim_eq : ∀ y : ℕ, lambdaLim y = if y % 2 = 1 then syrRecipLimit y / (3 * (y : ℝ) + 1) else 0 := fun y => by
    unfold lambdaLim syrRecipLimit; rw [h1sub]; split_ifs <;> ring
  have hlamStep_eq : ∀ n y : ℕ, lambdaStep n y = if y % 2 = 1 then syrRecip n y / (3 * (y : ℝ) + 1) else 0 := fun n y => by
    unfold lambdaStep syrRecip; rw [h1sub]; split_ifs <;> ring
  have hnn : ∀ y, 0 ≤ lambdaLim y := fun y => by
    rw [hlamLim_eq]; split_ifs with hy
    · unfold syrRecipLimit; simp only [hy, ↓reduceIte]
      exact div_nonneg (div_nonneg (syracuse_density_pointwise_limit_exists.1 y hy).2 (Nat.cast_nonneg y)) (by positivity)
    · exact le_rfl
  have hsumm : Summable lambdaLim := by
    have hbdd : ∀ N : ℕ, ∑ y ∈ Finset.range N, lambdaLim y ≤ (1 / 2 : ℝ) * Real.log (4 / 3) := by
      intro N
      have htend : Tendsto (fun n : ℕ => ∑ y ∈ Finset.range N, lambdaStep n y) atTop
          (nhds (∑ y ∈ Finset.range N, lambdaLim y)) := by
        induction N with
        | zero => simp
        | succ N ih =>
          simp_rw [Finset.sum_range_succ]
          refine ih.add ?_
          simp_rw [hlamStep_eq, hlamLim_eq]
          by_cases hN : N % 2 = 1
          · simp only [hN, ↓reduceIte, syrRecip, syrRecipLimit]
            exact ((syracuse_density_pointwise_limit_exists.1 N hN).1.div_const _).div_const _
          · simp [hN]
      have hle_n : ∀ n : ℕ, ∑ y ∈ Finset.range N, lambdaStep n y ≤ harmonicDefectSum n := by
        intro n
        unfold harmonicDefectSum
        have hstep_sum : Summable (lambdaStep n) := by
          have h2n := syrDensity_le_two_pow n
          have hsq : Summable (fun y : ℕ => (2 : ℝ) ^ n * ((1 : ℝ) / (y : ℝ) ^ 2)) :=
            (by simp [Real.summable_nat_pow_inv] : Summable (fun y : ℕ => (1 : ℝ) / (y : ℝ) ^ 2)).mul_left _
          refine hsq.of_nonneg_of_le (fun y => ?_) (fun y => ?_)
          · rw [hlamStep_eq]; split_ifs with hy
            · unfold syrRecip; simp only [hy, ↓reduceIte]
              exact div_nonneg (div_nonneg (syrDensity_nonneg n y) (Nat.cast_nonneg y)) (by positivity)
            · exact le_rfl
          · rw [hlamStep_eq]; split_ifs with hy
            · unfold syrRecip; simp only [hy, ↓reduceIte, div_div]
              have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (show 1 ≤ y by omega)
              calc syrDensity n y / ((y : ℝ) * (3 * (y : ℝ) + 1))
                  ≤ (2 : ℝ) ^ n / ((y : ℝ) * (3 * (y : ℝ) + 1)) :=
                    div_le_div_of_nonneg_right (h2n y) (by positivity)
                _ = (2 : ℝ) ^ n * (1 / ((y : ℝ) * (3 * (y : ℝ) + 1))) := by ring
                _ ≤ (2 : ℝ) ^ n * (1 / (y : ℝ) ^ 2) :=
                    mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (by nlinarith)) (by positivity)
            · positivity
        exact hstep_sum.sum_le_tsum (Finset.range N) fun y _ => by
          rw [hlamStep_eq]; split_ifs with hy
          · unfold syrRecip; simp only [hy, ↓reduceIte]
            exact div_nonneg (div_nonneg (syrDensity_nonneg n y) (Nat.cast_nonneg y)) (by positivity)
          · exact le_rfl
      have hle_lim : ∑ y ∈ Finset.range N, lambdaLim y ≤ harmonicDefectLim :=
        le_of_tendsto_of_tendsto htend harmonicDefectSum_tendsto (Eventually.of_forall hle_n)
      exact hle_lim.trans hlim_le
    exact summable_of_sum_range_le hnn hbdd
  have hsum_le : ∑ y ∈ S, lambdaLim y ≤ harmonicDefectLim :=
    hsumm.sum_le_tsum S fun y _ => hnn y
  refine (le_of_eq ?_).trans (hsum_le.trans hlim_le)
  refine Finset.sum_congr rfl fun y hy => ?_
  have hyo := hS y hy
  rw [hlamLim_eq]; simp [hyo]

/-- Nonnegativity of incoming stationary flow into `y` from outside any finite set `F` of preimages:
if every `x ∈ F` is odd with `syr x = y`, then `∑_{x ∈ F} r(x) H(x) ≤ H(y)`. -/
private theorem stationary_inflow_nonneg {y : ℕ} (hyo : y % 2 = 1) (F : Finset ℕ)
    (hF : ∀ x ∈ F, x % 2 = 1 ∧ syr x = y) :
    ∑ x ∈ F, rDisc x * syrRecipLimit x ≤ syrRecipLimit y := by
  have hfp := syrRecipLimit_fixed_point hyo
  have hle := hfp.summable.sum_le_tsum F fun x _ => by
    split_ifs with hx
    · refine mul_nonneg (rDisc_nonneg_39a x) ?_
      unfold syrRecipLimit; simp only [hx.1, ↓reduceIte]
      exact div_nonneg (syracuse_density_pointwise_limit_exists.1 x hx.1).2 (Nat.cast_nonneg x)
    · exact le_rfl
  rw [hfp.tsum_eq] at hle
  refine (le_of_eq ?_).trans hle
  refine Finset.sum_congr rfl fun x hx => ?_
  simp [hF x hx]

/-- Strict universal lower bound `-1 / 2 < periodExcess k` for EVERY `k : ℕ`. -/
theorem periodExcess_gt_neg_half (k : ℕ) : -(1 / 2 : ℝ) < periodExcess k := by
  unfold periodExcess
  rw [Finset.sum_sub_distrib, mul_sub, initial_period_syrDensity_mean_eq_half k]
  obtain ⟨β, hβ_pos, hβ_floor⟩ := syracuse_density_pointwise_limit_exists.2.2
  have h1_mem : 1 ∈ oddBelow (2 * 3 ^ k) := by
    have h3 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide⟩
  have hsum_ge : β ≤ ∑ y ∈ oddBelow (2 * 3 ^ k), syrLimit y := by
    have h1 := hβ_floor 1 (by decide) (by decide)
    exact h1.trans (Finset.single_le_sum
      (fun y hy => (syracuse_density_pointwise_limit_exists.1 y (Finset.mem_filter.mp hy).2).2) h1_mem)
  have hpos : 0 < (1 / (2 * (3 : ℝ) ^ k)) * ∑ y ∈ oddBelow (2 * 3 ^ k), syrLimit y :=
    mul_pos (by positivity) (hβ_pos.trans_le hsum_ge)
  linarith

/-- **Pillar 1.2 — Certified Infinite-Depth Enclosures (`period_excess_certified_neg_0_1_2`):**
Using Wave 35A's global harmonic conservation `∑'_{y odd} h(y)/(y(3y+1)) ≤ (1/2) log(4/3)`
and the exact forward-closed entrance maxima `4`, `35/4`, and `27041/512` for `X = 2, 6, 18`:
- `-1/2 < Δ_0 < -21/100`,
- `-1/2 < Δ_1 < -29/100`,
- `-1/2 < Δ_2 < -7/100`. -/
theorem period_excess_certified_neg_0_1_2 :
    (-(1 / 2 : ℝ) < periodExcess 0 ∧ periodExcess 0 < -(21 / 100 : ℝ)) ∧
    (-(1 / 2 : ℝ) < periodExcess 1 ∧ periodExcess 1 < -(29 / 100 : ℝ)) ∧
    (-(1 / 2 : ℝ) < periodExcess 2 ∧ periodExcess 2 < -(7 / 100 : ℝ)) := by
  have hlog : Real.log (4 / 3 : ℝ) < 2877 / 10000 := log_four_thirds_lt_certified
  -- Exact Syracuse transitions on the forward-closed chain `7 → 11 → 17 → 13 → 5 → 1 → 1`
  have hs1 : syr 1 = 1 := syr_eq_of_mul_39a (v := 2) (by decide) (by decide)
  have hs5 : syr 5 = 1 := syr_eq_of_mul_39a (v := 4) (by decide) (by decide)
  have hs13 : syr 13 = 5 := syr_eq_of_mul_39a (v := 3) (by decide) (by decide)
  have hs17 : syr 17 = 13 := syr_eq_of_mul_39a (v := 2) (by decide) (by decide)
  have hs11 : syr 11 = 17 := syr_eq_of_mul_39a (v := 1) (by decide) (by decide)
  have hs7 : syr 7 = 11 := syr_eq_of_mul_39a (v := 1) (by decide) (by decide)
  -- Express `syrLimit y = y * H(y)` on odd integers and `syrLimit y = 0` on multiples of `3`
  have hH_mul : ∀ y : ℕ, y % 2 = 1 → syrLimit y = (y : ℝ) * syrRecipLimit y := fun y hy => by
    unfold syrRecipLimit; simp only [hy, ↓reduceIte]
    have hy0 : (y : ℝ) ≠ 0 := by exact_mod_cast (show y ≠ 0 by omega)
    field_simp [hy0]
  have hH_nn : ∀ y : ℕ, 0 ≤ syrRecipLimit y := fun y => by
    unfold syrRecipLimit; split_ifs with hy
    · exact div_nonneg (syracuse_density_pointwise_limit_exists.1 y hy).2 (Nat.cast_nonneg y)
    · exact le_rfl
  have h3_zero : syrLimit 3 = 0 := syracuse_density_pointwise_limit_exists.2.1 3 (by decide) (by decide)
  have h9_zero : syrLimit 9 = 0 := syracuse_density_pointwise_limit_exists.2.1 9 (by decide) (by decide)
  have h15_zero : syrLimit 15 = 0 := syracuse_density_pointwise_limit_exists.2.1 15 (by decide) (by decide)
  -- Exact stationary inflow nonnegativity inequalities on `{1, 5, 7, 11, 13, 17}`
  set H1 := syrRecipLimit 1
  set H5 := syrRecipLimit 5
  set H7 := syrRecipLimit 7
  set H11 := syrRecipLimit 11
  set H13 := syrRecipLimit 13
  set H17 := syrRecipLimit 17
  have hi7 : 0 ≤ H7 := hH_nn 7
  have hi11 : 0 ≤ H11 - (21 / 22 : ℝ) * H7 := by
    have h := stationary_inflow_nonneg (y := 11) (by decide) {7} (by simp [hs7])
    simp only [Finset.sum_singleton, rDisc] at h; norm_num at h; linarith
  have hi17 : 0 ≤ H17 - (33 / 34 : ℝ) * H11 := by
    have h := stationary_inflow_nonneg (y := 17) (by decide) {11} (by simp [hs11])
    simp only [Finset.sum_singleton, rDisc] at h; norm_num at h; linarith
  have hi13 : 0 ≤ H13 - (51 / 52 : ℝ) * H17 := by
    have h := stationary_inflow_nonneg (y := 13) (by decide) {17} (by simp [hs17])
    simp only [Finset.sum_singleton, rDisc] at h; norm_num at h; linarith
  have hi5 : 0 ≤ H5 - (39 / 40 : ℝ) * H13 := by
    have h := stationary_inflow_nonneg (y := 5) (by decide) {13} (by simp [hs13])
    simp only [Finset.sum_singleton, rDisc] at h; norm_num at h; linarith
  have hi5_raw : 0 ≤ H5 := hH_nn 5
  have hi1 : 0 ≤ (1 / 4 : ℝ) * H1 - (15 / 16 : ℝ) * H5 := by
    have h := stationary_inflow_nonneg (y := 1) (by decide) {1, 5} (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [hs1, hs5])
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 5)] at h
    simp only [rDisc] at h; norm_num at h; linarith
  -- (k = 0): `X = 2`, `oddBelow 2 = {1}`, entrance max `4`
  have hk0 : periodExcess 0 < -(21 / 100 : ℝ) := by
    have hdef := finset_harmonicDefect_le_half_log {1} (by simp)
    simp only [Finset.sum_singleton] at hdef; norm_num at hdef
    have hset : oddBelow (2 * 3 ^ 0) = {1} := by decide
    unfold periodExcess
    rw [Finset.sum_sub_distrib, mul_sub, initial_period_syrDensity_mean_eq_half 0, hset,
      Finset.sum_singleton, hH_mul 1 (by decide)]
    norm_num; linarith
  -- (k = 1): `X = 6`, `oddBelow 6 = {1, 3, 5}`, entrance max `35 / 4`
  have hk1 : periodExcess 1 < -(29 / 100 : ℝ) := by
    have hdef := finset_harmonicDefect_le_half_log {1, 5} (by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> decide)
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 5)] at hdef; norm_num at hdef
    have hset : oddBelow (2 * 3 ^ 1) = {1, 3, 5} := by decide
    have hsum_id : H1 + 5 * H5 = 4 * ((1 / 4 : ℝ) * H1 - (15 / 16 : ℝ) * H5) + (35 / 4 : ℝ) * H5 := by ring
    have hsum_le : H1 + 5 * H5 ≤ (35 / 4 : ℝ) * (H1 / 4 + H5 / 16) := by
      have htel : ((1 / 4 : ℝ) * H1 - (15 / 16 : ℝ) * H5) + H5 = H1 / 4 + H5 / 16 := by ring
      nlinarith
    unfold periodExcess
    rw [Finset.sum_sub_distrib, mul_sub, initial_period_syrDensity_mean_eq_half 1, hset]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      h3_zero, hH_mul 1 (by decide), hH_mul 5 (by decide)]
    norm_num at hsum_le ⊢
    nlinarith
  -- (k = 2): `X = 18`, `oddBelow 18 = {1, 3, 5, 7, 9, 11, 13, 15, 17}`, entrance max `27041 / 512`
  have hk2 : periodExcess 2 < -(7 / 100 : ℝ) := by
    have hdef := finset_harmonicDefect_le_half_log {1, 5, 7, 11, 13, 17} (by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hdef
    norm_num at hdef
    have hset : oddBelow (2 * 3 ^ 2) = {1, 3, 5, 7, 9, 11, 13, 15, 17} := by decide
    -- Exact algebraic entrance-flow expansion on `{1, 5, 13, 17, 11, 7}`:
    set e1 := (1 / 4 : ℝ) * H1 - (15 / 16 : ℝ) * H5
    set e5 := H5 - (39 / 40 : ℝ) * H13
    set e13 := H13 - (51 / 52 : ℝ) * H17
    set e17 := H17 - (33 / 34 : ℝ) * H11
    set e11 := H11 - (21 / 22 : ℝ) * H7
    set e7 := H7
    have hexp : H1 + 5 * H5 + 7 * H7 + 11 * H11 + 13 * H13 + 17 * H17 =
        4 * e1 + (35 / 4 : ℝ) * e5 + (689 / 32 : ℝ) * e13 + (4879 / 128 : ℝ) * e17 +
          (12287 / 256 : ℝ) * e11 + (27041 / 512 : ℝ) * e7 := by
      dsimp only [e1, e5, e13, e17, e11, e7]; ring
    have htel : e1 + e5 + e13 + e17 + e11 + e7 =
        H1 / 4 + H5 / 16 + H7 / 22 + H11 / 34 + H13 / 40 + H17 / 52 := by
      dsimp only [e1, e5, e13, e17, e11, e7]; ring
    have hsum_le : H1 + 5 * H5 + 7 * H7 + 11 * H11 + 13 * H13 + 17 * H17 ≤
        (27041 / 512 : ℝ) * (H1 / 4 + H5 / 16 + H7 / 22 + H11 / 34 + H13 / 40 + H17 / 52) := by
      rw [hexp, ← htel]
      nlinarith [hi1, hi5, hi13, hi17, hi11, hi7]
    unfold periodExcess
    rw [Finset.sum_sub_distrib, mul_sub, initial_period_syrDensity_mean_eq_half 2, hset]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [h3_zero, h9_zero, h15_zero,
      hH_mul 1 (by decide), hH_mul 5 (by decide), hH_mul 7 (by decide),
      hH_mul 11 (by decide), hH_mul 13 (by decide), hH_mul 17 (by decide)]
    norm_num at hsum_le ⊢
    nlinarith
  exact ⟨⟨periodExcess_gt_neg_half 0, hk0⟩,
         ⟨periodExcess_gt_neg_half 1, hk1⟩,
         ⟨periodExcess_gt_neg_half 2, hk2⟩⟩

end Pillar1BCertifiedEnclosures

/-! ## Section 3: Pillar 1C — Test-18 Martingale Countermodel Exponential Blowup (`Δ̃_k ≳ k 2^{k/3}`) -/

section Pillar1CTest18Blowup

private lemma martBump_periodic_39a (n y x : ℕ) : martBump n y (x + 3 ^ (n + 1)) = martBump n y x := by
  unfold martBump
  have h1 : (x + 3 ^ (n + 1)) % 3 ^ (n + 1) = x % 3 ^ (n + 1) := Nat.add_mod_right x _
  have h2 : (x + 3 ^ (n + 1)) % 3 ^ n = x % 3 ^ n := by
    rw [pow_succ', show x + 3 * 3 ^ n = x + 3 ^ n * 3 by ring, Nat.add_mul_mod_self_left]
  simp only [h1, h2]

private lemma martBump_martingale_sum_39a (n y x : ℕ) :
    martBump n y x + martBump n y (x + 3 ^ n) + martBump n y (x + 2 * 3 ^ n) = 0 := by
  unfold martBump
  have hmod1 : (x + 3 ^ n) % 3 ^ n = x % 3 ^ n := Nat.add_mod_right x (3 ^ n)
  have hmod2 : (x + 2 * 3 ^ n) % 3 ^ n = x % 3 ^ n := by
    rw [show x + 2 * 3 ^ n = x + 3 ^ n * 2 by ring, Nat.add_mul_mod_self_left]
  rw [hmod1, hmod2]
  by_cases hbase : x % 3 ^ n = y % 3 ^ n
  · set Q := 3 ^ n
    have hQpos : 0 < Q := by positivity
    have hxlt : x % (3 * Q) / Q < 3 := Nat.div_lt_of_lt_mul (by have := Nat.mod_lt x (show 0 < 3 * Q by omega); omega)
    have hylt : y % (3 * Q) / Q < 3 := Nat.div_lt_of_lt_mul (by have := Nat.mod_lt y (show 0 < 3 * Q by omega); omega)
    have h3eq : 3 ^ (n + 1) = 3 * Q := by dsimp [Q]; rw [pow_succ']
    rw [h3eq]
    have hx_sub : (x % (3 * Q)) % Q = x % Q := Nat.mod_mod_of_dvd x ⟨3, by ring⟩
    have hy_sub : (y % (3 * Q)) % Q = y % Q := Nat.mod_mod_of_dvd y ⟨3, by ring⟩
    have hdecomp : ∀ a : ℕ, (x + a * Q) % (3 * Q) = ((x % (3 * Q) / Q + a) % 3) * Q + x % Q := by
      intro a
      have hx1 : x % (3 * Q) = (x % (3 * Q) / Q) * Q + x % Q := by
        have := Nat.div_add_mod (x % (3 * Q)) Q; rw [hx_sub, mul_comm Q] at this; exact this.symm
      have h1 : (x + a * Q) % (3 * Q) = (x % (3 * Q) + a * Q) % (3 * Q) := by
        conv_lhs => rw [← Nat.div_add_mod x (3 * Q)]
        rw [add_assoc, mul_comm (3 * Q), Nat.mul_add_mod_self_right]
      rw [h1]
      conv_lhs => rw [hx1]
      have h2 : (x % (3 * Q) / Q) * Q + x % Q + a * Q =
          ((x % (3 * Q) / Q + a) / 3) * (3 * Q) + (((x % (3 * Q) / Q + a) % 3) * Q + x % Q) := by
        have hdm := Nat.div_add_mod (x % (3 * Q) / Q + a) 3
        nlinarith
      rw [h2, add_comm (((x % (3 * Q) / Q + a) / 3) * (3 * Q)), Nat.add_mul_mod_self_right]
      have hlt : ((x % (3 * Q) / Q + a) % 3) * Q + x % Q < 3 * Q := by
        have hm3 : (x % (3 * Q) / Q + a) % 3 ≤ 2 := by omega
        have hxq : x % Q < Q := Nat.mod_lt x hQpos
        nlinarith
      exact Nat.mod_eq_of_lt hlt
    have hy1 : y % (3 * Q) = (y % (3 * Q) / Q) * Q + y % Q := by
      have := Nat.div_add_mod (y % (3 * Q)) Q; rw [hy_sub, mul_comm Q] at this; exact this.symm
    have h0 := hdecomp 0; simp only [zero_mul, add_zero] at h0
    have h1 := hdecomp 1; simp only [one_mul] at h1
    have h2 := hdecomp 2
    rw [h0, h1, h2, hy1]
    simp only [hbase, ↓reduceIte]
    set qx := x % (3 * Q) / Q
    set qy := y % (3 * Q) / Q
    have heq_iff : ∀ c : ℕ, (c * Q + y % Q = qy * Q + y % Q) ↔ c = qy := fun c => by
      constructor
      · intro h; exact Nat.eq_of_mul_eq_mul_right hQpos (by omega)
      · intro h; rw [h]
    simp only [heq_iff]
    interval_cases qx <;> interval_cases qy <;> norm_num
  · have hne : ∀ a : ℕ, (x + a * 3 ^ n) % 3 ^ (n + 1) ≠ y % 3 ^ (n + 1) := by
      intro a heq
      apply hbase
      have h1 : (x + a * 3 ^ n) % 3 ^ n = x % 3 ^ n := by
        rw [show x + a * 3 ^ n = x + 3 ^ n * a by ring, Nat.add_mul_mod_self_left]
      rw [← h1, ← Nat.mod_mod_of_dvd (x + a * 3 ^ n) (pow_dvd_pow 3 (Nat.le_succ n)),
        heq, Nat.mod_mod_of_dvd y (pow_dvd_pow 3 (Nat.le_succ n))]
    have h0 := hne 0; simp only [zero_mul, add_zero] at h0
    have h1 := hne 1; simp only [one_mul] at h1
    have h2 := hne 2
    simp [hbase, h0, h1, h2]

private lemma martBump_sum_range_39a (n y : ℕ) :
    ∑ x ∈ Finset.range (3 ^ (n + 1)), martBump n y x = 0 := by
  have h3 : 3 ^ (n + 1) = 3 ^ n + 3 ^ n + 3 ^ n := by rw [pow_succ]; ring
  rw [h3, Finset.sum_range_add, Finset.sum_range_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r _ => ?_
  have h1 : 3 ^ n + r = r + 3 ^ n := by ring
  have h2 : 3 ^ n + 3 ^ n + r = r + 2 * 3 ^ n := by ring
  rw [h1, h2]
  exact martBump_martingale_sum_39a n y r

private lemma martBump_zero_of_mod_ne_39a {n y x : ℕ} (hne : x % 3 ^ n ≠ y % 3 ^ n) :
    martBump n y x = 0 := by
  have hne1 : x % 3 ^ (n + 1) ≠ y % 3 ^ (n + 1) := fun h => hne <| by
    rw [← Nat.mod_mod_of_dvd x (pow_dvd_pow 3 (Nat.le_succ n)),
        ← Nat.mod_mod_of_dvd y (pow_dvd_pow 3 (Nat.le_succ n)), h]
  unfold martBump; simp [hne, hne1]

private lemma martBump_abs_le_one_39a (n y x : ℕ) : |martBump n y x| ≤ 1 := by
  unfold martBump; split_ifs <;> norm_num

private lemma martBump_add_nonneg_39a {n y : ℕ} {f : ℕ → ℝ} {a : ℝ}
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

private lemma bumpHarmPeriod_bounds_39a (n y m : ℕ) (hy0 : 0 < y) :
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
  have h1 : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha hab
  have h2 : 1 / c < 1 / a := one_div_lt_one_div_of_lt ha (hab.trans hbc)
  have h3 : 1 / d < 1 / b := one_div_lt_one_div_of_lt (ha.trans hab) (hbc.trans hcd)
  have h4 : 1 / d < 1 / c := one_div_lt_one_div_of_lt (ha.trans (hab.trans hbc)) hcd
  have hb' : (1 / 2 : ℝ) / b = (1 / 2 : ℝ) * (1 / b) := by ring
  have hc' : (1 / 2 : ℝ) / c = (1 / 2 : ℝ) * (1 / c) := by ring
  constructor <;> linarith

private lemma summable_bumpHarmPeriod_39a (n y : ℕ) (hy0 : 0 < y) :
    Summable (bumpHarmPeriod n y) := by
  have htele : HasSum (fun m : ℕ =>
      1 / ((y + 6 * 3 ^ n * m : ℕ) : ℝ) - 1 / ((y + 6 * 3 ^ n * (m + 1) : ℕ) : ℝ))
      (1 / (y : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ M : ℕ, ∑ m ∈ Finset.range M,
          (1 / ((y + 6 * 3 ^ n * m : ℕ) : ℝ) - 1 / ((y + 6 * 3 ^ n * (m + 1) : ℕ) : ℝ)) =
          1 / (y : ℝ) - 1 / ((y + 6 * 3 ^ n * M : ℕ) : ℝ) := by
        intro M; induction M with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ih]; ring
      simp_rw [hpart]
      have hzero : Tendsto (fun M : ℕ => 1 / ((y + 6 * 3 ^ n * M : ℕ) : ℝ)) atTop (nhds 0) := by
        refine squeeze_zero (fun M => by positivity) (fun M => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
        have hle : (M : ℝ) + 1 ≤ ((y + 6 * 3 ^ n * M : ℕ) : ℝ) := by
          have h3 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
          have hnat : M + 1 ≤ y + 6 * 3 ^ n * M := by nlinarith
          exact_mod_cast hnat
        exact one_div_le_one_div_of_le (by positivity) hle
      simpa using tendsto_const_nhds.sub hzero
    · intro m
      have hlt : ((y + 6 * 3 ^ n * m : ℕ) : ℝ) ≤ ((y + 6 * 3 ^ n * (m + 1) : ℕ) : ℝ) := by
        exact_mod_cast (show y + 6 * 3 ^ n * m ≤ y + 6 * 3 ^ n * (m + 1) by rw [Nat.mul_succ]; omega)
      linarith [one_div_le_one_div_of_le (show (0 : ℝ) < ((y + 6 * 3 ^ n * m : ℕ) : ℝ) by positivity) hlt]
  exact Summable.of_nonneg_of_le (fun m => (bumpHarmPeriod_bounds_39a n y m hy0).1.le)
    (fun m => (bumpHarmPeriod_bounds_39a n y m hy0).2) htele.summable

private lemma bumpHarm_bounds_39a (n y : ℕ) (hy0 : 0 < y) (hylt : y < 3 ^ n) :
    2 / (3 * (y : ℝ)) ≤ bumpHarm n y ∧ bumpHarm n y ≤ 1 / (y : ℝ) := by
  have hs := summable_bumpHarmPeriod_39a n y hy0
  constructor
  · have h0 : bumpHarmPeriod n y 0 ≤ bumpHarm n y :=
      hs.le_tsum 0 fun m _ => (bumpHarmPeriod_bounds_39a n y m hy0).1.le
    have hcalc : 2 / (3 * (y : ℝ)) ≤ bumpHarmPeriod n y 0 := by
      unfold bumpHarmPeriod; simp only [mul_zero, add_zero]
      have hyr : (0 : ℝ) < (y : ℝ) := by positivity
      have h1 : (1 / 2 : ℝ) / ((y + 4 * 3 ^ n : ℕ) : ℝ) ≤ (1 / 2 : ℝ) / ((y + 2 * 3 ^ n : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (by exact_mod_cast (show y + 2 * 3 ^ n ≤ y + 4 * 3 ^ n by omega))
      have h2 : 1 / ((y + 2 * 3 ^ n : ℕ) : ℝ) ≤ 1 / (3 * (y : ℝ)) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast (show 3 * y ≤ y + 2 * 3 ^ n by omega))
      have h3 : (1 / 2 : ℝ) / ((y + 2 * 3 ^ n : ℕ) : ℝ) + (1 / 2 : ℝ) / ((y + 2 * 3 ^ n : ℕ) : ℝ) =
          1 / ((y + 2 * 3 ^ n : ℕ) : ℝ) := by ring
      have h4 : 1 / (y : ℝ) - 1 / (3 * (y : ℝ)) = 2 / (3 * (y : ℝ)) := by field_simp [hyr.ne']; ring
      linarith
    exact hcalc.trans h0
  · refine hs.tsum_le_of_sum_range_le fun M => ?_
    calc ∑ m ∈ Finset.range M, bumpHarmPeriod n y m
        ≤ ∑ m ∈ Finset.range M,
            (1 / ((y + 6 * 3 ^ n * m : ℕ) : ℝ) - 1 / ((y + 6 * 3 ^ n * (m + 1) : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun m _ => (bumpHarmPeriod_bounds_39a n y m hy0).2
      _ = 1 / (y : ℝ) - 1 / ((y + 6 * 3 ^ n * M : ℕ) : ℝ) := by
          induction M with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring
      _ ≤ 1 / (y : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / ((y + 6 * 3 ^ n * M : ℕ) : ℝ) by positivity]

private lemma summable_martBump_defect_39a (n y : ℕ) :
    Summable (fun x : ℕ => if x % 2 = 1 then martBump n y x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0) := by
  have hsq : Summable (fun x : ℕ => (1 : ℝ) / ((x : ℝ) ^ 2)) := by simp [Real.summable_nat_pow_inv]
  refine Summable.of_norm_bounded hsq fun x => ?_
  split_ifs with hx
  · have hx0 : 1 ≤ x := by omega
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (x : ℝ) * (3 * (x : ℝ) + 1))]
    calc |martBump n y x| / ((x : ℝ) * (3 * (x : ℝ) + 1))
        ≤ 1 / ((x : ℝ) * (3 * (x : ℝ) + 1)) := div_le_div_of_nonneg_right (martBump_abs_le_one_39a n y x) (by positivity)
      _ ≤ 1 / (x : ℝ) ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · rw [norm_zero]; positivity

private lemma bumpDefect_bounds_39a (n y : ℕ) (hyo : y % 2 = 1) (hylt : y < 3 ^ n) :
    0 < bumpDefect n y ∧ bumpDefect n y ≤ 1 / ((y : ℝ) * (3 * (y : ℝ) + 1)) := by
  have hy0 : 0 < y := by omega
  set P := 6 * 3 ^ n
  have hPpos : 0 < P := by positivity
  set f : ℕ → ℝ := fun x => if x % 2 = 1 then martBump n y x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0
  set g : ℕ → ℝ := fun m =>
    1 / (((y + P * m : ℕ) : ℝ) * (3 * ((y + P * m : ℕ) : ℝ) + 1)) -
    (1 / 2 : ℝ) / (((y + 2 * 3 ^ n + P * m : ℕ) : ℝ) * (3 * ((y + 2 * 3 ^ n + P * m : ℕ) : ℝ) + 1)) -
    (1 / 2 : ℝ) / (((y + 4 * 3 ^ n + P * m : ℕ) : ℝ) * (3 * ((y + 4 * 3 ^ n + P * m : ℕ) : ℝ) + 1))
  have hg_bounds : ∀ m : ℕ, 0 < g m ∧
      g m ≤ 1 / (((y + P * m : ℕ) : ℝ) * (3 * ((y + P * m : ℕ) : ℝ) + 1)) -
            1 / (((y + P * (m + 1) : ℕ) : ℝ) * (3 * ((y + P * (m + 1) : ℕ) : ℝ) + 1)) := by
    intro m; dsimp [g]
    set a : ℝ := ((y + P * m : ℕ) : ℝ)
    set b : ℝ := ((y + 2 * 3 ^ n + P * m : ℕ) : ℝ)
    set c : ℝ := ((y + 4 * 3 ^ n + P * m : ℕ) : ℝ)
    set d : ℝ := ((y + P * (m + 1) : ℕ) : ℝ)
    have h3p : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
    have ha : 0 < a := by dsimp [a]; positivity
    have hab : a < b := by dsimp [a, b, P]; push_cast; linarith
    have hbc : b < c := by dsimp [b, c, P]; push_cast; linarith
    have hcd : c < d := by dsimp [c, d, P]; push_cast; linarith
    have hphi : ∀ u v : ℝ, 0 < u → u < v → 1 / (v * (3 * v + 1)) < 1 / (u * (3 * u + 1)) :=
      fun u v hu huv => one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    have h1 := hphi a b ha hab
    have h2 := hphi a c ha (hab.trans hbc)
    have h3 := hphi b d (ha.trans hab) (hbc.trans hcd)
    have h4 := hphi c d (ha.trans (hab.trans hbc)) hcd
    have hd1 : (1 / 2 : ℝ) / (b * (3 * b + 1)) = (1 / 2 : ℝ) * (1 / (b * (3 * b + 1))) := by ring
    have hd2 : (1 / 2 : ℝ) / (c * (3 * c + 1)) = (1 / 2 : ℝ) * (1 / (c * (3 * c + 1))) := by ring
    constructor <;> linarith
  have hblock : ∀ m : ℕ, (∑ r ∈ Finset.range P, f (P * m + r)) = g m := by
    intro m; set Q := 3 ^ n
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
          rw [show P * m + y = y + (2 * m) * 3 ^ (n + 1) by dsimp [P]; rw [pow_succ]; ring,
            Nat.add_mul_mod_self_right]
        simp [h1]
      have hb1 : martBump n y (P * m + (y + 2 * Q)) = -(1 / 2 : ℝ) := by
        unfold martBump
        have h1 : (P * m + (y + 2 * Q)) % 3 ^ (n + 1) = (y + 2 * Q) % 3 ^ (n + 1) := by
          rw [show P * m + (y + 2 * Q) = (y + 2 * Q) + (2 * m) * 3 ^ (n + 1) by dsimp [P, Q]; rw [pow_succ]; ring,
            Nat.add_mul_mod_self_right]
        have hne : (P * m + (y + 2 * Q)) % 3 ^ (n + 1) ≠ y % 3 ^ (n + 1) := by
          rw [h1, Nat.mod_eq_of_lt (by dsimp [Q]; rw [pow_succ]; omega),
            Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]; omega
        have hmod : (P * m + (y + 2 * Q)) % 3 ^ n = y % 3 ^ n := by
          rw [show P * m + (y + 2 * Q) = y + (6 * m + 2) * 3 ^ n by dsimp [P, Q]; ring,
            Nat.add_mul_mod_self_right]
        simp [hne, hmod]
      have hb2 : martBump n y (P * m + (y + 4 * Q)) = -(1 / 2 : ℝ) := by
        unfold martBump
        have h1 : (P * m + (y + 4 * Q)) % 3 ^ (n + 1) = (y + Q) % 3 ^ (n + 1) := by
          rw [show P * m + (y + 4 * Q) = (y + Q) + (2 * m + 1) * 3 ^ (n + 1) by dsimp [P, Q]; rw [pow_succ]; ring,
            Nat.add_mul_mod_self_right]
        have hne : (P * m + (y + 4 * Q)) % 3 ^ (n + 1) ≠ y % 3 ^ (n + 1) := by
          rw [h1, Nat.mod_eq_of_lt (by dsimp [Q]; rw [pow_succ]; omega),
            Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]; omega
        have hmod : (P * m + (y + 4 * Q)) % 3 ^ n = y % 3 ^ n := by
          rw [show P * m + (y + 4 * Q) = y + (6 * m + 4) * 3 ^ n by dsimp [P, Q]; ring,
            Nat.add_mul_mod_self_right]
        simp [hne, hmod]
      simp only [hm0, hm1, hm2, ↓reduceIte, hb0, hb1, hb2]
      rw [show P * m + y = y + P * m by ring,
          show P * m + (y + 2 * Q) = y + 2 * 3 ^ n + P * m by dsimp [Q]; ring,
          show P * m + (y + 4 * Q) = y + 4 * 3 ^ n + P * m by dsimp [Q]; ring]
      ring
    · intro r hr hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hrlt : r < 6 * Q := Finset.mem_range.1 hr
      dsimp [f]; split_ifs with hodd
      · have hrodd : r % 2 = 1 := by omega
        have hrmod : r % Q ≠ y := by
          intro heq
          have hqlt : r / Q < 6 := Nat.div_lt_of_lt_mul (by linarith)
          have hrdecomp : r = Q * (r / Q) + y := by rw [← heq]; exact (Nat.div_add_mod r Q).symm
          interval_cases hq : r / Q <;> omega
        have hmodn : (P * m + r) % Q ≠ y % Q := by
          have h1 : (P * m + r) % Q = r % Q := by
            rw [show P * m + r = r + (6 * m) * Q by dsimp [P, Q]; ring, Nat.add_mul_mod_self_right]
          rw [h1, Nat.mod_eq_of_lt hylt]; exact hrmod
        rw [martBump_zero_of_mod_ne_39a hmodn, zero_div]
      · rfl
  have hpart : ∀ M : ℕ, (∑ x ∈ Finset.range (P * M), f x) = ∑ m ∈ Finset.range M, g m := by
    intro M; induction M with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, hblock]
  have htend : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, g m) atTop (nhds (bumpDefect n y)) := by
    have hmul : Tendsto (fun M : ℕ => P * M) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨b, fun M hM => by nlinarith⟩
    have h1 : Tendsto (fun M : ℕ => ∑ x ∈ Finset.range (P * M), f x) atTop (nhds (bumpDefect n y)) :=
      ((summable_martBump_defect_39a n y).hasSum.tendsto_sum_nat).comp hmul
    exact h1.congr fun M => hpart M
  constructor
  · have hle : g 0 ≤ bumpDefect n y :=
      ge_of_tendsto htend (eventually_atTop.2 ⟨1, fun M hM =>
        Finset.single_le_sum (fun m _ => (hg_bounds m).1.le) (Finset.mem_range.2 (by omega))⟩)
    exact (hg_bounds 0).1.trans_le hle
  · refine le_of_tendsto htend (Eventually.of_forall fun M => ?_)
    calc ∑ m ∈ Finset.range M, g m
        ≤ ∑ m ∈ Finset.range M,
            (1 / (((y + P * m : ℕ) : ℝ) * (3 * ((y + P * m : ℕ) : ℝ) + 1)) -
             1 / (((y + P * (m + 1) : ℕ) : ℝ) * (3 * ((y + P * (m + 1) : ℕ) : ℝ) + 1))) :=
          Finset.sum_le_sum fun m _ => (hg_bounds m).2
      _ = 1 / ((y : ℝ) * (3 * (y : ℝ) + 1)) -
          1 / (((y + P * M : ℕ) : ℝ) * (3 * ((y + P * M : ℕ) : ℝ) + 1)) := by
          induction M with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring
      _ ≤ 1 / ((y : ℝ) * (3 * (y : ℝ) + 1)) := by
          linarith [show (0 : ℝ) ≤ 1 / (((y + P * M : ℕ) : ℝ) * (3 * ((y + P * M : ℕ) : ℝ) + 1)) by positivity]

private lemma bumpDefect_div_bumpHarm_le_39a (n y : ℕ) (hyo : y % 2 = 1) (hylt : y < 3 ^ n) :
    bumpDefect n y / bumpHarm n y ≤ 1 / (2 * (y : ℝ)) := by
  have hy0 : 0 < y := by omega
  have hA := bumpHarm_bounds_39a n y hy0 hylt
  have hB := bumpDefect_bounds_39a n y hyo hylt
  calc bumpDefect n y / bumpHarm n y
      ≤ (1 / ((y : ℝ) * (3 * (y : ℝ) + 1))) / (2 / (3 * (y : ℝ))) :=
        div_le_div₀ (by positivity) hB.2 (by positivity) hA.1
    _ = 3 / (2 * (3 * (y : ℝ) + 1)) := by field_simp [show (y : ℝ) ≠ 0 by positivity]
    _ ≤ 1 / (2 * (y : ℝ)) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- Exact dyadic-block structure of Wave 37B's `code27`:
for `2^t ≤ j + 1 < 2^(t + 1)`, `(code27 j).1 ∈ [2 * 27^t, 3 * 27^t)` and `(code27 j).2 = 3 * t + 1`. -/
theorem code27_block_bounds (t : ℕ) :
    ∀ j : ℕ, 2 ^ t ≤ j + 1 → j + 1 < 2 ^ (t + 1) →
      2 * 27 ^ t ≤ (code27 j).1 ∧ (code27 j).1 < 3 * 27 ^ t ∧ (code27 j).2 = 3 * t + 1 := by
  induction t with
  | zero =>
    intro j hlo hhi
    have hj0 : j = 0 := by omega
    subst hj0
    simp [code27]
  | succ t ih =>
    intro j hlo hhi
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by
      have : 2 ≤ 2 ^ (t + 1) := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
      omega⟩
    have hlo' : 2 ^ t ≤ m / 2 + 1 := by
      have : 2 * 2 ^ t = 2 ^ (t + 1) := by rw [pow_succ']
      omega
    have hhi' : m / 2 + 1 < 2 ^ (t + 1) := by
      have : 2 ^ (t + 1 + 1) = 2 * 2 ^ (t + 1) := by rw [pow_succ']
      omega
    rcases ih (m / 2) hlo' hhi' with ⟨hc_lo, hc_hi, hlen⟩
    have hdef : code27 (m + 1) = (m % 2 + 27 * (code27 (m / 2)).1, (code27 (m / 2)).2 + 3) := by
      simp [code27]
    rw [hdef]
    refine ⟨?_, ?_, by simp; omega⟩
    · simp only
      have h27 : 2 * 27 ^ (t + 1) = 27 * (2 * 27 ^ t) := by rw [pow_succ']; ring
      omega
    · simp only
      have h27 : 3 * 27 ^ (t + 1) = 27 * (3 * 27 ^ t) := by rw [pow_succ']; ring
      have : m % 2 < 2 := Nat.mod_lt m (by decide)
      omega

private lemma code27_lt_pow_39a (j : ℕ) : (code27 j).1 < 3 ^ (code27 j).2 := by
  set t := Nat.log 2 (j + 1)
  have hlo : 2 ^ t ≤ j + 1 := Nat.pow_log_le_self 2 (by omega)
  have hhi : j + 1 < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (j + 1)
  rcases code27_block_bounds t j hlo hhi with ⟨_, hc_hi, hlen⟩
  rw [hlen]
  have h3 : 3 ^ (3 * t + 1) = 3 * 27 ^ t := by
    rw [pow_succ', pow_mul]; norm_num
  omega

private lemma code27_len_le_39a (j : ℕ) : (code27 j).2 ≤ 3 * j + 1 := by
  set t := Nat.log 2 (j + 1)
  have hlo : 2 ^ t ≤ j + 1 := Nat.pow_log_le_self 2 (by omega)
  have hhi : j + 1 < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (j + 1)
  rcases code27_block_bounds t j hlo hhi with ⟨_, _, hlen⟩
  have ht : t ≤ j := by
    have : t < 2 ^ t := Nat.lt_two_pow_self
    omega
  omega

private lemma code27_prefix_free_39a {i j : ℕ} (hij : i ≠ j) :
    (code27 i).1 % 3 ^ min (code27 i).2 (code27 j).2 ≠
    (code27 j).1 % 3 ^ min (code27 i).2 (code27 j).2 := by
  induction hn : i + j using Nat.strongRecOn generalizing i j with
  | ind n ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ b =>
        have hmin : min (code27 0).2 (code27 (b + 1)).2 = 1 := by simp [code27]
        rw [hmin, pow_one]
        have hc0 : (code27 0).1 = 2 := by simp [code27]
        have hcb : (code27 (b + 1)).1 = b % 2 + 27 * (code27 (b / 2)).1 := by simp [code27]
        rw [hc0, hcb]; omega
    | succ a =>
      cases j with
      | zero =>
        have hmin : min (code27 (a + 1)).2 (code27 0).2 = 1 := by simp [code27]
        rw [hmin, pow_one]
        have hc0 : (code27 0).1 = 2 := by simp [code27]
        have hca : (code27 (a + 1)).1 = a % 2 + 27 * (code27 (a / 2)).1 := by simp [code27]
        rw [hc0, hca]; omega
      | succ b =>
        intro heq
        have hma : (code27 (a + 1)).2 = (code27 (a / 2)).2 + 3 := by simp [code27]
        have hmb : (code27 (b + 1)).2 = (code27 (b / 2)).2 + 3 := by simp [code27]
        have hca : (code27 (a + 1)).1 = a % 2 + 27 * (code27 (a / 2)).1 := by simp [code27]
        have hcb : (code27 (b + 1)).1 = b % 2 + 27 * (code27 (b / 2)).1 := by simp [code27]
        have hmin : min (code27 (a + 1)).2 (code27 (b + 1)).2 =
            min (code27 (a / 2)).2 (code27 (b / 2)).2 + 3 := by omega
        have h27dvd : 27 ∣ 3 ^ min (code27 (a + 1)).2 (code27 (b + 1)).2 := by
          have : 3 ^ 3 ∣ 3 ^ min (code27 (a + 1)).2 (code27 (b + 1)).2 := pow_dvd_pow 3 (by omega)
          simpa using this
        have hmod27 : (code27 (a + 1)).1 % 27 = (code27 (b + 1)).1 % 27 := by
          have := congrArg (· % 27) heq
          simpa [Nat.mod_mod_of_dvd _ h27dvd] using this
        have hbit : a % 2 = b % 2 := by rw [hca, hcb] at hmod27; omega
        have hdiv_ne : a / 2 ≠ b / 2 := by omega
        have hsum_lt : a / 2 + b / 2 < n := by omega
        have hq : (code27 (a / 2)).1 % 3 ^ min (code27 (a / 2)).2 (code27 (b / 2)).2 =
            (code27 (b / 2)).1 % 3 ^ min (code27 (a / 2)).2 (code27 (b / 2)).2 := by
          set M := 3 ^ min (code27 (a / 2)).2 (code27 (b / 2)).2
          have hpow : 3 ^ min (code27 (a + 1)).2 (code27 (b + 1)).2 = 27 * M := by
            rw [hmin, pow_add]; dsimp [M]; ring
          rw [hpow, hca, hcb] at heq
          have ha_eq : (a % 2 + 27 * (code27 (a / 2)).1) / 27 = (code27 (a / 2)).1 := by omega
          have hb_eq : (b % 2 + 27 * (code27 (b / 2)).1) / 27 = (code27 (b / 2)).1 := by omega
          have h1 : ((a % 2 + 27 * (code27 (a / 2)).1) % (27 * M)) / 27 = (code27 (a / 2)).1 % M := by
            rw [Nat.mod_mul_right_div_self, ha_eq]
          have h2 : ((b % 2 + 27 * (code27 (b / 2)).1) % (27 * M)) / 27 = (code27 (b / 2)).1 % M := by
            rw [Nat.mod_mul_right_div_self, hb_eq]
          rw [← h1, ← h2, heq]
        exact ih (a / 2 + b / 2) hsum_lt hdiv_ne rfl hq

private lemma targetY_odd_39a (j : ℕ) : targetY j % 2 = 1 := by
  cases j with | zero => decide | succ k => simp [targetY]; omega

private lemma targetY_pos_39a (j : ℕ) : 0 < targetY j := by
  have := targetY_odd_39a j; omega

private lemma targetY_succ_mod_thirteen_39a (j : ℕ) : targetY (j + 1) % 3 ^ 13 = 5 := by
  simp only [targetY]
  have h1 : 5 + 2 * 3 ^ 13 * (code27 j).1 = 5 + (2 * (code27 j).1) * 3 ^ 13 := by ring
  rw [h1, Nat.add_mul_mod_self_right]; decide

private lemma targetY_succ_bounds_39a (j : ℕ) :
    3 ^ 13 * (j + 1) ^ 3 ≤ 4 * targetY (j + 1) ∧
    targetY (j + 1) ≤ 7 * 3 ^ 13 * (j + 1) ^ 5 ∧
    targetY (j + 1) < 3 ^ (14 + (code27 j).2) := by
  set t := Nat.log 2 (j + 1)
  have hlo : 2 ^ t ≤ j + 1 := Nat.pow_log_le_self 2 (by omega)
  have hhi : j + 1 < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (j + 1)
  rcases code27_block_bounds t j hlo hhi with ⟨hc_lo, hc_hi, hlen⟩
  have h8 : (j + 1) ^ 3 ≤ 8 * 27 ^ t := by
    have h1 : (j + 1) ^ 3 ≤ (2 ^ (t + 1)) ^ 3 := Nat.pow_le_pow_left hhi.le 3
    have h2 : (2 ^ (t + 1)) ^ 3 = 8 * 8 ^ t := by
      rw [show 2 ^ (t + 1) = 2 * 2 ^ t by rw [pow_succ'], mul_pow, ← pow_mul, mul_comm t 3, pow_mul]; norm_num
    have h3 : 8 ^ t ≤ 27 ^ t := Nat.pow_le_pow_left (by decide) t
    omega
  have h27 : 27 ^ t ≤ (j + 1) ^ 5 := by
    have h1 : 27 ^ t ≤ 32 ^ t := Nat.pow_le_pow_left (by decide) t
    have h2 : 32 ^ t = (2 ^ t) ^ 5 := by rw [← pow_mul, mul_comm t 5, pow_mul]; norm_num
    have h3 : (2 ^ t) ^ 5 ≤ (j + 1) ^ 5 := Nat.pow_le_pow_left hlo 5
    omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [targetY]; nlinarith
  · simp only [targetY]
    have h313 : 5 ≤ 3 ^ 13 * (j + 1) ^ 5 := by
      have : 1 ≤ (j + 1) ^ 5 := Nat.one_le_pow 5 _ (by omega)
      nlinarith [show 5 ≤ 3 ^ 13 by decide]
    nlinarith
  · simp only [targetY]
    have hlt := code27_lt_pow_39a j
    have hpow : 3 ^ (14 + (code27 j).2) = 3 * 3 ^ 13 * 3 ^ (code27 j).2 := by
      rw [pow_add]; ring
    rw [hpow]
    have h1 : 1 ≤ 3 ^ (code27 j).2 := Nat.one_le_pow _ _ (by decide)
    nlinarith [show 5 < 3 ^ 13 by decide]

private lemma targetY_succ_disjoint_39a {i j : ℕ} (hij : i ≠ j) :
    targetY (i + 1) % 3 ^ (13 + min (code27 i).2 (code27 j).2) ≠
    targetY (j + 1) % 3 ^ (13 + min (code27 i).2 (code27 j).2) := by
  intro heq
  set m := min (code27 i).2 (code27 j).2
  have hpow : 3 ^ (13 + m) = 3 ^ 13 * 3 ^ m := pow_add 3 13 m
  have h1 : (5 + 2 * 3 ^ 13 * (code27 i).1) % (3 ^ 13 * 3 ^ m) =
      (5 + 2 * 3 ^ 13 * (code27 j).1) % (3 ^ 13 * 3 ^ m) := by simpa [targetY, hpow] using heq
  have hdiv : ∀ c : ℕ, ((5 + 2 * 3 ^ 13 * c) % (3 ^ 13 * 3 ^ m)) / 3 ^ 13 = (2 * c) % 3 ^ m := by
    intro c
    rw [Nat.mod_mul_right_div_self]
    have h5 : (5 + 2 * 3 ^ 13 * c) / 3 ^ 13 = 2 * c := by
      rw [show 5 + 2 * 3 ^ 13 * c = 5 + (2 * c) * 3 ^ 13 by ring,
        Nat.add_mul_div_right 5 (2 * c) (by positivity)]
      simp
    rw [h5]
  have h2mod : (2 * (code27 i).1) % 3 ^ m = (2 * (code27 j).1) % 3 ^ m := by
    rw [← hdiv, ← hdiv, h1]
  have hcop : Nat.Coprime (3 ^ m) 2 := (show Nat.Coprime 3 2 by decide).pow_left m
  exact code27_prefix_free_39a hij (Nat.ModEq.cancel_left_of_coprime hcop h2mod)

private lemma syrDensity_periodic_39a (n x : ℕ) : syrDensity n (x + 3 ^ n) = syrDensity n x := by
  unfold syrDensity; simp

private lemma syrDensity_haar_mean_one_39a (n : ℕ) :
    (∑ r ∈ Finset.range (3 ^ n), syrDensity n r) / (3 ^ n : ℝ) = 1 := by
  have hsum : ∑ r ∈ Finset.range (3 ^ n), syrDensity n r = (3 : ℝ) ^ n := by
    rw [← Fin.sum_univ_eq_sum_range]
    let e : Fin (3 ^ n) → ZMod (3 ^ n) := fun j => (j.1 : ZMod (3 ^ n))
    have he_bij : Function.Bijective e :=
      (Fintype.bijective_iff_injective_and_card e).mpr
        ⟨fun a b hab => by
          have hm := (ZMod.natCast_eq_natCast_iff a.1 b.1 (3 ^ n)).mp hab
          rw [Nat.ModEq, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at hm
          exact Fin.ext hm,
         by simp [ZMod.card]⟩
    have heq := Fintype.sum_bijective e he_bij (fun j => syrDensity n j.1) (syrDensityMod n) (fun _ => rfl)
    rw [heq]; unfold syrDensityMod; rw [← Finset.mul_sum, Collatz.Theory.syrLaw_sum_one, mul_one]
  rw [hsum, div_self (by positivity)]

private noncomputable def test18Beta : ℝ :=
  Classical.choose syracuse_density_uniform_unit_floor

private lemma test18Beta_pos : 0 < test18Beta :=
  (Classical.choose_spec syracuse_density_uniform_unit_floor).1

private lemma test18Beta_le_syrDensity_13_5 : test18Beta ≤ syrDensity 13 5 := by
  have hspec := (Classical.choose_spec syracuse_density_uniform_unit_floor).2
  exact hspec 13 (by norm_num) (5 : ZMod (3 ^ 13)) (by decide)

private noncomputable def test18L0 : ℕ :=
  max 10 (Classical.choose (exists_nat_gt ((7 * (3 : ℝ) ^ 13 / 6) / test18Beta)))

private lemma test18L0_ge_ten : 10 ≤ test18L0 := le_max_left _ _

private lemma test18L0_pow_bound : 7 * (3 : ℝ) ^ 13 * (1 / 6 : ℝ) ≤ (3 : ℝ) ^ test18L0 * test18Beta := by
  have hraw := Classical.choose_spec (exists_nat_gt ((7 * (3 : ℝ) ^ 13 / 6) / test18Beta))
  have h3n : (test18L0 : ℝ) ≤ (3 : ℝ) ^ test18L0 := by
    have : test18L0 ≤ 3 ^ test18L0 := (Nat.lt_pow_self (by decide : 1 < 3)).le
    exact_mod_cast this
  have hgt : (7 * (3 : ℝ) ^ 13 / 6) / test18Beta ≤ (test18L0 : ℝ) :=
    hraw.le.trans (Nat.cast_le.2 (le_max_right 10 _))
  have hmul := (div_le_iff₀ test18Beta_pos).1 (hgt.trans h3n)
  linarith

/-- Epoch length `L_j = L_0 + 5 * (⌊log₂(j + 1)⌋ + 1)` of Wave 37B's Test-18 countermodel. -/
noncomputable def test18EpochLen (j : ℕ) : ℕ :=
  test18L0 + 5 * (Nat.log 2 (j + 1) + 1)

/-- Epoch start depth `N_j` of Wave 37B's Test-18 countermodel (`N_0 = 15`, `N_{j+1} = N_j + L_j`). -/
noncomputable def test18EpochStart : ℕ → ℕ
  | 0 => 15
  | j + 1 => test18EpochStart j + test18EpochLen j

private lemma test18EpochLen_ge_ten (j : ℕ) : 10 ≤ test18EpochLen j := by
  unfold test18EpochLen; have := test18L0_ge_ten; omega

private lemma test18EpochLen_ub (j : ℕ) : test18EpochLen j ≤ (test18L0 + 10) * (j + 1) := by
  unfold test18EpochLen
  have hlog : Nat.log 2 (j + 1) < j + 1 := Nat.log_lt_self 2 (by omega)
  nlinarith

private lemma test18EpochStart_strictMono : StrictMono test18EpochStart :=
  strictMono_nat_of_lt_succ fun j => by
    change test18EpochStart j < test18EpochStart j + test18EpochLen j
    have := test18EpochLen_ge_ten j; omega

private lemma test18EpochStart_ge (j : ℕ) : 15 + 10 * j ≤ test18EpochStart j := by
  induction j with
  | zero => simp [test18EpochStart]
  | succ k ih =>
    change 15 + 10 * (k + 1) ≤ test18EpochStart k + test18EpochLen k
    have := test18EpochLen_ge_ten k; omega

private lemma test18Epoch_exists (n : ℕ) (hn : 15 ≤ n) :
    ∃ j : ℕ, test18EpochStart j ≤ n ∧ n < test18EpochStart (j + 1) := by
  have hbd : ∃ k : ℕ, n < test18EpochStart k := ⟨n + 1, by have := test18EpochStart_ge (n + 1); omega⟩
  let k := Nat.find hbd
  have hk_lt : n < test18EpochStart k := Nat.find_spec hbd
  have hk_pos : 0 < k := by
    by_contra h0; have hk0 : k = 0 := by omega
    rw [hk0] at hk_lt; change n < 15 at hk_lt; omega
  exact ⟨k - 1, not_lt.1 (Nat.find_min hbd (show k - 1 < k by omega)), by simpa [Nat.sub_add_cancel hk_pos] using hk_lt⟩

/-- Active epoch index at depth `n ≥ 15` in the Test-18 countermodel. -/
noncomputable def test18EpochOf (n : ℕ) : ℕ :=
  if h : 15 ≤ n then Classical.choose (test18Epoch_exists n h) else 0

private lemma test18EpochOf_spec {n : ℕ} (hn : 15 ≤ n) :
    test18EpochStart (test18EpochOf n) ≤ n ∧ n < test18EpochStart (test18EpochOf n + 1) := by
  unfold test18EpochOf; simp only [hn, ↓reduceDIte]; exact Classical.choose_spec (test18Epoch_exists n hn)

private lemma test18EpochOf_eq {n j : ℕ} (hlo : test18EpochStart j ≤ n) (hhi : n < test18EpochStart (j + 1)) :
    test18EpochOf n = j := by
  have hn15 : 15 ≤ n := (show 15 ≤ test18EpochStart j by have := test18EpochStart_ge j; omega).trans hlo
  have hsp := test18EpochOf_spec hn15
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := test18EpochStart_strictMono.monotone (show test18EpochOf n + 1 ≤ j by omega); omega
  · have := test18EpochStart_strictMono.monotone (show j + 1 ≤ test18EpochOf n by omega); omega

private lemma test18Code_depth_le_start (j : ℕ) : 14 + (code27 j).2 ≤ test18EpochStart j := by
  have := code27_len_le_39a j; have := test18EpochStart_ge j; omega

private lemma test18Target_lt_pow {n j : ℕ} (hjn : test18EpochStart j ≤ n) : targetY (j + 1) < 3 ^ n :=
  (targetY_succ_bounds_39a j).2.2.trans_le (Nat.pow_le_pow_right (by decide) ((test18Code_depth_le_start j).trans hjn))

private lemma test18Target_active_lt_pow {n : ℕ} (hn : 15 ≤ n) : targetY (test18EpochOf n) < 3 ^ n := by
  have hsp := test18EpochOf_spec hn
  cases hj : test18EpochOf n with
  | zero =>
    change 1 < 3 ^ n
    have : 3 ^ 1 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega); omega
  | succ j' =>
    rw [hj] at hsp
    exact test18Target_lt_pow ((test18EpochStart_strictMono.monotone (Nat.le_succ j')).trans hsp.1)

private noncomputable def test18StepState (k : ℕ) (st : (ℕ → ℝ) × ℝ) : (ℕ → ℝ) × ℝ :=
  let n := k + 13
  let ρ := st.1
  let δ := st.2
  if k < 2 then
    let amp₁ := δ / bumpHarm n 1
    (fun x => ρ x + amp₁ * martBump n 1 x, δ - amp₁ * bumpDefect n 1)
  else
    let j := test18EpochOf n
    let y₁ := targetY j
    let y₂ := targetY (j + 1)
    let amp₂ := min (2 * ρ y₂) (((3 / 4 : ℝ) * δ) / bumpHarm n y₂)
    let amp₁ := (δ - amp₂ * bumpHarm n y₂) / bumpHarm n y₁
    (fun x => ρ x + amp₁ * martBump n y₁ x + amp₂ * martBump n y₂ x,
     δ - amp₁ * bumpDefect n y₁ - amp₂ * bumpDefect n y₂)

private noncomputable def test18StateSeq : ℕ → (ℕ → ℝ) × ℝ
  | 0 => (syrDensity 13, -gammaDefect 13)
  | k + 1 => test18StepState k (test18StateSeq k)

/-- Public Test-18 ternary-martingale countermodel density sequence `ρ̃_n` (exact recursion of Wave 37B). -/
noncomputable def test18Rho (n : ℕ) : ℕ → ℝ :=
  if n ≤ 13 then syrDensity n else (test18StateSeq (n - 13)).1

/-- Defect sum `D̃_n = ∑'_{x odd} ρ̃_n(x) / (x (3x + 1))` of the Test-18 countermodel. -/
noncomputable def test18Defect (n : ℕ) : ℝ :=
  ∑' x : ℕ, if x % 2 = 1 then test18Rho n x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0

private noncomputable def test18Delta (k : ℕ) : ℝ := (test18StateSeq k).2

private noncomputable def test18Amp1 (k : ℕ) : ℝ :=
  if k < 2 then (test18StateSeq k).2 / bumpHarm (k + 13) 1
  else
    let j := test18EpochOf (k + 13)
    let y₁ := targetY j
    let y₂ := targetY (j + 1)
    let amp₂ := min (2 * (test18StateSeq k).1 y₂) (((3 / 4 : ℝ) * (test18StateSeq k).2) / bumpHarm (k + 13) y₂)
    ((test18StateSeq k).2 - amp₂ * bumpHarm (k + 13) y₂) / bumpHarm (k + 13) y₁

private noncomputable def test18Amp2 (k : ℕ) : ℝ :=
  if k < 2 then 0
  else
    let j := test18EpochOf (k + 13)
    let y₂ := targetY (j + 1)
    min (2 * (test18StateSeq k).1 y₂) (((3 / 4 : ℝ) * (test18StateSeq k).2) / bumpHarm (k + 13) y₂)

private lemma test18Rho_le13 {n : ℕ} (hn : n ≤ 13) (x : ℕ) : test18Rho n x = syrDensity n x := by
  unfold test18Rho; simp [hn]

private lemma test18Rho_ge13 (k x : ℕ) : test18Rho (k + 13) x = (test18StateSeq k).1 x := by
  cases k with
  | zero => unfold test18Rho test18StateSeq; simp
  | succ m =>
    unfold test18Rho
    have hnot : ¬ (m + 1 + 13 ≤ 13) := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]

private lemma test18StateSeq_succ_warmup {k : ℕ} (hk : k < 2) :
    (test18StateSeq (k + 1)).1 =
      (fun x => (test18StateSeq k).1 x + test18Amp1 k * martBump (k + 13) 1 x) ∧
    (test18StateSeq (k + 1)).2 = (test18StateSeq k).2 - test18Amp1 k * bumpDefect (k + 13) 1 := by
  change (test18StepState k (test18StateSeq k)).1 = _ ∧ (test18StepState k (test18StateSeq k)).2 = _
  unfold test18StepState test18Amp1; simp only [hk, ↓reduceIte, and_self]

private lemma test18StateSeq_succ_epoch {k : ℕ} (hk : ¬ k < 2) :
    (test18StateSeq (k + 1)).1 =
      (fun x => (test18StateSeq k).1 x +
        test18Amp1 k * martBump (k + 13) (targetY (test18EpochOf (k + 13))) x +
        test18Amp2 k * martBump (k + 13) (targetY (test18EpochOf (k + 13) + 1)) x) ∧
    (test18StateSeq (k + 1)).2 =
      (test18StateSeq k).2 - test18Amp1 k * bumpDefect (k + 13) (targetY (test18EpochOf (k + 13))) -
        test18Amp2 k * bumpDefect (k + 13) (targetY (test18EpochOf (k + 13) + 1)) := by
  change (test18StepState k (test18StateSeq k)).1 = _ ∧ (test18StepState k (test18StateSeq k)).2 = _
  unfold test18StepState test18Amp1 test18Amp2; simp only [hk, ↓reduceIte, and_self]

private lemma test18Periodic_summable_defect {n : ℕ} {f : ℕ → ℝ}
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
    rw [hmod x]; exact Finset.single_le_sum (fun r _ => hfnn r) (Finset.mem_range.2 (Nat.mod_lt x (by positivity)))
  have hsq0 : Summable (fun x : ℕ => (1 : ℝ) / (x : ℝ) ^ 2) := by simp [Real.summable_nat_pow_inv]
  refine Summable.of_nonneg_of_le (fun x => by split_ifs <;> [exact div_nonneg (hfnn x) (by positivity); exact le_rfl])
    (fun x => ?_) (hsq0.mul_left M)
  split_ifs with hx
  · have hx1 : 1 ≤ x := by omega
    calc f x / ((x : ℝ) * (3 * (x : ℝ) + 1))
        ≤ M / ((x : ℝ) * (3 * (x : ℝ) + 1)) := div_le_div_of_nonneg_right (hM x) (by positivity)
      _ = M * (1 / ((x : ℝ) * (3 * (x : ℝ) + 1))) := by ring
      _ ≤ M * (1 / (x : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (by nlinarith)) hM0
  · positivity

private lemma test18Target_disjoint_mod {n j₁ j₂ : ℕ} (hne : j₁ ≠ j₂)
    (h1 : j₁ = 0 ∨ test18EpochStart (j₁ - 1) ≤ n) (h2 : j₂ = 0 ∨ test18EpochStart (j₂ - 1) ≤ n)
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
      rw [targetY_succ_mod_thirteen_39a a] at h15; exact absurd h15 (by decide)
  | succ a =>
    cases j₂ with
    | zero =>
      have hdvd : 3 ^ 13 ∣ 3 ^ n := pow_dvd_pow 3 hn13
      have h51 : targetY (a + 1) % 3 ^ 13 = 1 % 3 ^ 13 := by
        rw [← Nat.mod_mod_of_dvd (targetY (a + 1)) hdvd, ← Nat.mod_mod_of_dvd 1 hdvd]
        exact congrArg (· % 3 ^ 13) heq
      rw [targetY_succ_mod_thirteen_39a a] at h51; exact absurd h51 (by decide)
    | succ b =>
      have ha : test18EpochStart a ≤ n := by
        rcases h1 with h | h; · omega
        · simpa only [Nat.add_sub_cancel] using h
      have hdep : 13 + min (code27 a).2 (code27 b).2 ≤ n := by
        have := test18Code_depth_le_start a; omega
      have hdvd : 3 ^ (13 + min (code27 a).2 (code27 b).2) ∣ 3 ^ n := pow_dvd_pow 3 hdep
      have hcol : targetY (a + 1) % 3 ^ (13 + min (code27 a).2 (code27 b).2) =
          targetY (b + 1) % 3 ^ (13 + min (code27 a).2 (code27 b).2) := by
        rw [← Nat.mod_mod_of_dvd _ hdvd, heq, Nat.mod_mod_of_dvd _ hdvd]
      exact targetY_succ_disjoint_39a (by omega) hcol

private lemma test18Inv (k : ℕ) :
    (∀ x : ℕ, 0 ≤ (test18StateSeq k).1 x) ∧
    (∀ x : ℕ, (test18StateSeq k).1 (x + 3 ^ (k + 13)) = (test18StateSeq k).1 x) ∧
    ((∑ r ∈ Finset.range (3 ^ (k + 13)), (test18StateSeq k).1 r) / (3 ^ (k + 13) : ℝ) = 1) ∧
    (0 < (test18StateSeq k).2 ∧ (test18StateSeq k).2 ≤ 1 / 6) ∧
    (test18Defect (k + 13) = (1 / 2 : ℝ) * Real.log (4 / 3) - (test18StateSeq k).2) ∧
    (∀ j : ℕ, k + 13 ≤ test18EpochStart j → ∀ x : ℕ,
      x % 3 ^ (13 + (code27 j).2) = targetY (j + 1) % 3 ^ (13 + (code27 j).2) →
      (test18StateSeq k).1 x = syrDensity 13 5) ∧
    (k < 2 → (1 / 10 : ℝ) ≤ (test18StateSeq k).1 1) ∧
    (2 ≤ k → (3 / 4 : ℝ) * (test18StateSeq k).2 * (targetY (test18EpochOf (k + 13)) : ℝ) ≤
      (test18StateSeq k).1 (targetY (test18EpochOf (k + 13)))) ∧
    (∀ j : ℕ, test18EpochStart j ≤ k + 13 → k + 13 ≤ test18EpochStart (j + 1) →
      (3 / 4 : ℝ) * (test18StateSeq k).2 * (targetY (j + 1) : ℝ) ≤ (test18StateSeq k).1 (targetY (j + 1)) ∨
      (3 : ℝ) ^ (k + 13 - test18EpochStart j) * test18Beta ≤ (test18StateSeq k).1 (targetY (j + 1))) := by
  induction k with
  | zero =>
    have hδ13_pos : 0 < -gammaDefect 13 := neg_pos.2 gammaDefect_thirteen_neg
    have hδ13_le : -gammaDefect 13 ≤ 1 / 6 := by
      have hlog : Real.log (4 / 3) ≤ 1 / 3 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num); linarith
      have hDnn : 0 ≤ harmonicDefectSum 13 := by
        unfold harmonicDefectSum
        refine tsum_nonneg fun x => ?_
        unfold lambdaStep syrRecip
        have h1r : 0 ≤ 1 - rDisc x := by linarith [rDisc_le_one_39a x]
        split_ifs
        · exact mul_nonneg h1r (div_nonneg (syrDensity_nonneg 13 x) (Nat.cast_nonneg x))
        · simp
      unfold gammaDefect; linarith
    refine ⟨fun x => syrDensity_nonneg 13 x, fun x => syrDensity_periodic_39a 13 x,
            syrDensity_haar_mean_one_39a 13, ⟨hδ13_pos, hδ13_le⟩, ?_, ?_, ?_, fun h => by omega, ?_⟩
    · have hD : test18Defect 13 = harmonicDefectSum 13 := by
        unfold test18Defect harmonicDefectSum
        refine tsum_congr fun x => ?_
        rw [test18Rho_le13 le_rfl]
        unfold lambdaStep syrRecip
        have h1r : 1 - rDisc x = 1 / (3 * (x : ℝ) + 1) := by
          unfold rDisc; field_simp [show (3 * (x : ℝ) + 1) ≠ 0 by positivity]; ring
        rw [h1r]; split_ifs with hx
        · have hx0 : (x : ℝ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
          field_simp [hx0, show (3 * (x : ℝ) + 1) ≠ 0 by positivity]
        · ring
      rw [hD]; change harmonicDefectSum 13 = (1 / 2 : ℝ) * Real.log (4 / 3) - (-gammaDefect 13)
      unfold gammaDefect; ring
    · intro j _ x hx
      have h13 : x % 3 ^ 13 = 5 := by
        have hdvd : 3 ^ 13 ∣ 3 ^ (13 + (code27 j).2) := pow_dvd_pow 3 (by omega)
        rw [← Nat.mod_mod_of_dvd x hdvd, hx, Nat.mod_mod_of_dvd _ hdvd, targetY_succ_mod_thirteen_39a]
      change syrDensity 13 x = syrDensity 13 5
      unfold syrDensity
      have hcast : (x : ZMod (3 ^ 13)) = ((5 : ℕ) : ZMod (3 ^ 13)) := by
        rw [ZMod.natCast_eq_natCast_iff]
        show x % 3 ^ 13 = 5 % 3 ^ 13; rw [h13]; decide
      rw [hcast]
    · intro _; exact syrDensity_thirteen_one_ge_one_tenth
    · intro j hlo; have := test18EpochStart_ge j; omega
  | succ k ih =>
    rcases ih with ⟨hnn, hper, hmean, ⟨hδpos, hδle⟩, hDeq, huntouch, hwarm, hact, hpump⟩
    set n := k + 13
    have hρ_sum := test18Periodic_summable_defect hnn hper
    have hper_lift : ∀ x : ℕ, (test18StateSeq k).1 (x + 3 ^ (n + 1)) = (test18StateSeq k).1 x := fun x => by
      rw [show x + 3 ^ (n + 1) = x + 3 ^ n + 3 ^ n + 3 ^ n by rw [pow_succ]; ring, hper, hper, hper]
    have hmean_lift : ∑ r ∈ Finset.range (3 ^ (n + 1)), (test18StateSeq k).1 r = (3 : ℝ) ^ (n + 1) := by
      have hsum_k : ∑ r ∈ Finset.range (3 ^ n), (test18StateSeq k).1 r = (3 : ℝ) ^ n := by
        rwa [div_eq_iff (by positivity), one_mul] at hmean
      rw [show 3 ^ (n + 1) = 3 ^ n + 3 ^ n + 3 ^ n by rw [pow_succ]; ring,
        Finset.sum_range_add, Finset.sum_range_add]
      have hs1 : ∑ r ∈ Finset.range (3 ^ n), (test18StateSeq k).1 (3 ^ n + r) = (3 : ℝ) ^ n := by
        rw [Finset.sum_congr rfl fun r _ => by rw [add_comm, hper], hsum_k]
      have hs2 : ∑ r ∈ Finset.range (3 ^ n), (test18StateSeq k).1 (3 ^ n + 3 ^ n + r) = (3 : ℝ) ^ n := by
        rw [Finset.sum_congr rfl fun r _ => by rw [show 3 ^ n + 3 ^ n + r = r + 3 ^ n + 3 ^ n by ring, hper, hper], hsum_k]
      rw [hsum_k, hs1, hs2, pow_succ]; ring
    by_cases hk2 : k < 2
    · rcases test18StateSeq_succ_warmup hk2 with ⟨hρ_eq, hδ_eq⟩
      have h1lt : 1 < 3 ^ n := by
        have : 3 ^ 1 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega); omega
      have hA1 := bumpHarm_bounds_39a n 1 (by norm_num) h1lt
      have hB1 := bumpDefect_bounds_39a n 1 (by norm_num) h1lt
      have hBA1 := bumpDefect_div_bumpHarm_le_39a n 1 (by norm_num) h1lt
      have hA1pos : 0 < bumpHarm n 1 := (by norm_num : (0 : ℝ) < 2 / (3 * (1 : ℕ))).trans_le hA1.1
      have hamp_eq : test18Amp1 k = (test18StateSeq k).2 / bumpHarm n 1 := by
        unfold test18Amp1; simp only [hk2, ↓reduceIte]; rfl
      have hamp0 : 0 ≤ test18Amp1 k := by rw [hamp_eq]; exact div_nonneg hδpos.le hA1pos.le
      have hA1_910 : (9 / 10 : ℝ) ≤ bumpHarm n 1 := by
        have h0 : bumpHarmPeriod n 1 0 ≤ bumpHarm n 1 :=
          (summable_bumpHarmPeriod_39a n 1 (by norm_num)).le_tsum 0
            fun m _ => (bumpHarmPeriod_bounds_39a n 1 m (by norm_num)).1.le
        have h3n_ge : (100 : ℝ) ≤ (3 : ℝ) ^ n := by
          have : 100 ≤ 3 ^ n := (by decide : 100 ≤ 3 ^ 5).trans (Nat.pow_le_pow_right (by decide) (by omega))
          exact_mod_cast this
        unfold bumpHarmPeriod at h0; simp only [mul_zero, add_zero] at h0
        have h1 : (1 / 2 : ℝ) / ((1 + 2 * 3 ^ n : ℕ) : ℝ) ≤ 1 / 400 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast; linarith
        have h2 : (1 / 2 : ℝ) / ((1 + 4 * 3 ^ n : ℕ) : ℝ) ≤ 1 / 800 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast; linarith
        push_cast at h0 h1 h2; norm_num at h0 ⊢; linarith
      have hamp_le : test18Amp1 k ≤ 2 * (test18StateSeq k).1 1 := by
        rw [hamp_eq]
        have h10 := hwarm hk2
        have hdiv : (test18StateSeq k).2 / bumpHarm n 1 ≤ (1 / 6 : ℝ) / (9 / 10 : ℝ) :=
          div_le_div₀ (by norm_num) hδle (by norm_num) hA1_910
        linarith
      have hδ_next_pos : 0 < (test18StateSeq (k + 1)).2 := by
        rw [hδ_eq, hamp_eq]
        have h1 : ((test18StateSeq k).2 / bumpHarm n 1) * bumpDefect n 1 =
            (test18StateSeq k).2 * (bumpDefect n 1 / bumpHarm n 1) := by ring
        rw [h1]; have h2 : bumpDefect n 1 / bumpHarm n 1 ≤ 1 / 2 := by simpa using hBA1
        nlinarith
      have hδ_next_le : (test18StateSeq (k + 1)).2 ≤ (test18StateSeq k).2 := by
        rw [hδ_eq]; linarith [mul_nonneg hamp0 hB1.1.le]
      refine ⟨fun x => by rw [hρ_eq]; exact martBump_add_nonneg_39a hnn hper hamp0 hamp_le x,
              fun x => by
                change (test18StateSeq (k + 1)).1 (x + 3 ^ (n + 1)) = (test18StateSeq (k + 1)).1 x
                rw [hρ_eq]; dsimp only; rw [hper_lift, martBump_periodic_39a],
              ?_, ⟨hδ_next_pos, hδ_next_le.trans hδle⟩, ?_, ?_, ?_, ?_, ?_⟩
      · change (∑ r ∈ Finset.range (3 ^ (n + 1)), (test18StateSeq (k + 1)).1 r) / (3 : ℝ) ^ (n + 1) = 1
        rw [hρ_eq]; dsimp only
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmean_lift, martBump_sum_range_39a, mul_zero,
            add_zero, div_self (by positivity)]
      · have hDnext : test18Defect (k + 1 + 13) = test18Defect (k + 13) + test18Amp1 k * bumpDefect n 1 := by
          have hDk : test18Defect (k + 13) =
              ∑' x : ℕ, if x % 2 = 1 then (test18StateSeq k).1 x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0 := by
            unfold test18Defect; exact tsum_congr fun x => by rw [test18Rho_ge13 k x]
          rw [hDk]; unfold test18Defect bumpDefect
          have hc : ∀ x : ℕ, (if x % 2 = 1 then test18Rho (k + 1 + 13) x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0) =
              (if x % 2 = 1 then (test18StateSeq k).1 x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0) +
              test18Amp1 k * (if x % 2 = 1 then martBump n 1 x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0) := by
            intro x; rw [test18Rho_ge13 (k + 1) x, hρ_eq]; dsimp only; split_ifs <;> ring
          simp_rw [hc]
          rw [hρ_sum.tsum_add ((summable_martBump_defect_39a n 1).mul_left _), tsum_mul_left]
        rw [hDnext, hDeq, hδ_eq]; ring
      · intro j _ x hx
        rw [hρ_eq]; dsimp only
        have h13 : x % 3 ^ 13 = 5 := by
          have hdvd : 3 ^ 13 ∣ 3 ^ (13 + (code27 j).2) := pow_dvd_pow 3 (by omega)
          rw [← Nat.mod_mod_of_dvd x hdvd, hx, Nat.mod_mod_of_dvd _ hdvd, targetY_succ_mod_thirteen_39a]
        have hne_n : x % 3 ^ n ≠ 1 % 3 ^ n := by
          intro h; have hdvd : 3 ^ 13 ∣ 3 ^ n := pow_dvd_pow 3 (by omega)
          have h51 : x % 3 ^ 13 = 1 % 3 ^ 13 := by rw [← Nat.mod_mod_of_dvd x hdvd, h, Nat.mod_mod_of_dvd 1 hdvd]
          rw [h13] at h51; exact absurd h51 (by decide)
        rw [martBump_zero_of_mod_ne_39a hne_n, mul_zero, add_zero]
        exact huntouch j (by have := test18EpochStart_ge j; omega) x hx
      · intro _; rw [hρ_eq]; dsimp only
        have hmb1 : martBump n 1 1 = 1 := by unfold martBump; simp
        rw [hmb1, mul_one]; linarith [hwarm hk2]
      · intro hk2'
        have hn15 : k + 1 + 13 = 15 := by omega
        have hj0 : test18EpochOf (k + 1 + 13) = 0 := by
          rw [hn15]
          exact test18EpochOf_eq (by simp [test18EpochStart])
            (by change 15 < 15 + test18EpochLen 0; have := test18EpochLen_ge_ten 0; omega)
        rw [hj0, hρ_eq]; dsimp only
        change (3 / 4 : ℝ) * (test18StateSeq (k + 1)).2 * ((1 : ℕ) : ℝ) ≤
          (test18StateSeq k).1 1 + test18Amp1 k * martBump n 1 1
        have hmb1 : martBump n 1 1 = 1 := by unfold martBump; simp
        have hamp_ge : (test18StateSeq k).2 ≤ test18Amp1 k := by
          rw [hamp_eq, le_div_iff₀ hA1pos]
          exact mul_le_of_le_one_right hδpos.le (by simpa using hA1.2)
        rw [hmb1, mul_one]; norm_num; linarith [hnn 1, hδ_next_le]
      · intro j hlo _
        have hj0 : j = 0 := by by_contra hne; have := test18EpochStart_ge j; omega
        subst hj0
        have hsub0 : k + 1 + 13 - test18EpochStart 0 = 0 := by simp [test18EpochStart]; omega
        rw [hsub0, pow_zero, one_mul, hρ_eq]; dsimp only; right
        have hne_n : targetY 1 % 3 ^ n ≠ 1 % 3 ^ n := by
          intro h; have hdvd : 3 ^ 13 ∣ 3 ^ n := pow_dvd_pow 3 (by omega)
          have h51 : targetY 1 % 3 ^ 13 = 1 % 3 ^ 13 := by rw [← Nat.mod_mod_of_dvd _ hdvd, h, Nat.mod_mod_of_dvd 1 hdvd]
          rw [targetY_succ_mod_thirteen_39a 0] at h51; exact absurd h51 (by decide)
        rw [martBump_zero_of_mod_ne_39a hne_n, mul_zero, add_zero,
            huntouch 0 (by simp [test18EpochStart]; omega) (targetY 1) rfl]
        exact test18Beta_le_syrDensity_13_5
    · have hk2ge : 2 ≤ k := not_lt.1 hk2
      have hn15 : 15 ≤ n := by omega
      rcases test18StateSeq_succ_epoch hk2 with ⟨hρ_eq, hδ_eq⟩
      set j := test18EpochOf n
      have hj_spec : test18EpochStart j ≤ n ∧ n < test18EpochStart (j + 1) := test18EpochOf_spec hn15
      set y₁ := targetY j
      set y₂ := targetY (j + 1)
      have hy₁_lt : y₁ < 3 ^ n := test18Target_active_lt_pow hn15
      have hy₂_lt : y₂ < 3 ^ n := test18Target_lt_pow hj_spec.1
      have hdisj : y₁ % 3 ^ n ≠ y₂ % 3 ^ n :=
        test18Target_disjoint_mod (by omega)
          (by cases hj_eq : j with
            | zero => exact Or.inl rfl
            | succ j' =>
              exact Or.inr ((test18EpochStart_strictMono.monotone (show j' ≤ j' + 1 by omega)).trans (by rw [← hj_eq]; exact hj_spec.1)))
          (Or.inr (by simpa using hj_spec.1)) (by omega)
      have hA1 := bumpHarm_bounds_39a n y₁ (targetY_pos_39a j) hy₁_lt
      have hA2 := bumpHarm_bounds_39a n y₂ (targetY_pos_39a (j + 1)) hy₂_lt
      have hB1 := bumpDefect_bounds_39a n y₁ (targetY_odd_39a j) hy₁_lt
      have hB2 := bumpDefect_bounds_39a n y₂ (targetY_odd_39a (j + 1)) hy₂_lt
      have hBA1 := bumpDefect_div_bumpHarm_le_39a n y₁ (targetY_odd_39a j) hy₁_lt
      have hBA2 := bumpDefect_div_bumpHarm_le_39a n y₂ (targetY_odd_39a (j + 1)) hy₂_lt
      have hA1pos : 0 < bumpHarm n y₁ :=
        (div_pos (by norm_num) (mul_pos (by norm_num) (Nat.cast_pos.2 (targetY_pos_39a j)))).trans_le hA1.1
      have hA2pos : 0 < bumpHarm n y₂ :=
        (div_pos (by norm_num) (mul_pos (by norm_num) (Nat.cast_pos.2 (targetY_pos_39a (j + 1))))).trans_le hA2.1
      have ha2_def : test18Amp2 k = min (2 * (test18StateSeq k).1 y₂) (((3 / 4 : ℝ) * (test18StateSeq k).2) / bumpHarm n y₂) := by
        unfold test18Amp2; simp only [hk2, ↓reduceIte]; rfl
      have ha1_def : test18Amp1 k = ((test18StateSeq k).2 - test18Amp2 k * bumpHarm n y₂) / bumpHarm n y₁ := by
        unfold test18Amp1; simp only [hk2, ↓reduceIte, ha2_def]; rfl
      have ha₂_nn : 0 ≤ test18Amp2 k := by rw [ha2_def]; exact le_min (by linarith [hnn y₂]) (by positivity)
      have ha₂_le_rho : test18Amp2 k ≤ 2 * (test18StateSeq k).1 y₂ := by rw [ha2_def]; exact min_le_left _ _
      have ha₂_le_bud : test18Amp2 k * bumpHarm n y₂ ≤ (3 / 4 : ℝ) * (test18StateSeq k).2 := by
        rw [ha2_def]; exact (le_div_iff₀ hA2pos).1 (min_le_right _ _)
      have hs₁_le : (test18StateSeq k).2 - test18Amp2 k * bumpHarm n y₂ ≤ (test18StateSeq k).2 := by
        linarith [mul_nonneg ha₂_nn hA2pos.le]
      have ha₁_nn : 0 ≤ test18Amp1 k := by rw [ha1_def]; exact div_nonneg (by linarith) hA1pos.le
      have ha₁_le_rho : test18Amp1 k ≤ 2 * (test18StateSeq k).1 y₁ := by
        have hact_k := hact hk2ge
        have h1 : test18Amp1 k ≤ (test18StateSeq k).2 / bumpHarm n y₁ := by
          rw [ha1_def]; exact div_le_div_of_nonneg_right hs₁_le hA1pos.le
        have h2 : (test18StateSeq k).2 / bumpHarm n y₁ ≤ (3 / 2 : ℝ) * (test18StateSeq k).2 * (y₁ : ℝ) := by
          rw [div_le_iff₀ hA1pos]
          have hy1pos : (0 : ℝ) < (y₁ : ℝ) := by exact_mod_cast targetY_pos_39a j
          have hmul := mul_le_mul_of_nonneg_left hA1.1 (by positivity : 0 ≤ (3 / 2 : ℝ) * (test18StateSeq k).2 * (y₁ : ℝ))
          have heq : (3 / 2 : ℝ) * (test18StateSeq k).2 * (y₁ : ℝ) * (2 / (3 * (y₁ : ℝ))) = (test18StateSeq k).2 := by
            field_simp [hy1pos.ne']
          linarith
        linarith
      have hδ_next_pos : 0 < (test18StateSeq (k + 1)).2 := by
        rw [hδ_eq]
        have hdrop1 : test18Amp1 k * bumpDefect n y₁ ≤ (1 / 2 : ℝ) * ((test18StateSeq k).2 - test18Amp2 k * bumpHarm n y₂) := by
          rw [show test18Amp1 k * bumpDefect n y₁ = ((test18StateSeq k).2 - test18Amp2 k * bumpHarm n y₂) * (bumpDefect n y₁ / bumpHarm n y₁) by rw [ha1_def]; ring]
          have hle1 : bumpDefect n y₁ / bumpHarm n y₁ ≤ 1 / 2 :=
            hBA1.trans (by
              rw [div_le_div_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.2 (targetY_pos_39a j))) (by norm_num)]
              have : (1 : ℝ) ≤ (y₁ : ℝ) := by exact_mod_cast targetY_pos_39a j
              linarith)
          have hsub_nn : 0 ≤ (test18StateSeq k).2 - test18Amp2 k * bumpHarm n y₂ := by linarith [ha₂_le_bud]
          have hmul1 := mul_le_mul_of_nonneg_left hle1 hsub_nn
          linarith
        have hdrop2 : test18Amp2 k * bumpDefect n y₂ ≤ (1 / 2 : ℝ) * (test18Amp2 k * bumpHarm n y₂) := by
          rw [show test18Amp2 k * bumpDefect n y₂ = (test18Amp2 k * bumpHarm n y₂) * (bumpDefect n y₂ / bumpHarm n y₂) by field_simp [hA2pos.ne']]
          have hle2 : bumpDefect n y₂ / bumpHarm n y₂ ≤ 1 / 2 :=
            hBA2.trans (by
              rw [div_le_div_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.2 (targetY_pos_39a (j + 1)))) (by norm_num)]
              have : (1 : ℝ) ≤ (y₂ : ℝ) := by exact_mod_cast targetY_pos_39a (j + 1)
              linarith)
          have hmul2 := mul_le_mul_of_nonneg_left hle2 (mul_nonneg ha₂_nn hA2pos.le)
          linarith
        linarith
      have hδ_next_le : (test18StateSeq (k + 1)).2 ≤ (test18StateSeq k).2 := by
        rw [hδ_eq]; linarith [mul_nonneg ha₁_nn hB1.1.le, mul_nonneg ha₂_nn hB2.1.le]
      have hnn_next : ∀ x : ℕ, 0 ≤ (test18StateSeq (k + 1)).1 x := fun x => by
        rw [hρ_eq]; dsimp only
        by_cases hx1 : x % 3 ^ n = y₁ % 3 ^ n
        · have hx2 : x % 3 ^ n ≠ y₂ % 3 ^ n := by rw [hx1]; exact hdisj
          rw [martBump_zero_of_mod_ne_39a hx2, mul_zero, add_zero]
          exact martBump_add_nonneg_39a hnn hper ha₁_nn ha₁_le_rho x
        · rw [martBump_zero_of_mod_ne_39a hx1, mul_zero, add_zero]
          exact martBump_add_nonneg_39a hnn hper ha₂_nn ha₂_le_rho x
      have hmb12 : martBump n y₁ y₂ = 0 := martBump_zero_of_mod_ne_39a hdisj.symm
      have hmb21 : martBump n y₂ y₁ = 0 := martBump_zero_of_mod_ne_39a hdisj
      have hpump_after :
          (3 / 4 : ℝ) * (test18StateSeq (k + 1)).2 * (y₂ : ℝ) ≤ (test18StateSeq (k + 1)).1 y₂ ∨
          (3 : ℝ) ^ (k + 1 + 13 - test18EpochStart j) * test18Beta ≤ (test18StateSeq (k + 1)).1 y₂ := by
        rw [hρ_eq]; dsimp only
        have hmb22 : martBump n y₂ y₂ = 1 := by unfold martBump; simp
        rw [hmb12, mul_zero, add_zero, hmb22, mul_one]
        rcases hpump j hj_spec.1 hj_spec.2.le with hready | hgrow
        · left
          have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_next_le (by norm_num : (0 : ℝ) ≤ 3 / 4))
            (Nat.cast_nonneg (α := ℝ) y₂)
          linarith
        · by_cases hbr : 2 * (test18StateSeq k).1 y₂ ≤ ((3 / 4 : ℝ) * (test18StateSeq k).2) / bumpHarm n y₂
          · right
            have ha2eq : test18Amp2 k = 2 * (test18StateSeq k).1 y₂ := by rw [ha2_def]; exact min_eq_left hbr
            rw [ha2eq, show k + 1 + 13 - test18EpochStart j = (k + 13 - test18EpochStart j) + 1 by have := hj_spec.1; omega, pow_succ]
            linarith
          · left
            have ha2eq : test18Amp2 k = ((3 / 4 : ℝ) * (test18StateSeq k).2) / bumpHarm n y₂ := by
              rw [ha2_def]; exact min_eq_right (not_le.1 hbr).le
            have ha2ge : (3 / 4 : ℝ) * (test18StateSeq k).2 * (y₂ : ℝ) ≤ test18Amp2 k := by
              rw [ha2eq, le_div_iff₀ hA2pos]
              have hy2pos : (0 : ℝ) < (y₂ : ℝ) := by exact_mod_cast targetY_pos_39a (j + 1)
              have hmul := mul_le_mul_of_nonneg_left hA2.2 (by positivity : 0 ≤ (3 / 4 : ℝ) * (test18StateSeq k).2 * (y₂ : ℝ))
              have heq : (3 / 4 : ℝ) * (test18StateSeq k).2 * (y₂ : ℝ) * (1 / (y₂ : ℝ)) = (3 / 4 : ℝ) * (test18StateSeq k).2 := by
                field_simp [hy2pos.ne']
              linarith
            have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_next_le (by norm_num : (0 : ℝ) ≤ 3 / 4))
              (Nat.cast_nonneg (α := ℝ) y₂)
            linarith [hnn y₂]
      have hpump_end : k + 1 + 13 = test18EpochStart (j + 1) →
          (3 / 4 : ℝ) * (test18StateSeq (k + 1)).2 * (y₂ : ℝ) ≤ (test18StateSeq (k + 1)).1 y₂ := by
        intro hend
        rcases hpump_after with hr | hg
        · exact hr
        · have hsub : k + 1 + 13 - test18EpochStart j = test18EpochLen j := by
            rw [hend]; change test18EpochStart j + test18EpochLen j - test18EpochStart j = test18EpochLen j; omega
          rw [hsub] at hg
          have hpow_ge : (3 / 4 : ℝ) * (1 / 6 : ℝ) * (y₂ : ℝ) ≤ (3 : ℝ) ^ (test18EpochLen j) * test18Beta := by
            have hy2ub : (y₂ : ℝ) ≤ 7 * (3 : ℝ) ^ 13 * ((j + 1 : ℕ) : ℝ) ^ 5 := by
              exact_mod_cast (targetY_succ_bounds_39a j).2.1
            have hlog_pow : ((j + 1 : ℕ) : ℝ) ^ 5 ≤ (3 : ℝ) ^ (5 * (Nat.log 2 (j + 1) + 1)) := by
              have h2lt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (j + 1)
              have h3le : j + 1 ≤ 3 ^ (Nat.log 2 (j + 1) + 1) := h2lt.le.trans (Nat.pow_le_pow_left (by decide) _)
              have h5 : (j + 1) ^ 5 ≤ (3 ^ (Nat.log 2 (j + 1) + 1)) ^ 5 := Nat.pow_le_pow_left h3le 5
              rw [← pow_mul, mul_comm] at h5; exact_mod_cast h5
            have hlen : (3 : ℝ) ^ (test18EpochLen j) = (3 : ℝ) ^ test18L0 * (3 : ℝ) ^ (5 * (Nat.log 2 (j + 1) + 1)) := by
              unfold test18EpochLen; rw [pow_add]
            rw [hlen]
            calc (3 / 4 : ℝ) * (1 / 6 : ℝ) * (y₂ : ℝ)
                ≤ (3 / 4 : ℝ) * (1 / 6 : ℝ) * (7 * (3 : ℝ) ^ 13 * ((j + 1 : ℕ) : ℝ) ^ 5) :=
                  mul_le_mul_of_nonneg_left hy2ub (by norm_num)
              _ ≤ (7 * (3 : ℝ) ^ 13 * (1 / 6 : ℝ)) * ((j + 1 : ℕ) : ℝ) ^ 5 := by
                  linarith [show (0 : ℝ) ≤ (3 : ℝ) ^ 13 * ((j + 1 : ℕ) : ℝ) ^ 5 by positivity]
              _ ≤ ((3 : ℝ) ^ test18L0 * test18Beta) * (3 : ℝ) ^ (5 * (Nat.log 2 (j + 1) + 1)) :=
                  mul_le_mul test18L0_pow_bound hlog_pow (by positivity) (mul_nonneg (by positivity) test18Beta_pos.le)
              _ = (3 : ℝ) ^ test18L0 * (3 : ℝ) ^ (5 * (Nat.log 2 (j + 1) + 1)) * test18Beta := by ring
          have hδb : (3 / 4 : ℝ) * (test18StateSeq (k + 1)).2 * (y₂ : ℝ) ≤ (3 / 4 : ℝ) * (1 / 6 : ℝ) * (y₂ : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hδ_next_le.trans hδle) (by norm_num : (0 : ℝ) ≤ 3 / 4))
              (Nat.cast_nonneg (α := ℝ) y₂)
          exact (hδb.trans hpow_ge).trans hg
      have huntouch_next : ∀ j' : ℕ, k + 1 + 13 ≤ test18EpochStart j' → ∀ x : ℕ,
          x % 3 ^ (13 + (code27 j').2) = targetY (j' + 1) % 3 ^ (13 + (code27 j').2) →
          (test18StateSeq (k + 1)).1 x = syrDensity 13 5 := by
        intro j' hj' x hx
        rw [hρ_eq]; dsimp only
        have hjj' : j < j' := by
          by_contra hle; have := test18EpochStart_strictMono.monotone (not_lt.1 hle); have := hj_spec.1; omega
        have hne1 : x % 3 ^ n ≠ y₁ % 3 ^ n := by
          intro heq; dsimp only [y₁] at heq
          cases hj_eq : j with
          | zero =>
            rw [hj_eq] at heq
            have hdvd1 : 3 ^ 13 ∣ 3 ^ n := pow_dvd_pow 3 (by omega)
            have hdvd2 : 3 ^ 13 ∣ 3 ^ (13 + (code27 j').2) := pow_dvd_pow 3 (by omega)
            have h5 : x % 3 ^ 13 = 5 := by
              rw [← Nat.mod_mod_of_dvd x hdvd2, hx, Nat.mod_mod_of_dvd _ hdvd2, targetY_succ_mod_thirteen_39a]
            have h1 : x % 3 ^ 13 = 1 % 3 ^ 13 := by
              change x % 3 ^ n = 1 % 3 ^ n at heq
              rw [← Nat.mod_mod_of_dvd x hdvd1, heq, Nat.mod_mod_of_dvd 1 hdvd1]
            rw [h5] at h1; exact absurd h1 (by decide)
          | succ j0 =>
            rw [hj_eq] at heq hjj'
            have hdep1 : 13 + min (code27 j0).2 (code27 j').2 ≤ n := by
              have h1 := test18Code_depth_le_start j0
              have h2 : test18EpochStart j0 ≤ n :=
                (test18EpochStart_strictMono.monotone (show j0 ≤ j0 + 1 by omega)).trans (by rw [← hj_eq]; exact hj_spec.1)
              omega
            have hdep2 : 13 + min (code27 j0).2 (code27 j').2 ≤ 13 + (code27 j').2 := by omega
            have hcol : targetY (j0 + 1) % 3 ^ (13 + min (code27 j0).2 (code27 j').2) =
                targetY (j' + 1) % 3 ^ (13 + min (code27 j0).2 (code27 j').2) := by
              rw [← Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hdep1), ← heq,
                  Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hdep1),
                  ← Nat.mod_mod_of_dvd x (pow_dvd_pow 3 hdep2), hx,
                  Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hdep2)]
            exact targetY_succ_disjoint_39a (by omega) hcol
        have hne2 : x % 3 ^ n ≠ y₂ % 3 ^ n := by
          intro heq
          have hdep1 : 13 + min (code27 j).2 (code27 j').2 ≤ n := by
            have := test18Code_depth_le_start j; have := hj_spec.1; omega
          have hdep2 : 13 + min (code27 j).2 (code27 j').2 ≤ 13 + (code27 j').2 := by omega
          have hcol : targetY (j + 1) % 3 ^ (13 + min (code27 j).2 (code27 j').2) =
              targetY (j' + 1) % 3 ^ (13 + min (code27 j).2 (code27 j').2) := by
            rw [← Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hdep1), ← heq,
                Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hdep1),
                ← Nat.mod_mod_of_dvd x (pow_dvd_pow 3 hdep2), hx,
                Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hdep2)]
          exact targetY_succ_disjoint_39a (by omega) hcol
        rw [martBump_zero_of_mod_ne_39a hne1, martBump_zero_of_mod_ne_39a hne2, mul_zero, mul_zero, add_zero, add_zero]
        exact huntouch j' (by omega) x hx
      refine ⟨hnn_next,
              fun x => by
                change (test18StateSeq (k + 1)).1 (x + 3 ^ (n + 1)) = (test18StateSeq (k + 1)).1 x
                rw [hρ_eq]; dsimp only; rw [hper_lift, martBump_periodic_39a, martBump_periodic_39a],
              ?_, ⟨hδ_next_pos, hδ_next_le.trans hδle⟩, ?_, huntouch_next, fun h => by omega, ?_, ?_⟩
      · change (∑ r ∈ Finset.range (3 ^ (n + 1)), (test18StateSeq (k + 1)).1 r) / (3 : ℝ) ^ (n + 1) = 1
        rw [hρ_eq]; dsimp only
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hmean_lift, martBump_sum_range_39a, martBump_sum_range_39a, mul_zero, mul_zero, add_zero, add_zero,
            div_self (by positivity)]
      · have hDnext : test18Defect (k + 1 + 13) =
            test18Defect (k + 13) + test18Amp1 k * bumpDefect n y₁ + test18Amp2 k * bumpDefect n y₂ := by
          have hDk : test18Defect (k + 13) =
              ∑' x : ℕ, if x % 2 = 1 then (test18StateSeq k).1 x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0 := by
            unfold test18Defect; exact tsum_congr fun x => by rw [test18Rho_ge13 k x]
          rw [hDk]; unfold test18Defect bumpDefect
          have hc : ∀ x : ℕ, (if x % 2 = 1 then test18Rho (k + 1 + 13) x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0) =
              ((if x % 2 = 1 then (test18StateSeq k).1 x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0) +
               test18Amp1 k * (if x % 2 = 1 then martBump n y₁ x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0)) +
              test18Amp2 k * (if x % 2 = 1 then martBump n y₂ x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0) := by
            intro x; rw [test18Rho_ge13 (k + 1) x, hρ_eq]; dsimp only; split_ifs <;> ring
          simp_rw [hc]
          rw [(hρ_sum.add ((summable_martBump_defect_39a n y₁).mul_left _)).tsum_add
              ((summable_martBump_defect_39a n y₂).mul_left _),
              hρ_sum.tsum_add ((summable_martBump_defect_39a n y₁).mul_left _),
              tsum_mul_left, tsum_mul_left]
        rw [hDnext, hDeq, hδ_eq]; ring
      · intro _
        by_cases hsame : n + 1 < test18EpochStart (j + 1)
        · have heq_ep : test18EpochOf (k + 1 + 13) = j := test18EpochOf_eq (by omega) hsame
          rw [heq_ep, hρ_eq]; dsimp only
          have hmb11 : martBump n y₁ y₁ = 1 := by unfold martBump; simp
          rw [hmb11, hmb21, mul_one, mul_zero, add_zero]
          have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_next_le (by norm_num : (0 : ℝ) ≤ 3 / 4))
            (Nat.cast_nonneg (α := ℝ) y₁)
          linarith [hact hk2ge]
        · have hend : n + 1 = test18EpochStart (j + 1) := by have := hj_spec.2; omega
          have heq_ep : test18EpochOf (k + 1 + 13) = j + 1 :=
            test18EpochOf_eq (by omega) (by change n + 1 < test18EpochStart (j + 1) + test18EpochLen (j + 1); have := test18EpochLen_ge_ten (j + 1); omega)
          rw [heq_ep]; exact hpump_end hend
      · intro j' hlo hhi
        by_cases hj'eq : j' = j
        · subst hj'eq; exact hpump_after
        · have hj'_eq1 : j' = j + 1 := by
            have h1 : j' ≤ j + 1 := by
              by_contra hgt; have := test18EpochStart_strictMono.monotone (show j + 2 ≤ j' by omega)
              have h2 := test18EpochLen_ge_ten (j + 1); change test18EpochStart (j + 1) + test18EpochLen (j + 1) ≤ test18EpochStart j' at this
              omega
            have h2 : j ≤ j' := by
              by_contra hlt; have := test18EpochStart_strictMono.monotone (show j' + 1 ≤ j by omega); omega
            omega
          subst hj'_eq1
          have hend : k + 1 + 13 = test18EpochStart (j + 1) := by have := hj_spec.2; omega
          rw [hend, Nat.sub_self, pow_zero, one_mul]; right
          rw [huntouch_next (j + 1) (by omega) (targetY (j + 2)) rfl]
          exact test18Beta_le_syrDensity_13_5

private lemma test18Amp_nonneg (k : ℕ) : 0 ≤ test18Amp1 k ∧ 0 ≤ test18Amp2 k := by
  have hδpos := (test18Inv k).2.2.2.1.1
  by_cases hk2 : k < 2
  · unfold test18Amp1 test18Amp2; simp only [hk2, ↓reduceIte]
    have hA1 := bumpHarm_bounds_39a (k + 13) 1 (by norm_num) (by have : 3 ^ 1 ≤ 3 ^ (k + 13) := Nat.pow_le_pow_right (by decide) (by omega); omega)
    have hA1p : 0 < bumpHarm (k + 13) 1 := (by norm_num : (0 : ℝ) < 2 / (3 * (1 : ℕ))).trans_le hA1.1
    exact ⟨div_nonneg hδpos.le hA1p.le, le_rfl⟩
  · have hn15 : 15 ≤ k + 13 := by omega
    have hsp := test18EpochOf_spec hn15
    have hA1 := bumpHarm_bounds_39a (k + 13) (targetY (test18EpochOf (k + 13))) (targetY_pos_39a _) (test18Target_active_lt_pow hn15)
    have hA2 := bumpHarm_bounds_39a (k + 13) (targetY (test18EpochOf (k + 13) + 1)) (targetY_pos_39a _) (test18Target_lt_pow hsp.1)
    have hA1p : 0 < bumpHarm (k + 13) (targetY (test18EpochOf (k + 13))) :=
      (div_pos (by norm_num) (mul_pos (by norm_num) (Nat.cast_pos.2 (targetY_pos_39a _)))).trans_le hA1.1
    have hA2p : 0 < bumpHarm (k + 13) (targetY (test18EpochOf (k + 13) + 1)) :=
      (div_pos (by norm_num) (mul_pos (by norm_num) (Nat.cast_pos.2 (targetY_pos_39a _)))).trans_le hA2.1
    have ha2 : 0 ≤ test18Amp2 k := by
      unfold test18Amp2; simp only [hk2, ↓reduceIte]
      exact le_min (by linarith [(test18Inv k).1 (targetY (test18EpochOf (k + 13) + 1))]) (by positivity)
    have hbud : test18Amp2 k * bumpHarm (k + 13) (targetY (test18EpochOf (k + 13) + 1)) ≤ (3 / 4 : ℝ) * (test18StateSeq k).2 := by
      unfold test18Amp2; simp only [hk2, ↓reduceIte]; exact (le_div_iff₀ hA2p).1 (min_le_right _ _)
    have ha1 : 0 ≤ test18Amp1 k := by
      unfold test18Amp1; simp only [hk2, ↓reduceIte]
      exact div_nonneg (by unfold test18Amp2 at hbud; simp only [hk2, ↓reduceIte] at hbud; linarith) hA1p.le
    exact ⟨ha1, ha2⟩

/-- Strict positive residual floor `δ_∞ = ⨅_k test18Delta k > 0`. -/
private lemma test18_delta_pos_floor :
    ∃ δ_inf : ℝ, 0 < δ_inf ∧ (∀ k : ℕ, δ_inf ≤ test18Delta k) ∧
      Tendsto (fun n : ℕ => test18Defect n - (1 / 2 : ℝ) * Real.log (4 / 3)) atTop (nhds (-δ_inf)) := by
  have hδ_anti : Antitone test18Delta := antitone_nat_of_succ_le fun k => by
    unfold test18Delta
    have hamp := test18Amp_nonneg k
    by_cases hk2 : k < 2
    · rw [(test18StateSeq_succ_warmup hk2).2]
      have hB := (bumpDefect_bounds_39a (k + 13) 1 (by norm_num)
        (by have : 3 ^ 1 ≤ 3 ^ (k + 13) := Nat.pow_le_pow_right (by decide) (by omega); omega)).1
      linarith [mul_nonneg hamp.1 hB.le]
    · rw [(test18StateSeq_succ_epoch hk2).2]
      have hn15 : 15 ≤ k + 13 := by omega
      have hB1 := (bumpDefect_bounds_39a (k + 13) _ (targetY_odd_39a _) (test18Target_active_lt_pow hn15)).1
      have hB2 := (bumpDefect_bounds_39a (k + 13) _ (targetY_odd_39a _) (test18Target_lt_pow (test18EpochOf_spec hn15).1)).1
      linarith [mul_nonneg hamp.1 hB1.le, mul_nonneg hamp.2 hB2.le]
  set k₁ : ℕ := test18EpochStart 1 - 13
  have hk₁_pos : 0 < test18Delta k₁ := (test18Inv k₁).2.2.2.1.1
  let rRate : ℕ → ℝ := fun k => 2 / ((3 : ℝ) ^ 13 * ((test18EpochOf (k + 13) : ℕ) : ℝ) ^ 3)
  have hexp_le : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → Real.exp (-2 * u) ≤ 1 - u := fun u hu0 hu1 => by
    have h1 := Real.add_one_le_exp (2 * u)
    have hmul : 1 ≤ (1 - u) * Real.exp (2 * u) := by nlinarith
    have hinv : Real.exp (-2 * u) = (Real.exp (2 * u))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    rw [hinv, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]; linarith
  have hstep_ratio : ∀ i : ℕ, test18Delta (k₁ + i) * Real.exp (-2 * rRate (k₁ + i)) ≤ test18Delta (k₁ + i + 1) := by
    intro i; set k := k₁ + i
    have hkn : test18EpochStart 1 ≤ k + 13 := by have := test18EpochStart_ge 1; omega
    have hn15 : 15 ≤ k + 13 := by have := test18EpochStart_ge 1; omega
    have hk2 : ¬ k < 2 := by have := test18EpochStart_ge 1; omega
    set j := test18EpochOf (k + 13)
    have hj_spec := test18EpochOf_spec hn15
    have hj1 : 1 ≤ j := by
      by_contra h0; have hj0 : j = 0 := by omega
      have hlt : k + 13 < test18EpochStart (j + 1) := hj_spec.2
      rw [hj0] at hlt; change k + 13 < test18EpochStart 1 at hlt; omega
    have hy1_lb : (3 : ℝ) ^ 13 * (j : ℝ) ^ 3 ≤ 4 * (targetY j : ℝ) := by
      have hj_eq : j = (j - 1) + 1 := by omega
      rw [hj_eq]; exact_mod_cast (targetY_succ_bounds_39a (j - 1)).1
    have hy2_lb : (3 : ℝ) ^ 13 * (j : ℝ) ^ 3 ≤ 4 * (targetY (j + 1) : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left (3 ^ 13) (Nat.pow_le_pow_left (Nat.le_succ j) 3)).trans (targetY_succ_bounds_39a j).1
    have hBA1 := bumpDefect_div_bumpHarm_le_39a (k + 13) (targetY j) (targetY_odd_39a j) (test18Target_active_lt_pow hn15)
    have hBA2 := bumpDefect_div_bumpHarm_le_39a (k + 13) (targetY (j + 1)) (targetY_odd_39a (j + 1)) (test18Target_lt_pow hj_spec.1)
    have hA2 := bumpHarm_bounds_39a (k + 13) (targetY (j + 1)) (targetY_pos_39a (j + 1)) (test18Target_lt_pow hj_spec.1)
    have hA2pos : 0 < bumpHarm (k + 13) (targetY (j + 1)) :=
      (div_pos (by norm_num) (mul_pos (by norm_num) (Nat.cast_pos.2 (targetY_pos_39a (j + 1))))).trans_le hA2.1
    have hr_ge1 : 1 / (2 * (targetY j : ℝ)) ≤ rRate k := by
      dsimp [rRate, j]; rw [div_le_div_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.2 (targetY_pos_39a j))) (by positivity)]; linarith
    have hr_ge2 : 1 / (2 * (targetY (j + 1) : ℝ)) ≤ rRate k := by
      dsimp [rRate, j]; rw [div_le_div_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.2 (targetY_pos_39a (j + 1)))) (by positivity)]; linarith
    have hr_half : rRate k ≤ 1 / 2 := by
      dsimp [rRate]
      have hj3 : (1 : ℝ) ≤ ((j : ℕ) : ℝ) ^ 3 := by exact_mod_cast Nat.one_le_pow 3 j hj1
      rw [div_le_iff₀ (by positivity)]; nlinarith [show (4 : ℝ) ≤ (3 : ℝ) ^ 13 by norm_num]
    have hδpos : 0 < test18Delta k := (test18Inv k).2.2.2.1.1
    have hamp := test18Amp_nonneg k
    have hdrop : test18Delta k * (1 - rRate k) ≤ test18Delta (k + 1) := by
      unfold test18Delta; rw [(test18StateSeq_succ_epoch hk2).2]
      set s₂ := test18Amp2 k * bumpHarm (k + 13) (targetY (j + 1))
      set s₁ := (test18StateSeq k).2 - s₂
      have hs2_nn : 0 ≤ s₂ := mul_nonneg hamp.2 hA2pos.le
      have ha2_eq : test18Amp2 k = min (2 * (test18StateSeq k).1 (targetY (j + 1)))
          (((3 / 4 : ℝ) * (test18StateSeq k).2) / bumpHarm (k + 13) (targetY (j + 1))) := by
        unfold test18Amp2; simp only [hk2, ↓reduceIte]; rfl
      have ha1_eq : test18Amp1 k = s₁ / bumpHarm (k + 13) (targetY j) := by
        unfold test18Amp1; simp only [hk2, ↓reduceIte]; rw [← ha2_eq]
      have hs1_nn : 0 ≤ s₁ := by
        have hbud : s₂ ≤ (3 / 4 : ℝ) * (test18StateSeq k).2 := by
          dsimp [s₂]; rw [ha2_eq]; exact (le_div_iff₀ hA2pos).1 (min_le_right _ _)
        dsimp [s₁]; linarith
      have h1 : test18Amp1 k * bumpDefect (k + 13) (targetY j) ≤ s₁ * rRate k := by
        rw [ha1_eq, div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hBA1.trans hr_ge1) hs1_nn
      have h2 : test18Amp2 k * bumpDefect (k + 13) (targetY (j + 1)) ≤ s₂ * rRate k := by
        rw [show test18Amp2 k * bumpDefect (k + 13) (targetY (j + 1)) =
            s₂ * (bumpDefect (k + 13) (targetY (j + 1)) / bumpHarm (k + 13) (targetY (j + 1))) by dsimp [s₂]; field_simp [hA2pos.ne']]
        exact mul_le_mul_of_nonneg_left (hBA2.trans hr_ge2) hs2_nn
      dsimp [s₁, s₂] at h1 h2; linarith
    exact (mul_le_mul_of_nonneg_left (hexp_le (rRate k) (by dsimp [rRate]; positivity) hr_half) hδpos.le).trans hdrop
  have hr_sum_bdd : ∃ S : ℝ, ∀ m : ℕ, ∑ i ∈ Finset.range m, rRate (k₁ + i) ≤ S := by
    have hsq0 : Summable (fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2) := by simp [Real.summable_nat_pow_inv]
    have hsq := hsq0.mul_left (4 * (test18L0 + 10 : ℝ) / (3 : ℝ) ^ 13)
    refine ⟨∑' j : ℕ, (4 * (test18L0 + 10 : ℝ) / (3 : ℝ) ^ 13) * ((1 : ℝ) / (j : ℝ) ^ 2), fun m => ?_⟩
    have hmaps : ∀ i ∈ Finset.range m, test18EpochOf (k₁ + i + 13) ∈ Finset.range (m + 2) := by
      intro i hi; have him := Finset.mem_range.1 hi
      have hsp := test18EpochOf_spec (show 15 ≤ k₁ + i + 13 by have := test18EpochStart_ge 1; omega)
      have hj_le : test18EpochOf (k₁ + i + 13) ≤ i + 1 := by
        by_contra hgt
        have hstep_ge : ∀ t : ℕ, test18EpochStart 1 + 10 * t ≤ test18EpochStart (1 + t) := by
          intro t; induction t with
          | zero => simp
          | succ t' iht =>
            change test18EpochStart 1 + 10 * (t' + 1) ≤ test18EpochStart (1 + t') + test18EpochLen (1 + t')
            have := test18EpochLen_ge_ten (1 + t'); omega
        have h3 := hstep_ge (i + 1)
        have h4 := test18EpochStart_strictMono.monotone (show 1 + (i + 1) ≤ test18EpochOf (k₁ + i + 13) by omega)
        have : k₁ + 13 = test18EpochStart 1 := by have := test18EpochStart_ge 1; omega
        omega
      exact Finset.mem_range.2 (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => test18EpochOf (k₁ + i + 13)) hmaps]
    refine (Finset.sum_le_sum fun j _ => ?_).trans (hsq.sum_le_tsum (Finset.range (m + 2)) fun _ _ => by positivity)
    by_cases hj0 : j = 0
    · subst hj0
      have hempty : (Finset.range m).filter (fun i => test18EpochOf (k₁ + i + 13) = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro i _ heq
        have hsp := test18EpochOf_spec (show 15 ≤ k₁ + i + 13 by have := test18EpochStart_ge 1; omega)
        rw [heq] at hsp; have : k₁ + 13 = test18EpochStart 1 := by have := test18EpochStart_ge 1; omega
        have hlt : k₁ + i + 13 < test18EpochStart 1 := hsp.2
        omega
      rw [hempty, Finset.sum_empty]; positivity
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hcard : ((Finset.range m).filter (fun i => test18EpochOf (k₁ + i + 13) = j)).card ≤ test18EpochLen j := by
        have hsub : (Finset.range m).filter (fun i => test18EpochOf (k₁ + i + 13) = j) ⊆
            Finset.Ico (test18EpochStart j - test18EpochStart 1) (test18EpochStart (j + 1) - test18EpochStart 1) := by
          intro i hi; have heq := (Finset.mem_filter.1 hi).2
          have hsp := test18EpochOf_spec (show 15 ≤ k₁ + i + 13 by have := test18EpochStart_ge 1; omega)
          rw [heq] at hsp
          have : k₁ + 13 = test18EpochStart 1 := by have := test18EpochStart_ge 1; omega
          have := test18EpochStart_strictMono.monotone hj1
          exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
        have h1 := Finset.card_le_card hsub; rw [Nat.card_Ico] at h1
        have := test18EpochStart_strictMono.monotone hj1
        have hnext : test18EpochStart (j + 1) = test18EpochStart j + test18EpochLen j := rfl
        omega
      have hconst : ∀ i ∈ (Finset.range m).filter (fun i => test18EpochOf (k₁ + i + 13) = j),
          rRate (k₁ + i) = 2 / ((3 : ℝ) ^ 13 * (j : ℝ) ^ 3) := fun i hi => by
        dsimp [rRate]; rw [(Finset.mem_filter.1 hi).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard_r : (((Finset.range m).filter (fun i => test18EpochOf (k₁ + i + 13) = j)).card : ℝ) ≤
          2 * (test18L0 + 10 : ℝ) * (j : ℝ) := by
        exact_mod_cast hcard.trans (by have := test18EpochLen_ub j; nlinarith)
      calc (((Finset.range m).filter (fun i => test18EpochOf (k₁ + i + 13) = j)).card : ℝ) *
            (2 / ((3 : ℝ) ^ 13 * (j : ℝ) ^ 3))
          ≤ (2 * (test18L0 + 10 : ℝ) * (j : ℝ)) * (2 / ((3 : ℝ) ^ 13 * (j : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_right hcard_r (by positivity)
        _ = (4 * (test18L0 + 10 : ℝ) / (3 : ℝ) ^ 13) * ((1 : ℝ) / (j : ℝ) ^ 2) := by
            have hjr : (j : ℝ) ≠ 0 := by exact_mod_cast hj0
            field_simp [hjr]; ring
  rcases hr_sum_bdd with ⟨S, hS⟩
  have hδ_floor : ∀ m : ℕ, test18Delta k₁ * Real.exp (-2 * S) ≤ test18Delta (k₁ + m) := by
    have hind : ∀ m : ℕ, test18Delta k₁ * Real.exp (-2 * ∑ i ∈ Finset.range m, rRate (k₁ + i)) ≤ test18Delta (k₁ + m) := by
      intro m; induction m with
      | zero => simp
      | succ t iht =>
        rw [Finset.sum_range_succ, mul_add, Real.exp_add, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_right iht (Real.exp_pos _).le).trans (hstep_ratio t)
    intro m
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hS m])) hk₁_pos.le).trans (hind m)
  have hδ_bdd : BddBelow (Set.range test18Delta) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (test18Inv k).2.2.2.1.1.le⟩
  have hδ_tendsto := tendsto_atTop_ciInf hδ_anti hδ_bdd
  set δ_inf := ⨅ k : ℕ, test18Delta k
  have hinf_pos : 0 < δ_inf := by
    have hge : test18Delta k₁ * Real.exp (-2 * S) ≤ δ_inf := le_ciInf fun k => by
      by_cases hk : k ≤ k₁
      · exact (hδ_floor 0).trans (by simpa using hδ_anti hk)
      · rw [show k = k₁ + (k - k₁) by omega]; exact hδ_floor (k - k₁)
    exact (mul_pos hk₁_pos (Real.exp_pos _)).trans_le hge
  refine ⟨δ_inf, hinf_pos, fun k => ciInf_le hδ_bdd k, ?_⟩
  have hshift : Tendsto (fun k : ℕ => test18Defect (k + 13) - (1 / 2 : ℝ) * Real.log (4 / 3))
      atTop (nhds (-δ_inf)) := by
    have hEq : (fun k : ℕ => test18Defect (k + 13) - (1 / 2 : ℝ) * Real.log (4 / 3)) = fun k => -test18Delta k := by
      funext k; unfold test18Delta; rw [(test18Inv k).2.2.2.2.1]; ring
    rw [hEq]; exact hδ_tendsto.neg
  exact (tendsto_add_atTop_iff_nat 13).1 hshift

/-- Every fixed `y` becomes eventually constant along `test18Rho n y`. -/
private lemma test18Rho_eventually_const (y : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, test18Rho n y = test18Rho N y := by
  set N := max (test18EpochStart (y + 2)) (y + 15)
  refine ⟨N, fun n hn => ?_⟩
  have hstep : ∀ m : ℕ, N ≤ m → test18Rho (m + 1) y = test18Rho m y := by
    intro m hm
    have hm15 : 15 ≤ m := by omega
    have hk2 : ¬ (m - 13 < 2) := by omega
    have hmeq : m = (m - 13) + 13 := by omega
    have hm1eq : m + 1 = ((m - 13) + 1) + 13 := by omega
    have hm_sub : m - 13 + 13 = m := by omega
    rw [hm1eq, test18Rho_ge13, (test18StateSeq_succ_epoch hk2).1, hmeq, test18Rho_ge13]
    dsimp only
    simp only [hm_sub]
    set j := test18EpochOf m
    have hj_spec : test18EpochStart j ≤ m ∧ m < test18EpochStart (j + 1) := test18EpochOf_spec hm15
    have hj_ge : y + 2 ≤ j := by
      by_contra hlt
      have hle : test18EpochStart (j + 1) ≤ test18EpochStart (y + 2) :=
        test18EpochStart_strictMono.monotone (by omega)
      have hN1 : test18EpochStart (y + 2) ≤ N := le_max_left _ _
      omega
    have hy_lt : y < 3 ^ m := lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 3))
      (Nat.pow_le_pow_right (by decide) (by omega))
    have hy1_gt : y < targetY j := by
      have h1 := (targetY_succ_bounds_39a (j - 1)).1
      rw [show j - 1 + 1 = j by omega] at h1
      have h313 : 4 ≤ 3 ^ 13 := by decide
      have hj3 : y + 1 ≤ j ^ 3 := by
        have h1' : j ≤ j ^ 3 := Nat.le_self_pow (by decide) j
        omega
      nlinarith
    have hy2_gt : y < targetY (j + 1) := by
      have h1 := (targetY_succ_bounds_39a j).1
      have h313 : 4 ≤ 3 ^ 13 := by decide
      have hj3 : y + 1 ≤ (j + 1) ^ 3 := by
        have h1' : j + 1 ≤ (j + 1) ^ 3 := Nat.le_self_pow (by decide) (j + 1)
        omega
      nlinarith
    have hne1 : y % 3 ^ m ≠ targetY j % 3 ^ m := by
      rw [Nat.mod_eq_of_lt hy_lt, Nat.mod_eq_of_lt (show targetY j < 3 ^ m from test18Target_active_lt_pow hm15)]; omega
    have hne2 : y % 3 ^ m ≠ targetY (j + 1) % 3 ^ m := by
      rw [Nat.mod_eq_of_lt hy_lt, Nat.mod_eq_of_lt (test18Target_lt_pow hj_spec.1)]; omega
    rw [martBump_zero_of_mod_ne_39a hne1, martBump_zero_of_mod_ne_39a hne2, mul_zero, mul_zero, add_zero, add_zero]
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [hstep m hm, ih]

/-- Pointwise limit `h̃(y) = lim_{n → ∞} ρ̃_n(y)` of the Test-18 countermodel. -/
noncomputable def test18Limit (y : ℕ) : ℝ :=
  test18Rho (Classical.choose (test18Rho_eventually_const y)) y

private lemma test18Rho_tendsto_limit (y : ℕ) :
    Tendsto (fun n : ℕ => test18Rho n y) atTop (nhds (test18Limit y)) := by
  refine tendsto_atTop_of_eventually_const (i₀ := Classical.choose (test18Rho_eventually_const y)) ?_
  exact Classical.choose_spec (test18Rho_eventually_const y)

/-- Single-period excess `Δ̃_k = (1 / (2 * 3^k)) * ∑_{y < 2 * 3^k odd} (h̃(y) - ρ̃_k(y))`
of the Test-18 ternary-martingale countermodel. -/
noncomputable def test18PeriodExcess (k : ℕ) : ℝ :=
  (1 / (2 * (3 : ℝ) ^ k)) * ∑ y ∈ oddBelow (2 * 3 ^ k), (test18Limit y - test18Rho k y)

/-- Key positivity lemma for Test-18 bumps on the first period:
for every `n ≥ k`, odd `y₀ < 3 ^ n`, and odd `y < 2 * 3 ^ k`, `martBump n y₀ y = 1` if `y = y₀`
and `0` otherwise (neither negative representative `y₀ + 2·3^n, y₀ + 4·3^n` lies below `2·3^k`). -/
private lemma martBump_sum_oddBelow_eq {k n y₀ : ℕ} (hkn : k ≤ n) (hy₀_odd : y₀ % 2 = 1) (hy₀_lt : y₀ < 3 ^ n) :
    ∑ y ∈ oddBelow (2 * 3 ^ k), martBump n y₀ y = if y₀ < 2 * 3 ^ k then 1 else 0 := by
  have hterm : ∀ y ∈ oddBelow (2 * 3 ^ k), martBump n y₀ y = if y = y₀ then 1 else 0 := by
    intro y hy
    have hmem := Finset.mem_filter.mp hy
    have hy_lt : y < 2 * 3 ^ k := Finset.mem_range.mp hmem.1
    have hy_odd : y % 2 = 1 := hmem.2
    by_cases hyy : y = y₀
    · subst hyy; unfold martBump; simp
    · simp only [hyy, ↓reduceIte]
      refine martBump_zero_of_mod_ne_39a ?_
      intro hmod
      rw [Nat.mod_eq_of_lt hy₀_lt] at hmod
      have h3le : 3 ^ k ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hkn
      have h3odd : (3 ^ n) % 2 = 1 := by rw [Nat.pow_mod]; simp
      have hdm : y = y % 3 ^ n + (y / 3 ^ n) * 3 ^ n := by linarith [Nat.div_add_mod y (3 ^ n)]
      rw [hmod] at hdm
      have hq_lt : y / 3 ^ n < 2 := by
        have : (y / 3 ^ n) * 3 ^ n ≤ y := by omega
        nlinarith
      interval_cases hq : y / 3 ^ n
      · omega
      · rw [one_mul] at hdm; omega
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hlt
  · rw [Finset.sum_eq_single y₀]
    · simp
    · intro y _ hne; simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hy₀_odd⟩))
  · exact Finset.sum_eq_zero fun y hy => by
      have hylt : y < 2 * 3 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      simp [show y ≠ y₀ by omega]

/-- **Pillar 1.3a — Test-18 Martingale Invariants (`test18_martingale_invariants`):**
`test18Rho` / `test18Defect` reproduces Wave 37B's Test-18 countermodel invariants: agrees with
`syrDensity` through depth `13`, nonnegative, `3^n`-periodic, Haar mean `1`, exact ternary
martingale, and `lim_{n → ∞} (test18Defect n - (1 / 2) log(4 / 3)) < 0`. -/
theorem test18_martingale_invariants :
    (∀ n ≤ 13, ∀ x : ℕ, test18Rho n x = syrDensity n x) ∧
    (∀ n x : ℕ, 0 ≤ test18Rho n x) ∧
    (∀ n x : ℕ, test18Rho n (x + 3 ^ n) = test18Rho n x) ∧
    (∀ n : ℕ, (∑ r ∈ Finset.range (3 ^ n), test18Rho n r) / (3 ^ n : ℝ) = 1) ∧
    (∃ L : ℝ, L < 0 ∧ Tendsto (fun n : ℕ => test18Defect n - (1 / 2 : ℝ) * Real.log (4 / 3)) atTop (nhds L)) := by
  obtain ⟨δ_inf, hδ_pos, _, htend⟩ := test18_delta_pos_floor
  refine ⟨fun n hn x => test18Rho_le13 hn x, ?_, ?_, ?_, ⟨-δ_inf, neg_lt_zero.mpr hδ_pos, htend⟩⟩
  · intro n x; by_cases hn : n ≤ 13
    · rw [test18Rho_le13 hn]; exact syrDensity_nonneg n x
    · rw [show n = (n - 13) + 13 by omega, test18Rho_ge13]; exact (test18Inv (n - 13)).1 x
  · intro n x; by_cases hn : n ≤ 13
    · rw [test18Rho_le13 hn, test18Rho_le13 hn]; exact syrDensity_periodic_39a n x
    · rw [show n = (n - 13) + 13 by omega, test18Rho_ge13, test18Rho_ge13]; exact (test18Inv (n - 13)).2.1 x
  · intro n; by_cases hn : n ≤ 13
    · rw [Finset.sum_congr rfl fun r _ => test18Rho_le13 hn r]; exact syrDensity_haar_mean_one_39a n
    · rw [show n = (n - 13) + 13 by omega, Finset.sum_congr rfl fun r _ => test18Rho_ge13 (n - 13) r]
      exact (test18Inv (n - 13)).2.2.1

/-- **Pillar 1.3b — Test-18 Martingale Period-Excess Exponential Blowup
(`test18_martingale_period_excess_exp_blowup`):**
On Wave 37B's Test-18 ternary-martingale countermodel,
`∃ c > 0, ∃ k₀, ∀ k ≥ k₀, c * k * 2^{k / 3} ≤ test18PeriodExcess k`, and consequently
`Tendsto test18PeriodExcess atTop atTop`! -/
theorem test18_martingale_period_excess_exp_blowup :
    (∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      c * (k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 3) ≤ test18PeriodExcess k) ∧
    Tendsto test18PeriodExcess atTop atTop := by
  obtain ⟨δ_inf, hδ_pos, hδ_floor, _⟩ := test18_delta_pos_floor
  -- Step 1: Every post-`k` step (`k ≥ 15`, `n ≥ k`) adds a nonnegative amount to the `oddBelow (2 * 3^k)` sum
  have hstep_sum : ∀ k n : ℕ, 15 ≤ k → k ≤ n →
      ∑ y ∈ oddBelow (2 * 3 ^ k), (test18Rho (n + 1) y - test18Rho n y) =
        (if targetY (test18EpochOf n) < 2 * 3 ^ k then test18Amp1 (n - 13) else 0) +
        (if targetY (test18EpochOf n + 1) < 2 * 3 ^ k then test18Amp2 (n - 13) else 0) := by
    intro k n hk15 hkn
    have hn15 : 15 ≤ n := le_trans hk15 hkn
    have hk2 : ¬ (n - 13 < 2) := by omega
    have hneq : n = (n - 13) + 13 := by omega
    have hn1eq : n + 1 = ((n - 13) + 1) + 13 := by omega
    have hdiff : ∀ y, test18Rho (n + 1) y - test18Rho n y =
        test18Amp1 (n - 13) * martBump n (targetY (test18EpochOf n)) y +
        test18Amp2 (n - 13) * martBump n (targetY (test18EpochOf n + 1)) y := by
      intro y
      have hn_sub : n - 13 + 13 = n := by omega
      rw [hn1eq, test18Rho_ge13, (test18StateSeq_succ_epoch hk2).1, hneq, test18Rho_ge13]
      dsimp only; simp only [hn_sub]; ring
    simp_rw [hdiff]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      martBump_sum_oddBelow_eq hkn (targetY_odd_39a _) (test18Target_active_lt_pow hn15),
      martBump_sum_oddBelow_eq hkn (targetY_odd_39a _) (test18Target_lt_pow (test18EpochOf_spec hn15).1)]
    split_ifs <;> ring
  have hstep_nn : ∀ k n : ℕ, 15 ≤ k → k ≤ n →
      0 ≤ ∑ y ∈ oddBelow (2 * 3 ^ k), (test18Rho (n + 1) y - test18Rho n y) := by
    intro k n hk15 hkn
    rw [hstep_sum k n hk15 hkn]
    have ha := test18Amp_nonneg (n - 13)
    split_ifs <;> linarith
  -- Step 2: For every `k ≥ 15` and every finite horizon `M ≥ k`,
  -- `(1 / (2 * 3^k)) * ∑_{n ∈ Ico k M} step_sum ≤ test18PeriodExcess k`.
  have hfinite_le : ∀ k M : ℕ, 15 ≤ k → k ≤ M →
      (1 / (2 * (3 : ℝ) ^ k)) *
        ∑ n ∈ Finset.Ico k M, (if targetY (test18EpochOf n) < 2 * 3 ^ k then test18Amp1 (n - 13) else 0) ≤
        test18PeriodExcess k := by
    intro k M hk15 hkM
    -- Pick a common stabilization depth `N ≥ M` for all `y ∈ oddBelow (2 * 3^k)`
    let N : ℕ := max M (Finset.sup (oddBelow (2 * 3 ^ k)) fun y => Classical.choose (test18Rho_eventually_const y))
    have hMN : M ≤ N := le_max_left _ _
    have hlim_eq : ∀ y ∈ oddBelow (2 * 3 ^ k), test18Limit y = test18Rho N y := fun y hy => by
      have hge : Classical.choose (test18Rho_eventually_const y) ≤ N :=
        (Finset.le_sup (f := fun z => Classical.choose (test18Rho_eventually_const z)) hy).trans (le_max_right _ _)
      exact (Classical.choose_spec (test18Rho_eventually_const y) N hge).symm
    have htel : ∑ y ∈ oddBelow (2 * 3 ^ k), (test18Limit y - test18Rho k y) =
        ∑ n ∈ Finset.Ico k N, ∑ y ∈ oddBelow (2 * 3 ^ k), (test18Rho (n + 1) y - test18Rho n y) := by
      rw [Finset.sum_congr rfl fun y hy => by rw [hlim_eq y hy], Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have htel_gen : ∀ N' : ℕ, k ≤ N' → test18Rho N' y - test18Rho k y =
          ∑ n ∈ Finset.Ico k N', (test18Rho (n + 1) y - test18Rho n y) := by
        intro N' hkN'
        induction N', hkN' using Nat.le_induction with
        | base => simp
        | succ m hkm ih => rw [Finset.sum_Ico_succ_top hkm, ← ih]; ring
      exact htel_gen N (hkM.trans hMN)
    unfold test18PeriodExcess
    rw [htel]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub : Finset.Ico k M ⊆ Finset.Ico k N := Finset.Ico_subset_Ico_right hMN
    calc ∑ n ∈ Finset.Ico k M, (if targetY (test18EpochOf n) < 2 * 3 ^ k then test18Amp1 (n - 13) else 0)
        ≤ ∑ n ∈ Finset.Ico k M, ∑ y ∈ oddBelow (2 * 3 ^ k), (test18Rho (n + 1) y - test18Rho n y) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [hstep_sum k n hk15 (Finset.mem_Ico.mp hn).1]
          have ha2 := (test18Amp_nonneg (n - 13)).2
          split_ifs <;> linarith
      _ ≤ ∑ n ∈ Finset.Ico k N, ∑ y ∈ oddBelow (2 * 3 ^ k), (test18Rho (n + 1) y - test18Rho n y) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => hstep_nn k n hk15 (Finset.mem_Ico.mp hn).1
  -- Step 3: Primary amplitude lower bound `test18Amp1 (n - 13) ≥ (1 / 4) * δ_inf * targetY (test18EpochOf n)`
  have hamp1_lb : ∀ n : ℕ, 15 ≤ n →
      (1 / 4 : ℝ) * δ_inf * (targetY (test18EpochOf n) : ℝ) ≤ test18Amp1 (n - 13) := by
    intro n hn15
    have hk2 : ¬ (n - 13 < 2) := by omega
    have hneq : n - 13 + 13 = n := by omega
    set j := test18EpochOf n
    have hsp := test18EpochOf_spec hn15
    have hA1 := bumpHarm_bounds_39a n (targetY j) (targetY_pos_39a j) (test18Target_active_lt_pow hn15)
    have hA2 := bumpHarm_bounds_39a n (targetY (j + 1)) (targetY_pos_39a (j + 1)) (test18Target_lt_pow hsp.1)
    have hA1p : 0 < bumpHarm n (targetY j) :=
      (div_pos (by norm_num) (mul_pos (by norm_num) (Nat.cast_pos.2 (targetY_pos_39a j)))).trans_le hA1.1
    have hA2p : 0 < bumpHarm n (targetY (j + 1)) :=
      (div_pos (by norm_num) (mul_pos (by norm_num) (Nat.cast_pos.2 (targetY_pos_39a (j + 1))))).trans_le hA2.1
    have hbud : test18Amp2 (n - 13) * bumpHarm n (targetY (j + 1)) ≤ (3 / 4 : ℝ) * test18Delta (n - 13) := by
      unfold test18Amp2 test18Delta; simp only [hk2, ↓reduceIte, hneq]
      exact (le_div_iff₀ hA2p).1 (min_le_right _ _)
    have hamp_eq : test18Amp1 (n - 13) =
        (test18Delta (n - 13) - test18Amp2 (n - 13) * bumpHarm n (targetY (j + 1))) / bumpHarm n (targetY j) := by
      unfold test18Amp1 test18Amp2 test18Delta; simp only [hk2, ↓reduceIte, hneq]; rfl
    rw [hamp_eq, le_div_iff₀ hA1p]
    have hδ := hδ_floor (n - 13)
    have hypos : (0 : ℝ) < (targetY j : ℝ) := by exact_mod_cast targetY_pos_39a j
    calc (1 / 4 : ℝ) * δ_inf * (targetY j : ℝ) * bumpHarm n (targetY j)
        ≤ (1 / 4 : ℝ) * δ_inf * (targetY j : ℝ) * (1 / (targetY j : ℝ)) :=
          mul_le_mul_of_nonneg_left hA1.2 (by positivity)
      _ = (1 / 4 : ℝ) * δ_inf := by field_simp [hypos.ne']
      _ ≤ test18Delta (n - 13) - test18Amp2 (n - 13) * bumpHarm n (targetY (j + 1)) := by linarith
  -- Step 4: Sum over the completed dyadic block `j ∈ Ico (2^t) (2^(t+1))` with `t = (k - 15) / 3`
  set c : ℝ := (5 * δ_inf) / (162 * 6 * 64)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hmain_lb : ∀ k : ℕ, 36 ≤ k →
      c * (k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 3) ≤ test18PeriodExcess k := by
    intro k hk36
    set t : ℕ := (k - 15) / 3
    have ht7 : 7 ≤ t := by omega
    have h3t_le : 3 * t + 15 ≤ k := by omega
    have hk_le : k ≤ 3 * t + 17 := by omega
    have h10pow : ∀ m : ℕ, 3 ≤ m → 3 * m + 18 ≤ 15 + 10 * 2 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ m hm ih => rw [pow_succ']; omega
    have hk_le_start : k ≤ test18EpochStart (2 ^ t) := by
      have h1 := test18EpochStart_ge (2 ^ t)
      have h2 := h10pow t (by omega)
      omega
    set M := test18EpochStart (2 ^ (t + 1))
    have hstart_le_M : test18EpochStart (2 ^ t) ≤ M :=
      test18EpochStart_strictMono.monotone (Nat.pow_le_pow_right (by decide) (Nat.le_succ t))
    have h1 := hfinite_le k M (by omega) (hk_le_start.trans hstart_le_M)
    -- Sum over `n ∈ Ico (test18EpochStart (2^t)) M` is `≤` sum over `n ∈ Ico k M`
    have hsub_ico : Finset.Ico (test18EpochStart (2 ^ t)) M ⊆ Finset.Ico k M :=
      Finset.Ico_subset_Ico_left hk_le_start
    -- Decompose `Ico (test18EpochStart (2^t)) M` into epochs `j ∈ Ico (2^t) (2^(t+1))`
    have hepoch_sum : ∀ a b : ℕ, a ≤ b →
        ∑ n ∈ Finset.Ico (test18EpochStart a) (test18EpochStart b),
          (if targetY (test18EpochOf n) < 2 * 3 ^ k then test18Amp1 (n - 13) else 0) =
        ∑ j ∈ Finset.Ico a b, ∑ n ∈ Finset.Ico (test18EpochStart j) (test18EpochStart (j + 1)),
          (if targetY (test18EpochOf n) < 2 * 3 ^ k then test18Amp1 (n - 13) else 0) := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ b hab ih =>
        rw [Finset.sum_Ico_succ_top hab, ← ih]
        rw [Finset.sum_Ico_consecutive _ (test18EpochStart_strictMono.monotone hab)
          (test18EpochStart_strictMono.monotone (Nat.le_succ b))]
    have hblock_lb :
        (2 : ℝ) ^ t * (5 * (t : ℝ)) * (δ_inf * (3 : ℝ) ^ (3 * t + 13)) ≤
          ∑ n ∈ Finset.Ico (test18EpochStart (2 ^ t)) M,
            (if targetY (test18EpochOf n) < 2 * 3 ^ k then test18Amp1 (n - 13) else 0) := by
      rw [hepoch_sum (2 ^ t) (2 ^ (t + 1)) (Nat.pow_le_pow_right (by decide) (Nat.le_succ t))]
      have hterm_j : ∀ j ∈ Finset.Ico (2 ^ t) (2 ^ (t + 1)),
          (5 * (t : ℝ)) * (δ_inf * (3 : ℝ) ^ (3 * t + 13)) ≤
            ∑ n ∈ Finset.Ico (test18EpochStart j) (test18EpochStart (j + 1)),
              (if targetY (test18EpochOf n) < 2 * 3 ^ k then test18Amp1 (n - 13) else 0) := by
        intro j hj
        rcases Finset.mem_Ico.mp hj with ⟨hj_lo, hj_hi⟩
        have hj_pos : 1 ≤ j := le_trans (Nat.one_le_pow t 2 (by decide)) hj_lo
        set j' := j - 1
        have hj_eq : j = j' + 1 := by omega
        rcases code27_block_bounds t j' (by omega) (by omega) with ⟨hc_lo, hc_hi, _⟩
        have hy_lt : targetY j < 2 * 3 ^ k := by
          rw [hj_eq]; simp only [targetY]
          have h27 : 27 ^ t = 3 ^ (3 * t) := by rw [pow_mul]; norm_num
          have h3_1 : 3 ^ 13 * 27 ^ t = 3 ^ (3 * t + 13) := by rw [h27, ← pow_add]; congr 1; omega
          have h3_2 : 3 ^ (3 * t + 15) ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) h3t_le
          have h3_3 : 3 ^ (3 * t + 15) = 9 * 3 ^ (3 * t + 13) := by
            rw [show 3 * t + 15 = (3 * t + 13) + 2 by omega, pow_add]; ring
          have h1 : 5 < 3 ^ (3 * t + 13) := by
            have : 3 ^ 2 ≤ 3 ^ (3 * t + 13) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          nlinarith
        have hy_ge : 4 * 3 ^ (3 * t + 13) ≤ targetY j := by
          rw [hj_eq]; simp only [targetY]
          have h27 : 27 ^ t = 3 ^ (3 * t) := by rw [pow_mul]; norm_num
          have h3_1 : 3 ^ 13 * 27 ^ t = 3 ^ (3 * t + 13) := by rw [h27, ← pow_add]; congr 1; omega
          nlinarith
        have hlen_ge : 5 * t ≤ test18EpochLen j := by
          unfold test18EpochLen
          have hlog : t ≤ Nat.log 2 (j + 1) := Nat.le_log_of_pow_le (by decide) (by omega)
          omega
        have hstep_n : ∀ n ∈ Finset.Ico (test18EpochStart j) (test18EpochStart (j + 1)),
            δ_inf * (3 : ℝ) ^ (3 * t + 13) ≤
              (if targetY (test18EpochOf n) < 2 * 3 ^ k then test18Amp1 (n - 13) else 0) := by
          intro n hn
          rcases Finset.mem_Ico.mp hn with ⟨hn_lo, hn_hi⟩
          have hep : test18EpochOf n = j := test18EpochOf_eq hn_lo hn_hi
          rw [hep]; simp only [hy_lt, ↓reduceIte]
          have hn15 : 15 ≤ n := (show 15 ≤ test18EpochStart j by have := test18EpochStart_ge j; omega).trans hn_lo
          have hlb := hamp1_lb n hn15
          rw [hep] at hlb
          have hy_ge_r : 4 * (3 : ℝ) ^ (3 * t + 13) ≤ (targetY j : ℝ) := by exact_mod_cast hy_ge
          nlinarith
        calc (5 * (t : ℝ)) * (δ_inf * (3 : ℝ) ^ (3 * t + 13))
            ≤ (test18EpochLen j : ℝ) * (δ_inf * (3 : ℝ) ^ (3 * t + 13)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hlen_ge) (by positivity)
          _ = ∑ _n ∈ Finset.Ico (test18EpochStart j) (test18EpochStart (j + 1)),
                (δ_inf * (3 : ℝ) ^ (3 * t + 13)) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
              congr 1; change ((test18EpochLen j : ℕ) : ℝ) = ((test18EpochStart j + test18EpochLen j - test18EpochStart j : ℕ) : ℝ)
              congr 1; omega
          _ ≤ _ := Finset.sum_le_sum hstep_n
      calc (2 : ℝ) ^ t * (5 * (t : ℝ)) * (δ_inf * (3 : ℝ) ^ (3 * t + 13))
          = (((2 ^ (t + 1) - 2 ^ t : ℕ) : ℝ)) * ((5 * (t : ℝ)) * (δ_inf * (3 : ℝ) ^ (3 * t + 13))) := by
            have hsub : 2 ^ (t + 1) - 2 ^ t = 2 ^ t := by rw [pow_succ']; omega
            rw [hsub]; push_cast; ring
        _ = ∑ _j ∈ Finset.Ico (2 ^ t) (2 ^ (t + 1)), ((5 * (t : ℝ)) * (δ_inf * (3 : ℝ) ^ (3 * t + 13))) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hterm_j
    -- Compare `(1 / (2 * 3^k)) * 2^t * 5*t * δ_inf * 3^(3t+13)` with `c * k * 2^(k/3)`
    have hsum_mono :
        ∑ n ∈ Finset.Ico (test18EpochStart (2 ^ t)) M,
          (if targetY (test18EpochOf n) < 2 * 3 ^ k then test18Amp1 (n - 13) else 0) ≤
        ∑ n ∈ Finset.Ico k M,
          (if targetY (test18EpochOf n) < 2 * 3 ^ k then test18Amp1 (n - 13) else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun n _ _ => by
        split_ifs <;> [exact (test18Amp_nonneg (n - 13)).1; exact le_rfl]
    have hpow3 : (3 : ℝ) ^ k ≤ 81 * (3 : ℝ) ^ (3 * t + 13) := by
      have hnat : 3 ^ k ≤ 3 ^ (3 * t + 17) := Nat.pow_le_pow_right (by decide) hk_le
      have h81 : 3 ^ (3 * t + 17) = 81 * 3 ^ (3 * t + 13) := by
        rw [show 3 * t + 17 = (3 * t + 13) + 4 by omega, pow_add]; ring
      rw [h81] at hnat; exact_mod_cast hnat
    have ht_ge : (k : ℝ) / 6 ≤ (t : ℝ) := by
      have : k ≤ 6 * t := by omega
      have : (k : ℝ) ≤ 6 * (t : ℝ) := by exact_mod_cast this
      linarith
    have h2pow : (2 : ℝ) ^ ((k : ℝ) / 3) ≤ 64 * (2 : ℝ) ^ t := by
      have hexp : (k : ℝ) / 3 ≤ (t : ℝ) + 6 := by
        have : (k : ℝ) ≤ 3 * (t : ℝ) + 17 := by exact_mod_cast hk_le
        linarith
      calc (2 : ℝ) ^ ((k : ℝ) / 3)
          ≤ (2 : ℝ) ^ ((t : ℝ) + 6) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = (2 : ℝ) ^ (t : ℝ) * (2 : ℝ) ^ (6 : ℝ) := Real.rpow_add (by norm_num) (t : ℝ) 6
        _ = 64 * (2 : ℝ) ^ t := by
            rw [Real.rpow_natCast, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hfinal : c * (k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 3) ≤
        (1 / (2 * (3 : ℝ) ^ k)) * ((2 : ℝ) ^ t * (5 * (t : ℝ)) * (δ_inf * (3 : ℝ) ^ (3 * t + 13))) := by
      dsimp [c]
      have h3r : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
      have h3t : (0 : ℝ) < (3 : ℝ) ^ (3 * t + 13) := by positivity
      have hdiv3 : 1 / (162 : ℝ) ≤ (3 : ℝ) ^ (3 * t + 13) / (2 * (3 : ℝ) ^ k) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      have hk2_le : ((k : ℝ) / 6) * ((2 : ℝ) ^ ((k : ℝ) / 3) / 64) ≤ (t : ℝ) * (2 : ℝ) ^ t :=
        mul_le_mul ht_ge (by linarith) (by positivity) (by positivity)
      calc (5 * δ_inf / (162 * 6 * 64)) * (k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 3)
          = (1 / 162 : ℝ) * (5 * δ_inf * (((k : ℝ) / 6) * ((2 : ℝ) ^ ((k : ℝ) / 3) / 64))) := by ring
        _ ≤ ((3 : ℝ) ^ (3 * t + 13) / (2 * (3 : ℝ) ^ k)) * (5 * δ_inf * ((t : ℝ) * (2 : ℝ) ^ t)) :=
            mul_le_mul hdiv3 (mul_le_mul_of_nonneg_left hk2_le (by positivity)) (by positivity) (by positivity)
        _ = (1 / (2 * (3 : ℝ) ^ k)) * ((2 : ℝ) ^ t * (5 * (t : ℝ)) * (δ_inf * (3 : ℝ) ^ (3 * t + 13))) := by ring
    exact hfinal.trans ((mul_le_mul_of_nonneg_left (hblock_lb.trans hsum_mono) (by positivity)).trans h1)
  refine ⟨⟨c, hc_pos, 36, hmain_lb⟩, ?_⟩
  refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨36, hmain_lb⟩) ?_
  have hlin : Tendsto (fun k : ℕ => c * (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc_pos
  refine tendsto_atTop_mono (fun k : ℕ => ?_) hlin
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 3) := Real.one_le_rpow (by norm_num) (by positivity)
  nlinarith [show 0 ≤ c * (k : ℝ) by positivity]

end Pillar1CTest18Blowup

/-! ## Section 4: Pillar 2 — Early-Tail Absolute Vanishing (`n ≤ B_k + C`) & Finite-Depth Signed Restriction Equivalence -/

section Pillar2EarlyTailAndSignedRestriction

/-- Localized source `ℓ¹` norm `‖g_m‖₁ = ∑_{z < 3^{m+1}} |locSource m z|`. -/
noncomputable def sourceL1Norm (m : ℕ) : ℝ :=
  ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z|

theorem sourceL1Norm_nonneg (m : ℕ) : 0 ≤ sourceL1Norm m :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Exact `ZMod (3^(n+1))` Haar `L¹` norm of `Δ_n` equals Tao Prop. 1.14's fine-scale `ℓ¹` difference. -/
private theorem haar_abs_syrDiff_eq_39a (n : ℕ) :
    (∑ r : ZMod (3 ^ (n + 1)), |syrDiff n r.val|) / (3 : ℝ) ^ (n + 1) =
      ∑ r : ZMod (3 ^ (n + 1)),
        |Collatz.Theory.syrLaw (n + 1) r -
          Collatz.Theory.syrLaw n (coarseProj n 1 r) / (3 : ℝ) ^ 1| := by
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (n + 1) := by positivity
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hcast1 : ((r.val : ℕ) : ZMod (3 ^ (n + 1))) = r := ZMod.natCast_zmod_val r
  have hcast2 : ((r.val : ℕ) : ZMod (3 ^ n)) = coarseProj n 1 r := by
    unfold coarseProj; conv_rhs => rw [← ZMod.natCast_zmod_val r, map_natCast]
  unfold syrDiff syrDensity syrDensityMod
  rw [hcast1, hcast2, ← abs_of_pos h3pos, ← abs_div]
  congr 1
  rw [pow_succ, pow_one, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ n * 3)]
  field_simp [show (3 : ℝ) ^ n ≠ 0 by positivity]

private theorem block_sum_abs_syrDiff_39a (n k : ℕ) :
    ∑ x ∈ Finset.Ico (k * 3 ^ (n + 1)) ((k + 1) * 3 ^ (n + 1)), |syrDiff n x| =
      ∑ r : ZMod (3 ^ (n + 1)), |syrDiff n r.val| := by
  have hper : ∀ x : ℕ, syrDiff n x = syrDiff n (x % 3 ^ (n + 1)) := fun x => by
    unfold syrDiff syrDensity
    have h1 : (x : ZMod (3 ^ (n + 1))) = ((x % 3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 1))) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq x _).symm
    have h2 : (x : ZMod (3 ^ n)) = ((x % 3 ^ (n + 1) : ℕ) : ZMod (3 ^ n)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr
        ((Nat.mod_modEq x (3 ^ (n + 1))).symm.of_dvd (pow_dvd_pow 3 (Nat.le_succ n)))
    rw [h1, h2]
  refine Finset.sum_nbij (fun x => (x : ZMod (3 ^ (n + 1))))
    (fun _ _ => Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ heq => by
      simp only [Finset.mem_coe, Finset.mem_Ico] at hx₁ hx₂
      have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp heq
      rw [Nat.ModEq] at hm
      have h1 : x₁ - k * 3 ^ (n + 1) = x₁ % 3 ^ (n + 1) := by
        have hlt : x₁ - k * 3 ^ (n + 1) < 3 ^ (n + 1) := by rw [add_mul, one_mul] at hx₁; omega
        conv_rhs => rw [show x₁ = (x₁ - k * 3 ^ (n + 1)) + k * 3 ^ (n + 1) by omega]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      have h2 : x₂ - k * 3 ^ (n + 1) = x₂ % 3 ^ (n + 1) := by
        have hlt : x₂ - k * 3 ^ (n + 1) < 3 ^ (n + 1) := by rw [add_mul, one_mul] at hx₂; omega
        conv_rhs => rw [show x₂ = (x₂ - k * 3 ^ (n + 1)) + k * 3 ^ (n + 1) by omega]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      omega)
    (fun r _ => by
      refine ⟨k * 3 ^ (n + 1) + r.val, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, ?_⟩), ?_⟩
      · have := r.val_lt; rw [add_mul, one_mul]; omega
      · dsimp only
        have h0 : ((k * 3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 1))) = 0 := by
          rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
        rw [Nat.cast_add, h0, zero_add, ZMod.natCast_zmod_val])
    (fun x _ => by rw [ZMod.val_natCast, hper x])

private theorem harmonic_three_pow_le_39a (M : ℕ) :
    ∑ k ∈ Finset.Ico (1 : ℕ) (3 ^ M), (1 : ℝ) / (k : ℝ) ≤ 3 * (M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [← Finset.sum_Ico_consecutive (n := 3 ^ M) (f := fun k : ℕ => (1 : ℝ) / (k : ℝ))
      (Nat.one_le_pow _ _ (by decide)) (Nat.pow_le_pow_right (by decide) (by omega))]
    have hblk : ∑ k ∈ Finset.Ico (3 ^ M : ℕ) (3 ^ (M + 1)), (1 : ℝ) / (k : ℝ) ≤ 3 := by
      calc ∑ k ∈ Finset.Ico (3 ^ M : ℕ) (3 ^ (M + 1)), (1 : ℝ) / (k : ℝ)
          ≤ ∑ _k ∈ Finset.Ico (3 ^ M : ℕ) (3 ^ (M + 1)), (1 : ℝ) / ((3 ^ M : ℕ) : ℝ) :=
            Finset.sum_le_sum fun k hk => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Finset.mem_Ico.mp hk).1)
        _ = ((3 ^ (M + 1) - 3 ^ M : ℕ) : ℝ) / ((3 ^ M : ℕ) : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
        _ ≤ 3 := by
            rw [div_le_iff₀ (by positivity)]
            exact_mod_cast (show 3 ^ (M + 1) - 3 ^ M ≤ 3 * 3 ^ M by rw [pow_succ']; omega)
    push_cast; linarith

private theorem preimage_reciprocal_tail_le_39a {y B : ℕ} (hy : y % 2 = 1) (hB : 1 ≤ B) :
    Summable (fun x : ℕ => if x % 2 = 1 ∧ syr x = y ∧ B ≤ x then (1 : ℝ) / (x : ℝ) else 0) ∧
    (∑' x : ℕ, if x % 2 = 1 ∧ syr x = y ∧ B ≤ x then (1 : ℝ) / (x : ℝ) else 0) ≤ 2 / (B : ℝ) := by
  have hpre : ∀ a : ℕ, 1 ≤ a → (2 ^ a * y) % 3 = 1 →
      syrVal ((2 ^ a * y - 1) / 3) = a ∧ syr ((2 ^ a * y - 1) / 3) = y ∧
      ((2 ^ a * y - 1) / 3) % 2 = 1 ∧ 3 * ((2 ^ a * y - 1) / 3) + 1 = 2 ^ a * y := by
    intro a ha hmod
    have h2y_ge : 2 ≤ 2 ^ a * y := by
      have h2a : 2 ≤ 2 ^ a := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha)
      have hy1 : 1 ≤ y := by omega
      nlinarith
    have h3eq : 3 * ((2 ^ a * y - 1) / 3) + 1 = 2 ^ a * y := by omega
    have h2ev : (2 ^ a * y) % 2 = 0 := by
      obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
    have hodd : ((2 ^ a * y - 1) / 3) % 2 = 1 := by omega
    have hu := twoVal_unique_39a hy h3eq.symm
    exact ⟨hu.1, by change (3 * ((2 ^ a * y - 1) / 3) + 1) / 2 ^ twoVal (3 * ((2 ^ a * y - 1) / 3) + 1) = y; rw [hu.1, hu.2], hodd, h3eq⟩
  let P : ℕ → Prop := fun a => 1 ≤ a ∧ (2 ^ a * y) % 3 = 1 ∧ B ≤ (2 ^ a * y - 1) / 3
  let Q : ℕ → Prop := fun x => x % 2 = 1 ∧ syr x = y ∧ B ≤ x
  let e : {a // P a} ≃ {x // Q x} :=
    { toFun := fun a => ⟨(2 ^ a.1 * y - 1) / 3, let h := hpre a.1 a.2.1 a.2.2.1; ⟨h.2.2.1, h.2.1, a.2.2.2⟩⟩
      invFun := fun x => ⟨syrVal x.1, ⟨syrVal_pos_39a x.2.1,
        by have hsp := (syr_spec_39a x.1).1; rw [x.2.2.1] at hsp; omega,
        by have hsp := (syr_spec_39a x.1).1; rw [x.2.2.1] at hsp
           rw [show (2 ^ syrVal x.1 * y - 1) / 3 = x.1 by omega]; exact x.2.2.2⟩⟩
      left_inv := fun a => Subtype.ext (hpre a.1 a.2.1 a.2.2.1).1
      right_inv := fun x => Subtype.ext (by dsimp; have hsp := (syr_spec_39a x.1).1; rw [x.2.2.1] at hsp; omega) }
  by_cases hex : ∃ a, P a
  · let a₀ := Nat.find hex
    have ha₀ : P a₀ := Nat.find_spec hex
    have hmin : ∀ a, P a → a₀ ≤ a := fun a ha => Nat.find_min' hex ha
    have hdom : ∀ a : ℕ, (if P a then (1 : ℝ) / (((2 ^ a * y - 1) / 3 : ℕ) : ℝ) else 0) ≤
        if a₀ ≤ a then (1 / (B : ℝ)) * (1 / 2 : ℝ) ^ (a - a₀) else 0 := by
      intro a; split_ifs with hp hge
      · have h1 := (hpre a hp.1 hp.2.1).2.2.2
        have hx_ge : 2 ^ (a - a₀) * B ≤ (2 ^ a * y - 1) / 3 := by
          have hpow : 2 ^ a * y = 2 ^ (a - a₀) * (2 ^ a₀ * y) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hge]
          have hB3 : 3 * B + 1 ≤ 2 ^ a₀ * y := by have := ha₀.2.2; omega
          have h2ge : 1 ≤ 2 ^ (a - a₀) := Nat.one_le_two_pow
          have hmul : 3 * (2 ^ (a - a₀) * B) + 1 ≤ 3 * ((2 ^ a * y - 1) / 3) + 1 := by rw [h1, hpow]; nlinarith
          omega
        calc (1 : ℝ) / (((2 ^ a * y - 1) / 3 : ℕ) : ℝ)
            ≤ 1 / ((2 ^ (a - a₀) * B : ℕ) : ℝ) :=
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hx_ge)
          _ = (1 / (B : ℝ)) * (1 / 2 : ℝ) ^ (a - a₀) := by push_cast; rw [one_div_pow]; field_simp
      · exact False.elim (hge (hmin a hp))
      · positivity
      · exact le_rfl
    have hgeom : HasSum (fun a : ℕ => if a₀ ≤ a then (1 / (B : ℝ)) * (1 / 2 : ℝ) ^ (a - a₀) else 0) (2 / (B : ℝ)) := by
      rw [← hasSum_nat_add_iff' a₀]
      have h0 : ∑ i ∈ Finset.range a₀, (if a₀ ≤ i then (1 / (B : ℝ)) * (1 / 2 : ℝ) ^ (i - a₀) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by simp [show ¬ a₀ ≤ i by have := Finset.mem_range.mp hi; omega]
      rw [h0, sub_zero]
      have hg := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / (B : ℝ))
      convert hg using 1
      · funext k; simp
      · ring
    have hsum_a := hgeom.summable.of_nonneg_of_le (fun a => by split_ifs <;> positivity) hdom
    have htsum_a := (hsum_a.tsum_le_tsum hdom hgeom.summable).trans_eq hgeom.tsum_eq
    have hsum_sub_a : HasSum (fun a : {a // P a} => (1 : ℝ) / (((2 ^ a.1 * y - 1) / 3 : ℕ) : ℝ))
        (∑' a : ℕ, if P a then (1 : ℝ) / (((2 ^ a * y - 1) / 3 : ℕ) : ℝ) else 0) :=
      ((Subtype.val_injective.hasSum_iff (f := fun a => if P a then (1 : ℝ) / (((2 ^ a * y - 1) / 3 : ℕ) : ℝ) else 0)
        (fun a ha => by have : ¬ P a := fun hp => ha ⟨⟨a, hp⟩, rfl⟩; simp [this])).mpr hsum_a.hasSum).congr_fun
        fun a => by simp [a.2]
    have hsum_sub_x : HasSum (fun x : {x // Q x} => (1 : ℝ) / (x.1 : ℝ))
        (∑' a : ℕ, if P a then (1 : ℝ) / (((2 ^ a * y - 1) / 3 : ℕ) : ℝ) else 0) :=
      (e.hasSum_iff).mp (hsum_sub_a.congr_fun fun _ => rfl)
    have hsum_x : HasSum (fun x : ℕ => if Q x then (1 : ℝ) / (x : ℝ) else 0)
        (∑' a : ℕ, if P a then (1 : ℝ) / (((2 ^ a * y - 1) / 3 : ℕ) : ℝ) else 0) :=
      (Subtype.val_injective.hasSum_iff (f := fun x => if Q x then (1 : ℝ) / (x : ℝ) else 0)
        (fun x hx => by have : ¬ Q x := fun hq => hx ⟨⟨x, hq⟩, rfl⟩; simp [this])).mp
        (hsum_sub_x.congr_fun fun x => by simp [x.2])
    exact ⟨hsum_x.summable, hsum_x.tsum_eq.le.trans htsum_a⟩
  · have h0 : (fun x : ℕ => if Q x then (1 : ℝ) / (x : ℝ) else 0) = fun _ => 0 := by
      funext x; split_ifs with hq
      · exact False.elim (hex ⟨(e.symm ⟨x, hq⟩).1, (e.symm ⟨x, hq⟩).2⟩)
      · rfl
    rw [h0]; exact ⟨summable_zero, by rw [tsum_zero]; positivity⟩

private theorem abs_locSource_le_split_39a (n y B : ℕ) (hy : y < 3 ^ (n + 1)) (hB : 1 ≤ B) :
    |locSource n y| ≤
      (∑ x ∈ Finset.Ico (3 ^ n) B,
        if x % 2 = 1 ∧ syr x = y then |syrDiff n x| / (x : ℝ) else 0) +
      (3 * (2 : ℝ) ^ n) * (2 / (B : ℝ)) := by
  have habs_diff : ∀ x, |syrDiff n x| ≤ 3 * (2 : ℝ) ^ n := fun x => by
    unfold syrDiff
    have h1 := syrDensity_nonneg (n + 1) x
    have h2 := syrDensity_nonneg n x
    have h3 := syrDensity_le_two_pow (n + 1) x
    have h4 := syrDensity_le_two_pow n x
    rw [pow_succ] at h3
    rw [abs_le]; constructor <;> linarith
  by_cases hyodd : y % 2 = 1
  · have hloc : locSource n y = discPush (extCut n) y := by
      unfold locSource extCut; simp [show ¬ 3 ^ (n + 1) ≤ y by omega]
    rw [hloc]; unfold discPush
    let gAbs : ℕ → ℝ := fun x => if x % 2 = 1 ∧ syr x = y then |rDisc x * extCut n x| else 0
    let gTail : ℕ → ℝ := fun x => if x % 2 = 1 ∧ syr x = y ∧ B ≤ x then (1 : ℝ) / (x : ℝ) else 0
    have hsum_abs : Summable gAbs := by
      refine ((preimage_reciprocal_tail_le_39a (y := y) (B := 1) hyodd le_rfl).1.mul_left (3 * (2 : ℝ) ^ n)).of_nonneg_of_le
        (fun x => by dsimp [gAbs]; split_ifs <;> positivity) fun x => ?_
      dsimp [gAbs]; split_ifs with h1 h2
      · rw [abs_mul, abs_of_nonneg (rDisc_nonneg_39a x)]
        refine (mul_le_of_le_one_left (abs_nonneg _) (rDisc_le_one_39a x)).trans ?_
        unfold extCut; split_ifs
        · unfold syrRecipDiff; simp only [h1.1, ↓reduceIte, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) x)]
          rw [mul_one_div]; exact div_le_div_of_nonneg_right (habs_diff x) (Nat.cast_nonneg x)
        · simp
      · exfalso; exact h2 ⟨h1.1, h1.2, by omega⟩
      · positivity
      · simp
    have hsum_orig : Summable (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then rDisc x * extCut n x else 0) :=
      Summable.of_norm (hsum_abs.congr fun x => by dsimp [gAbs]; split_ifs <;> simp)
    have habs_le : |∑' x : ℕ, if x % 2 = 1 ∧ syr x = y then rDisc x * extCut n x else 0| ≤ ∑' x : ℕ, gAbs x := by
      simpa only [gAbs, Real.norm_eq_abs, apply_ite abs, abs_zero] using norm_tsum_le_tsum_norm hsum_orig.norm
    have hsplit_B : (∑' x : ℕ, gAbs x) = (∑ x ∈ Finset.range B, gAbs x) + ∑' k : ℕ, gAbs (k + B) :=
      (hsum_abs.sum_add_tsum_nat_add B).symm
    have hhead : (∑ x ∈ Finset.range B, gAbs x) ≤
        ∑ x ∈ Finset.Ico (3 ^ n) B, if x % 2 = 1 ∧ syr x = y then |syrDiff n x| / (x : ℝ) else 0 := by
      have hsub : Finset.Ico (3 ^ n) B ⊆ Finset.range B := fun x hx =>
        Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
      rw [← Finset.sum_subset hsub fun x hx hnot => by
        rw [Finset.mem_range] at hx; rw [Finset.mem_Ico] at hnot
        dsimp [gAbs]; split_ifs <;> simp [extCut, show ¬ 3 ^ n ≤ x by omega]]
      refine Finset.sum_le_sum fun x hx => ?_
      have hxge : 3 ^ n ≤ x := (Finset.mem_Ico.mp hx).1
      dsimp [gAbs]; split_ifs with h
      · rw [abs_mul, abs_of_nonneg (rDisc_nonneg_39a x)]
        refine (mul_le_of_le_one_left (abs_nonneg _) (rDisc_le_one_39a x)).trans ?_
        simp [extCut, hxge, syrRecipDiff, h.1, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) x)]
      · exact le_rfl
    have htail_le : (∑' k : ℕ, gAbs (k + B)) ≤ (3 * (2 : ℝ) ^ n) * (2 / (B : ℝ)) := by
      have hpt_t := preimage_reciprocal_tail_le_39a (y := y) (B := B) hyodd hB
      have hshift : (∑' k : ℕ, gTail (k + B)) = ∑' x : ℕ, gTail x := by
        have h0 : ∑ x ∈ Finset.range B, gTail x = 0 :=
          Finset.sum_eq_zero fun x hx => by dsimp [gTail]; simp [show ¬ B ≤ x by have := Finset.mem_range.mp hx; omega]
        rw [← hpt_t.1.sum_add_tsum_nat_add B, h0, zero_add]
      calc (∑' k : ℕ, gAbs (k + B))
          ≤ ∑' k : ℕ, (3 * (2 : ℝ) ^ n) * gTail (k + B) := by
            refine ((summable_nat_add_iff B).mpr hsum_abs).tsum_le_tsum (fun k => ?_)
              (((summable_nat_add_iff B).mpr hpt_t.1).mul_left _)
            dsimp [gAbs, gTail]; split_ifs with h1 h2
            · rw [abs_mul, abs_of_nonneg (rDisc_nonneg_39a _)]
              refine (mul_le_of_le_one_left (abs_nonneg _) (rDisc_le_one_39a _)).trans ?_
              unfold extCut; split_ifs
              · unfold syrRecipDiff; simp only [h1.1, ↓reduceIte, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
                rw [mul_one_div]; exact div_le_div_of_nonneg_right (habs_diff _) (Nat.cast_nonneg _)
              · simp; positivity
            · exfalso; exact h2 ⟨h1.1, h1.2, Nat.le_add_left B k⟩
            · positivity
            · simp
        _ = (3 * (2 : ℝ) ^ n) * ∑' x : ℕ, gTail x := by rw [tsum_mul_left, hshift]
        _ ≤ (3 * (2 : ℝ) ^ n) * (2 / (B : ℝ)) := mul_le_mul_of_nonneg_left hpt_t.2 (by positivity)
    linarith [habs_le, hsplit_B, hhead, htail_le]
  · rw [locSource_eq_zero_of_even_39a hyodd, abs_zero]
    have h1 : 0 ≤ ∑ x ∈ Finset.Ico (3 ^ n) B, if x % 2 = 1 ∧ syr x = y then |syrDiff n x| / (x : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    linarith [show (0 : ℝ) ≤ (3 * (2 : ℝ) ^ n) * (2 / (B : ℝ)) by positivity]

/-- **Pillar 2.1 — First-Moment Source Summability (`source_l1_first_moment_summable`):**
Upgrades Wave 34A's `source_l1_summable` via arbitrary-power `tao_prop_1_14` (exponent `4`):
`∑_{m ≥ 0} (m + 1) * ‖g_m‖₁ < ∞`. -/
theorem source_l1_first_moment_summable :
    Summable (fun m : ℕ => ((m : ℝ) + 1) * sourceL1Norm m) := by
  obtain ⟨C, hC_pos, htao⟩ := Collatz.Wave6.FineScale.tao_prop_1_14 4 (by norm_num)
  have hbound : ∀ n : ℕ, 1 ≤ n →
      sourceL1Norm n ≤ 24 * C / (n : ℝ) ^ 3 + 2 * (2 / 27 : ℝ) ^ n := by
    intro n hn
    set B := 3 ^ (4 * (n + 1))
    have hB_pos : 1 ≤ B := Nat.one_le_pow _ _ (by decide)
    have hsum_y : sourceL1Norm n ≤
        (∑ x ∈ Finset.Ico (3 ^ n) B, |syrDiff n x| / (x : ℝ)) +
        ((3 ^ (n + 1) : ℕ) : ℝ) * ((3 * (2 : ℝ) ^ n) * (2 / (B : ℝ))) := by
      unfold sourceL1Norm
      calc ∑ y ∈ Finset.range (3 ^ (n + 1)), |locSource n y|
          ≤ ∑ y ∈ Finset.range (3 ^ (n + 1)),
              ((∑ x ∈ Finset.Ico (3 ^ n) B, if x % 2 = 1 ∧ syr x = y then |syrDiff n x| / (x : ℝ) else 0) +
                (3 * (2 : ℝ) ^ n) * (2 / (B : ℝ))) :=
            Finset.sum_le_sum fun y hy => abs_locSource_le_split_39a n y B (Finset.mem_range.mp hy) hB_pos
        _ = (∑ x ∈ Finset.Ico (3 ^ n) B, ∑ y ∈ Finset.range (3 ^ (n + 1)),
              if x % 2 = 1 ∧ syr x = y then |syrDiff n x| / (x : ℝ) else 0) +
            ((3 ^ (n + 1) : ℕ) : ℝ) * ((3 * (2 : ℝ) ^ n) * (2 / (B : ℝ))) := by
            rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := by
            gcongr with x _
            by_cases hcond : x % 2 = 1 ∧ syr x < 3 ^ (n + 1)
            · rw [Finset.sum_eq_single (syr x)]
              · simp [hcond.1]
              · intro y _ hne; simp [Ne.symm hne]
              · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hcond.2))
            · have h0 : ∑ y ∈ Finset.range (3 ^ (n + 1)),
                  (if x % 2 = 1 ∧ syr x = y then |syrDiff n x| / (x : ℝ) else 0) = 0 :=
                Finset.sum_eq_zero fun y hy => by
                  split_ifs with h
                  · exact False.elim (hcond ⟨h.1, h.2.symm ▸ Finset.mem_range.mp hy⟩)
                  · rfl
              rw [h0]; positivity
    have hmod_le : ∑ x ∈ Finset.Ico (3 ^ n) B, |syrDiff n x| / (x : ℝ) ≤ 24 * C / (n : ℝ) ^ 3 := by
      set P := 3 ^ (n + 1)
      set M := 3 * (n + 1)
      have hB_eq : B = 3 ^ M * P := by dsimp [B, M, P]; rw [← pow_add]; congr 1; omega
      rw [← Finset.sum_Ico_consecutive _ (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_right (by decide) (by omega) : P ≤ B)]
      have hpart1 : ∑ x ∈ Finset.Ico (3 ^ n) P, |syrDiff n x| / (x : ℝ) ≤
          3 * ((∑ r : ZMod P, |syrDiff n r.val|) / (P : ℝ)) := by
        have hsub : Finset.Ico (3 ^ n) P ⊆ Finset.Ico (0 * P) ((0 + 1) * P) := fun x hx => by
          simp only [Finset.mem_Ico, zero_mul, zero_add, one_mul] at hx ⊢; exact ⟨Nat.zero_le _, hx.2⟩
        calc ∑ x ∈ Finset.Ico (3 ^ n) P, |syrDiff n x| / (x : ℝ)
            ≤ ∑ x ∈ Finset.Ico (3 ^ n) P, |syrDiff n x| / ((3 ^ n : ℕ) : ℝ) :=
              Finset.sum_le_sum fun x hx => div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
                (by exact_mod_cast (Finset.mem_Ico.mp hx).1)
          _ ≤ ∑ x ∈ Finset.Ico (0 * P) ((0 + 1) * P), |syrDiff n x| / ((3 ^ n : ℕ) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ = (∑ r : ZMod P, |syrDiff n r.val|) / ((3 ^ n : ℕ) : ℝ) := by
              rw [← Finset.sum_div, block_sum_abs_syrDiff_39a n 0]
          _ = 3 * ((∑ r : ZMod P, |syrDiff n r.val|) / (P : ℝ)) := by
              have hP_cast : (P : ℝ) = ((3 ^ n : ℕ) : ℝ) * 3 := by dsimp [P]; push_cast; rw [pow_succ]
              rw [hP_cast]; field_simp
      have hpart2 : ∑ x ∈ Finset.Ico P B, |syrDiff n x| / (x : ℝ) ≤
          (3 * (M : ℝ)) * ((∑ r : ZMod P, |syrDiff n r.val|) / (P : ℝ)) := by
        have hgen : ∀ K : ℕ, 1 ≤ K →
            ∑ x ∈ Finset.Ico P (K * P), |syrDiff n x| / (x : ℝ) =
            ∑ k ∈ Finset.Ico (1 : ℕ) K, ∑ x ∈ Finset.Ico (k * P) ((k + 1) * P), |syrDiff n x| / (x : ℝ) := by
          intro K hK; induction K with
          | zero => omega
          | succ K ih =>
            by_cases hK0 : K = 0
            · subst hK0; simp
            · have hPpos : 0 < P := by positivity
              have hK1 : 1 ≤ K := by omega
              rw [Finset.sum_Ico_succ_top hK1, ← ih hK1,
                Finset.sum_Ico_consecutive _ (by nlinarith) (by nlinarith)]
        rw [hB_eq, hgen (3 ^ M) (Nat.one_le_pow _ _ (by decide))]
        calc ∑ k ∈ Finset.Ico (1 : ℕ) (3 ^ M), ∑ x ∈ Finset.Ico (k * P) ((k + 1) * P), |syrDiff n x| / (x : ℝ)
            ≤ ∑ k ∈ Finset.Ico (1 : ℕ) (3 ^ M), ((1 : ℝ) / (k : ℝ)) * ((∑ r : ZMod P, |syrDiff n r.val|) / (P : ℝ)) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
              have hkP_pos : (0 : ℝ) < ((k * P : ℕ) : ℝ) := by push_cast; positivity
              calc ∑ x ∈ Finset.Ico (k * P) ((k + 1) * P), |syrDiff n x| / (x : ℝ)
                  ≤ ∑ x ∈ Finset.Ico (k * P) ((k + 1) * P), |syrDiff n x| / ((k * P : ℕ) : ℝ) :=
                    Finset.sum_le_sum fun x hx => div_le_div_of_nonneg_left (abs_nonneg _) hkP_pos
                      (by exact_mod_cast (Finset.mem_Ico.mp hx).1)
                _ = (∑ r : ZMod P, |syrDiff n r.val|) / ((k * P : ℕ) : ℝ) := by
                    rw [← Finset.sum_div, block_sum_abs_syrDiff_39a n k]
                _ = ((1 : ℝ) / (k : ℝ)) * ((∑ r : ZMod P, |syrDiff n r.val|) / (P : ℝ)) := by
                    push_cast; field_simp
          _ = (∑ k ∈ Finset.Ico (1 : ℕ) (3 ^ M), (1 : ℝ) / (k : ℝ)) *
                ((∑ r : ZMod P, |syrDiff n r.val|) / (P : ℝ)) := (Finset.sum_mul _ _ _).symm
          _ ≤ (3 * (M : ℝ)) * ((∑ r : ZMod P, |syrDiff n r.val|) / (P : ℝ)) :=
              mul_le_mul_of_nonneg_right (harmonic_three_pow_le_39a M) (by positivity)
      have hhaar_le : (∑ r : ZMod P, |syrDiff n r.val|) / (P : ℝ) ≤ C * (n : ℝ) ^ (-(4 : ℝ)) := by
        have h1 := haar_abs_syrDiff_eq_39a n
        dsimp [P]; push_cast; rw [h1]; exact htao n 1 hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hrpow : (n : ℝ) ^ (-(4 : ℝ)) = 1 / (n : ℝ) ^ 4 := by
        rw [Real.rpow_neg hn_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
      have hfactor : (3 : ℝ) + 3 * (M : ℝ) ≤ 24 * (n : ℝ) := by
        dsimp [M]; push_cast
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      calc ∑ x ∈ Finset.Ico (3 ^ n) P, |syrDiff n x| / (x : ℝ) + ∑ x ∈ Finset.Ico P B, |syrDiff n x| / (x : ℝ)
          ≤ (3 + 3 * (M : ℝ)) * ((∑ r : ZMod P, |syrDiff n r.val|) / (P : ℝ)) := by linarith [hpart1, hpart2]
        _ ≤ (24 * (n : ℝ)) * (C * (1 / (n : ℝ) ^ 4)) := by
            rw [← hrpow]; exact mul_le_mul hfactor hhaar_le (by positivity) (by positivity)
        _ = 24 * C / (n : ℝ) ^ 3 := by field_simp
    have hover_le : ((3 ^ (n + 1) : ℕ) : ℝ) * ((3 * (2 : ℝ) ^ n) * (2 / (B : ℝ))) ≤ 2 * (2 / 27 : ℝ) ^ n := by
      dsimp [B]; push_cast
      have hpow : (3 : ℝ) ^ (4 * (n + 1)) = (3 : ℝ) ^ (n + 1) * (27 : ℝ) * (27 : ℝ) ^ n := by
        rw [show (27 : ℝ) = 3 ^ 3 by norm_num, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      rw [hpow, div_pow]
      field_simp [show (3 : ℝ) ^ (n + 1) ≠ 0 by positivity, show (27 : ℝ) ^ n ≠ 0 by positivity]
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
    linarith [hsum_y, hmod_le, hover_le]
  rw [← summable_nat_add_iff 1]
  have hmaj : Summable (fun k : ℕ =>
      48 * C / ((k + 1 : ℕ) : ℝ) ^ 2 + 4 * (4 / 27 : ℝ) ^ (k + 1)) := by
    refine Summable.add ?_ ?_
    · have hsq : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
        have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ)))
        simpa [one_div] using (summable_nat_add_iff 1).mpr h
      simpa [div_eq_mul_inv] using hsq.mul_left (48 * C)
    · have hg : Summable (fun k : ℕ => (4 / 27 : ℝ) ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact ((summable_nat_add_iff 1).mpr hg).mul_left 4
  refine hmaj.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (sourceL1Norm_nonneg _)) fun k => ?_
  have hk1 : 1 ≤ k + 1 := by omega
  have hb := hbound (k + 1) hk1
  have hlin : ((k + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hpow_le : ((k + 1 : ℕ) : ℝ) * (2 / 27 : ℝ) ^ (k + 1) ≤ (4 / 27 : ℝ) ^ (k + 1) := by
    have h2n : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast (Nat.lt_two_pow_self (n := k + 1)).le
    calc ((k + 1 : ℕ) : ℝ) * (2 / 27 : ℝ) ^ (k + 1)
        ≤ (2 : ℝ) ^ (k + 1) * (2 / 27 : ℝ) ^ (k + 1) := mul_le_mul_of_nonneg_right h2n (by positivity)
      _ = (4 / 27 : ℝ) ^ (k + 1) := by rw [← mul_pow]; norm_num
  calc (((k + 1 : ℕ) : ℝ) + 1) * sourceL1Norm (k + 1)
      ≤ (2 * ((k + 1 : ℕ) : ℝ)) * (24 * C / ((k + 1 : ℕ) : ℝ) ^ 3 + 2 * (2 / 27 : ℝ) ^ (k + 1)) :=
        mul_le_mul hlin hb (sourceL1Norm_nonneg _) (by positivity)
    _ = 48 * C / ((k + 1 : ℕ) : ℝ) ^ 2 + 4 * (((k + 1 : ℕ) : ℝ) * (2 / 27 : ℝ) ^ (k + 1)) := by
        have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]; ring
    _ ≤ 48 * C / ((k + 1 : ℕ) : ℝ) ^ 2 + 4 * (4 / 27 : ℝ) ^ (k + 1) := by linarith

/-- Maximal-growth crossing depth `B_k = ⌊log(2 · 3^k) / log(3/2)⌋` (`≈ 2.7095 k`). -/
noncomputable def crossingDepthB (k : ℕ) : ℕ :=
  Nat.floor (Real.log (2 * (3 : ℝ) ^ k) / Real.log (3 / 2))

private theorem crossingDepthB_spec (k : ℕ) :
    (3 / 2 : ℝ) ^ (crossingDepthB k) ≤ 2 * (3 : ℝ) ^ k ∧
    2 * (3 : ℝ) ^ k < (3 / 2 : ℝ) ^ (crossingDepthB k + 1) ∧
    k ≤ crossingDepthB k ∧
    crossingDepthB k ≤ 3 * k + 1 := by
  have hlog32 : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hXpos : 0 < 2 * (3 : ℝ) ^ k := by positivity
  have hXge1 : 1 ≤ 2 * (3 : ℝ) ^ k := by
    have : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num); linarith
  have hnonneg : 0 ≤ Real.log (2 * (3 : ℝ) ^ k) / Real.log (3 / 2) :=
    div_nonneg (Real.log_nonneg hXge1) hlog32.le
  have hfl_le : (crossingDepthB k : ℝ) ≤ Real.log (2 * (3 : ℝ) ^ k) / Real.log (3 / 2) :=
    Nat.floor_le hnonneg
  have hlt_fl : Real.log (2 * (3 : ℝ) ^ k) / Real.log (3 / 2) < (crossingDepthB k : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hpow_le : (3 / 2 : ℝ) ^ (crossingDepthB k) ≤ 2 * (3 : ℝ) ^ k := by
    rw [← Real.log_le_log_iff (by positivity) hXpos, Real.log_pow]
    exact (le_div_iff₀ hlog32).mp hfl_le
  have hpow_gt : 2 * (3 : ℝ) ^ k < (3 / 2 : ℝ) ^ (crossingDepthB k + 1) := by
    rw [← Real.log_lt_log_iff hXpos (by positivity), Real.log_pow]
    push_cast; exact (div_lt_iff₀ hlog32).mp hlt_fl
  have hk_le : k ≤ crossingDepthB k := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hlog32, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    calc (3 / 2 : ℝ) ^ k ≤ (3 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      _ ≤ 2 * (3 : ℝ) ^ k := by linarith [show (0 : ℝ) ≤ (3 : ℝ) ^ k by positivity]
  have hB_le : crossingDepthB k ≤ 3 * k + 1 := by
    by_contra hgt
    have hge : 3 * k + 2 ≤ crossingDepthB k := by omega
    have h32_3 : (3 : ℝ) ≤ (3 / 2 : ℝ) ^ 3 := by norm_num
    have h32_2 : (2 : ℝ) < (3 / 2 : ℝ) ^ 2 := by norm_num
    have hlt : 2 * (3 : ℝ) ^ k < (3 / 2 : ℝ) ^ (3 * k + 2) := by
      rw [pow_add, pow_mul]
      have hpow_le : (3 : ℝ) ^ k ≤ ((3 / 2 : ℝ) ^ 3) ^ k := pow_le_pow_left₀ (by norm_num) h32_3 k
      have h3k_pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
      nlinarith
    have hmono : (3 / 2 : ℝ) ^ (3 * k + 2) ≤ (3 / 2 : ℝ) ^ (crossingDepthB k) :=
      pow_le_pow_right₀ (by norm_num) hge
    linarith
  exact ⟨hpow_le, hpow_gt, hk_le, hB_le⟩

private theorem crossingDepthB_mono : Monotone crossingDepthB := by
  intro a b hab
  have hlog32 : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  refine Nat.floor_mono (div_le_div_of_nonneg_right ?_ hlog32.le)
  exact Real.log_le_log (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hab) (by norm_num))

private theorem crossingDepthB_lt_three_pow {k : ℕ} (hk : 2 ≤ k) :
    crossingDepthB k < 3 ^ k := by
  have hB := (crossingDepthB_spec k).2.2.2
  have h3 : 3 * k + 1 < 3 ^ k := by
    clear hB
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ']; omega
  omega

/-- **Pillar 2.2 — Early-Tail Absolute Vanishing (`early_primitive_tail_abs_vanishes`):**
For every fixed `C : ℕ`, the entire early tail up to `B_k + C` (`≈ 2.7095 k + C`) vanishes in
absolute value (even before signed cancellation):
`(1 / (2 * 3^k)) * ∑_{n = k}^{B_k + C} ∑_{y < 2 * 3^k odd} |ρ_{n+1}(y) - ρ_n(y)| → 0`. -/
theorem early_primitive_tail_abs_vanishes (C : ℕ) :
    Tendsto
      (fun k : ℕ =>
        (1 / (2 * (3 : ℝ) ^ k)) *
          ∑ n ∈ Finset.Icc k (crossingDepthB k + C),
            ∑ y ∈ oddBelow (2 * 3 ^ k), |syrDensity (n + 1) y - syrDensity n y|)
      atTop (nhds 0) := by
  -- Step 1: Exterior term at `n = k` vanishes by `tao_prop_1_14 1`
  obtain ⟨C₁, hC₁_pos, htao1⟩ := Collatz.Wave6.FineScale.tao_prop_1_14 1 (by norm_num)
  let extTerm : ℕ → ℝ := fun k =>
    (1 / (2 * (3 : ℝ) ^ k)) * ∑ y ∈ oddBelow (2 * 3 ^ k), |extCut k y| * (y : ℝ)
  have hext_tend : Tendsto extTerm atTop (nhds 0) := by
    have hbound : ∀ k : ℕ, 1 ≤ k → extTerm k ≤ (3 / 2 : ℝ) * C₁ / (k : ℝ) := by
      intro k hk
      have hsub : oddBelow (2 * 3 ^ k) ⊆ Finset.Ico (0 * 3 ^ (k + 1)) ((0 + 1) * 3 ^ (k + 1)) := by
        intro y hy
        simp only [Finset.mem_Ico, zero_mul, zero_add, one_mul]
        have hlt : y < 2 * 3 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
        exact ⟨Nat.zero_le _, by rw [pow_succ']; omega⟩
      have hpt : ∀ y ∈ oddBelow (2 * 3 ^ k), |extCut k y| * (y : ℝ) ≤ |syrDiff k y| := by
        intro y hy
        have hyo : y % 2 = 1 := (Finset.mem_filter.mp hy).2
        have hypos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
        unfold extCut; split_ifs
        · unfold syrRecipDiff; simp only [hyo, ↓reduceIte, abs_div, abs_of_pos hypos]
          rw [div_mul_cancel₀ _ hypos.ne']
        · simp
      calc extTerm k
          ≤ (1 / (2 * (3 : ℝ) ^ k)) * ∑ y ∈ oddBelow (2 * 3 ^ k), |syrDiff k y| :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
        _ ≤ (1 / (2 * (3 : ℝ) ^ k)) *
              ∑ y ∈ Finset.Ico (0 * 3 ^ (k + 1)) ((0 + 1) * 3 ^ (k + 1)), |syrDiff k y| :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _) (by positivity)
        _ = (3 / 2 : ℝ) * ((∑ r : ZMod (3 ^ (k + 1)), |syrDiff k r.val|) / (3 : ℝ) ^ (k + 1)) := by
            rw [block_sum_abs_syrDiff_39a k 0]
            have h3p : (3 : ℝ) ^ (k + 1) = (3 : ℝ) ^ k * 3 := pow_succ (3 : ℝ) k
            rw [h3p]
            have h3ne : (3 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [h3ne]
        _ ≤ (3 / 2 : ℝ) * (C₁ * (k : ℝ) ^ (-(1 : ℝ))) := by
            rw [haar_abs_syrDiff_eq_39a k]
            exact mul_le_mul_of_nonneg_left (htao1 k 1 hk) (by norm_num)
        _ = (3 / 2 : ℝ) * C₁ / (k : ℝ) := by rw [Real.rpow_neg_one]; ring
    refine squeeze_zero' (Eventually.of_forall fun k => mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)))
      (eventually_atTop.mpr ⟨1, hbound⟩)
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  -- Step 2: Source term `G k m` dominated by `D_C * (m + 1) * sourceL1Norm m` and vanishing pointwise
  let G : ℕ → ℕ → ℝ := fun k m =>
    ∑ z ∈ Finset.range (3 ^ (m + 1)),
      |locSource m z| *
        ∑ n ∈ (Finset.Icc k (crossingDepthB k + C)).filter (fun n => m < n),
          min (1 : ℝ) ((syrOdd z (n - 1 - m) : ℝ) / (2 * (3 : ℝ) ^ k))
  have hG_nn : ∀ k m, 0 ≤ G k m := fun k m =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => le_min zero_le_one (by positivity))
  -- Geometric envelope bound on the inner sum over `n`: `≤ (2 + 6 * (3/2)^C) * (m + 1)`
  set D_C : ℝ := 2 + 6 * (3 / 2 : ℝ) ^ C
  have hG_dom : ∀ k m : ℕ, G k m ≤ D_C * (((m : ℝ) + 1) * sourceL1Norm m) := by
    intro k m
    have hB_le : (3 / 2 : ℝ) ^ (crossingDepthB k) ≤ 2 * (3 : ℝ) ^ k := (crossingDepthB_spec k).1
    have hinner : ∀ z ∈ Finset.range (3 ^ (m + 1)), z % 2 = 1 →
        ∑ n ∈ (Finset.Icc k (crossingDepthB k + C)).filter (fun n => m < n),
          min (1 : ℝ) ((syrOdd z (n - 1 - m) : ℝ) / (2 * (3 : ℝ) ^ k)) ≤
        D_C * ((m : ℝ) + 1) := by
      intro z hz hzo
      have hz_lt : z < 3 ^ (m + 1) := Finset.mem_range.mp hz
      set Ntop := crossingDepthB k + C
      set F := (Finset.Icc k Ntop).filter (fun n => m < n)
      -- Split `F` into `Ntop - n < 2*(m+1)` (at most `2*(m+1)` terms, each `≤ 1`) vs `Ntop - n ≥ 2*(m+1)`
      rw [← Finset.sum_filter_add_sum_filter_not F (fun n => Ntop - n < 2 * (m + 1))]
      have hhead : ∑ n ∈ F.filter (fun n => Ntop - n < 2 * (m + 1)),
          min (1 : ℝ) ((syrOdd z (n - 1 - m) : ℝ) / (2 * (3 : ℝ) ^ k)) ≤ 2 * ((m : ℝ) + 1) := by
        have hcard : (F.filter (fun n => Ntop - n < 2 * (m + 1))).card ≤ 2 * (m + 1) := by
          have himg : (F.filter (fun n => Ntop - n < 2 * (m + 1))).image (fun n => Ntop - n) ⊆
              Finset.range (2 * (m + 1)) := by
            intro s hs
            rcases Finset.mem_image.mp hs with ⟨n, hn, rfl⟩
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
          have hinj : Set.InjOn (fun n => Ntop - n) (F.filter (fun n => Ntop - n < 2 * (m + 1)) : Set ℕ) := by
            intro a ha b hb hab
            have ha_le : a ≤ Ntop := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
            have hb_le : b ≤ Ntop := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).2
            dsimp at hab; omega
          rw [← Finset.card_image_of_injOn hinj]
          exact (Finset.card_le_card himg).trans (by simp)
        calc ∑ n ∈ F.filter (fun n => Ntop - n < 2 * (m + 1)),
              min (1 : ℝ) ((syrOdd z (n - 1 - m) : ℝ) / (2 * (3 : ℝ) ^ k))
            ≤ ∑ _n ∈ F.filter (fun n => Ntop - n < 2 * (m + 1)), (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ => min_le_left _ _
          _ = ((F.filter (fun n => Ntop - n < 2 * (m + 1))).card : ℝ) := by simp
          _ ≤ 2 * ((m : ℝ) + 1) := by exact_mod_cast hcard
      have htail : ∑ n ∈ F.filter (fun n => ¬ Ntop - n < 2 * (m + 1)),
          min (1 : ℝ) ((syrOdd z (n - 1 - m) : ℝ) / (2 * (3 : ℝ) ^ k)) ≤ 6 * (3 / 2 : ℝ) ^ C := by
        -- Reindex `n ↦ r := (Ntop - n) - 2*(m+1)` into `Finset.range (Ntop + 1)`
        set S := F.filter (fun n => ¬ Ntop - n < 2 * (m + 1))
        have hterm : ∀ n ∈ S,
            min (1 : ℝ) ((syrOdd z (n - 1 - m) : ℝ) / (2 * (3 : ℝ) ^ k)) ≤
              2 * (3 / 2 : ℝ) ^ C * (2 / 3 : ℝ) ^ ((Ntop - n) - 2 * (m + 1)) := by
          intro n hn
          have hmemF := (Finset.mem_filter.mp hn).1
          have hs_ge : 2 * (m + 1) ≤ Ntop - n := not_lt.mp (Finset.mem_filter.mp hn).2
          have hn_le : n ≤ Ntop := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmemF).1).2
          have hm_lt : m < n := (Finset.mem_filter.mp hmemF).2
          refine (min_le_right _ _).trans ?_
          have hgrow := syrOdd_add_one_le_39a hzo (n - 1 - m)
          have hz_r : (z : ℝ) + 1 ≤ (3 : ℝ) ^ (m + 1) := by exact_mod_cast hz_lt
          have hpow_n : (3 / 2 : ℝ) ^ (n - 1 - m) * (3 : ℝ) ^ (m + 1) =
              2 * (3 / 2 : ℝ) ^ n * (2 : ℝ) ^ m := by
            have hn_eq : n = (n - 1 - m) + (m + 1) := by omega
            have h3m : (3 : ℝ) ^ (m + 1) = (3 / 2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) := by
              rw [← mul_pow]; norm_num
            conv_rhs => rw [hn_eq, pow_add]
            rw [h3m, pow_succ]; ring
          have hpow_top : (3 / 2 : ℝ) ^ n / (2 * (3 : ℝ) ^ k) ≤
              (3 / 2 : ℝ) ^ C * (2 / 3 : ℝ) ^ (Ntop - n) := by
            have htop_eq : Ntop = n + (Ntop - n) := by omega
            have h1 : (3 / 2 : ℝ) ^ Ntop = (3 / 2 : ℝ) ^ (crossingDepthB k) * (3 / 2 : ℝ) ^ C := by
              dsimp [Ntop]; rw [pow_add]
            have h2 : (3 / 2 : ℝ) ^ Ntop = (3 / 2 : ℝ) ^ n * (3 / 2 : ℝ) ^ (Ntop - n) := by
              conv_lhs => rw [htop_eq, pow_add]
            have h3 : (3 / 2 : ℝ) ^ n = (3 / 2 : ℝ) ^ Ntop * (2 / 3 : ℝ) ^ (Ntop - n) := by
              rw [h2, mul_assoc, ← mul_pow]; norm_num
            rw [h3, h1, div_le_iff₀ (by positivity)]
            calc (3 / 2 : ℝ) ^ crossingDepthB k * (3 / 2 : ℝ) ^ C * (2 / 3 : ℝ) ^ (Ntop - n)
                ≤ (2 * (3 : ℝ) ^ k) * (3 / 2 : ℝ) ^ C * (2 / 3 : ℝ) ^ (Ntop - n) := by
                  gcongr
              _ = (3 / 2 : ℝ) ^ C * (2 / 3 : ℝ) ^ (Ntop - n) * (2 * (3 : ℝ) ^ k) := by ring
          have h89 : (2 : ℝ) ^ m * (2 / 3 : ℝ) ^ (Ntop - n) ≤ (2 / 3 : ℝ) ^ ((Ntop - n) - 2 * (m + 1)) := by
            have hsplit : Ntop - n = 2 * (m + 1) + ((Ntop - n) - 2 * (m + 1)) := by omega
            conv_lhs => rw [hsplit, pow_add]
            have hpow89 : (2 : ℝ) ^ m * (2 / 3 : ℝ) ^ (2 * (m + 1)) ≤ 1 := by
              have h1 : (2 / 3 : ℝ) ^ (2 * (m + 1)) = (4 / 9 : ℝ) * (4 / 9 : ℝ) ^ m := by
                rw [mul_add, mul_one, pow_add, pow_mul]; norm_num; ring
              rw [h1]
              have h2 : (2 : ℝ) ^ m * (4 / 9 : ℝ) ^ m = (8 / 9 : ℝ) ^ m := by rw [← mul_pow]; norm_num
              have h3 : (8 / 9 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              nlinarith
            calc (2 : ℝ) ^ m * ((2 / 3 : ℝ) ^ (2 * (m + 1)) * (2 / 3 : ℝ) ^ ((Ntop - n) - 2 * (m + 1)))
                = ((2 : ℝ) ^ m * (2 / 3 : ℝ) ^ (2 * (m + 1))) * (2 / 3 : ℝ) ^ ((Ntop - n) - 2 * (m + 1)) := by ring
              _ ≤ 1 * (2 / 3 : ℝ) ^ ((Ntop - n) - 2 * (m + 1)) := mul_le_mul_of_nonneg_right hpow89 (by positivity)
              _ = (2 / 3 : ℝ) ^ ((Ntop - n) - 2 * (m + 1)) := one_mul _
          calc (syrOdd z (n - 1 - m) : ℝ) / (2 * (3 : ℝ) ^ k)
              ≤ ((3 / 2 : ℝ) ^ (n - 1 - m) * ((z : ℝ) + 1)) / (2 * (3 : ℝ) ^ k) :=
                div_le_div_of_nonneg_right (by linarith) (by positivity)
            _ ≤ ((3 / 2 : ℝ) ^ (n - 1 - m) * (3 : ℝ) ^ (m + 1)) / (2 * (3 : ℝ) ^ k) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz_r (by positivity)) (by positivity)
            _ = 2 * ((3 / 2 : ℝ) ^ n / (2 * (3 : ℝ) ^ k)) * (2 : ℝ) ^ m := by rw [hpow_n]; ring
            _ ≤ 2 * ((3 / 2 : ℝ) ^ C * (2 / 3 : ℝ) ^ (Ntop - n)) * (2 : ℝ) ^ m := by gcongr
            _ = 2 * (3 / 2 : ℝ) ^ C * ((2 : ℝ) ^ m * (2 / 3 : ℝ) ^ (Ntop - n)) := by ring
            _ ≤ 2 * (3 / 2 : ℝ) ^ C * (2 / 3 : ℝ) ^ ((Ntop - n) - 2 * (m + 1)) :=
                mul_le_mul_of_nonneg_left h89 (by positivity)
        have hinj : Set.InjOn (fun n => (Ntop - n) - 2 * (m + 1)) (S : Set ℕ) := by
          intro a ha b hb hab
          have ha_le : a ≤ Ntop := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
          have hb_le : b ≤ Ntop := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).2
          have ha_ge : 2 * (m + 1) ≤ Ntop - a := not_lt.mp (Finset.mem_filter.mp ha).2
          have hb_ge : 2 * (m + 1) ≤ Ntop - b := not_lt.mp (Finset.mem_filter.mp hb).2
          dsimp at hab; omega
        have hgeom_sum : ∀ K : ℕ, ∑ r ∈ Finset.range K, (2 / 3 : ℝ) ^ r ≤ 3 := fun K => by
          have hg := hasSum_geometric_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
          have hle := hg.summable.sum_le_tsum (Finset.range K) fun _ _ => by positivity
          rw [hg.tsum_eq] at hle; norm_num at hle; exact hle
        calc ∑ n ∈ S, min (1 : ℝ) ((syrOdd z (n - 1 - m) : ℝ) / (2 * (3 : ℝ) ^ k))
            ≤ ∑ n ∈ S, 2 * (3 / 2 : ℝ) ^ C * (2 / 3 : ℝ) ^ ((Ntop - n) - 2 * (m + 1)) := Finset.sum_le_sum hterm
          _ = 2 * (3 / 2 : ℝ) ^ C * ∑ n ∈ S, (2 / 3 : ℝ) ^ ((Ntop - n) - 2 * (m + 1)) := (Finset.mul_sum _ _ _).symm
          _ = 2 * (3 / 2 : ℝ) ^ C * ∑ r ∈ S.image (fun n => (Ntop - n) - 2 * (m + 1)), (2 / 3 : ℝ) ^ r := by
              rw [Finset.sum_image hinj]
          _ ≤ 2 * (3 / 2 : ℝ) ^ C * ∑ r ∈ Finset.range (Ntop + 1), (2 / 3 : ℝ) ^ r := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) (by positivity)
              intro r hr; rcases Finset.mem_image.mp hr with ⟨n, _, rfl⟩; exact Finset.mem_range.mpr (by omega)
          _ ≤ 2 * (3 / 2 : ℝ) ^ C * 3 := mul_le_mul_of_nonneg_left (hgeom_sum _) (by positivity)
          _ = 6 * (3 / 2 : ℝ) ^ C := by ring
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      dsimp [D_C]; nlinarith [show (0 : ℝ) ≤ 6 * (3 / 2 : ℝ) ^ C by positivity]
    dsimp [G]; unfold sourceL1Norm
    calc ∑ z ∈ Finset.range (3 ^ (m + 1)),
          |locSource m z| * ∑ n ∈ (Finset.Icc k (crossingDepthB k + C)).filter (fun n => m < n),
            min (1 : ℝ) ((syrOdd z (n - 1 - m) : ℝ) / (2 * (3 : ℝ) ^ k))
        ≤ ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z| * (D_C * ((m : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun z hz => ?_
          by_cases hzo : z % 2 = 1
          · exact mul_le_mul_of_nonneg_left (hinner z hz hzo) (abs_nonneg _)
          · rw [locSource_eq_zero_of_even_39a hzo, abs_zero, zero_mul, zero_mul]
      _ = D_C * (((m : ℝ) + 1) * ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z|) := by
          rw [← Finset.sum_mul]; ring
  -- Pointwise vanishing `G k m → 0` for each fixed `m`
  have hG_pt : ∀ m : ℕ, Tendsto (fun k : ℕ => G k m) atTop (nhds 0) := by
    intro m
    have hpt_z : ∀ z ∈ Finset.range (3 ^ (m + 1)),
        Tendsto (fun k : ℕ => |locSource m z| *
          ∑ n ∈ (Finset.Icc k (crossingDepthB k + C)).filter (fun n => m < n),
            min (1 : ℝ) ((syrOdd z (n - 1 - m) : ℝ) / (2 * (3 : ℝ) ^ k))) atTop (nhds 0) := by
      intro z _
      by_cases hzo : z % 2 = 1
      · suffices hs : Tendsto (fun k : ℕ =>
            ∑ n ∈ (Finset.Icc k (crossingDepthB k + C)).filter (fun n => m < n),
              min (1 : ℝ) ((syrOdd z (n - 1 - m) : ℝ) / (2 * (3 : ℝ) ^ k))) atTop (nhds 0) by
          simpa using hs.const_mul |locSource m z|
        rw [Metric.tendsto_atTop]
        intro ε hε
        set δ : ℝ := (ε / (6 * (3 / 2 : ℝ) ^ C)) * (3 / 2 : ℝ) ^ (m + 1)
        have hδ_pos : 0 < δ := by positivity
        obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp (syrOdd_add_one_div_three_halves_tendsto_zero hzo)) δ hδ_pos
        refine ⟨m + T₀ + 1, fun k hk => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => le_min zero_le_one (by positivity))]
        set Ntop := crossingDepthB k + C
        set F := (Finset.Icc k Ntop).filter (fun n => m < n)
        have hterm : ∀ n ∈ F,
            min (1 : ℝ) ((syrOdd z (n - 1 - m) : ℝ) / (2 * (3 : ℝ) ^ k)) ≤
              (ε / 6) * (2 / 3 : ℝ) ^ (Ntop - n) := by
          intro n hn
          have hn_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
          have ht_ge : T₀ ≤ n - 1 - m := by omega
          have hsmall := hT₀ (n - 1 - m) ht_ge
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
          have hB_le := (crossingDepthB_spec k).1
          have hpow_top : (3 / 2 : ℝ) ^ n / (2 * (3 : ℝ) ^ k) ≤ (3 / 2 : ℝ) ^ C * (2 / 3 : ℝ) ^ (Ntop - n) := by
            have htop_eq : Ntop = n + (Ntop - n) := by omega
            have h1 : (3 / 2 : ℝ) ^ Ntop = (3 / 2 : ℝ) ^ (crossingDepthB k) * (3 / 2 : ℝ) ^ C := by dsimp [Ntop]; rw [pow_add]
            have h2 : (3 / 2 : ℝ) ^ Ntop = (3 / 2 : ℝ) ^ n * (3 / 2 : ℝ) ^ (Ntop - n) := by conv_lhs => rw [htop_eq, pow_add]
            have h3 : (3 / 2 : ℝ) ^ n = (3 / 2 : ℝ) ^ Ntop * (2 / 3 : ℝ) ^ (Ntop - n) := by
              rw [h2, mul_assoc, ← mul_pow]; norm_num
            rw [h3, h1, div_le_iff₀ (by positivity)]
            calc (3 / 2 : ℝ) ^ crossingDepthB k * (3 / 2 : ℝ) ^ C * (2 / 3 : ℝ) ^ (Ntop - n)
                ≤ (2 * (3 : ℝ) ^ k) * (3 / 2 : ℝ) ^ C * (2 / 3 : ℝ) ^ (Ntop - n) := by gcongr
              _ = (3 / 2 : ℝ) ^ C * (2 / 3 : ℝ) ^ (Ntop - n) * (2 * (3 : ℝ) ^ k) := by ring
          have hn_eq : (3 / 2 : ℝ) ^ (n - 1 - m) = (3 / 2 : ℝ) ^ n / (3 / 2 : ℝ) ^ (m + 1) := by
            rw [eq_div_iff (by positivity), ← pow_add, show n - 1 - m + (m + 1) = n by omega]
          have hsyr_le : (syrOdd z (n - 1 - m) : ℝ) ≤ δ * (3 / 2 : ℝ) ^ (n - 1 - m) := by
            have h1 : ((syrOdd z (n - 1 - m) : ℝ) + 1) ≤ δ * (3 / 2 : ℝ) ^ (n - 1 - m) :=
              (div_le_iff₀ (by positivity)).mp hsmall.le
            linarith
          refine (min_le_right _ _).trans ?_
          calc (syrOdd z (n - 1 - m) : ℝ) / (2 * (3 : ℝ) ^ k)
              ≤ (δ * (3 / 2 : ℝ) ^ (n - 1 - m)) / (2 * (3 : ℝ) ^ k) :=
                div_le_div_of_nonneg_right hsyr_le (by positivity)
            _ = (δ / (3 / 2 : ℝ) ^ (m + 1)) * ((3 / 2 : ℝ) ^ n / (2 * (3 : ℝ) ^ k)) := by rw [hn_eq]; ring
            _ ≤ (δ / (3 / 2 : ℝ) ^ (m + 1)) * ((3 / 2 : ℝ) ^ C * (2 / 3 : ℝ) ^ (Ntop - n)) :=
                mul_le_mul_of_nonneg_left hpow_top (by positivity)
            _ = (ε / 6) * (2 / 3 : ℝ) ^ (Ntop - n) := by
                dsimp [δ]; field_simp [show (3 / 2 : ℝ) ^ C ≠ 0 by positivity, show (3 / 2 : ℝ) ^ (m + 1) ≠ 0 by positivity]
        have hinj : Set.InjOn (fun n => Ntop - n) (F : Set ℕ) := fun a ha b hb hab => by
          have ha2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
          have hb2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
          dsimp at hab; omega
        have hgeom3 : ∑ r ∈ Finset.range (Ntop + 1), (2 / 3 : ℝ) ^ r ≤ 3 := by
          have hg := hasSum_geometric_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
          have hle := hg.summable.sum_le_tsum (Finset.range (Ntop + 1)) fun _ _ => by positivity
          rw [hg.tsum_eq] at hle; norm_num at hle; exact hle
        calc ∑ n ∈ F, min (1 : ℝ) ((syrOdd z (n - 1 - m) : ℝ) / (2 * (3 : ℝ) ^ k))
            ≤ ∑ n ∈ F, (ε / 6) * (2 / 3 : ℝ) ^ (Ntop - n) := Finset.sum_le_sum hterm
          _ = (ε / 6) * ∑ r ∈ F.image (fun n => Ntop - n), (2 / 3 : ℝ) ^ r := by
              rw [← Finset.mul_sum, Finset.sum_image hinj]
          _ ≤ (ε / 6) * ∑ r ∈ Finset.range (Ntop + 1), (2 / 3 : ℝ) ^ r := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) (by positivity)
              intro r hr; rcases Finset.mem_image.mp hr with ⟨n, _, rfl⟩; exact Finset.mem_range.mpr (by omega)
          _ ≤ (ε / 6) * 3 := mul_le_mul_of_nonneg_left hgeom3 (by positivity)
          _ < ε := by linarith
      · have h0 : (fun k : ℕ => |locSource m z| *
            ∑ n ∈ (Finset.Icc k (crossingDepthB k + C)).filter (fun n => m < n),
              min (1 : ℝ) ((syrOdd z (n - 1 - m) : ℝ) / (2 * (3 : ℝ) ^ k))) = fun _ => 0 := by
          funext k; rw [locSource_eq_zero_of_even_39a hzo, abs_zero, zero_mul]
        rw [h0]; exact tendsto_const_nhds
    have hsum0 : Tendsto (fun k : ℕ => G k m) atTop (nhds (∑ _z ∈ Finset.range (3 ^ (m + 1)), (0 : ℝ))) :=
      tendsto_finset_sum_39a (Finset.range (3 ^ (m + 1))) hpt_z
    simpa using hsum0
  have hG_tsum_tend : Tendsto (fun k : ℕ => ∑' m : ℕ, G k m) atTop (nhds 0) := by
    have hdom := source_l1_first_moment_summable.mul_left D_C
    have hlim := tendsto_tsum_of_dominated_convergence hdom hG_pt (Eventually.of_forall fun k m => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn k m)]; exact hG_dom k m)
    simpa using hlim
  -- Step 3: Upper-bound the early tail by `extTerm k + ∑'_m G k m`
  refine squeeze_zero
    (fun k => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
    (fun k => ?_) (by simpa using hext_tend.add hG_tsum_tend)
  have hterm_n : ∀ n ∈ Finset.Icc k (crossingDepthB k + C),
      (1 / (2 * (3 : ℝ) ^ k)) * ∑ y ∈ oddBelow (2 * 3 ^ k), |syrDensity (n + 1) y - syrDensity n y| ≤
        (if n = k then extTerm k else 0) +
        ∑ m ∈ Finset.range n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
          |locSource m z| * min (1 : ℝ) ((syrOdd z (n - 1 - m) : ℝ) / (2 * (3 : ℝ) ^ k)) := by
    intro n hn
    have hkn : k ≤ n := (Finset.mem_Icc.mp hn).1
    have hrew : (1 / (2 * (3 : ℝ) ^ k)) * ∑ y ∈ oddBelow (2 * 3 ^ k), |syrDensity (n + 1) y - syrDensity n y| =
        ∑ y ∈ oddBelow (2 * 3 ^ k), |syrRecipDiff n y| * periodTest k y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hmem := Finset.mem_filter.mp hy
      have hylt : y < 2 * 3 ^ k := Finset.mem_range.mp hmem.1
      have hyo : y % 2 = 1 := hmem.2
      have hypos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
      unfold syrRecipDiff syrDiff periodTest
      simp only [hyo, hylt, and_self, ↓reduceIte, abs_div, abs_of_pos hypos]
      field_simp [hypos.ne', show (2 * (3 : ℝ) ^ k) ≠ 0 by positivity]
    rw [hrew]
    have hpt : ∀ y ∈ oddBelow (2 * 3 ^ k),
        |syrRecipDiff n y| * periodTest k y ≤
          |extCut n y| * periodTest k y +
          ∑ m ∈ Finset.range n, |discPushIter (n - 1 - m) (locSource m) y| * periodTest k y := by
      intro y _
      rw [syrRecipDiff_decomp]
      have htri : |extCut n y + ∑ m ∈ Finset.range n, discPushIter (n - 1 - m) (locSource m) y| ≤
          |extCut n y| + ∑ m ∈ Finset.range n, |discPushIter (n - 1 - m) (locSource m) y| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      calc |extCut n y + ∑ m ∈ Finset.range n, discPushIter (n - 1 - m) (locSource m) y| * periodTest k y
          ≤ (|extCut n y| + ∑ m ∈ Finset.range n, |discPushIter (n - 1 - m) (locSource m) y|) * periodTest k y :=
            mul_le_mul_of_nonneg_right htri (periodTest_nonneg k y)
        _ = |extCut n y| * periodTest k y + ∑ m ∈ Finset.range n, |discPushIter (n - 1 - m) (locSource m) y| * periodTest k y := by
            rw [add_mul, Finset.sum_mul]
    calc ∑ y ∈ oddBelow (2 * 3 ^ k), |syrRecipDiff n y| * periodTest k y
        ≤ ∑ y ∈ oddBelow (2 * 3 ^ k), (|extCut n y| * periodTest k y +
            ∑ m ∈ Finset.range n, |discPushIter (n - 1 - m) (locSource m) y| * periodTest k y) := Finset.sum_le_sum hpt
      _ = (∑ y ∈ oddBelow (2 * 3 ^ k), |extCut n y| * periodTest k y) +
          ∑ m ∈ Finset.range n, ∑ y ∈ oddBelow (2 * 3 ^ k), |discPushIter (n - 1 - m) (locSource m) y| * periodTest k y := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
      _ ≤ (if n = k then extTerm k else 0) +
          ∑ m ∈ Finset.range n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
            |locSource m z| * min (1 : ℝ) ((syrOdd z (n - 1 - m) : ℝ) / (2 * (3 : ℝ) ^ k)) := by
          refine add_le_add ?_ (Finset.sum_le_sum fun m _ => ?_)
          · by_cases hnk : n = k
            · subst hnk; simp only [↓reduceIte]; dsimp [extTerm]; rw [Finset.mul_sum]
              refine le_of_eq (Finset.sum_congr rfl fun y hy => ?_)
              have hmem := Finset.mem_filter.mp hy
              unfold periodTest; simp only [hmem.2, Finset.mem_range.mp hmem.1, and_self, ↓reduceIte]; ring
            · simp only [hnk, ↓reduceIte]
              have hlt : k < n := by omega
              refine le_of_eq (Finset.sum_eq_zero fun y hy => ?_)
              have hylt : y < 2 * 3 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
              have hpow : 2 * 3 ^ k < 3 ^ n := by
                have h1 : 3 ^ (k + 1) ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
                rw [pow_succ'] at h1
                have h3k : 0 < 3 ^ k := by positivity
                linarith
              simp [extCut, show ¬ 3 ^ n ≤ y by omega]
          · have hiter : ∀ y, |discPushIter (n - 1 - m) (locSource m) y| ≤
                ∑ z ∈ Finset.range (3 ^ (m + 1)),
                  if z % 2 = 1 ∧ syrOdd z (n - 1 - m) = y then |locSource m z| else 0 := by
              intro y
              rw [discPushIter_eq_sum_of_support_lt (fun z hz => locSource_eq_zero_of_ge_39a hz)
                (fun z hz => locSource_eq_zero_of_even_39a hz)]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
              split_ifs
              · rw [abs_mul, abs_of_nonneg (rDiscProd_nonneg_39a z _)]
                exact mul_le_of_le_one_left (abs_nonneg _) (rDiscProd_le_one_39a z _)
              · simp
            calc ∑ y ∈ oddBelow (2 * 3 ^ k), |discPushIter (n - 1 - m) (locSource m) y| * periodTest k y
                ≤ ∑ y ∈ oddBelow (2 * 3 ^ k), (∑ z ∈ Finset.range (3 ^ (m + 1)),
                    if z % 2 = 1 ∧ syrOdd z (n - 1 - m) = y then |locSource m z| else 0) * periodTest k y :=
                  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hiter y) (periodTest_nonneg k y)
              _ = ∑ z ∈ Finset.range (3 ^ (m + 1)), ∑ y ∈ oddBelow (2 * 3 ^ k),
                    (if z % 2 = 1 ∧ syrOdd z (n - 1 - m) = y then |locSource m z| else 0) * periodTest k y := by
                  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              _ ≤ ∑ z ∈ Finset.range (3 ^ (m + 1)),
                    |locSource m z| * min (1 : ℝ) ((syrOdd z (n - 1 - m) : ℝ) / (2 * (3 : ℝ) ^ k)) := by
                  refine Finset.sum_le_sum fun z _ => ?_
                  by_cases hz : z % 2 = 1 ∧ syrOdd z (n - 1 - m) < 2 * 3 ^ k
                  · have hmem : syrOdd z (n - 1 - m) ∈ oddBelow (2 * 3 ^ k) :=
                      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz.2, syrOdd_odd_39a hz.1 _⟩
                    rw [Finset.sum_eq_single (syrOdd z (n - 1 - m))]
                    · simp only [hz.1, and_self, ↓reduceIte]
                      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                      rw [le_min_iff]
                      refine ⟨periodTest_le_one k _, ?_⟩
                      unfold periodTest; simp [syrOdd_odd_39a hz.1 _, hz.2]
                    · intro y _ hne; simp [Ne.symm hne]
                    · intro hnot; exact False.elim (hnot hmem)
                  · have h0 : ∑ y ∈ oddBelow (2 * 3 ^ k),
                        (if z % 2 = 1 ∧ syrOdd z (n - 1 - m) = y then |locSource m z| else 0) * periodTest k y = 0 :=
                      Finset.sum_eq_zero fun y hy => by
                        split_ifs with h
                        · exact False.elim (hz ⟨h.1, h.2.symm ▸ Finset.mem_range.mp (Finset.mem_filter.mp hy).1⟩)
                        · ring
                    rw [h0]; exact mul_nonneg (abs_nonneg _) (le_min zero_le_one (by positivity))
  rw [Finset.mul_sum]
  calc ∑ n ∈ Finset.Icc k (crossingDepthB k + C),
        (1 / (2 * (3 : ℝ) ^ k)) * ∑ y ∈ oddBelow (2 * 3 ^ k), |syrDensity (n + 1) y - syrDensity n y|
      ≤ ∑ n ∈ Finset.Icc k (crossingDepthB k + C),
          ((if n = k then extTerm k else 0) +
           ∑ m ∈ Finset.range n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
             |locSource m z| * min (1 : ℝ) ((syrOdd z (n - 1 - m) : ℝ) / (2 * (3 : ℝ) ^ k))) :=
        Finset.sum_le_sum hterm_n
    _ = (∑ n ∈ Finset.Icc k (crossingDepthB k + C), if n = k then extTerm k else 0) +
        ∑ n ∈ Finset.Icc k (crossingDepthB k + C), ∑ m ∈ Finset.range n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
          |locSource m z| * min (1 : ℝ) ((syrOdd z (n - 1 - m) : ℝ) / (2 * (3 : ℝ) ^ k)) :=
        Finset.sum_add_distrib
    _ = extTerm k + ∑ m ∈ Finset.range (crossingDepthB k + C), G k m := by
        congr 1
        · rw [Finset.sum_ite_eq']
          have hkB := (crossingDepthB_spec k).2.2.1
          simp [Finset.mem_Icc, show k ≤ crossingDepthB k + C by omega]
        · -- Swap `n ∈ Icc k (B_k + C)` and `m < n` into `m ∈ range (B_k + C)` and `n ∈ filter (m < ·)`
          have hrew_n : ∀ n ∈ Finset.Icc k (crossingDepthB k + C),
              ∑ m ∈ Finset.range n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
                |locSource m z| * min (1 : ℝ) ((syrOdd z (n - 1 - m) : ℝ) / (2 * (3 : ℝ) ^ k)) =
              ∑ m ∈ Finset.range (crossingDepthB k + C),
                if m < n then ∑ z ∈ Finset.range (3 ^ (m + 1)),
                  |locSource m z| * min (1 : ℝ) ((syrOdd z (n - 1 - m) : ℝ) / (2 * (3 : ℝ) ^ k)) else 0 := by
            intro n hn
            have hn_le : n ≤ crossingDepthB k + C := (Finset.mem_Icc.mp hn).2
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext m; simp only [Finset.mem_range, Finset.mem_filter]; omega
          rw [Finset.sum_congr rfl hrew_n, Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          dsimp [G]
          rw [← Finset.sum_filter, Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    _ = extTerm k + ∑' m : ℕ, G k m := by
        congr 1; symm
        refine tsum_eq_sum fun m hm => ?_
        rw [Finset.mem_range, not_lt] at hm
        dsimp [G]
        refine Finset.sum_eq_zero fun z _ => ?_
        have hempty : (Finset.Icc k (crossingDepthB k + C)).filter (fun n => m < n) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro n hn; have := (Finset.mem_Icc.mp hn).2; omega
        rw [hempty, Finset.sum_empty, mul_zero]

/-- Finite-depth signed window maximum testing ONE signed primitive increment at a time over
`B_k < n ≤ 3^k`: `M_k = max(0, max_{B_k < n ≤ 3^k} W_{k, n})`. -/
noncomputable def signedWindowMax (k : ℕ) : ℝ :=
  if h : (Finset.Ioc (crossingDepthB k) (3 ^ k)).Nonempty then
    max 0 ((Finset.Ioc (crossingDepthB k) (3 ^ k)).sup' h (singlePeriodInc k))
  else 0

theorem signedWindowMax_nonneg (k : ℕ) : 0 ≤ signedWindowMax k := by
  unfold signedWindowMax; split_ifs <;> [exact le_max_left _ _; exact le_rfl]

theorem singlePeriodInc_le_signedWindowMax {k n : ℕ}
    (hn : n ∈ Finset.Ioc (crossingDepthB k) (3 ^ k)) :
    singlePeriodInc k n ≤ signedWindowMax k := by
  unfold signedWindowMax
  have hne : (Finset.Ioc (crossingDepthB k) (3 ^ k)).Nonempty := ⟨n, hn⟩
  simp only [hne, ↓reduceDIte]
  exact (Finset.le_sup' (singlePeriodInc k) hn).trans (le_max_right _ _)

/-- Window combination `Φ_{k, J}(y) = ∑_{j ∈ [k - J, k]} φ_j(y)` satisfies `0 ≤ Φ ≤ 3/2` everywhere
and `1/3 ≤ Φ(y)` for every odd `y ∈ [2 * 3^(k - J), 2 * 3^k)`. -/
private theorem windowComb_bounds (k J y : ℕ) :
    0 ≤ (∑ j ∈ Finset.Icc (k - J) k, periodTest j y) ∧
    (∑ j ∈ Finset.Icc (k - J) k, periodTest j y) ≤ 3 / 2 ∧
    (y % 2 = 1 → 2 * 3 ^ (k - J) ≤ y → y < 2 * 3 ^ k →
      1 / 3 ≤ ∑ j ∈ Finset.Icc (k - J) k, periodTest j y) := by
  have hnn : 0 ≤ ∑ j ∈ Finset.Icc (k - J) k, periodTest j y :=
    Finset.sum_nonneg fun j _ => periodTest_nonneg j y
  have hub : ∑ j ∈ Finset.Icc (k - J) k, periodTest j y ≤ 3 / 2 := by
    by_cases hex : ∃ j ∈ Finset.Icc (k - J) k, y < 2 * 3 ^ j
    · set S : Finset ℕ := (Finset.Icc (k - J) k).filter (fun j => y < 2 * 3 ^ j)
      have hSne : S.Nonempty := by rcases hex with ⟨j, hj, hlt⟩; exact ⟨j, Finset.mem_filter.mpr ⟨hj, hlt⟩⟩
      set j₀ : ℕ := S.min' hSne
      have hj₀_mem : j₀ ∈ Finset.Icc (k - J) k ∧ y < 2 * 3 ^ j₀ := Finset.mem_filter.mp (Finset.min'_mem S hSne)
      have hj₀_lt : y < 2 * 3 ^ j₀ := hj₀_mem.2
      have hterm : ∀ j ∈ Finset.Icc (k - J) k,
          periodTest j y ≤ if j₀ ≤ j then (1 / 3 : ℝ) ^ (j - j₀) else 0 := by
        intro j hj
        by_cases hlt : y < 2 * 3 ^ j
        · have hj_ge : j₀ ≤ j := Finset.min'_le S j (Finset.mem_filter.mpr ⟨hj, hlt⟩)
          simp only [hj_ge, ↓reduceIte]
          unfold periodTest; split_ifs with h
          · have hpow : (3 : ℝ) ^ j = (3 : ℝ) ^ j₀ * (3 : ℝ) ^ (j - j₀) := by
              rw [← pow_add, Nat.add_sub_cancel' hj_ge]
            rw [hpow, one_div_pow]
            calc (y : ℝ) / (2 * ((3 : ℝ) ^ j₀ * (3 : ℝ) ^ (j - j₀)))
                ≤ (2 * (3 : ℝ) ^ j₀) / (2 * ((3 : ℝ) ^ j₀ * (3 : ℝ) ^ (j - j₀))) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hj₀_lt.le) (by positivity)
              _ = 1 / (3 : ℝ) ^ (j - j₀) := by
                  field_simp [show (3 : ℝ) ^ j₀ ≠ 0 by positivity, show (3 : ℝ) ^ (j - j₀) ≠ 0 by positivity]
          · positivity
        · unfold periodTest; simp only [hlt, and_false, ↓reduceIte]; split_ifs <;> positivity
      calc ∑ j ∈ Finset.Icc (k - J) k, periodTest j y
          ≤ ∑ j ∈ Finset.Icc (k - J) k, (if j₀ ≤ j then (1 / 3 : ℝ) ^ (j - j₀) else 0) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ r ∈ Finset.range (k + 1), (1 / 3 : ℝ) ^ r := by
            rw [← Finset.sum_filter]
            have hinj : Set.InjOn (fun j => j - j₀) ((Finset.Icc (k - J) k).filter (fun j => j₀ ≤ j) : Set ℕ) :=
              fun a ha b hb hab => by
                have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
                dsimp at hab; omega
            rw [← Finset.sum_image hinj]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
            intro r hr; rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
            have hj_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
            exact Finset.mem_range.mpr (by omega)
        _ ≤ 3 / 2 := by
            have hg := hasSum_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
            have hle := hg.summable.sum_le_tsum (Finset.range (k + 1)) fun _ _ => by positivity
            rw [hg.tsum_eq] at hle; norm_num at hle; exact hle
    · push Not at hex
      have h0 : ∑ j ∈ Finset.Icc (k - J) k, periodTest j y = 0 :=
        Finset.sum_eq_zero fun j hj => by unfold periodTest; simp [show ¬ y < 2 * 3 ^ j by have := hex j hj; omega]
      rw [h0]; norm_num
  have hlb : y % 2 = 1 → 2 * 3 ^ (k - J) ≤ y → y < 2 * 3 ^ k →
      1 / 3 ≤ ∑ j ∈ Finset.Icc (k - J) k, periodTest j y := by
    intro hyo hlo hhi
    set S : Finset ℕ := (Finset.Icc (k - J) k).filter (fun j => y < 2 * 3 ^ j)
    have hSne : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.sub_le k J, le_rfl⟩, hhi⟩⟩
    set j₀ : ℕ := S.min' hSne
    have hj₀_mem : j₀ ∈ Finset.Icc (k - J) k ∧ y < 2 * 3 ^ j₀ := Finset.mem_filter.mp (Finset.min'_mem S hSne)
    have hj₀_icc := Finset.mem_Icc.mp hj₀_mem.1
    have hj₀_gt : k - J < j₀ := by
      by_contra hle
      have heq : j₀ = k - J := by omega
      have hlt' : y < 2 * 3 ^ j₀ := hj₀_mem.2
      rw [heq] at hlt'; omega
    have hprev_ge : 2 * 3 ^ (j₀ - 1) ≤ y := by
      by_contra hlt; push Not at hlt
      have hpmem : j₀ - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hlt⟩
      have := Finset.min'_le S (j₀ - 1) hpmem; omega
    have hsingle : 1 / 3 ≤ periodTest j₀ y := by
      unfold periodTest; simp only [hyo, hj₀_mem.2, and_self, ↓reduceIte]
      have h3eq : (3 : ℝ) ^ j₀ = 3 * (3 : ℝ) ^ (j₀ - 1) := by
        conv_lhs => rw [show j₀ = (j₀ - 1) + 1 by omega, pow_succ']
      rw [h3eq]
      calc (1 / 3 : ℝ) = (2 * (3 : ℝ) ^ (j₀ - 1)) / (2 * (3 * (3 : ℝ) ^ (j₀ - 1))) := by
            field_simp [show (3 : ℝ) ^ (j₀ - 1) ≠ 0 by positivity]
        _ ≤ (y : ℝ) / (2 * (3 * (3 : ℝ) ^ (j₀ - 1))) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hprev_ge) (by positivity)
    exact hsingle.trans (Finset.single_le_sum (fun j _ => periodTest_nonneg j y) hj₀_mem.1)
  exact ⟨hnn, hub, hlb⟩

private noncomputable def signedBlockMax (k : ℕ) : ℝ :=
  (Finset.Icc (k - Nat.sqrt k) k).sup' (Finset.nonempty_Icc.mpr (Nat.sub_le k _)) signedWindowMax

private theorem signedWindowMax_tendsto_zero_of_all_bounded
    (hbdd : ∀ n : ℕ, 0 < n → BddAbove (Set.range (fun t : ℕ => Collatz.iter t n))) :
    Tendsto signedWindowMax atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_tend : Tendsto (fun M : ℕ => ∑' m : ℕ, if M ≤ m then sourceL1Norm m else 0) atTop (nhds 0) := by
    have h1 := tendsto_tsum_tail_zero_39a (f := sourceL1Norm) source_l1_summable
    refine h1.congr fun M => ?_
    have hs : Summable (fun m : ℕ => if M ≤ m then sourceL1Norm m else 0) :=
      source_l1_summable.of_nonneg_of_le (fun m => by split_ifs <;> [exact sourceL1Norm_nonneg m; exact le_rfl])
        (fun m => by split_ifs <;> [exact le_rfl; exact sourceL1Norm_nonneg m])
    have h0 : ∑ m ∈ Finset.range M, (if M ≤ m then sourceL1Norm m else 0) = 0 :=
      Finset.sum_eq_zero fun m hm => by simp [show ¬ M ≤ m by have := Finset.mem_range.mp hm; omega]
    rw [← hs.sum_add_tsum_nat_add M, h0, zero_add]
    exact tsum_congr fun k => by simp
  obtain ⟨M, hM⟩ := (tendsto_order.mp htail_tend).2 (ε / 2) (by linarith) |>.exists
  set A_M : ℝ := ∑ m ∈ Finset.range M, sourceL1Norm m
  have hAM_nn : 0 ≤ A_M := Finset.sum_nonneg fun _ _ => sourceL1Norm_nonneg _
  have hndiv : ∀ z : ℕ, z % 2 = 1 → Tendsto (rDiscProd z) atTop (nhds 0) := fun z hz => by
    have hnd : ¬ IsDivergentOrbit z := by
      intro hdiv
      obtain ⟨B, hB⟩ := hbdd z (by omega)
      obtain ⟨t, ht⟩ := hdiv B
      exact not_lt_of_ge (hB ⟨t, rfl⟩) ht
    simpa [rDiscInf_eq_zero_of_not_divergent hz hnd] using rDiscProd_tendsto_rDiscInf z
  have hex_J : ∀ z ∈ Finset.range (3 ^ M), ∃ J : ℕ, ∀ j ≥ J,
      z % 2 = 1 → rDiscProd z j < ε / (2 * (A_M + 1)) := by
    intro z _
    by_cases hz : z % 2 = 1
    · obtain ⟨J, hJ⟩ := (tendsto_order.mp (hndiv z hz)).2 (ε / (2 * (A_M + 1))) (by positivity) |>.exists_forall_of_atTop
      exact ⟨J, fun j hj _ => hJ j hj⟩
    · exact ⟨0, fun _ _ h => absurd h hz⟩
  choose JOf hJOf using hex_J
  set J₀ : ℕ := (Finset.range (3 ^ M)).attach.sup fun z => JOf z.1 z.2
  refine ⟨max 2 (M + J₀ + 1), fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (signedWindowMax_nonneg k)]
  have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
  have hkMJ : M + J₀ + 1 ≤ k := le_trans (le_max_right _ _) hk
  have hB_ge : k ≤ crossingDepthB k := (crossingDepthB_spec k).2.2.1
  have hne : (Finset.Ioc (crossingDepthB k) (3 ^ k)).Nonempty :=
    ⟨3 ^ k, Finset.mem_Ioc.mpr ⟨crossingDepthB_lt_three_pow hk2, le_rfl⟩⟩
  unfold signedWindowMax; simp only [hne, ↓reduceDIte, max_lt_iff]
  refine ⟨hε, (Finset.sup'_lt_iff hne).mpr fun n hn => ?_⟩
  have hBn : crossingDepthB k < n := (Finset.mem_Ioc.mp hn).1
  have hkn : k < n := lt_of_le_of_lt hB_ge hBn
  rcases single_period_increment_source_decomp k n with ⟨hdecomp, _, hext0⟩
  rw [hdecomp, hext0 hkn, zero_add]
  have hMn : M ≤ n := by omega
  rw [← Finset.sum_range_add_sum_Ico _ hMn]
  have hhead : ∑ m ∈ Finset.range M, ∑ z ∈ Finset.range (3 ^ (m + 1)),
      locSource m z * rDiscProd z (n - 1 - m) * periodTest k (syrOdd z (n - 1 - m)) ≤
      A_M * (ε / (2 * (A_M + 1))) := by
    have hterm : ∀ m ∈ Finset.range M, ∑ z ∈ Finset.range (3 ^ (m + 1)),
        locSource m z * rDiscProd z (n - 1 - m) * periodTest k (syrOdd z (n - 1 - m)) ≤
        sourceL1Norm m * (ε / (2 * (A_M + 1))) := by
      intro m hm
      have hmM : m < M := Finset.mem_range.mp hm
      unfold sourceL1Norm; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun z hz => ?_
      by_cases hzo : z % 2 = 1
      · have hzM : z < 3 ^ M := lt_of_lt_of_le (Finset.mem_range.mp hz) (Nat.pow_le_pow_right (by decide) (by omega))
        have hj_ge : JOf z (Finset.mem_range.mpr hzM) ≤ n - 1 - m := by
          have hleJ : JOf z (Finset.mem_range.mpr hzM) ≤ J₀ :=
            Finset.le_sup (f := fun w : {x // x ∈ Finset.range (3 ^ M)} => JOf w.1 w.2)
              (Finset.mem_attach _ ⟨z, Finset.mem_range.mpr hzM⟩)
          omega
        have hr_lt := hJOf z (Finset.mem_range.mpr hzM) (n - 1 - m) hj_ge hzo
        calc locSource m z * rDiscProd z (n - 1 - m) * periodTest k (syrOdd z (n - 1 - m))
            ≤ |locSource m z * rDiscProd z (n - 1 - m) * periodTest k (syrOdd z (n - 1 - m))| := le_abs_self _
          _ = |locSource m z| * rDiscProd z (n - 1 - m) * periodTest k (syrOdd z (n - 1 - m)) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (rDiscProd_nonneg_39a z _), abs_of_nonneg (periodTest_nonneg k _)]
          _ ≤ |locSource m z| * rDiscProd z (n - 1 - m) :=
              mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (rDiscProd_nonneg_39a z _)) (periodTest_le_one k _)
          _ ≤ |locSource m z| * (ε / (2 * (A_M + 1))) := mul_le_mul_of_nonneg_left hr_lt.le (abs_nonneg _)
      · rw [locSource_eq_zero_of_even_39a hzo, zero_mul, zero_mul, abs_zero, zero_mul]
    exact (Finset.sum_le_sum hterm).trans_eq (Finset.sum_mul _ _ _).symm
  have htail : ∑ m ∈ Finset.Ico M n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
      locSource m z * rDiscProd z (n - 1 - m) * periodTest k (syrOdd z (n - 1 - m)) ≤
      ∑' m : ℕ, if M ≤ m then sourceL1Norm m else 0 := by
    have hterm : ∀ m ∈ Finset.Ico M n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
        locSource m z * rDiscProd z (n - 1 - m) * periodTest k (syrOdd z (n - 1 - m)) ≤
        if M ≤ m then sourceL1Norm m else 0 := by
      intro m hm
      simp only [(Finset.mem_Ico.mp hm).1, ↓reduceIte]
      unfold sourceL1Norm
      refine Finset.sum_le_sum fun z _ => ?_
      calc locSource m z * rDiscProd z (n - 1 - m) * periodTest k (syrOdd z (n - 1 - m))
          ≤ |locSource m z| * rDiscProd z (n - 1 - m) * periodTest k (syrOdd z (n - 1 - m)) := by
            refine (le_abs_self _).trans_eq ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (rDiscProd_nonneg_39a z _), abs_of_nonneg (periodTest_nonneg k _)]
        _ ≤ |locSource m z| * 1 :=
            mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (rDiscProd_nonneg_39a z _)) (periodTest_le_one k _) |>.trans
              (mul_le_mul_of_nonneg_left (rDiscProd_le_one_39a z _) (abs_nonneg _))
        _ = |locSource m z| := mul_one _
    have hs : Summable (fun m : ℕ => if M ≤ m then sourceL1Norm m else 0) :=
      source_l1_summable.of_nonneg_of_le (fun m => by split_ifs <;> [exact sourceL1Norm_nonneg m; exact le_rfl])
        (fun m => by split_ifs <;> [exact le_rfl; exact sourceL1Norm_nonneg m])
    exact (Finset.sum_le_sum hterm).trans (hs.sum_le_tsum (Finset.Ico M n) fun m _ => by
      split_ifs <;> [exact sourceL1Norm_nonneg m; exact le_rfl])
  have hA_lt : A_M * (ε / (2 * (A_M + 1))) < ε / 2 := by
    have hAnn : 0 ≤ A_M := Finset.sum_nonneg fun _ _ => sourceL1Norm_nonneg _
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

private theorem liminf_signedBlockMax_eq_zero_of_tendsto_zero
    (h0 : Tendsto signedWindowMax atTop (nhds 0)) :
    liminf signedBlockMax atTop = 0 := by
  have hblk0 : Tendsto signedBlockMax atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at h0 ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := h0 ε hε
    refine ⟨max 4 (2 * K), fun k hk => ?_⟩
    have hgeK : K ≤ k - Nat.sqrt k := by
      have hk4 : 4 ≤ k := le_trans (le_max_left _ _) hk
      have hk2K : 2 * K ≤ k := le_trans (le_max_right _ _) hk
      have h2s : 2 * Nat.sqrt k ≤ k := by
        have hsq : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
        by_cases hs : Nat.sqrt k ≤ 1
        · omega
        · nlinarith
      omega
    have hnn : 0 ≤ signedBlockMax k :=
      (signedWindowMax_nonneg k).trans (Finset.le_sup' signedWindowMax (Finset.mem_Icc.mpr ⟨Nat.sub_le k _, le_rfl⟩))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    unfold signedBlockMax
    rw [Finset.sup'_lt_iff]
    intro j hj
    have hjK : K ≤ j := hgeK.trans (Finset.mem_Icc.mp hj).1
    have := hK j hjK
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (signedWindowMax_nonneg j)] at this
  exact hblk0.liminf_eq

private theorem crossing_time_bounds_39a {r : ℕ} (hr_odd : r % 2 = 1) (hr_div : IsDivergentOrbit r)
    (T_k : ℕ → ℕ) (hTk_ge : ∀ k : ℕ, 2 * 3 ^ k ≤ syrOdd r (T_k k))
    (hTk_min : ∀ k t : ℕ, t < T_k k → syrOdd r t < 2 * 3 ^ k) :
    (∀ L : ℕ, ∀ᶠ k : ℕ in atTop, crossingDepthB k + L < T_k k) ∧
    (∀ J : ℕ, ∀ᶠ k : ℕ in atTop, T_k k ≤ 3 ^ (k - J)) := by
  constructor
  · intro L
    obtain ⟨t₀, ht₀⟩ := (tendsto_order.mp (syrOdd_add_one_div_three_halves_tendsto_zero hr_odd)).2
      ((2 / 3 : ℝ) ^ (L + 1)) (by positivity) |>.exists_forall_of_atTop
    set Ymax := (Finset.range (max t₀ (L + 1))).sup (syrOdd r)
    refine eventually_atTop.mpr ⟨Ymax + 1, fun k hk => ?_⟩
    have hTk_big : max t₀ (L + 1) ≤ T_k k := by
      by_contra hlt; push Not at hlt
      have hle1 : syrOdd r (T_k k) ≤ Ymax := Finset.le_sup (Finset.mem_range.mpr hlt)
      have h23 : Ymax < 2 * 3 ^ k := by
        have : k < 3 ^ k := Nat.lt_pow_self (by decide : 1 < 3); omega
      have := hTk_ge k; omega
    have hsmall := ht₀ (T_k k) (le_trans (le_max_left _ _) hTk_big)
    have h1 : (2 * (3 : ℝ) ^ k) < (2 / 3 : ℝ) ^ (L + 1) * (3 / 2 : ℝ) ^ (T_k k) := by
      have hge : 2 * (3 : ℝ) ^ k ≤ (syrOdd r (T_k k) : ℝ) := by exact_mod_cast hTk_ge k
      have h2 : (syrOdd r (T_k k) : ℝ) + 1 < (2 / 3 : ℝ) ^ (L + 1) * (3 / 2 : ℝ) ^ (T_k k) :=
        (div_lt_iff₀ (by positivity)).mp hsmall
      linarith
    have hB_le := (crossingDepthB_spec k).1
    have hpow_lt : (3 / 2 : ℝ) ^ (crossingDepthB k + L + 1) < (3 / 2 : ℝ) ^ (T_k k) := by
      have hmul : (3 / 2 : ℝ) ^ (L + 1) * ((2 / 3 : ℝ) ^ (L + 1) * (3 / 2 : ℝ) ^ (T_k k)) = (3 / 2 : ℝ) ^ (T_k k) := by
        rw [← mul_assoc, ← mul_pow]; norm_num
      have hlt2 := mul_lt_mul_of_pos_left (hB_le.trans_lt h1) (show (0 : ℝ) < (3 / 2 : ℝ) ^ (L + 1) by positivity)
      rw [hmul, ← pow_add, show L + 1 + crossingDepthB k = crossingDepthB k + L + 1 by omega] at hlt2
      exact hlt2
    have hnat_lt : crossingDepthB k + L + 1 < T_k k := by
      by_contra hle; push Not at hle
      exact not_lt_of_ge (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) hle) hpow_lt
    omega
  · intro J
    have hrec := divergent_odd_reciprocal_summable hr_odd hr_div
    set δ : ℝ := 1 / (4 * (3 : ℝ) ^ J)
    have hδ_pos : 0 < δ := by positivity
    have htail0 : Tendsto (fun t₁ : ℕ => ∑' s : ℕ, (1 : ℝ) / (syrOdd r (s + t₁) : ℝ)) atTop (nhds 0) :=
      tendsto_tsum_tail_zero_39a (f := fun t : ℕ => (1 : ℝ) / (syrOdd r t : ℝ)) hrec
    obtain ⟨t₁, ht₁⟩ := (tendsto_order.mp htail0).2 (δ / 2) (by linarith) |>.exists
    refine eventually_atTop.mpr ⟨max (J + 1) (2 * t₁ * 3 ^ J + J + 2), fun k hk => ?_⟩
    have hkJ : J + 1 ≤ k := le_trans (le_max_left _ _) hk
    have hbound_r : (T_k k : ℝ) ≤ (t₁ : ℝ) + (2 * (3 : ℝ) ^ k) * (δ / 2) := by
      by_cases hle : T_k k ≤ t₁
      · have : (T_k k : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast hle
        linarith [show (0 : ℝ) ≤ (2 * (3 : ℝ) ^ k) * (δ / 2) by positivity]
      · have hsum_lb : ((T_k k - t₁ : ℕ) : ℝ) / (2 * (3 : ℝ) ^ k) ≤
            ∑ t ∈ Finset.Ico t₁ (T_k k), (1 : ℝ) / (syrOdd r t : ℝ) := by
          calc ((T_k k - t₁ : ℕ) : ℝ) / (2 * (3 : ℝ) ^ k)
              = ∑ _t ∈ Finset.Ico t₁ (T_k k), (1 : ℝ) / (2 * (3 : ℝ) ^ k) := by
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
            _ ≤ ∑ t ∈ Finset.Ico t₁ (T_k k), (1 : ℝ) / (syrOdd r t : ℝ) :=
                Finset.sum_le_sum fun t ht => one_div_le_one_div_of_le
                  (by exact_mod_cast syrOdd_pos_39a hr_odd t)
                  (by exact_mod_cast (hTk_min k t (Finset.mem_Ico.mp ht).2).le)
        have hsum_ub : ∑ t ∈ Finset.Ico t₁ (T_k k), (1 : ℝ) / (syrOdd r t : ℝ) ≤
            ∑' s : ℕ, (1 : ℝ) / (syrOdd r (s + t₁) : ℝ) := by
          have hshift : ∑ t ∈ Finset.Ico t₁ (T_k k), (1 : ℝ) / (syrOdd r t : ℝ) =
              ∑ s ∈ Finset.range (T_k k - t₁), (1 : ℝ) / (syrOdd r (s + t₁) : ℝ) := by
            refine Finset.sum_nbij (fun t => t - t₁)
              (fun t ht => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp ht; omega))
              (fun a ha b hb hab => by
                have ha1 := (Finset.mem_Ico.mp ha).1; have hb1 := (Finset.mem_Ico.mp hb).1
                dsimp at hab; omega)
              (fun s hs => ⟨s + t₁, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩), by show (s + t₁) - t₁ = s; omega⟩)
              (fun t ht => by rw [Nat.sub_add_cancel (Finset.mem_Ico.mp ht).1])
          rw [hshift]
          exact ((summable_nat_add_iff t₁).mpr hrec).sum_le_tsum _ fun _ _ => by positivity
        have hlt_sub : ((T_k k - t₁ : ℕ) : ℝ) ≤ (2 * (3 : ℝ) ^ k) * (δ / 2) := by
          rw [← div_le_iff₀' (by positivity)]
          exact hsum_lb.trans (hsum_ub.trans ht₁.le)
        have hT_eq : (T_k k : ℝ) = (t₁ : ℝ) + ((T_k k - t₁ : ℕ) : ℝ) := by
          exact_mod_cast (show T_k k = t₁ + (T_k k - t₁) by omega)
        linarith
    have ht1_le : (t₁ : ℝ) ≤ (3 : ℝ) ^ (k - J) / 2 := by
      have h3kJ : 2 * t₁ ≤ 3 ^ (k - J) := by
        have hkbig : 2 * t₁ * 3 ^ J + J + 2 ≤ k := le_trans (le_max_right _ _) hk
        have h1 : k - J < 3 ^ (k - J) := Nat.lt_pow_self (by decide : 1 < 3)
        have h2 : 2 * t₁ ≤ 2 * t₁ * 3 ^ J := Nat.le_mul_of_pos_right _ (by positivity)
        omega
      have h3kJ_r : 2 * (t₁ : ℝ) ≤ (3 : ℝ) ^ (k - J) := by exact_mod_cast h3kJ
      linarith
    have h2nd : (2 * (3 : ℝ) ^ k) * (δ / 2) ≤ (3 : ℝ) ^ (k - J) / 2 := by
      dsimp [δ]
      have hpow : (3 : ℝ) ^ k = (3 : ℝ) ^ (k - J) * (3 : ℝ) ^ J := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow]; field_simp [show (3 : ℝ) ^ J ≠ 0 by positivity]; linarith [show (0 : ℝ) ≤ (3 : ℝ) ^ (k - J) by positivity]
    have hreal : (T_k k : ℝ) ≤ (3 : ℝ) ^ (k - J) := by linarith
    exact_mod_cast hreal

private theorem interval_shift_diff_le_39a {f : ℕ → ℝ} (hf_nn : ∀ t, 0 ≤ f t) (hf_le : ∀ t, f t ≤ 3 / 2)
    {A0 B0 H L_max : ℕ} (hAB : A0 - B0 ≤ L_max) (hBA : B0 - A0 ≤ L_max) :
    |∑ t ∈ Finset.Ico A0 (A0 + H), f t - ∑ t ∈ Finset.Ico B0 (B0 + H), f t| ≤
      (3 / 2 : ℝ) * (2 * (L_max : ℝ)) := by
  have hdecomp : ∀ (S₁ S₂ : Finset ℕ),
      ∑ t ∈ S₁, f t - ∑ t ∈ S₂, f t =
        ∑ t ∈ S₁ \ S₂, f t - ∑ t ∈ S₂ \ S₁, f t := fun S₁ S₂ => by
    have h1 := Finset.sum_sdiff (s₁ := S₁ ∩ S₂) (s₂ := S₁) Finset.inter_subset_left (f := f)
    have h2 := Finset.sum_sdiff (s₁ := S₂ ∩ S₁) (s₂ := S₂) Finset.inter_subset_left (f := f)
    rw [Finset.sdiff_inter_self_left] at h1 h2
    rw [Finset.inter_comm] at h2; linarith
  rw [hdecomp]
  have h1_le : ∑ t ∈ Finset.Ico A0 (A0 + H) \ Finset.Ico B0 (B0 + H), f t ≤ (3 / 2 : ℝ) * (L_max : ℝ) := by
    have hcard : (Finset.Ico A0 (A0 + H) \ Finset.Ico B0 (B0 + H)).card ≤ L_max := by
      by_cases hle : A0 ≤ B0
      · have hsub : Finset.Ico A0 (A0 + H) \ Finset.Ico B0 (B0 + H) ⊆ Finset.Ico A0 B0 := by
          intro t ht; simp only [Finset.mem_sdiff, Finset.mem_Ico] at ht ⊢; omega
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
      · have hsub : Finset.Ico A0 (A0 + H) \ Finset.Ico B0 (B0 + H) ⊆ Finset.Ico (B0 + H) (A0 + H) := by
          intro t ht; simp only [Finset.mem_sdiff, Finset.mem_Ico] at ht ⊢; omega
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
    calc ∑ t ∈ Finset.Ico A0 (A0 + H) \ Finset.Ico B0 (B0 + H), f t
        ≤ ∑ _t ∈ Finset.Ico A0 (A0 + H) \ Finset.Ico B0 (B0 + H), (3 / 2 : ℝ) := Finset.sum_le_sum fun t _ => hf_le t
      _ = ((Finset.Ico A0 (A0 + H) \ Finset.Ico B0 (B0 + H)).card : ℝ) * (3 / 2 : ℝ) := by simp
      _ ≤ (L_max : ℝ) * (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
      _ = (3 / 2 : ℝ) * (L_max : ℝ) := by ring
  have h2_le : ∑ t ∈ Finset.Ico B0 (B0 + H) \ Finset.Ico A0 (A0 + H), f t ≤ (3 / 2 : ℝ) * (L_max : ℝ) := by
    have hcard : (Finset.Ico B0 (B0 + H) \ Finset.Ico A0 (A0 + H)).card ≤ L_max := by
      by_cases hle : B0 ≤ A0
      · have hsub : Finset.Ico B0 (B0 + H) \ Finset.Ico A0 (A0 + H) ⊆ Finset.Ico B0 A0 := by
          intro t ht; simp only [Finset.mem_sdiff, Finset.mem_Ico] at ht ⊢; omega
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
      · have hsub : Finset.Ico B0 (B0 + H) \ Finset.Ico A0 (A0 + H) ⊆ Finset.Ico (A0 + H) (B0 + H) := by
          intro t ht; simp only [Finset.mem_sdiff, Finset.mem_Ico] at ht ⊢; omega
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
    calc ∑ t ∈ Finset.Ico B0 (B0 + H) \ Finset.Ico A0 (A0 + H), f t
        ≤ ∑ _t ∈ Finset.Ico B0 (B0 + H) \ Finset.Ico A0 (A0 + H), (3 / 2 : ℝ) := Finset.sum_le_sum fun t _ => hf_le t
      _ = ((Finset.Ico B0 (B0 + H) \ Finset.Ico A0 (A0 + H)).card : ℝ) * (3 / 2 : ℝ) := by simp
      _ ≤ (L_max : ℝ) * (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
      _ = (3 / 2 : ℝ) * (L_max : ℝ) := by ring
  have h1_nn : 0 ≤ ∑ t ∈ Finset.Ico A0 (A0 + H) \ Finset.Ico B0 (B0 + H), f t := Finset.sum_nonneg fun t _ => hf_nn t
  have h2_nn : 0 ≤ ∑ t ∈ Finset.Ico B0 (B0 + H) \ Finset.Ico A0 (A0 + H), f t := Finset.sum_nonneg fun t _ => hf_nn t
  rw [abs_le]; constructor <;> linarith

private theorem all_bounded_of_liminf_signedBlockMax_eq_zero
    (hlim0 : liminf signedBlockMax atTop = 0) :
    ∀ n : ℕ, 0 < n → BddAbove (Set.range (fun t : ℕ => Collatz.iter t n)) := by
  intro n0 hn0
  by_contra hunb
  have hdiv_n0 : IsDivergentOrbit n0 := by
    intro B; by_contra hle; push Not at hle
    exact hunb ⟨B, by rintro _ ⟨k, rfl⟩; exact hle k⟩
  have hodd0 := divergent_syrIter_tendsto_atTop.2.2.1 n0 hn0 hdiv_n0
  let D : DivComp := Quotient.mk divCompSetoid ⟨n0 / 2 ^ twoVal n0, hodd0⟩
  set F_D : ℝ := divFlux D
  have hFD_pos : 0 < F_D := divFlux_pos D
  set r : ℕ := (Quotient.out D).1
  have hr_odd : r % 2 = 1 := (Quotient.out D).2.1
  have hr_div : IsDivergentOrbit r := (Quotient.out D).2.2
  have hcross_ex : ∀ k : ℕ, ∃ t : ℕ, 2 * 3 ^ k ≤ syrOdd r t := fun k => by
    obtain ⟨T, hT⟩ := (divergent_syrIter_tendsto_atTop.2.1 r hr_odd hr_div).1 (2 * 3 ^ k)
    exact ⟨T, (hT T le_rfl).le⟩
  let T_k : ℕ → ℕ := fun k => Nat.find (hcross_ex k)
  have hTk_ge : ∀ k : ℕ, 2 * 3 ^ k ≤ syrOdd r (T_k k) := fun k => Nat.find_spec (hcross_ex k)
  have hTk_min : ∀ k t : ℕ, t < T_k k → syrOdd r t < 2 * 3 ^ k := fun k t ht =>
    not_le.mp (Nat.find_min (hcross_ex k) ht)
  rcases crossing_time_bounds_39a hr_odd hr_div T_k hTk_ge hTk_min with ⟨hTk_sub_B, hTk_small⟩
  set ε : ℝ := F_D / 24
  have hε_pos : 0 < ε := by positivity
  have htail_tend : Tendsto (fun M : ℕ => ∑' m : ℕ, if M ≤ m then sourceL1Norm m else 0) atTop (nhds 0) := by
    have h1 := tendsto_tsum_tail_zero_39a (f := sourceL1Norm) source_l1_summable
    refine h1.congr fun M => ?_
    have hs : Summable (fun m : ℕ => if M ≤ m then sourceL1Norm m else 0) :=
      source_l1_summable.of_nonneg_of_le (fun m => by split_ifs <;> [exact sourceL1Norm_nonneg m; exact le_rfl])
        (fun m => by split_ifs <;> [exact le_rfl; exact sourceL1Norm_nonneg m])
    have h0 : ∑ m ∈ Finset.range M, (if M ≤ m then sourceL1Norm m else 0) = 0 :=
      Finset.sum_eq_zero fun m hm => by simp [show ¬ M ≤ m by have := Finset.mem_range.mp hm; omega]
    rw [← hs.sum_add_tsum_nat_add M, h0, zero_add]
    exact tsum_congr fun k => by simp
  obtain ⟨M, hM⟩ := (tendsto_order.mp htail_tend).2 ε hε_pos |>.exists
  set A_M : ℝ := ∑ m ∈ Finset.range M, sourceL1Norm m
  have hAM_nn : 0 ≤ A_M := Finset.sum_nonneg fun _ _ => sourceL1Norm_nonneg _
  let divCompOf : ℕ → DivComp := fun z =>
    if h : z % 2 = 1 ∧ IsDivergentOrbit z then Quotient.mk divCompSetoid ⟨z, h⟩ else D
  let C_M : Finset DivComp := insert D ((Finset.range (3 ^ M)).image divCompOf)
  have hD_mem : D ∈ C_M := Finset.mem_insert_self D _
  let rep : DivComp → ℕ := fun B => (Quotient.out B).1
  have hcoal_ex : ∀ z : ℕ, ∃ a b : ℕ,
      (z % 2 = 1 ∧ IsDivergentOrbit z) → syrOdd z a = syrOdd (rep (divCompOf z)) b := by
    intro z
    by_cases hz : z % 2 = 1 ∧ IsDivergentOrbit z
    · have hmk : Quotient.mk divCompSetoid (⟨z, hz⟩ : DivOdd) = divCompOf z := by
        simp [divCompOf, hz]
      have heq : Quotient.mk divCompSetoid (⟨z, hz⟩ : DivOdd) =
          Quotient.mk divCompSetoid (Quotient.out (divCompOf z)) :=
        hmk.trans (Quotient.out_eq (divCompOf z)).symm
      rcases Quotient.exact heq with ⟨a, b, hab⟩
      exact ⟨a, b, fun _ => hab⟩
    · exact ⟨0, 0, fun h => absurd h hz⟩
  choose aOf bOf habOf using hcoal_ex
  set L_max : ℕ := (Finset.range (3 ^ M)).sup (fun z => aOf z + bOf z + M + 1) + 1
  obtain ⟨H, hH_gt⟩ := exists_nat_gt (max 1 (3 * (L_max : ℝ) * A_M / ε))
  have hH_pos : 1 ≤ H := by
    have h1 : (1 : ℝ) < (H : ℝ) := (le_max_left _ _).trans_lt hH_gt
    have h1' : 1 < H := by exact_mod_cast h1
    omega
  have hH_err : (3 / 2 : ℝ) * (2 * (L_max : ℝ)) * A_M / (H : ℝ) < ε := by
    have h1 : 3 * (L_max : ℝ) * A_M / ε < (H : ℝ) := (le_max_right _ _).trans_lt hH_gt
    have h2 := (div_lt_iff₀ hε_pos).mp h1
    rw [div_lt_iff₀ (by exact_mod_cast (show 0 < H by omega) : (0 : ℝ) < (H : ℝ))]
    linarith
  set J : ℕ := H + 1
  have hr_close_ex : ∀ z ∈ Finset.range (3 ^ M), ∃ K : ℕ, ∀ j ≥ K,
      z % 2 = 1 → |rDiscProd z j - rDiscInf z| < ε / (2 * (A_M + 1)) := by
    intro z _
    by_cases hz : z % 2 = 1
    · obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (rDiscProd_tendsto_rDiscInf z))
        (ε / (2 * (A_M + 1))) (by positivity)
      exact ⟨K, fun j hj _ => by simpa [Real.dist_eq] using hK j hj⟩
    · exact ⟨0, fun _ _ h => absurd h hz⟩
  choose KOf hKOf using hr_close_ex
  set K₀ : ℕ := (Finset.range (3 ^ M)).attach.sup fun z => KOf z.1 z.2
  have hTk_ev : ∀ᶠ k : ℕ in atTop,
      crossingDepthB k + (H + M + L_max + K₀ + 2) < T_k k ∧
      T_k k ≤ 3 ^ (k - J) ∧
      max (J + 2) (J ^ 2 + 2) ≤ k :=
    ((hTk_sub_B (H + M + L_max + K₀ + 2)).and (hTk_small J)).and
      (eventually_ge_atTop (max (J + 2) (J ^ 2 + 2))) |>.mono fun k ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩
  set c_D : ℝ := F_D / (12 * ((J : ℝ) + 1))
  have hcD_pos : 0 < c_D := by positivity
  have hblk_ge : ∀ᶠ k : ℕ in atTop, c_D ≤ signedBlockMax k := by
    filter_upwards [hTk_ev] with k ⟨hTk_lo, hTk_hi, hk_big⟩
    have hkJ : J + 2 ≤ k := le_trans (le_max_left _ _) hk_big
    have hk_sq : J ^ 2 + 2 ≤ k := le_trans (le_max_right _ _) hk_big
    have hJ_le_sqrt : J ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by nlinarith)
    set I_n := Finset.Ico (T_k k - H) (T_k k)
    set I_j := Finset.Icc (k - J) k
    have hT_ge_H : H ≤ T_k k := by omega
    have hIn_card : I_n.card = H := by dsimp [I_n]; rw [Nat.card_Ico]; omega
    have hIj_card : I_j.card = J + 1 := by dsimp [I_j]; rw [Nat.card_Icc]; omega
    have havg_ub : (1 / (H : ℝ)) * ∑ n ∈ I_n, ∑ j ∈ I_j, singlePeriodInc j n ≤
        ((J : ℝ) + 1) * signedBlockMax k := by
      have hstep : ∀ n ∈ I_n, ∑ j ∈ I_j, singlePeriodInc j n ≤ ((J : ℝ) + 1) * signedBlockMax k := by
        intro n hn
        have hn_lo : T_k k - H ≤ n := (Finset.mem_Ico.mp hn).1
        have hn_hi : n < T_k k := (Finset.mem_Ico.mp hn).2
        have hj_le : ∀ j ∈ I_j, singlePeriodInc j n ≤ signedBlockMax k := by
          intro j hj
          have hj_icc := Finset.mem_Icc.mp hj
          have hBj_lt : crossingDepthB j < n :=
            lt_of_le_of_lt (crossingDepthB_mono hj_icc.2) (by omega)
          have hn_le_3j : n ≤ 3 ^ j :=
            hn_hi.le.trans (hTk_hi.trans (Nat.pow_le_pow_right (by decide) hj_icc.1))
          have h1 := singlePeriodInc_le_signedWindowMax (Finset.mem_Ioc.mpr ⟨hBj_lt, hn_le_3j⟩)
          have hj_blk : j ∈ Finset.Icc (k - Nat.sqrt k) k :=
            Finset.mem_Icc.mpr ⟨by omega, hj_icc.2⟩
          exact h1.trans (Finset.le_sup' signedWindowMax hj_blk)
        calc ∑ j ∈ I_j, singlePeriodInc j n
            ≤ ∑ _j ∈ I_j, signedBlockMax k := Finset.sum_le_sum hj_le
          _ = ((J : ℝ) + 1) * signedBlockMax k := by rw [Finset.sum_const, hIj_card, nsmul_eq_mul]; push_cast; rfl
      calc (1 / (H : ℝ)) * ∑ n ∈ I_n, ∑ j ∈ I_j, singlePeriodInc j n
          ≤ (1 / (H : ℝ)) * ∑ _n ∈ I_n, (((J : ℝ) + 1) * signedBlockMax k) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep) (by positivity)
        _ = ((J : ℝ) + 1) * signedBlockMax k := by
            rw [Finset.sum_const, hIn_card, nsmul_eq_mul]
            have hHr : (H : ℝ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
            field_simp [hHr]
    let Φ : ℕ → ℝ := fun y => ∑ j ∈ I_j, periodTest j y
    have hΦ_nn : ∀ y, 0 ≤ Φ y := fun y => (windowComb_bounds k J y).1
    have hΦ_le : ∀ y, Φ y ≤ 3 / 2 := fun y => (windowComb_bounds k J y).2.1
    have hΦ_lb : ∀ y, y % 2 = 1 → 2 * 3 ^ (k - J) ≤ y → y < 2 * 3 ^ k → 1 / 3 ≤ Φ y :=
      fun y => (windowComb_bounds k J y).2.2
    have hsrc_eq : ∀ n ∈ I_n,
        ∑ j ∈ I_j, singlePeriodInc j n =
          ∑ m ∈ Finset.range n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
            locSource m z * rDiscProd z (n - 1 - m) * Φ (syrOdd z (n - 1 - m)) := by
      intro n hn
      have hkn : k < n := by
        have := (Finset.mem_Ico.mp hn).1; have := (crossingDepthB_spec k).2.2.1; omega
      have hterm_j : ∀ j ∈ I_j,
          singlePeriodInc j n = ∑ m ∈ Finset.range n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
            locSource m z * rDiscProd z (n - 1 - m) * periodTest j (syrOdd z (n - 1 - m)) := by
        intro j hj
        have hjn : j < n := lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 hkn
        rcases single_period_increment_source_decomp j n with ⟨hd, _, hext⟩
        rw [hd, hext hjn, zero_add]
      rw [Finset.sum_congr rfl hterm_j, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    have hMn_all : ∀ n ∈ I_n, M ≤ n := fun n hn => by have := (Finset.mem_Ico.mp hn).1; omega
    have htail_err : ∀ n ∈ I_n,
        -(3 / 2 : ℝ) * ε ≤ ∑ m ∈ Finset.Ico M n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
          locSource m z * rDiscProd z (n - 1 - m) * Φ (syrOdd z (n - 1 - m)) := by
      intro n hn
      have hs : Summable (fun m : ℕ => if M ≤ m then sourceL1Norm m else 0) :=
        source_l1_summable.of_nonneg_of_le (fun m => by split_ifs <;> [exact sourceL1Norm_nonneg m; exact le_rfl])
          (fun m => by split_ifs <;> [exact le_rfl; exact sourceL1Norm_nonneg m])
      have habs : |∑ m ∈ Finset.Ico M n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
          locSource m z * rDiscProd z (n - 1 - m) * Φ (syrOdd z (n - 1 - m))| ≤ (3 / 2 : ℝ) * ε := by
        calc |∑ m ∈ Finset.Ico M n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
              locSource m z * rDiscProd z (n - 1 - m) * Φ (syrOdd z (n - 1 - m))|
            ≤ ∑ m ∈ Finset.Ico M n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
                |locSource m z * rDiscProd z (n - 1 - m) * Φ (syrOdd z (n - 1 - m))| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ m ∈ Finset.Ico M n, (3 / 2 : ℝ) * (if M ≤ m then sourceL1Norm m else 0) := by
              refine Finset.sum_le_sum fun m hm => ?_
              simp only [(Finset.mem_Ico.mp hm).1, ↓reduceIte]; unfold sourceL1Norm; rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun z _ => ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (rDiscProd_nonneg_39a z _), abs_of_nonneg (hΦ_nn _)]
              calc |locSource m z| * rDiscProd z (n - 1 - m) * Φ (syrOdd z (n - 1 - m))
                  ≤ |locSource m z| * 1 * (3 / 2 : ℝ) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left (rDiscProd_le_one_39a z _) (abs_nonneg _))
                      (hΦ_le _) (hΦ_nn _) (by positivity)
                _ = (3 / 2 : ℝ) * |locSource m z| := by ring
          _ = (3 / 2 : ℝ) * ∑ m ∈ Finset.Ico M n, (if M ≤ m then sourceL1Norm m else 0) := (Finset.mul_sum _ _ _).symm
          _ ≤ (3 / 2 : ℝ) * ∑' m : ℕ, (if M ≤ m then sourceL1Norm m else 0) :=
              mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun m _ => by split_ifs <;> [exact sourceL1Norm_nonneg m; exact le_rfl]) (by norm_num)
          _ ≤ (3 / 2 : ℝ) * ε := mul_le_mul_of_nonneg_left hM.le (by norm_num)
      linarith [(abs_le.mp habs).1]
    have hrdisc_err : ∀ n ∈ I_n,
        |∑ m ∈ Finset.range M, ∑ z ∈ Finset.range (3 ^ (m + 1)),
          locSource m z * (rDiscProd z (n - 1 - m) - rDiscInf z) * Φ (syrOdd z (n - 1 - m))| ≤ (3 / 4 : ℝ) * ε := by
      intro n hn
      have hn_lo := (Finset.mem_Ico.mp hn).1
      calc |∑ m ∈ Finset.range M, ∑ z ∈ Finset.range (3 ^ (m + 1)),
            locSource m z * (rDiscProd z (n - 1 - m) - rDiscInf z) * Φ (syrOdd z (n - 1 - m))|
          ≤ ∑ m ∈ Finset.range M, ∑ z ∈ Finset.range (3 ^ (m + 1)),
              |locSource m z| * |rDiscProd z (n - 1 - m) - rDiscInf z| * Φ (syrOdd z (n - 1 - m)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
            rw [abs_mul, abs_mul, abs_of_nonneg (hΦ_nn _)]
        _ ≤ ∑ m ∈ Finset.range M, sourceL1Norm m * ((3 / 2 : ℝ) * (ε / (2 * (A_M + 1)))) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmM : m < M := Finset.mem_range.mp hm
            unfold sourceL1Norm; rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun z hz => ?_
            by_cases hzo : z % 2 = 1
            · have hzM : z < 3 ^ M := lt_of_lt_of_le (Finset.mem_range.mp hz) (Nat.pow_le_pow_right (by decide) (by omega))
              have hK_le : KOf z (Finset.mem_range.mpr hzM) ≤ n - 1 - m := by
                have hleK : KOf z (Finset.mem_range.mpr hzM) ≤ K₀ :=
                  Finset.le_sup (f := fun w : {x // x ∈ Finset.range (3 ^ M)} => KOf w.1 w.2)
                    (Finset.mem_attach _ ⟨z, Finset.mem_range.mpr hzM⟩)
                omega
              have hcl := hKOf z (Finset.mem_range.mpr hzM) (n - 1 - m) hK_le hzo
              calc |locSource m z| * |rDiscProd z (n - 1 - m) - rDiscInf z| * Φ (syrOdd z (n - 1 - m))
                  ≤ |locSource m z| * (ε / (2 * (A_M + 1))) * (3 / 2 : ℝ) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hcl.le (abs_nonneg _))
                      (hΦ_le _) (hΦ_nn _) (by positivity)
                _ = |locSource m z| * ((3 / 2 : ℝ) * (ε / (2 * (A_M + 1)))) := by ring
            · rw [locSource_eq_zero_of_even_39a hzo, abs_zero, zero_mul, zero_mul, zero_mul]
        _ = A_M * ((3 / 2 : ℝ) * (ε / (2 * (A_M + 1)))) := (Finset.sum_mul _ _ _).symm
        _ ≤ (3 / 4 : ℝ) * ε := by
            have hfrac : A_M / (A_M + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
            calc A_M * ((3 / 2 : ℝ) * (ε / (2 * (A_M + 1))))
                = (3 / 4 : ℝ) * ε * (A_M / (A_M + 1)) := by
                  field_simp [show A_M + 1 ≠ 0 by linarith]; ring
              _ ≤ (3 / 4 : ℝ) * ε * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
              _ = (3 / 4 : ℝ) * ε := mul_one _
    have hshift_err :
        |(1 / (H : ℝ)) * ∑ n ∈ I_n, ∑ m ∈ Finset.range M, ∑ z ∈ Finset.range (3 ^ (m + 1)),
          (if z % 2 = 1 ∧ IsDivergentOrbit z then
            locSource m z * rDiscInf z * (Φ (syrOdd z (n - 1 - m)) - Φ (syrOdd (rep (divCompOf z)) n))
           else 0)| ≤ ε := by
      have hswap : (1 / (H : ℝ)) * ∑ n ∈ I_n, ∑ m ∈ Finset.range M, ∑ z ∈ Finset.range (3 ^ (m + 1)),
          (if z % 2 = 1 ∧ IsDivergentOrbit z then
            locSource m z * rDiscInf z * (Φ (syrOdd z (n - 1 - m)) - Φ (syrOdd (rep (divCompOf z)) n))
           else 0) =
          ∑ m ∈ Finset.range M, ∑ z ∈ Finset.range (3 ^ (m + 1)),
            if z % 2 = 1 ∧ IsDivergentOrbit z then
              locSource m z * rDiscInf z *
                ((1 / (H : ℝ)) * ∑ n ∈ I_n, (Φ (syrOdd z (n - 1 - m)) - Φ (syrOdd (rep (divCompOf z)) n)))
            else 0 := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : z % 2 = 1 ∧ IsDivergentOrbit z
        · simp only [hz, and_self, ↓reduceIte, ← Finset.mul_sum]; ring
        · simp [hz]
      rw [hswap]
      have hshift_mz : ∀ m ∈ Finset.range M, ∀ z ∈ Finset.range (3 ^ (m + 1)),
          z % 2 = 1 ∧ IsDivergentOrbit z →
          |∑ n ∈ I_n, (Φ (syrOdd z (n - 1 - m)) - Φ (syrOdd (rep (divCompOf z)) n))| ≤
            (3 / 2 : ℝ) * (2 * (L_max : ℝ)) := by
        intro m hm z hz hzd
        have hmM : m < M := Finset.mem_range.mp hm
        have hzM : z < 3 ^ M := lt_of_lt_of_le (Finset.mem_range.mp hz) (Nat.pow_le_pow_right (by decide) (by omega))
        have hab := habOf z hzd
        have hL_ge : aOf z + bOf z + M + 1 ≤ L_max :=
          (Finset.le_sup (f := fun w => aOf w + bOf w + M + 1) (Finset.mem_range.mpr hzM)).trans (Nat.le_succ _)
        let f : ℕ → ℝ := fun t => Φ (syrOdd (rep (divCompOf z)) t)
        have heq_f : ∀ n ∈ I_n, Φ (syrOdd z (n - 1 - m)) = f (bOf z + (n - 1 - m - aOf z)) := by
          intro n hn
          have hn_lo := (Finset.mem_Ico.mp hn).1
          have hsub : n - 1 - m = aOf z + (n - 1 - m - aOf z) := by omega
          dsimp [f]; conv_lhs => rw [hsub, syrOdd_add_39a, hab, ← syrOdd_add_39a]
        rw [Finset.sum_sub_distrib, Finset.sum_congr rfl heq_f]
        set B0 := T_k k - H
        set A0 := bOf z + (B0 - 1 - m - aOf z)
        have hshift_eq : ∑ n ∈ I_n, f (bOf z + (n - 1 - m - aOf z)) =
            ∑ t ∈ Finset.Ico A0 (A0 + H), f t := by
          refine Finset.sum_nbij (fun n => bOf z + (n - 1 - m - aOf z))
            (fun n hn => Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hn).1; omega,
              by have := (Finset.mem_Ico.mp hn).2; omega⟩)
            (fun a ha b hb h => by
              have ha1 := (Finset.mem_Ico.mp ha).1; have hb1 := (Finset.mem_Ico.mp hb).1
              dsimp at h; omega)
            (fun t ht => ⟨B0 + (t - A0), Finset.mem_coe.mpr (Finset.mem_Ico.mpr
              ⟨by omega, by have := (Finset.mem_Ico.mp ht).2; omega⟩), by
                have ht1 := (Finset.mem_Ico.mp ht).1
                show bOf z + (B0 + (t - A0) - 1 - m - aOf z) = t; omega⟩)
            (fun _ _ => rfl)
        have hB_eq : I_n = Finset.Ico B0 (B0 + H) := by dsimp [I_n, B0]; congr 1; omega
        rw [hshift_eq, hB_eq]
        exact interval_shift_diff_le_39a (fun _ => hΦ_nn _) (fun _ => hΦ_le _) (by omega) (by omega)
      calc |∑ m ∈ Finset.range M, ∑ z ∈ Finset.range (3 ^ (m + 1)),
            if z % 2 = 1 ∧ IsDivergentOrbit z then
              locSource m z * rDiscInf z *
                ((1 / (H : ℝ)) * ∑ n ∈ I_n, (Φ (syrOdd z (n - 1 - m)) - Φ (syrOdd (rep (divCompOf z)) n)))
            else 0|
          ≤ ∑ m ∈ Finset.range M, ∑ z ∈ Finset.range (3 ^ (m + 1)),
              |locSource m z| * (((3 / 2 : ℝ) * (2 * (L_max : ℝ))) / (H : ℝ)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => ?_)
            split_ifs with hzd
            · rw [abs_mul, abs_mul, abs_of_nonneg (rDiscInf_nonneg z), abs_mul,
                abs_of_nonneg (show (0 : ℝ) ≤ 1 / (H : ℝ) by positivity)]
              calc |locSource m z| * rDiscInf z * ((1 / (H : ℝ)) * |∑ n ∈ I_n, (Φ (syrOdd z (n - 1 - m)) - Φ (syrOdd (rep (divCompOf z)) n))|)
                  ≤ |locSource m z| * 1 * ((1 / (H : ℝ)) * ((3 / 2 : ℝ) * (2 * (L_max : ℝ)))) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left (rDiscInf_le_one z) (abs_nonneg _))
                      (mul_le_mul_of_nonneg_left (hshift_mz m hm z hz hzd) (by positivity))
                      (by positivity) (by positivity)
                _ = |locSource m z| * (((3 / 2 : ℝ) * (2 * (L_max : ℝ))) / (H : ℝ)) := by ring
            · rw [abs_zero]; positivity
        _ = (3 / 2 : ℝ) * (2 * (L_max : ℝ)) * A_M / (H : ℝ) := by
            simp_rw [← Finset.sum_mul]; dsimp [A_M, sourceL1Norm]; ring
        _ ≤ ε := hH_err.le
    let F_BM : DivComp → ℝ := fun B =>
      ∑ m ∈ Finset.range M, ∑ z ∈ Finset.range (3 ^ (m + 1)),
        if inDivComp B z then locSource m z * rDiscInf z else 0
    let avgΦ : DivComp → ℝ := fun B =>
      (1 / (H : ℝ)) * ∑ n ∈ I_n, Φ (syrOdd (rep B) n)
    have havgΦ_nn : ∀ B, 0 ≤ avgΦ B := fun B =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hΦ_nn _)
    have havgΦ_le : ∀ B, avgΦ B ≤ 3 / 2 := fun B => by
      dsimp [avgΦ]
      calc (1 / (H : ℝ)) * ∑ n ∈ I_n, Φ (syrOdd (rep B) n)
          ≤ (1 / (H : ℝ)) * ∑ _n ∈ I_n, (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => hΦ_le _) (by positivity)
        _ = 3 / 2 := by rw [Finset.sum_const, hIn_card, nsmul_eq_mul]; field_simp [show (H : ℝ) ≠ 0 by exact_mod_cast (show H ≠ 0 by omega)]
    have havgΦ_D : 1 / 3 ≤ avgΦ D := by
      have hstep_D : ∀ n ∈ I_n, 1 / 3 ≤ Φ (syrOdd (rep D) n) := by
        intro n hn
        have hn_lo : T_k k - H ≤ n := (Finset.mem_Ico.mp hn).1
        have hn_hi : n < T_k k := (Finset.mem_Ico.mp hn).2
        have hlt_top : syrOdd r n < 2 * 3 ^ k := hTk_min k n hn_hi
        have hge_bot : 2 * 3 ^ (k - J) ≤ syrOdd r n := by
          have hgrow := syrOdd_add_one_le_39a (syrOdd_odd_39a hr_odd n) (T_k k - n)
          rw [← syrOdd_add_39a, Nat.add_sub_cancel' hn_hi.le] at hgrow
          have hpow_le : (3 / 2 : ℝ) ^ (T_k k - n) ≤ (3 / 2 : ℝ) ^ H :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have htop_ge : 2 * (3 : ℝ) ^ k ≤ (syrOdd r (T_k k) : ℝ) := by exact_mod_cast hTk_ge k
          have hkey : (3 / 2 : ℝ) ^ H * (2 * (3 : ℝ) ^ (k - J) + 1) ≤ 2 * (3 : ℝ) ^ k + 1 := by
            have h3eq : (3 : ℝ) ^ k = (3 : ℝ) ^ (k - J) * (3 : ℝ) ^ J := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            have h3J : (3 : ℝ) ^ J = 3 * (3 : ℝ) ^ H := by dsimp [J]; rw [pow_succ']
            have h2H : (1 : ℝ) ≤ (2 : ℝ) ^ H := one_le_pow₀ (by norm_num)
            have hterm1 : (3 / 2 : ℝ) ^ H * (2 * (3 : ℝ) ^ (k - J)) ≤ (2 / 3 : ℝ) * (3 : ℝ) ^ k := by
              rw [h3eq, h3J, div_pow]
              rw [show (3 : ℝ) ^ H / (2 : ℝ) ^ H * (2 * (3 : ℝ) ^ (k - J)) =
                  ((2 / 3 : ℝ) * ((3 : ℝ) ^ (k - J) * (3 * (3 : ℝ) ^ H))) / (2 : ℝ) ^ H by ring]
              exact div_le_self (by positivity) h2H
            have hterm2 : (3 / 2 : ℝ) ^ H ≤ (3 : ℝ) ^ k := by
              calc (3 / 2 : ℝ) ^ H ≤ (3 : ℝ) ^ H := pow_le_pow_left₀ (by norm_num) (by norm_num) H
                _ ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
            rw [mul_add, mul_one]; linarith [show (0 : ℝ) ≤ (3 : ℝ) ^ k by positivity]
          have hreal : 2 * (3 : ℝ) ^ (k - J) ≤ (syrOdd r n : ℝ) := by
            have h1 : 2 * (3 : ℝ) ^ k + 1 ≤ (3 / 2 : ℝ) ^ H * ((syrOdd r n : ℝ) + 1) := by
              have hnn' : (0 : ℝ) ≤ (syrOdd r n : ℝ) + 1 := by positivity
              calc 2 * (3 : ℝ) ^ k + 1 ≤ (syrOdd r (T_k k) : ℝ) + 1 := by linarith
                _ ≤ (3 / 2 : ℝ) ^ (T_k k - n) * ((syrOdd r n : ℝ) + 1) := hgrow
                _ ≤ (3 / 2 : ℝ) ^ H * ((syrOdd r n : ℝ) + 1) := mul_le_mul_of_nonneg_right hpow_le hnn'
            nlinarith [show (0 : ℝ) < (3 / 2 : ℝ) ^ H by positivity]
          exact_mod_cast hreal
        exact hΦ_lb (syrOdd r n) (syrOdd_odd_39a hr_odd n) hge_bot hlt_top
      dsimp [avgΦ]
      calc (1 / 3 : ℝ) = (1 / (H : ℝ)) * ∑ _n ∈ I_n, (1 / 3 : ℝ) := by
            rw [Finset.sum_const, hIn_card, nsmul_eq_mul]; field_simp [show (H : ℝ) ≠ 0 by exact_mod_cast (show H ≠ 0 by omega)]
        _ ≤ (1 / (H : ℝ)) * ∑ n ∈ I_n, Φ (syrOdd (rep D) n) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep_D) (by positivity)
    have hF_diff : ∑ B ∈ C_M, |F_BM B - divFlux B| ≤ ε := by
      have hterm_B : ∀ B ∈ C_M, |F_BM B - divFlux B| ≤
          ∑' m : ℕ, if M ≤ m then ∑ z ∈ Finset.range (3 ^ (m + 1)), if inDivComp B z then |locSource m z| else 0 else 0 := by
        intro B _
        have hsB : Summable (fun m : ℕ => ∑ z ∈ Finset.range (3 ^ (m + 1)),
            if inDivComp B z then locSource m z * rDiscInf z else 0) := by
          refine Summable.of_norm (source_l1_summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_)
          rw [Real.norm_eq_abs]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
          split_ifs
          · rw [abs_mul, abs_of_nonneg (rDiscInf_nonneg z)]
            exact mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one z)
          · rw [abs_zero]; exact abs_nonneg _
        have hsub : F_BM B - divFlux B =
            - ∑' s : ℕ, ∑ z ∈ Finset.range (3 ^ (s + M + 1)),
                if inDivComp B z then locSource (s + M) z * rDiscInf z else 0 := by
          unfold divFlux; dsimp [F_BM]
          linarith [hsB.sum_add_tsum_nat_add M]
        rw [hsub, abs_neg]
        have hmaj : Summable (fun s : ℕ => ∑ z ∈ Finset.range (3 ^ (s + M + 1)),
            if inDivComp B z then |locSource (s + M) z| else 0) := by
          refine ((summable_nat_add_iff M).mpr source_l1_summable).of_nonneg_of_le
            (fun _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact abs_nonneg _; exact le_rfl]) fun s =>
            Finset.sum_le_sum fun z _ => by split_ifs <;> [exact le_rfl; exact abs_nonneg _]
        have h1 : |∑' s : ℕ, ∑ z ∈ Finset.range (3 ^ (s + M + 1)),
            if inDivComp B z then locSource (s + M) z * rDiscInf z else 0| ≤
            ∑' s : ℕ, ∑ z ∈ Finset.range (3 ^ (s + M + 1)),
              if inDivComp B z then |locSource (s + M) z| else 0 := by
          have hnorm := norm_tsum_le_tsum_norm ((summable_nat_add_iff M).mpr hsB).norm
          rw [Real.norm_eq_abs] at hnorm
          refine hnorm.trans (((summable_nat_add_iff M).mpr hsB).norm.tsum_le_tsum (fun s => ?_) hmaj)
          rw [Real.norm_eq_abs]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
          split_ifs
          · rw [abs_mul, abs_of_nonneg (rDiscInf_nonneg z)]
            exact mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one z)
          · rw [abs_zero]
        refine h1.trans_eq ?_
        have hs_ite : Summable (fun m : ℕ => if M ≤ m then ∑ z ∈ Finset.range (3 ^ (m + 1)),
            if inDivComp B z then |locSource m z| else 0 else 0) :=
          source_l1_summable.of_nonneg_of_le
            (fun m => by
              split_ifs
              · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact abs_nonneg _; exact le_rfl]
              · exact le_rfl)
            (fun m => by
              split_ifs
              · exact Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact le_rfl; exact abs_nonneg _]
              · exact sourceL1Norm_nonneg m)
        have h0 : ∑ m ∈ Finset.range M, (if M ≤ m then ∑ z ∈ Finset.range (3 ^ (m + 1)),
            if inDivComp B z then |locSource m z| else 0 else 0) = 0 :=
          Finset.sum_eq_zero fun m hm => by simp [show ¬ M ≤ m by have := Finset.mem_range.mp hm; omega]
        rw [← hs_ite.sum_add_tsum_nat_add M, h0, zero_add]
        exact tsum_congr fun s => by simp
      have hs_B : ∀ B ∈ C_M, Summable (fun m : ℕ => if M ≤ m then ∑ z ∈ Finset.range (3 ^ (m + 1)),
          if inDivComp B z then |locSource m z| else 0 else 0) := fun B _ =>
        source_l1_summable.of_nonneg_of_le
          (fun m => by
            split_ifs
            · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact abs_nonneg _; exact le_rfl]
            · exact le_rfl)
          (fun m => by
            split_ifs
            · exact Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact le_rfl; exact abs_nonneg _]
            · exact sourceL1Norm_nonneg m)
      have hs_tot : Summable (fun m : ℕ => if M ≤ m then sourceL1Norm m else 0) :=
        source_l1_summable.of_nonneg_of_le (fun m => by split_ifs <;> [exact sourceL1Norm_nonneg m; exact le_rfl])
          (fun m => by split_ifs <;> [exact le_rfl; exact sourceL1Norm_nonneg m])
      calc ∑ B ∈ C_M, |F_BM B - divFlux B|
          ≤ ∑ B ∈ C_M, ∑' m : ℕ, if M ≤ m then ∑ z ∈ Finset.range (3 ^ (m + 1)),
              if inDivComp B z then |locSource m z| else 0 else 0 := Finset.sum_le_sum hterm_B
        _ = ∑' m : ℕ, ∑ B ∈ C_M, if M ≤ m then ∑ z ∈ Finset.range (3 ^ (m + 1)),
              if inDivComp B z then |locSource m z| else 0 else 0 := (Summable.tsum_finsetSum hs_B).symm
        _ ≤ ∑' m : ℕ, if M ≤ m then sourceL1Norm m else 0 := by
            refine (summable_sum hs_B).tsum_le_tsum (fun m => ?_) hs_tot
            split_ifs with hm
            · rw [Finset.sum_comm]; unfold sourceL1Norm
              refine Finset.sum_le_sum fun z _ => ?_
              by_cases hex : ∃ B ∈ C_M, inDivComp B z
              · rcases hex with ⟨B₀, hB₀, hB₀z⟩
                rw [Finset.sum_eq_single B₀]
                · simp [hB₀z]
                · intro B _ hne; simp [show ¬ inDivComp B z from fun h => hne (inDivComp_unique h hB₀z)]
                · intro hnot; exact False.elim (hnot hB₀)
              · rw [Finset.sum_eq_zero fun B hB => by simp [show ¬ inDivComp B z from fun h => hex ⟨B, hB, h⟩]]
                exact abs_nonneg _
            · simp
        _ ≤ ε := hM.le
    have hmain_lb : F_D / 3 - (3 / 2 : ℝ) * ε ≤ ∑ B ∈ C_M, F_BM B * avgΦ B := by
      have hpos_part : F_D / 3 ≤ ∑ B ∈ C_M, divFlux B * avgΦ B := by
        calc F_D / 3 ≤ divFlux D * avgΦ D := by dsimp [F_D]; linarith [mul_le_mul_of_nonneg_left havgΦ_D (divFlux_pos D).le]
          _ ≤ ∑ B ∈ C_M, divFlux B * avgΦ B :=
            Finset.single_le_sum (fun B _ => mul_nonneg (divFlux_pos B).le (havgΦ_nn B)) hD_mem
      have hdiff_part : |∑ B ∈ C_M, (F_BM B - divFlux B) * avgΦ B| ≤ (3 / 2 : ℝ) * ε := by
        calc |∑ B ∈ C_M, (F_BM B - divFlux B) * avgΦ B|
            ≤ ∑ B ∈ C_M, |F_BM B - divFlux B| * avgΦ B := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B _ => ?_)
              rw [abs_mul, abs_of_nonneg (havgΦ_nn B)]
          _ ≤ ∑ B ∈ C_M, |F_BM B - divFlux B| * (3 / 2 : ℝ) :=
              Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (havgΦ_le B) (abs_nonneg _)
          _ = (3 / 2 : ℝ) * ∑ B ∈ C_M, |F_BM B - divFlux B| := by rw [← Finset.sum_mul]; ring
          _ ≤ (3 / 2 : ℝ) * ε := mul_le_mul_of_nonneg_left hF_diff (by norm_num)
      have hsub : ∑ B ∈ C_M, F_BM B * avgΦ B - ∑ B ∈ C_M, divFlux B * avgΦ B =
          ∑ B ∈ C_M, (F_BM B - divFlux B) * avgΦ B := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun B _ => by ring
      linarith [(abs_le.mp hdiff_part).1]
    have haligned_eq :
        (1 / (H : ℝ)) * ∑ n ∈ I_n, ∑ m ∈ Finset.range M, ∑ z ∈ Finset.range (3 ^ (m + 1)),
          (if z % 2 = 1 ∧ IsDivergentOrbit z then
            locSource m z * rDiscInf z * Φ (syrOdd (rep (divCompOf z)) n)
           else 0) =
        ∑ B ∈ C_M, F_BM B * avgΦ B := by
      have hterm_n : ∀ n ∈ I_n,
          ∑ m ∈ Finset.range M, ∑ z ∈ Finset.range (3 ^ (m + 1)),
            (if z % 2 = 1 ∧ IsDivergentOrbit z then
              locSource m z * rDiscInf z * Φ (syrOdd (rep (divCompOf z)) n)
             else 0) =
          ∑ B ∈ C_M, F_BM B * Φ (syrOdd (rep B) n) := by
        intro n _
        dsimp [F_BM]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hzM : z < 3 ^ M := lt_of_lt_of_le (Finset.mem_range.mp hz)
          (Nat.pow_le_pow_right (by decide) (by have := Finset.mem_range.mp hm; omega))
        by_cases hzd : z % 2 = 1 ∧ IsDivergentOrbit z
        · simp only [hzd, and_self, ↓reduceIte]
          have hmemC : divCompOf z ∈ C_M :=
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hzM))
          have hin_z : inDivComp (divCompOf z) z := ⟨hzd, by simp [divCompOf, hzd]⟩
          symm
          rw [Finset.sum_eq_single (divCompOf z)]
          · simp [hin_z]
          · intro B _ hne; simp [show ¬ inDivComp B z from fun h => hne (inDivComp_unique h hin_z)]
          · intro hnot; exact False.elim (hnot hmemC)
        · simp only [hzd, ↓reduceIte]
          symm
          exact Finset.sum_eq_zero fun B _ => by simp [show ¬ inDivComp B z from fun h => hzd h.1]
      rw [Finset.sum_congr rfl hterm_n, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      dsimp [avgΦ]; rw [← Finset.mul_sum]; ring
    have hdecomp_tot :
        (1 / (H : ℝ)) * ∑ n ∈ I_n, ∑ j ∈ I_j, singlePeriodInc j n =
          (∑ B ∈ C_M, F_BM B * avgΦ B) +
          ((1 / (H : ℝ)) * ∑ n ∈ I_n, ∑ m ∈ Finset.range M, ∑ z ∈ Finset.range (3 ^ (m + 1)),
            (if z % 2 = 1 ∧ IsDivergentOrbit z then
              locSource m z * rDiscInf z * (Φ (syrOdd z (n - 1 - m)) - Φ (syrOdd (rep (divCompOf z)) n))
             else 0)) +
          ((1 / (H : ℝ)) * ∑ n ∈ I_n, ∑ m ∈ Finset.range M, ∑ z ∈ Finset.range (3 ^ (m + 1)),
            locSource m z * (rDiscProd z (n - 1 - m) - rDiscInf z) * Φ (syrOdd z (n - 1 - m))) +
          ((1 / (H : ℝ)) * ∑ n ∈ I_n, ∑ m ∈ Finset.Ico M n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
            locSource m z * rDiscProd z (n - 1 - m) * Φ (syrOdd z (n - 1 - m))) := by
      rw [← haligned_eq, Finset.sum_congr rfl hsrc_eq]
      rw [← mul_add, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun n hn => ?_
      rw [← Finset.sum_range_add_sum_Ico _ (hMn_all n hn)]
      congr 1
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hzo : z % 2 = 1
      · by_cases hdiv : IsDivergentOrbit z
        · simp only [hzo, hdiv, and_self, ↓reduceIte]; ring
        · simp only [hzo, hdiv, and_false, ↓reduceIte, rDiscInf_eq_zero_of_not_divergent hzo hdiv]; ring
      · simp only [hzo, false_and, ↓reduceIte, locSource_eq_zero_of_even_39a hzo]; ring
    have h3_lb : -(3 / 4 : ℝ) * ε ≤
        (1 / (H : ℝ)) * ∑ n ∈ I_n, ∑ m ∈ Finset.range M, ∑ z ∈ Finset.range (3 ^ (m + 1)),
          locSource m z * (rDiscProd z (n - 1 - m) - rDiscInf z) * Φ (syrOdd z (n - 1 - m)) := by
      calc -(3 / 4 : ℝ) * ε = (1 / (H : ℝ)) * ∑ _n ∈ I_n, (-(3 / 4 : ℝ) * ε) := by
            rw [Finset.sum_const, hIn_card, nsmul_eq_mul]; field_simp [show (H : ℝ) ≠ 0 by exact_mod_cast (show H ≠ 0 by omega)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => by linarith [(abs_le.mp (hrdisc_err n hn)).1]) (by positivity)
    have h4_lb : -(3 / 2 : ℝ) * ε ≤
        (1 / (H : ℝ)) * ∑ n ∈ I_n, ∑ m ∈ Finset.Ico M n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
          locSource m z * rDiscProd z (n - 1 - m) * Φ (syrOdd z (n - 1 - m)) := by
      calc -(3 / 2 : ℝ) * ε = (1 / (H : ℝ)) * ∑ _n ∈ I_n, (-(3 / 2 : ℝ) * ε) := by
            rw [Finset.sum_const, hIn_card, nsmul_eq_mul]; field_simp [show (H : ℝ) ≠ 0 by exact_mod_cast (show H ≠ 0 by omega)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => htail_err n hn) (by positivity)
    have h2_lb : -ε ≤
        (1 / (H : ℝ)) * ∑ n ∈ I_n, ∑ m ∈ Finset.range M, ∑ z ∈ Finset.range (3 ^ (m + 1)),
          (if z % 2 = 1 ∧ IsDivergentOrbit z then
            locSource m z * rDiscInf z * (Φ (syrOdd z (n - 1 - m)) - Φ (syrOdd (rep (divCompOf z)) n))
           else 0) := by linarith [(abs_le.mp hshift_err).1]
    have htot_lb : F_D / 12 ≤ ((J : ℝ) + 1) * signedBlockMax k := by
      have h1 : F_D / 3 - (19 / 4 : ℝ) * ε ≤ ((J : ℝ) + 1) * signedBlockMax k := by
        linarith [hdecomp_tot, hmain_lb, h2_lb, h3_lb, h4_lb, havg_ub]
      dsimp [ε] at h1; linarith
    dsimp [c_D]; rw [div_le_iff₀ (by positivity)]; linarith
  have hsw_ub : ∀ j : ℕ, signedWindowMax j ≤ ∑' m : ℕ, sourceL1Norm m := fun j => by
    have htot_nn : 0 ≤ ∑' m : ℕ, sourceL1Norm m := tsum_nonneg sourceL1Norm_nonneg
    unfold signedWindowMax
    split_ifs with hne
    · refine max_le htot_nn ((Finset.sup'_le_iff hne _).mpr fun n hn => ?_)
      have hjn : j < n := lt_of_le_of_lt (crossingDepthB_spec j).2.2.1 (Finset.mem_Ioc.mp hn).1
      rcases single_period_increment_source_decomp j n with ⟨hd, _, hext⟩
      rw [hd, hext hjn, zero_add]
      have hterm : ∀ m ∈ Finset.range n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
          locSource m z * rDiscProd z (n - 1 - m) * periodTest j (syrOdd z (n - 1 - m)) ≤ sourceL1Norm m := by
        intro m _; unfold sourceL1Norm
        refine Finset.sum_le_sum fun z _ => ?_
        calc locSource m z * rDiscProd z (n - 1 - m) * periodTest j (syrOdd z (n - 1 - m))
            ≤ |locSource m z * rDiscProd z (n - 1 - m) * periodTest j (syrOdd z (n - 1 - m))| := le_abs_self _
          _ = |locSource m z| * rDiscProd z (n - 1 - m) * periodTest j (syrOdd z (n - 1 - m)) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (rDiscProd_nonneg_39a z _), abs_of_nonneg (periodTest_nonneg j _)]
          _ ≤ |locSource m z| * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (rDiscProd_le_one_39a z _) (abs_nonneg _))
                (periodTest_le_one j _) (periodTest_nonneg j _) (by positivity)
          _ = |locSource m z| := by ring
      exact (Finset.sum_le_sum hterm).trans (source_l1_summable.sum_le_tsum _ fun m _ => sourceL1Norm_nonneg m)
    · exact htot_nn
  have hcb : Filter.IsCoboundedUnder (· ≥ ·) atTop signedBlockMax :=
    Filter.isCoboundedUnder_ge_of_le atTop fun k =>
      (Finset.sup'_le_iff (Finset.nonempty_Icc.mpr (Nat.sub_le k _)) _).mpr fun j _ => hsw_ub j
  have hlim_ge : c_D ≤ liminf signedBlockMax atTop := Filter.le_liminf_of_le hcb hblk_ge
  linarith

/-- **Pillar 2.3 — Exact Finite-Depth Signed Restriction Equivalence
(`finite_depth_signed_restriction_iff_all_orbits_bounded`):**
Directly on frozen `Collatz.iter`, testing ONE signed primitive increment at a time over
`B_k < n ≤ 3^k` characterizes No-Divergence in an exact 3-way equivalence:
`(∀ n > 0, BddAbove (Set.range (fun t => Collatz.iter t n))) ↔ Tendsto signedWindowMax atTop (nhds 0) ↔ liminf_{k → ∞} sup_{j ∈ [k - ⌊√k⌋, k]} signedWindowMax j = 0`. -/
theorem finite_depth_signed_restriction_iff_all_orbits_bounded :
    ((∀ n : ℕ, 0 < n → BddAbove (Set.range (fun t : ℕ => Collatz.iter t n))) ↔
      Tendsto signedWindowMax atTop (nhds 0)) ∧
    (Tendsto signedWindowMax atTop (nhds 0) ↔
      liminf (fun k : ℕ =>
        (Finset.Icc (k - Nat.sqrt k) k).sup' (Finset.nonempty_Icc.mpr (Nat.sub_le k _)) signedWindowMax)
        atTop = 0) :=
  ⟨⟨signedWindowMax_tendsto_zero_of_all_bounded,
    fun h2 => all_bounded_of_liminf_signedBlockMax_eq_zero (liminf_signedBlockMax_eq_zero_of_tendsto_zero h2)⟩,
   ⟨liminf_signedBlockMax_eq_zero_of_tendsto_zero,
    fun h3 => signedWindowMax_tendsto_zero_of_all_bounded (all_bounded_of_liminf_signedBlockMax_eq_zero h3)⟩⟩

end Pillar2EarlyTailAndSignedRestriction

/-! ## Section 5: Pillar 3 — Demodulated Dyadic Mellin Atomic Transform & Wiener High-Frequency Criterion -/

section Pillar3DyadicMellinAtomicTransform

/-- Dyadic resonance frequency `τ_ℓ = 2πℓ / log 2`. -/
noncomputable def dyadicFreq (ℓ : ℤ) : ℝ :=
  2 * Real.pi * (ℓ : ℝ) / Real.log 2

/-- Unit-circle complex phase `e^{i θ} = Complex.exp (I * θ)`. -/
noncomputable def cPhase (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ))

private theorem cPhase_zero : cPhase 0 = 1 := by unfold cPhase; simp

private theorem cPhase_add (a b : ℝ) : cPhase (a + b) = cPhase a * cPhase b := by
  unfold cPhase; push_cast; rw [← Complex.exp_add]; congr 1; ring

private theorem cPhase_norm (θ : ℝ) : ‖cPhase θ‖ = 1 := by
  unfold cPhase; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ

private theorem cPhase_conj (θ : ℝ) : starRingEnd ℂ (cPhase θ) = cPhase (-θ) := by
  unfold cPhase; rw [← Complex.exp_conj]; simp

private theorem cPhase_two_pi_int (m : ℤ) : cPhase (2 * Real.pi * (m : ℝ)) = 1 := by
  unfold cPhase
  have h : Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) = (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]; exact Complex.exp_int_mul_two_pi_mul_I m

private theorem cPhase_two_pi_mul_int_mul (ℓ : ℤ) (α : ℝ) :
    cPhase (2 * Real.pi * (ℓ : ℝ) * α) = cPhase (2 * Real.pi * (ℓ : ℝ) * Int.fract α) := by
  have hα : α = Int.fract α + (⌊α⌋ : ℝ) := by linarith [Int.self_sub_fract α]
  conv_lhs => rw [hα]
  rw [mul_add, cPhase_add]
  have hint : 2 * Real.pi * (ℓ : ℝ) * (⌊α⌋ : ℝ) = 2 * Real.pi * ((ℓ * ⌊α⌋ : ℤ) : ℝ) := by
    push_cast; ring
  rw [hint, cPhase_two_pi_int, mul_one]

private theorem continuous_cPhase : Continuous cPhase :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-- Demodulated dyadic Mellin reciprocal transform at depth `n` and integer frequency `ℓ`:
`3^{-i n τ_ℓ} ∑_{y < 2·3^n odd} ((ρ_{n+1}(y) - ρ_n(y)) / y) y^{i τ_ℓ}`. -/
noncomputable def dyadicMellin (n : ℕ) (ℓ : ℤ) : ℂ :=
  cPhase (-(n : ℝ) * dyadicFreq ℓ * Real.log 3) *
    ∑ y ∈ oddBelow (2 * 3 ^ n),
      (((syrDensity (n + 1) y - syrDensity n y) / (y : ℝ) : ℝ) : ℂ) *
        cPhase (dyadicFreq ℓ * Real.log (y : ℝ))

/-- Raw log-dyadic atomic phase `log₂ Q(z) - (m + 1) log₂ 3` of a divergent source `(m, z)`. -/
noncomputable def atomicPhase (m z : ℕ) : ℝ :=
  (Real.log (bernsteinHeight z) - ((m + 1 : ℕ) : ℝ) * Real.log 3) / Real.log 2

/-- Fractional atomic phase `log₂ Q(z) - (m + 1) log₂ 3 mod 1 ∈ [0, 1)`. -/
noncomputable def atomicPhaseMod1 (m z : ℕ) : ℝ :=
  Int.fract (atomicPhase m z)

/-- Limiting atomic Fourier coefficient `μ̂(ℓ)` of the finite atomic signed measure
`μ = ∑_{m, z div} g_m(z) R_∞(z) δ_{log₂ Q(z) - (m + 1) log₂ 3 mod 1}`. -/
noncomputable def atomicFourierCoeff (ℓ : ℤ) : ℂ :=
  ∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
    if z % 2 = 1 ∧ IsDivergentOrbit z then
      ((locSource m z * rDiscInf z : ℝ) : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z)
    else 0

/-- Total signed atomic mass `μ({α})` at phase `α ∈ ℝ`. -/
noncomputable def atomicMass (α : ℝ) : ℝ :=
  ∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
    if z % 2 = 1 ∧ IsDivergentOrbit z ∧ atomicPhaseMod1 m z = α then
      locSource m z * rDiscInf z
    else 0

/-- **Pillar 3.1 — Demodulated Dyadic Mellin Atomic Limit (`dyadic_mellin_tendsto_atomic_fourier`):**
For every integer frequency `ℓ : ℤ`, `dyadicMellin n ℓ → atomicFourierCoeff ℓ`, and at `ℓ = 0`
the limit equals the total escaping flux `∑'_{B : DivComp} divFlux B`. -/
theorem dyadic_mellin_tendsto_atomic_fourier :
    (∀ ℓ : ℤ, Tendsto (fun n : ℕ => dyadicMellin n ℓ) atTop (nhds (atomicFourierCoeff ℓ))) ∧
    atomicFourierCoeff 0 = ((∑' B : DivComp, divFlux B : ℝ) : ℂ) := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  -- Part 1: Convergence for every `ℓ : ℤ`
  have hconv : ∀ ℓ : ℤ, Tendsto (fun n : ℕ => dyadicMellin n ℓ) atTop (nhds (atomicFourierCoeff ℓ)) := by
    intro ℓ
    -- Rewrite `dyadicMellin n ℓ = extMellin n + ∑_{m < n} srcMellin n m`
    let extMellin : ℕ → ℂ := fun n =>
      cPhase (-(n : ℝ) * dyadicFreq ℓ * Real.log 3) *
        ∑ y ∈ oddBelow (2 * 3 ^ n), (extCut n y : ℂ) * cPhase (dyadicFreq ℓ * Real.log (y : ℝ))
    let srcMellin : ℕ → ℕ → ℂ := fun n m =>
      if m < n then
        ∑ z ∈ Finset.range (3 ^ (m + 1)),
          if z % 2 = 1 then
            ((locSource m z * rDiscProd z (n - 1 - m) : ℝ) : ℂ) *
              cPhase (dyadicFreq ℓ * (Real.log (syrOdd z (n - 1 - m) : ℝ) - (n : ℝ) * Real.log 3))
          else 0
      else 0
    have hdecomp : ∀ n : ℕ, dyadicMellin n ℓ = extMellin n + ∑' m : ℕ, srcMellin n m := by
      intro n
      have hts : (∑' m : ℕ, srcMellin n m) = ∑ m ∈ Finset.range n, srcMellin n m :=
        tsum_eq_sum fun m hm => by
          have hnot : ¬ m < n := by rwa [Finset.mem_range] at hm
          simp [srcMellin, hnot]
      rw [hts]
      unfold dyadicMellin; dsimp [extMellin]
      have hrew_y : ∀ y ∈ oddBelow (2 * 3 ^ n),
          (((syrDensity (n + 1) y - syrDensity n y) / (y : ℝ) : ℝ) : ℂ) = (syrRecipDiff n y : ℂ) := fun y hy => by
        unfold syrRecipDiff syrDiff; simp [(Finset.mem_filter.mp hy).2]
      rw [Finset.sum_congr rfl fun y hy => by rw [hrew_y y hy]]
      have hsplit : ∑ y ∈ oddBelow (2 * 3 ^ n), (syrRecipDiff n y : ℂ) * cPhase (dyadicFreq ℓ * Real.log (y : ℝ)) =
          (∑ y ∈ oddBelow (2 * 3 ^ n), (extCut n y : ℂ) * cPhase (dyadicFreq ℓ * Real.log (y : ℝ))) +
          ∑ m ∈ Finset.range n, ∑ y ∈ oddBelow (2 * 3 ^ n),
            (discPushIter (n - 1 - m) (locSource m) y : ℂ) * cPhase (dyadicFreq ℓ * Real.log (y : ℝ)) := by
        simp_rw [syrRecipDiff_decomp, Complex.ofReal_add, Complex.ofReal_sum, add_mul, Finset.sum_mul]
        rw [Finset.sum_add_distrib, Finset.sum_comm]
      rw [hsplit, mul_add]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmn : m < n := Finset.mem_range.mp hm
      dsimp [srcMellin]; simp only [hmn, ↓reduceIte]
      have hiter : ∀ y, discPushIter (n - 1 - m) (locSource m) y =
          ∑ z ∈ Finset.range (3 ^ (m + 1)),
            if z % 2 = 1 ∧ syrOdd z (n - 1 - m) = y then rDiscProd z (n - 1 - m) * locSource m z else 0 :=
        fun y => discPushIter_eq_sum_of_support_lt (fun z hz => locSource_eq_zero_of_ge_39a hz)
          (fun z hz => locSource_eq_zero_of_even_39a hz) (n - 1 - m) y
      simp_rw [hiter, Complex.ofReal_sum, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hz_lt : z < 3 ^ (m + 1) := Finset.mem_range.mp hz
      by_cases hzo : z % 2 = 1
      · -- Every `z < 3^(m+1)` satisfies `syrOdd z (n - 1 - m) < 2 * 3^n` automatically!
        have hlt_win : syrOdd z (n - 1 - m) < 2 * 3 ^ n := by
          have h1 := syrOdd_le_two_pow_mul_39a hzo (n - 1 - m)
          have h2 : 2 ^ (n - 1 - m) ≤ 3 ^ (n - 1 - m) := Nat.pow_le_pow_left (by decide) _
          have h3 : 3 ^ (n - 1 - m) * 3 ^ (m + 1) = 3 ^ n := by rw [← pow_add]; congr 1; omega
          have h3p : 0 < 3 ^ (n - 1 - m) := by positivity
          nlinarith
        have hmem : syrOdd z (n - 1 - m) ∈ oddBelow (2 * 3 ^ n) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_win, syrOdd_odd_39a hzo _⟩
        simp only [hzo, ↓reduceIte]
        rw [Finset.sum_eq_single (syrOdd z (n - 1 - m))]
        · simp only [and_self, ↓reduceIte, Complex.ofReal_mul]
          rw [← mul_assoc, mul_comm (cPhase (-(n : ℝ) * dyadicFreq ℓ * Real.log 3)), mul_assoc,
            mul_comm (cPhase (-(n : ℝ) * dyadicFreq ℓ * Real.log 3)), ← cPhase_add]
          have harg : dyadicFreq ℓ * Real.log (syrOdd z (n - 1 - m) : ℝ) +
              -(n : ℝ) * dyadicFreq ℓ * Real.log 3 =
              dyadicFreq ℓ * (Real.log (syrOdd z (n - 1 - m) : ℝ) - (n : ℝ) * Real.log 3) := by ring
          rw [harg]; ring
        · intro y _ hne; simp [Ne.symm hne]
        · intro hnot; exact False.elim (hnot hmem)
      · simp only [hzo, false_and, ↓reduceIte, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, mul_zero]
    -- (a) `extMellin n → 0` by `tao_prop_1_14 1`
    have hext_tend : Tendsto extMellin atTop (nhds 0) := by
      obtain ⟨C₁, hC₁_pos, htao1⟩ := Collatz.Wave6.FineScale.tao_prop_1_14 1 (by norm_num)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => 3 * C₁ / (n : ℝ)) atTop (nhds 0))
      dsimp [extMellin]
      rw [norm_mul, cPhase_norm, one_mul]
      have hsub : oddBelow (2 * 3 ^ n) ⊆ Finset.Ico (0 * 3 ^ (n + 1)) ((0 + 1) * 3 ^ (n + 1)) := by
        intro y hy; simp only [Finset.mem_Ico, zero_mul, zero_add, one_mul]
        have hlt : y < 2 * 3 ^ n := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
        exact ⟨Nat.zero_le _, by rw [pow_succ']; omega⟩
      calc ‖∑ y ∈ oddBelow (2 * 3 ^ n), (extCut n y : ℂ) * cPhase (dyadicFreq ℓ * Real.log (y : ℝ))‖
          ≤ ∑ y ∈ oddBelow (2 * 3 ^ n), ‖(extCut n y : ℂ) * cPhase (dyadicFreq ℓ * Real.log (y : ℝ))‖ :=
            norm_sum_le _ _
        _ = ∑ y ∈ oddBelow (2 * 3 ^ n), |extCut n y| := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [norm_mul, cPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ∑ y ∈ oddBelow (2 * 3 ^ n), |syrDiff n y| / (3 : ℝ) ^ n := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hyo := (Finset.mem_filter.mp hy).2
            unfold extCut; split_ifs with hge
            · unfold syrRecipDiff; simp only [hyo, ↓reduceIte, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) y)]
              exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by exact_mod_cast hge)
            · simp; positivity
        _ ≤ (∑ y ∈ Finset.Ico (0 * 3 ^ (n + 1)) ((0 + 1) * 3 ^ (n + 1)), |syrDiff n y|) / (3 : ℝ) ^ n := by
            rw [← Finset.sum_div]
            exact div_le_div_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _) (by positivity)
        _ = 3 * ((∑ r : ZMod (3 ^ (n + 1)), |syrDiff n r.val|) / (3 : ℝ) ^ (n + 1)) := by
            rw [block_sum_abs_syrDiff_39a n 0]
            have h3p : (3 : ℝ) ^ (n + 1) = (3 : ℝ) ^ n * 3 := pow_succ (3 : ℝ) n
            rw [h3p]
            field_simp [show (3 : ℝ) ^ n ≠ 0 by positivity]
        _ ≤ 3 * (C₁ * (n : ℝ) ^ (-(1 : ℝ))) := by
            rw [haar_abs_syrDiff_eq_39a n]; exact mul_le_mul_of_nonneg_left (htao1 n 1 hn) (by norm_num)
        _ = 3 * C₁ / (n : ℝ) := by rw [Real.rpow_neg_one]; ring
    -- (b) `∑'_m srcMellin n m → atomicFourierCoeff ℓ` by dominated convergence against `source_l1_summable`
    have hsrc_tend : Tendsto (fun n : ℕ => ∑' m : ℕ, srcMellin n m) atTop (nhds (atomicFourierCoeff ℓ)) := by
      unfold atomicFourierCoeff
      refine tendsto_tsum_of_dominated_convergence source_l1_summable (fun m => ?_) (Eventually.of_forall fun n m => ?_)
      · -- Pointwise limit as `n → ∞` for fixed `m`
        have hfin : Tendsto (fun n : ℕ => ∑ z ∈ Finset.range (3 ^ (m + 1)),
            if z % 2 = 1 then
              ((locSource m z * rDiscProd z (n - 1 - m) : ℝ) : ℂ) *
                cPhase (dyadicFreq ℓ * (Real.log (syrOdd z (n - 1 - m) : ℝ) - (n : ℝ) * Real.log 3))
            else 0) atTop (nhds (∑ z ∈ Finset.range (3 ^ (m + 1)),
              if z % 2 = 1 ∧ IsDivergentOrbit z then
                ((locSource m z * rDiscInf z : ℝ) : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z)
              else 0)) := by
          refine tendsto_finset_sum_39a (Finset.range (3 ^ (m + 1))) fun z _ => ?_
          by_cases hzo : z % 2 = 1
          · by_cases hdiv : IsDivergentOrbit z
            · simp only [hzo, hdiv, and_self, ↓reduceIte]
              have hidx : Tendsto (fun n : ℕ => n - 1 - m) atTop atTop :=
                tendsto_atTop_atTop.mpr fun b => ⟨b + m + 1, fun n hn => by omega⟩
              have hr_tend : Tendsto (fun n : ℕ => ((locSource m z * rDiscProd z (n - 1 - m) : ℝ) : ℂ))
                  atTop (nhds ((locSource m z * rDiscInf z : ℝ) : ℂ)) :=
                Complex.continuous_ofReal.continuousAt.tendsto.comp
                  (((rDiscProd_tendsto_rDiscInf z).comp hidx).const_mul (locSource m z))
              -- Exact dyadic-lock cancellation of `2^{-S_t}` in `cPhase`!
              have hph_tend : Tendsto (fun n : ℕ =>
                  cPhase (dyadicFreq ℓ * (Real.log (syrOdd z (n - 1 - m) : ℝ) - (n : ℝ) * Real.log 3)))
                  atTop (nhds (cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z))) := by
                have hr1 : Tendsto (fun n : ℕ => Real.log (rDiscInf (syrOdd z (n - 1 - m)))) atTop (nhds 0) := by
                  simpa [Function.comp_def, Real.log_one] using
                    (Real.continuousAt_log one_ne_zero).tendsto.comp
                      ((rDiscInf_tendsto_one_of_divergent hzo hdiv).comp hidx)
                have hlim_arg : Tendsto (fun n : ℕ =>
                    2 * Real.pi * (ℓ : ℝ) * atomicPhase m z + dyadicFreq ℓ * Real.log (rDiscInf (syrOdd z (n - 1 - m))))
                    atTop (nhds (2 * Real.pi * (ℓ : ℝ) * atomicPhase m z)) := by
                  simpa using tendsto_const_nhds.add (hr1.const_mul (dyadicFreq ℓ))
                have hlim_ph := (continuous_cPhase.continuousAt.tendsto.comp hlim_arg)
                rw [cPhase_two_pi_mul_int_mul ℓ (atomicPhase m z)] at hlim_ph
                refine hlim_ph.congr' ?_
                filter_upwards [eventually_ge_atTop (m + 1)] with n hn
                set t := n - 1 - m
                have hnt : n = t + (m + 1) := by omega
                have hQ_pos : 0 < bernsteinHeight z :=
                  div_pos (by exact_mod_cast (show 0 < z by omega)) (rDiscInf_pos_of_divergent hzo hdiv)
                have hR_pos : 0 < rDiscInf (syrOdd z t) :=
                  rDiscInf_pos_of_divergent (syrOdd_odd_39a hzo t)
                    (by
                      let B : DivComp := Quotient.mk divCompSetoid ⟨z, hzo, hdiv⟩
                      exact ((inDivComp_syrOdd_iff hzo t).mp ⟨⟨hzo, hdiv⟩, rfl⟩).1.2)
                have hQt := bernsteinHeight_iter hzo hdiv t
                have hy_eq : (syrOdd z t : ℝ) =
                    ((3 : ℝ) ^ t / (2 : ℝ) ^ syrValSum z t) * bernsteinHeight z * rDiscInf (syrOdd z t) := by
                  rw [← hQt]; unfold bernsteinHeight
                  field_simp [hR_pos.ne']
                have hlog_y : Real.log (syrOdd z t : ℝ) =
                    (t : ℝ) * Real.log 3 - (syrValSum z t : ℝ) * Real.log 2 +
                    Real.log (bernsteinHeight z) + Real.log (rDiscInf (syrOdd z t)) := by
                  rw [hy_eq, Real.log_mul (by positivity) hR_pos.ne',
                    Real.log_mul (by positivity) hQ_pos.ne', Real.log_div (by positivity) (by positivity),
                    Real.log_pow, Real.log_pow]
                have harg_eq : dyadicFreq ℓ * (Real.log (syrOdd z t : ℝ) - (n : ℝ) * Real.log 3) =
                    (2 * Real.pi * (ℓ : ℝ) * atomicPhase m z + dyadicFreq ℓ * Real.log (rDiscInf (syrOdd z t))) +
                    2 * Real.pi * ((-(ℓ * (syrValSum z t : ℤ)) : ℤ) : ℝ) := by
                  rw [hlog_y, hnt]; unfold dyadicFreq atomicPhase; push_cast
                  field_simp [hlog2]; ring
                dsimp only [Function.comp_apply]
                conv_rhs => rw [harg_eq, cPhase_add, cPhase_two_pi_int, mul_one]
              exact hr_tend.mul hph_tend
            · simp only [hzo, hdiv, and_false, ↓reduceIte]
              rw [tendsto_zero_iff_norm_tendsto_zero]
              have hidx : Tendsto (fun n : ℕ => n - 1 - m) atTop atTop :=
                tendsto_atTop_atTop.mpr fun b => ⟨b + m + 1, fun n hn => by omega⟩
              have hr0 : Tendsto (fun n : ℕ => |locSource m z| * rDiscProd z (n - 1 - m)) atTop (nhds 0) := by
                have h1 := rDiscProd_tendsto_rDiscInf z
                rw [rDiscInf_eq_zero_of_not_divergent hzo hdiv] at h1
                simpa using (h1.comp hidx).const_mul |locSource m z|
              refine hr0.congr fun n => ?_
              rw [norm_mul, cPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (rDiscProd_nonneg_39a z _)]
          · simp [hzo]
        refine hfin.congr' ?_
        filter_upwards [eventually_ge_atTop (m + 1)] with n hn
        dsimp [srcMellin]; simp [show m < n by omega]
      · -- Uniform dominating bound `‖srcMellin n m‖ ≤ sourceL1Norm m`
        dsimp [srcMellin]; split_ifs
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
          split_ifs
          · rw [norm_mul, cPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (rDiscProd_nonneg_39a z _)]
            exact mul_le_of_le_one_right (abs_nonneg _) (rDiscProd_le_one_39a z _)
          · rw [norm_zero]; exact abs_nonneg _
        · rw [norm_zero]; exact sourceL1Norm_nonneg m
    have hadd := hext_tend.add hsrc_tend
    rw [zero_add] at hadd
    exact hadd.congr fun n => (hdecomp n).symm
  -- Part 2: `atomicFourierCoeff 0 = ∑'_{B : DivComp} divFlux B`
  have hzero : atomicFourierCoeff 0 = ((∑' B : DivComp, divFlux B : ℝ) : ℂ) := by
    unfold atomicFourierCoeff
    simp only [Int.cast_zero, mul_zero, zero_mul, cPhase_zero, mul_one]
    rw [divFlux_summable_and_tsum_eq.2, Complex.ofReal_tsum]
    refine tsum_congr fun m => ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hzo : z % 2 = 1
    · by_cases hdiv : IsDivergentOrbit z
      · simp [hzo, hdiv]
      · simp [hzo, hdiv, rDiscInf_eq_zero_of_not_divergent hzo hdiv]
    · simp [hzo, locSource_eq_zero_of_even_39a hzo]
  exact ⟨hconv, hzero⟩

/-- Fiberwise atomic decomposition on `ℝ`: `|atomicMass α|` is summable,
`atomicFourierCoeff ℓ = ∑'_α atomicMass α * e^{2π i ℓ α}`, and `∑'_α atomicMass α = ∑'_B F_B`. -/
private theorem atomicMass_decomposition :
    Summable (fun α : ℝ => |atomicMass α|) ∧
    (∀ α : ℝ, atomicMass α ≠ 0 → 0 ≤ α ∧ α < 1) ∧
    (∀ ℓ : ℤ, atomicFourierCoeff ℓ =
      ∑' α : ℝ, (atomicMass α : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * α)) ∧
    (∑' α : ℝ, atomicMass α) = ∑' B : DivComp, divFlux B := by
  -- Package `(m, z)` into `ℕ × ℕ` with weight `w (m, z)`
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
  have hw_summ : Summable w := Summable.of_norm (by simpa only [Real.norm_eq_abs] using hw_abs_summ)
  -- Express `atomicMass α` as `∑'_{p : ℕ × ℕ} if φ p = α then w p else 0`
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
  -- Summability of `|atomicMass α|` over `ℝ` via `summable_of_sum_le` (instant, zero `whnf`!)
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
  have hsupp : ∀ α : ℝ, atomicMass α ≠ 0 → 0 ≤ α ∧ α < 1 := by
    intro α hne
    rw [hmass_prod α] at hne
    by_contra hnot
    apply hne
    have h0 : (fun p : ℕ × ℕ => if φ p = α then w p else 0) = fun _ => 0 := by
      funext p; split_ifs with h
      · exfalso; apply hnot; rw [← h]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      · rfl
    rw [h0, tsum_zero]
  -- Fourier coefficient expansion `atomicFourierCoeff ℓ = ∑'_α atomicMass α * cPhase (2π ℓ α)`
  have hf_eq : ∀ ℓ : ℤ, atomicFourierCoeff ℓ =
      ∑' α : ℝ, (atomicMass α : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * α) := by
    intro ℓ
    let g : ℕ × ℕ → ℂ := fun p => (w p : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * φ p)
    let h : ℝ → ℂ := fun α => (atomicMass α : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * α)
    have hg_summ : Summable g := Summable.of_norm (hw_abs_summ.congr fun p => by
      dsimp [g]; rw [norm_mul, cPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs])
    have hh_summ : Summable h := Summable.of_norm (hmass_abs_summ.congr fun α => by
      dsimp [h]; rw [norm_mul, cPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs])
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
    rw [hlhs]
    -- Show `‖(∑' p, g p) - (∑' α, h α)‖ < ε` for every `ε > 0`
    refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)))
    rw [zero_add]
    have htail_src : Tendsto (fun M : ℕ => ∑' k : ℕ, sourceL1Norm (k + M)) atTop (nhds 0) :=
      tendsto_tsum_tail_zero_39a (f := sourceL1Norm) source_l1_summable
    obtain ⟨M, hM⟩ := (tendsto_order.mp htail_src).2 (ε / 4) (by linarith) |>.exists
    set F : Finset (ℕ × ℕ) := Finset.range M ×ˢ Finset.range (3 ^ M)
    set S : Finset ℝ := F.image φ
    have hF_tail_summ : Summable (fun p : ℕ × ℕ => if p ∉ F then |w p| else 0) :=
      hw_abs_summ.of_nonneg_of_le (fun p => by by_cases hp : p ∈ F <;> simp [hp])
        (fun p => by by_cases hp : p ∈ F <;> simp [hp])
    have hF_tail_le : (∑' p : ℕ × ℕ, if p ∉ F then |w p| else 0) ≤ ε / 4 := by
      have hrow_t : ∀ m : ℕ, Summable (fun z : ℕ => if (m, z) ∉ F then |w (m, z)| else 0) := fun m =>
        (hw_abs_row m).1.of_nonneg_of_le (fun z => by by_cases hz : (m, z) ∈ F <;> simp [hz])
          (fun z => by by_cases hz : (m, z) ∈ F <;> simp [hz])
      rw [hF_tail_summ.tsum_prod' hrow_t]
      have h0_lt : ∀ m < M, (∑' z : ℕ, if (m, z) ∉ F then |w (m, z)| else 0) = 0 := fun m hm => by
        have hfn : (fun z : ℕ => if (m, z) ∉ F then |w (m, z)| else 0) = fun _ => 0 := by
          funext z
          by_cases hmem : (m, z) ∈ F
          · simp [hmem]
          · simp only [hmem, not_false_eq_true, ↓reduceIte]
            by_cases hz : z < 3 ^ (m + 1)
            · exfalso; apply hmem
              exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hm,
                Finset.mem_range.mpr (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) (by omega)))⟩
            · simp [w, hz]
        rw [hfn, tsum_zero]
      have hsum_m : Summable (fun m : ℕ => ∑' z : ℕ, if (m, z) ∉ F then |w (m, z)| else 0) :=
        source_l1_summable.of_nonneg_of_le (fun m => tsum_nonneg fun z => by by_cases hz : (m, z) ∈ F <;> simp [hz])
          fun m => ((hrow_t m).tsum_le_tsum (fun z => by by_cases hz : (m, z) ∈ F <;> simp [hz]) (hw_abs_row m).1).trans (hw_abs_row m).2
      rw [← hsum_m.sum_add_tsum_nat_add M, Finset.sum_eq_zero fun m hm => h0_lt m (Finset.mem_range.mp hm), zero_add]
      have hle_k : (∑' k : ℕ, ∑' z : ℕ, if (k + M, z) ∉ F then |w (k + M, z)| else 0) ≤
          ∑' k : ℕ, sourceL1Norm (k + M) :=
        ((summable_nat_add_iff M).mpr hsum_m).tsum_le_tsum
          (fun k => ((hrow_t (k + M)).tsum_le_tsum (fun z => by by_cases hz : (k + M, z) ∈ F <;> simp [hz]) (hw_abs_row (k + M)).1).trans (hw_abs_row (k + M)).2)
          ((summable_nat_add_iff M).mpr source_l1_summable)
      exact hle_k.trans hM.le
    -- (1) `‖∑' p, g p - ∑ p ∈ F, g p‖ ≤ ε / 4`
    have h1 : ‖(∑' p : ℕ × ℕ, g p) - ∑ p ∈ F, g p‖ ≤ ε / 4 := by
      have hrem : (∑' p : ℕ × ℕ, g p) - ∑ p ∈ F, g p = ∑' p : ℕ × ℕ, if p ∉ F then g p else 0 := by
        have hs1 : Summable (fun p : ℕ × ℕ => if p ∈ F then g p else 0) :=
          summable_of_ne_finset_zero (s := F) fun p hp => by simp [hp]
        have hs2 : Summable (fun p : ℕ × ℕ => if p ∉ F then g p else 0) :=
          Summable.of_norm (hF_tail_summ.congr fun p => by
            by_cases hp : p ∈ F <;> simp [hp, g, cPhase_norm, Complex.norm_real, Real.norm_eq_abs])
        have hsumF : (∑' p : ℕ × ℕ, if p ∈ F then g p else 0) = ∑ p ∈ F, g p := by
          rw [tsum_eq_sum (s := F) fun p hp => by simp [hp]]
          exact Finset.sum_congr rfl fun p hp => by simp [hp]
        have hadd : (∑' p : ℕ × ℕ, g p) = (∑' p : ℕ × ℕ, if p ∈ F then g p else 0) +
            ∑' p : ℕ × ℕ, if p ∉ F then g p else 0 := by
          rw [← hs1.tsum_add hs2]; exact tsum_congr fun p => by by_cases hp : p ∈ F <;> simp [hp]
        rw [hadd, hsumF]; ring
      rw [hrem]
      have hs2 : Summable (fun p : ℕ × ℕ => if p ∉ F then g p else 0) :=
        Summable.of_norm (hF_tail_summ.congr fun p => by
          by_cases hp : p ∈ F <;> simp [hp, g, cPhase_norm, Complex.norm_real, Real.norm_eq_abs])
      exact (norm_tsum_le_tsum_norm hs2.norm).trans
        ((le_of_eq (tsum_congr fun p => by by_cases hp : p ∈ F <;> simp [hp, g, cPhase_norm, Complex.norm_real, Real.norm_eq_abs])).trans hF_tail_le)
    -- (2) `‖∑ p ∈ F, g p - ∑ α ∈ S, h α‖ ≤ ε / 4`
    have h2 : ‖(∑ p ∈ F, g p) - ∑ α ∈ S, h α‖ ≤ ε / 4 := by
      have hfib_F : ∑ p ∈ F, g p = ∑ α ∈ S, (∑ p ∈ F.filter (fun p => φ p = α), (w p : ℂ)) *
          cPhase (2 * Real.pi * (ℓ : ℝ) * α) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (fun p hp => Finset.mem_image_of_mem φ hp)]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun p hp => by dsimp [g]; rw [(Finset.mem_filter.mp hp).2]
      rw [hfib_F, ← Finset.sum_sub_distrib]
      have hsub_term : ∀ α ∈ S,
          ‖(∑ p ∈ F.filter (fun p => φ p = α), (w p : ℂ)) * cPhase (2 * Real.pi * (ℓ : ℝ) * α) - h α‖ ≤
            ∑' p : ℕ × ℕ, if p ∉ F ∧ φ p = α then |w p| else 0 := by
        intro α _
        dsimp [h]; rw [← sub_mul, norm_mul, cPhase_norm, mul_one, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
        have hrem_α : (∑ p ∈ F.filter (fun p => φ p = α), w p) - atomicMass α =
            - ∑' p : ℕ × ℕ, if p ∉ F ∧ φ p = α then w p else 0 := by
          rw [hmass_prod α]
          have hs1 : Summable (fun p : ℕ × ℕ => if p ∈ F ∧ φ p = α then w p else 0) :=
            summable_of_ne_finset_zero (s := F) fun p hp => by simp [hp]
          have hs2 : Summable (fun p : ℕ × ℕ => if p ∉ F ∧ φ p = α then w p else 0) :=
            Summable.of_norm (hF_tail_summ.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => by
              rw [Real.norm_eq_abs]; by_cases hp : p ∈ F <;> by_cases hφ : φ p = α <;> simp [hp, hφ])
          have hsum_Fα : (∑' p : ℕ × ℕ, if p ∈ F ∧ φ p = α then w p else 0) =
              ∑ p ∈ F.filter (fun p => φ p = α), w p := by
            rw [tsum_eq_sum (s := F) fun p hp => by simp [hp], ← Finset.sum_filter]
            exact Finset.sum_congr (by ext p; simp) fun _ _ => rfl
          have hadd : (∑' p : ℕ × ℕ, if φ p = α then w p else 0) =
              (∑' p : ℕ × ℕ, if p ∈ F ∧ φ p = α then w p else 0) +
              ∑' p : ℕ × ℕ, if p ∉ F ∧ φ p = α then w p else 0 := by
            rw [← hs1.tsum_add hs2]; exact tsum_congr fun p => by by_cases hpF : p ∈ F <;> by_cases hφ : φ p = α <;> simp [hpF, hφ]
          linarith
        rw [hrem_α, abs_neg]
        have hs2 : Summable (fun p : ℕ × ℕ => if p ∉ F ∧ φ p = α then w p else 0) :=
          Summable.of_norm (hF_tail_summ.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => by
            rw [Real.norm_eq_abs]; by_cases hp : p ∈ F <;> by_cases hφ : φ p = α <;> simp [hp, hφ])
        have hnorm_le := norm_tsum_le_tsum_norm hs2.norm
        rw [Real.norm_eq_abs] at hnorm_le
        refine hnorm_le.trans_eq (tsum_congr fun p => ?_)
        rw [Real.norm_eq_abs]; by_cases hp : p ∈ F <;> by_cases hφ : φ p = α <;> simp [hp, hφ]
      have hs_S : ∀ α ∈ S, Summable (fun p : ℕ × ℕ => if p ∉ F ∧ φ p = α then |w p| else 0) := fun α _ =>
        hF_tail_summ.of_nonneg_of_le
          (fun p => by by_cases hp : p ∈ F <;> by_cases hφ : φ p = α <;> simp [hp, hφ])
          (fun p => by by_cases hp : p ∈ F <;> by_cases hφ : φ p = α <;> simp [hp, hφ])
      calc ‖∑ α ∈ S, ((∑ p ∈ F.filter (fun p => φ p = α), (w p : ℂ)) * cPhase (2 * Real.pi * (ℓ : ℝ) * α) - h α)‖
          ≤ ∑ α ∈ S, ‖(∑ p ∈ F.filter (fun p => φ p = α), (w p : ℂ)) * cPhase (2 * Real.pi * (ℓ : ℝ) * α) - h α‖ :=
            norm_sum_le _ _
        _ ≤ ∑ α ∈ S, ∑' p : ℕ × ℕ, if p ∉ F ∧ φ p = α then |w p| else 0 := Finset.sum_le_sum hsub_term
        _ = ∑' p : ℕ × ℕ, ∑ α ∈ S, if p ∉ F ∧ φ p = α then |w p| else 0 := (Summable.tsum_finsetSum hs_S).symm
        _ ≤ ∑' p : ℕ × ℕ, if p ∉ F then |w p| else 0 := by
            refine (summable_sum hs_S).tsum_le_tsum (fun p => ?_) hF_tail_summ
            by_cases hpF : p ∈ F
            · simp [hpF]
            · simp only [hpF, not_false_eq_true, true_and, ↓reduceIte]
              by_cases hmem : φ p ∈ S
              · rw [Finset.sum_eq_single (φ p)]
                · simp
                · intro α _ hne; simp [Ne.symm hne]
                · intro hnot; exact False.elim (hnot hmem)
              · rw [Finset.sum_eq_zero fun α hα => by simp [show φ p ≠ α from fun h => hmem (h ▸ hα)]]
                exact abs_nonneg _
        _ ≤ ε / 4 := hF_tail_le
    -- (3) `‖∑' α, h α - ∑ α ∈ S, h α‖ ≤ ε / 4`
    have h3 : ‖(∑' α : ℝ, h α) - ∑ α ∈ S, h α‖ ≤ ε / 4 := by
      have hrem : (∑' α : ℝ, h α) - ∑ α ∈ S, h α = ∑' α : ℝ, if α ∉ S then h α else 0 := by
        have hs1 : Summable (fun α : ℝ => if α ∈ S then h α else 0) :=
          summable_of_ne_finset_zero (s := S) fun α hα => by simp [hα]
        have hs2 : Summable (fun α : ℝ => if α ∉ S then h α else 0) :=
          Summable.of_norm (hmass_abs_summ.of_nonneg_of_le (fun _ => norm_nonneg _) fun α => by
            by_cases hα : α ∈ S <;> simp [hα, h, cPhase_norm, Complex.norm_real, Real.norm_eq_abs])
        have hsumS : (∑' α : ℝ, if α ∈ S then h α else 0) = ∑ α ∈ S, h α := by
          rw [tsum_eq_sum (s := S) fun α hα => by simp [hα]]
          exact Finset.sum_congr rfl fun α hα => by simp [hα]
        have hadd : (∑' α : ℝ, h α) = (∑' α : ℝ, if α ∈ S then h α else 0) +
            ∑' α : ℝ, if α ∉ S then h α else 0 := by
          rw [← hs1.tsum_add hs2]; exact tsum_congr fun α => by by_cases hα : α ∈ S <;> simp [hα]
        rw [hadd, hsumS]; ring
      rw [hrem]
      have hs2 : Summable (fun α : ℝ => if α ∉ S then h α else 0) :=
        Summable.of_norm (hmass_abs_summ.of_nonneg_of_le (fun _ => norm_nonneg _) fun α => by
          by_cases hα : α ∈ S <;> simp [hα, h, cPhase_norm, Complex.norm_real, Real.norm_eq_abs])
      refine (norm_tsum_le_tsum_norm hs2.norm).trans ?_
      have hs_abs : Summable (fun α : ℝ => if α ∉ S then |atomicMass α| else 0) :=
        hmass_abs_summ.of_nonneg_of_le
          (fun α => by by_cases hα : α ∈ S <;> simp [hα])
          (fun α => by by_cases hα : α ∈ S <;> simp [hα])
      have hnorm_eq : (∑' α : ℝ, ‖if α ∉ S then h α else 0‖) = ∑' α : ℝ, if α ∉ S then |atomicMass α| else 0 :=
        tsum_congr fun α => by by_cases hα : α ∈ S <;> simp [hα, h, cPhase_norm, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm_eq]
      refine hs_abs.tsum_le_of_sum_le (fun T => ?_)
      have hterm_T : ∀ α ∈ T, (if α ∉ S then |atomicMass α| else 0) ≤
          ∑' p : ℕ × ℕ, if p ∉ F ∧ φ p = α then |w p| else 0 := by
        intro α _
        by_cases hαS : α ∈ S
        · simp only [hαS, not_true_eq_false, ↓reduceIte]
          exact tsum_nonneg fun p => by by_cases hp : p ∈ F <;> by_cases hφ : φ p = α <;> simp [hp, hφ]
        · simp only [hαS, not_false_eq_true, ↓reduceIte]
          refine (hmass_abs_le α).trans_eq (tsum_congr fun p => ?_)
          by_cases hφ : φ p = α
          · have hpF : p ∉ F := fun hp => hαS (hφ ▸ Finset.mem_image_of_mem φ hp)
            simp [hpF, hφ]
          · simp [hφ]
      have hs_T : ∀ α ∈ T, Summable (fun p : ℕ × ℕ => if p ∉ F ∧ φ p = α then |w p| else 0) := fun α _ =>
        hF_tail_summ.of_nonneg_of_le
          (fun p => by by_cases hp : p ∈ F <;> by_cases hφ : φ p = α <;> simp [hp, hφ])
          (fun p => by by_cases hp : p ∈ F <;> by_cases hφ : φ p = α <;> simp [hp, hφ])
      calc ∑ α ∈ T, (if α ∉ S then |atomicMass α| else 0)
          ≤ ∑ α ∈ T, ∑' p : ℕ × ℕ, if p ∉ F ∧ φ p = α then |w p| else 0 := Finset.sum_le_sum hterm_T
        _ = ∑' p : ℕ × ℕ, ∑ α ∈ T, if p ∉ F ∧ φ p = α then |w p| else 0 := (Summable.tsum_finsetSum hs_T).symm
        _ ≤ ∑' p : ℕ × ℕ, if p ∉ F then |w p| else 0 := by
            refine (summable_sum hs_T).tsum_le_tsum (fun p => ?_) hF_tail_summ
            by_cases hpF : p ∈ F
            · simp [hpF]
            · simp only [hpF, not_false_eq_true, true_and, ↓reduceIte]
              by_cases hmem : φ p ∈ T
              · rw [Finset.sum_eq_single (φ p)]
                · simp
                · intro α _ hne; simp [Ne.symm hne]
                · intro hnot; exact False.elim (hnot hmem)
              · rw [Finset.sum_eq_zero fun α hα => by simp [show φ p ≠ α from fun h => hmem (h ▸ hα)]]
                exact abs_nonneg _
        _ ≤ ε / 4 := hF_tail_le
    -- Combine (1), (2), (3)
    have htri : (∑' p : ℕ × ℕ, g p) - ∑' α : ℝ, h α =
        ((∑' p : ℕ × ℕ, g p) - ∑ p ∈ F, g p) +
        ((∑ p ∈ F, g p) - ∑ α ∈ S, h α) -
        ((∑' α : ℝ, h α) - ∑ α ∈ S, h α) := by ring
    rw [htri]
    calc ‖((∑' p : ℕ × ℕ, g p) - ∑ p ∈ F, g p) + ((∑ p ∈ F, g p) - ∑ α ∈ S, h α) - ((∑' α : ℝ, h α) - ∑ α ∈ S, h α)‖
        ≤ ‖((∑' p : ℕ × ℕ, g p) - ∑ p ∈ F, g p) + ((∑ p ∈ F, g p) - ∑ α ∈ S, h α)‖ +
          ‖(∑' α : ℝ, h α) - ∑ α ∈ S, h α‖ := norm_sub_le _ _
      _ ≤ (‖(∑' p : ℕ × ℕ, g p) - ∑ p ∈ F, g p‖ + ‖(∑ p ∈ F, g p) - ∑ α ∈ S, h α‖) +
          ‖(∑' α : ℝ, h α) - ∑ α ∈ S, h α‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (ε / 4 + ε / 4) + ε / 4 := by linarith
      _ ≤ ε := by linarith
  -- Total mass `∑'_α atomicMass α = ∑'_B divFlux B`
  have htot : (∑' α : ℝ, atomicMass α) = ∑' B : DivComp, divFlux B := by
    have h0 := hf_eq 0
    simp only [Int.cast_zero, mul_zero, zero_mul, cPhase_zero, mul_one] at h0
    rw [dyadic_mellin_tendsto_atomic_fourier.2, ← Complex.ofReal_tsum] at h0
    exact (Complex.ofReal_injective h0).symm
  exact ⟨hmass_abs_summ, hsupp, hf_eq, htot⟩

/-- Discrete Fejér/Dirichlet Cesàro kernel on `[-L, L]` converges to `1` at `θ = 0` and `0` on
`(-1, 1) \ {0}`. -/
private theorem cesaro_cPhase_tendsto {θ : ℝ} (hlo : -1 < θ) (hhi : θ < 1) :
    Tendsto
      (fun L : ℕ =>
        (1 / ((2 * L + 1 : ℕ) : ℂ)) *
          ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), cPhase (2 * Real.pi * (ℓ : ℝ) * θ))
      atTop (nhds (if θ = 0 then (1 : ℂ) else 0)) := by
  by_cases hθ0 : θ = 0
  · subst hθ0; simp only [mul_zero, cPhase_zero, ↓reduceIte]
    refine tendsto_atTop_of_eventually_const (i₀ := 0) fun L _ => ?_
    rw [Finset.sum_const, Int.card_Icc]
    have hcard : (L : ℤ) + 1 - -(L : ℤ) = ((2 * L + 1 : ℕ) : ℤ) := by omega
    rw [hcard, Int.toNat_natCast, nsmul_eq_mul, mul_one]
    have hne : ((2 * L + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 2 * L + 1 ≠ 0 by omega)
    field_simp [hne]
  · simp only [hθ0, ↓reduceIte]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set z : ℂ := cPhase (2 * Real.pi * θ)
    have hz_ne1 : z ≠ 1 := by
      intro h1
      have hce : cExp θ = 1 := by
        unfold cExp; dsimp [z] at h1; unfold cPhase at h1
        convert h1 using 2; push_cast; ring
      obtain ⟨m, hm⟩ := (cExp_eq_one_iff_int θ).mp hce
      have hm0 : m = 0 := by
        have hm1 : (-1 : ℝ) < (m : ℝ) := by linarith
        have hm2 : (m : ℝ) < 1 := by linarith
        have h1' : (-1 : ℤ) < m := by exact_mod_cast hm1
        have h2' : m < (1 : ℤ) := by exact_mod_cast hm2
        omega
      subst hm0; simp at hm; exact hθ0 hm
    have hsum_norm : ∀ L : ℕ,
        ‖∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), cPhase (2 * Real.pi * (ℓ : ℝ) * θ)‖ ≤ 2 / ‖z - 1‖ := by
      intro L
      have hrew : ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), cPhase (2 * Real.pi * (ℓ : ℝ) * θ) =
          cPhase (-(2 * Real.pi * (L : ℝ) * θ)) * ∑ j ∈ Finset.range (2 * L + 1), z ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun ℓ => (ℓ + (L : ℤ)).toNat)
          (fun ℓ hℓ => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hℓ; omega))
          (fun a ha b hb h => by
            have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb; dsimp at h; omega)
          (fun j hj => ⟨(j : ℤ) - (L : ℤ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr
            ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩), by show ((j : ℤ) - (L : ℤ) + (L : ℤ)).toNat = j; omega⟩)
          (fun ℓ hℓ => ?_)
        have hℓ1 := (Finset.mem_Icc.mp hℓ).1
        have hpow : z ^ (ℓ + (L : ℤ)).toNat = cPhase (((ℓ + (L : ℤ)).toNat : ℝ) * (2 * Real.pi * θ)) := by
          clear hℓ hℓ1
          induction (ℓ + (L : ℤ)).toNat with
          | zero => simp [cPhase_zero]
          | succ n ih => push_cast; rw [add_mul, one_mul, cPhase_add, ← ih, pow_succ]
        rw [hpow, ← cPhase_add]
        congr 1
        have hcast : ((ℓ + (L : ℤ)).toNat : ℝ) = (ℓ : ℝ) + (L : ℝ) := by
          have : ((ℓ + (L : ℤ)).toNat : ℤ) = ℓ + (L : ℤ) := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        rw [hcast]; ring
      rw [hrew, norm_mul, cPhase_norm, one_mul, geom_sum_eq hz_ne1, norm_div]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖z ^ (2 * L + 1) - 1‖ ≤ ‖z ^ (2 * L + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, cPhase_norm, one_pow, norm_one]; norm_num
    refine squeeze_zero (fun _ => norm_nonneg _) (fun L => ?_)
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun L hL => by omega⟩)) :
        Tendsto (fun L : ℕ => (2 / ‖z - 1‖) / ((2 * L + 1 : ℕ) : ℝ)) atTop (nhds 0))
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (hsum_norm L) (Nat.cast_nonneg _)

/-- **Pillar 3.2a — Wiener `L²` Orthogonality for the Demodulated Dyadic Mellin Transform
(`dyadic_mellin_wiener_orthogonality`):**
`(1 / (2 L + 1)) * ∑_{|ℓ| ≤ L} ‖atomicFourierCoeff ℓ‖^2 → ∑'_{α : ℝ} (atomicMass α)^2`. -/
theorem dyadic_mellin_wiener_orthogonality :
    Tendsto
      (fun L : ℕ =>
        (1 / ((2 * L + 1 : ℕ) : ℝ)) *
          ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖atomicFourierCoeff ℓ‖ ^ 2)
      atTop (nhds (∑' α : ℝ, (atomicMass α) ^ 2)) := by
  rcases atomicMass_decomposition with ⟨hmass_abs, hsupp, hf_eq, _⟩
  -- Complexify: `‖μ̂(ℓ)‖^2 = (μ̂(ℓ) * conj(μ̂(ℓ))).re`, and expand via `tsum_mul_tsum_of_summable_norm`
  have hprod_abs : Summable (fun p : ℝ × ℝ => |atomicMass p.1| * |atomicMass p.2|) :=
    hmass_abs.mul_of_nonneg hmass_abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  let K : ℕ → ℝ × ℝ → ℂ := fun L p =>
    ((atomicMass p.1 * atomicMass p.2 : ℝ) : ℂ) *
      ((1 / ((2 * L + 1 : ℕ) : ℂ)) *
        ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), cPhase (2 * Real.pi * (ℓ : ℝ) * (p.1 - p.2)))
  have hK_eq : ∀ L : ℕ,
      (((1 / ((2 * L + 1 : ℕ) : ℝ)) *
        ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖atomicFourierCoeff ℓ‖ ^ 2 : ℝ) : ℂ) =
      ∑' p : ℝ × ℝ, K L p := by
    intro L
    have hnorm_sq : ∀ ℓ : ℤ, (‖atomicFourierCoeff ℓ‖ ^ 2 : ℂ) =
        ∑' p : ℝ × ℝ, ((atomicMass p.1 * atomicMass p.2 : ℝ) : ℂ) *
          cPhase (2 * Real.pi * (ℓ : ℝ) * (p.1 - p.2)) := by
      intro ℓ
      have h1 : (‖atomicFourierCoeff ℓ‖ ^ 2 : ℂ) = atomicFourierCoeff ℓ * starRingEnd ℂ (atomicFourierCoeff ℓ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [h1, hf_eq ℓ]
      have hs1 : Summable (fun α : ℝ => ‖(atomicMass α : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * α)‖) :=
        hmass_abs.congr fun α => by rw [norm_mul, cPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hconj : starRingEnd ℂ (∑' β : ℝ, (atomicMass β : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * β)) =
          ∑' β : ℝ, (atomicMass β : ℂ) * cPhase (-(2 * Real.pi * (ℓ : ℝ) * β)) := by
        rw [Complex.conj_tsum]
        refine tsum_congr fun β => ?_
        rw [map_mul, Complex.conj_ofReal, cPhase_conj]
      have hs2 : Summable (fun β : ℝ => ‖(atomicMass β : ℂ) * cPhase (-(2 * Real.pi * (ℓ : ℝ) * β))‖) :=
        hmass_abs.congr fun β => by rw [norm_mul, cPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [hconj, tsum_mul_tsum_of_summable_norm hs1 hs2]
      refine tsum_congr fun p => ?_
      rw [Complex.ofReal_mul, show 2 * Real.pi * (ℓ : ℝ) * (p.1 - p.2) =
        2 * Real.pi * (ℓ : ℝ) * p.1 + -(2 * Real.pi * (ℓ : ℝ) * p.2) by ring, cPhase_add]
      ring
    have hs_ℓ : ∀ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        Summable (fun p : ℝ × ℝ => ((atomicMass p.1 * atomicMass p.2 : ℝ) : ℂ) *
          cPhase (2 * Real.pi * (ℓ : ℝ) * (p.1 - p.2))) := fun ℓ _ =>
      Summable.of_norm (hprod_abs.congr fun p => by
        rw [norm_mul, cPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul])
    push_cast
    simp_rw [hnorm_sq]
    rw [← Summable.tsum_finsetSum hs_ℓ, ← tsum_mul_left]
    refine tsum_congr fun p => ?_
    dsimp [K]; push_cast; rw [← Finset.mul_sum]; ring
  -- Pass to the limit `L → ∞` via `tendsto_tsum_of_dominated_convergence` on `ℝ × ℝ`!
  have hlim_c : Tendsto (fun L : ℕ => ∑' p : ℝ × ℝ, K L p) atTop
      (nhds (∑' p : ℝ × ℝ, if p.1 = p.2 then ((atomicMass p.1 ^ 2 : ℝ) : ℂ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hprod_abs (fun p => ?_) (Eventually.of_forall fun L p => ?_)
    · by_cases hm : atomicMass p.1 = 0 ∨ atomicMass p.2 = 0
      · have h0 : atomicMass p.1 * atomicMass p.2 = 0 := by rcases hm with h | h <;> simp [h]
        have hdiag0 : (if p.1 = p.2 then ((atomicMass p.1 ^ 2 : ℝ) : ℂ) else 0) = 0 := by
          split_ifs with heq
          · rcases hm with h | h
            · simp [h]
            · rw [← heq] at h; simp [h]
          · rfl
        rw [hdiag0]
        have hK0 : (fun L : ℕ => K L p) = fun _ => 0 := by funext L; dsimp [K]; rw [h0]; simp
        rw [hK0]; exact tendsto_const_nhds
      · push Not at hm
        have hp1 := hsupp p.1 hm.1
        have hp2 := hsupp p.2 hm.2
        have hces := (cesaro_cPhase_tendsto (θ := p.1 - p.2) (by linarith) (by linarith)).const_mul
          ((atomicMass p.1 * atomicMass p.2 : ℝ) : ℂ)
        have hlim_eq : ((atomicMass p.1 * atomicMass p.2 : ℝ) : ℂ) * (if p.1 - p.2 = 0 then (1 : ℂ) else 0) =
            if p.1 = p.2 then ((atomicMass p.1 ^ 2 : ℝ) : ℂ) else 0 := by
          by_cases heq : p.1 = p.2
          · simp [heq, sq]
          · simp [heq, sub_ne_zero.mpr heq]
        rwa [hlim_eq] at hces
    · dsimp [K]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, norm_mul, norm_div, norm_one,
        Complex.norm_natCast]
      have hcard : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by
        rw [Int.card_Icc]; omega
      have hle1 : (1 / ((2 * L + 1 : ℕ) : ℝ)) *
          ‖∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), cPhase (2 * Real.pi * (ℓ : ℝ) * (p.1 - p.2))‖ ≤ 1 := by
        calc (1 / ((2 * L + 1 : ℕ) : ℝ)) *
              ‖∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), cPhase (2 * Real.pi * (ℓ : ℝ) * (p.1 - p.2))‖
            ≤ (1 / ((2 * L + 1 : ℕ) : ℝ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
                ‖cPhase (2 * Real.pi * (ℓ : ℝ) * (p.1 - p.2))‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ = (1 / ((2 * L + 1 : ℕ) : ℝ)) * ((2 * L + 1 : ℕ) : ℝ) := by
              simp [cPhase_norm, hcard]
          _ = 1 := by field_simp [show ((2 * L + 1 : ℕ) : ℝ) ≠ 0 by positivity]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hle1
  have hdiag_eq : (∑' p : ℝ × ℝ, if p.1 = p.2 then ((atomicMass p.1 ^ 2 : ℝ) : ℂ) else 0) =
      ((∑' α : ℝ, (atomicMass α) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    have hdiag_summ : Summable (fun p : ℝ × ℝ => if p.1 = p.2 then ((atomicMass p.1 ^ 2 : ℝ) : ℂ) else 0) :=
      Summable.of_norm (hprod_abs.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => by
        by_cases h : p.1 = p.2
        · simp [h, Complex.norm_real, Real.norm_eq_abs, sq]
        · simp only [h, ↓reduceIte, norm_zero]; exact mul_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [hdiag_summ.tsum_prod' (fun x => summable_of_ne_finset_zero (s := {x}) fun y hy => by
      simp [Ne.symm (Finset.mem_singleton.not.mp hy)])]
    refine tsum_congr fun α => ?_
    rw [tsum_eq_single α fun y hy => by simp [Ne.symm hy]]
    simp
  rw [hdiag_eq] at hlim_c
  have hre := (Complex.continuous_re.continuousAt.tendsto.comp hlim_c)
  refine hre.congr fun L => ?_
  dsimp only [Function.comp_apply]
  rw [← hK_eq L, Complex.ofReal_re]

/-- **Pillar 3.2b — High-Frequency Dyadic Mellin Decay Implies Bounded Orbits
(`dyadic_mellin_high_freq_decay_implies_all_orbits_bounded`):**
If `‖atomicFourierCoeff ℓ‖ → 0` as `ℓ : ℕ → ∞`, then every positive orbit of frozen
`Collatz.iter` is bounded! -/
theorem dyadic_mellin_high_freq_decay_implies_all_orbits_bounded :
    Tendsto (fun ℓ : ℕ => ‖atomicFourierCoeff (ℓ : ℤ)‖) atTop (nhds 0) →
      ∀ n : ℕ, 0 < n → BddAbove (Set.range (fun t : ℕ => Collatz.iter t n)) := by
  intro hdecay
  rcases atomicMass_decomposition with ⟨hmass_abs, _, hf_eq, htot⟩
  -- Hermitian symmetry `atomicFourierCoeff (-ℓ) = conj(atomicFourierCoeff ℓ)` ⇒ `‖μ̂(-ℓ)‖ = ‖μ̂(ℓ)‖`
  have hsymm : ∀ ℓ : ℤ, ‖atomicFourierCoeff (-ℓ)‖ = ‖atomicFourierCoeff ℓ‖ := fun ℓ => by
    have hconj : atomicFourierCoeff (-ℓ) = starRingEnd ℂ (atomicFourierCoeff ℓ) := by
      rw [hf_eq (-ℓ), hf_eq ℓ, Complex.conj_tsum]
      refine tsum_congr fun α => ?_
      rw [map_mul, Complex.conj_ofReal, cPhase_conj]
      congr 2; push_cast; ring
    rw [hconj, Complex.norm_conj]
  -- Cesàro mean of `‖atomicFourierCoeff ℓ‖^2` over `[-L, L]` tends to `0`
  have hces0 : Tendsto
      (fun L : ℕ =>
        (1 / ((2 * L + 1 : ℕ) : ℝ)) *
          ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖atomicFourierCoeff ℓ‖ ^ 2)
      atTop (nhds 0) := by
    have hsq0 : Tendsto (fun ℓ : ℕ => ‖atomicFourierCoeff (ℓ : ℤ)‖ ^ 2) atTop (nhds 0) := by
      simpa using hdecay.pow 2
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (tendsto_order.mp hsq0).2 (ε / 2) (by linarith) |>.exists_forall_of_atTop
    set S_N : ℝ := ∑ ℓ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖atomicFourierCoeff ℓ‖ ^ 2
    obtain ⟨L₀, hL₀⟩ := exists_nat_gt (2 * S_N / ε + (N : ℝ))
    refine ⟨max N L₀, fun L hL => ?_⟩
    have hLN : N ≤ L := le_trans (le_max_left _ _) hL
    have hLL₀ : L₀ ≤ L := le_trans (le_max_right _ _) hL
    have hnn : 0 ≤ (1 / ((2 * L + 1 : ℕ) : ℝ)) *
        ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖atomicFourierCoeff ℓ‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hsub : Finset.Icc (-(N : ℤ)) (N : ℤ) ⊆ Finset.Icc (-(L : ℤ)) (L : ℤ) :=
      Finset.Icc_subset_Icc (by omega) (by omega)
    rw [← Finset.sum_sdiff hsub]
    have hrest : ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) \ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ‖atomicFourierCoeff ℓ‖ ^ 2 ≤ ((2 * L + 1 : ℕ) : ℝ) * (ε / 2) := by
      have hterm : ∀ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) \ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ‖atomicFourierCoeff ℓ‖ ^ 2 ≤ ε / 2 := by
        intro ℓ hℓ
        have hnotN : ¬ (-(N : ℤ) ≤ ℓ ∧ ℓ ≤ (N : ℤ)) := fun h => (Finset.mem_sdiff.mp hℓ).2 (Finset.mem_Icc.mpr h)
        have habs_ge : N ≤ ℓ.natAbs := by omega
        have hnorm_eq : ‖atomicFourierCoeff ℓ‖ = ‖atomicFourierCoeff (ℓ.natAbs : ℤ)‖ := by
          rcases Int.natAbs_eq ℓ with h | h
          · conv_lhs => rw [h]
          · conv_lhs => rw [h]; exact hsymm _
        rw [hnorm_eq]; exact (hN ℓ.natAbs habs_ge).le
      calc ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) \ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖atomicFourierCoeff ℓ‖ ^ 2
          ≤ ∑ _ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) \ Finset.Icc (-(N : ℤ)) (N : ℤ), (ε / 2) := Finset.sum_le_sum hterm
        _ ≤ ∑ _ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (ε / 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by linarith
        _ = ((2 * L + 1 : ℕ) : ℝ) * (ε / 2) := by
            rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
            congr 1; exact_mod_cast (show ((L : ℤ) + 1 - -(L : ℤ)).toNat = 2 * L + 1 by omega)
    have h2L : (2 * S_N / ε : ℝ) < ((2 * L + 1 : ℕ) : ℝ) := by
      have hL_gt : 2 * S_N / ε + (N : ℝ) < (L₀ : ℝ) := hL₀
      have hL_ge : (L₀ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLL₀
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]
    have hSN_lt : S_N / ((2 * L + 1 : ℕ) : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hε).mp (by linarith : 2 * S_N / ε < ((2 * L + 1 : ℕ) : ℝ))
      linarith
    have hpos2L : (0 : ℝ) < ((2 * L + 1 : ℕ) : ℝ) := by positivity
    calc (1 / ((2 * L + 1 : ℕ) : ℝ)) *
          ((∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) \ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖atomicFourierCoeff ℓ‖ ^ 2) + S_N)
        ≤ (1 / ((2 * L + 1 : ℕ) : ℝ)) * (((2 * L + 1 : ℕ) : ℝ) * (ε / 2) + S_N) :=
          mul_le_mul_of_nonneg_left (add_le_add hrest le_rfl) (by positivity)
      _ = ε / 2 + S_N / ((2 * L + 1 : ℕ) : ℝ) := by field_simp [hpos2L.ne']
      _ < ε := by linarith
  -- By Wiener orthogonality, `∑'_α (atomicMass α)^2 = 0`, so every `atomicMass α = 0`!
  have hsq_zero : (∑' α : ℝ, (atomicMass α) ^ 2) = 0 :=
    tendsto_nhds_unique dyadic_mellin_wiener_orthogonality hces0
  have hsq_summ : Summable (fun α : ℝ => (atomicMass α) ^ 2) := by
    have hM : ∀ α : ℝ, |atomicMass α| ≤ ∑' β : ℝ, |atomicMass β| := fun α =>
      hmass_abs.le_tsum α fun _ _ => abs_nonneg _
    refine (hmass_abs.mul_left (∑' β : ℝ, |atomicMass β|)).of_nonneg_of_le (fun _ => sq_nonneg _) fun α => ?_
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right (hM α) (abs_nonneg _)
  have hall_zero : ∀ α : ℝ, atomicMass α = 0 := fun α => by
    have hle : (atomicMass α) ^ 2 ≤ 0 := by
      rw [← hsq_zero]; exact hsq_summ.le_tsum α fun _ _ => sq_nonneg _
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  -- Total escaping flux vanishes: `∑'_B divFlux B = ∑'_α atomicMass α = 0`!
  have hdiv0 : (∑' B : DivComp, divFlux B) = 0 := by
    rw [← htot]; simp [hall_zero]
  -- Deduce boundedness of every positive orbit of frozen `Collatz.iter`
  intro n hn
  by_contra hunb
  have hdiv_n : IsDivergentOrbit n := by
    intro B; by_contra hle; push Not at hle
    exact hunb ⟨B, by rintro _ ⟨k, rfl⟩; exact hle k⟩
  have hodd := divergent_syrIter_tendsto_atTop.2.2.1 n hn hdiv_n
  let B₀ : DivComp := Quotient.mk divCompSetoid ⟨n / 2 ^ twoVal n, hodd⟩
  have hle := divFlux_summable_and_tsum_eq.1.le_tsum B₀ fun B _ => (divFlux_pos B).le
  linarith [divFlux_pos B₀]

end Pillar3DyadicMellinAtomicTransform

/-! ## Section 6: Master Wave 39A Package & Axiom Verification -/

/-- Master Wave 39A summary theorem bundling the certified negative single-period excesses,
Test-18 exponential blowup, early-tail absolute vanishing, finite-depth signed restriction
equivalence, and demodulated dyadic Mellin high-frequency criterion. -/
theorem wave39a_master_package :
    ((-(1 / 2 : ℝ) < periodExcess 0 ∧ periodExcess 0 < -(21 / 100 : ℝ)) ∧
     (-(1 / 2 : ℝ) < periodExcess 1 ∧ periodExcess 1 < -(29 / 100 : ℝ)) ∧
     (-(1 / 2 : ℝ) < periodExcess 2 ∧ periodExcess 2 < -(7 / 100 : ℝ))) ∧
    ((∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
        c * (k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 3) ≤ test18PeriodExcess k) ∧
      Tendsto test18PeriodExcess atTop atTop) ∧
    (∀ C : ℕ, Tendsto
      (fun k : ℕ =>
        (1 / (2 * (3 : ℝ) ^ k)) *
          ∑ n ∈ Finset.Icc k (crossingDepthB k + C),
            ∑ y ∈ oddBelow (2 * 3 ^ k), |syrDensity (n + 1) y - syrDensity n y|)
      atTop (nhds 0)) ∧
    (((∀ n : ℕ, 0 < n → BddAbove (Set.range (fun t : ℕ => Collatz.iter t n))) ↔
        Tendsto signedWindowMax atTop (nhds 0)) ∧
      (Tendsto signedWindowMax atTop (nhds 0) ↔
        liminf (fun k : ℕ =>
          (Finset.Icc (k - Nat.sqrt k) k).sup' (Finset.nonempty_Icc.mpr (Nat.sub_le k _)) signedWindowMax)
          atTop = 0)) ∧
    (Tendsto (fun ℓ : ℕ => ‖atomicFourierCoeff (ℓ : ℤ)‖) atTop (nhds 0) →
      ∀ n : ℕ, 0 < n → BddAbove (Set.range (fun t : ℕ => Collatz.iter t n))) :=
  ⟨period_excess_certified_neg_0_1_2,
   test18_martingale_period_excess_exp_blowup,
   early_primitive_tail_abs_vanishes,
   finite_depth_signed_restriction_iff_all_orbits_bounded,
   dyadic_mellin_high_freq_decay_implies_all_orbits_bounded⟩

#print axioms periodTest_nonneg
#print axioms periodTest_le_one
#print axioms singlePeriodInc_eq_sum_syrRecipDiff
#print axioms periodExcess_eq_tsum_singlePeriodInc
#print axioms single_period_increment_backward_tree_eq
#print axioms single_period_increment_source_decomp
#print axioms single_period_increment_fourier_eq
#print axioms periodExcess_gt_neg_half
#print axioms period_excess_certified_neg_0_1_2
#print axioms code27_block_bounds
#print axioms test18_martingale_invariants
#print axioms test18_martingale_period_excess_exp_blowup
#print axioms sourceL1Norm_nonneg
#print axioms source_l1_first_moment_summable
#print axioms early_primitive_tail_abs_vanishes
#print axioms signedWindowMax_nonneg
#print axioms singlePeriodInc_le_signedWindowMax
#print axioms finite_depth_signed_restriction_iff_all_orbits_bounded
#print axioms dyadic_mellin_tendsto_atomic_fourier
#print axioms dyadic_mellin_wiener_orthogonality
#print axioms dyadic_mellin_high_freq_decay_implies_all_orbits_bounded
#print axioms wave39a_master_package

end Collatz.Wave39.FiniteDepthSignedRestrictionAndDyadicMellin
