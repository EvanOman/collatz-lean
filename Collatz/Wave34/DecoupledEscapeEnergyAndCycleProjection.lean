import Collatz.Wave31.DivergentSummabilityAndAffineDefects
import Collatz.Wave32.SuperpolynomialKrasikovAndCoalescence

/-!
# Wave 34A — Decoupled Escape-Energy & Cycle-Projection Equivalences to `Collatz.Conjecture`, Unconditional Uniform Ternary Atom Floor (`β > 0`), & Exact Mod-9 Coboundary Identity

This module formally proves, directly on frozen `Collatz.iter` (`Collatz/Statement.lean`) with
ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, and strictly targeted
imports:

1. **Exact Ternary Syracuse Density, Discounted Pushforward, & Scale-`3^n` Localization:**
   - `syrDensity n y = 3^n * syrLaw n (y : ZMod (3^n))`, `rDisc x = 3x / (3x + 1)`,
     discounted pushforward `discPush`, and scale-`3^n` cut `E_n`, `D_n = A E_n - E_{n+1}`.
   - Exact identities `R_{n+1} = A R_n`, `b_{n+1} = A b_n`, `D_n = 1_{y < 3^{n+1}} A E_n`,
     and `b_n = E_n + ∑_{m < n} A^{n - 1 - m} D_m`.
   - **`source_l1_summable`**: `Summable (fun n => ∑ y ∈ Finset.range (3^(n + 1)), |D_n y|)`
     (from Wave 6B's `tao_prop_1_14` + reciprocal overshooting tail).
   - **`exterior_l2_decay`**: `∑' y, (E_n y)^2 ≤ 24 * (2 / 3)^n`.
2. **Unconditional Uniform Atom Floor (`β > 0`) & Theorem 1 (Pointwise Absolute Convergence):**
   - **`syracuse_density_uniform_unit_floor`**: `∃ β > 0, ∀ n ≥ 1, ∀ y : ZMod (3^n), ¬ 3 ∣ y.val → β ≤ syrDensityMod n y`
     (proved completely unconditionally via growing-block `wordTransport` telescoping from
     Wave 6B's `tao_prop_1_14` + Wave 32B's `grouped_transport_sup_bound` + 1-step primitive-root lift).
   - **`syracuse_density_pointwise_abs_summable`** & **`syracuse_density_pointwise_limit_exists`**:
     `∀ y odd, Summable (fun n => |ρ_{n+1}(y) - ρ_n(y)|)`, ordinary pointwise limit `syrLimit y`,
     and `syrLimit y ≥ β > 0` for every odd unit `3 ∤ y`.
3. **Theorem 2 — Exact Escape-Energy Equivalence (`escape_energy_vanishes_iff_all_orbits_bounded`):**
   - `∃ L, Tendsto escapeEnergy atTop (nhds L)` AND
     `Tendsto escapeEnergy atTop (nhds 0) ↔ ∀ n > 0, BddAbove (Set.range (fun k => Collatz.iter k n))`
     (using Wave 31B's `divergent_odd_reciprocal_summable`).
4. **Theorem 3 — Exact Cycle-Projection Equivalence (`cycle_projection_vanishes_iff_no_nontrivial_cycles`) & Full Conjecture Equivalence:**
   - Strong `ℓ^2` convergence `W_n → Π(Λ)` and
     `Tendsto cycleEnergy atTop (nhds 0) ↔ ∀ x > 4, ∀ k > 0, Collatz.iter k x ≠ x`
     (equivalently every positive periodic point reaches `1`).
   - **`collatz_conjecture_iff_escape_and_cycle_energy_vanish`**:
     `Collatz.Conjecture ↔ Tendsto escapeEnergy atTop (nhds 0) ∧ Tendsto cycleEnergy atTop (nhds 0)`.
5. **Theorem 4 — Exact Mod-9 Coboundary Identity (`c = g + P u - u`) & `3n - 1` Contrast:**
   - Exact coboundary decomposition with `g(x) ≥ 1 / (3 * (x + 1)^2) > 0` on odd units,
     trivial-cycle positive forcing `c(1) + c(4) + c(2) = 239 / 900`, and `3n - 1` divergence
     on the `{5, 7}` (`q = 9/8 > 1`) and `17` cycles.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 400000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave34.DecoupledEscapeEnergyAndCycleProjection

open Collatz
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes hiding oddCount
open Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler
open Collatz.Wave31.DivergentSummabilityAndAffineDefects
open Filter Topology
open scoped BigOperators Classical

/-! ## Section 0: Core Definitions & Elementary Syracuse Helpers -/

section CoreDefs

/-- Normalized ternary Syracuse density on `ZMod (3^n)`: `ρ_n(z) = 3^n * syrLaw n z`. -/
noncomputable def syrDensityMod (n : ℕ) (z : ZMod (3 ^ n)) : ℝ :=
  (3 : ℝ) ^ n * Collatz.Theory.syrLaw n z

/-- Normalized ternary Syracuse density evaluated at `y : ℕ`. -/
noncomputable def syrDensity (n y : ℕ) : ℝ :=
  syrDensityMod n (y : ZMod (3 ^ n))

/-- Archimedean discount factor `r(x) = 3x / (3x + 1)` on positive odd integers. -/
noncomputable def rDisc (x : ℕ) : ℝ :=
  (3 * (x : ℝ)) / (3 * (x : ℝ) + 1)

/-- Cumulative discount product `∏_{i < k} r(U^i x)` along `k` odd Syracuse steps. -/
noncomputable def rDiscProd (x k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, rDisc (syrOdd x i)

/-- Discounted pushforward operator `(A f)(y) = ∑_{x odd, syr x = y} r(x) f(x)`. -/
noncomputable def discPush (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  ∑' x : ℕ, if x % 2 = 1 ∧ syr x = y then rDisc x * f x else 0

/-- `k`-fold iterate of `discPush`. -/
noncomputable def discPushIter : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, f => f
  | k + 1, f => discPush (discPushIter k f)

/-- Undiscounted pushforward operator `(Q f)(y) = ∑_{x odd, syr x = y} f(x)`. -/
noncomputable def undiscPush (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  ∑' x : ℕ, if x % 2 = 1 ∧ syr x = y then f x else 0

/-- `k`-fold iterate of `undiscPush`. -/
noncomputable def undiscPushIter : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, f => f
  | k + 1, f => undiscPush (undiscPushIter k f)

/-- Reciprocal-weighted density `R_n(y) = 1_{y odd} * ρ_n(y) / y`. -/
noncomputable def syrRecip (n y : ℕ) : ℝ :=
  if y % 2 = 1 then syrDensity n y / (y : ℝ) else 0

/-- Depth increment `Δ_n(y) = ρ_{n + 1}(y) - ρ_n(y)`. -/
noncomputable def syrDiff (n y : ℕ) : ℝ :=
  syrDensity (n + 1) y - syrDensity n y

/-- Reciprocal-weighted depth increment `b_n(y) = 1_{y odd} * Δ_n(y) / y = R_{n+1}(y) - R_n(y)`. -/
noncomputable def syrRecipDiff (n y : ℕ) : ℝ :=
  if y % 2 = 1 then syrDiff n y / (y : ℝ) else 0

/-- Exterior scale-`3^n` cut `E_n(y) = 1_{3^n ≤ y} * b_n(y)`. -/
noncomputable def extCut (n y : ℕ) : ℝ :=
  if 3 ^ n ≤ y then syrRecipDiff n y else 0

/-- Localized source `D_n(y) = (A E_n)(y) - E_{n + 1}(y)`. -/
noncomputable def locSource (n y : ℕ) : ℝ :=
  discPush (extCut n) y - extCut (n + 1) y

/-- Pointwise limit `h(y) = ρ_0(y) + ∑' n, (ρ_{n+1}(y) - ρ_n(y))`. -/
noncomputable def syrLimit (y : ℕ) : ℝ :=
  syrDensity 0 y + ∑' n : ℕ, syrDiff n y

/-- Reciprocal-weighted pointwise limit `H(y) = 1_{y odd} * h(y) / y`. -/
noncomputable def syrRecipLimit (y : ℕ) : ℝ :=
  if y % 2 = 1 then syrLimit y / (y : ℝ) else 0

/-- Purely arithmetic escape energy `ℰ_n = ∑_{y odd} (ρ_{n+1}(y) - ρ_n(y))^2 / y^2`. -/
noncomputable def escapeEnergy (n : ℕ) : ℝ :=
  ∑' y : ℕ, if y % 2 = 1 then (syrDensity (n + 1) y - syrDensity n y) ^ 2 / (y : ℝ) ^ 2 else 0

/-- Cesàro-scaled undiscounted pushforward `W_n(y) = (1 / n) * (Q^n (1_{odd} / x))(y)`. -/
noncomputable def cycleWeight (n y : ℕ) : ℝ :=
  if n = 0 then 0 else (1 / (n : ℝ)) * undiscPushIter n (syrRecip 0) y

/-- Purely arithmetic nontrivial-cycle projection energy `∑_{y odd, y > 1} (W_n(y))^2`. -/
noncomputable def cycleEnergy (n : ℕ) : ℝ :=
  ∑' y : ℕ, if y % 2 = 1 ∧ 1 < y then (cycleWeight n y) ^ 2 else 0

private theorem twoVal_of_odd_34a {n : ℕ} (h : n % 2 = 1) : twoVal n = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    unfold twoVal
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

private theorem twoVal_two_mul_34a {n : ℕ} (hn : 0 < n) : twoVal (2 * n) = twoVal n + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  rw [hm]
  conv_lhs => unfold twoVal
  have hev : (m + 1) % 2 = 0 := by omega
  have hdiv : (m + 1) / 2 = n := by omega
  simp [hev, hdiv]

private theorem twoVal_spec_34a {n : ℕ} (hn : 0 < n) :
    2 ^ twoVal n * (n / 2 ^ twoVal n) = n ∧ (n / 2 ^ twoVal n) % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hev : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm_pos : 0 < m := by omega
      have hsub := ih m (by omega) hm_pos
      rw [twoVal_two_mul_34a hm_pos, pow_succ']
      have hdiv : 2 * m / (2 * 2 ^ twoVal m) = m / 2 ^ twoVal m :=
        Nat.mul_div_mul_left m (2 ^ twoVal m) (by decide)
      rw [hdiv]
      exact ⟨by rw [mul_assoc, hsub.1], hsub.2⟩
    · have hodd : n % 2 = 1 := by omega
      rw [twoVal_of_odd_34a hodd]
      simpa using hodd

private theorem twoVal_unique_34a {n a y : ℕ} (hy : y % 2 = 1) (h : 2 ^ a * y = n) :
    twoVal n = a ∧ n / 2 ^ a = y := by
  have hy_pos : 0 < y := by omega
  have hdiv : n / 2 ^ a = y := by
    rw [← h, Nat.mul_div_right y (by positivity)]
  have hval : ∀ k : ℕ, twoVal (2 ^ k * y) = k := by
    intro k
    induction k with
    | zero => simpa using twoVal_of_odd_34a hy
    | succ k ih =>
      rw [pow_succ', mul_assoc, twoVal_two_mul_34a (by positivity), ih]
  rw [← h, hval a]
  exact ⟨rfl, by simpa [h] using hdiv⟩

private theorem syr_spec_34a (x : ℕ) :
    2 ^ syrVal x * syr x = 3 * x + 1 ∧ syr x % 2 = 1 :=
  twoVal_spec_34a (Nat.succ_pos (3 * x))

private theorem syrVal_pos_34a {x : ℕ} (hx : x % 2 = 1) : 1 ≤ syrVal x := by
  have hev : (3 * x + 1) % 2 = 0 := by omega
  obtain ⟨m, hm⟩ : ∃ m, 3 * x + 1 = 2 * m := ⟨(3 * x + 1) / 2, by omega⟩
  have hm_pos : 0 < m := by omega
  change 1 ≤ twoVal (3 * x + 1)
  rw [hm, twoVal_two_mul_34a hm_pos]
  omega

private theorem syr_le_two_mul_34a {x : ℕ} (hx : x % 2 = 1) : syr x ≤ 2 * x := by
  have hsp := (syr_spec_34a x).1
  have hv := syrVal_pos_34a hx
  have h2 : 2 ≤ 2 ^ syrVal x := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ syrVal x := Nat.pow_le_pow_right (by decide) hv
  have h1 : 2 * syr x ≤ 3 * x + 1 := by nlinarith
  omega

private theorem syr_not_dvd_three_34a (x : ℕ) : ¬ 3 ∣ syr x := by
  intro hd
  have hsp := (syr_spec_34a x).1
  have : 3 ∣ 3 * x + 1 := by
    rw [← hsp]
    exact dvd_mul_of_dvd_right hd _
  omega

private theorem syrOdd_zero_34a (x : ℕ) : syrOdd x 0 = x := rfl

private theorem syrOdd_add_34a (x a b : ℕ) :
    syrOdd x (a + b) = syrOdd (syrOdd x a) b := by
  induction a generalizing x with
  | zero => simp [syrOdd, syrIter, syrCIter]
  | succ a ih => rw [Nat.succ_add]; exact ih (syr x)

private theorem syrOdd_succ_34a (x k : ℕ) :
    syrOdd x (k + 1) = syr (syrOdd x k) := by
  simpa [syrOdd, syrIter, syrCIter] using syrOdd_add_34a x k 1

private theorem syrOdd_odd_34a {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    syrOdd x k % 2 = 1 := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [syrOdd_succ_34a]; exact (syr_spec_34a _).2

private theorem syrOdd_pos_34a {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    0 < syrOdd x k := by
  have := syrOdd_odd_34a hx k; omega

private theorem syrOdd_not_dvd_three_of_pos_34a {x k : ℕ} (hk : 0 < k) :
    ¬ 3 ∣ syrOdd x k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [syrOdd_succ_34a]
  exact syr_not_dvd_three_34a _

private theorem rDisc_pos_34a {x : ℕ} (hx : 0 < x) : 0 < rDisc x := by
  unfold rDisc; positivity

private theorem rDisc_lt_one_34a (x : ℕ) : rDisc x < 1 := by
  unfold rDisc
  rw [div_lt_one (by positivity)]
  linarith

private theorem rDisc_le_one_34a (x : ℕ) : rDisc x ≤ 1 :=
  (rDisc_lt_one_34a x).le

private theorem rDisc_nonneg_34a (x : ℕ) : 0 ≤ rDisc x := by
  unfold rDisc; positivity

private theorem one_sub_rDisc_34a (x : ℕ) :
    1 - rDisc x = 1 / (3 * (x : ℝ) + 1) := by
  unfold rDisc
  have hne : (3 * (x : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hne]
  ring

private theorem rDiscProd_zero_34a (x : ℕ) : rDiscProd x 0 = 1 := by
  simp [rDiscProd]

private theorem rDiscProd_succ_34a (x k : ℕ) :
    rDiscProd x (k + 1) = rDiscProd x k * rDisc (syrOdd x k) := by
  simp [rDiscProd, Finset.prod_range_succ]

private theorem rDiscProd_add_34a (x a b : ℕ) :
    rDiscProd x (a + b) = rDiscProd x a * rDiscProd (syrOdd x a) b := by
  induction b with
  | zero => simp [rDiscProd]
  | succ b ih =>
    rw [← Nat.add_assoc, rDiscProd_succ_34a, rDiscProd_succ_34a, syrOdd_add_34a, ih, mul_assoc]

private theorem rDiscProd_pos_34a {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    0 < rDiscProd x k := by
  unfold rDiscProd
  exact Finset.prod_pos fun i _ => rDisc_pos_34a (syrOdd_pos_34a hx i)

private theorem rDiscProd_nonneg_34a (x k : ℕ) : 0 ≤ rDiscProd x k := by
  unfold rDiscProd
  exact Finset.prod_nonneg fun i _ => rDisc_nonneg_34a _

private theorem rDiscProd_le_one_34a (x k : ℕ) : rDiscProd x k ≤ 1 := by
  induction k with
  | zero => simp [rDiscProd]
  | succ k ih =>
    rw [rDiscProd_succ_34a]
    exact (mul_le_of_le_one_right (rDiscProd_nonneg_34a x k) (rDisc_le_one_34a _)).trans ih

private theorem rDiscProd_antitone_34a (x : ℕ) : Antitone (rDiscProd x) := by
  refine antitone_nat_of_succ_le fun k => ?_
  rw [rDiscProd_succ_34a]
  exact mul_le_of_le_one_right (rDiscProd_nonneg_34a x k) (rDisc_le_one_34a _)

/-- Preimage parameterization: for odd `y`, `{x odd | syr x = y}` is in bijection with
`{a ≥ 1 | (2^a * y) % 3 = 1}` via `a ↦ (2^a * y - 1) / 3`. -/
private theorem syr_preimage_iff_34a {x y : ℕ} (hy : y % 2 = 1) :
    (x % 2 = 1 ∧ syr x = y) ↔
      ∃ a : ℕ, 1 ≤ a ∧ (2 ^ a * y) % 3 = 1 ∧ x = (2 ^ a * y - 1) / 3 := by
  constructor
  · rintro ⟨hx, hxy⟩
    refine ⟨syrVal x, syrVal_pos_34a hx, ?_, ?_⟩
    · have hsp := (syr_spec_34a x).1
      rw [hxy] at hsp
      omega
    · have hsp := (syr_spec_34a x).1
      rw [hxy] at hsp
      omega
  · rintro ⟨a, ha, hmod, rfl⟩
    have hy_pos : 1 ≤ y := by omega
    have h2a_ge : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
    have h2ay_ge : 4 ≤ 2 ^ a * y := by
      by_cases hy1 : y = 1
      · subst hy1
        have ha2 : 2 ≤ a := by
          by_contra hlt
          have ha1 : a = 1 := by omega
          subst ha1; norm_num at hmod
        have : 4 ≤ 2 ^ a := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha2
        omega
      · have : 3 ≤ y := by omega
        nlinarith
    have heq : 3 * ((2 ^ a * y - 1) / 3) + 1 = 2 ^ a * y := by omega
    have h2ay_even : (2 ^ a * y) % 2 = 0 := by
      obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
    have hx_odd : ((2 ^ a * y - 1) / 3) % 2 = 1 := by omega
    have hu := twoVal_unique_34a hy heq.symm
    refine ⟨hx_odd, ?_⟩
    change (3 * ((2 ^ a * y - 1) / 3) + 1) / 2 ^ twoVal (3 * ((2 ^ a * y - 1) / 3) + 1) = y
    rw [hu.1, hu.2]

private theorem syrVal_of_preimage_34a {a y : ℕ} (hy : y % 2 = 1) (ha : 1 ≤ a)
    (hmod : (2 ^ a * y) % 3 = 1) :
    syrVal ((2 ^ a * y - 1) / 3) = a ∧ syr ((2 ^ a * y - 1) / 3) = y ∧
      ((2 ^ a * y - 1) / 3) % 2 = 1 ∧ 3 * ((2 ^ a * y - 1) / 3) + 1 = 2 ^ a * y := by
  have hy_pos : 1 ≤ y := by omega
  have h2a_ge : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
  have h2ay_ge : 4 ≤ 2 ^ a * y := by
    by_cases hy1 : y = 1
    · subst hy1
      have ha2 : 2 ≤ a := by
        by_contra hlt
        have ha1 : a = 1 := by omega
        subst ha1; norm_num at hmod
      have : 4 ≤ 2 ^ a := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha2
      omega
    · have : 3 ≤ y := by omega
      nlinarith
  have heq : 3 * ((2 ^ a * y - 1) / 3) + 1 = 2 ^ a * y := by omega
  have h2ay_even : (2 ^ a * y) % 2 = 0 := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
  have hx_odd : ((2 ^ a * y - 1) / 3) % 2 = 1 := by omega
  have hu := twoVal_unique_34a hy heq.symm
  refine ⟨hu.1, ?_, hx_odd, heq⟩
  change (3 * ((2 ^ a * y - 1) / 3) + 1) / 2 ^ twoVal (3 * ((2 ^ a * y - 1) / 3) + 1) = y
  rw [hu.1, hu.2]

private theorem preimage_inj_34a {y : ℕ} (hy : y % 2 = 1) {a₁ a₂ : ℕ}
    (ha₁ : 1 ≤ a₁) (hm₁ : (2 ^ a₁ * y) % 3 = 1)
    (ha₂ : 1 ≤ a₂) (hm₂ : (2 ^ a₂ * y) % 3 = 1)
    (heq : (2 ^ a₁ * y - 1) / 3 = (2 ^ a₂ * y - 1) / 3) : a₁ = a₂ := by
  have h1 := (syrVal_of_preimage_34a hy ha₁ hm₁).1
  have h2 := (syrVal_of_preimage_34a hy ha₂ hm₂).1
  rw [← h1, heq, h2]

end CoreDefs

/-! ## Section 1: Exact Ternary Density Step, Discounted Transfer `R_{n+1} = A R_n`, Localization, `∑ ‖D_n‖₁ < ∞`, & `‖E_n‖₂² ≤ 24 (2/3)^n` -/

section DensityTransferAndLocalization

theorem syrDensityMod_zero (z : ZMod (3 ^ 0)) : syrDensityMod 0 z = 1 := by
  simp [syrDensityMod, Collatz.Theory.syrLaw, Collatz.Theory.syrLawQ]

theorem syrDensity_zero (y : ℕ) : syrDensity 0 y = 1 :=
  syrDensityMod_zero _

theorem syrDensityMod_nonneg (n : ℕ) (z : ZMod (3 ^ n)) : 0 ≤ syrDensityMod n z :=
  mul_nonneg (by positivity) (Collatz.Theory.syrLaw_nonneg n z)

theorem syrDensity_nonneg (n y : ℕ) : 0 ≤ syrDensity n y :=
  syrDensityMod_nonneg n _

theorem syrDensityMod_zero_of_dvd_three {n : ℕ} (hn : 1 ≤ n) {z : ZMod (3 ^ n)}
    (hz : 3 ∣ z.val) : syrDensityMod n z = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  unfold syrDensityMod Collatz.Theory.syrLaw
  suffices hq : Collatz.Theory.syrLawQ (k + 1) z = 0 by simp [hq]
  unfold Collatz.Theory.syrLawQ
  refine Finset.sum_eq_zero fun x _ => ?_
  suffices hk : Collatz.Theory.syrKernel (k + 1) (x.val : ZMod (3 ^ (k + 1))) z = 0 by
    rw [hk, mul_zero]
  unfold Collatz.Theory.syrKernel
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · exfalso
    have hred := congrArg (ZMod.castHom (show 3 ∣ 3 ^ (k + 1) by rw [pow_succ]; exact dvd_mul_left _ _) (ZMod 3)) h
    simp only [map_mul, map_pow, map_add, map_natCast, map_one, map_ofNat] at hred
    have hz0 : (ZMod.castHom (show 3 ∣ 3 ^ (k + 1) by rw [pow_succ]; exact dvd_mul_left _ _) (ZMod 3)) z = 0 := by
      have hz' : (ZMod.castHom (show 3 ∣ 3 ^ (k + 1) by rw [pow_succ]; exact dvd_mul_left _ _) (ZMod 3)) z =
          (z.val : ZMod 3) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
      rw [hz', ZMod.natCast_eq_zero_iff]
      exact hz
    rw [hz0] at hred
    have h30 : (3 : ZMod 3) = 0 := by decide
    rw [h30, zero_mul, zero_add, mul_one] at hred
    have h2ne : ((2 : ZMod 3) ^ j) ≠ 0 := pow_ne_zero j (by decide)
    exact h2ne hred
  · rfl

theorem syrDensity_zero_of_dvd_three {n y : ℕ} (hn : 1 ≤ n) (hy : 3 ∣ y) :
    syrDensity n y = 0 := by
  apply syrDensityMod_zero_of_dvd_three hn
  rw [ZMod.val_natCast]
  have hd : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
  exact (Nat.dvd_mod_iff hd).mpr hy

/-- Exact 1-step transfer formula on `ZMod (3^(n+1))`:
`ρ_{n+1}(y) = ∑_{a ≥ 1, (2^a * y) % 3 = 1} (3 / 2^a) * ρ_n((2^a * y - 1) / 3)` for every odd `y`. -/
theorem syrDensity_step_exp (n : ℕ) {y : ℕ} (hy : y % 2 = 1) :
    HasSum (fun a : ℕ =>
      if 1 ≤ a ∧ (2 ^ a * y) % 3 = 1 then
        (3 / (2 : ℝ) ^ a) * syrDensity n ((2 ^ a * y - 1) / 3)
      else 0) (syrDensity (n + 1) y) := by
  by_cases h3 : 3 ∣ y
  · have hzero : syrDensity (n + 1) y = 0 := syrDensity_zero_of_dvd_three (by omega) h3
    rw [hzero]
    have hfn : (fun a : ℕ =>
        if 1 ≤ a ∧ (2 ^ a * y) % 3 = 1 then
          (3 / (2 : ℝ) ^ a) * syrDensity n ((2 ^ a * y - 1) / 3)
        else 0) = fun _ => 0 := by
      funext a
      split_ifs with h
      · exfalso
        have : (2 ^ a * y) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h3 _)
        omega
      · rfl
    rw [hfn]
    exact hasSum_zero
  · set L := Collatz.Theory.syrPeriod (n + 1)
    have hL_pos : 0 < L := Collatz.Theory.syrPeriod_pos (n + 1)
    have h2L : (2 : ZMod (3 ^ (n + 1))) ^ L = 1 := Collatz.Theory.syrPeriod_pow (n + 1)
    have h2L_mod3 : (2 ^ L) % 3 = 1 := by
      have hred := congrArg (ZMod.castHom (show 3 ∣ 3 ^ (n + 1) by rw [pow_succ]; exact dvd_mul_left _ _) (ZMod 3)) h2L
      simp only [map_pow, map_ofNat, map_one] at hred
      have hval := congrArg ZMod.val hred
      have hc2 : ((2 ^ L : ℕ) : ZMod 3) = (2 : ZMod 3) ^ L := by push_cast; rfl
      rw [← hc2, ZMod.val_natCast, ZMod.val_one] at hval
      exact hval
    -- Express `syrDensity (n+1) y` as a finite sum over `r ∈ {1, ..., L}` (`j = L - r`)
    have hfin_eq : syrDensity (n + 1) y =
        ∑ r ∈ Finset.Icc 1 L,
          if (2 ^ r * y) % 3 = 1 then
            (3 : ℝ) * (Collatz.Theory.syrWeight L (L - r) : ℝ) *
              syrDensity n ((2 ^ r * y - 1) / 3)
          else 0 := by
      -- Expand `syrDensity (n + 1) y` via `syrLawQ` and swap finite sums
      have hexp : syrDensity (n + 1) y =
          ∑ j ∈ Finset.range L,
            (3 : ℝ) * (Collatz.Theory.syrWeight L j : ℝ) *
              ∑ x : ZMod (3 ^ n),
                if (2 : ZMod (3 ^ (n + 1))) ^ j * (3 * (x.val : ZMod (3 ^ (n + 1))) + 1) = (y : ZMod (3 ^ (n + 1)))
                then syrDensityMod n x else 0 := by
        unfold syrDensity syrDensityMod Collatz.Theory.syrLaw
        simp only [Collatz.Theory.syrLawQ, Collatz.Theory.syrKernel, Rat.cast_sum, Rat.cast_mul,
          apply_ite, Rat.cast_zero, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs
        · rw [pow_succ]; ring
        · ring
      rw [hexp]
      -- Reindex `j ∈ range L` to `r = L - j ∈ Icc 1 L`
      refine Finset.sum_nbij (fun j => L - j)
        (fun j hj => Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hj; omega, Nat.sub_le L j⟩)
        (fun j₁ hj₁ j₂ hj₂ h => by
          simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
          dsimp only at h
          omega)
        (fun r hr => by
          simp only [Finset.mem_coe, Finset.mem_Icc] at hr
          exact ⟨L - r, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩)
        (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      set r := L - j
      have hr1 : 1 ≤ r := by omega
      have hrL : r ≤ L := Nat.sub_le L j
      have hj_eq : L - r = j := by omega
      rw [hj_eq]
      -- Condition `2^j * (3 * x.val + 1) = y` in `ZMod (3^(n+1))` iff `3 * x.val + 1 = 2^r * y`
      have hiff : ∀ x : ZMod (3 ^ n),
          ((2 : ZMod (3 ^ (n + 1))) ^ j * (3 * (x.val : ZMod (3 ^ (n + 1))) + 1) = (y : ZMod (3 ^ (n + 1)))) ↔
          ((3 * (x.val : ZMod (3 ^ (n + 1))) + 1) = (2 : ZMod (3 ^ (n + 1))) ^ r * (y : ZMod (3 ^ (n + 1)))) := by
        intro x
        constructor
        · intro h
          have hm := congrArg (fun z : ZMod (3 ^ (n + 1)) => (2 : ZMod (3 ^ (n + 1))) ^ r * z) h
          rw [← mul_assoc, ← pow_add, show r + j = L by omega, h2L, one_mul] at hm
          exact hm
        · intro h
          have hm := congrArg (fun z : ZMod (3 ^ (n + 1)) => (2 : ZMod (3 ^ (n + 1))) ^ j * z) h
          rw [← mul_assoc, ← pow_add, show j + r = L by omega, h2L, one_mul] at hm
          exact hm
      simp_rw [hiff]
      by_cases hmod : (2 ^ r * y) % 3 = 1
      · simp only [hmod, ↓reduceIte]
        set x₀ : ℕ := (2 ^ r * y - 1) / 3
        have hx₀_eq : 3 * x₀ + 1 = 2 ^ r * y := (syrVal_of_preimage_34a hy hr1 hmod).2.2.2
        have hsum_single : (∑ x : ZMod (3 ^ n),
            if (3 * (x.val : ZMod (3 ^ (n + 1))) + 1) = (2 : ZMod (3 ^ (n + 1))) ^ r * (y : ZMod (3 ^ (n + 1)))
            then syrDensityMod n x else 0) = syrDensity n x₀ := by
          have huniq : ∀ x : ZMod (3 ^ n),
              ((3 * (x.val : ZMod (3 ^ (n + 1))) + 1) = (2 : ZMod (3 ^ (n + 1))) ^ r * (y : ZMod (3 ^ (n + 1)))) ↔
              x = (x₀ : ZMod (3 ^ n)) := by
            intro x
            have hrhs : (2 : ZMod (3 ^ (n + 1))) ^ r * (y : ZMod (3 ^ (n + 1))) =
                ((3 * x₀ + 1 : ℕ) : ZMod (3 ^ (n + 1))) := by
              rw [hx₀_eq]; push_cast; rfl
            rw [hrhs]
            have hlhs : (3 * (x.val : ZMod (3 ^ (n + 1))) + 1) = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (n + 1))) := by
              push_cast; rfl
            rw [hlhs, ZMod.natCast_eq_natCast_iff]
            constructor
            · intro hcong
              rw [pow_succ'] at hcong
              have hme3 : 3 * x.val ≡ 3 * x₀ [MOD 3 * 3 ^ n] := Nat.ModEq.add_right_cancel' 1 hcong
              have hme : x.val ≡ x₀ [MOD 3 ^ n] :=
                Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) hme3
              rw [← ZMod.natCast_zmod_val x]
              exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hme
            · intro hx
              have hme : x.val ≡ x₀ [MOD 3 ^ n] := by
                have h1 : (x.val : ZMod (3 ^ n)) = (x₀ : ZMod (3 ^ n)) := by
                  rw [ZMod.natCast_zmod_val]; exact hx
                exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
              rw [pow_succ']
              exact (Nat.ModEq.mul_left' 3 hme).add_right 1
          simp_rw [huniq]
          simp [syrDensity]
        rw [hsum_single]
      · simp only [hmod, ↓reduceIte]
        have hsum0 : (∑ x : ZMod (3 ^ n),
            if (3 * (x.val : ZMod (3 ^ (n + 1))) + 1) = (2 : ZMod (3 ^ (n + 1))) ^ r * (y : ZMod (3 ^ (n + 1)))
            then syrDensityMod n x else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          split_ifs with h
          · exfalso
            have hred := congrArg (ZMod.castHom (show 3 ∣ 3 ^ (n + 1) by rw [pow_succ]; exact dvd_mul_left _ _) (ZMod 3)) h
            simp only [map_mul, map_pow, map_add, map_natCast, map_one, map_ofNat] at hred
            have h30 : (3 : ZMod 3) = 0 := by decide
            rw [h30, zero_mul, zero_add] at hred
            have hval := congrArg ZMod.val hred
            have hl : (1 : ZMod 3).val = 1 := rfl
            have hc : ((2 ^ r * y : ℕ) : ZMod 3) = (2 : ZMod 3) ^ r * (y : ZMod 3) := by push_cast; rfl
            have hr : ((2 : ZMod 3) ^ r * (y : ZMod 3)).val = (2 ^ r * y) % 3 := by
              rw [← hc, ZMod.val_natCast]
            rw [hl, hr] at hval
            exact hmod hval.symm
          · rfl
        rw [hsum0, mul_zero]
    -- Now decompose `ℕ` into residue classes `a = r + t * L` (`r ∈ Icc 1 L, t : ℕ`) and apply `syrWeight_hasSum`
    let f : ℕ → ℝ := fun a =>
      if 1 ≤ a ∧ (2 ^ a * y) % 3 = 1 then
        (3 / (2 : ℝ) ^ a) * syrDensity n ((2 ^ a * y - 1) / 3)
      else 0
    have hfiber : ∀ r ∈ Finset.Icc 1 L,
        HasSum (fun t : ℕ => f (r + t * L))
          (if (2 ^ r * y) % 3 = 1 then
            (3 : ℝ) * (Collatz.Theory.syrWeight L (L - r) : ℝ) *
              syrDensity n ((2 ^ r * y - 1) / 3)
          else 0) := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      have hmod_shift : ∀ t : ℕ, (2 ^ (r + t * L) * y) % 3 = (2 ^ r * y) % 3 := by
        intro t
        rw [pow_add, Nat.mul_comm t L, pow_mul, mul_right_comm, Nat.mul_mod, Nat.pow_mod, h2L_mod3, one_pow,
          Nat.one_mod, mul_one, Nat.mod_mod]
      by_cases hmod : (2 ^ r * y) % 3 = 1
      · simp only [hmod, ↓reduceIte]
        have hdens_const : ∀ t : ℕ,
            syrDensity n ((2 ^ (r + t * L) * y - 1) / 3) = syrDensity n ((2 ^ r * y - 1) / 3) := by
          intro t
          unfold syrDensity
          congr 1
          have h1 := (syrVal_of_preimage_34a hy hr.1 hmod).2.2.2
          have h2 := (syrVal_of_preimage_34a hy (by omega : 1 ≤ r + t * L) (by rw [hmod_shift]; exact hmod)).2.2.2
          have hcong : ((2 ^ (r + t * L) * y : ℕ) : ZMod (3 ^ (n + 1))) = ((2 ^ r * y : ℕ) : ZMod (3 ^ (n + 1))) := by
            have hp : (2 : ZMod (3 ^ (n + 1))) ^ (r + t * L) = (2 : ZMod (3 ^ (n + 1))) ^ r := by
              calc (2 : ZMod (3 ^ (n + 1))) ^ (r + t * L)
                  = (2 : ZMod (3 ^ (n + 1))) ^ (r + L * t) := by rw [Nat.mul_comm t L]
                _ = (2 : ZMod (3 ^ (n + 1))) ^ r * (2 : ZMod (3 ^ (n + 1))) ^ (L * t) :=
                      pow_add (2 : ZMod (3 ^ (n + 1))) r (L * t)
                _ = (2 : ZMod (3 ^ (n + 1))) ^ r * ((2 : ZMod (3 ^ (n + 1))) ^ L) ^ t := by
                      rw [pow_mul]
                _ = (2 : ZMod (3 ^ (n + 1))) ^ r := by rw [h2L, one_pow, mul_one]
            rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hp]
          rw [← h1, ← h2] at hcong
          have hme := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcong
          rw [pow_succ'] at hme
          have hme3 : 3 * ((2 ^ (r + t * L) * y - 1) / 3) ≡ 3 * ((2 ^ r * y - 1) / 3) [MOD 3 * 3 ^ n] :=
            Nat.ModEq.add_right_cancel' 1 hme
          have hme' : (2 ^ (r + t * L) * y - 1) / 3 ≡ (2 ^ r * y - 1) / 3 [MOD 3 ^ n] :=
            Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) hme3
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hme'
        have hws := (Collatz.Theory.syrWeight_hasSum hL_pos hr.2).mul_left
          ((3 : ℝ) * syrDensity n ((2 ^ r * y - 1) / 3))
        have hws' : HasSum (fun t : ℕ => f (r + t * L))
            ((3 : ℝ) * syrDensity n ((2 ^ r * y - 1) / 3) * (Collatz.Theory.syrWeight L (L - r) : ℝ)) := by
          refine hws.congr_fun fun t => ?_
          dsimp only [f]
          have h1 : 1 ≤ r + t * L ∧ (2 ^ (r + t * L) * y) % 3 = 1 :=
            ⟨by omega, by rw [hmod_shift]; exact hmod⟩
          simp only [h1, and_self, ↓reduceIte, hdens_const t]
          rw [one_div_pow]
          ring
        convert hws' using 1
        ring
      · simp only [hmod, ↓reduceIte]
        have h0 : (fun t : ℕ => f (r + t * L)) = fun _ => 0 := by
          funext t
          dsimp only [f]
          have hne : ¬ (1 ≤ r + t * L ∧ (2 ^ (r + t * L) * y) % 3 = 1) := by
            rw [hmod_shift]; tauto
          simp [hne]
        rw [h0]
        exact hasSum_zero
    -- Lift each residue fiber to `ℕ` and sum over `r ∈ Icc 1 L` via `hasSum_sum`
    have hlift : ∀ r ∈ Finset.Icc 1 L,
        HasSum (fun a : ℕ => if 1 ≤ a ∧ (a - 1) % L + 1 = r then f a else 0)
          (if (2 ^ r * y) % 3 = 1 then
            (3 : ℝ) * (Collatz.Theory.syrWeight L (L - r) : ℝ) *
              syrDensity n ((2 ^ r * y - 1) / 3)
          else 0) := by
      intro r hr
      have hr' := Finset.mem_Icc.mp hr
      have hinj : Function.Injective (fun t : ℕ => r + t * L) := by
        intro t₁ t₂ h
        dsimp only at h
        have hmul : t₁ * L = t₂ * L := by omega
        exact Nat.eq_of_mul_eq_mul_right hL_pos hmul
      refine (hinj.hasSum_iff ?_).mp ?_
      · intro a ha
        split_ifs with hcond
        · exfalso
          apply ha
          refine ⟨(a - 1) / L, ?_⟩
          dsimp only
          have hdm := Nat.mod_add_div (a - 1) L
          rw [mul_comm L ((a - 1) / L)] at hdm
          omega
        · rfl
      · refine (hfiber r hr).congr_fun fun t => ?_
        have h1 : 1 ≤ r + t * L := by omega
        have hmodL : (r + t * L - 1) % L + 1 = r := by
          have hsub : r + t * L - 1 = (r - 1) + t * L := by omega
          rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : r - 1 < L)]
          omega
        simp [h1, hmodL]
    rw [hfin_eq]
    have htot := hasSum_sum hlift
    refine htot.congr_fun fun a => ?_
    by_cases ha : 1 ≤ a
    · let r₀ := (a - 1) % L + 1
      have hr₀ : r₀ ∈ Finset.Icc 1 L :=
        Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Nat.mod_lt _ hL_pos)⟩
      rw [Finset.sum_eq_single r₀]
      · simp only [ha, true_and, r₀, ↓reduceIte, f]
      · intro r _ hne
        have hne' : r₀ ≠ r := hne.symm
        simp only [r₀] at hne'
        simp [hne']
      · intro hnot; exact False.elim (hnot hr₀)
    · have ha0 : a = 0 := by omega
      subst ha0
      simp [f]

/-- Exact 1-step transfer operator identity on odd integers:
`ρ_{n+1}(y) = ∑_{x odd, syr x = y} (3 / 2^{syrVal x}) * ρ_n(x)`. -/
theorem syrDensity_step (n : ℕ) {y : ℕ} (hy : y % 2 = 1) :
    HasSum (fun x : ℕ =>
      if x % 2 = 1 ∧ syr x = y then
        (3 / (2 : ℝ) ^ syrVal x) * syrDensity n x
      else 0) (syrDensity (n + 1) y) := by
  have hexp := syrDensity_step_exp n hy
  -- Bijection between `{a | 1 ≤ a ∧ (2^a * y) % 3 = 1}` and `{x | x % 2 = 1 ∧ syr x = y}`
  let P : ℕ → Prop := fun a => 1 ≤ a ∧ (2 ^ a * y) % 3 = 1
  let Q : ℕ → Prop := fun x => x % 2 = 1 ∧ syr x = y
  let e : {a // P a} ≃ {x // Q x} :=
    { toFun := fun a =>
        ⟨(2 ^ a.1 * y - 1) / 3,
          let h := syrVal_of_preimage_34a hy a.2.1 a.2.2
          ⟨h.2.2.1, h.2.1⟩⟩
      invFun := fun x =>
        ⟨syrVal x.1,
          ⟨syrVal_pos_34a x.2.1, by
            have hsp := (syr_spec_34a x.1).1
            rw [x.2.2] at hsp; omega⟩⟩
      left_inv := fun a => Subtype.ext (syrVal_of_preimage_34a hy a.2.1 a.2.2).1
      right_inv := fun x => Subtype.ext (by
        dsimp only
        have hsp := (syr_spec_34a x.1).1
        rw [x.2.2] at hsp; omega) }
  have h1 : HasSum (fun a : {a // P a} =>
      (3 / (2 : ℝ) ^ a.1) * syrDensity n ((2 ^ a.1 * y - 1) / 3)) (syrDensity (n + 1) y) := by
    have hsub := (Subtype.val_injective.hasSum_iff (f := fun a =>
        if P a then (3 / (2 : ℝ) ^ a) * syrDensity n ((2 ^ a * y - 1) / 3) else 0)
      (fun a ha => by
        have hna : ¬ P a := fun hp => ha ⟨⟨a, hp⟩, rfl⟩
        simp [hna])).mpr hexp
    exact hsub.congr_fun fun a => by simp [a.2]
  have h2 : HasSum (fun x : {x // Q x} =>
      (3 / (2 : ℝ) ^ syrVal x.1) * syrDensity n x.1) (syrDensity (n + 1) y) := by
    refine (e.hasSum_iff).mp ?_
    refine h1.congr_fun fun a => ?_
    change (3 / (2 : ℝ) ^ syrVal ((2 ^ a.1 * y - 1) / 3)) * syrDensity n ((2 ^ a.1 * y - 1) / 3) =
      (3 / (2 : ℝ) ^ a.1) * syrDensity n ((2 ^ a.1 * y - 1) / 3)
    rw [(syrVal_of_preimage_34a hy a.2.1 a.2.2).1]
  refine (Subtype.val_injective.hasSum_iff (f := fun x =>
      if Q x then (3 / (2 : ℝ) ^ syrVal x) * syrDensity n x else 0)
    (fun x hx => by
      have hnx : ¬ Q x := fun hq => hx ⟨⟨x, hq⟩, rfl⟩
      simp [hnx])).mp ?_
  exact h2.congr_fun fun x => by simp [x.2]

/-- Exact Archimedean substitution `(y / x) * r(x) = 3 / 2^{syrVal x}` whenever `syr x = y`. -/
theorem rDisc_ratio_eq {x y : ℕ} (hx : x % 2 = 1) (hxy : syr x = y) :
    rDisc x * (1 / (x : ℝ)) = (3 / (2 : ℝ) ^ syrVal x) * (1 / (y : ℝ)) := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hy_odd : y % 2 = 1 := by rw [← hxy]; exact (syr_spec_34a x).2
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
  have hsp : (2 : ℝ) ^ syrVal x * (y : ℝ) = 3 * (x : ℝ) + 1 := by
    have hnat := (syr_spec_34a x).1
    rw [hxy] at hnat
    exact_mod_cast hnat
  unfold rDisc
  have hden1 : (3 * (x : ℝ) + 1) ≠ 0 := by positivity
  have hden2 : (2 : ℝ) ^ syrVal x ≠ 0 := by positivity
  field_simp [hx_pos.ne', hy_pos.ne', hden1, hden2]
  linarith

/-- Exact discounted pushforward identity `R_{n + 1} = A R_n` (`syrRecip (n + 1) = discPush (syrRecip n)`). -/
theorem syrRecip_step_hasSum (n y : ℕ) :
    HasSum (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then rDisc x * syrRecip n x else 0)
      (syrRecip (n + 1) y) := by
  by_cases hy : y % 2 = 1
  · have hstep := (syrDensity_step n hy).mul_right (1 / (y : ℝ))
    have hrhs : syrDensity (n + 1) y * (1 / (y : ℝ)) = syrRecip (n + 1) y := by
      simp [syrRecip, hy, div_eq_mul_inv]
    rw [hrhs] at hstep
    refine hstep.congr_fun fun x => ?_
    split_ifs with h
    · simp only [syrRecip, h.1, ↓reduceIte]
      have hrat := rDisc_ratio_eq h.1 h.2
      calc rDisc x * (syrDensity n x / (x : ℝ))
          = syrDensity n x * (rDisc x * (1 / (x : ℝ))) := by ring
        _ = syrDensity n x * ((3 / (2 : ℝ) ^ syrVal x) * (1 / (y : ℝ))) := by rw [hrat]
        _ = (3 / (2 : ℝ) ^ syrVal x) * syrDensity n x * (1 / (y : ℝ)) := by ring
    · simp
  · have hzero : syrRecip (n + 1) y = 0 := by simp [syrRecip, hy]
    rw [hzero]
    have hfn : (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then rDisc x * syrRecip n x else 0) =
        fun _ => 0 := by
      funext x
      split_ifs with h
      · exfalso
        have : y % 2 = 1 := by rw [← h.2]; exact (syr_spec_34a x).2
        exact hy this
      · rfl
    rw [hfn]
    exact hasSum_zero

theorem syrRecip_step (n y : ℕ) :
    syrRecip (n + 1) y = discPush (syrRecip n) y :=
  (syrRecip_step_hasSum n y).tsum_eq.symm

/-- Exact discounted pushforward identity for increments: `b_{n + 1} = A b_n`. -/
theorem syrRecipDiff_step_hasSum (n y : ℕ) :
    HasSum (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then rDisc x * syrRecipDiff n x else 0)
      (syrRecipDiff (n + 1) y) := by
  have h1 := syrRecip_step_hasSum (n + 1) y
  have h0 := syrRecip_step_hasSum n y
  have hsub := h1.sub h0
  have hrhs : syrRecip (n + 2) y - syrRecip (n + 1) y = syrRecipDiff (n + 1) y := by
    unfold syrRecip syrRecipDiff syrDiff
    split_ifs <;> ring
  rw [hrhs] at hsub
  refine hsub.congr_fun fun x => ?_
  split_ifs with h
  · unfold syrRecip syrRecipDiff syrDiff
    simp only [h.1, ↓reduceIte]
    ring
  · ring

theorem syrRecipDiff_step (n y : ℕ) :
    syrRecipDiff (n + 1) y = discPush (syrRecipDiff n) y :=
  (syrRecipDiff_step_hasSum n y).tsum_eq.symm

/-- Row-sum bound `∑_{a ≥ 1, (2^a * y) % 3 = 1} (3 / 2^a) ≤ 2` for every odd `y`. -/
private theorem syr_row_sum_le_two {y : ℕ} (hy : y % 2 = 1) :
    ∑' a : ℕ, (if 1 ≤ a ∧ (2 ^ a * y) % 3 = 1 then (3 : ℝ) / (2 : ℝ) ^ a else 0) ≤ 2 := by
  have h1 := syrDensity_step_exp 0 hy
  have hrew : (fun a : ℕ =>
      if 1 ≤ a ∧ (2 ^ a * y) % 3 = 1 then (3 / (2 : ℝ) ^ a) * syrDensity 0 ((2 ^ a * y - 1) / 3)
      else 0) =
      fun a => if 1 ≤ a ∧ (2 ^ a * y) % 3 = 1 then (3 : ℝ) / (2 : ℝ) ^ a else 0 := by
    funext a; simp [syrDensity_zero]
  rw [hrew] at h1
  rw [h1.tsum_eq]
  unfold syrDensity syrDensityMod
  rw [pow_one, Collatz.Theory.syrLaw_mod_three]
  have hmod : (y : ZMod 3) = 0 ∨ (y : ZMod 3) = 1 ∨ (y : ZMod 3) = 2 := by
    have hlt : ((y : ZMod 3).val) < 3 := (y : ZMod 3).val_lt
    have hv : ((y : ZMod 3).val : ZMod 3) = (y : ZMod 3) := ZMod.natCast_zmod_val _
    rw [← hv]
    interval_cases ((y : ZMod 3).val) <;> simp
  rcases hmod with h | h | h <;> rw [h] <;> norm_num

/-- Uniform pointwise upper bound `ρ_n(y) ≤ 2^n` for all `n` and `y`. -/
theorem syrDensity_le_two_pow (n y : ℕ) : syrDensity n y ≤ (2 : ℝ) ^ n := by
  -- Suffices for odd `y` since `syrDensity n y` depends only on `y mod 3^n` and `y + 3^n` has opposite parity
  suffices hodd : ∀ k z : ℕ, z % 2 = 1 → syrDensity k z ≤ (2 : ℝ) ^ k by
    by_cases hy : y % 2 = 1
    · exact hodd n y hy
    · have h3odd : (3 ^ n) % 2 = 1 := by rw [Nat.pow_mod]; simp
      have hodd' : (y + 3 ^ n) % 2 = 1 := by omega
      have heq : syrDensity n y = syrDensity n (y + 3 ^ n) := by
        unfold syrDensity; congr 1; simp
      rw [heq]
      exact hodd n (y + 3 ^ n) hodd'
  intro k
  induction k with
  | zero =>
    intro z _
    simp [syrDensity_zero]
  | succ k ih =>
    intro z hz
    have hstep := syrDensity_step_exp k hz
    have hrow_sum : Summable (fun a : ℕ =>
        if 1 ≤ a ∧ (2 ^ a * z) % 3 = 1 then (3 : ℝ) / (2 : ℝ) ^ a else 0) := by
      have h0 := syrDensity_step_exp 0 hz
      refine h0.summable.congr fun a => ?_
      simp [syrDensity_zero]
    have hle : syrDensity (k + 1) z ≤
        (2 : ℝ) ^ k * ∑' a : ℕ, (if 1 ≤ a ∧ (2 ^ a * z) % 3 = 1 then (3 : ℝ) / (2 : ℝ) ^ a else 0) := by
      rw [← hstep.tsum_eq, ← tsum_mul_left]
      refine hstep.summable.tsum_le_tsum (fun a => ?_) (hrow_sum.mul_left _)
      split_ifs with h
      · rw [mul_comm ((2 : ℝ) ^ k)]
        exact mul_le_mul_of_nonneg_left (ih _ (syrVal_of_preimage_34a hz h.1 h.2).2.2.1) (by positivity)
      · simp
    calc syrDensity (k + 1) z
        ≤ (2 : ℝ) ^ k * ∑' a : ℕ, (if 1 ≤ a ∧ (2 ^ a * z) % 3 = 1 then (3 : ℝ) / (2 : ℝ) ^ a else 0) := hle
      _ ≤ (2 : ℝ) ^ k * 2 := mul_le_mul_of_nonneg_left (syr_row_sum_le_two hz) (by positivity)
      _ = (2 : ℝ) ^ (k + 1) := by rw [pow_succ]

theorem syrDensityMod_le_two_pow (n : ℕ) (z : ZMod (3 ^ n)) :
    syrDensityMod n z ≤ (2 : ℝ) ^ n := by
  have := syrDensity_le_two_pow n z.val
  simpa [syrDensity, ZMod.natCast_zmod_val] using this

theorem abs_syrDiff_le (n y : ℕ) : |syrDiff n y| ≤ 3 * (2 : ℝ) ^ n := by
  unfold syrDiff
  have h1 := syrDensity_nonneg (n + 1) y
  have h2 := syrDensity_nonneg n y
  have h3 := syrDensity_le_two_pow (n + 1) y
  have h4 := syrDensity_le_two_pow n y
  rw [pow_succ] at h3
  rw [abs_le]
  constructor <;> linarith

/-- Key localization identity: `D_n(y) = 1_{y < 3^(n + 1)} * (A E_n)(y)`. -/
theorem locSource_eq_ite (n y : ℕ) :
    locSource n y = if y < 3 ^ (n + 1) then discPush (extCut n) y else 0 := by
  unfold locSource
  by_cases hlt : y < 3 ^ (n + 1)
  · have hge : ¬ 3 ^ (n + 1) ≤ y := by omega
    simp [hlt, extCut, hge]
  · have hge : 3 ^ (n + 1) ≤ y := by omega
    simp only [hlt, ↓reduceIte, extCut, hge]
    -- Every odd preimage `x` of `y ≥ 3^(n + 1)` satisfies `3^n ≤ x`
    have heq : discPush (extCut n) y = discPush (syrRecipDiff n) y := by
      unfold discPush
      refine tsum_congr fun x => ?_
      split_ifs with h
      · have hle : y ≤ 2 * x := by rw [← h.2]; exact syr_le_two_mul_34a h.1
        have hxge : 3 ^ n ≤ x := by
          have h3 : 3 * 3 ^ n ≤ 2 * x := by rw [← pow_succ']; omega
          omega
        simp [extCut, hxge]
      · rfl
    rw [heq, ← syrRecipDiff_step n y, sub_self]

theorem locSource_eq_zero_of_ge {n y : ℕ} (hy : 3 ^ (n + 1) ≤ y) :
    locSource n y = 0 := by
  rw [locSource_eq_ite]
  have : ¬ y < 3 ^ (n + 1) := by omega
  simp [this]

theorem locSource_eq_zero_of_even {n y : ℕ} (hy : y % 2 ≠ 1) :
    locSource n y = 0 := by
  rw [locSource_eq_ite]
  split_ifs
  · unfold discPush
    have h0 : (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then rDisc x * extCut n x else 0) = fun _ => 0 := by
      funext x
      split_ifs with h
      · exfalso; have := (syr_spec_34a x).2; rw [h.2] at this; exact hy this
      · rfl
    rw [h0, tsum_zero]
  · rfl

/-- Exact point-mass pushforward formula for any finitely supported function `f` (`∀ x ≥ B, f x = 0`). -/
theorem discPush_eq_sum_of_support_lt {f : ℕ → ℝ} {B : ℕ} (hf : ∀ x, B ≤ x → f x = 0) (y : ℕ) :
    discPush f y = ∑ x ∈ Finset.range B, if x % 2 = 1 ∧ syr x = y then rDisc x * f x else 0 := by
  unfold discPush
  refine tsum_eq_sum fun x hx => ?_
  rw [Finset.mem_range, not_lt] at hx
  simp [hf x hx]

theorem discPushIter_eq_sum_of_support_lt {f : ℕ → ℝ} {B : ℕ}
    (hf : ∀ x, B ≤ x → f x = 0) (hodd : ∀ x, x % 2 ≠ 1 → f x = 0) (k y : ℕ) :
    discPushIter k f y =
      ∑ x ∈ Finset.range B, if x % 2 = 1 ∧ syrOdd x k = y then rDiscProd x k * f x else 0 := by
  induction k generalizing y with
  | zero =>
    simp only [discPushIter, syrOdd_zero_34a, rDiscProd_zero_34a, one_mul]
    by_cases hyB : y < B
    · rw [Finset.sum_eq_single y]
      · by_cases hy : y % 2 = 1
        · simp [hy]
        · simp [hy, hodd y hy]
      · intro x _ hne; simp [hne]
      · intro hy'; exact False.elim (hy' (Finset.mem_range.mpr hyB))
    · rw [hf y (by omega)]
      refine (Finset.sum_eq_zero fun x hx => ?_).symm
      rw [Finset.mem_range] at hx
      have hne : x ≠ y := by omega
      simp [hne]
  | succ k ih =>
    -- `discPushIter k f` is supported on `< 2^k * B`
    have hsupp : ∀ z, 2 ^ k * B ≤ z → discPushIter k f z = 0 := by
      intro z hz
      rw [ih z]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_range] at hx
      split_ifs with h
      · exfalso
        have hle : ∀ j, syrOdd x j ≤ 2 ^ j * x := by
          intro j
          induction j with
          | zero => simp [syrOdd_zero_34a]
          | succ j ihj =>
            rw [syrOdd_succ_34a]
            have h1 := syr_le_two_mul_34a (syrOdd_odd_34a h.1 j)
            calc syr (syrOdd x j) ≤ 2 * syrOdd x j := h1
              _ ≤ 2 * (2 ^ j * x) := Nat.mul_le_mul_left 2 ihj
              _ = 2 ^ (j + 1) * x := by rw [pow_succ']; ring
        have hlt : syrOdd x k < 2 ^ k * B := by
          have := hle k
          have h2 : 0 < 2 ^ k := by positivity
          nlinarith
        omega
      · rfl
    change discPush (discPushIter k f) y = _
    rw [discPush_eq_sum_of_support_lt hsupp]
    simp_rw [ih, Finset.mul_sum]
    have hpull : ∀ z ∈ Finset.range (2 ^ k * B),
        (if z % 2 = 1 ∧ syr z = y then
          ∑ x ∈ Finset.range B, rDisc z * (if x % 2 = 1 ∧ syrOdd x k = z then rDiscProd x k * f x else 0)
        else 0) =
        ∑ x ∈ Finset.range B,
          if z % 2 = 1 ∧ syr z = y then
            (if x % 2 = 1 ∧ syrOdd x k = z then rDisc z * (rDiscProd x k * f x) else 0)
          else 0 := by
      intro z _
      split_ifs with h
      · refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> ring
      · simp
    rw [Finset.sum_congr rfl hpull, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hx
    by_cases hx1 : x % 2 = 1
    · have hle : syrOdd x k < 2 ^ k * B := by
        have hbound : ∀ j, syrOdd x j ≤ 2 ^ j * x := by
          intro j
          induction j with
          | zero => simp [syrOdd_zero_34a]
          | succ j ihj =>
            rw [syrOdd_succ_34a]
            calc syr (syrOdd x j) ≤ 2 * syrOdd x j := syr_le_two_mul_34a (syrOdd_odd_34a hx1 j)
              _ ≤ 2 * (2 ^ j * x) := Nat.mul_le_mul_left 2 ihj
              _ = 2 ^ (j + 1) * x := by rw [pow_succ']; ring
        have := hbound k
        have h2 : 0 < 2 ^ k := by positivity
        nlinarith
      rw [Finset.sum_eq_single (syrOdd x k)]
      · have hodd_z := syrOdd_odd_34a hx1 k
        simp only [hx1, hodd_z, true_and, ↓reduceIte, syrOdd_succ_34a, rDiscProd_succ_34a]
        split_ifs <;> ring
      · intro z _ hne
        have hne' : syrOdd x k ≠ z := hne.symm
        simp [hne']
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hle))
    · simp only [hx1, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => by simp

/-- Exact finite-horizon decomposition `b_n = E_n + ∑_{m < n} A^{n - 1 - m} D_m`. -/
theorem syrRecipDiff_decomp (n y : ℕ) :
    syrRecipDiff n y = extCut n y + ∑ m ∈ Finset.range n, discPushIter (n - 1 - m) (locSource m) y := by
  induction n generalizing y with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, extCut, pow_zero]
    by_cases hy0 : y = 0
    · subst hy0; simp [syrRecipDiff]
    · have : 1 ≤ y := by omega
      simp [this]
  | succ n ih =>
    -- Prove `discPush` splits linearly over `extCut n` plus the finite sum of `discPushIter _ (locSource m)`
    have hstep_b := syrRecipDiff_step_hasSum n y
    have hstep_e : Summable (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then rDisc x * extCut n x else 0) := by
      have hdiff_sum : Summable (fun x : ℕ =>
          (if x % 2 = 1 ∧ syr x = y then rDisc x * syrRecipDiff n x else 0) -
          (if x % 2 = 1 ∧ syr x = y then rDisc x * extCut n x else 0)) := by
        refine summable_of_ne_finset_zero (s := Finset.range (3 ^ n)) fun x hx => ?_
        rw [Finset.mem_range, not_lt] at hx
        simp [extCut, hx]
      have hsub := hstep_b.summable.sub hdiff_sum
      refine hsub.congr fun x => by ring
    have hstep_m : ∀ m ∈ Finset.range n,
        Summable (fun x : ℕ =>
          if x % 2 = 1 ∧ syr x = y then rDisc x * discPushIter (n - 1 - m) (locSource m) x else 0) := by
      intro m _
      refine summable_of_ne_finset_zero (s := Finset.range (2 ^ (n - 1 - m) * 3 ^ (m + 1))) fun x hx => ?_
      rw [Finset.mem_range, not_lt] at hx
      split_ifs with h
      · have h0 : discPushIter (n - 1 - m) (locSource m) x = 0 := by
          rw [discPushIter_eq_sum_of_support_lt (fun z hz => locSource_eq_zero_of_ge hz)
            (fun z hz => locSource_eq_zero_of_even hz)]
          refine Finset.sum_eq_zero fun z hz => ?_
          rw [Finset.mem_range] at hz
          split_ifs with hz1
          · exfalso
            have hbound : ∀ j, syrOdd z j ≤ 2 ^ j * z := by
              intro j
              induction j with
              | zero => simp [syrOdd_zero_34a]
              | succ j ihj =>
                rw [syrOdd_succ_34a]
                calc syr (syrOdd z j) ≤ 2 * syrOdd z j := syr_le_two_mul_34a (syrOdd_odd_34a hz1.1 j)
                  _ ≤ 2 * (2 ^ j * z) := Nat.mul_le_mul_left 2 ihj
                  _ = 2 ^ (j + 1) * z := by rw [pow_succ']; ring
            have := hbound (n - 1 - m)
            have h2 : 0 < 2 ^ (n - 1 - m) := by positivity
            nlinarith
          · rfl
        simp [h0]
      · rfl
    have hsplit : discPush (syrRecipDiff n) y =
        discPush (extCut n) y + ∑ m ∈ Finset.range n, discPush (discPushIter (n - 1 - m) (locSource m)) y := by
      unfold discPush
      have hfn : (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then rDisc x * syrRecipDiff n x else 0) =
          fun x => (if x % 2 = 1 ∧ syr x = y then rDisc x * extCut n x else 0) +
            ∑ m ∈ Finset.range n,
              if x % 2 = 1 ∧ syr x = y then rDisc x * discPushIter (n - 1 - m) (locSource m) x else 0 := by
        funext x
        rw [ih x]
        split_ifs with h
        · rw [mul_add, Finset.mul_sum]
        · simp
      rw [hfn, Summable.tsum_add hstep_e (summable_sum hstep_m), Summable.tsum_finsetSum hstep_m]
    rw [syrRecipDiff_step n y, hsplit, Finset.sum_range_succ]
    have hidx : ∀ m ∈ Finset.range n,
        discPush (discPushIter (n - 1 - m) (locSource m)) y =
        discPushIter (n + 1 - 1 - m) (locSource m) y := by
      intro m hm
      rw [Finset.mem_range] at hm
      have heq : n + 1 - 1 - m = (n - 1 - m) + 1 := by omega
      rw [heq]; rfl
    rw [Finset.sum_congr rfl hidx, show n + 1 - 1 - n = 0 by omega]
    simp only [discPushIter, locSource]
    ring

/-- Auxiliary `1 / k^2` partial sum bound `∑_{k=1}^K 1/k^2 ≤ 2`. -/
private theorem inv_sq_sum_le_two_34a (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
  have hle : ∀ j : ℕ, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤
      2 * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) - (1 : ℝ) / ((j + 2 : ℕ) : ℝ)) := by
    intro j
    have h1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
    have hsub : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) - (1 : ℝ) / ((j + 2 : ℕ) : ℝ) =
        1 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) := by
      field_simp [h1.ne', h2.ne']; push_cast; ring
    rw [hsub]
    have hcmp : ((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have htel : ∀ n : ℕ,
      ∑ j ∈ Finset.range n, ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) - (1 : ℝ) / ((j + 2 : ℕ) : ℝ)) =
      1 - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  calc ∑ j ∈ Finset.range K, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2
      ≤ ∑ j ∈ Finset.range K, 2 * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) - (1 : ℝ) / ((j + 2 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun j _ => hle j
    _ = 2 * (1 - (1 : ℝ) / ((K + 1 : ℕ) : ℝ)) := by rw [← Finset.mul_sum, htel]
    _ ≤ 2 := by linarith [show (0 : ℝ) ≤ 1 / ((K + 1 : ℕ) : ℝ) by positivity]

private theorem summable_inv_sq_34a :
    Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) :=
  summable_of_sum_range_le (fun _ => by positivity) inv_sq_sum_le_two_34a

/-- Exact `ZMod (3^(n + 1))` Haar `L^1` norm of `Δ_n` equals Tao Prop. 1.14's fine-scale `ℓ^1` difference. -/
private theorem haar_abs_syrDiff_eq (n : ℕ) :
    (∑ r : ZMod (3 ^ (n + 1)), |syrDiff n r.val|) / (3 : ℝ) ^ (n + 1) =
      ∑ r : ZMod (3 ^ (n + 1)),
        |Collatz.Theory.syrLaw (n + 1) r -
          Collatz.Theory.syrLaw n (Collatz.Wave6.FineScale.coarseProj n 1 r) / (3 : ℝ) ^ 1| := by
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (n + 1) := by positivity
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hcast1 : ((r.val : ℕ) : ZMod (3 ^ (n + 1))) = r := ZMod.natCast_zmod_val r
  have hcast2 : ((r.val : ℕ) : ZMod (3 ^ n)) = Collatz.Wave6.FineScale.coarseProj n 1 r := by
    unfold Collatz.Wave6.FineScale.coarseProj
    conv_rhs => rw [← ZMod.natCast_zmod_val r, map_natCast]
  unfold syrDiff syrDensity syrDensityMod
  rw [hcast1, hcast2]
  rw [← abs_of_pos h3pos, ← abs_div]
  congr 1
  rw [pow_succ, pow_one, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ n * 3)]
  field_simp [show (3 : ℝ) ^ n ≠ 0 by positivity]

/-- Elementary `L^1` upper bound `∑_{r : ZMod (3^(n+1))} |Δ_n r| ≤ 2 * 3^(n+1)`. -/
private theorem sum_abs_syrDiff_le (n : ℕ) :
    ∑ r : ZMod (3 ^ (n + 1)), |syrDiff n r.val| ≤ 2 * (3 : ℝ) ^ (n + 1) := by
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (n + 1) := by positivity
  rw [← div_le_iff₀ h3pos, haar_abs_syrDiff_eq]
  have htri : ∀ r : ZMod (3 ^ (n + 1)),
      |Collatz.Theory.syrLaw (n + 1) r -
        Collatz.Theory.syrLaw n (Collatz.Wave6.FineScale.coarseProj n 1 r) / (3 : ℝ) ^ 1| ≤
      Collatz.Theory.syrLaw (n + 1) r +
        Collatz.Theory.syrLaw n (Collatz.Wave6.FineScale.coarseProj n 1 r) / 3 := by
    intro r
    have h1 := Collatz.Theory.syrLaw_nonneg (n + 1) r
    have h2 := Collatz.Theory.syrLaw_nonneg n (Collatz.Wave6.FineScale.coarseProj n 1 r)
    rw [pow_one]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg (by positivity)])
  calc ∑ r : ZMod (3 ^ (n + 1)), _
      ≤ ∑ r : ZMod (3 ^ (n + 1)),
          (Collatz.Theory.syrLaw (n + 1) r +
            Collatz.Theory.syrLaw n (Collatz.Wave6.FineScale.coarseProj n 1 r) / 3) :=
        Finset.sum_le_sum fun r _ => htri r
    _ = (∑ r : ZMod (3 ^ (n + 1)), Collatz.Theory.syrLaw (n + 1) r) +
        (∑ r : ZMod (3 ^ (n + 1)), Collatz.Theory.syrLaw n (Collatz.Wave6.FineScale.coarseProj n 1 r)) / 3 := by
        rw [Finset.sum_add_distrib, Finset.sum_div]
    _ = 1 + 1 := by
        rw [Collatz.Theory.syrLaw_sum_one]
        congr 1
        rw [← Finset.sum_fiberwise Finset.univ (Collatz.Wave6.FineScale.coarseProj n 1)]
        have hfib : ∀ x : ZMod (3 ^ n),
            ∑ r ∈ Finset.univ.filter (fun r => Collatz.Wave6.FineScale.coarseProj n 1 r = x),
              Collatz.Theory.syrLaw n (Collatz.Wave6.FineScale.coarseProj n 1 r) =
            3 * Collatz.Theory.syrLaw n x := by
          intro x
          have hcongr : ∑ r ∈ Finset.univ.filter (fun r => Collatz.Wave6.FineScale.coarseProj n 1 r = x),
              Collatz.Theory.syrLaw n (Collatz.Wave6.FineScale.coarseProj n 1 r) =
              ∑ _r ∈ Finset.univ.filter (fun r => Collatz.Wave6.FineScale.coarseProj n 1 r = x),
                Collatz.Theory.syrLaw n x :=
            Finset.sum_congr rfl fun r hr => congrArg _ (Finset.mem_filter.mp hr).2
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hcard : (Finset.univ.filter (fun r : ZMod (3 ^ (n + 1)) =>
              Collatz.Wave6.FineScale.coarseProj n 1 r = x)).card = 3 := by
            have hbi : Finset.univ.filter (fun r : ZMod (3 ^ (n + 1)) =>
                Collatz.Wave6.FineScale.coarseProj n 1 r = x) =
                (Finset.range 3).image (fun t => ((x.val + t * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1)))) := by
              ext r
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_range]
              constructor
              · intro hr
                have hx_lt : x.val < 3 ^ n := x.val_lt
                have hr_lt : r.val < 3 ^ (n + 1) := r.val_lt
                have hmod : r.val % 3 ^ n = x.val := by
                  have h1 : (r.val : ZMod (3 ^ n)) = x := by
                    rw [← hr]; unfold Collatz.Wave6.FineScale.coarseProj
                    conv_rhs => rw [← ZMod.natCast_zmod_val r, map_natCast]
                  have hv := congrArg ZMod.val h1
                  rw [ZMod.val_natCast] at hv
                  exact hv
                refine ⟨r.val / 3 ^ n, ?_, ?_⟩
                · have h3n : 0 < 3 ^ n := by positivity
                  have hr_lt' : r.val < 3 * 3 ^ n := by simpa [pow_succ'] using hr_lt
                  exact (Nat.div_lt_iff_lt_mul h3n).mpr hr_lt'
                · have hdm := Nat.mod_add_div r.val (3 ^ n)
                  rw [hmod, mul_comm (3 ^ n)] at hdm
                  rw [hdm, ZMod.natCast_zmod_val]
              · rintro ⟨t, _, rfl⟩
                unfold Collatz.Wave6.FineScale.coarseProj
                rw [map_natCast]
                have h0 : ((t * 3 ^ n : ℕ) : ZMod (3 ^ n)) = 0 := by
                  rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
                rw [Nat.cast_add, h0, add_zero, ZMod.natCast_zmod_val]
            rw [hbi, Finset.card_image_of_injOn, Finset.card_range]
            intro t₁ ht₁ t₂ ht₂ heq
            simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
            have hx_lt : x.val < 3 ^ n := x.val_lt
            have hv := congrArg ZMod.val heq
            rw [ZMod.val_natCast_of_lt (by rw [pow_succ']; nlinarith),
              ZMod.val_natCast_of_lt (by rw [pow_succ']; nlinarith)] at hv
            have h3n : 0 < 3 ^ n := by positivity
            nlinarith
          exact_mod_cast hcard
        simp_rw [hfib, ← Finset.mul_sum, Collatz.Theory.syrLaw_sum_one]
        norm_num
    _ = 2 := by norm_num

/-- Period-sum identity: for any `k`, summing `|Δ_n|` over `[k * 3^(n+1), (k+1) * 3^(n+1))`
equals `∑_{r : ZMod (3^(n+1))} |Δ_n r|`. -/
private theorem block_sum_abs_syrDiff (n k : ℕ) :
    ∑ x ∈ Finset.Ico (k * 3 ^ (n + 1)) ((k + 1) * 3 ^ (n + 1)), |syrDiff n x| =
      ∑ r : ZMod (3 ^ (n + 1)), |syrDiff n r.val| := by
  have hP : 0 < 3 ^ (n + 1) := by positivity
  have hper : ∀ x : ℕ, syrDiff n x = syrDiff n (x % 3 ^ (n + 1)) := by
    intro x
    unfold syrDiff syrDensity
    have h1 : (x : ZMod (3 ^ (n + 1))) = ((x % 3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 1))) := by
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq x _).symm
    have h2 : (x : ZMod (3 ^ n)) = ((x % 3 ^ (n + 1) : ℕ) : ZMod (3 ^ n)) := by
      refine (ZMod.natCast_eq_natCast_iff _ _ _).mpr ?_
      have hd : 3 ^ n ∣ 3 ^ (n + 1) := by rw [pow_succ]; exact dvd_mul_right _ _
      exact (Nat.mod_modEq x (3 ^ (n + 1))).symm.of_dvd hd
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
    (fun x _ => by
      rw [ZMod.val_natCast, hper x])

/-- Elementary harmonic bound `∑_{k=1}^{3^M - 1} (1 / k) ≤ 3 * M` (no `Real.log` needed). -/
private theorem harmonic_three_pow_le (M : ℕ) :
    ∑ k ∈ Finset.Ico (1 : ℕ) (3 ^ M), (1 : ℝ) / (k : ℝ) ≤ 3 * (M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hle1 : 1 ≤ 3 ^ M := Nat.one_le_pow _ _ (by decide)
    have hle2 : 3 ^ M ≤ 3 ^ (M + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← Finset.sum_Ico_consecutive (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hle1 hle2]
    have hblk : ∑ k ∈ Finset.Ico (3 ^ M : ℕ) (3 ^ (M + 1)), (1 : ℝ) / (k : ℝ) ≤ 3 := by
      calc ∑ k ∈ Finset.Ico (3 ^ M : ℕ) (3 ^ (M + 1)), (1 : ℝ) / (k : ℝ)
          ≤ ∑ _k ∈ Finset.Ico (3 ^ M : ℕ) (3 ^ (M + 1)), (1 : ℝ) / ((3 ^ M : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_Ico] at hk
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hk.1)
        _ = ((3 ^ (M + 1) - 3 ^ M : ℕ) : ℝ) / ((3 ^ M : ℕ) : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
        _ ≤ 3 := by
            rw [div_le_iff₀ (by positivity)]
            have hnat : 3 ^ (M + 1) - 3 ^ M ≤ 3 * 3 ^ M := by rw [pow_succ']; omega
            exact_mod_cast hnat
    push_cast
    linarith

/-- Reciprocal tail bound on preimages of fixed `y` above `B ≥ 1`:
`∑_{x ≥ B, x odd, syr x = y} (1 / x) ≤ 2 / B`. -/
private theorem preimage_reciprocal_tail_le {y B : ℕ} (hy : y % 2 = 1) (hB : 1 ≤ B) :
    Summable (fun x : ℕ => if x % 2 = 1 ∧ syr x = y ∧ B ≤ x then (1 : ℝ) / (x : ℝ) else 0) ∧
    (∑' x : ℕ, if x % 2 = 1 ∧ syr x = y ∧ B ≤ x then (1 : ℝ) / (x : ℝ) else 0) ≤ 2 / (B : ℝ) := by
  -- Use `a ↦ (2^a * y - 1)/3`: if `x_a ≥ B` then `x_{a + k} ≥ 2^k * B` (for `k ≥ 0`)
  -- Simpler: `x = (2^a * y - 1)/3 ≥ B` implies `2^a * y = 3 * x + 1 ≥ 3 * B + 1`, so `1/x ≤ 4 / (2^a * y)`
  -- and let `a₀` be the least `a ≥ 1` with `(2^a * y - 1)/3 ≥ B` (and `(2^a * y) % 3 = 1`):
  -- then for all `a ≥ a₀`, `x_a ≥ 2^(a - a₀) * B`, so `∑_{a ≥ a₀} 1 / x_a ≤ (1 / B) * ∑_{k ≥ 0} (1/2)^k = 2 / B`!
  let P : ℕ → Prop := fun a => 1 ≤ a ∧ (2 ^ a * y) % 3 = 1 ∧ B ≤ (2 ^ a * y - 1) / 3
  let Q : ℕ → Prop := fun x => x % 2 = 1 ∧ syr x = y ∧ B ≤ x
  let e : {a // P a} ≃ {x // Q x} :=
    { toFun := fun a =>
        ⟨(2 ^ a.1 * y - 1) / 3,
          let h := syrVal_of_preimage_34a hy a.2.1 a.2.2.1
          ⟨h.2.2.1, h.2.1, a.2.2.2⟩⟩
      invFun := fun x =>
        ⟨syrVal x.1,
          ⟨syrVal_pos_34a x.2.1,
            by have hsp := (syr_spec_34a x.1).1; rw [x.2.2.1] at hsp; omega,
            by
              have hsp := (syr_spec_34a x.1).1
              rw [x.2.2.1] at hsp
              have hval : (2 ^ syrVal x.1 * y - 1) / 3 = x.1 := by omega
              rw [hval]
              exact x.2.2.2⟩⟩
      left_inv := fun a => Subtype.ext (syrVal_of_preimage_34a hy a.2.1 a.2.2.1).1
      right_inv := fun x => Subtype.ext (by
        dsimp only
        have hsp := (syr_spec_34a x.1).1; rw [x.2.2.1] at hsp; omega) }
  by_cases hex : ∃ a, P a
  · classical
    let a₀ := Nat.find hex
    have ha₀ : P a₀ := Nat.find_spec hex
    have hmin : ∀ a, P a → a₀ ≤ a := fun a ha => Nat.find_min' hex ha
    have hdom : ∀ a : ℕ, (if P a then (1 : ℝ) / (((2 ^ a * y - 1) / 3 : ℕ) : ℝ) else 0) ≤
        if a₀ ≤ a then (1 / (B : ℝ)) * (1 / 2 : ℝ) ^ (a - a₀) else 0 := by
      intro a
      split_ifs with hp hge
      · have h1 := (syrVal_of_preimage_34a hy hp.1 hp.2.1).2.2.2
        have h0 := (syrVal_of_preimage_34a hy ha₀.1 ha₀.2.1).2.2.2
        have hx_ge : 2 ^ (a - a₀) * B ≤ (2 ^ a * y - 1) / 3 := by
          have hpow : 2 ^ a * y = 2 ^ (a - a₀) * (2 ^ a₀ * y) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hge]
          have hB3 : 3 * B + 1 ≤ 2 ^ a₀ * y := by have := ha₀.2.2; omega
          have h2ge : 1 ≤ 2 ^ (a - a₀) := Nat.one_le_two_pow
          have hmul : 3 * (2 ^ (a - a₀) * B) + 1 ≤ 3 * ((2 ^ a * y - 1) / 3) + 1 := by
            rw [h1, hpow]
            nlinarith
          omega
        have hx_pos : (0 : ℝ) < (((2 ^ a * y - 1) / 3 : ℕ) : ℝ) := by
          have : 0 < (2 ^ a * y - 1) / 3 := by have := hp.2.2; omega
          exact_mod_cast this
        have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
        calc (1 : ℝ) / (((2 ^ a * y - 1) / 3 : ℕ) : ℝ)
            ≤ 1 / ((2 ^ (a - a₀) * B : ℕ) : ℝ) :=
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hx_ge)
          _ = (1 / (B : ℝ)) * (1 / 2 : ℝ) ^ (a - a₀) := by
              push_cast; rw [one_div_pow]; field_simp
      · exact False.elim (hge (hmin a hp))
      · positivity
      · exact le_rfl
    have hgeom : HasSum (fun a : ℕ => if a₀ ≤ a then (1 / (B : ℝ)) * (1 / 2 : ℝ) ^ (a - a₀) else 0)
        (2 / (B : ℝ)) := by
      rw [← hasSum_nat_add_iff' a₀]
      have h0 : ∑ i ∈ Finset.range a₀,
          (if a₀ ≤ i then (1 / (B : ℝ)) * (1 / 2 : ℝ) ^ (i - a₀) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [Finset.mem_range] at hi; simp [show ¬ a₀ ≤ i by omega]
      rw [h0, sub_zero]
      have hg := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / (B : ℝ))
      convert hg using 1
      · funext k; simp
      · ring
    have hsum_a : Summable (fun a : ℕ => if P a then (1 : ℝ) / (((2 ^ a * y - 1) / 3 : ℕ) : ℝ) else 0) :=
      hgeom.summable.of_nonneg_of_le (fun a => by split_ifs <;> positivity) hdom
    have htsum_a : (∑' a : ℕ, if P a then (1 : ℝ) / (((2 ^ a * y - 1) / 3 : ℕ) : ℝ) else 0) ≤ 2 / (B : ℝ) :=
      (hsum_a.tsum_le_tsum hdom hgeom.summable).trans_eq hgeom.tsum_eq
    have hsum_sub_a : HasSum (fun a : {a // P a} => (1 : ℝ) / (((2 ^ a.1 * y - 1) / 3 : ℕ) : ℝ))
        (∑' a : ℕ, if P a then (1 : ℝ) / (((2 ^ a * y - 1) / 3 : ℕ) : ℝ) else 0) := by
      have h1 := (Subtype.val_injective.hasSum_iff (f := fun a =>
          if P a then (1 : ℝ) / (((2 ^ a * y - 1) / 3 : ℕ) : ℝ) else 0)
        (fun a ha => by have : ¬ P a := fun hp => ha ⟨⟨a, hp⟩, rfl⟩; simp [this])).mpr hsum_a.hasSum
      exact h1.congr_fun fun a => by simp [a.2]
    have hsum_sub_x : HasSum (fun x : {x // Q x} => (1 : ℝ) / (x.1 : ℝ))
        (∑' a : ℕ, if P a then (1 : ℝ) / (((2 ^ a * y - 1) / 3 : ℕ) : ℝ) else 0) := by
      refine (e.hasSum_iff).mp ?_
      exact hsum_sub_a.congr_fun fun a => rfl
    have hsum_x : HasSum (fun x : ℕ => if Q x then (1 : ℝ) / (x : ℝ) else 0)
        (∑' a : ℕ, if P a then (1 : ℝ) / (((2 ^ a * y - 1) / 3 : ℕ) : ℝ) else 0) := by
      refine (Subtype.val_injective.hasSum_iff (f := fun x => if Q x then (1 : ℝ) / (x : ℝ) else 0)
        (fun x hx => by have : ¬ Q x := fun hq => hx ⟨⟨x, hq⟩, rfl⟩; simp [this])).mp ?_
      exact hsum_sub_x.congr_fun fun x => by simp [x.2]
    exact ⟨hsum_x.summable, hsum_x.tsum_eq.le.trans htsum_a⟩
  · have h0 : (fun x : ℕ => if Q x then (1 : ℝ) / (x : ℝ) else 0) = fun _ => 0 := by
      funext x
      split_ifs with hq
      · exfalso
        apply hex
        exact ⟨(e.symm ⟨x, hq⟩).1, (e.symm ⟨x, hq⟩).2⟩
      · rfl
    rw [h0]
    exact ⟨summable_zero, by rw [tsum_zero]; positivity⟩

/-- Pointwise split bound for `|locSource n y|` at any cutoff `B ≥ 1` (factored out for fast elaboration). -/
private theorem abs_locSource_le_split (n y B : ℕ) (hy : y < 3 ^ (n + 1)) (hB : 1 ≤ B) :
    |locSource n y| ≤
      (∑ x ∈ Finset.Ico (3 ^ n) B,
        if x % 2 = 1 ∧ syr x = y then |syrDiff n x| / (x : ℝ) else 0) +
      (3 * (2 : ℝ) ^ n) * (2 / (B : ℝ)) := by
  by_cases hyodd : y % 2 = 1
  · rw [locSource_eq_ite]
    simp only [hy, ↓reduceIte]
    unfold discPush
    let gAbs : ℕ → ℝ := fun x => if x % 2 = 1 ∧ syr x = y then |rDisc x * extCut n x| else 0
    let gTail : ℕ → ℝ := fun x => if x % 2 = 1 ∧ syr x = y ∧ B ≤ x then (1 : ℝ) / (x : ℝ) else 0
    have hsum_abs : Summable gAbs := by
      have htail := (preimage_reciprocal_tail_le (y := y) (B := 1) hyodd le_rfl).1
      refine (htail.mul_left (3 * (2 : ℝ) ^ n)).of_nonneg_of_le (fun x => by dsimp only [gAbs]; split_ifs <;> positivity) (fun x => ?_)
      dsimp only [gAbs]
      split_ifs with h1 h2
      · rw [abs_mul, abs_of_nonneg (rDisc_nonneg_34a x)]
        refine (mul_le_of_le_one_left (abs_nonneg _) (rDisc_le_one_34a x)).trans ?_
        unfold extCut
        split_ifs
        · unfold syrRecipDiff
          simp only [h1.1, ↓reduceIte, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) x)]
          rw [div_eq_mul_inv, mul_one_div, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_right (abs_syrDiff_le n x) (Nat.cast_nonneg x)
        · simp
      · exfalso; exact h2 ⟨h1.1, h1.2, by omega⟩
      · positivity
      · simp
    have hsum_orig : Summable (fun x : ℕ =>
        if x % 2 = 1 ∧ syr x = y then rDisc x * extCut n x else 0) := by
      refine Summable.of_norm ?_
      refine hsum_abs.congr fun x => ?_
      dsimp only [gAbs]
      split_ifs <;> simp [Real.norm_eq_abs]
    have habs_le : |∑' x : ℕ, if x % 2 = 1 ∧ syr x = y then rDisc x * extCut n x else 0| ≤
        ∑' x : ℕ, gAbs x := by
      have h1 := norm_tsum_le_tsum_norm hsum_orig.norm
      simpa only [gAbs, Real.norm_eq_abs, apply_ite abs, abs_zero] using h1
    have hsplit_B : (∑' x : ℕ, gAbs x) =
        (∑ x ∈ Finset.range B, gAbs x) + ∑' k : ℕ, gAbs (k + B) := by
      rw [← hsum_abs.sum_add_tsum_nat_add B]
    have hhead : (∑ x ∈ Finset.range B, gAbs x) ≤
        ∑ x ∈ Finset.Ico (3 ^ n) B, if x % 2 = 1 ∧ syr x = y then |syrDiff n x| / (x : ℝ) else 0 := by
      have hsub : Finset.Ico (3 ^ n) B ⊆ Finset.range B := fun x hx =>
        Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
      rw [← Finset.sum_subset hsub (fun x hx hnot => ?_)]
      · refine Finset.sum_le_sum fun x hx => ?_
        have hxge : 3 ^ n ≤ x := (Finset.mem_Ico.mp hx).1
        dsimp only [gAbs]
        split_ifs with h
        · rw [abs_mul, abs_of_nonneg (rDisc_nonneg_34a x)]
          refine (mul_le_of_le_one_left (abs_nonneg _) (rDisc_le_one_34a x)).trans ?_
          simp [extCut, hxge, syrRecipDiff, h.1, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) x)]
        · exact le_rfl
      · rw [Finset.mem_range] at hx
        rw [Finset.mem_Ico] at hnot
        have hlt : ¬ 3 ^ n ≤ x := by omega
        dsimp only [gAbs]
        split_ifs <;> simp [extCut, hlt]
    have htail_le : (∑' k : ℕ, gAbs (k + B)) ≤ (3 * (2 : ℝ) ^ n) * (2 / (B : ℝ)) := by
      have hpt_t := preimage_reciprocal_tail_le (y := y) (B := B) hyodd hB
      have hsum_t : Summable gTail := hpt_t.1
      have hshift : (∑' k : ℕ, gTail (k + B)) = ∑' x : ℕ, gTail x := by
        have h0 : ∑ x ∈ Finset.range B, gTail x = 0 :=
          Finset.sum_eq_zero fun x hx => by
            rw [Finset.mem_range] at hx; dsimp only [gTail]; simp [show ¬ B ≤ x by omega]
        rw [← hsum_t.sum_add_tsum_nat_add B, h0, zero_add]
      have hsum_t_shift : Summable (fun k : ℕ => gTail (k + B)) :=
        (summable_nat_add_iff B).mpr hsum_t
      have hsum_lhs : Summable (fun k : ℕ => gAbs (k + B)) :=
        (summable_nat_add_iff B).mpr hsum_abs
      calc (∑' k : ℕ, gAbs (k + B))
          ≤ ∑' k : ℕ, (3 * (2 : ℝ) ^ n) * gTail (k + B) := by
            refine hsum_lhs.tsum_le_tsum (fun k => ?_) (hsum_t_shift.mul_left _)
            dsimp only [gAbs, gTail]
            have hkB : B ≤ k + B := Nat.le_add_left B k
            split_ifs with h1 h2
            · rw [abs_mul, abs_of_nonneg (rDisc_nonneg_34a _)]
              refine (mul_le_of_le_one_left (abs_nonneg _) (rDisc_le_one_34a _)).trans ?_
              unfold extCut
              split_ifs
              · unfold syrRecipDiff
                simp only [h1.1, ↓reduceIte, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
                rw [mul_one_div]
                exact div_le_div_of_nonneg_right (abs_syrDiff_le n _) (Nat.cast_nonneg _)
              · simp; positivity
            · exfalso; exact h2 ⟨h1.1, h1.2, hkB⟩
            · positivity
            · simp
        _ = (3 * (2 : ℝ) ^ n) * ∑' x : ℕ, gTail x := by rw [tsum_mul_left, hshift]
        _ ≤ (3 * (2 : ℝ) ^ n) * (2 / (B : ℝ)) := mul_le_mul_of_nonneg_left hpt_t.2 (by positivity)
    linarith [habs_le, hsplit_B, hhead, htail_le]
  · rw [locSource_eq_zero_of_even hyodd, abs_zero]
    have h1 : 0 ≤ ∑ x ∈ Finset.Ico (3 ^ n) B,
        if x % 2 = 1 ∧ syr x = y then |syrDiff n x| / (x : ℝ) else 0 :=
      Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
    have h2 : 0 ≤ (3 * (2 : ℝ) ^ n) * (2 / (B : ℝ)) := by positivity
    linarith

/-- **Pillar 1.1 (`source_l1_summable`):** The localized sources `D_n` are absolutely summable in `ℓ^1`:
`∑_{n ≥ 0} ‖D_n‖₁ < ∞`, using Wave 6B's `tao_prop_1_14` on `[3^n, 3^{4(n+1)})` and the
reciprocal overshooting tail above `3^{4(n+1)}`. -/
theorem source_l1_summable :
    Summable (fun n : ℕ => ∑ y ∈ Finset.range (3 ^ (n + 1)), |locSource n y|) := by
  obtain ⟨C, hC_pos, htao⟩ := Collatz.Wave6.FineScale.tao_prop_1_14 3 (by norm_num)
  -- Bound `∑_{y < 3^(n+1)} |D_n y|` for every `n ≥ 1` by `24 * C / n^2 + 2 * (2 / 27)^n`
  have hbound : ∀ n : ℕ, 1 ≤ n →
      ∑ y ∈ Finset.range (3 ^ (n + 1)), |locSource n y| ≤
        24 * C / (n : ℝ) ^ 2 + 2 * (2 / 27 : ℝ) ^ n := by
    intro n hn
    set B := 3 ^ (4 * (n + 1))
    have hB_pos : 1 ≤ B := Nat.one_le_pow _ _ (by decide)
    -- Step 1: Bound `|D_n y|` for each `y < 3^(n+1)` by splitting `x < B` vs `x ≥ B`
    have hpt : ∀ y ∈ Finset.range (3 ^ (n + 1)),
        |locSource n y| ≤
          (∑ x ∈ Finset.Ico (3 ^ n) B,
            if x % 2 = 1 ∧ syr x = y then |syrDiff n x| / (x : ℝ) else 0) +
          (3 * (2 : ℝ) ^ n) * (2 / (B : ℝ)) := fun y hy =>
      abs_locSource_le_split n y B (Finset.mem_range.mp hy) hB_pos
    -- Step 2: Sum over `y ∈ Finset.range (3^(n+1))`
    have hsum_y : ∑ y ∈ Finset.range (3 ^ (n + 1)), |locSource n y| ≤
        (∑ x ∈ Finset.Ico (3 ^ n) B, |syrDiff n x| / (x : ℝ)) +
        ((3 ^ (n + 1) : ℕ) : ℝ) * ((3 * (2 : ℝ) ^ n) * (2 / (B : ℝ))) := by
      calc ∑ y ∈ Finset.range (3 ^ (n + 1)), |locSource n y|
          ≤ ∑ y ∈ Finset.range (3 ^ (n + 1)),
              ((∑ x ∈ Finset.Ico (3 ^ n) B, if x % 2 = 1 ∧ syr x = y then |syrDiff n x| / (x : ℝ) else 0) +
                (3 * (2 : ℝ) ^ n) * (2 / (B : ℝ))) := Finset.sum_le_sum hpt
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
                  (if x % 2 = 1 ∧ syr x = y then |syrDiff n x| / (x : ℝ) else 0) = 0 := by
                refine Finset.sum_eq_zero fun y hy => ?_
                rw [Finset.mem_range] at hy
                split_ifs with h
                · exfalso; exact hcond ⟨h.1, by omega⟩
                · rfl
              rw [h0]; positivity
    -- Step 3: Bound moderate sum `∑_{x ∈ Ico (3^n) B} |Δ_n x| / x` by `24 * C / n^2`
    have hmod_le : ∑ x ∈ Finset.Ico (3 ^ n) B, |syrDiff n x| / (x : ℝ) ≤ 24 * C / (n : ℝ) ^ 2 := by
      set P := 3 ^ (n + 1)
      set M := 3 * (n + 1)
      have hB_eq : B = 3 ^ M * P := by
        dsimp only [B, M, P]; rw [← pow_add]; congr 1; omega
      have h3n_le_P : 3 ^ n ≤ P := Nat.pow_le_pow_right (by decide) (by omega)
      have hP_le_B : P ≤ B := by
        dsimp only [P, B]; exact Nat.pow_le_pow_right (by decide) (by omega)
      rw [← Finset.sum_Ico_consecutive _ h3n_le_P hP_le_B]
      -- First partial block `[3^n, P)`
      have hpart1 : ∑ x ∈ Finset.Ico (3 ^ n) P, |syrDiff n x| / (x : ℝ) ≤
          3 * ((∑ r : ZMod P, |syrDiff n r.val|) / (P : ℝ)) := by
        have hsub : Finset.Ico (3 ^ n) P ⊆ Finset.Ico (0 * P) ((0 + 1) * P) := by
          intro x hx; simp only [Finset.mem_Ico, zero_mul, zero_add, one_mul] at hx ⊢; exact ⟨Nat.zero_le _, hx.2⟩
        calc ∑ x ∈ Finset.Ico (3 ^ n) P, |syrDiff n x| / (x : ℝ)
            ≤ ∑ x ∈ Finset.Ico (3 ^ n) P, |syrDiff n x| / ((3 ^ n : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun x hx => ?_
              rw [Finset.mem_Ico] at hx
              exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by exact_mod_cast hx.1)
          _ ≤ ∑ x ∈ Finset.Ico (0 * P) ((0 + 1) * P), |syrDiff n x| / ((3 ^ n : ℕ) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = (∑ r : ZMod P, |syrDiff n r.val|) / ((3 ^ n : ℕ) : ℝ) := by
              rw [← Finset.sum_div, block_sum_abs_syrDiff n 0]
          _ = 3 * ((∑ r : ZMod P, |syrDiff n r.val|) / (P : ℝ)) := by
              have hP_cast : (P : ℝ) = ((3 ^ n : ℕ) : ℝ) * 3 := by dsimp only [P]; push_cast; rw [pow_succ]
              rw [hP_cast]; field_simp
      -- Full blocks `[k * P, (k + 1) * P)` for `1 ≤ k < 3^M`
      have hpart2 : ∑ x ∈ Finset.Ico P B, |syrDiff n x| / (x : ℝ) ≤
          (3 * (M : ℝ)) * ((∑ r : ZMod P, |syrDiff n r.val|) / (P : ℝ)) := by
        -- Partition `Ico P B` into `k ∈ Ico 1 (3^M)` blocks
        have hbi_sum : ∑ x ∈ Finset.Ico P B, |syrDiff n x| / (x : ℝ) =
            ∑ k ∈ Finset.Ico (1 : ℕ) (3 ^ M),
              ∑ x ∈ Finset.Ico (k * P) ((k + 1) * P), |syrDiff n x| / (x : ℝ) := by
          have hP_pos : 0 < P := by positivity
          have hgen : ∀ K : ℕ, 1 ≤ K →
              ∑ x ∈ Finset.Ico P (K * P), |syrDiff n x| / (x : ℝ) =
              ∑ k ∈ Finset.Ico (1 : ℕ) K, ∑ x ∈ Finset.Ico (k * P) ((k + 1) * P), |syrDiff n x| / (x : ℝ) := by
            intro K hK
            induction K with
            | zero => omega
            | succ K ih =>
              by_cases hK1 : K = 0
              · subst hK1; simp
              · have hKge : 1 ≤ K := by omega
                rw [Finset.sum_Ico_succ_top hKge, ← ih hKge]
                rw [Finset.sum_Ico_consecutive _ (by nlinarith) (by nlinarith)]
          rw [hB_eq]
          exact hgen (3 ^ M) (Nat.one_le_pow _ _ (by decide))
        rw [hbi_sum]
        calc ∑ k ∈ Finset.Ico (1 : ℕ) (3 ^ M), ∑ x ∈ Finset.Ico (k * P) ((k + 1) * P), |syrDiff n x| / (x : ℝ)
            ≤ ∑ k ∈ Finset.Ico (1 : ℕ) (3 ^ M),
                ((1 : ℝ) / (k : ℝ)) * ((∑ r : ZMod P, |syrDiff n r.val|) / (P : ℝ)) := by
              refine Finset.sum_le_sum fun k hk => ?_
              rw [Finset.mem_Ico] at hk
              have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
              have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
              calc ∑ x ∈ Finset.Ico (k * P) ((k + 1) * P), |syrDiff n x| / (x : ℝ)
                  ≤ ∑ x ∈ Finset.Ico (k * P) ((k + 1) * P), |syrDiff n x| / ((k * P : ℕ) : ℝ) := by
                    refine Finset.sum_le_sum fun x hx => ?_
                    rw [Finset.mem_Ico] at hx
                    have hkP_pos : (0 : ℝ) < ((k * P : ℕ) : ℝ) := by push_cast; positivity
                    exact div_le_div_of_nonneg_left (abs_nonneg _) hkP_pos (by exact_mod_cast hx.1)
                _ = (∑ r : ZMod P, |syrDiff n r.val|) / ((k * P : ℕ) : ℝ) := by
                    rw [← Finset.sum_div, block_sum_abs_syrDiff n k]
                _ = ((1 : ℝ) / (k : ℝ)) * ((∑ r : ZMod P, |syrDiff n r.val|) / (P : ℝ)) := by
                    push_cast; field_simp
          _ = (∑ k ∈ Finset.Ico (1 : ℕ) (3 ^ M), (1 : ℝ) / (k : ℝ)) *
                ((∑ r : ZMod P, |syrDiff n r.val|) / (P : ℝ)) := by
              rw [← Finset.sum_mul]
          _ ≤ (3 * (M : ℝ)) * ((∑ r : ZMod P, |syrDiff n r.val|) / (P : ℝ)) :=
              mul_le_mul_of_nonneg_right (harmonic_three_pow_le M) (by positivity)
      have hhaar_le : (∑ r : ZMod P, |syrDiff n r.val|) / (P : ℝ) ≤ C * (n : ℝ) ^ (-(3 : ℝ)) := by
        have h1 := haar_abs_syrDiff_eq n
        have h2 := htao n 1 hn
        dsimp only [P]
        push_cast
        rw [h1]
        exact h2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hrpow : (n : ℝ) ^ (-(3 : ℝ)) = 1 / (n : ℝ) ^ 3 := by
        rw [Real.rpow_neg hn_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
      have hfactor : (3 : ℝ) + 3 * (M : ℝ) ≤ 24 * (n : ℝ) := by
        dsimp only [M]; push_cast
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      calc ∑ x ∈ Finset.Ico (3 ^ n) P, |syrDiff n x| / (x : ℝ) +
            ∑ x ∈ Finset.Ico P B, |syrDiff n x| / (x : ℝ)
          ≤ (3 + 3 * (M : ℝ)) * ((∑ r : ZMod P, |syrDiff n r.val|) / (P : ℝ)) := by linarith [hpart1, hpart2]
        _ ≤ (24 * (n : ℝ)) * (C * (1 / (n : ℝ) ^ 3)) := by
            rw [← hrpow]
            exact mul_le_mul hfactor hhaar_le (by positivity) (by positivity)
        _ = 24 * C / (n : ℝ) ^ 2 := by field_simp
    -- Step 4: Bound overshooting term `3^(n+1) * 3 * 2^n * 2 / 3^(4(n+1)) ≤ 2 * (2 / 27)^n`
    have hover_le : ((3 ^ (n + 1) : ℕ) : ℝ) * ((3 * (2 : ℝ) ^ n) * (2 / (B : ℝ))) ≤
        2 * (2 / 27 : ℝ) ^ n := by
      dsimp only [B]
      push_cast
      have hpow : (3 : ℝ) ^ (4 * (n + 1)) = (3 : ℝ) ^ (n + 1) * (27 : ℝ) * (27 : ℝ) ^ n := by
        have h27 : (27 : ℝ) = 3 ^ 3 := by norm_num
        rw [h27, ← pow_mul, ← pow_add, ← pow_add]
        congr 1; omega
      rw [hpow, div_pow]
      have h3ne : (3 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      have h27ne : (27 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [h3ne, h27ne]
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
    linarith [hsum_y, hmod_le, hover_le]
  -- Deduce summability by comparison with `24 * C / n^2 + 2 * (2 / 27)^n` on `n ≥ 1`
  rw [← summable_nat_add_iff 1]
  have hmaj : Summable (fun k : ℕ => 24 * C / ((k + 1 : ℕ) : ℝ) ^ 2 + 2 * (2 / 27 : ℝ) ^ (k + 1)) := by
    refine Summable.add ?_ ?_
    · have := summable_inv_sq_34a.mul_left (24 * C)
      refine this.congr fun k => by ring
    · have := (summable_geometric_of_lt_one (r := (2 / 27 : ℝ)) (by norm_num) (by norm_num)).mul_left (2 * (2 / 27 : ℝ))
      refine this.congr fun k => by rw [pow_succ']; ring
  refine hmaj.of_nonneg_of_le (fun k => Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun k => ?_)
  exact hbound (k + 1) (by omega)

/-- **Pillar 1.2 (`exterior_l2_decay`):** The exterior cut `E_n` decays geometrically in `ℓ^2`:
`∑' y, (E_n y)^2 ≤ 24 * (2 / 3)^n` for every `n : ℕ`. -/
theorem exterior_l2_decay (n : ℕ) :
    Summable (fun y : ℕ => (extCut n y) ^ 2) ∧
    (∑' y : ℕ, (extCut n y) ^ 2) ≤ 24 * (2 / 3 : ℝ) ^ n := by
  -- First prove summability by comparison with `(3 * 2^n)^2 / y^2`
  have hsum_sq : Summable (fun y : ℕ => (extCut n y) ^ 2) := by
    rw [← summable_nat_add_iff 1]
    refine (summable_inv_sq_34a.mul_left ((3 * (2 : ℝ) ^ n) ^ 2)).of_nonneg_of_le
      (fun k => sq_nonneg _) (fun k => ?_)
    unfold extCut
    split_ifs
    · unfold syrRecipDiff
      split_ifs
      · rw [div_pow, mul_one_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have h := abs_syrDiff_le n (k + 1)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
      · simp; positivity
    · simp; positivity
  refine ⟨hsum_sq, ?_⟩
  -- Bound every partial sum `∑_{y < K} (E_n y)^2 ≤ 24 * (2/3)^n`
  refine Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) fun K => ?_
  -- Enlarge `Finset.range K` to `(M + 1) * P` where `P = 3^(n + 1)`
  set P := 3 ^ (n + 1)
  have hP_pos : 0 < P := by positivity
  set M := K / P + 1
  have hK_le : K ≤ (M + 1) * P := by
    have : K < (K / P + 1) * P := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hP_pos
    dsimp only [M]; nlinarith
  have h1 : ∑ y ∈ Finset.range K, (extCut n y) ^ 2 ≤
      ∑ y ∈ Finset.Ico (3 ^ n) ((M + 1) * P), (3 * (2 : ℝ) ^ n) * (|syrDiff n y| / (y : ℝ) ^ 2) := by
    have hsub1 : Finset.range K ⊆ Finset.range ((M + 1) * P) := Finset.range_mono hK_le
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => sq_nonneg _)).trans ?_
    have hsub2 : Finset.Ico (3 ^ n) ((M + 1) * P) ⊆ Finset.range ((M + 1) * P) := fun y hy =>
      Finset.mem_range.mpr (Finset.mem_Ico.mp hy).2
    rw [← Finset.sum_subset hsub2 (fun y hy hnot => ?_)]
    · refine Finset.sum_le_sum fun y hy => ?_
      have hyge : 3 ^ n ≤ y := (Finset.mem_Ico.mp hy).1
      unfold extCut
      simp only [hyge, ↓reduceIte]
      unfold syrRecipDiff
      split_ifs
      · rw [div_pow, mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_right (abs_syrDiff_le n y) (abs_nonneg _)
      · simp; positivity
    · rw [Finset.mem_range] at hy; rw [Finset.mem_Ico] at hnot
      have hlt : ¬ 3 ^ n ≤ y := by omega
      simp [extCut, hlt]
  have h3n_le_P : 3 ^ n ≤ P := Nat.pow_le_pow_right (by decide) (by omega)
  have hP_le_MP : P ≤ (M + 1) * P := Nat.le_mul_of_pos_left P (Nat.succ_pos M)
  have h2 : ∑ y ∈ Finset.Ico (3 ^ n) ((M + 1) * P), |syrDiff n y| / (y : ℝ) ^ 2 ≤
      8 / (3 : ℝ) ^ n := by
    rw [← Finset.sum_Ico_consecutive _ h3n_le_P hP_le_MP]
    -- Part 1: `[3^n, P)`
    have hp1 : ∑ y ∈ Finset.Ico (3 ^ n) P, |syrDiff n y| / (y : ℝ) ^ 2 ≤ 6 / (3 : ℝ) ^ n := by
      have hsub : Finset.Ico (3 ^ n) P ⊆ Finset.Ico (0 * P) ((0 + 1) * P) := by
        intro x hx; simp only [Finset.mem_Ico, zero_mul, zero_add, one_mul] at hx ⊢; exact ⟨Nat.zero_le _, hx.2⟩
      calc ∑ y ∈ Finset.Ico (3 ^ n) P, |syrDiff n y| / (y : ℝ) ^ 2
          ≤ ∑ y ∈ Finset.Ico (3 ^ n) P, |syrDiff n y| / ((3 ^ n : ℕ) : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun y hy => ?_
            rw [Finset.mem_Ico] at hy
            exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
              (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hy.1) 2)
        _ ≤ ∑ y ∈ Finset.Ico (0 * P) ((0 + 1) * P), |syrDiff n y| / ((3 ^ n : ℕ) : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = (∑ r : ZMod P, |syrDiff n r.val|) / ((3 ^ n : ℕ) : ℝ) ^ 2 := by
            rw [← Finset.sum_div, block_sum_abs_syrDiff n 0]
        _ ≤ (2 * (3 : ℝ) ^ (n + 1)) / ((3 ^ n : ℕ) : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (sum_abs_syrDiff_le n) (by positivity)
        _ = 6 / (3 : ℝ) ^ n := by
            push_cast; rw [pow_succ, sq]; field_simp; ring
    -- Part 2: `[P, (M + 1) * P)`
    have hp2 : ∑ y ∈ Finset.Ico P ((M + 1) * P), |syrDiff n y| / (y : ℝ) ^ 2 ≤ 2 / (3 : ℝ) ^ n := by
      have hpart : ∀ J : ℕ, 1 ≤ J →
          ∑ y ∈ Finset.Ico P (J * P), |syrDiff n y| / (y : ℝ) ^ 2 =
          ∑ k ∈ Finset.Ico 1 J, ∑ y ∈ Finset.Ico (k * P) ((k + 1) * P), |syrDiff n y| / (y : ℝ) ^ 2 := by
        intro J hJ
        induction J with
        | zero => omega
        | succ J ih =>
          by_cases hJ0 : J = 0
          · subst hJ0; simp
          · have hJ1 : 1 ≤ J := by omega
            have h1 : P ≤ J * P := Nat.le_mul_of_pos_left P (by omega)
            have h2' : J * P ≤ (J + 1) * P := Nat.mul_le_mul_right P (by omega)
            rw [Finset.sum_Ico_succ_top hJ1, ← ih hJ1, Finset.sum_Ico_consecutive _ h1 h2']
      rw [hpart (M + 1) (Nat.succ_pos M)]
      have hP_posR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos
      calc ∑ k ∈ Finset.Ico 1 (M + 1), ∑ y ∈ Finset.Ico (k * P) ((k + 1) * P), |syrDiff n y| / (y : ℝ) ^ 2
          ≤ ∑ k ∈ Finset.Ico 1 (M + 1), (2 / (P : ℝ)) * (1 / (k : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_Ico] at hk
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
            calc ∑ y ∈ Finset.Ico (k * P) ((k + 1) * P), |syrDiff n y| / (y : ℝ) ^ 2
                ≤ ∑ y ∈ Finset.Ico (k * P) ((k + 1) * P), |syrDiff n y| / ((k * P : ℕ) : ℝ) ^ 2 := by
                  refine Finset.sum_le_sum fun y hy => ?_
                  rw [Finset.mem_Ico] at hy
                  have hkP_pos : (0 : ℝ) < ((k * P : ℕ) : ℝ) := by push_cast; positivity
                  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
                    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hy.1) 2)
              _ = (∑ r : ZMod P, |syrDiff n r.val|) / ((k * P : ℕ) : ℝ) ^ 2 := by
                  rw [← Finset.sum_div, block_sum_abs_syrDiff n k]
              _ ≤ (2 * (3 : ℝ) ^ (n + 1)) / ((k * P : ℕ) : ℝ) ^ 2 :=
                  div_le_div_of_nonneg_right (sum_abs_syrDiff_le n) (by positivity)
              _ = (2 / (P : ℝ)) * (1 / (k : ℝ) ^ 2) := by
                  dsimp only [P]; push_cast; field_simp
        _ = (2 / (P : ℝ)) * ∑ k ∈ Finset.range M, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_nbij (fun k => k - 1)
              (fun k hk => Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hk; omega))
              (fun k₁ hk₁ k₂ hk₂ h => by
                simp only [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂
                dsimp only at h
                omega)
              (fun j hj => by
                simp only [Finset.mem_coe, Finset.mem_range] at hj
                exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩)
              (fun k hk => by rw [Finset.mem_Ico] at hk; rw [show k - 1 + 1 = k by omega])
        _ ≤ (2 / (P : ℝ)) * 2 := mul_le_mul_of_nonneg_left (inv_sq_sum_le_two_34a M) (by positivity)
        _ ≤ 2 / (3 : ℝ) ^ n := by
            dsimp only [P]; push_cast; rw [pow_succ]
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith [show (0 : ℝ) < (3 : ℝ) ^ n by positivity]
    calc ∑ y ∈ Finset.Ico (3 ^ n) P, |syrDiff n y| / (y : ℝ) ^ 2 +
          ∑ y ∈ Finset.Ico P ((M + 1) * P), |syrDiff n y| / (y : ℝ) ^ 2
        ≤ 6 / (3 : ℝ) ^ n + 2 / (3 : ℝ) ^ n := add_le_add hp1 hp2
      _ = 8 / (3 : ℝ) ^ n := by ring
  calc ∑ y ∈ Finset.range K, (extCut n y) ^ 2
      ≤ ∑ y ∈ Finset.Ico (3 ^ n) ((M + 1) * P), (3 * (2 : ℝ) ^ n) * (|syrDiff n y| / (y : ℝ) ^ 2) := h1
    _ = (3 * (2 : ℝ) ^ n) * ∑ y ∈ Finset.Ico (3 ^ n) ((M + 1) * P), |syrDiff n y| / (y : ℝ) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ (3 * (2 : ℝ) ^ n) * (8 / (3 : ℝ) ^ n) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 24 * (2 / 3 : ℝ) ^ n := by rw [div_pow]; ring

end DensityTransferAndLocalization

/-! ## Section 2: Unconditional Uniform Atom Floor (`β > 0`) & Theorem 1 (Pointwise Absolute Convergence) -/

section UniformAtomFloorAndPointwiseConvergence

open Collatz.Wave32.SuperpolynomialKrasikovAndCoalescence
  (goodBlock mem_goodBlock wordShell mem_wordShell shellProb shellProb_nonneg shellProb_summable
   shellProb_tsum_eq_one shellProb_lower_tail_nine_fifths shellProb_upper_tail_three
   realBackOffset realBackOffset_nonneg realBackOffset_append realBackOffset_shell_first_moment
   wordWeight wordWeight_nonneg wordWeight_append wordAffine wordTransport wordTransport_nonneg
   wordTransport_sub wordTransport_sum wordTransport_mean wordTransport_lift wordTransport_comp
   grouped_transport_sup_bound haarMean haarMean_sub haarMean_sum haarMean_nonneg
   coarseProjLe coarseProjLe_comp coarseProjLe_val_cast jointDensity jointDensity_nonneg
   jointDensity_expand two_mul_inv_zmod_three_pow backPoint backPoint_cons)

/-- Projective fiber-average identity: `syrDensityMod m y` is the average of `syrDensityMod (m + d)`
over the `3^d` lifts of `y`. -/
private theorem syrDensityMod_proj_sum (m d : ℕ) (y : ZMod (3 ^ m)) :
    (∑ x : ZMod (3 ^ (m + d)), if Collatz.Wave6.FineScale.coarseProj m d x = y then syrDensityMod (m + d) x else 0) =
      (3 : ℝ) ^ d * syrDensityMod m y := by
  induction d with
  | zero =>
    have h0 : ∀ x : ZMod (3 ^ (m + 0)), Collatz.Wave6.FineScale.coarseProj m 0 x = x := fun x => by
      unfold Collatz.Wave6.FineScale.coarseProj
      conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_zmod_val]
    simp_rw [h0]
    simp
  | succ d ih =>
    have hcomp : ∀ x : ZMod (3 ^ (m + (d + 1))),
        Collatz.Wave6.FineScale.coarseProj m (d + 1) x =
        Collatz.Wave6.FineScale.coarseProj m d (Collatz.Theory.syrProj (m + d) x) := fun x => by
      unfold Collatz.Wave6.FineScale.coarseProj Collatz.Theory.syrProj
      conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
      conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]
    simp_rw [hcomp]
    have hfib_rew : (∑ x : ZMod (3 ^ (m + (d + 1))),
        if Collatz.Wave6.FineScale.coarseProj m d (Collatz.Theory.syrProj (m + d) x) = y
        then syrDensityMod (m + (d + 1)) x else 0) =
        ∑ z : ZMod (3 ^ (m + d)),
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + (d + 1))) => Collatz.Theory.syrProj (m + d) x = z),
            if Collatz.Wave6.FineScale.coarseProj m d (Collatz.Theory.syrProj (m + d) x) = y
            then syrDensityMod (m + (d + 1)) x else 0 := by
      exact (Finset.sum_fiberwise Finset.univ (fun x : ZMod (3 ^ (m + (d + 1))) => Collatz.Theory.syrProj (m + d) x) _).symm
    rw [hfib_rew]
    have hfib : ∀ z : ZMod (3 ^ (m + d)),
        (∑ x ∈ Finset.univ.filter (fun x => Collatz.Theory.syrProj (m + d) x = z),
          if Collatz.Wave6.FineScale.coarseProj m d (Collatz.Theory.syrProj (m + d) x) = y
          then syrDensityMod (m + (d + 1)) x else 0) =
        3 * (if Collatz.Wave6.FineScale.coarseProj m d z = y then syrDensityMod (m + d) z else 0) := by
      intro z
      have hcongr : ∀ x ∈ Finset.univ.filter (fun x => Collatz.Theory.syrProj (m + d) x = z),
          (if Collatz.Wave6.FineScale.coarseProj m d (Collatz.Theory.syrProj (m + d) x) = y
            then syrDensityMod (m + (d + 1)) x else 0) =
          (if Collatz.Wave6.FineScale.coarseProj m d z = y
            then syrDensityMod (m + (d + 1)) x else 0) := fun x hx => by
        rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl hcongr]
      split_ifs with hzy
      · unfold syrDensityMod
        rw [← Finset.mul_sum]
        have h3 : (3 : ℝ) ^ (m + (d + 1)) = 3 * (3 : ℝ) ^ (m + d) := by
          rw [← Nat.add_assoc, pow_succ']
        rw [h3, mul_assoc]
        have hproj := Collatz.Theory.syrLaw_proj (m + d) z
        rw [← Finset.sum_filter] at hproj
        exact congrArg (fun t => (3 : ℝ) * ((3 : ℝ) ^ (m + d) * t)) hproj
      · simp
    have hsum_eq :
        (∑ z : ZMod (3 ^ (m + d)),
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + (d + 1))) => Collatz.Theory.syrProj (m + d) x = z),
            if Collatz.Wave6.FineScale.coarseProj m d (Collatz.Theory.syrProj (m + d) x) = y
            then syrDensityMod (m + (d + 1)) x else 0) =
        ∑ z : ZMod (3 ^ (m + d)),
          3 * (if Collatz.Wave6.FineScale.coarseProj m d z = y then syrDensityMod (m + d) z else 0) :=
      Finset.sum_congr rfl fun z _ => hfib z
    rw [hsum_eq, ← Finset.mul_sum, ih, pow_succ']; ring

/-- If `syrDensityMod N ≥ β` on all units `3 ∤ x.val` at some `N ≥ n ≥ 1`, then `syrDensityMod n ≥ β`
on all units `3 ∤ y.val` by projectivity. -/
private theorem syrDensityMod_ge_of_higher {n N : ℕ} (hn : 1 ≤ n) (hN : n ≤ N) {β : ℝ}
    (hhigh : ∀ x : ZMod (3 ^ N), ¬ 3 ∣ x.val → β ≤ syrDensityMod N x) :
    ∀ y : ZMod (3 ^ n), ¬ 3 ∣ y.val → β ≤ syrDensityMod n y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  intro y hy
  have hps := syrDensityMod_proj_sum n d y
  -- Every `x` in the fiber above `y` also satisfies `¬ 3 ∣ x.val`
  have hfib_card : (Finset.univ.filter (fun x : ZMod (3 ^ (n + d)) =>
      Collatz.Wave6.FineScale.coarseProj n d x = y)).card = 3 ^ d := by
    have hbi : Finset.univ.filter (fun x : ZMod (3 ^ (n + d)) =>
        Collatz.Wave6.FineScale.coarseProj n d x = y) =
        (Finset.range (3 ^ d)).image (fun t => ((y.val + t * 3 ^ n : ℕ) : ZMod (3 ^ (n + d)))) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hx
        have hmod : x.val % 3 ^ n = y.val := by
          have h1 : (x.val : ZMod (3 ^ n)) = y := by
            rw [← hx]; unfold Collatz.Wave6.FineScale.coarseProj
            conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
          have hv := congrArg ZMod.val h1
          rw [ZMod.val_natCast] at hv; exact hv
        have hx_lt : x.val < 3 ^ d * 3 ^ n :=
          lt_of_lt_of_eq x.val_lt (by rw [pow_add, mul_comm])
        refine ⟨x.val / 3 ^ n, (Nat.div_lt_iff_lt_mul (by positivity)).mpr hx_lt, ?_⟩
        have hdm := Nat.mod_add_div x.val (3 ^ n)
        rw [hmod, mul_comm (3 ^ n)] at hdm
        rw [hdm, ZMod.natCast_zmod_val]
      · rintro ⟨t, _, rfl⟩
        unfold Collatz.Wave6.FineScale.coarseProj
        rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
          ZMod.natCast_zmod_val]
    rw [hbi, Finset.card_image_of_injOn, Finset.card_range]
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
    have hy_lt : y.val < 3 ^ n := y.val_lt
    have hv := congrArg ZMod.val heq
    have hlt1 : y.val + t₁ * 3 ^ n < 3 ^ (n + d) := by
      rw [pow_add, mul_comm]; nlinarith
    have hlt2 : y.val + t₂ * 3 ^ n < 3 ^ (n + d) := by
      rw [pow_add, mul_comm]; nlinarith
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    have h3n : 0 < 3 ^ n := by positivity
    nlinarith
  have hge : (3 : ℝ) ^ d * β ≤ (3 : ℝ) ^ d * syrDensityMod n y := by
    rw [← hps, ← Finset.sum_filter]
    calc (3 : ℝ) ^ d * β
        = ∑ _x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (n + d)) =>
            Collatz.Wave6.FineScale.coarseProj n d x = y), β := by
          rw [Finset.sum_const, hfib_card, nsmul_eq_mul]; push_cast; rfl
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (n + d)) =>
            Collatz.Wave6.FineScale.coarseProj n d x = y), syrDensityMod (n + d) x := by
          refine Finset.sum_le_sum fun x hx => hhigh x ?_
          intro hd3
          apply hy
          have hmod : x.val % 3 ^ n = y.val := by
            have h1 : (x.val : ZMod (3 ^ n)) = y := by
              rw [← (Finset.mem_filter.mp hx).2]
              unfold Collatz.Wave6.FineScale.coarseProj
              conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
            have hv := congrArg ZMod.val h1
            rw [ZMod.val_natCast] at hv; exact hv
          rw [← hmod]
          exact (Nat.dvd_mod_iff (dvd_pow_self 3 (by omega))).mpr hd3
  exact le_of_mul_le_mul_left hge (by positivity)

/-- One-step `wordTransport 1 q [a]` matches the `a`-th term of `syrDensity_step_exp`. -/
private theorem wordTransport_singleton_eq (q a : ℕ) (ha : 1 ≤ a) (f : ZMod (3 ^ q) → ℝ)
    {y : ℕ} (hy : y % 2 = 1) :
    wordTransport 1 q [a] f (y : ZMod (3 ^ (1 + q))) =
      if (2 ^ a * y) % 3 = 1 then
        (3 / (2 : ℝ) ^ a) * f (((2 ^ a * y - 1) / 3 : ℕ) : ZMod (3 ^ q))
      else 0 := by
  unfold wordTransport
  have hwt : wordWeight [a] = 3 / (2 : ℝ) ^ a := by
    unfold wordWeight; simp [div_eq_mul_inv]
  have haff : ∀ z : ZMod (3 ^ q),
      wordAffine 1 q [a] z = (y : ZMod (3 ^ (1 + q))) ↔
      (3 * (z.val : ZMod (3 ^ (1 + q))) + 1 = (2 : ZMod (3 ^ (1 + q))) ^ a * (y : ZMod (3 ^ (1 + q)))) := by
    intro z
    unfold wordAffine
    rw [backPoint_cons, Collatz.Wave32.SuperpolynomialKrasikovAndCoalescence.backPoint_nil]
    simp only [List.sum_cons, List.sum_nil, add_zero, pow_one, mul_zero, zero_add, mul_one]
    have hfac : ((2 : ZMod (3 ^ (1 + q)))⁻¹) ^ a + 3 * ((2 : ZMod (3 ^ (1 + q)))⁻¹) ^ a * (z.val : ZMod (3 ^ (1 + q))) =
        ((2 : ZMod (3 ^ (1 + q)))⁻¹) ^ a * (3 * (z.val : ZMod (3 ^ (1 + q))) + 1) := by ring
    rw [hfac]
    have hc : (2 : ZMod (3 ^ (1 + q))) ^ a * ((2 : ZMod (3 ^ (1 + q)))⁻¹) ^ a = 1 := by
      rw [← mul_pow, two_mul_inv_zmod_three_pow, one_pow]
    have hc' : ((2 : ZMod (3 ^ (1 + q)))⁻¹) ^ a * (2 : ZMod (3 ^ (1 + q))) ^ a = 1 := by
      rw [mul_comm]; exact hc
    constructor
    · intro h
      have hm := congrArg (fun w => (2 : ZMod (3 ^ (1 + q))) ^ a * w) h
      rw [← mul_assoc, hc, one_mul] at hm
      exact hm
    · intro h
      have hm := congrArg (fun w => ((2 : ZMod (3 ^ (1 + q)))⁻¹) ^ a * w) h
      rw [← mul_assoc, hc', one_mul] at hm
      exact hm
  by_cases hmod : (2 ^ a * y) % 3 = 1
  · simp only [hmod, ↓reduceIte]
    set x₀ := (2 ^ a * y - 1) / 3
    have hx₀_eq : 3 * x₀ + 1 = 2 ^ a * y := (syrVal_of_preimage_34a hy ha hmod).2.2.2
    have hmem : wordAffine 1 q [a] (x₀ : ZMod (3 ^ q)) = (y : ZMod (3 ^ (1 + q))) := by
      rw [haff]
      have hcast : ((3 * (x₀ : ZMod (3 ^ q)).val + 1 : ℕ) : ZMod (3 ^ (1 + q))) =
          ((3 * x₀ + 1 : ℕ) : ZMod (3 ^ (1 + q))) := by
        refine (ZMod.natCast_eq_natCast_iff _ _ _).mpr ?_
        rw [pow_add, pow_one, ZMod.val_natCast]
        exact (Nat.ModEq.mul_left' 3 (Nat.mod_modEq x₀ (3 ^ q))).add_right 1
      have h3 : (3 * ((x₀ : ZMod (3 ^ q)).val : ZMod (3 ^ (1 + q))) + 1) =
          ((3 * (x₀ : ZMod (3 ^ q)).val + 1 : ℕ) : ZMod (3 ^ (1 + q))) := by push_cast; rfl
      rw [h3, hcast, hx₀_eq]; push_cast; rfl
    have hex : ∃ z : ZMod (3 ^ q), wordAffine 1 q [a] z = (y : ZMod (3 ^ (1 + q))) := ⟨(x₀ : ZMod (3 ^ q)), hmem⟩
    simp only [hex, ↓reduceDIte, hwt]
    congr 1
    exact congrArg f (Collatz.Wave32.SuperpolynomialKrasikovAndCoalescence.wordAffine_inj 1 q [a] (hex.choose_spec.trans hmem.symm))
  · simp only [hmod, ↓reduceIte]
    have hneg : ¬ ∃ z : ZMod (3 ^ q), wordAffine 1 q [a] z = (y : ZMod (3 ^ (1 + q))) := by
      rintro ⟨z, hz⟩
      rw [haff] at hz
      have hred := congrArg (ZMod.castHom (show 3 ∣ 3 ^ (1 + q) by rw [pow_add, pow_one]; exact dvd_mul_right _ _) (ZMod 3)) hz
      simp only [map_mul, map_pow, map_add, map_natCast, map_one, map_ofNat] at hred
      have h30 : (3 : ZMod 3) = 0 := by decide
      rw [h30, zero_mul, zero_add] at hred
      have hval := congrArg ZMod.val hred
      have hc : ((2 ^ a * y : ℕ) : ZMod 3) = (2 : ZMod 3) ^ a * (y : ZMod 3) := by push_cast; rfl
      rw [show (1 : ZMod 3).val = 1 from rfl, ← hc, ZMod.val_natCast] at hval
      exact hmod hval.symm
    simp only [hneg, ↓reduceDIte]

/-- Self-contained nonnegative Tonelli / antidiagonal rearrangement on `ℕ × ℕ`:
for `F : ℕ → ℕ → ℝ` with `0 ≤ F a b` and `row a = ∑' b, F a b`, `HasSum row S` iff
`HasSum (fun s => ∑ a ∈ Finset.range (s + 1), F a (s - a)) S`. -/
private theorem hasSum_antidiag_iff_of_nonneg {F : ℕ → ℕ → ℝ} (hF : ∀ a b, 0 ≤ F a b)
    {row : ℕ → ℝ} (hrow : ∀ a, HasSum (F a) (row a)) {S : ℝ} :
    HasSum row S ↔ HasSum (fun s : ℕ => ∑ a ∈ Finset.range (s + 1), F a (s - a)) S := by
  let diag : ℕ → ℝ := fun s => ∑ a ∈ Finset.range (s + 1), F a (s - a)
  have hdiag_nn : ∀ s, 0 ≤ diag s := fun s => Finset.sum_nonneg fun a _ => hF a (s - a)
  have hrow_nn : ∀ a, 0 ≤ row a := fun a => ge_of_tendsto' (hrow a).tendsto_sum_nat
    (fun N => Finset.sum_nonneg fun b _ => hF a b)
  -- Key sandwich inequalities on partial sums:
  -- `∑_{s < N} diag s ≤ ∑_{a < N} ∑_{b < N} F a b ≤ ∑_{s < 2 * N} diag s`
  have hdiag_biUnion : ∀ M : ℕ, ∑ s ∈ Finset.range M, diag s =
      ∑ p ∈ (Finset.range M).biUnion (fun s => (Finset.range (s + 1)).image (fun a => (a, s - a))), F p.1 p.2 := by
    intro M
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [diag]
      rw [Finset.sum_image]
      intro a₁ _ a₂ _ heq
      exact congrArg Prod.fst heq
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨a₂, ha₂, hpeq⟩
      rw [Finset.mem_range] at ha₁ ha₂
      have h1 : a₂ = a₁ := congrArg Prod.fst hpeq
      have h2 : s₂ - a₂ = s₁ - a₁ := congrArg Prod.snd hpeq
      exact hne (by omega)
  have hbox_le_diag : ∀ N : ℕ, ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, F a b ≤
      ∑ s ∈ Finset.range (2 * N), diag s := by
    intro N
    rw [hdiag_biUnion (2 * N), ← Finset.sum_product']
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hF p.1 p.2)
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    exact ⟨p.1 + p.2, by omega, p.1, by omega, Prod.ext rfl (by omega)⟩
  have hdiag_le_box : ∀ N : ℕ, ∑ s ∈ Finset.range N, diag s ≤
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, F a b := by
    intro N
    rw [hdiag_biUnion N, ← Finset.sum_product']
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hF p.1 p.2)
    intro p hp
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hp
    rcases hp with ⟨s, hs, a, ha, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  have hfin_tend : ∀ M : ℕ, Tendsto (fun K : ℕ => ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range K, F a b)
      atTop (nhds (∑ a ∈ Finset.range M, row a)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (hrow M).tendsto_sum_nat
  constructor
  · intro hS
    have hdiag_le_S : ∀ N : ℕ, ∑ s ∈ Finset.range N, diag s ≤ S := fun N => by
      calc ∑ s ∈ Finset.range N, diag s
          ≤ ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, F a b := hdiag_le_box N
        _ ≤ ∑ a ∈ Finset.range N, row a := Finset.sum_le_sum fun a _ =>
            (hrow a).summable.sum_le_tsum (Finset.range N) (fun b _ => hF a b) |>.trans_eq (hrow a).tsum_eq
        _ ≤ S := hS.summable.sum_le_tsum (Finset.range N) (fun a _ => hrow_nn a) |>.trans_eq hS.tsum_eq
    have hdiag_sum : Summable diag := summable_of_sum_range_le hdiag_nn hdiag_le_S
    have htsum_le : ∑' s, diag s ≤ S :=
      le_of_tendsto hdiag_sum.hasSum.tendsto_sum_nat (Eventually.of_forall hdiag_le_S)
    have hS_le : S ≤ ∑' s, diag s := by
      refine le_of_tendsto hS.tendsto_sum_nat (Eventually.of_forall fun M => ?_)
      refine le_of_tendsto (hfin_tend M) ?_
      filter_upwards [eventually_ge_atTop M] with K hKM
      calc ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range K, F a b
          ≤ ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, F a b :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hKM)
              (fun a _ _ => Finset.sum_nonneg fun b _ => hF a b)
        _ ≤ ∑ s ∈ Finset.range (2 * K), diag s := hbox_le_diag K
        _ ≤ ∑' s, diag s := hdiag_sum.sum_le_tsum _ (fun s _ => hdiag_nn s)
    rw [show S = ∑' s, diag s by linarith]
    exact hdiag_sum.hasSum
  · intro hS
    have hrow_le_S : ∀ M : ℕ, ∑ a ∈ Finset.range M, row a ≤ S := fun M => by
      refine le_of_tendsto (hfin_tend M) ?_
      filter_upwards [eventually_ge_atTop M] with K hKM
      calc ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range K, F a b
          ≤ ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, F a b :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hKM)
              (fun a _ _ => Finset.sum_nonneg fun b _ => hF a b)
        _ ≤ ∑ s ∈ Finset.range (2 * K), diag s := hbox_le_diag K
        _ ≤ S := hS.summable.sum_le_tsum _ (fun s _ => hdiag_nn s) |>.trans_eq hS.tsum_eq
    have hrow_sum : Summable row := summable_of_sum_range_le hrow_nn hrow_le_S
    have htsum_le : ∑' a, row a ≤ S :=
      le_of_tendsto hrow_sum.hasSum.tendsto_sum_nat (Eventually.of_forall hrow_le_S)
    have hS_le : S ≤ ∑' a, row a := by
      refine le_of_tendsto hS.tendsto_sum_nat (Eventually.of_forall fun N => ?_)
      calc ∑ s ∈ Finset.range N, diag s
          ≤ ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, F a b := hdiag_le_box N
        _ ≤ ∑ a ∈ Finset.range N, row a := Finset.sum_le_sum fun a _ =>
            (hrow a).summable.sum_le_tsum (Finset.range N) (fun b _ => hF a b) |>.trans_eq (hrow a).tsum_eq
        _ ≤ ∑' a, row a := hrow_sum.sum_le_tsum _ (fun a _ => hrow_nn a)
    rw [show S = ∑' a, row a by linarith]
    exact hrow_sum.hasSum

/-- Bridge between Wave 32B's `jointDensity q q s` and `syrDensityMod q`:
`∑' s, jointDensity q q s x = syrDensityMod q x`. -/
private theorem syrDensityMod_eq_tsum_jointDensity (q : ℕ) (x : ZMod (3 ^ q)) :
    HasSum (fun s : ℕ => jointDensity q q s x) (syrDensityMod q x) := by
  induction q with
  | zero =>
    have h0 : ∀ s : ℕ, jointDensity 0 0 s x = if s = 0 then 1 else 0 := by
      intro s
      unfold jointDensity Collatz.Wave32.SuperpolynomialKrasikovAndCoalescence.jointLaw
      cases s with
      | zero =>
        simp only [pow_zero, one_mul, ↓reduceIte]
        have hws : wordShell 0 0 = {[]} := by
          ext w
          simp only [mem_wordShell, Finset.mem_singleton]
          constructor
          · rintro ⟨hl, _, _⟩; exact List.eq_nil_of_length_eq_zero hl
          · rintro rfl; exact ⟨rfl, fun e he => by simp at he, rfl⟩
        rw [hws]
        have hx0 : backPoint 0 [] = x := by
          have : Subsingleton (ZMod 1) := inferInstance
          exact @Subsingleton.elim (ZMod (3 ^ 0)) this _ _
        have hfilt : ({[]} : Finset (List ℕ)).filter (fun w => backPoint 0 w = x) = {[]} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
          rintro rfl
          exact hx0
        rw [hfilt]; norm_num
      | succ s =>
        simp only [pow_zero, one_mul, Nat.succ_ne_zero, ↓reduceIte]
        have hws : wordShell 0 (s + 1) = ∅ := by
          ext w
          simp only [mem_wordShell, Finset.notMem_empty, iff_false]
          rintro ⟨hl, _, hsum⟩
          rw [List.eq_nil_of_length_eq_zero hl] at hsum
          simp at hsum
        simp [hws]
    simp_rw [h0]
    rw [syrDensityMod_zero]
    exact hasSum_ite_eq 0 1
  | succ q ih =>
    let Y : ℕ := if x.val % 2 = 1 then x.val else x.val + 3 ^ (q + 1)
    have hY_odd : Y % 2 = 1 := by
      have h3odd : (3 ^ (q + 1)) % 2 = 1 := by rw [Nat.pow_mod]; simp
      dsimp only [Y]; split_ifs <;> omega
    have hY_cast : (Y : ZMod (3 ^ (q + 1))) = x := by
      dsimp only [Y]
      split_ifs
      · exact ZMod.natCast_zmod_val x
      · rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
    have hstep := syrDensity_step_exp q hY_odd
    have hstep_mod : HasSum (fun a : ℕ => if 1 ≤ a then wordTransport 1 q [a] (syrDensityMod q) (Y : ZMod (3 ^ (1 + q))) else 0)
        (syrDensityMod (q + 1) x) := by
      have hrhs : syrDensity (q + 1) Y = syrDensityMod (q + 1) x := by
        unfold syrDensity; rw [hY_cast]
      rw [← hrhs]
      refine hstep.congr_fun fun a => ?_
      by_cases ha : 1 ≤ a
      · simp only [ha, true_and, ↓reduceIte, wordTransport_singleton_eq q a ha (syrDensityMod q) hY_odd]
        rfl
      · simp [ha]
    have hcast_jd : ∀ s : ℕ, jointDensity (q + 1) (q + 1) s x =
        jointDensity (1 + q) (1 + q) s (Y : ZMod (3 ^ (1 + q))) := by
      intro s
      have h1 : ∀ (m₁ m₂ : ℕ) (_h : m₁ = m₂) (z₁ : ZMod (3 ^ m₁)) (z₂ : ZMod (3 ^ m₂)),
          (Y : ZMod (3 ^ m₁)) = z₁ → (Y : ZMod (3 ^ m₂)) = z₂ →
          jointDensity m₁ m₁ s z₁ = jointDensity m₂ m₂ s z₂ := by
        rintro m₁ _ rfl z₁ z₂ rfl rfl; rfl
      exact h1 (q + 1) (1 + q) (Nat.add_comm q 1) x (Y : ZMod (3 ^ (1 + q))) hY_cast rfl
    simp_rw [hcast_jd]
    let F : ℕ → ℕ → ℝ := fun a b =>
      if 1 ≤ a then wordTransport 1 q [a] (jointDensity q q b) (Y : ZMod (3 ^ (1 + q))) else 0
    have hF_nn : ∀ a b, 0 ≤ F a b := fun a b => by
      dsimp only [F]; split_ifs
      · exact wordTransport_nonneg (jointDensity_nonneg q q b) _
      · exact le_rfl
    have hrow : ∀ a : ℕ, HasSum (F a)
        (if 1 ≤ a then wordTransport 1 q [a] (syrDensityMod q) (Y : ZMod (3 ^ (1 + q))) else 0) := by
      intro a
      dsimp only [F]
      by_cases ha : 1 ≤ a
      · simp only [ha, ↓reduceIte]
        unfold wordTransport
        split_ifs with hex
        · exact (ih hex.choose).mul_left (wordWeight [a])
        · exact hasSum_zero
      · simp only [ha, ↓reduceIte]; exact hasSum_zero
    have hdiag := (hasSum_antidiag_iff_of_nonneg hF_nn hrow).mp hstep_mod
    refine hdiag.congr_fun fun s => ?_
    rw [jointDensity_expand 1 q q s]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [F]
    by_cases ha : 1 ≤ a
    · have hws : wordShell 1 a = {[a]} := by
        ext w
        simp only [mem_wordShell, Finset.mem_singleton]
        constructor
        · rintro ⟨hlen, _, hsum⟩
          cases w with
          | nil => simp at hlen
          | cons e t =>
            cases t with
            | nil => simp at hsum; simp [hsum]
            | cons _ _ => simp at hlen
        · rintro rfl; exact ⟨rfl, fun e he => by simp at he; omega, by simp⟩
      simp only [ha, ↓reduceIte, hws, Finset.sum_singleton]
    · have ha0 : a = 0 := by omega
      subst ha0
      rw [Collatz.Wave32.SuperpolynomialKrasikovAndCoalescence.wordShell_empty_of_lt (by omega),
        Finset.sum_empty]
      simp

/-- Exact `wordTransport` expansion of `syrDensityMod (d + q)` over all length-`d` words:
`∑' s, ∑ w ∈ wordShell d s, wordTransport d q w (syrDensityMod q) x = syrDensityMod (d + q) x`. -/
private theorem syrDensityMod_wordTransport_expand (d q : ℕ) (x : ZMod (3 ^ (d + q))) :
    HasSum (fun s : ℕ => ∑ w ∈ wordShell d s, wordTransport d q w (syrDensityMod q) x)
      (syrDensityMod (d + q) x) := by
  let F : ℕ → ℕ → ℝ := fun s₁ s₂ =>
    ∑ w ∈ wordShell d s₁, wordTransport d q w (jointDensity q q s₂) x
  have hF_nn : ∀ s₁ s₂, 0 ≤ F s₁ s₂ := fun s₁ s₂ =>
    Finset.sum_nonneg fun w _ => wordTransport_nonneg (jointDensity_nonneg q q s₂) x
  have hrow : ∀ s₁ : ℕ, HasSum (F s₁)
      (∑ w ∈ wordShell d s₁, wordTransport d q w (syrDensityMod q) x) := by
    intro s₁
    refine hasSum_sum fun w _ => ?_
    unfold wordTransport
    split_ifs with hex
    · exact (syrDensityMod_eq_tsum_jointDensity q hex.choose).mul_left (wordWeight w)
    · exact hasSum_zero
  refine (hasSum_antidiag_iff_of_nonneg hF_nn hrow).mpr ?_
  have htot := syrDensityMod_eq_tsum_jointDensity (d + q) x
  refine htot.congr_fun fun s => ?_
  exact (jointDensity_expand d q q s x).symm

/-- Any finite family `Γ` of length-`d` positive words satisfies
`∑ w ∈ Γ, wordTransport d q w (syrDensityMod q) x ≤ syrDensityMod (d + q) x`. -/
private theorem wordTransport_finset_le_syrDensityMod {d q : ℕ} (Γ : Finset (List ℕ))
    (hlen : ∀ w ∈ Γ, w.length = d) (hpos : ∀ w ∈ Γ, ∀ e ∈ w, 1 ≤ e)
    (x : ZMod (3 ^ (d + q))) :
    ∑ w ∈ Γ, wordTransport d q w (syrDensityMod q) x ≤ syrDensityMod (d + q) x := by
  have hexp := syrDensityMod_wordTransport_expand d q x
  let S := Γ.image List.sum
  calc ∑ w ∈ Γ, wordTransport d q w (syrDensityMod q) x
      = ∑ s ∈ S, ∑ w ∈ Γ.filter (fun w => w.sum = s), wordTransport d q w (syrDensityMod q) x := by
        rw [Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem List.sum hw)]
    _ ≤ ∑ s ∈ S, ∑ w ∈ wordShell d s, wordTransport d q w (syrDensityMod q) x := by
        refine Finset.sum_le_sum fun s _ => ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) (fun w _ _ => wordTransport_nonneg (syrDensityMod_nonneg q) x)
        rcases Finset.mem_filter.mp hw with ⟨hwΓ, hws⟩
        exact mem_wordShell.mpr ⟨hlen w hwΓ, hpos w hwΓ, hws⟩
    _ ≤ syrDensityMod (d + q) x := by
        exact hexp.summable.sum_le_tsum S (fun s _ => Finset.sum_nonneg fun w _ => wordTransport_nonneg (syrDensityMod_nonneg q) x) |>.trans_eq hexp.tsum_eq

/-- Exponential-to-inverse-power helper: for `0 < ρ < 1` and `B : ℕ`, `∃ C > 0, ∀ m ≥ 1, ρ^m ≤ C / m^B`. -/
private theorem exp_decay_inv_pow_34a {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ρ ^ m ≤ C / (m : ℝ) ^ B := by
  -- Use `t := ρ⁻¹ - 1 > 0`: for `m ≥ 1`, `(1 + t)^m ≥ (m.choose B) * t^B`, or simpler:
  -- `Real.tendsto_pow_const_mul_const_pow_of_abs_lt_one`? Even simpler: `(1 + δ)^m` via `Real.exp`:
  -- `ρ = exp(-c)` with `c = -log ρ > 0`, and `x^B / B! ≤ exp x` for `x ≥ 0`!
  set c := -Real.log ρ
  have hc_pos : 0 < c := by dsimp only [c]; linarith [Real.log_neg hρ0 hρ1]
  refine ⟨((Nat.factorial B : ℝ) / c ^ B), by positivity, fun m hm => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hexp_ge : (c * (m : ℝ)) ^ B / (Nat.factorial B : ℝ) ≤ Real.exp (c * (m : ℝ)) :=
    Real.pow_div_factorial_le_exp (c * (m : ℝ)) (by positivity) B
  have hρ_eq : ρ ^ m = (Real.exp (c * (m : ℝ)))⁻¹ := by
    rw [← Real.exp_neg, show -(c * (m : ℝ)) = (m : ℝ) * Real.log ρ by dsimp only [c]; ring,
      Real.exp_nat_mul, Real.exp_log hρ0]
  rw [hρ_eq, le_div_iff₀ (by positivity)]
  rw [inv_mul_le_iff₀ (Real.exp_pos _)]
  calc (m : ℝ) ^ B
      = ((Nat.factorial B : ℝ) / c ^ B) * ((c * (m : ℝ)) ^ B / (Nat.factorial B : ℝ)) := by
        rw [mul_pow]; field_simp [hc_pos.ne', (Nat.cast_pos.mpr (Nat.factorial_pos B)).ne']
    _ ≤ ((Nat.factorial B : ℝ) / c ^ B) * Real.exp (c * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_ge (by positivity)
    _ = Real.exp (c * (m : ℝ)) * ((Nat.factorial B : ℝ) / c ^ B) := mul_comm _ _

/-- Good step block of length `d` with `realBackOffset ≤ B`. -/
private noncomputable def goodStep (d : ℕ) (B : ℝ) : Finset (List ℕ) :=
  (goodBlock d).filter (fun w => realBackOffset w ≤ B)

/-- General complementary mass bound `1 - ∑_{w ∈ goodStep d (d^(p+1))} 2^{-S(w)} ≤ C / d^p` for `d ≥ 1`. -/
private theorem goodStep_complement_bound_gen (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      1 - ∑ w ∈ goodStep d ((d : ℝ) ^ (p + 1)), (1 / 2 : ℝ) ^ w.sum ≤ C / (d : ℝ) ^ p := by
  have hρ1_pos : (0 : ℝ) < ((10 : ℝ) ^ 9 / ((9 : ℝ) ^ 4 * (11 : ℝ) ^ 5)) ^ ((1 : ℝ) / 5) := by positivity
  have hρ1_lt1 : ((10 : ℝ) ^ 9 / ((9 : ℝ) ^ 4 * (11 : ℝ) ^ 5)) ^ ((1 : ℝ) / 5) < 1 := by
    refine Real.rpow_lt_one (by positivity) ?_ (by norm_num)
    norm_num
  obtain ⟨C1, hC1, he1⟩ := exp_decay_inv_pow_34a hρ1_pos hρ1_lt1 p
  obtain ⟨C2, hC2, he2⟩ := exp_decay_inv_pow_34a (ρ := (64 : ℝ) / 75) (by norm_num) (by norm_num) p
  refine ⟨(10 / 9 : ℝ) * C1 + C2 + 1, by positivity, fun d hd => ?_⟩
  have hgood_mass : ∑ w ∈ goodBlock d, (1 / 2 : ℝ) ^ w.sum =
      1 - ∑' s : ℕ, if 5 * s < 9 * d ∨ 3 * d < s then shellProb d s else 0 := by
    have hgb_eq : ∑ w ∈ goodBlock d, (1 / 2 : ℝ) ^ w.sum =
        ∑ s ∈ (Finset.range (3 * d + 1)).filter (fun s => 9 * d ≤ 5 * s), shellProb d s := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (t := (Finset.range (3 * d + 1)).filter (fun s => 9 * d ≤ 5 * s))
        (g := List.sum)
        (fun w hw => by
          rcases mem_goodBlock.mp hw with ⟨_, _, h9, h3⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h9⟩)]
      refine Finset.sum_congr rfl fun s hs => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hs
      have hset : (goodBlock d).filter (fun w => w.sum = s) = wordShell d s := by
        ext w; simp only [Finset.mem_filter, mem_goodBlock, mem_wordShell]
        constructor
        · rintro ⟨⟨hl, hp, _, _⟩, he⟩; exact ⟨hl, hp, he⟩
        · rintro ⟨hl, hp, he⟩; exact ⟨⟨hl, hp, by omega, by omega⟩, he⟩
      rw [hset]
      have hcongr : ∑ w ∈ wordShell d s, (1 / 2 : ℝ) ^ w.sum =
          ∑ _w ∈ wordShell d s, (1 / 2 : ℝ) ^ s :=
        Finset.sum_congr rfl fun w hw => by rw [(mem_wordShell.mp hw).2.2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
    rw [hgb_eq]
    have h1 := shellProb_tsum_eq_one d
    have hs_bad : Summable (fun s => if 5 * s < 9 * d ∨ 3 * d < s then shellProb d s else 0) :=
      (shellProb_summable d).of_nonneg_of_le
        (fun s => by split_ifs <;> [exact shellProb_nonneg d s; exact le_rfl])
        (fun s => by split_ifs <;> [exact le_rfl; exact shellProb_nonneg d s])
    have hs_good : Summable (fun s => if ¬ (5 * s < 9 * d ∨ 3 * d < s) then shellProb d s else 0) :=
      (shellProb_summable d).of_nonneg_of_le
        (fun s => by by_cases h5 : 5 * s < 9 * d ∨ 3 * d < s <;> [simp only [h5, not_true_eq_false, ↓reduceIte, le_rfl]; (simp only [h5, not_false_eq_true, ↓reduceIte]; exact shellProb_nonneg d s)])
        (fun s => by by_cases h5 : 5 * s < 9 * d ∨ 3 * d < s <;> [(simp only [h5, not_true_eq_false, ↓reduceIte]; exact shellProb_nonneg d s); simp only [h5, not_false_eq_true, ↓reduceIte, le_rfl]])
    have hsplit : (1 : ℝ) =
        (∑ s ∈ (Finset.range (3 * d + 1)).filter (fun s => 9 * d ≤ 5 * s), shellProb d s) +
        ∑' s, if 5 * s < 9 * d ∨ 3 * d < s then shellProb d s else 0 := by
      rw [← h1]
      have hadd : shellProb d = fun s =>
          (if ¬ (5 * s < 9 * d ∨ 3 * d < s) then shellProb d s else 0) +
          (if 5 * s < 9 * d ∨ 3 * d < s then shellProb d s else 0) := by
        funext s; by_cases h5 : 5 * s < 9 * d ∨ 3 * d < s <;> simp [h5]
      conv_lhs => rw [hadd]
      rw [Summable.tsum_add hs_good hs_bad]
      congr 1
      rw [tsum_eq_sum (s := (Finset.range (3 * d + 1)).filter (fun s => 9 * d ≤ 5 * s))]
      · refine Finset.sum_congr rfl fun s hs => ?_
        simp only [Finset.mem_filter, Finset.mem_range] at hs
        have hok : ¬ (5 * s < 9 * d ∨ 3 * d < s) := by omega
        simp [hok]
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_range] at hs
        have hbad : 5 * s < 9 * d ∨ 3 * d < s := by omega
        simp [hbad]
    linarith
  have hbad_le : (∑' s : ℕ, if 5 * s < 9 * d ∨ 3 * d < s then shellProb d s else 0) ≤
      ((10 / 9 : ℝ) * C1 + C2) / (d : ℝ) ^ p := by
    have hlow := shellProb_lower_tail_nine_fifths d
    have hupp := shellProb_upper_tail_three d
    have hs0 : Summable (fun s => if 5 * s < 9 * d ∨ 3 * d < s then shellProb d s else 0) :=
      (shellProb_summable d).of_nonneg_of_le
        (fun s => by split_ifs <;> [exact shellProb_nonneg d s; exact le_rfl])
        (fun s => by split_ifs <;> [exact le_rfl; exact shellProb_nonneg d s])
    have hs1 : Summable (fun s => if 5 * s < 9 * d then shellProb d s else 0) :=
      (shellProb_summable d).of_nonneg_of_le
        (fun s => by split_ifs <;> [exact shellProb_nonneg d s; exact le_rfl])
        (fun s => by split_ifs <;> [exact le_rfl; exact shellProb_nonneg d s])
    have hs2 : Summable (fun s => if 3 * d ≤ s then shellProb d s else 0) :=
      (shellProb_summable d).of_nonneg_of_le
        (fun s => by split_ifs <;> [exact shellProb_nonneg d s; exact le_rfl])
        (fun s => by split_ifs <;> [exact le_rfl; exact shellProb_nonneg d s])
    have hpt : ∀ s : ℕ, (if 5 * s < 9 * d ∨ 3 * d < s then shellProb d s else 0) ≤
        (if 5 * s < 9 * d then shellProb d s else 0) + (if 3 * d ≤ s then shellProb d s else 0) := by
      intro s
      have hnn := shellProb_nonneg d s
      by_cases ha : 5 * s < 9 * d
      · by_cases hb : 3 * d ≤ s <;> simp [ha, hb]; linarith
      · by_cases hb : 3 * d < s
        · simp [ha, hb, show 3 * d ≤ s by omega]
        · simp only [ha, hb, or_self, ↓reduceIte, zero_add]
          split_ifs <;> [exact hnn; exact le_rfl]
    have hsum_le : (∑' s : ℕ, if 5 * s < 9 * d ∨ 3 * d < s then shellProb d s else 0) ≤
        (10 / 9 : ℝ) * (((10 : ℝ) ^ 9 / ((9 : ℝ) ^ 4 * (11 : ℝ) ^ 5)) ^ ((d : ℝ) / 5)) +
        ((64 : ℝ) / 75) ^ d := by
      calc _ ≤ ∑' s, ((if 5 * s < 9 * d then shellProb d s else 0) + (if 3 * d ≤ s then shellProb d s else 0)) :=
            hs0.tsum_le_tsum hpt (hs1.add hs2)
        _ = (∑' s, if 5 * s < 9 * d then shellProb d s else 0) + (∑' s, if 3 * d ≤ s then shellProb d s else 0) :=
            Summable.tsum_add hs1 hs2
        _ ≤ _ := add_le_add hlow hupp
    have hrpow : (((10 : ℝ) ^ 9 / ((9 : ℝ) ^ 4 * (11 : ℝ) ^ 5)) ^ ((1 : ℝ) / 5)) ^ d =
        ((10 : ℝ) ^ 9 / ((9 : ℝ) ^ 4 * (11 : ℝ) ^ 5)) ^ ((d : ℝ) / 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hb1 := he1 d hd
    rw [hrpow] at hb1
    have hb2 := he2 d hd
    calc _ ≤ (10 / 9 : ℝ) * (C1 / (d : ℝ) ^ p) + C2 / (d : ℝ) ^ p := by
          linarith [mul_le_mul_of_nonneg_left hb1 (by norm_num : (0 : ℝ) ≤ 10 / 9)]
      _ = ((10 / 9 : ℝ) * C1 + C2) / (d : ℝ) ^ p := by ring
  have hoff_le : ∑ w ∈ (goodBlock d).filter (fun w => ¬ realBackOffset w ≤ (d : ℝ) ^ (p + 1)),
      (1 / 2 : ℝ) ^ w.sum ≤ 1 / (d : ℝ) ^ p := by
    set Bset := (goodBlock d).filter (fun w => ¬ realBackOffset w ≤ (d : ℝ) ^ (p + 1))
    have hmarkov : (d : ℝ) ^ (p + 1) * ∑ w ∈ Bset, (1 / 2 : ℝ) ^ w.sum ≤ (d : ℝ) / 3 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun w hw => ?_).trans (realBackOffset_shell_first_moment d Bset fun w hw => by
        have hgb := mem_goodBlock.mp (Finset.mem_filter.mp hw).1
        exact ⟨hgb.1, hgb.2.1⟩)
      have hgt : (d : ℝ) ^ (p + 1) < realBackOffset w := lt_of_not_ge (Finset.mem_filter.mp hw).2
      rw [mul_comm ((d : ℝ) ^ (p + 1))]
      exact mul_le_mul_of_nonneg_left hgt.le (by positivity)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    rw [le_div_iff₀ (by positivity)]
    have h1 : (d : ℝ) * ((∑ w ∈ Bset, (1 / 2 : ℝ) ^ w.sum) * (d : ℝ) ^ p) ≤ (d : ℝ) * 1 := by
      have heq : (d : ℝ) * ((∑ w ∈ Bset, (1 / 2 : ℝ) ^ w.sum) * (d : ℝ) ^ p) =
          (d : ℝ) ^ (p + 1) * ∑ w ∈ Bset, (1 / 2 : ℝ) ^ w.sum := by rw [pow_succ]; ring
      linarith
    exact le_of_mul_le_mul_left h1 hd_pos
  have hcomp : ∑ w ∈ goodBlock d, (1 / 2 : ℝ) ^ w.sum =
      (∑ w ∈ goodStep d ((d : ℝ) ^ (p + 1)), (1 / 2 : ℝ) ^ w.sum) +
      ∑ w ∈ (goodBlock d).filter (fun w => ¬ realBackOffset w ≤ (d : ℝ) ^ (p + 1)), (1 / 2 : ℝ) ^ w.sum := by
    unfold goodStep
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  calc 1 - ∑ w ∈ goodStep d ((d : ℝ) ^ (p + 1)), (1 / 2 : ℝ) ^ w.sum
      = (∑' s : ℕ, if 5 * s < 9 * d ∨ 3 * d < s then shellProb d s else 0) +
        ∑ w ∈ (goodBlock d).filter (fun w => ¬ realBackOffset w ≤ (d : ℝ) ^ (p + 1)), (1 / 2 : ℝ) ^ w.sum := by
        linarith [hgood_mass, hcomp]
    _ ≤ ((10 / 9 : ℝ) * C1 + C2) / (d : ℝ) ^ p + 1 / (d : ℝ) ^ p := add_le_add hbad_le hoff_le
    _ = ((10 / 9 : ℝ) * C1 + C2 + 1) / (d : ℝ) ^ p := by ring

/-- Growing-block sequence parameters `mSeq h₀ k = h₀ + k` and `LSeq h₀ k = 100 h₀ + ∑_{j<k} (h₀ + j)`. -/
private def mSeq (h₀ k : ℕ) : ℕ := h₀ + k

private def LSeq (h₀ : ℕ) : ℕ → ℕ
  | 0 => 100 * h₀
  | k + 1 => LSeq h₀ k + mSeq h₀ k

private theorem LSeq_ge_100_mul_mSeq {h₀ : ℕ} (hh : 100 ≤ h₀) (k : ℕ) :
    100 * mSeq h₀ k ≤ LSeq h₀ k := by
  induction k with
  | zero => simp [LSeq, mSeq]
  | succ k ih =>
    simp only [LSeq, mSeq] at ih ⊢
    omega

private theorem LSeq_le_100_mul_mSeq_sq {h₀ : ℕ} (hh : 1 ≤ h₀) (k : ℕ) :
    LSeq h₀ k ≤ 100 * (mSeq h₀ k) ^ 2 := by
  induction k with
  | zero =>
    simp only [LSeq, mSeq, add_zero]
    nlinarith
  | succ k ih =>
    simp only [LSeq, mSeq] at ih ⊢
    nlinarith

/-- Recursive stage prefix sets `ΓSeq h₀ k` of length `LSeq h₀ k`. -/
private noncomputable def ΓSeq (h₀ : ℕ) : ℕ → Finset (List ℕ)
  | 0 => goodStep (LSeq h₀ 0) ((LSeq h₀ 0 : ℝ) ^ 2)
  | k + 1 => ((ΓSeq h₀ k) ×ˢ goodStep (mSeq h₀ k) ((mSeq h₀ k : ℝ) ^ 7)).image (fun p => p.1 ++ p.2)

/-- Weight decay for `9 * d ≤ 5 * w.sum` with `100 * m ≤ d`: `wordWeight w ≤ (1 / 2)^(20 * m)`. -/
private theorem wordWeight_le_half_pow {w : List ℕ} {d m : ℕ} (hlen : w.length = d)
    (h9 : 9 * d ≤ 5 * w.sum) (hdm : 100 * m ≤ d) :
    wordWeight w ≤ (1 / 2 : ℝ) ^ (20 * m) := by
  have h5 : (wordWeight w) ^ 5 ≤ ((1 / 2 : ℝ) ^ (20 * m)) ^ 5 := by
    unfold wordWeight
    rw [hlen, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    have hpow2 : (1 / 2 : ℝ) ^ (w.sum * 5) ≤ (1 / 2 : ℝ) ^ (9 * d) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc (3 : ℝ) ^ (d * 5) * (1 / 2 : ℝ) ^ (w.sum * 5)
        ≤ (3 : ℝ) ^ (d * 5) * (1 / 2 : ℝ) ^ (9 * d) :=
          mul_le_mul_of_nonneg_left hpow2 (by positivity)
      _ = ((3 : ℝ) ^ 5) ^ d * ((1 / 2 : ℝ) ^ 9) ^ d := by
          rw [Nat.mul_comm d 5, pow_mul, pow_mul]
      _ = ((3 : ℝ) ^ 5 * (1 / 2 : ℝ) ^ 9) ^ d := (mul_pow _ _ _).symm
      _ = ((243 : ℝ) / 512) ^ d := by norm_num
      _ ≤ (1 / 2 : ℝ) ^ d :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) d
      _ ≤ (1 / 2 : ℝ) ^ (20 * m * 5) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity) h5

/-- Core invariants of `ΓSeq h₀ k` for `100 ≤ h₀`. -/
private theorem ΓSeq_spec {h₀ : ℕ} (hh : 100 ≤ h₀) (k : ℕ) :
    ∀ w ∈ ΓSeq h₀ k,
      w.length = LSeq h₀ k ∧
      (∀ e ∈ w, 1 ≤ e) ∧
      9 * LSeq h₀ k ≤ 5 * w.sum ∧
      w.sum ≤ 3 * LSeq h₀ k ∧
      realBackOffset w ≤ (LSeq h₀ 0 : ℝ) ^ 2 + 1 - (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero =>
    intro w hw
    simp only [ΓSeq, goodStep, Finset.mem_filter, mem_goodBlock] at hw
    rcases hw with ⟨⟨hl, hp, h9, h3⟩, hoff⟩
    refine ⟨hl, hp, h9, h3, ?_⟩
    simp only [pow_zero]; linarith
  | succ k ih =>
    intro w hw
    simp only [ΓSeq, Finset.mem_image, Finset.mem_product] at hw
    rcases hw with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    rcases ih u hu with ⟨hul, hup, hu9, hu3, huoff⟩
    simp only [goodStep, Finset.mem_filter, mem_goodBlock] at hv
    rcases hv with ⟨⟨hvl, hvp, hv9, hv3⟩, hvoff⟩
    refine ⟨by simp [hul, hvl, LSeq], fun e he => ?_, by simp [LSeq]; omega, by simp [LSeq]; omega, ?_⟩
    · rcases List.mem_append.mp he with h | h
      · exact hup e h
      · exact hvp e h
    · rw [realBackOffset_append]
      set m := mSeq h₀ k
      have hm_ge : 100 + k ≤ m := by dsimp only [m, mSeq]; omega
      have hwt : wordWeight u ≤ (1 / 2 : ℝ) ^ (20 * m) :=
        wordWeight_le_half_pow hul hu9 (LSeq_ge_100_mul_mSeq hh k)
      have hm_le_2m : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
      have hm7_le : (m : ℝ) ^ 7 ≤ (2 : ℝ) ^ (7 * m) := by
        calc (m : ℝ) ^ 7 ≤ ((2 : ℝ) ^ m) ^ 7 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_2m 7
          _ = (2 : ℝ) ^ (7 * m) := by rw [← pow_mul, Nat.mul_comm]
      have hprod : wordWeight u * realBackOffset v ≤ (1 / 2 : ℝ) ^ (k + 1) := by
        calc wordWeight u * realBackOffset v
            ≤ (1 / 2 : ℝ) ^ (20 * m) * (m : ℝ) ^ 7 :=
              mul_le_mul hwt hvoff (realBackOffset_nonneg v) (by positivity)
          _ ≤ (1 / 2 : ℝ) ^ (20 * m) * (2 : ℝ) ^ (7 * m) :=
              mul_le_mul_of_nonneg_left hm7_le (by positivity)
          _ = (1 / 2 : ℝ) ^ (13 * m) := by
              rw [show 20 * m = 13 * m + 7 * m by omega, pow_add, mul_assoc, ← mul_pow]
              norm_num
          _ ≤ (1 / 2 : ℝ) ^ (k + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hhalf : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; ring
      dsimp only at huoff ⊢
      unfold wordWeight at hprod
      linarith

/-- Stage density `GSeq h₀ k` on `ZMod (3 ^ (LSeq h₀ k + mSeq h₀ k))`. -/
private noncomputable def GSeq (h₀ k : ℕ) (x : ZMod (3 ^ (LSeq h₀ k + mSeq h₀ k))) : ℝ :=
  ∑ w ∈ ΓSeq h₀ k, wordTransport (LSeq h₀ k) (mSeq h₀ k) w (syrDensityMod (mSeq h₀ k)) x

/-- One-stage pointwise drop bound for `GSeq h₀ k` → `GSeq h₀ (k + 1)`. -/
private theorem GSeq_step_drop {h₀ : ℕ} (hh : 100 ≤ h₀) {C_tao C_good : ℝ}
    (_hCtao : 0 < C_tao) (_hCgood : 0 < C_good)
    (htao : ∀ m d : ℕ, 1 ≤ m →
      (∑ x : ZMod (3 ^ (m + d)),
        |Collatz.Theory.syrLaw (m + d) x -
          Collatz.Theory.syrLaw m (Collatz.Wave6.FineScale.coarseProj m d x) / (3 : ℝ) ^ d|) ≤
        C_tao * (m : ℝ) ^ (-(6 : ℝ)))
    (hgood : ∀ d : ℕ, 1 ≤ d →
      1 - ∑ w ∈ goodStep d ((d : ℝ) ^ 7), (1 / 2 : ℝ) ^ w.sum ≤ C_good / (d : ℝ) ^ 6)
    (k : ℕ) (x : ZMod (3 ^ (LSeq h₀ (k + 1) + mSeq h₀ (k + 1)))) :
    GSeq h₀ k (coarseProjLe (by simp [LSeq, mSeq]) x) - GSeq h₀ (k + 1) x ≤
      ((LSeq h₀ 0 : ℝ) ^ 2 + 2) * (301 * (mSeq h₀ k : ℝ) ^ 2) *
        ((C_tao + C_good) / (mSeq h₀ k : ℝ) ^ 6) := by
  let L := LSeq h₀ k
  let m := mSeq h₀ k
  let m' := mSeq h₀ (k + 1)
  let q := m + m'
  have hm_ge1 : 1 ≤ m := by dsimp only [m, mSeq]; omega
  have hle_tot : L + q ≤ LSeq h₀ (k + 1) + m' := by dsimp only [q, L, m, m']; simp [LSeq, mSeq]; omega
  -- Lift `GSeq h₀ k` to precision `L + q` via `wordTransport_lift`
  let x' : ZMod (3 ^ (L + q)) := coarseProjLe hle_tot x
  have hGk_eq : GSeq h₀ k (coarseProjLe (by simp [LSeq, mSeq]) x) =
      ∑ w ∈ ΓSeq h₀ k, wordTransport L q w (fun z => syrDensityMod m (coarseProjLe (by omega : m ≤ q) z)) x' := by
    unfold GSeq
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [wordTransport_lift (by omega : m ≤ q)]
    congr 1
    dsimp only [x']
    rw [coarseProjLe_comp]
  -- Rewrite `GSeq h₀ (k + 1) x` as `∑ w ∈ ΓSeq h₀ k, wordTransport L q w GoodSum x'`
  let GoodSum : ZMod (3 ^ q) → ℝ := fun z =>
    ∑ v ∈ goodStep m ((m : ℝ) ^ 7), wordTransport m m' v (syrDensityMod m') z
  have hGk1_eq : GSeq h₀ (k + 1) x =
      ∑ w ∈ ΓSeq h₀ k, wordTransport L q w GoodSum x' := by
    unfold GSeq
    change ∑ w ∈ ((ΓSeq h₀ k) ×ˢ goodStep m ((m : ℝ) ^ 7)).image (fun p => p.1 ++ p.2),
        wordTransport (L + m) m' w (syrDensityMod m') x = _
    rw [Finset.sum_image, Finset.sum_product]
    · refine Finset.sum_congr rfl fun u hu => ?_
      rw [wordTransport_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hul := (ΓSeq_spec hh k u hu).1
      have hvl := (mem_goodBlock.mp (Finset.mem_filter.mp hv).1).1
      exact wordTransport_comp hul hvl (syrDensityMod m') x
    · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
      simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
      have hu1 := (ΓSeq_spec hh k u₁ h₁.1).1
      have hu2 := (ΓSeq_spec hh k u₂ h₂.1).1
      rcases List.append_inj heq (hu1.trans hu2.symm) with ⟨rfl, rfl⟩
      rfl
  -- Split `lift ρ_m - GoodSum = (lift ρ_m - ρ_q) + (ρ_q - GoodSum)`
  rw [hGk_eq, hGk1_eq, ← Finset.sum_sub_distrib]
  have hsub_rew : ∀ w ∈ ΓSeq h₀ k,
      wordTransport L q w (fun z => syrDensityMod m (coarseProjLe (by omega : m ≤ q) z)) x' -
        wordTransport L q w GoodSum x' =
      wordTransport L q w (fun z => syrDensityMod m (coarseProjLe (by omega : m ≤ q) z) - syrDensityMod q z) x' +
      wordTransport L q w (fun z => syrDensityMod q z - GoodSum z) x' := fun w _ => by
    rw [wordTransport_sub, wordTransport_sub]; ring
  rw [Finset.sum_congr rfl hsub_rew, Finset.sum_add_distrib]
  -- Apply `grouped_transport_sup_bound` with `F = L_0^2 + 1`, `Ω = (1 / 2)^(20 * m)`
  have hF_nn : 0 ≤ (LSeq h₀ 0 : ℝ) ^ 2 + 1 := by positivity
  have hΩ_nn : 0 ≤ (1 / 2 : ℝ) ^ (20 * m) := by positivity
  have h3qΩ : (3 : ℝ) ^ q * (1 / 2 : ℝ) ^ (20 * m) ≤ 1 := by
    have hq_le : q ≤ 3 * m := by dsimp only [q, m, m', mSeq]; omega
    calc (3 : ℝ) ^ q * (1 / 2 : ℝ) ^ (20 * m)
        ≤ (3 : ℝ) ^ (3 * m) * (1 / 2 : ℝ) ^ (20 * m) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hq_le) (by positivity)
      _ = ((3 : ℝ) ^ 3 * (1 / 2 : ℝ) ^ 20) ^ m := by
          rw [pow_mul, pow_mul, ← mul_pow]
      _ = ((27 : ℝ) / 1048576) ^ m := by norm_num
      _ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hcard_img : (((ΓSeq h₀ k).image List.sum).card : ℝ) ≤ 301 * (m : ℝ) ^ 2 := by
    have hsub : (ΓSeq h₀ k).image List.sum ⊆ Finset.range (3 * L + 1) := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
      exact Finset.mem_range.mpr (by have := (ΓSeq_spec hh k w hw).2.2.2.1; omega)
    have hcle : ((ΓSeq h₀ k).image List.sum).card ≤ 3 * L + 1 :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
    have hLsq := LSeq_le_100_mul_mSeq_sq (by omega : 1 ≤ h₀) k
    have hnat : 3 * L + 1 ≤ 301 * m ^ 2 := by
      have hm2 : 1 ≤ m ^ 2 := by nlinarith
      dsimp only [L, m] at hLsq ⊢; nlinarith
    exact_mod_cast (hcle.trans hnat)
  -- Helper bound using `grouped_transport_sup_bound` for any single `f : ZMod (3^q) → ℝ`
  have hgt : ∀ f : ZMod (3 ^ q) → ℝ,
      |∑ w ∈ ΓSeq h₀ k, wordTransport L q w f x'| ≤
        ((LSeq h₀ 0 : ℝ) ^ 2 + 2) * (301 * (m : ℝ) ^ 2) * haarMean q (fun z => |f z|) := by
    intro f
    have h1 := grouped_transport_sup_bound L q (ΓSeq h₀ k)
      (fun w hw => (ΓSeq_spec hh k w hw).1)
      (fun w hw => (ΓSeq_spec hh k w hw).2.1)
      hF_nn hΩ_nn
      (fun w hw => (ΓSeq_spec hh k w hw).2.2.2.2.trans (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]))
      (fun w hw => wordWeight_le_half_pow (ΓSeq_spec hh k w hw).1 (ΓSeq_spec hh k w hw).2.2.1 (LSeq_ge_100_mul_mSeq hh k))
      (fun _ => f) x'
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    calc |∑ w ∈ ΓSeq h₀ k, wordTransport L q w f x'|
        ≤ ((LSeq h₀ 0 : ℝ) ^ 2 + 1 + (3 : ℝ) ^ q * (1 / 2 : ℝ) ^ (20 * m)) *
            ((((ΓSeq h₀ k).image List.sum).card : ℝ) * haarMean q (fun z => |f z|)) := h1
      _ ≤ ((LSeq h₀ 0 : ℝ) ^ 2 + 2) * ((301 * (m : ℝ) ^ 2) * haarMean q (fun z => |f z|)) := by
          refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hcard_img (haarMean_nonneg fun _ => abs_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) (haarMean_nonneg fun _ => abs_nonneg _)) (by positivity)
      _ = ((LSeq h₀ 0 : ℝ) ^ 2 + 2) * (301 * (m : ℝ) ^ 2) * haarMean q (fun z => |f z|) := by ring
  -- Piece A: `haarMean q |lift ρ_m - ρ_q| ≤ C_tao / m^6`
  have hA : haarMean q (fun z => |syrDensityMod m (coarseProjLe (by omega : m ≤ q) z) - syrDensityMod q z|) ≤
      C_tao / (m : ℝ) ^ 6 := by
    have hmean_eq : haarMean q (fun z => |syrDensityMod m (coarseProjLe (by omega : m ≤ q) z) - syrDensityMod q z|) =
        ∑ z : ZMod (3 ^ (m + m')),
          |Collatz.Theory.syrLaw (m + m') z -
            Collatz.Theory.syrLaw m (Collatz.Wave6.FineScale.coarseProj m m' z) / (3 : ℝ) ^ m'| := by
      unfold haarMean
      rw [zpow_neg, zpow_natCast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hproj : coarseProjLe (by omega : m ≤ q) z = Collatz.Wave6.FineScale.coarseProj m m' z := rfl
      rw [hproj, abs_sub_comm]
      unfold syrDensityMod
      have h3q : (0 : ℝ) < (3 : ℝ) ^ q := by positivity
      rw [← abs_of_pos (inv_pos.mpr h3q), ← abs_mul]
      congr 1
      dsimp only [q]
      rw [pow_add]
      field_simp [show (3 : ℝ) ^ m ≠ 0 by positivity, show (3 : ℝ) ^ m' ≠ 0 by positivity]
    rw [hmean_eq]
    have h1 := htao m m' hm_ge1
    have hrpow : (m : ℝ) ^ (-(6 : ℝ)) = 1 / (m : ℝ) ^ 6 := by
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      rw [Real.rpow_neg hmpos.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    rw [hrpow, mul_one_div] at h1
    exact h1
  -- Piece B: `haarMean q |ρ_q - GoodSum| = 1 - ∑_{v ∈ goodStep m (m^7)} 2^{-S(v)} ≤ C_good / m^6`
  have hB : haarMean q (fun z => |syrDensityMod q z - GoodSum z|) ≤ C_good / (m : ℝ) ^ 6 := by
    have hnn : ∀ z : ZMod (3 ^ q), 0 ≤ syrDensityMod q z - GoodSum z := fun z =>
      sub_nonneg.mpr (wordTransport_finset_le_syrDensityMod (goodStep m ((m : ℝ) ^ 7))
        (fun v hv => (mem_goodBlock.mp (Finset.mem_filter.mp hv).1).1)
        (fun v hv => (mem_goodBlock.mp (Finset.mem_filter.mp hv).1).2.1) z)
    have hcongr : haarMean q (fun z => |syrDensityMod q z - GoodSum z|) =
        haarMean q (fun z => syrDensityMod q z - GoodSum z) := by
      unfold haarMean; congr 1; exact Finset.sum_congr rfl fun z _ => abs_of_nonneg (hnn z)
    rw [hcongr, haarMean_sub]
    have hmean_rho : ∀ r : ℕ, haarMean r (syrDensityMod r) = 1 := fun r => by
      unfold haarMean syrDensityMod
      rw [← Finset.mul_sum, ← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity),
        one_mul, Collatz.Theory.syrLaw_sum_one]
    have hmean_good : haarMean q GoodSum = ∑ v ∈ goodStep m ((m : ℝ) ^ 7), (1 / 2 : ℝ) ^ v.sum := by
      dsimp only [GoodSum]
      rw [haarMean_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvl := (mem_goodBlock.mp (Finset.mem_filter.mp hv).1).1
      rw [wordTransport_mean hvl, hmean_rho m', mul_one]
    rw [hmean_rho q, hmean_good]
    exact hgood m hm_ge1
  have htermA := (le_abs_self _).trans (hgt (fun z => syrDensityMod m (coarseProjLe (by omega : m ≤ q) z) - syrDensityMod q z))
  have htermB := (le_abs_self _).trans (hgt (fun z => syrDensityMod q z - GoodSum z))
  have hpref_nn : 0 ≤ ((LSeq h₀ 0 : ℝ) ^ 2 + 2) * (301 * (m : ℝ) ^ 2) := by positivity
  calc _ ≤ ((LSeq h₀ 0 : ℝ) ^ 2 + 2) * (301 * (m : ℝ) ^ 2) * (C_tao / (m : ℝ) ^ 6) +
          ((LSeq h₀ 0 : ℝ) ^ 2 + 2) * (301 * (m : ℝ) ^ 2) * (C_good / (m : ℝ) ^ 6) :=
        add_le_add (htermA.trans (mul_le_mul_of_nonneg_left hA hpref_nn))
          (htermB.trans (mul_le_mul_of_nonneg_left hB hpref_nn))
    _ = ((LSeq h₀ 0 : ℝ) ^ 2 + 2) * (301 * (m : ℝ) ^ 2) * ((C_tao + C_good) / (m : ℝ) ^ 6) := by ring

/-- Telescoping bound `∑_{k < K} 1 / (h₀ + k)^4 ≤ 2 / h₀^3` for `1 ≤ h₀`. -/
private theorem sum_inv_pow4_shift_le {h₀ : ℕ} (hh : 1 ≤ h₀) (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 : ℝ) / ((h₀ + k : ℕ) : ℝ) ^ 4 ≤ 2 / (h₀ : ℝ) ^ 3 := by
  have htel : ∀ k : ℕ, (1 : ℝ) / ((h₀ + k : ℕ) : ℝ) ^ 2 ≤
      2 * ((1 : ℝ) / ((h₀ + k : ℕ) : ℝ) - (1 : ℝ) / ((h₀ + (k + 1) : ℕ) : ℝ)) := by
    intro k
    have h1 : (0 : ℝ) < ((h₀ + k : ℕ) : ℝ) := by exact_mod_cast (show 0 < h₀ + k by omega)
    have h2 : (0 : ℝ) < ((h₀ + (k + 1) : ℕ) : ℝ) := by exact_mod_cast (show 0 < h₀ + (k + 1) by omega)
    have hsub : (1 : ℝ) / ((h₀ + k : ℕ) : ℝ) - (1 : ℝ) / ((h₀ + (k + 1) : ℕ) : ℝ) =
        1 / (((h₀ + k : ℕ) : ℝ) * ((h₀ + (k + 1) : ℕ) : ℝ)) := by
      field_simp [h1.ne', h2.ne']; push_cast; ring
    rw [hsub, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hle : ((h₀ + (k + 1) : ℕ) : ℝ) ≤ 2 * ((h₀ + k : ℕ) : ℝ) := by
      have : h₀ + (k + 1) ≤ 2 * (h₀ + k) := by omega
      exact_mod_cast this
    nlinarith
  have hsum2 : ∑ k ∈ Finset.range K, (1 : ℝ) / ((h₀ + k : ℕ) : ℝ) ^ 2 ≤ 2 / (h₀ : ℝ) := by
    have htele : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, ((1 : ℝ) / ((h₀ + k : ℕ) : ℝ) - (1 : ℝ) / ((h₀ + (k + 1) : ℕ) : ℝ)) =
        (1 : ℝ) / (h₀ : ℝ) - (1 : ℝ) / ((h₀ + N : ℕ) : ℝ) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    calc ∑ k ∈ Finset.range K, (1 : ℝ) / ((h₀ + k : ℕ) : ℝ) ^ 2
        ≤ 2 * ∑ k ∈ Finset.range K, ((1 : ℝ) / ((h₀ + k : ℕ) : ℝ) - (1 : ℝ) / ((h₀ + (k + 1) : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => htel k
      _ = 2 * ((1 : ℝ) / (h₀ : ℝ) - (1 : ℝ) / ((h₀ + K : ℕ) : ℝ)) := by rw [htele]
      _ ≤ 2 / (h₀ : ℝ) := by
          have : (0 : ℝ) ≤ (1 : ℝ) / ((h₀ + K : ℕ) : ℝ) := by positivity
          calc 2 * ((1 : ℝ) / (h₀ : ℝ) - (1 : ℝ) / ((h₀ + K : ℕ) : ℝ))
              = 2 / (h₀ : ℝ) - 2 * ((1 : ℝ) / ((h₀ + K : ℕ) : ℝ)) := by ring
            _ ≤ 2 / (h₀ : ℝ) := by linarith
  calc ∑ k ∈ Finset.range K, (1 : ℝ) / ((h₀ + k : ℕ) : ℝ) ^ 4
      ≤ ∑ k ∈ Finset.range K, (1 / (h₀ : ℝ) ^ 2) * ((1 : ℝ) / ((h₀ + k : ℕ) : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hle : (h₀ : ℝ) ^ 2 ≤ ((h₀ + k : ℕ) : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show h₀ ≤ h₀ + k by omega)) 2
        rw [one_div_mul_one_div, show ((h₀ + k : ℕ) : ℝ) ^ 4 = ((h₀ + k : ℕ) : ℝ) ^ 2 * ((h₀ + k : ℕ) : ℝ) ^ 2 by ring]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_right hle (by positivity))
    _ = (1 / (h₀ : ℝ) ^ 2) * ∑ k ∈ Finset.range K, (1 : ℝ) / ((h₀ + k : ℕ) : ℝ) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ (1 / (h₀ : ℝ) ^ 2) * (2 / (h₀ : ℝ)) := mul_le_mul_of_nonneg_left hsum2 (by positivity)
    _ = 2 / (h₀ : ℝ) ^ 3 := by ring

/-- **Unconditional Uniform Ternary Atom Floor (`syracuse_density_uniform_unit_floor`, El Jaouhari `β > 0`):**
There exists a strictly positive constant `β > 0` such that for EVERY depth `n ≥ 1` and EVERY
unit residue `y ∈ ZMod (3^n)` (`¬ 3 ∣ y.val`), `β ≤ syrDensityMod n y`!
Proved 100% unconditionally from Wave 6B's `tao_prop_1_14`, Wave 32B's `grouped_transport_sup_bound`
and Chernoff bounds, and the 1-step primitive-root lift `two_pow_surj_mod_pow isPrimRoot2Prime_three`. -/
theorem syracuse_density_uniform_unit_floor :
    ∃ β : ℝ, 0 < β ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ZMod (3 ^ n), ¬ 3 ∣ y.val →
      β ≤ syrDensityMod n y := by
  obtain ⟨C_tao, hCtao, htao⟩ := Collatz.Wave6.FineScale.tao_prop_1_14 6 (by norm_num)
  obtain ⟨C_good, hCgood, hgood⟩ := goodStep_complement_bound_gen 6
  obtain ⟨C_init, hCinit, hinit⟩ := goodStep_complement_bound_gen 1
  set C_step : ℝ := 10002 * 301 * 2 * (C_tao + C_good)
  set h₀ : ℕ := max 100 (max (Nat.ceil (4 * C_init) + 1) (Nat.ceil (4 * C_step) + 1))
  have hh100 : 100 ≤ h₀ := le_max_left _ _
  have hh1 : 1 ≤ h₀ := by omega
  have hh_init : C_init / (LSeq h₀ 0 : ℝ) ≤ 1 / 4 := by
    have h1 : 4 * C_init ≤ (h₀ : ℝ) := by
      have hc : Nat.ceil (4 * C_init) ≤ h₀ := le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
    have hL0 : (LSeq h₀ 0 : ℝ) = 100 * (h₀ : ℝ) := by simp [LSeq]
    rw [hL0, div_le_iff₀ (by positivity)]
    linarith
  have hh_step : C_step / (h₀ : ℝ) ≤ 1 / 4 := by
    have h1 : 4 * C_step ≤ (h₀ : ℝ) := by
      have hc : Nat.ceil (4 * C_step) ≤ h₀ := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
    rw [div_le_iff₀ (by exact_mod_cast (show 0 < h₀ by omega))]
    linarith
  -- Step 1: Show `haarMean (LSeq h₀ 0 + mSeq h₀ 0) (GSeq h₀ 0) ≥ 3 / 4`, hence `∃ z₀, 3/4 ≤ GSeq h₀ 0 z₀`
  have hG0_mean : (3 / 4 : ℝ) ≤ haarMean (LSeq h₀ 0 + mSeq h₀ 0) (GSeq h₀ 0) := by
    have hmean_rho : haarMean (mSeq h₀ 0) (syrDensityMod (mSeq h₀ 0)) = 1 := by
      unfold haarMean syrDensityMod
      rw [← Finset.mul_sum, ← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity),
        one_mul, Collatz.Theory.syrLaw_sum_one]
    have hG0_eq : haarMean (LSeq h₀ 0 + mSeq h₀ 0) (GSeq h₀ 0) =
        ∑ w ∈ ΓSeq h₀ 0, (1 / 2 : ℝ) ^ w.sum := by
      unfold GSeq
      rw [haarMean_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [wordTransport_mean (ΓSeq_spec hh100 0 w hw).1, hmean_rho, mul_one]
    rw [hG0_eq]
    have h1 := hinit (LSeq h₀ 0) (by simp [LSeq]; omega)
    rw [pow_one] at h1
    change (3 / 4 : ℝ) ≤ ∑ w ∈ goodStep (LSeq h₀ 0) ((LSeq h₀ 0 : ℝ) ^ 2), (1 / 2 : ℝ) ^ w.sum
    linarith [h1, hh_init]
  -- Extract a witness cylinder `z₀ : ZMod (3 ^ (LSeq h₀ 0 + mSeq h₀ 0))` with `3/4 ≤ GSeq h₀ 0 z₀`
  set p₀ := LSeq h₀ 0 + mSeq h₀ 0
  have hex_z₀ : ∃ z₀ : ZMod (3 ^ p₀), (3 / 4 : ℝ) ≤ GSeq h₀ 0 z₀ := by
    by_contra hno
    push Not at hno
    have hlt : haarMean p₀ (GSeq h₀ 0) < 3 / 4 := by
      unfold haarMean
      have hcard : (Finset.univ : Finset (ZMod (3 ^ p₀))).card = 3 ^ p₀ := ZMod.card _
      have hsum_lt : ∑ z : ZMod (3 ^ p₀), GSeq h₀ 0 z < ∑ _z : ZMod (3 ^ p₀), (3 / 4 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun z _ => hno z)
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum_lt
      have h3p : (0 : ℝ) < ((3 : ℝ) ^ (-(p₀ : ℤ))) := by positivity
      have hmul := mul_lt_mul_of_pos_left hsum_lt h3p
      refine hmul.trans_eq ?_
      rw [zpow_neg, zpow_natCast, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat,
        inv_mul_cancel₀ (by positivity), one_mul]
    linarith [hG0_mean, hlt]
  obtain ⟨z₀, hz₀⟩ := hex_z₀
  -- Step 2: Telescope `GSeq h₀ 0 → GSeq h₀ K` for ALL `K : ℕ`
  have hL_mono : ∀ K : ℕ, p₀ ≤ LSeq h₀ K + mSeq h₀ K := by
    intro K
    induction K with
    | zero => exact le_rfl
    | succ K ih =>
      have : LSeq h₀ K + mSeq h₀ K ≤ LSeq h₀ (K + 1) + mSeq h₀ (K + 1) := by
        simp [LSeq, mSeq]
      exact ih.trans this
  have htel_drop : ∀ K : ℕ, ∀ x : ZMod (3 ^ (LSeq h₀ K + mSeq h₀ K)),
      GSeq h₀ 0 (coarseProjLe (hL_mono K) x) - GSeq h₀ K x ≤
        ∑ k ∈ Finset.range K,
          ((LSeq h₀ 0 : ℝ) ^ 2 + 2) * (301 * (mSeq h₀ k : ℝ) ^ 2) *
            ((C_tao + C_good) / (mSeq h₀ k : ℝ) ^ 6) := by
    intro K
    induction K with
    | zero =>
      intro x
      have hx : coarseProjLe (hL_mono 0) x = x := by
        rw [coarseProjLe_val_cast, ZMod.natCast_zmod_val]
      simp [hx]
    | succ K ih =>
      intro x
      have hstep_le : LSeq h₀ K + mSeq h₀ K ≤ LSeq h₀ (K + 1) + mSeq h₀ (K + 1) := by
        simp [LSeq, mSeq]
      have h1 := ih (coarseProjLe hstep_le x)
      rw [coarseProjLe_comp] at h1
      have h2 := GSeq_step_drop hh100 hCtao hCgood htao hgood K x
      rw [Finset.sum_range_succ]
      linarith
  -- Step 3: For EVERY `K` and EVERY `x` projecting to `z₀`, `1/2 ≤ syrDensityMod (LSeq h₀ K + mSeq h₀ K) x`
  have hcyl_floor : ∀ K : ℕ, ∀ x : ZMod (3 ^ (LSeq h₀ K + mSeq h₀ K)),
      coarseProjLe (hL_mono K) x = z₀ →
      (1 / 2 : ℝ) ≤ syrDensityMod (LSeq h₀ K + mSeq h₀ K) x := by
    intro K x hx
    have hdrop := htel_drop K x
    rw [hx] at hdrop
    have hsum_err : ∑ k ∈ Finset.range K,
        ((LSeq h₀ 0 : ℝ) ^ 2 + 2) * (301 * (mSeq h₀ k : ℝ) ^ 2) *
          ((C_tao + C_good) / (mSeq h₀ k : ℝ) ^ 6) ≤ 1 / 4 := by
      have hL0sq : (LSeq h₀ 0 : ℝ) ^ 2 + 2 ≤ 10002 * (h₀ : ℝ) ^ 2 := by
        have hL0 : (LSeq h₀ 0 : ℝ) = 100 * (h₀ : ℝ) := by simp [LSeq]
        have hh1' : (1 : ℝ) ≤ (h₀ : ℝ) := by exact_mod_cast hh1
        rw [hL0]; nlinarith
      have hterm : ∀ k ∈ Finset.range K,
          ((LSeq h₀ 0 : ℝ) ^ 2 + 2) * (301 * (mSeq h₀ k : ℝ) ^ 2) *
            ((C_tao + C_good) / (mSeq h₀ k : ℝ) ^ 6) ≤
          (10002 * (h₀ : ℝ) ^ 2 * 301 * (C_tao + C_good)) * ((1 : ℝ) / ((h₀ + k : ℕ) : ℝ) ^ 4) := by
        intro k _
        have hmpos : (0 : ℝ) < (mSeq h₀ k : ℝ) := by dsimp only [mSeq]; positivity
        have hrew : (301 * (mSeq h₀ k : ℝ) ^ 2) * ((C_tao + C_good) / (mSeq h₀ k : ℝ) ^ 6) =
            (301 * (C_tao + C_good)) * ((1 : ℝ) / ((h₀ + k : ℕ) : ℝ) ^ 4) := by
          dsimp only [mSeq]; push_cast; field_simp
        rw [mul_assoc, hrew]
        have hnn : 0 ≤ (301 * (C_tao + C_good)) * ((1 : ℝ) / ((h₀ + k : ℕ) : ℝ) ^ 4) := by positivity
        calc ((LSeq h₀ 0 : ℝ) ^ 2 + 2) * ((301 * (C_tao + C_good)) * ((1 : ℝ) / ((h₀ + k : ℕ) : ℝ) ^ 4))
            ≤ (10002 * (h₀ : ℝ) ^ 2) * ((301 * (C_tao + C_good)) * ((1 : ℝ) / ((h₀ + k : ℕ) : ℝ) ^ 4)) :=
              mul_le_mul_of_nonneg_right hL0sq hnn
          _ = (10002 * (h₀ : ℝ) ^ 2 * 301 * (C_tao + C_good)) * ((1 : ℝ) / ((h₀ + k : ℕ) : ℝ) ^ 4) := by ring
      calc ∑ k ∈ Finset.range K, _
          ≤ ∑ k ∈ Finset.range K,
              (10002 * (h₀ : ℝ) ^ 2 * 301 * (C_tao + C_good)) * ((1 : ℝ) / ((h₀ + k : ℕ) : ℝ) ^ 4) :=
            Finset.sum_le_sum hterm
        _ = (10002 * (h₀ : ℝ) ^ 2 * 301 * (C_tao + C_good)) *
              ∑ k ∈ Finset.range K, (1 : ℝ) / ((h₀ + k : ℕ) : ℝ) ^ 4 := by rw [← Finset.mul_sum]
        _ ≤ (10002 * (h₀ : ℝ) ^ 2 * 301 * (C_tao + C_good)) * (2 / (h₀ : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left (sum_inv_pow4_shift_le hh1 K) (by positivity)
        _ = C_step / (h₀ : ℝ) := by
            dsimp only [C_step]
            have hh_ne : (h₀ : ℝ) ≠ 0 := by exact_mod_cast (show h₀ ≠ 0 by omega)
            field_simp [hh_ne]
        _ ≤ 1 / 4 := hh_step
    have hGK_le : GSeq h₀ K x ≤ syrDensityMod (LSeq h₀ K + mSeq h₀ K) x :=
      wordTransport_finset_le_syrDensityMod (ΓSeq h₀ K)
        (fun w hw => (ΓSeq_spec hh100 K w hw).1)
        (fun w hw => (ΓSeq_spec hh100 K w hw).2.1) x
    linarith [hz₀, hdrop, hsum_err, hGK_le]
  -- Step 4: 1-step primitive-root lift `L (1_{z₀ + 3^p₀ ℤ_3}) ≥ (3 / 2^(2 * 3^p₀)) * 1_{3 ∤ y}`
  set β : ℝ := (3 / (2 : ℝ) ^ (2 * 3 ^ p₀)) * (1 / 2)
  refine ⟨β, by positivity, ?_⟩
  intro n hn y hy
  let N := LSeq h₀ n + mSeq h₀ n
  have hn_le : n ≤ N + 1 := by
    have : mSeq h₀ n = h₀ + n := rfl
    dsimp only [N]; omega
  refine syrDensityMod_ge_of_higher hn hn_le ?_ y hy
  intro x hx
  -- Pick odd lift `Y` of `x : ZMod (3 ^ (N + 1))`
  let Y : ℕ := if x.val % 2 = 1 then x.val else x.val + 3 ^ (N + 1)
  have hY_odd : Y % 2 = 1 := by
    have h3odd : (3 ^ (N + 1)) % 2 = 1 := by rw [Nat.pow_mod]; simp
    dsimp only [Y]; split_ifs <;> omega
  have hY_cast : (Y : ZMod (3 ^ (N + 1))) = x := by
    dsimp only [Y]
    split_ifs
    · exact ZMod.natCast_zmod_val x
    · rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  have hY_ndvd : ¬ 3 ∣ Y := by
    intro hd
    apply hx
    have h3N : 3 ∣ 3 ^ (N + 1) := dvd_pow_self 3 (by omega)
    dsimp only [Y] at hd
    split_ifs at hd
    · exact hd
    · exact (Nat.dvd_add_left h3N).mp hd
  obtain ⟨r₁, hr₁_lt, hr₁_mod⟩ :=
    Collatz.Wave22.MonksAPSufficiencyAndInverseSemigroup.two_pow_surj_mod_pow
      Collatz.Wave22.MonksAPSufficiencyAndInverseSemigroup.isPrimRoot2Prime_three
      (p₀ + 1) (by omega) Y hY_ndvd
  obtain ⟨r₂, hr₂_lt, hr₂_mod⟩ :=
    Collatz.Wave22.MonksAPSufficiencyAndInverseSemigroup.two_pow_surj_mod_pow
      Collatz.Wave22.MonksAPSufficiencyAndInverseSemigroup.isPrimRoot2Prime_three
      (p₀ + 1) (by omega) (3 * z₀.val + 1) (by omega)
  set P₀ := 2 * 3 ^ p₀
  have hr₁_lt' : r₁ < P₀ := by simpa [P₀] using hr₁_lt
  have hr₂_lt' : r₂ < P₀ := by simpa [P₀] using hr₂_lt
  set a : ℕ := if r₁ < r₂ then r₂ - r₁ else P₀ + r₂ - r₁
  have ha_ge1 : 1 ≤ a := by dsimp only [a]; split_ifs <;> omega
  have ha_le : a ≤ P₀ := by dsimp only [a]; split_ifs <;> omega
  have h2P₀ : 2 ^ P₀ ≡ 1 [MOD 3 ^ (p₀ + 1)] := by
    have hper := Collatz.Theory.syrPeriod_pow (p₀ + 1)
    have hpeq : Collatz.Theory.syrPeriod (p₀ + 1) = P₀ := by simp [Collatz.Theory.syrPeriod, P₀]
    rw [hpeq] at hper
    have hcast : ((2 ^ P₀ : ℕ) : ZMod (3 ^ (p₀ + 1))) = ((1 : ℕ) : ZMod (3 ^ (p₀ + 1))) := by
      push_cast; exact hper
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hcong_a : 2 ^ a * Y ≡ 3 * z₀.val + 1 [MOD 3 ^ (p₀ + 1)] := by
    have h1 : 2 ^ a * Y ≡ 2 ^ a * 2 ^ r₁ [MOD 3 ^ (p₀ + 1)] := hr₁_mod.symm.mul_left (2 ^ a)
    rw [← pow_add] at h1
    have h2 : 2 ^ (a + r₁) ≡ 2 ^ r₂ [MOD 3 ^ (p₀ + 1)] := by
      dsimp only [a]
      split_ifs with hlt
      · rw [Nat.sub_add_cancel hlt.le]
      · rw [show P₀ + r₂ - r₁ + r₁ = P₀ + r₂ by omega, pow_add 2 P₀ r₂]
        have hm := h2P₀.mul_right (2 ^ r₂)
        rwa [one_mul] at hm
    exact (h1.trans h2).trans hr₂_mod
  have hmod3 : (2 ^ a * Y) % 3 = 1 := by
    have hd3 : 3 ∣ 3 ^ (p₀ + 1) := dvd_pow_self 3 (by omega)
    have h3 := hcong_a.of_dvd hd3
    rw [Nat.ModEq] at h3
    omega
  set X : ℕ := (2 ^ a * Y - 1) / 3
  have hX_eq : 3 * X + 1 = 2 ^ a * Y := (syrVal_of_preimage_34a hY_odd ha_ge1 hmod3).2.2.2
  have hX_proj : coarseProjLe (hL_mono n) (X : ZMod (3 ^ N)) = z₀ := by
    rw [coarseProjLe_val_cast]
    have hX_mod : X ≡ z₀.val [MOD 3 ^ p₀] := by
      have h3X : 3 * X + 1 ≡ 3 * z₀.val + 1 [MOD 3 * 3 ^ p₀] := by
        rw [hX_eq, ← pow_succ']; exact hcong_a
      exact Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (Nat.ModEq.add_right_cancel' 1 h3X)
    have hcast : (((X : ZMod (3 ^ N)).val : ℕ) : ZMod (3 ^ p₀)) = (X : ZMod (3 ^ p₀)) := by
      rw [ZMod.val_natCast]
      refine (ZMod.natCast_eq_natCast_iff _ _ _).mpr ?_
      exact (Nat.mod_modEq X (3 ^ N)).of_dvd (Nat.pow_dvd_pow 3 (hL_mono n))
    rw [hcast, ← ZMod.natCast_zmod_val z₀]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hX_mod
  -- Drop all terms except `a` in `syrDensity_step_exp N hY_odd`
  have hstep := syrDensity_step_exp N hY_odd
  have hterm_le : (3 / (2 : ℝ) ^ a) * syrDensity N X ≤ syrDensity (N + 1) Y := by
    have hle := hstep.summable.le_tsum a (fun b _ => by split_ifs <;> [exact mul_nonneg (by positivity) (syrDensity_nonneg N _); exact le_rfl])
    rw [hstep.tsum_eq] at hle
    simpa [ha_ge1, hmod3, X] using hle
  have hX_floor : (1 / 2 : ℝ) ≤ syrDensity N X := hcyl_floor n (X : ZMod (3 ^ N)) hX_proj
  have hpow_le : (3 / (2 : ℝ) ^ P₀) ≤ 3 / (2 : ℝ) ^ a :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) ha_le)
  have hY_dens : syrDensity (N + 1) Y = syrDensityMod (N + 1) x := by
    unfold syrDensity; rw [hY_cast]
  rw [← hY_dens]
  calc β = (3 / (2 : ℝ) ^ P₀) * (1 / 2) := rfl
    _ ≤ (3 / (2 : ℝ) ^ a) * syrDensity N X := mul_le_mul hpow_le hX_floor (by norm_num) (by positivity)
    _ ≤ syrDensity (N + 1) Y := hterm_le

/-! ### Deterministic Visit Bound & Theorem 1 (Pointwise Absolute Convergence) -/

/-- Deterministic visit bound: for every odd `y`, there is a constant `C_y > 0` such that for
EVERY odd `z`, the total discounted visit weight `∑_{j ≥ 0, syrOdd z j = y} rDiscProd z j`
is at most `C_y` (at most `1` if `y` is nonperiodic, and `1 / (1 - q_y)` if `y` is periodic). -/
theorem deterministic_visit_bound {y : ℕ} (hy : y % 2 = 1) :
    ∃ C_y : ℝ, 0 < C_y ∧ ∀ z : ℕ, z % 2 = 1 →
      Summable (fun j : ℕ => if syrOdd z j = y then rDiscProd z j else 0) ∧
      (∑' j : ℕ, if syrOdd z j = y then rDiscProd z j else 0) ≤ C_y := by
  by_cases hper : ∃ K : ℕ, 0 < K ∧ syrOdd y K = y
  · -- Periodic case: let `K` be the least positive period of `y`
    let K := Nat.find hper
    have hK_pos : 0 < K := (Nat.find_spec hper).1
    have hK_eq : syrOdd y K = y := (Nat.find_spec hper).2
    have hK_min : ∀ d : ℕ, 0 < d → d < K → syrOdd y d ≠ y := fun d hd hlt h =>
      Nat.find_min hper hlt ⟨hd, h⟩
    set q := rDiscProd y K
    have hq_nn : 0 ≤ q := rDiscProd_nonneg_34a y K
    have hq_lt1 : q < 1 := by
      obtain ⟨K', hK'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
      have h1 : rDiscProd y (K' + 1) = rDiscProd y K' * rDisc (syrOdd y K') := rDiscProd_succ_34a y K'
      have h2 := rDiscProd_le_one_34a y K'
      have h3 := rDisc_lt_one_34a (syrOdd y K')
      have h4 := rDisc_pos_34a (syrOdd_pos_34a hy K')
      have h5 := rDiscProd_pos_34a hy K'
      dsimp only [q]; rw [hK', h1]; nlinarith
    have hmul_K : ∀ s : ℕ, syrOdd y (s * K) = y := by
      intro s
      induction s with
      | zero => simp [syrOdd_zero_34a]
      | succ s ihs => rw [Nat.succ_mul, syrOdd_add_34a, ihs, hK_eq]
    refine ⟨1 / (1 - q), by rw [one_div]; exact inv_pos.mpr (by linarith), fun z hz => ?_⟩
    by_cases hhit : ∃ j : ℕ, syrOdd z j = y
    · let j₀ := Nat.find hhit
      have hj₀_eq : syrOdd z j₀ = y := Nat.find_spec hhit
      have hj₀_min : ∀ j : ℕ, syrOdd z j = y → j₀ ≤ j := fun j hj => Nat.find_min' hhit hj
      -- Every `j` with `syrOdd z j = y` has the form `j = j₀ + t * K`
      have hiff_j : ∀ j : ℕ, syrOdd z j = y ↔ ∃ t : ℕ, j = j₀ + t * K := by
        intro j
        constructor
        · intro hj
          have hge := hj₀_min j hj
          have hd_eq : syrOdd y (j - j₀) = y := by
            calc syrOdd y (j - j₀)
                = syrOdd (syrOdd z j₀) (j - j₀) := by rw [hj₀_eq]
              _ = syrOdd z (j₀ + (j - j₀)) := (syrOdd_add_34a z j₀ (j - j₀)).symm
              _ = syrOdd z j := by rw [Nat.add_sub_cancel' hge]
              _ = y := hj
          have hmod_eq : syrOdd y ((j - j₀) % K) = y := by
            have hdm : ((j - j₀) / K) * K + (j - j₀) % K = j - j₀ := by
              rw [mul_comm]; exact Nat.div_add_mod (j - j₀) K
            rw [← hdm, syrOdd_add_34a, hmul_K] at hd_eq
            exact hd_eq
          have hrem0 : (j - j₀) % K = 0 := by
            by_contra hne
            exact hK_min _ (by omega) (Nat.mod_lt _ hK_pos) hmod_eq
          refine ⟨(j - j₀) / K, ?_⟩
          have hdm := Nat.div_add_mod (j - j₀) K
          rw [hrem0, add_zero, mul_comm] at hdm
          omega
        · rintro ⟨t, rfl⟩
          rw [syrOdd_add_34a, hj₀_eq, hmul_K]
      -- Compute `rDiscProd z (j₀ + t * K) = rDiscProd z j₀ * q ^ t`
      have hprod_t : ∀ t : ℕ, rDiscProd z (j₀ + t * K) = rDiscProd z j₀ * q ^ t := by
        intro t
        rw [rDiscProd_add_34a, hj₀_eq]
        congr 1
        induction t with
        | zero => simp [rDiscProd]
        | succ t iht =>
          rw [Nat.succ_mul, rDiscProd_add_34a, hmul_K t, iht, pow_succ]
      have hinj : Function.Injective (fun t : ℕ => j₀ + t * K) := by
        intro t₁ t₂ h
        dsimp only at h
        have : t₁ * K = t₂ * K := by omega
        exact Nat.eq_of_mul_eq_mul_right hK_pos this
      have hgeom := (hasSum_geometric_of_lt_one hq_nn hq_lt1).mul_left (rDiscProd z j₀)
      have hsum_j : HasSum (fun j : ℕ => if syrOdd z j = y then rDiscProd z j else 0)
          (rDiscProd z j₀ * (1 - q)⁻¹) := by
        refine (hinj.hasSum_iff ?_).mp ?_
        · intro j hj
          split_ifs with h
          · exfalso
            rcases (hiff_j j).mp h with ⟨t, rfl⟩
            exact hj ⟨t, rfl⟩
          · rfl
        · refine hgeom.congr_fun fun t => ?_
          have ht : syrOdd z (j₀ + t * K) = y := (hiff_j _).mpr ⟨t, rfl⟩
          change (if syrOdd z (j₀ + t * K) = y then rDiscProd z (j₀ + t * K) else 0) = rDiscProd z j₀ * q ^ t
          simp only [ht, ↓reduceIte, hprod_t t]
      refine ⟨hsum_j.summable, ?_⟩
      rw [hsum_j.tsum_eq, one_div]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) (rDiscProd_le_one_34a z j₀)
    · have h0 : (fun j : ℕ => if syrOdd z j = y then rDiscProd z j else 0) = fun _ => 0 := by
        funext j
        have hne : syrOdd z j ≠ y := fun hj => hhit ⟨j, hj⟩
        simp [hne]
      rw [h0]
      exact ⟨summable_zero, by rw [tsum_zero]; rw [one_div]; exact inv_nonneg.mpr (by linarith)⟩
  · -- Nonperiodic case: any orbit visits `y` at most once
    refine ⟨1, zero_lt_one, fun z _ => ?_⟩
    by_cases hhit : ∃ j : ℕ, syrOdd z j = y
    · rcases hhit with ⟨j₀, hj₀⟩
      have huniq : ∀ j : ℕ, syrOdd z j = y → j = j₀ := by
        intro j hj
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · apply hper
          refine ⟨j₀ - j, by omega, ?_⟩
          calc syrOdd y (j₀ - j)
              = syrOdd (syrOdd z j) (j₀ - j) := by rw [hj]
            _ = syrOdd z (j + (j₀ - j)) := (syrOdd_add_34a z j (j₀ - j)).symm
            _ = syrOdd z j₀ := by rw [Nat.add_sub_cancel' hlt.le]
            _ = y := hj₀
        · apply hper
          refine ⟨j - j₀, by omega, ?_⟩
          calc syrOdd y (j - j₀)
              = syrOdd (syrOdd z j₀) (j - j₀) := by rw [hj₀]
            _ = syrOdd z (j₀ + (j - j₀)) := (syrOdd_add_34a z j₀ (j - j₀)).symm
            _ = syrOdd z j := by rw [Nat.add_sub_cancel' hgt.le]
            _ = y := hj
      have hfn : (fun j : ℕ => if syrOdd z j = y then rDiscProd z j else 0) =
          fun j => if j = j₀ then rDiscProd z j₀ else 0 := by
        funext j
        by_cases hj : j = j₀
        · subst hj; simp [hj₀]
        · have : syrOdd z j ≠ y := fun h => hj (huniq j h)
          simp [hj, this]
      rw [hfn]
      have hs := hasSum_ite_eq j₀ (rDiscProd z j₀)
      exact ⟨hs.summable, hs.tsum_eq.le.trans (rDiscProd_le_one_34a z j₀)⟩
    · have h0 : (fun j : ℕ => if syrOdd z j = y then rDiscProd z j else 0) = fun _ => 0 := by
        funext j
        have hne : syrOdd z j ≠ y := fun hj => hhit ⟨j, hj⟩
        simp [hne]
      rw [h0]
      exact ⟨summable_zero, by rw [tsum_zero]; norm_num⟩

/-- **Theorem 1A (`syracuse_density_pointwise_abs_summable`):**
For EVERY fixed positive odd integer `y`, the ternary Syracuse density increments are
**absolutely summable** without Cesàro averaging:
`∑_{n = 0}^∞ |ρ_{n + 1}(y) - ρ_n(y)| < ∞`. -/
theorem syracuse_density_pointwise_abs_summable {y : ℕ} (hy : y % 2 = 1) :
    Summable (fun n : ℕ => |syrDensity (n + 1) y - syrDensity n y|) := by
  -- Suffices to show `Summable (fun n => |syrRecipDiff n y|)` since `|Δ_n y| = y * |b_n y|`
  suffices hb : Summable (fun n : ℕ => |syrRecipDiff n y|) by
    have hmul := hb.mul_left (y : ℝ)
    refine hmul.congr fun n => ?_
    unfold syrRecipDiff syrDiff
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
    simp only [hy, ↓reduceIte, abs_div, abs_of_pos hy_pos]
    field_simp [hy_pos.ne']
  obtain ⟨C_y, hCy_pos, hvisit⟩ := deterministic_visit_bound hy
  -- Bound partial sums `∑_{n < N} |b_n y|` uniformly by `∑_{n < y + 1} |E_n y| + C_y * ∑' m, ‖D_m‖₁`
  have hE_fin : ∀ n : ℕ, y < 3 ^ n → extCut n y = 0 := fun n hn => by
    unfold extCut; simp [show ¬ 3 ^ n ≤ y by omega]
  have hbound : ∀ N : ℕ, ∑ n ∈ Finset.range N, |syrRecipDiff n y| ≤
      (∑ n ∈ Finset.range (y + 1), |extCut n y|) +
      C_y * ∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z| := by
    intro N
    have htri : ∀ n : ℕ, |syrRecipDiff n y| ≤
        |extCut n y| + ∑ m ∈ Finset.range n, |discPushIter (n - 1 - m) (locSource m) y| := fun n => by
      rw [syrRecipDiff_decomp n y]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    have hE_le : ∑ n ∈ Finset.range N, |extCut n y| ≤ ∑ n ∈ Finset.range (y + 1), |extCut n y| := by
      have hle_max : ∑ n ∈ Finset.range N, |extCut n y| ≤ ∑ n ∈ Finset.range (max N (y + 1)), |extCut n y| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _)) (fun _ _ _ => abs_nonneg _)
      refine hle_max.trans_eq ?_
      symm
      refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun n _ hn => ?_
      rw [Finset.mem_range, not_lt] at hn
      have h3n : y < 3 ^ n := by
        have h1 : n < 3 ^ n := by
          have : n < 2 ^ n := Nat.lt_two_pow_self
          have : 2 ^ n ≤ 3 ^ n := Nat.pow_le_pow_left (by decide) n
          omega
        omega
      rw [hE_fin n h3n, abs_zero]
    -- Swap `∑_{n < N} ∑_{m < n} |discPushIter (n - 1 - m) (locSource m) y|`
    have hswap : ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range n, |discPushIter (n - 1 - m) (locSource m) y| ≤
        ∑ m ∈ Finset.range N, C_y * ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z| := by
      have hstep_m : ∀ K : ℕ, ∑ n ∈ Finset.range K, ∑ m ∈ Finset.range n, |discPushIter (n - 1 - m) (locSource m) y| =
          ∑ m ∈ Finset.range K, ∑ j ∈ Finset.range (K - 1 - m), |discPushIter j (locSource m) y| := by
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
          rw [hsub, Finset.sum_range_succ, show K - 1 - m = K - 1 - m from rfl]
      rw [hstep_m N]
      refine Finset.sum_le_sum fun m _ => ?_
      have hinner : ∀ j : ℕ, |discPushIter j (locSource m) y| ≤
          ∑ z ∈ Finset.range (3 ^ (m + 1)),
            (if z % 2 = 1 ∧ syrOdd z j = y then rDiscProd z j else 0) * |locSource m z| := by
        intro j
        rw [discPushIter_eq_sum_of_support_lt (fun z hz => locSource_eq_zero_of_ge hz)
          (fun z hz => locSource_eq_zero_of_even hz)]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        split_ifs
        · rw [abs_mul, abs_of_nonneg (rDiscProd_nonneg_34a z j)]
        · simp
      calc ∑ j ∈ Finset.range (N - 1 - m), |discPushIter j (locSource m) y|
          ≤ ∑ j ∈ Finset.range (N - 1 - m), ∑ z ∈ Finset.range (3 ^ (m + 1)),
              (if z % 2 = 1 ∧ syrOdd z j = y then rDiscProd z j else 0) * |locSource m z| :=
            Finset.sum_le_sum fun j _ => hinner j
        _ = ∑ z ∈ Finset.range (3 ^ (m + 1)),
              (∑ j ∈ Finset.range (N - 1 - m),
                if z % 2 = 1 ∧ syrOdd z j = y then rDiscProd z j else 0) * |locSource m z| := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
        _ ≤ ∑ z ∈ Finset.range (3 ^ (m + 1)), C_y * |locSource m z| := by
            refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            by_cases hz : z % 2 = 1
            · have hv := hvisit z hz
              simp only [hz, true_and]
              exact (hv.1.sum_le_tsum (Finset.range (N - 1 - m)) (fun j _ => by split_ifs <;> [exact rDiscProd_nonneg_34a z j; exact le_rfl])).trans hv.2
            · simp [hz, hCy_pos.le]
        _ = C_y * ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z| := by rw [← Finset.mul_sum]
    have hD_le : ∑ m ∈ Finset.range N, C_y * ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z| ≤
        C_y * ∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z| := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (source_l1_summable.sum_le_tsum (Finset.range N) (fun m _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
        hCy_pos.le
    calc ∑ n ∈ Finset.range N, |syrRecipDiff n y|
        ≤ ∑ n ∈ Finset.range N, (|extCut n y| + ∑ m ∈ Finset.range n, |discPushIter (n - 1 - m) (locSource m) y|) :=
          Finset.sum_le_sum fun n _ => htri n
      _ = (∑ n ∈ Finset.range N, |extCut n y|) +
          ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range n, |discPushIter (n - 1 - m) (locSource m) y| :=
          Finset.sum_add_distrib
      _ ≤ _ := add_le_add hE_le (hswap.trans hD_le)
  exact summable_of_sum_range_le (fun _ => abs_nonneg _) hbound

/-- **Theorem 1B (`syracuse_density_pointwise_limit_exists`):**
For EVERY positive odd integer `y`, the ordinary limit `syrLimit y = lim_{n → ∞} ρ_n(y)` exists,
is nonnegative, vanishes if `3 ∣ y`, and is strictly positive (`≥ β > 0`) for EVERY odd unit
`¬ 3 ∣ y`! -/
theorem syracuse_density_pointwise_limit_exists :
    (∀ y : ℕ, y % 2 = 1 →
      Tendsto (fun n : ℕ => syrDensity n y) atTop (nhds (syrLimit y)) ∧ 0 ≤ syrLimit y) ∧
    (∀ y : ℕ, y % 2 = 1 → 3 ∣ y → syrLimit y = 0) ∧
    (∃ β : ℝ, 0 < β ∧ ∀ y : ℕ, y % 2 = 1 → ¬ 3 ∣ y → β ≤ syrLimit y) := by
  have hlim : ∀ y : ℕ, y % 2 = 1 →
      Tendsto (fun n : ℕ => syrDensity n y) atTop (nhds (syrLimit y)) := by
    intro y hy
    have hs : Summable (fun n : ℕ => syrDiff n y) :=
      Summable.of_norm (by simpa only [Real.norm_eq_abs, syrDiff] using syracuse_density_pointwise_abs_summable hy)
    have htel : ∀ N : ℕ, syrDensity N y = syrDensity 0 y + ∑ n ∈ Finset.range N, syrDiff n y := by
      intro N
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; unfold syrDiff; ring
    have hsum_tend := hs.hasSum.tendsto_sum_nat
    have hadd := tendsto_const_nhds (x := syrDensity 0 y) |>.add hsum_tend
    refine hadd.congr fun N => (htel N).symm
  refine ⟨fun y hy => ⟨hlim y hy, ge_of_tendsto' (hlim y hy) (fun n => syrDensity_nonneg n y)⟩, ?_, ?_⟩
  · intro y hy h3
    have h0 : Tendsto (fun n : ℕ => syrDensity n y) atTop (nhds 0) := by
      refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn => syrDensity_zero_of_dvd_three hn h3
    exact tendsto_nhds_unique (hlim y hy) h0
  · obtain ⟨β, hβ_pos, hfloor⟩ := syracuse_density_uniform_unit_floor
    refine ⟨β, hβ_pos, fun y hy h3 => ?_⟩
    refine ge_of_tendsto (hlim y hy) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    apply hfloor n hn (y : ZMod (3 ^ n))
    rw [ZMod.val_natCast]
    intro hd
    exact h3 ((Nat.dvd_mod_iff (dvd_pow_self 3 (by omega))).mp hd)

end UniformAtomFloorAndPointwiseConvergence

/-! ## Section 3: Theorem 2 — Exact Escape-Energy Equivalence (`escape_energy_vanishes_iff_all_orbits_bounded`) -/

section EscapeEnergyEquivalence

/-- Elementary `ℓ²` squared norm on `ℕ → ℝ`. -/
private noncomputable def l2NormSq (f : ℕ → ℝ) : ℝ := ∑' y : ℕ, (f y) ^ 2

/-- Elementary `ℓ²` norm on `ℕ → ℝ`. -/
private noncomputable def l2Norm (f : ℕ → ℝ) : ℝ := Real.sqrt (l2NormSq f)

/-- Localized source `ℓ¹` norm `‖D_m‖₁`. -/
private noncomputable def sourceL1 (m : ℕ) : ℝ :=
  ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z|

/-- Transported component `S_n = ∑_{m < n} A^{n - 1 - m} D_m`. -/
private noncomputable def transMass (n y : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, discPushIter (n - 1 - m) (locSource m) y

/-- Truncated transported head `S_{n, M} = ∑_{m < min M n} A^{n - 1 - m} D_m`. -/
private noncomputable def transHead (M n y : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (min M n), discPushIter (n - 1 - m) (locSource m) y

/-- Truncated transported tail `T_{n, M} = ∑_{min M n ≤ m < n} A^{n - 1 - m} D_m`. -/
private noncomputable def transTail (M n y : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ico (min M n) n, discPushIter (n - 1 - m) (locSource m) y

private theorem l2NormSq_nonneg (f : ℕ → ℝ) : 0 ≤ l2NormSq f :=
  tsum_nonneg fun _ => sq_nonneg _

private theorem l2Norm_nonneg (f : ℕ → ℝ) : 0 ≤ l2Norm f :=
  Real.sqrt_nonneg _

private theorem l2Norm_sq (f : ℕ → ℝ) : (l2Norm f) ^ 2 = l2NormSq f :=
  Real.sq_sqrt (l2NormSq_nonneg f)

/-- Finite Cauchy–Schwarz on `Finset`: `(∑ f * g)^2 ≤ (∑ f^2) * (∑ g^2)`. -/
private theorem finset_cauchy_schwarz {α : Type*} (s : Finset α) (f g : α → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, (f i) ^ 2) * (∑ i ∈ s, (g i) ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq s f g

/-- Finite Minkowski inequality in `ℓ²`: `√(∑ (f + g)^2) ≤ √(∑ f^2) + √(∑ g^2)`. -/
private theorem finset_minkowski {α : Type*} (s : Finset α) (f g : α → ℝ) :
    Real.sqrt (∑ i ∈ s, (f i + g i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, (f i) ^ 2) + Real.sqrt (∑ i ∈ s, (g i) ^ 2) := by
  have hsf : 0 ≤ ∑ i ∈ s, (f i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsg : 0 ≤ ∑ i ∈ s, (g i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs := finset_cauchy_schwarz s f g
  have hprod : ∑ i ∈ s, f i * g i ≤ Real.sqrt (∑ i ∈ s, (f i) ^ 2) * Real.sqrt (∑ i ∈ s, (g i) ^ 2) := by
    calc ∑ i ∈ s, f i * g i
        ≤ |∑ i ∈ s, f i * g i| := le_abs_self _
      _ = Real.sqrt ((∑ i ∈ s, f i * g i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((∑ i ∈ s, (f i) ^ 2) * (∑ i ∈ s, (g i) ^ 2)) := Real.sqrt_le_sqrt hcs
      _ = Real.sqrt (∑ i ∈ s, (f i) ^ 2) * Real.sqrt (∑ i ∈ s, (g i) ^ 2) := Real.sqrt_mul hsf _
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hexp : ∑ i ∈ s, (f i + g i) ^ 2 =
      (∑ i ∈ s, (f i) ^ 2) + 2 * (∑ i ∈ s, f i * g i) + (∑ i ∈ s, (g i) ^ 2) := by
    have h1 : ∀ i, (f i + g i) ^ 2 = (f i) ^ 2 + 2 * (f i * g i) + (g i) ^ 2 := fun i => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, add_sq, Real.sq_sqrt hsf, Real.sq_sqrt hsg]
  linarith

private theorem summable_sq_add {f g : ℕ → ℝ} (hf : Summable (fun y => (f y) ^ 2))
    (hg : Summable (fun y => (g y) ^ 2)) :
    Summable (fun y => (f y + g y) ^ 2) := by
  refine ((hf.add hg).mul_left 2).of_nonneg_of_le (fun _ => sq_nonneg _) fun y => ?_
  nlinarith [sq_nonneg (f y - g y)]

private theorem summable_sq_sub {f g : ℕ → ℝ} (hf : Summable (fun y => (f y) ^ 2))
    (hg : Summable (fun y => (g y) ^ 2)) :
    Summable (fun y => (f y - g y) ^ 2) := by
  refine ((hf.add hg).mul_left 2).of_nonneg_of_le (fun _ => sq_nonneg _) fun y => ?_
  nlinarith [sq_nonneg (f y + g y)]

/-- `ℓ²` triangle inequality `l2Norm (f + g) ≤ l2Norm f + l2Norm g`. -/
private theorem l2Norm_add_le {f g : ℕ → ℝ} (hf : Summable (fun y => (f y) ^ 2))
    (hg : Summable (fun y => (g y) ^ 2)) :
    l2Norm (fun y => f y + g y) ≤ l2Norm f + l2Norm g := by
  have hfg := summable_sq_add hf hg
  have hpart : ∀ N : ℕ, ∑ y ∈ Finset.range N, (f y + g y) ^ 2 ≤ (l2Norm f + l2Norm g) ^ 2 := by
    intro N
    have hm := finset_minkowski (Finset.range N) f g
    have hfN : Real.sqrt (∑ y ∈ Finset.range N, (f y) ^ 2) ≤ l2Norm f :=
      Real.sqrt_le_sqrt (hf.sum_le_tsum (Finset.range N) (fun _ _ => sq_nonneg _))
    have hgN : Real.sqrt (∑ y ∈ Finset.range N, (g y) ^ 2) ≤ l2Norm g :=
      Real.sqrt_le_sqrt (hg.sum_le_tsum (Finset.range N) (fun _ _ => sq_nonneg _))
    have hle : Real.sqrt (∑ y ∈ Finset.range N, (f y + g y) ^ 2) ≤ l2Norm f + l2Norm g :=
      hm.trans (add_le_add hfN hgN)
    exact (Real.sqrt_le_iff.mp hle).2
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _), ?_⟩
  exact le_of_tendsto hfg.hasSum.tendsto_sum_nat (Eventually.of_forall hpart)

/-- Finite sum of convergent real sequences converges to the sum of their limits. -/
private theorem tendsto_finset_sum_34a {α : Type*} (s : Finset α) (F : α → ℕ → ℝ) (L : α → ℝ)
    (hFL : ∀ a ∈ s, Tendsto (F a) atTop (nhds (L a))) :
    Tendsto (fun n => ∑ a ∈ s, F a n) atTop (nhds (∑ a ∈ s, L a)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hFL a (Finset.mem_cons_self _ _)).add
      (ih fun b hb => hFL b (Finset.mem_cons_of_mem hb))

/-- `sourceL1` is summable (repackaged from `source_l1_summable`). -/
private theorem sourceL1_summable : Summable sourceL1 := source_l1_summable

/-- The `ℓ¹` tail `∑' k, sourceL1 (k + M)` converges to `0` as `M → ∞`. -/
private theorem sourceL1_tail_tendsto_zero :
    Tendsto (fun M : ℕ => ∑' k : ℕ, sourceL1 (k + M)) atTop (nhds 0) := by
  have h1 : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, sourceL1 m) atTop (nhds (∑' m : ℕ, sourceL1 m)) :=
    sourceL1_summable.hasSum.tendsto_sum_nat
  have hrew : ∀ M : ℕ, ∑' k : ℕ, sourceL1 (k + M) =
      (∑' m : ℕ, sourceL1 m) - ∑ m ∈ Finset.range M, sourceL1 m := by
    intro M
    have hsp := sourceL1_summable.sum_add_tsum_nat_add M
    linarith
  simp_rw [hrew]
  simpa using (tendsto_const_nhds (x := ∑' m : ℕ, sourceL1 m)).sub h1

/-- Exterior `ℓ²` norm `l2Norm (extCut n)` decays to `0` as `n → ∞`. -/
private theorem extCut_l2Norm_tendsto_zero :
    Tendsto (fun n : ℕ => l2Norm (extCut n)) atTop (nhds 0) := by
  refine squeeze_zero (fun n => l2Norm_nonneg _)
    (fun n => Real.sqrt_le_sqrt (exterior_l2_decay n).2) ?_
  have hg : Tendsto (fun n : ℕ => 24 * (2 / 3 : ℝ) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)).const_mul 24
  simpa using hg.sqrt

private theorem tendsto_sub_one_sub_atTop (m : ℕ) :
    Tendsto (fun n : ℕ => n - 1 - m) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨b + 1 + m, fun n hn => by omega⟩

private theorem finset_range_prod_le_prod_34a {f g : ℕ → ℝ} (k : ℕ)
    (hf : ∀ i ∈ Finset.range k, 0 ≤ f i) (hfg : ∀ i ∈ Finset.range k, f i ≤ g i) :
    ∏ i ∈ Finset.range k, f i ≤ ∏ i ∈ Finset.range k, g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hfk_nn : 0 ≤ ∏ i ∈ Finset.range k, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    have hgk_nn : 0 ≤ g k :=
      le_trans (hf k (Finset.mem_range.mpr (Nat.lt_succ_self k))) (hfg k (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    exact mul_le_mul
      (ih (fun i hi => hf i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))
          (fun i hi => hfg i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))))
      (hfg k (Finset.mem_range.mpr (Nat.lt_succ_self k)))
      (hf k (Finset.mem_range.mpr (Nat.lt_succ_self k)))
      (le_trans hfk_nn (ih (fun i hi => hf i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))
          (fun i hi => hfg i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))))

/-- Reverse `ℓ²` triangle inequality `|l2Norm f - l2Norm g| ≤ l2Norm (f - g)`. -/
private theorem abs_l2Norm_sub_le {f g : ℕ → ℝ} (hf : Summable (fun y => (f y) ^ 2))
    (hg : Summable (fun y => (g y) ^ 2)) :
    |l2Norm f - l2Norm g| ≤ l2Norm (fun y => f y - g y) := by
  have hsub := summable_sq_sub hf hg
  have hsub' : Summable (fun y => (g y - f y) ^ 2) := summable_sq_sub hg hf
  have h1 : l2Norm f ≤ l2Norm g + l2Norm (fun y => f y - g y) := by
    have heq : f = fun y => g y + (f y - g y) := by funext y; ring
    conv_lhs => rw [heq]
    exact l2Norm_add_le hg hsub
  have h2 : l2Norm g ≤ l2Norm f + l2Norm (fun y => f y - g y) := by
    have heq : g = fun y => f y + (g y - f y) := by funext y; ring
    have hsym : l2Norm (fun y => g y - f y) = l2Norm (fun y => f y - g y) := by
      unfold l2Norm l2NormSq; congr 1; exact tsum_congr fun y => by ring
    rw [← hsym]
    conv_lhs => rw [heq]
    exact l2Norm_add_le hf hsub'
  rw [abs_le]; constructor <;> linarith

/-- `ℓ²` norm of a finitely supported function is bounded by its `ℓ¹` norm. -/
private theorem l2Norm_le_l1_of_support_lt {f : ℕ → ℝ} {B : ℕ} (hf : ∀ y, B ≤ y → f y = 0) :
    Summable (fun y => (f y) ^ 2) ∧ l2Norm f ≤ ∑ y ∈ Finset.range B, |f y| := by
  have hsum : Summable (fun y => (f y) ^ 2) :=
    summable_of_ne_finset_zero (s := Finset.range B) fun y hy => by
      rw [Finset.mem_range, not_lt] at hy; simp [hf y hy]
  refine ⟨hsum, ?_⟩
  have hsq : l2NormSq f ≤ (∑ y ∈ Finset.range B, |f y|) ^ 2 := by
    unfold l2NormSq
    rw [tsum_eq_sum (s := Finset.range B) (fun y hy => by rw [Finset.mem_range, not_lt] at hy; simp [hf y hy])]
    have hgen : ∀ s : Finset ℕ, ∑ y ∈ s, (f y) ^ 2 ≤ (∑ y ∈ s, |f y|) ^ 2 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, add_sq, sq_abs]
        have hnn : 0 ≤ 2 * |f a| * ∑ y ∈ s, |f y| :=
          mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        linarith
    exact hgen (Finset.range B)
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, hsq⟩

/-- Support bound for `syrOdd z k`: `syrOdd z k ≤ 2^k * z` for odd `z`. -/
private theorem syrOdd_le_two_pow_mul {z : ℕ} (hz : z % 2 = 1) (k : ℕ) :
    syrOdd z k ≤ 2 ^ k * z := by
  induction k with
  | zero => simp [syrOdd_zero_34a]
  | succ k ih =>
    rw [syrOdd_succ_34a]
    calc syr (syrOdd z k) ≤ 2 * syrOdd z k := syr_le_two_mul_34a (syrOdd_odd_34a hz k)
      _ ≤ 2 * (2 ^ k * z) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) * z := by rw [pow_succ']; ring

/-- Support bound and `ℓ¹` contraction for `discPushIter k (locSource m)`. -/
private theorem discPushIter_locSource_support (m k y : ℕ) (hy : 2 ^ k * 3 ^ (m + 1) ≤ y) :
    discPushIter k (locSource m) y = 0 := by
  rw [discPushIter_eq_sum_of_support_lt (fun z hz => locSource_eq_zero_of_ge hz)
    (fun z hz => locSource_eq_zero_of_even hz)]
  refine Finset.sum_eq_zero fun z hz => ?_
  rw [Finset.mem_range] at hz
  split_ifs with h
  · exfalso
    have h1 := syrOdd_le_two_pow_mul h.1 k
    have h2 : 0 < 2 ^ k := by positivity
    nlinarith
  · rfl

private theorem discPushIter_locSource_l1_le (m k : ℕ) :
    ∑ y ∈ Finset.range (2 ^ k * 3 ^ (m + 1)), |discPushIter k (locSource m) y| ≤ sourceL1 m := by
  have h1 : ∀ y ∈ Finset.range (2 ^ k * 3 ^ (m + 1)),
      |discPushIter k (locSource m) y| ≤
        ∑ z ∈ Finset.range (3 ^ (m + 1)),
          if z % 2 = 1 ∧ syrOdd z k = y then |locSource m z| else 0 := by
    intro y _
    rw [discPushIter_eq_sum_of_support_lt (fun z hz => locSource_eq_zero_of_ge hz)
      (fun z hz => locSource_eq_zero_of_even hz)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    split_ifs
    · rw [abs_mul, abs_of_nonneg (rDiscProd_nonneg_34a z k)]
      exact mul_le_of_le_one_left (abs_nonneg _) (rDiscProd_le_one_34a z k)
    · simp
  calc ∑ y ∈ Finset.range (2 ^ k * 3 ^ (m + 1)), |discPushIter k (locSource m) y|
      ≤ ∑ y ∈ Finset.range (2 ^ k * 3 ^ (m + 1)),
          ∑ z ∈ Finset.range (3 ^ (m + 1)),
            if z % 2 = 1 ∧ syrOdd z k = y then |locSource m z| else 0 := Finset.sum_le_sum h1
    _ = ∑ z ∈ Finset.range (3 ^ (m + 1)),
          ∑ y ∈ Finset.range (2 ^ k * 3 ^ (m + 1)),
            if z % 2 = 1 ∧ syrOdd z k = y then |locSource m z| else 0 := Finset.sum_comm
    _ ≤ ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z| := by
        refine Finset.sum_le_sum fun z hz => ?_
        rw [Finset.mem_range] at hz
        by_cases hzo : z % 2 = 1
        · have hlt : syrOdd z k < 2 ^ k * 3 ^ (m + 1) := by
            have := syrOdd_le_two_pow_mul hzo k
            have h2 : 0 < 2 ^ k := by positivity
            nlinarith
          rw [Finset.sum_eq_single (syrOdd z k)]
          · simp [hzo]
          · intro y _ hne; simp [Ne.symm hne]
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hlt))
        · simp [hzo]

/-- Support bound and uniform `ℓ²` tail bound for `transTail M n` and `transMass n`. -/
private theorem transMass_support_lt (n y : ℕ) (hy : 2 ^ n * 3 ^ (n + 1) ≤ y) :
    transMass n y = 0 := by
  unfold transMass
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Finset.mem_range] at hm
  refine discPushIter_locSource_support m (n - 1 - m) y ?_
  have h2 : 2 ^ (n - 1 - m) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 3 ^ (m + 1) ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact le_trans (Nat.mul_le_mul h2 h3) hy

private theorem transHead_support_lt (M n y : ℕ) (hy : 2 ^ n * 3 ^ (n + 1) ≤ y) :
    transHead M n y = 0 := by
  unfold transHead
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Finset.mem_range] at hm
  refine discPushIter_locSource_support m (n - 1 - m) y ?_
  have h2 : 2 ^ (n - 1 - m) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 3 ^ (m + 1) ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact le_trans (Nat.mul_le_mul h2 h3) hy

private theorem transTail_support_lt (M n y : ℕ) (hy : 2 ^ n * 3 ^ (n + 1) ≤ y) :
    transTail M n y = 0 := by
  unfold transTail
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Finset.mem_Ico] at hm
  refine discPushIter_locSource_support m (n - 1 - m) y ?_
  have h2 : 2 ^ (n - 1 - m) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 3 ^ (m + 1) ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact le_trans (Nat.mul_le_mul h2 h3) hy

private theorem transMass_eq_head_add_tail (M n y : ℕ) :
    transMass n y = transHead M n y + transTail M n y := by
  unfold transMass transHead transTail
  have h1 : Finset.range (min M n) = Finset.Ico 0 (min M n) := by ext; simp
  have h2 : Finset.range n = Finset.Ico 0 n := by ext; simp
  rw [h1, h2, Finset.sum_Ico_consecutive _ (Nat.zero_le _) (min_le_right M n)]

private theorem transTail_l2_le (M n : ℕ) :
    l2Norm (transTail M n) ≤ ∑' k : ℕ, sourceL1 (k + M) := by
  have h1 := (l2Norm_le_l1_of_support_lt (transTail_support_lt M n)).2
  have hl1 : ∑ y ∈ Finset.range (2 ^ n * 3 ^ (n + 1)), |transTail M n y| ≤
      ∑ m ∈ Finset.Ico (min M n) n, sourceL1 m := by
    calc ∑ y ∈ Finset.range (2 ^ n * 3 ^ (n + 1)), |transTail M n y|
        ≤ ∑ y ∈ Finset.range (2 ^ n * 3 ^ (n + 1)),
            ∑ m ∈ Finset.Ico (min M n) n, |discPushIter (n - 1 - m) (locSource m) y| :=
          Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m ∈ Finset.Ico (min M n) n,
            ∑ y ∈ Finset.range (2 ^ n * 3 ^ (n + 1)), |discPushIter (n - 1 - m) (locSource m) y| :=
          Finset.sum_comm
      _ ≤ ∑ m ∈ Finset.Ico (min M n) n, sourceL1 m := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_Ico] at hm
          have hsub : Finset.range (2 ^ (n - 1 - m) * 3 ^ (m + 1)) ⊆ Finset.range (2 ^ n * 3 ^ (n + 1)) := by
            refine Finset.range_mono (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
              (Nat.pow_le_pow_right (by decide) (by omega)))
          have heq : ∑ y ∈ Finset.range (2 ^ n * 3 ^ (n + 1)), |discPushIter (n - 1 - m) (locSource m) y| =
              ∑ y ∈ Finset.range (2 ^ (n - 1 - m) * 3 ^ (m + 1)), |discPushIter (n - 1 - m) (locSource m) y| := by
            symm
            refine Finset.sum_subset hsub fun y _ hnot => ?_
            rw [Finset.mem_range, not_lt] at hnot
            rw [discPushIter_locSource_support m (n - 1 - m) y hnot, abs_zero]
          rw [heq]
          exact discPushIter_locSource_l1_le m (n - 1 - m)
  refine h1.trans (hl1.trans ?_)
  by_cases hMn : M ≤ n
  · rw [min_eq_left hMn]
    have hsum_shift : Summable (fun k : ℕ => sourceL1 (k + M)) :=
      (summable_nat_add_iff M).mpr source_l1_summable
    have hrew : ∑ m ∈ Finset.Ico M n, sourceL1 m = ∑ k ∈ Finset.range (n - M), sourceL1 (k + M) := by
      refine Finset.sum_nbij (fun m => m - M)
        (fun m hm => Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hm; omega))
        (fun m₁ hm₁ m₂ hm₂ h => by simp only [Finset.mem_coe, Finset.mem_Ico] at hm₁ hm₂; dsimp only at h; omega)
        (fun k hk => by
          simp only [Finset.mem_coe, Finset.mem_range] at hk
          exact ⟨k + M, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩)
        (fun m hm => by rw [Finset.mem_Ico] at hm; rw [Nat.sub_add_cancel hm.1])
    rw [hrew]
    exact hsum_shift.sum_le_tsum (Finset.range (n - M)) (fun k _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · rw [min_eq_right (by omega : n ≤ M), Finset.Ico_self, Finset.sum_empty]
    exact tsum_nonneg fun k => Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem escapeEnergy_eq_l2NormSq (n : ℕ) :
    escapeEnergy n = l2NormSq (syrRecipDiff n) := by
  unfold escapeEnergy l2NormSq syrRecipDiff syrDiff
  refine tsum_congr fun y => ?_
  split_ifs <;> simp [div_pow]

/-- Limit of `rDiscProd z` exists since it is antitone and bounded below by `0`. -/
private noncomputable def rDiscInf (z : ℕ) : ℝ := ⨅ k : ℕ, rDiscProd z k

private theorem rDiscProd_tendsto_rDiscInf (z : ℕ) :
    Tendsto (rDiscProd z) atTop (nhds (rDiscInf z)) :=
  tendsto_atTop_ciInf (rDiscProd_antitone_34a z) ⟨0, by rintro _ ⟨k, rfl⟩; exact rDiscProd_nonneg_34a z k⟩

private theorem rDiscInf_le_rDiscProd (z k : ℕ) : rDiscInf z ≤ rDiscProd z k :=
  ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact rDiscProd_nonneg_34a z j⟩ k

/-- For every fixed `M`, `l2NormSq (transHead M n)` converges as `n → ∞`. -/
private theorem transHead_l2NormSq_converges (M : ℕ) :
    ∃ L_M : ℝ, Tendsto (fun n : ℕ => l2NormSq (transHead M n)) atTop (nhds L_M) := by
  let I_M : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range M).sigma (fun m => (Finset.range (3 ^ (m + 1))).filter (fun z => z % 2 = 1))
  -- For `n ≥ M`, expand `l2NormSq (transHead M n)` as a double sum over `I_M × I_M`
  have hexp : ∀ n : ℕ, M ≤ n →
      l2NormSq (transHead M n) =
        ∑ p ∈ I_M, ∑ q ∈ I_M,
          locSource p.1 p.2 * locSource q.1 q.2 *
            (if syrOdd p.2 (n - 1 - p.1) = syrOdd q.2 (n - 1 - q.1)
             then rDiscProd p.2 (n - 1 - p.1) * rDiscProd q.2 (n - 1 - q.1) else 0) := by
    intro n hn
    unfold l2NormSq
    rw [tsum_eq_sum (s := Finset.range (2 ^ n * 3 ^ (n + 1))) (fun y hy => by
      rw [Finset.mem_range, not_lt] at hy; simp [transHead_support_lt M n y hy])]
    have hval : ∀ y : ℕ, transHead M n y =
        ∑ p ∈ I_M, locSource p.1 p.2 *
          (if syrOdd p.2 (n - 1 - p.1) = y then rDiscProd p.2 (n - 1 - p.1) else 0) := by
      intro y
      unfold transHead
      rw [min_eq_left hn]
      simp_rw [discPushIter_eq_sum_of_support_lt (fun z hz => locSource_eq_zero_of_ge hz)
        (fun z hz => locSource_eq_zero_of_even hz)]
      dsimp only [I_M]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only
      by_cases h1 : z % 2 = 1 <;> by_cases h2 : syrOdd z (n - 1 - m) = y <;> simp [h1, h2, mul_comm]
    simp_rw [hval, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hp_mem := Finset.mem_sigma.mp hp
    have hp_m : p.1 < M := Finset.mem_range.mp hp_mem.1
    have hp_z : p.2 < 3 ^ (p.1 + 1) ∧ p.2 % 2 = 1 := by
      have := Finset.mem_filter.mp hp_mem.2
      exact ⟨Finset.mem_range.mp this.1, this.2⟩
    have hp_lt : syrOdd p.2 (n - 1 - p.1) < 2 ^ n * 3 ^ (n + 1) := by
      have h1 := syrOdd_le_two_pow_mul hp_z.2 (n - 1 - p.1)
      have h2 : 2 ^ (n - 1 - p.1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 3 ^ (p.1 + 1) ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpos2 : 0 < 2 ^ (n - 1 - p.1) := by positivity
      calc syrOdd p.2 (n - 1 - p.1) ≤ 2 ^ (n - 1 - p.1) * p.2 := h1
        _ < 2 ^ (n - 1 - p.1) * 3 ^ (p.1 + 1) := Nat.mul_lt_mul_of_pos_left hp_z.1 hpos2
        _ ≤ 2 ^ n * 3 ^ (n + 1) := Nat.mul_le_mul h2 h3
    rw [Finset.sum_eq_single (syrOdd p.2 (n - 1 - p.1))]
    · simp only [↓reduceIte]
      by_cases h1 : syrOdd p.2 (n - 1 - p.1) = syrOdd q.2 (n - 1 - q.1)
      · simp only [h1, ↓reduceIte]; ring
      · have h2 : syrOdd q.2 (n - 1 - q.1) ≠ syrOdd p.2 (n - 1 - p.1) := Ne.symm h1
        simp only [h1, h2, ↓reduceIte]; ring
    · intro y _ hne
      simp [Ne.symm hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hp_lt))
  -- Explicit limit for each pair `(p, q)` by determinism of `syrOdd`
  let c : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) → ℝ := fun p q =>
    if ∃ n₀ : ℕ, M ≤ n₀ ∧ syrOdd p.2 (n₀ - 1 - p.1) = syrOdd q.2 (n₀ - 1 - q.1)
    then locSource p.1 p.2 * locSource q.1 q.2 * (rDiscInf p.2 * rDiscInf q.2)
    else 0
  have hpair : ∀ p ∈ I_M, ∀ q ∈ I_M,
      Tendsto (fun n : ℕ =>
        locSource p.1 p.2 * locSource q.1 q.2 *
          (if syrOdd p.2 (n - 1 - p.1) = syrOdd q.2 (n - 1 - q.1)
           then rDiscProd p.2 (n - 1 - p.1) * rDiscProd q.2 (n - 1 - q.1) else 0))
        atTop (nhds (c p q)) := by
    intro p hp q hq
    have hp_m : p.1 < M := Finset.mem_range.mp (Finset.mem_sigma.mp hp).1
    have hq_m : q.1 < M := Finset.mem_range.mp (Finset.mem_sigma.mp hq).1
    dsimp only [c]
    by_cases hmeet : ∃ n₀ : ℕ, M ≤ n₀ ∧ syrOdd p.2 (n₀ - 1 - p.1) = syrOdd q.2 (n₀ - 1 - q.1)
    · simp only [hmeet, ↓reduceIte]
      rcases hmeet with ⟨n₀, hn₀M, hmeq⟩
      have hshift_p : Tendsto (fun n : ℕ => rDiscProd p.2 (n - 1 - p.1)) atTop (nhds (rDiscInf p.2)) :=
        (rDiscProd_tendsto_rDiscInf p.2).comp (tendsto_sub_one_sub_atTop p.1)
      have hshift_q : Tendsto (fun n : ℕ => rDiscProd q.2 (n - 1 - q.1)) atTop (nhds (rDiscInf q.2)) :=
        (rDiscProd_tendsto_rDiscInf q.2).comp (tendsto_sub_one_sub_atTop q.1)
      have hprod := (hshift_p.mul hshift_q).const_mul (locSource p.1 p.2 * locSource q.1 q.2)
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop n₀] with n hn
      have hsync : syrOdd p.2 (n - 1 - p.1) = syrOdd q.2 (n - 1 - q.1) := by
        have hp1 : n - 1 - p.1 = (n₀ - 1 - p.1) + (n - n₀) := by omega
        have hq1 : n - 1 - q.1 = (n₀ - 1 - q.1) + (n - n₀) := by omega
        rw [hp1, hq1, syrOdd_add_34a, syrOdd_add_34a, hmeq]
      simp [hsync]
    · simp only [hmeet, ↓reduceIte]
      refine tendsto_atTop_of_eventually_const (i₀ := M) fun n hn => ?_
      have hne : syrOdd p.2 (n - 1 - p.1) ≠ syrOdd q.2 (n - 1 - q.1) := fun h => hmeet ⟨n, hn, h⟩
      simp [hne]
  refine ⟨∑ p ∈ I_M, ∑ q ∈ I_M, c p q, ?_⟩
  have hfin_tend : Tendsto (fun n : ℕ =>
      ∑ p ∈ I_M, ∑ q ∈ I_M,
        locSource p.1 p.2 * locSource q.1 q.2 *
          (if syrOdd p.2 (n - 1 - p.1) = syrOdd q.2 (n - 1 - q.1)
           then rDiscProd p.2 (n - 1 - p.1) * rDiscProd q.2 (n - 1 - q.1) else 0))
      atTop (nhds (∑ p ∈ I_M, ∑ q ∈ I_M, c p q)) :=
    tendsto_finset_sum_34a I_M _ _ fun p hp => tendsto_finset_sum_34a I_M _ _ fun q hq => hpair p hp q hq
  refine hfin_tend.congr' ?_
  filter_upwards [eventually_ge_atTop M] with n hn
  exact (hexp n hn).symm

/-- **Theorem 2A (`escape_energy_limit_exists`):** The ordinary limit `lim_{n → ∞} ℰ_n` exists. -/
theorem escape_energy_limit_exists :
    ∃ L : ℝ, Tendsto escapeEnergy atTop (nhds L) := by
  -- Show `fun n => l2Norm (syrRecipDiff n)` is a Cauchy sequence in `ℝ`
  have hcauchy : CauchySeq (fun n : ℕ => l2Norm (syrRecipDiff n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := (tendsto_order.mp sourceL1_tail_tendsto_zero).2 (ε / 6) (by linarith) |>.exists
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp extCut_l2Norm_tendsto_zero).2 (ε / 6) (by linarith))
    -- Fixed-`M` head `l2Norm (transHead M n)` converges, hence is Cauchy
    obtain ⟨L_M, hLM⟩ := transHead_l2NormSq_converges M
    have hhead_cauchy : CauchySeq (fun n : ℕ => l2Norm (transHead M n)) := (hLM.sqrt).cauchySeq
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hhead_cauchy (ε / 3) (by linarith)
    refine ⟨max N₁ N₂, fun n hn m hm => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hm1 : N₁ ≤ m := le_trans (le_max_left _ _) hm
    have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
    have hm2 : N₂ ≤ m := le_trans (le_max_right _ _) hm
    have happrox : ∀ k : ℕ, |l2Norm (syrRecipDiff k) - l2Norm (transHead M k)| ≤
        l2Norm (extCut k) + ∑' j : ℕ, sourceL1 (j + M) := by
      intro k
      have hdecomp : syrRecipDiff k = fun y => extCut k y + transMass k y := by
        funext y; exact syrRecipDiff_decomp k y
      have hsum_e := (exterior_l2_decay k).1
      have hsum_h := (l2Norm_le_l1_of_support_lt (transHead_support_lt M k)).1
      have hsum_t := (l2Norm_le_l1_of_support_lt (transTail_support_lt M k)).1
      have hsum_s := (l2Norm_le_l1_of_support_lt (transMass_support_lt k)).1
      have hsum_b : Summable (fun y => (syrRecipDiff k y) ^ 2) := by
        rw [hdecomp]; exact summable_sq_add hsum_e hsum_s
      have hdiff_eq : (fun y => syrRecipDiff k y - transHead M k y) = fun y => extCut k y + transTail M k y := by
        funext y
        have hd := syrRecipDiff_decomp k y
        change syrRecipDiff k y = extCut k y + transMass k y at hd
        rw [hd, transMass_eq_head_add_tail M k y]; ring
      calc |l2Norm (syrRecipDiff k) - l2Norm (transHead M k)|
          ≤ l2Norm (fun y => syrRecipDiff k y - transHead M k y) := abs_l2Norm_sub_le hsum_b hsum_h
        _ = l2Norm (fun y => extCut k y + transTail M k y) := by rw [hdiff_eq]
        _ ≤ l2Norm (extCut k) + l2Norm (transTail M k) := l2Norm_add_le hsum_e hsum_t
        _ ≤ l2Norm (extCut k) + ∑' j : ℕ, sourceL1 (j + M) := add_le_add le_rfl (transTail_l2_le M k)
    have ha_n := happrox n
    have ha_m := happrox m
    have hd_nm : |l2Norm (transHead M n) - l2Norm (transHead M m)| < ε / 3 := by
      simpa [Real.dist_eq] using hN₂ n hn2 m hm2
    rw [Real.dist_eq]
    have htri : |l2Norm (syrRecipDiff n) - l2Norm (syrRecipDiff m)| ≤
        |l2Norm (syrRecipDiff n) - l2Norm (transHead M n)| +
        |l2Norm (transHead M n) - l2Norm (transHead M m)| +
        |l2Norm (syrRecipDiff m) - l2Norm (transHead M m)| := by
      have h1 := abs_sub_le (l2Norm (syrRecipDiff n)) (l2Norm (transHead M n)) (l2Norm (syrRecipDiff m))
      have h2 := abs_sub_le (l2Norm (transHead M n)) (l2Norm (transHead M m)) (l2Norm (syrRecipDiff m))
      rw [abs_sub_comm (l2Norm (transHead M m))] at h2
      linarith
    linarith [hN₁ n hn1, hN₁ m hm1, hM]
  obtain ⟨ℓ, hℓ⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨ℓ ^ 2, ?_⟩
  have hsq := hℓ.pow 2
  refine hsq.congr fun n => ?_
  rw [l2Norm_sq, escapeEnergy_eq_l2NormSq]

/-- Every eventually periodic odd orbit has `rDiscProd z k → 0`. -/
private theorem rDiscProd_tendsto_zero_of_bdd {z : ℕ} (hz : z % 2 = 1)
    (hbdd : BddAbove (Set.range (fun k : ℕ => Collatz.iter k z))) :
    Tendsto (rDiscProd z) atTop (nhds 0) := by
  -- Bounded `Collatz.iter` implies bounded `syrOdd z`, hence `syrOdd z` repeats (`t₀ < t₁`)
  obtain ⟨B, hB⟩ := hbdd
  have hsyr_bdd : ∀ k : ℕ, syrOdd z k ≤ B := by
    intro k
    have hanch := (syr_scaled_product_eq_sum hz k).1
    rw [hanch]
    exact hB ⟨syrValSum z k + k, rfl⟩
  -- Pigeonhole on `Fin (B + 2) → Fin (B + 1)`
  have hrep : ∃ t₀ K : ℕ, 0 < K ∧ syrOdd z (t₀ + K) = syrOdd z t₀ := by
    let f : Fin (B + 2) → Fin (B + 1) := fun i => ⟨syrOdd z i.1, Nat.lt_succ_of_le (hsyr_bdd i.1)⟩
    have hnotinj : ¬ Function.Injective f := by
      intro hinj
      have hcard := Fintype.card_le_of_injective f hinj
      simp at hcard
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨i, j, hij, hne⟩
    have hval : syrOdd z i.1 = syrOdd z j.1 := congrArg Fin.val hij
    have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · exact ⟨i.1, j.1 - i.1, by omega, by rw [Nat.add_sub_cancel' hlt.le]; exact hval.symm⟩
    · exact ⟨j.1, i.1 - j.1, by omega, by rw [Nat.add_sub_cancel' hgt.le]; exact hval⟩
  rcases hrep with ⟨t₀, K, hK_pos, hK_eq⟩
  set y := syrOdd z t₀
  have hy_odd : y % 2 = 1 := syrOdd_odd_34a hz t₀
  have hy_per : syrOdd y K = y := by dsimp only [y]; rw [← syrOdd_add_34a, hK_eq]
  set q := rDiscProd y K
  have hq_nn : 0 ≤ q := rDiscProd_nonneg_34a y K
  have hq_lt1 : q < 1 := by
    obtain ⟨K', hK'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
    have h1 := rDiscProd_succ_34a y K'
    have h2 := rDiscProd_le_one_34a y K'
    have h3 := rDisc_lt_one_34a (syrOdd y K')
    have h4 := rDisc_pos_34a (syrOdd_pos_34a hy_odd K')
    have h5 := rDiscProd_pos_34a hy_odd K'
    dsimp only [q]; rw [hK', h1]; nlinarith
  have hmul_K : ∀ t : ℕ, rDiscProd y (t * K) = q ^ t ∧ syrOdd y (t * K) = y := by
    intro t
    induction t with
    | zero => simp [rDiscProd, syrOdd_zero_34a]
    | succ t iht =>
      rw [Nat.succ_mul, rDiscProd_add_34a, syrOdd_add_34a, iht.2, iht.1, pow_succ, hy_per]
      exact ⟨rfl, rfl⟩
  -- For `k ≥ t₀`, `rDiscProd z k ≤ q ^ ((k - t₀) / K) → 0`
  have hidx : Tendsto (fun k : ℕ => (k - t₀) / K) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨t₀ + b * K, fun k hk => (Nat.le_div_iff_mul_le hK_pos).mpr (by omega)⟩
  refine squeeze_zero (fun k => rDiscProd_nonneg_34a z k) (fun k => ?_)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1).comp hidx)
  by_cases hkt : t₀ ≤ k
  · have hle_idx : t₀ + ((k - t₀) / K) * K ≤ k := by
      have h1 : ((k - t₀) / K) * K ≤ k - t₀ := Nat.div_mul_le_self (k - t₀) K
      omega
    calc rDiscProd z k
        ≤ rDiscProd z (t₀ + ((k - t₀) / K) * K) := rDiscProd_antitone_34a z hle_idx
      _ = rDiscProd z t₀ * rDiscProd y (((k - t₀) / K) * K) := rDiscProd_add_34a z t₀ _
      _ = rDiscProd z t₀ * q ^ ((k - t₀) / K) := by rw [(hmul_K _).1]
      _ ≤ q ^ ((k - t₀) / K) := mul_le_of_le_one_left (pow_nonneg hq_nn _) (rDiscProd_le_one_34a z t₀)
  · have h0 : (k - t₀) / K = 0 := by rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_div]
    dsimp only [Function.comp_apply]
    rw [h0, pow_zero]
    exact rDiscProd_le_one_34a z k

/-- Elementary exponential lower bound `Real.exp (-2 * u) ≤ 1 - u` for `0 ≤ u ≤ 1 / 2`. -/
private theorem exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  -- Equivalently `1 / (1 - u) ≤ Real.exp (2 * u)`, which follows from `1 + 2 u ≤ Real.exp (2 * u)`
  -- and `(1 - u) * (1 + 2 u) = 1 + u - 2 u^2 = 1 + u * (1 - 2 u) ≥ 1`!
  have h1u : 0 < 1 - u := by linarith
  have hlin : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
  have hexp : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  have hmul : 1 ≤ (1 - u) * Real.exp (2 * u) := hlin.trans (mul_le_mul_of_nonneg_left hexp h1u.le)
  calc Real.exp (-2 * u)
      = (Real.exp (2 * u))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    _ ≤ 1 - u := by
        rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        linarith

/-- Positive infinite discount product `0 < rDiscInf z` for EVERY `z` whose orbit is divergent
(directly from Wave 31B's `divergent_odd_reciprocal_summable`!). -/
private theorem rDiscInf_pos_of_divergent {z : ℕ} (hz : z % 2 = 1) (hdiv : IsDivergentOrbit z) :
    0 < rDiscInf z := by
  have hrec := divergent_odd_reciprocal_summable hz hdiv
  have hge : ∀ k : ℕ, Real.exp (-2 * ∑' i : ℕ, (1 : ℝ) / (syrOdd z i : ℝ)) ≤ rDiscProd z k := by
    intro k
    have hprod_ge : ∀ i ∈ Finset.range k, Real.exp (-2 * ((1 : ℝ) / (syrOdd z i : ℝ))) ≤ rDisc (syrOdd z i) := by
      intro i _
      have hpos : (1 : ℝ) ≤ (syrOdd z i : ℝ) := by exact_mod_cast (show 1 ≤ syrOdd z i by have := syrOdd_pos_34a hz i; omega)
      have hu0 : 0 ≤ 1 / (3 * (syrOdd z i : ℝ) + 1) := by positivity
      have hu1 : 1 / (3 * (syrOdd z i : ℝ) + 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hle_u : 1 / (3 * (syrOdd z i : ℝ) + 1) ≤ 1 / (syrOdd z i : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hr_eq : rDisc (syrOdd z i) = 1 - 1 / (3 * (syrOdd z i : ℝ) + 1) := by
        linarith [one_sub_rDisc_34a (syrOdd z i)]
      rw [hr_eq]
      calc Real.exp (-2 * (1 / (syrOdd z i : ℝ)))
          ≤ Real.exp (-2 * (1 / (3 * (syrOdd z i : ℝ) + 1))) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 1 - 1 / (3 * (syrOdd z i : ℝ) + 1) := exp_neg_two_mul_le_one_sub hu0 hu1
    calc Real.exp (-2 * ∑' i : ℕ, (1 : ℝ) / (syrOdd z i : ℝ))
        ≤ Real.exp (-2 * ∑ i ∈ Finset.range k, (1 : ℝ) / (syrOdd z i : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hsum_le := hrec.sum_le_tsum (Finset.range k) (fun _ _ => by positivity)
          linarith
      _ = Real.exp (∑ i ∈ Finset.range k, (-2 * ((1 : ℝ) / (syrOdd z i : ℝ)))) := by
          rw [Finset.mul_sum]
      _ = ∏ i ∈ Finset.range k, Real.exp (-2 * ((1 : ℝ) / (syrOdd z i : ℝ))) := Real.exp_sum _ _
      _ ≤ ∏ i ∈ Finset.range k, rDisc (syrOdd z i) :=
          finset_range_prod_le_prod_34a k (fun _ _ => (Real.exp_pos _).le) hprod_ge
  exact lt_of_lt_of_le (Real.exp_pos _) (le_ciInf hge)

/-- Equation (22): exact source representation of `H(y) = syrRecipLimit y` for every odd `y`. -/
private theorem syrRecipLimit_eq_F_add_sources {y : ℕ} (hy : y % 2 = 1) :
    Summable (fun m : ℕ => ∑' j : ℕ, discPushIter j (locSource m) y) ∧
    syrRecipLimit y =
      (syrRecip 0 y + ∑ n ∈ Finset.range (y + 1), extCut n y) +
      ∑' m : ℕ, ∑' j : ℕ, discPushIter j (locSource m) y := by
  obtain ⟨C_y, hCy_pos, hvisit⟩ := deterministic_visit_bound hy
  -- First, for each `m`, `fun j => discPushIter j (locSource m) y` is absolutely summable with `ℓ¹` norm `≤ C_y * sourceL1 m`
  have hm_abs : ∀ m : ℕ,
      Summable (fun j : ℕ => |discPushIter j (locSource m) y|) ∧
      (∑' j : ℕ, |discPushIter j (locSource m) y|) ≤ C_y * sourceL1 m := by
    intro m
    have hmaj : ∀ j : ℕ, |discPushIter j (locSource m) y| ≤
        ∑ z ∈ Finset.range (3 ^ (m + 1)),
          (if z % 2 = 1 ∧ syrOdd z j = y then rDiscProd z j else 0) * |locSource m z| := by
      intro j
      rw [discPushIter_eq_sum_of_support_lt (fun z hz => locSource_eq_zero_of_ge hz)
        (fun z hz => locSource_eq_zero_of_even hz)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      split_ifs
      · rw [abs_mul, abs_of_nonneg (rDiscProd_nonneg_34a z j)]
      · simp
    have hsum_maj : Summable (fun j : ℕ =>
        ∑ z ∈ Finset.range (3 ^ (m + 1)),
          (if z % 2 = 1 ∧ syrOdd z j = y then rDiscProd z j else 0) * |locSource m z|) := by
      refine summable_sum fun z _ => ?_
      by_cases hz : z % 2 = 1
      · simp only [hz, true_and]
        exact (hvisit z hz).1.mul_right _
      · simp [hz]
    have hsum_m : Summable (fun j : ℕ => |discPushIter j (locSource m) y|) :=
      hsum_maj.of_nonneg_of_le (fun _ => abs_nonneg _) hmaj
    refine ⟨hsum_m, ?_⟩
    calc ∑' j : ℕ, |discPushIter j (locSource m) y|
        ≤ ∑' j : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
            (if z % 2 = 1 ∧ syrOdd z j = y then rDiscProd z j else 0) * |locSource m z| :=
          hsum_m.tsum_le_tsum hmaj hsum_maj
      _ = ∑ z ∈ Finset.range (3 ^ (m + 1)),
            (∑' j : ℕ, if z % 2 = 1 ∧ syrOdd z j = y then rDiscProd z j else 0) * |locSource m z| := by
          rw [Summable.tsum_finsetSum (fun z _ => by
            by_cases hz : z % 2 = 1
            · simp only [hz, true_and]; exact (hvisit z hz).1.mul_right _
            · simp [hz])]
          refine Finset.sum_congr rfl fun z _ => tsum_mul_right
      _ ≤ ∑ z ∈ Finset.range (3 ^ (m + 1)), C_y * |locSource m z| := by
          refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          by_cases hz : z % 2 = 1
          · simp only [hz, true_and]; exact (hvisit z hz).2
          · simp [hz, hCy_pos.le]
      _ = C_y * sourceL1 m := by rw [← Finset.mul_sum]; rfl
  have hm_sum : ∀ m : ℕ, Summable (fun j : ℕ => discPushIter j (locSource m) y) := fun m =>
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using (hm_abs m).1)
  have houter_abs : Summable (fun m : ℕ => |∑' j : ℕ, discPushIter j (locSource m) y|) := by
    refine (source_l1_summable.mul_left C_y).of_nonneg_of_le (fun _ => abs_nonneg _) fun m => ?_
    have h1 := norm_tsum_le_tsum_norm (hm_sum m).norm
    simp only [Real.norm_eq_abs] at h1
    exact h1.trans (hm_abs m).2
  have houter : Summable (fun m : ℕ => ∑' j : ℕ, discPushIter j (locSource m) y) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using houter_abs)
  refine ⟨houter, ?_⟩
  -- Show `syrRecip N y → RHS` as `N → ∞` and match with `syrRecip N y → syrRecipLimit y`
  have hlim_H : Tendsto (fun N : ℕ => syrRecip N y) atTop (nhds (syrRecipLimit y)) := by
    unfold syrRecip syrRecipLimit
    simp only [hy, ↓reduceIte]
    exact (syracuse_density_pointwise_limit_exists.1 y hy).1.div_const (y : ℝ)
  have hdecomp_N : ∀ N : ℕ, y + 1 ≤ N →
      syrRecip N y = (syrRecip 0 y + ∑ n ∈ Finset.range (y + 1), extCut n y) +
        ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range (N - 1 - m), discPushIter j (locSource m) y := by
    intro N hN
    have htel : syrRecip N y = syrRecip 0 y + ∑ n ∈ Finset.range N, syrRecipDiff n y := by
      clear hN
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ← ih]
        unfold syrRecip syrRecipDiff syrDiff
        simp only [hy, ↓reduceIte]; ring
    rw [htel]
    simp_rw [syrRecipDiff_decomp]
    rw [Finset.sum_add_distrib]
    have hE_eq : ∑ n ∈ Finset.range N, extCut n y = ∑ n ∈ Finset.range (y + 1), extCut n y := by
      symm
      refine Finset.sum_subset (Finset.range_mono hN) fun n _ hn => ?_
      rw [Finset.mem_range, not_lt] at hn
      have h3n : y < 3 ^ n := by
        have : n < 2 ^ n := Nat.lt_two_pow_self
        have : 2 ^ n ≤ 3 ^ n := Nat.pow_le_pow_left (by decide) n
        omega
      unfold extCut; simp [show ¬ 3 ^ n ≤ y by omega]
    have hswap : ∀ K : ℕ, ∑ n ∈ Finset.range K, ∑ m ∈ Finset.range n, discPushIter (n - 1 - m) (locSource m) y =
        ∑ m ∈ Finset.range K, ∑ j ∈ Finset.range (K - 1 - m), discPushIter j (locSource m) y := by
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
        rw [hsub, Finset.sum_range_succ]
    rw [hE_eq, hswap N, add_assoc]
  -- Dominated convergence for `∑ m ∈ range N, ∑ j ∈ range (N - 1 - m), discPushIter j (locSource m) y`
  have hterm_tend : Tendsto (fun N : ℕ =>
      ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range (N - 1 - m), discPushIter j (locSource m) y)
      atTop (nhds (∑' m : ℕ, ∑' j : ℕ, discPushIter j (locSource m) y)) := by
    let g : ℕ → ℕ → ℝ := fun N m =>
      if m < N then ∑ j ∈ Finset.range (N - 1 - m), discPushIter j (locSource m) y else 0
    have hrew : ∀ N : ℕ, ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range (N - 1 - m), discPushIter j (locSource m) y =
        ∑' m : ℕ, g N m := by
      intro N
      rw [tsum_eq_sum (s := Finset.range N) (fun m hm => by rw [Finset.mem_range, not_lt] at hm; simp [g, show ¬ m < N by omega])]
      exact Finset.sum_congr rfl fun m hm => by simp [g, Finset.mem_range.mp hm]
    simp_rw [hrew]
    refine tendsto_tsum_of_dominated_convergence (source_l1_summable.mul_left C_y) ?_ ?_
    · intro m
      have h1 := (hm_sum m).hasSum.tendsto_sum_nat.comp (tendsto_sub_one_sub_atTop m)
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (m + 1)] with N hN
      simp [g, show m < N by omega]
    · filter_upwards with N
      intro m
      dsimp only [g]
      split_ifs
      · rw [Real.norm_eq_abs]
        calc |∑ j ∈ Finset.range (N - 1 - m), discPushIter j (locSource m) y|
            ≤ ∑ j ∈ Finset.range (N - 1 - m), |discPushIter j (locSource m) y| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑' j : ℕ, |discPushIter j (locSource m) y| :=
              (hm_abs m).1.sum_le_tsum _ (fun _ _ => abs_nonneg _)
          _ ≤ C_y * sourceL1 m := (hm_abs m).2
      · rw [norm_zero]; exact mul_nonneg hCy_pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hlim_rhs : Tendsto (fun N : ℕ => syrRecip N y) atTop
      (nhds ((syrRecip 0 y + ∑ n ∈ Finset.range (y + 1), extCut n y) +
        ∑' m : ℕ, ∑' j : ℕ, discPushIter j (locSource m) y)) := by
    have hadd := (tendsto_const_nhds (x := syrRecip 0 y + ∑ n ∈ Finset.range (y + 1), extCut n y)).add hterm_tend
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop (y + 1)] with N hN
    exact (hdecomp_N N hN).symm
  exact tendsto_nhds_unique hlim_H hlim_rhs

/-- Bound `|syrRecip 0 y + ∑_{n ≤ y} extCut n y| ≤ 2 * (2 / 3) ^ (Nat.log 3 y)` for every odd `y`. -/
private theorem F_term_le {y : ℕ} (hy : y % 2 = 1) :
    |syrRecip 0 y + ∑ n ∈ Finset.range (y + 1), extCut n y| ≤ 2 * (2 / 3 : ℝ) ^ (Nat.log 3 y) := by
  set k := Nat.log 3 y
  have hy_pos : 1 ≤ y := by omega
  have h3k_le : 3 ^ k ≤ y := Nat.pow_log_le_self 3 (by omega)
  have hy_lt : y < 3 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) y
  have hk_lt : k + 1 ≤ y + 1 := by
    have : k < 3 ^ k := by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      have : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
      omega
    omega
  have hsum_eq : syrRecip 0 y + ∑ n ∈ Finset.range (y + 1), extCut n y = syrRecip (k + 1) y := by
    have hsub : ∑ n ∈ Finset.range (y + 1), extCut n y = ∑ n ∈ Finset.range (k + 1), syrRecipDiff n y := by
      have h1 : ∑ n ∈ Finset.range (y + 1), extCut n y = ∑ n ∈ Finset.range (k + 1), extCut n y := by
        symm
        refine Finset.sum_subset (Finset.range_mono hk_lt) fun n _ hn => ?_
        rw [Finset.mem_range, not_lt] at hn
        have hgt : y < 3 ^ n := lt_of_lt_of_le hy_lt (Nat.pow_le_pow_right (by decide) hn)
        unfold extCut; simp [show ¬ 3 ^ n ≤ y by omega]
      rw [h1]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_range] at hn
      have hle : 3 ^ n ≤ y := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h3k_le
      unfold extCut; simp [hle]
    rw [hsub]
    have htel : ∀ N : ℕ, syrRecip 0 y + ∑ n ∈ Finset.range N, syrRecipDiff n y = syrRecip N y := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ih]
        unfold syrRecip syrRecipDiff syrDiff
        simp only [hy, ↓reduceIte]; ring
    exact htel (k + 1)
  rw [hsum_eq]
  unfold syrRecip
  simp only [hy, ↓reduceIte]
  have hyR_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy_pos
  rw [abs_of_nonneg (div_nonneg (syrDensity_nonneg _ _) hyR_pos.le)]
  calc syrDensity (k + 1) y / (y : ℝ)
      ≤ (2 : ℝ) ^ (k + 1) / ((3 ^ k : ℕ) : ℝ) :=
        div_le_div₀ (by positivity) (syrDensity_le_two_pow (k + 1) y) (by positivity) (by exact_mod_cast h3k_le)
    _ = 2 * (2 / 3 : ℝ) ^ k := by push_cast; rw [pow_succ', div_pow]; ring

/-- **Theorem 2B (`escape_energy_vanishes_iff_all_orbits_bounded`):**
Purely arithmetic `ℓ²` equivalence to the boundedness half of `Collatz.Conjecture`, directly on
frozen `Collatz.iter`:
`Filter.Tendsto escapeEnergy Filter.atTop (nhds 0) ↔ ∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k => Collatz.iter k n))`. -/
theorem escape_energy_vanishes_iff_all_orbits_bounded :
    Tendsto escapeEnergy atTop (nhds 0) ↔
      ∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n)) := by
  constructor
  · -- Converse: if some orbit diverges, `escapeEnergy n` stays bounded away from `0`
    intro hzero
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨n₀, hn₀_pos, hunb⟩
    have hdiv_n₀ : IsDivergentOrbit n₀ := by
      intro B
      by_contra hle
      push Not at hle
      exact hunb ⟨B, by rintro _ ⟨k, rfl⟩; exact hle k⟩
    have hodd_part := divergent_syrIter_tendsto_atTop.2.2.1 n₀ hn₀_pos hdiv_n₀
    set x₀ := n₀ / 2 ^ twoVal n₀
    have hx₀_odd : x₀ % 2 = 1 := hodd_part.1
    have hx₀_div : IsDivergentOrbit x₀ := hodd_part.2
    -- Step once to `x₁ = syr x₀` so `¬ 3 ∣ x₁` and `x₁` is odd and divergent!
    set x₁ := syr x₀
    have hx₁_odd : x₁ % 2 = 1 := (syr_spec_34a x₀).2
    have hx₁_ndvd : ¬ 3 ∣ x₁ := syr_not_dvd_three_34a x₀
    have hx₁_div : IsDivergentOrbit x₁ := by
      rw [divergent_syrIter_tendsto_atTop.1 x₁ hx₁_odd]
      intro B
      obtain ⟨K, hK⟩ := (divergent_syrIter_tendsto_atTop.1 x₀ hx₀_odd).mp hx₀_div (max B x₀)
      cases K with
      | zero =>
        change max B x₀ < syrOdd x₀ 0 at hK
        rw [syrOdd_zero_34a] at hK
        omega
      | succ K' =>
        refine ⟨K', ?_⟩
        have hstep : syrOdd x₀ (K' + 1) = syrOdd x₁ K' := rfl
        rw [← hstep]; omega
    have hy_tend : Tendsto (syrOdd x₁) atTop atTop :=
      (divergent_syrIter_tendsto_atTop.2.1 x₁ hx₁_odd hx₁_div).2
    -- Eventual-coalescence component `C` of `x₁`
    let inC : ℕ → Prop := fun z => z % 2 = 1 ∧ ∃ a b : ℕ, syrOdd z a = syrOdd x₁ b
    have hinC_div : ∀ z : ℕ, inC z → IsDivergentOrbit z := by
      rintro z ⟨hz, a, b, hab⟩
      rw [divergent_syrIter_tendsto_atTop.1 z hz]
      intro B
      obtain ⟨K₀, hK₀⟩ := (divergent_syrIter_tendsto_atTop.2.1 x₁ hx₁_odd hx₁_div).1 B
      refine ⟨a + (max b K₀ - b), ?_⟩
      rw [syrOdd_add_34a, hab, ← syrOdd_add_34a, Nat.add_sub_cancel' (le_max_left b K₀)]
      exact hK₀ _ (le_max_right b K₀)
    have hinC_nonper : ∀ k : ℕ, ¬ ∃ P : ℕ, 0 < P ∧ syrOdd (syrOdd x₁ k) P = syrOdd x₁ k := by
      intro k ⟨P, hP, hpeq⟩
      have hrep : syrOdd x₁ k = syrOdd x₁ (k + P) := by rw [syrOdd_add_34a, hpeq]
      -- A repeated value forces `syrOdd x₁` bounded, contradicting `hy_tend`
      have hper : ∀ t : ℕ, syrOdd x₁ (k + t * P) = syrOdd x₁ k := by
        intro t
        induction t with
        | zero => simp
        | succ t iht => rw [Nat.succ_mul, ← Nat.add_assoc, syrOdd_add_34a, iht, ← syrOdd_add_34a, hrep.symm]
      obtain ⟨K₀, hK₀⟩ := (divergent_syrIter_tendsto_atTop.2.1 x₁ hx₁_odd hx₁_div).1 (syrOdd x₁ k)
      have hge : K₀ ≤ k + K₀ * P := by nlinarith
      have hlt := hK₀ (k + K₀ * P) hge
      rw [hper K₀] at hlt
      omega
    -- Step 1: Uniform lower bound `0 < c₀ ≤ syrRecipLimit (syrOdd x₁ k)` for all `k`
    obtain ⟨β, hβ_pos, hβ_floor⟩ := syracuse_density_pointwise_limit_exists.2.2
    have hHx₁_pos : 0 < syrRecipLimit x₁ := by
      unfold syrRecipLimit
      simp only [hx₁_odd, ↓reduceIte]
      have hx₁_pos : (0 : ℝ) < (x₁ : ℝ) := by exact_mod_cast (show 0 < x₁ by omega)
      exact div_pos (lt_of_lt_of_le hβ_pos (hβ_floor x₁ hx₁_odd hx₁_ndvd)) hx₁_pos
    have hH_mono : ∀ x : ℕ, x % 2 = 1 → rDisc x * syrRecipLimit x ≤ syrRecipLimit (syr x) := by
      intro x hx
      have h1 : Tendsto (fun n => rDisc x * syrRecip n x) atTop (nhds (rDisc x * syrRecipLimit x)) := by
        have hlim := (syracuse_density_pointwise_limit_exists.1 x hx).1.div_const (x : ℝ)
        have hrew : (fun n => rDisc x * syrRecip n x) = fun n => rDisc x * (syrDensity n x / (x : ℝ)) := by
          funext n; simp [syrRecip, hx]
        have hlim' : syrRecipLimit x = syrLimit x / (x : ℝ) := by simp [syrRecipLimit, hx]
        rw [hrew, hlim']
        exact hlim.const_mul (rDisc x)
      have h2 : Tendsto (fun n => syrRecip (n + 1) (syr x)) atTop (nhds (syrRecipLimit (syr x))) := by
        have hodd := (syr_spec_34a x).2
        have hlim := ((syracuse_density_pointwise_limit_exists.1 (syr x) hodd).1.div_const (syr x : ℝ)).comp (tendsto_add_atTop_nat 1)
        have hrew : (fun n => syrRecip (n + 1) (syr x)) = fun n => syrDensity (n + 1) (syr x) / (syr x : ℝ) := by
          funext n; simp [syrRecip, hodd]
        have hlim' : syrRecipLimit (syr x) = syrLimit (syr x) / (syr x : ℝ) := by simp [syrRecipLimit, hodd]
        rw [hrew, hlim']
        exact hlim
      refine le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun n => ?_)
      have hhs := syrRecip_step_hasSum n (syr x)
      have hle := hhs.summable.le_tsum x (fun z _ => by
        split_ifs with h
        · exact mul_nonneg (rDisc_nonneg_34a z) (by unfold syrRecip; split_ifs <;> [exact div_nonneg (syrDensity_nonneg n z) (Nat.cast_nonneg z); exact le_rfl])
        · exact le_rfl)
      rw [hhs.tsum_eq] at hle
      simpa [hx] using hle
    have hH_k_ge : ∀ k : ℕ, rDiscInf x₁ * syrRecipLimit x₁ ≤ syrRecipLimit (syrOdd x₁ k) := by
      intro k
      have hind : rDiscProd x₁ k * syrRecipLimit x₁ ≤ syrRecipLimit (syrOdd x₁ k) := by
        induction k with
        | zero => simp [rDiscProd, syrOdd_zero_34a]
        | succ k ih =>
          rw [rDiscProd_succ_34a, syrOdd_succ_34a]
          calc rDiscProd x₁ k * rDisc (syrOdd x₁ k) * syrRecipLimit x₁
              = rDisc (syrOdd x₁ k) * (rDiscProd x₁ k * syrRecipLimit x₁) := by ring
            _ ≤ rDisc (syrOdd x₁ k) * syrRecipLimit (syrOdd x₁ k) :=
                mul_le_mul_of_nonneg_left ih (rDisc_nonneg_34a _)
            _ ≤ syrRecipLimit (syr (syrOdd x₁ k)) := hH_mono _ (syrOdd_odd_34a hx₁_odd k)
      exact (mul_le_mul_of_nonneg_right (rDiscInf_le_rDiscProd x₁ k) hHx₁_pos.le).trans hind
    have hc₀_pos : 0 < rDiscInf x₁ * syrRecipLimit x₁ :=
      mul_pos (rDiscInf_pos_of_divergent hx₁_odd hx₁_div) hHx₁_pos
    -- Step 2: Compute `L_C = lim_{k → ∞} syrRecipLimit (syrOdd x₁ k) ≥ rDiscInf x₁ * syrRecipLimit x₁ > 0`
    let L_C : ℝ := ∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)), if inC z then locSource m z * rDiscInf z else 0
    have hLC_tend_H : Tendsto (fun k : ℕ => syrRecipLimit (syrOdd x₁ k)) atTop (nhds L_C) := by
      have hF_tend : Tendsto (fun k : ℕ =>
          syrRecip 0 (syrOdd x₁ k) + ∑ n ∈ Finset.range (syrOdd x₁ k + 1), extCut n (syrOdd x₁ k))
          atTop (nhds 0) := by
        refine squeeze_zero_norm (a := fun k : ℕ => 2 * (2 / 3 : ℝ) ^ (Nat.log 3 (syrOdd x₁ k))) (fun k => ?_) ?_
        · rw [Real.norm_eq_abs]; exact F_term_le (syrOdd_odd_34a hx₁_odd k)
        · have hlog_tend : Tendsto (fun k : ℕ => Nat.log 3 (syrOdd x₁ k)) atTop atTop :=
            tendsto_atTop_atTop.mpr fun b => by
              obtain ⟨K₀, hK₀⟩ := (divergent_syrIter_tendsto_atTop.2.1 x₁ hx₁_odd hx₁_div).1 (3 ^ b)
              exact ⟨K₀, fun k hk => Nat.le_log_of_pow_le (by decide) (hK₀ k hk).le⟩
          have hg : Tendsto (fun x : ℕ => 2 * (2 / 3 : ℝ) ^ x) atTop (nhds 0) := by
            simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)).const_mul 2
          exact (hg.comp hlog_tend).congr fun _ => rfl
      -- Dominated convergence for `∑' m, ∑' j, discPushIter j (locSource m) (syrOdd x₁ k)`
      have hsrc_tend : Tendsto (fun k : ℕ =>
          ∑' m : ℕ, ∑' j : ℕ, discPushIter j (locSource m) (syrOdd x₁ k)) atTop (nhds L_C) := by
        refine tendsto_tsum_of_dominated_convergence source_l1_summable ?_ ?_
        · intro m
          -- Express `∑' j, discPushIter j (locSource m) (syrOdd x₁ k)` as a finite sum over `z < 3^(m+1)`
          have hfin_k : ∀ k : ℕ,
              ∑' j : ℕ, discPushIter j (locSource m) (syrOdd x₁ k) =
                ∑ z ∈ Finset.range (3 ^ (m + 1)),
                  locSource m z * ∑' j : ℕ, if z % 2 = 1 ∧ syrOdd z j = syrOdd x₁ k then rDiscProd z j else 0 := by
            intro k
            simp_rw [discPushIter_eq_sum_of_support_lt (fun z hz => locSource_eq_zero_of_ge hz)
              (fun z hz => locSource_eq_zero_of_even hz)]
            have hsum_z : ∀ z ∈ Finset.range (3 ^ (m + 1)),
                Summable (fun j : ℕ => if z % 2 = 1 ∧ syrOdd z j = syrOdd x₁ k then rDiscProd z j * locSource m z else 0) := by
              intro z _
              by_cases hz : z % 2 = 1
              · simp only [hz, true_and]
                obtain ⟨_, _, hv⟩ := deterministic_visit_bound (syrOdd_odd_34a hx₁_odd k)
                have := (hv z hz).1.mul_right (locSource m z)
                refine this.congr fun j => by split_ifs <;> ring
              · simp [hz]
            rw [Summable.tsum_finsetSum hsum_z]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [← tsum_mul_left]
            exact tsum_congr fun j => by split_ifs <;> ring
          simp_rw [hfin_k]
          -- Each `z < 3^(m+1)` converges to `if inC z then locSource m z * rDiscInf z else 0`
          have hz_tend : ∀ z ∈ Finset.range (3 ^ (m + 1)),
              Tendsto (fun k : ℕ => locSource m z * ∑' j : ℕ, if z % 2 = 1 ∧ syrOdd z j = syrOdd x₁ k then rDiscProd z j else 0)
                atTop (nhds (if inC z then locSource m z * rDiscInf z else 0)) := by
            intro z _
            by_cases hzc : inC z
            · simp only [hzc, ↓reduceIte]
              rcases hzc with ⟨hz, a, b, hab⟩
              have hidx : Tendsto (fun k : ℕ => a + (k - b)) atTop atTop :=
                tendsto_atTop_atTop.mpr fun N => ⟨b + N, fun k hk => by omega⟩
              have hshift := ((rDiscProd_tendsto_rDiscInf z).comp hidx).const_mul (locSource m z)
              refine hshift.congr' ?_
              filter_upwards [eventually_ge_atTop b] with k hk
              have hhit : syrOdd z (a + (k - b)) = syrOdd x₁ k := by
                rw [syrOdd_add_34a, hab, ← syrOdd_add_34a, Nat.add_sub_cancel' hk]
              -- Since `syrOdd x₁ k` is nonperiodic, `a + (k - b)` is the UNIQUE `j` hitting `syrOdd x₁ k`
              have huniq : ∀ j : ℕ, syrOdd z j = syrOdd x₁ k → j = a + (k - b) := by
                intro j hj
                by_contra hne
                rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                · apply hinC_nonper k
                  refine ⟨a + (k - b) - j, by omega, ?_⟩
                  calc syrOdd (syrOdd x₁ k) (a + (k - b) - j)
                      = syrOdd (syrOdd z j) (a + (k - b) - j) := by rw [hj]
                    _ = syrOdd z (j + (a + (k - b) - j)) := (syrOdd_add_34a z _ _).symm
                    _ = syrOdd z (a + (k - b)) := by rw [Nat.add_sub_cancel' hlt.le]
                    _ = syrOdd x₁ k := hhit
                · apply hinC_nonper k
                  refine ⟨j - (a + (k - b)), by omega, ?_⟩
                  calc syrOdd (syrOdd x₁ k) (j - (a + (k - b)))
                      = syrOdd (syrOdd z (a + (k - b))) (j - (a + (k - b))) := by rw [hhit]
                    _ = syrOdd z (a + (k - b) + (j - (a + (k - b)))) := (syrOdd_add_34a z _ _).symm
                    _ = syrOdd z j := by rw [Nat.add_sub_cancel' hgt.le]
                    _ = syrOdd x₁ k := hj
              have hts : (∑' j : ℕ, if z % 2 = 1 ∧ syrOdd z j = syrOdd x₁ k then rDiscProd z j else 0) =
                  rDiscProd z (a + (k - b)) := by
                rw [tsum_eq_single (a + (k - b))]
                · simp [hz, hhit]
                · intro j hne
                  have : syrOdd z j ≠ syrOdd x₁ k := fun h => hne (huniq j h)
                  simp [this]
              rw [hts]; rfl
            · simp only [hzc, ↓reduceIte]
              refine tendsto_atTop_of_eventually_const (i₀ := 0) fun k _ => ?_
              have h0 : (fun j : ℕ => if z % 2 = 1 ∧ syrOdd z j = syrOdd x₁ k then rDiscProd z j else 0) = fun _ => 0 := by
                funext j
                split_ifs with h
                · exact False.elim (hzc ⟨h.1, j, k, h.2⟩)
                · rfl
              rw [h0, tsum_zero, mul_zero]
          exact tendsto_finset_sum_34a _ _ _ hz_tend
        · filter_upwards with k
          intro m
          rw [Real.norm_eq_abs]
          -- Nonperiodic visit bound `≤ 1` at `syrOdd x₁ k` gives `≤ sourceL1 m`
          have hfin_k : ∑' j : ℕ, discPushIter j (locSource m) (syrOdd x₁ k) =
              ∑ z ∈ Finset.range (3 ^ (m + 1)),
                locSource m z * ∑' j : ℕ, if z % 2 = 1 ∧ syrOdd z j = syrOdd x₁ k then rDiscProd z j else 0 := by
            simp_rw [discPushIter_eq_sum_of_support_lt (fun z hz => locSource_eq_zero_of_ge hz)
              (fun z hz => locSource_eq_zero_of_even hz)]
            have hsum_z : ∀ z ∈ Finset.range (3 ^ (m + 1)),
                Summable (fun j : ℕ => if z % 2 = 1 ∧ syrOdd z j = syrOdd x₁ k then rDiscProd z j * locSource m z else 0) := by
              intro z _
              by_cases hz : z % 2 = 1
              · simp only [hz, true_and]
                obtain ⟨_, _, hv⟩ := deterministic_visit_bound (syrOdd_odd_34a hx₁_odd k)
                have := (hv z hz).1.mul_right (locSource m z)
                refine this.congr fun j => by split_ifs <;> ring
              · simp [hz]
            rw [Summable.tsum_finsetSum hsum_z]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [← tsum_mul_left]
            exact tsum_congr fun j => by split_ifs <;> ring
          rw [hfin_k]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
          rw [abs_mul]
          refine mul_le_of_le_one_right (abs_nonneg _) ?_
          have hle1 : (∑' j : ℕ, if z % 2 = 1 ∧ syrOdd z j = syrOdd x₁ k then rDiscProd z j else 0) ≤ 1 := by
            by_cases hex : ∃ j, z % 2 = 1 ∧ syrOdd z j = syrOdd x₁ k
            · rcases hex with ⟨j₀, hz, hj₀⟩
              have huniq : ∀ j, z % 2 = 1 ∧ syrOdd z j = syrOdd x₁ k → j = j₀ := by
                rintro j ⟨_, hj⟩
                by_contra hne
                rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                · apply hinC_nonper k
                  refine ⟨j₀ - j, by omega, ?_⟩
                  calc syrOdd (syrOdd x₁ k) (j₀ - j) = syrOdd (syrOdd z j) (j₀ - j) := by rw [hj]
                    _ = syrOdd z (j + (j₀ - j)) := (syrOdd_add_34a z _ _).symm
                    _ = syrOdd z j₀ := by rw [Nat.add_sub_cancel' hlt.le]
                    _ = syrOdd x₁ k := hj₀
                · apply hinC_nonper k
                  refine ⟨j - j₀, by omega, ?_⟩
                  calc syrOdd (syrOdd x₁ k) (j - j₀) = syrOdd (syrOdd z j₀) (j - j₀) := by rw [hj₀]
                    _ = syrOdd z (j₀ + (j - j₀)) := (syrOdd_add_34a z _ _).symm
                    _ = syrOdd z j := by rw [Nat.add_sub_cancel' hgt.le]
                    _ = syrOdd x₁ k := hj
              rw [tsum_eq_single j₀ (fun j hne => by
                split_ifs with h
                · exact False.elim (hne (huniq j h))
                · rfl)]
              simp [hz, hj₀, rDiscProd_le_one_34a z j₀]
            · have h0 : (fun j : ℕ => if z % 2 = 1 ∧ syrOdd z j = syrOdd x₁ k then rDiscProd z j else 0) = fun _ => 0 := by
                funext j; split_ifs with h
                · exact False.elim (hex ⟨j, h⟩)
                · rfl
              rw [h0, tsum_zero]; norm_num
          rw [abs_of_nonneg (tsum_nonneg fun j => by split_ifs <;> [exact rDiscProd_nonneg_34a z j; exact le_rfl])]
          exact hle1
      have htot := hF_tend.add hsrc_tend
      rw [zero_add] at htot
      refine htot.congr fun k => ?_
      exact (syrRecipLimit_eq_F_add_sources (syrOdd_odd_34a hx₁_odd k)).2.symm
    have hLC_pos : 0 < L_C := lt_of_lt_of_le hc₀_pos (ge_of_tendsto' hLC_tend_H hH_k_ge)
    -- Step 3: Component mass of `transMass n` on `inC` converges to `L_C > 0`
    have hcomp_inC : ∀ m k : ℕ,
        ∑ y ∈ Finset.range (2 ^ k * 3 ^ (m + 1)),
          (if inC y then discPushIter k (locSource m) y else 0) =
        ∑ z ∈ Finset.range (3 ^ (m + 1)),
          if inC z then locSource m z * rDiscProd z k else 0 := by
      intro m k
      simp_rw [discPushIter_eq_sum_of_support_lt (fun z hz => locSource_eq_zero_of_ge hz)
        (fun z hz => locSource_eq_zero_of_even hz)]
      have hpull : ∀ y ∈ Finset.range (2 ^ k * 3 ^ (m + 1)),
          (if inC y then ∑ z ∈ Finset.range (3 ^ (m + 1)),
              if z % 2 = 1 ∧ syrOdd z k = y then rDiscProd z k * locSource m z else 0 else 0) =
          ∑ z ∈ Finset.range (3 ^ (m + 1)),
            if inC y ∧ z % 2 = 1 ∧ syrOdd z k = y then rDiscProd z k * locSource m z else 0 := by
        intro y _
        split_ifs with h
        · exact Finset.sum_congr rfl fun z _ => by simp [h]
        · symm; exact Finset.sum_eq_zero fun z _ => by simp [h]
      rw [Finset.sum_congr rfl hpull, Finset.sum_comm]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [Finset.mem_range] at hz
      -- `inC z ↔ (z % 2 = 1 ∧ inC (syrOdd z k))`
      have hiff_C : inC z ↔ (z % 2 = 1 ∧ inC (syrOdd z k)) := by
        constructor
        · rintro ⟨hzo, a, b, hab⟩
          refine ⟨hzo, syrOdd_odd_34a hzo k, a, b + k, ?_⟩
          rw [← syrOdd_add_34a, Nat.add_comm k a, syrOdd_add_34a, hab, ← syrOdd_add_34a]
        · rintro ⟨hzo, _, a, b, hab⟩
          exact ⟨hzo, k + a, b, by rw [syrOdd_add_34a, hab]⟩
      by_cases hzo : z % 2 = 1
      · have hlt : syrOdd z k < 2 ^ k * 3 ^ (m + 1) := by
          have := syrOdd_le_two_pow_mul hzo k
          have h2 : 0 < 2 ^ k := by positivity
          nlinarith
        rw [Finset.sum_eq_single (syrOdd z k)]
        · by_cases hzc : inC z
          · have hsc : inC (syrOdd z k) := (hiff_C.mp hzc).2
            simp only [hzc, hsc, hzo, and_self, ↓reduceIte, mul_comm]
          · have hsc : ¬ inC (syrOdd z k) := fun h => hzc (hiff_C.mpr ⟨hzo, h⟩)
            simp [hzc, hsc]
        · intro y _ hne; simp [Ne.symm hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hlt))
      · have hnc : ¬ inC z := fun h => hzo h.1
        simp [hzo, hnc]
    have hcomp_tend : Tendsto (fun n : ℕ =>
        ∑ y ∈ Finset.range (2 ^ n * 3 ^ (n + 1)), if inC y then transMass n y else 0)
        atTop (nhds L_C) := by
      have hrew : ∀ n : ℕ, ∑ y ∈ Finset.range (2 ^ n * 3 ^ (n + 1)), (if inC y then transMass n y else 0) =
          ∑' m : ℕ, if m < n then ∑ z ∈ Finset.range (3 ^ (m + 1)),
            if inC z then locSource m z * rDiscProd z (n - 1 - m) else 0 else 0 := by
        intro n
        unfold transMass
        have hpull : ∀ y ∈ Finset.range (2 ^ n * 3 ^ (n + 1)),
            (if inC y then ∑ m ∈ Finset.range n, discPushIter (n - 1 - m) (locSource m) y else 0) =
            ∑ m ∈ Finset.range n, if inC y then discPushIter (n - 1 - m) (locSource m) y else 0 := by
          intro y _
          split_ifs
          · rfl
          · symm; exact Finset.sum_const_zero
        rw [Finset.sum_congr rfl hpull, Finset.sum_comm,
          tsum_eq_sum (s := Finset.range n) (fun m hm => by rw [Finset.mem_range, not_lt] at hm; simp [show ¬ m < n by omega])]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmn : m < n := Finset.mem_range.mp hm
        simp only [hmn, ↓reduceIte]
        rw [← hcomp_inC m (n - 1 - m)]
        symm
        refine Finset.sum_subset (Finset.range_mono (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
          (Nat.pow_le_pow_right (by decide) (by omega)))) fun y _ hnot => ?_
        rw [Finset.mem_range, not_lt] at hnot
        simp [discPushIter_locSource_support m (n - 1 - m) y hnot]
      simp_rw [hrew]
      refine tendsto_tsum_of_dominated_convergence source_l1_summable ?_ ?_
      · intro m
        have hbase : Tendsto (fun n : ℕ => ∑ z ∈ Finset.range (3 ^ (m + 1)),
            if inC z then locSource m z * rDiscProd z (n - 1 - m) else 0)
            atTop (nhds (∑ z ∈ Finset.range (3 ^ (m + 1)), if inC z then locSource m z * rDiscInf z else 0)) := by
          refine tendsto_finset_sum_34a _ _ _ fun z _ => ?_
          by_cases hzc : inC z
          · simp only [hzc, ↓reduceIte]
            exact ((rDiscProd_tendsto_rDiscInf z).comp (tendsto_sub_one_sub_atTop m)).const_mul (locSource m z)
          · simp [hzc]
        refine hbase.congr' ?_
        filter_upwards [eventually_ge_atTop (m + 1)] with n hn
        simp [show m < n by omega]
      · filter_upwards with n
        intro m
        rw [Real.norm_eq_abs]
        split_ifs
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
          split_ifs
          · rw [abs_mul, abs_of_nonneg (rDiscProd_nonneg_34a z _)]
            exact mul_le_of_le_one_right (abs_nonneg _) (rDiscProd_le_one_34a z _)
          · simp
        · rw [abs_zero]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    -- Step 4: Choose fixed `M` so `∑' k, sourceL1 (k + M) ≤ L_C / 4`, build finite moving support `P_M(n)`
    -- of cardinality `≤ N_M`, apply Cauchy–Schwarz directly to `transMass n` on `P_M(n)`!
    obtain ⟨M, hM⟩ := (tendsto_order.mp sourceL1_tail_tendsto_zero).2 (L_C / 4) (by linarith) |>.exists
    let I_M : Finset (Σ _ : ℕ, ℕ) :=
      (Finset.range M).sigma (fun m => (Finset.range (3 ^ (m + 1))).filter (fun z => z % 2 = 1))
    set N_M : ℕ := I_M.card + 1
    have hNM_pos : (0 : ℝ) < (N_M : ℝ) := by dsimp only [N_M]; positivity
    -- Eventually `∑_{y ∈ inC} transMass n y ≥ L_C / 2` and `l2Norm (extCut n) ≤ L_C / (8 * √N_M)`
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp hcomp_tend).1 (L_C / 2) (by linarith))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      ((tendsto_order.mp extCut_l2Norm_tendsto_zero).2 (L_C / (8 * Real.sqrt (N_M : ℝ))) (by positivity))
    -- Also `escapeEnergy n → 0` implies `l2Norm (syrRecipDiff n) < L_C / (8 * √N_M)` eventually
    have hb_tend : Tendsto (fun n : ℕ => l2Norm (syrRecipDiff n)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n => Real.sqrt (escapeEnergy n)) atTop (nhds 0) := by simpa using hzero.sqrt
      refine h1.congr fun n => ?_
      rw [escapeEnergy_eq_l2NormSq]; rfl
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
      ((tendsto_order.mp hb_tend).2 (L_C / (8 * Real.sqrt (N_M : ℝ))) (by positivity))
    set n := max (max M N₁) (max N₂ N₃)
    have hnM : M ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
    have hn1 : N₁ ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
    have hn2 : N₂ ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
    have hn3 : N₃ ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
    let P_n : Finset ℕ := I_M.image (fun p => syrOdd p.2 (n - 1 - p.1))
    have hP_card : (P_n.card : ℝ) ≤ (N_M : ℝ) := by
      have h1 : P_n.card ≤ I_M.card := Finset.card_image_le
      have h2 : I_M.card ≤ N_M := Nat.le_succ _
      exact_mod_cast (h1.trans h2)
    have hP_sub : P_n ⊆ Finset.range (2 ^ n * 3 ^ (n + 1)) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      have hp_m : p.1 < M := Finset.mem_range.mp (Finset.mem_sigma.mp hp).1
      have hp_z := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2
      have h1 := syrOdd_le_two_pow_mul hp_z.2 (n - 1 - p.1)
      have h2 : 2 ^ (n - 1 - p.1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 3 ^ (p.1 + 1) ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpos2 : 0 < 2 ^ (n - 1 - p.1) := by positivity
      refine Finset.mem_range.mpr ?_
      calc syrOdd p.2 (n - 1 - p.1) ≤ 2 ^ (n - 1 - p.1) * p.2 := h1
        _ < 2 ^ (n - 1 - p.1) * 3 ^ (p.1 + 1) := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hp_z.1) hpos2
        _ ≤ 2 ^ n * 3 ^ (n + 1) := Nat.mul_le_mul h2 h3
    -- Outside `P_n`, `transHead M n y = 0`, so `transMass n y = transTail M n y`
    have hhead_zero_outside : ∀ y : ℕ, y ∉ P_n → transHead M n y = 0 := by
      intro y hy
      unfold transHead
      rw [min_eq_left hnM]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [discPushIter_eq_sum_of_support_lt (fun z hz => locSource_eq_zero_of_ge hz)
        (fun z hz => locSource_eq_zero_of_even hz)]
      refine Finset.sum_eq_zero fun z hz => ?_
      split_ifs with h
      · exfalso
        apply hy
        refine Finset.mem_image.mpr ⟨⟨m, z⟩, Finset.mem_sigma.mpr ⟨hm, Finset.mem_filter.mpr ⟨hz, h.1⟩⟩, h.2⟩
      · rfl
    -- Bound `∑_{y ∈ P_n} |transMass n y| ≥ L_C / 4`
    have hmass_Pn : L_C / 4 ≤ ∑ y ∈ P_n, |transMass n y| := by
      have hsplit : ∑ y ∈ Finset.range (2 ^ n * 3 ^ (n + 1)), (if inC y then transMass n y else 0) =
          (∑ y ∈ P_n, if inC y then transMass n y else 0) +
          ∑ y ∈ (Finset.range (2 ^ n * 3 ^ (n + 1))) \ P_n, if inC y then transMass n y else 0 := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hP_sub]
      have hout_le : ∑ y ∈ (Finset.range (2 ^ n * 3 ^ (n + 1))) \ P_n, (if inC y then transMass n y else 0) ≤
          ∑' k : ℕ, sourceL1 (k + M) := by
        have htail_l1 : ∑ y ∈ Finset.range (2 ^ n * 3 ^ (n + 1)), |transTail M n y| ≤ ∑' k : ℕ, sourceL1 (k + M) := by
          -- Reuse the exact `ℓ¹` tail bound from `transTail_l2_le`
          calc ∑ y ∈ Finset.range (2 ^ n * 3 ^ (n + 1)), |transTail M n y|
              ≤ ∑ m ∈ Finset.Ico M n, sourceL1 m := by
                have h1 : ∑ y ∈ Finset.range (2 ^ n * 3 ^ (n + 1)), |transTail M n y| ≤
                    ∑ m ∈ Finset.Ico (min M n) n,
                      ∑ y ∈ Finset.range (2 ^ n * 3 ^ (n + 1)), |discPushIter (n - 1 - m) (locSource m) y| := by
                  rw [Finset.sum_comm]
                  exact Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
                rw [min_eq_left hnM] at h1
                refine h1.trans (Finset.sum_le_sum fun m hm => ?_)
                rw [Finset.mem_Ico] at hm
                have heq : ∑ y ∈ Finset.range (2 ^ n * 3 ^ (n + 1)), |discPushIter (n - 1 - m) (locSource m) y| =
                    ∑ y ∈ Finset.range (2 ^ (n - 1 - m) * 3 ^ (m + 1)), |discPushIter (n - 1 - m) (locSource m) y| := by
                  symm
                  refine Finset.sum_subset (Finset.range_mono (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
                    (Nat.pow_le_pow_right (by decide) (by omega)))) fun y _ hnot => ?_
                  rw [Finset.mem_range, not_lt] at hnot
                  rw [discPushIter_locSource_support m (n - 1 - m) y hnot, abs_zero]
                rw [heq]; exact discPushIter_locSource_l1_le m (n - 1 - m)
            _ = ∑ k ∈ Finset.range (n - M), sourceL1 (k + M) := by
                refine Finset.sum_nbij (fun m => m - M)
                  (fun m hm => Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hm; omega))
                  (fun m₁ hm₁ m₂ hm₂ h => by simp only [Finset.mem_coe, Finset.mem_Ico] at hm₁ hm₂; dsimp only at h; omega)
                  (fun k hk => by
                    simp only [Finset.mem_coe, Finset.mem_range] at hk
                    exact ⟨k + M, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩)
                  (fun m hm => by rw [Finset.mem_Ico] at hm; rw [Nat.sub_add_cancel hm.1])
            _ ≤ ∑' k : ℕ, sourceL1 (k + M) :=
                ((summable_nat_add_iff M).mpr source_l1_summable).sum_le_tsum _
                  (fun k _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        calc ∑ y ∈ (Finset.range (2 ^ n * 3 ^ (n + 1))) \ P_n, (if inC y then transMass n y else 0)
            ≤ ∑ y ∈ (Finset.range (2 ^ n * 3 ^ (n + 1))) \ P_n, |transTail M n y| := by
              refine Finset.sum_le_sum fun y hy => ?_
              have hnotP : y ∉ P_n := (Finset.mem_sdiff.mp hy).2
              have heq : transMass n y = transTail M n y := by
                rw [transMass_eq_head_add_tail M n y, hhead_zero_outside y hnotP, zero_add]
              split_ifs
              · rw [heq]; exact le_abs_self _
              · exact abs_nonneg _
          _ ≤ ∑ y ∈ Finset.range (2 ^ n * 3 ^ (n + 1)), |transTail M n y| :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => abs_nonneg _)
          _ ≤ ∑' k : ℕ, sourceL1 (k + M) := htail_l1
      have hin_le : ∑ y ∈ P_n, (if inC y then transMass n y else 0) ≤ ∑ y ∈ P_n, |transMass n y| :=
        Finset.sum_le_sum fun y _ => by split_ifs <;> [exact le_abs_self _; exact abs_nonneg _]
      linarith [hN₁ n hn1, hM, hsplit, hout_le, hin_le]
    -- Cauchy–Schwarz directly on `transMass n` over `P_n` gives `L_C / (4 * √N_M) ≤ l2Norm (transMass n)`!
    have hCS : L_C / (4 * Real.sqrt (N_M : ℝ)) ≤ l2Norm (transMass n) := by
      have hcs := finset_cauchy_schwarz P_n (fun _ => (1 : ℝ)) (fun y => |transMass n y|)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
      have hsum_sq_le : ∑ y ∈ P_n, (transMass n y) ^ 2 ≤ l2NormSq (transMass n) := by
        have hs := (l2Norm_le_l1_of_support_lt (transMass_support_lt n)).1
        exact hs.sum_le_tsum P_n (fun _ _ => sq_nonneg _)
      have hsq : (L_C / 4) ^ 2 ≤ (N_M : ℝ) * l2NormSq (transMass n) := by
        calc (L_C / 4) ^ 2 ≤ (∑ y ∈ P_n, |transMass n y|) ^ 2 := pow_le_pow_left₀ (by linarith) hmass_Pn 2
          _ ≤ (P_n.card : ℝ) * ∑ y ∈ P_n, (transMass n y) ^ 2 := hcs
          _ ≤ (N_M : ℝ) * l2NormSq (transMass n) :=
              mul_le_mul hP_card hsum_sq_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by linarith), Real.sqrt_mul (by positivity)] at hsqrt
      change L_C ≤ l2Norm (transMass n) * (4 * Real.sqrt (N_M : ℝ))
      unfold l2Norm
      linarith
    -- Reverse triangle inequality: `l2Norm (transMass n) ≤ l2Norm (syrRecipDiff n) + l2Norm (extCut n)`
    have htri_n : l2Norm (transMass n) ≤ l2Norm (syrRecipDiff n) + l2Norm (extCut n) := by
      have hsum_e := (exterior_l2_decay n).1
      have hsum_s := (l2Norm_le_l1_of_support_lt (transMass_support_lt n)).1
      have hsum_b : Summable (fun y => (syrRecipDiff n y) ^ 2) := by
        have : syrRecipDiff n = fun y => extCut n y + transMass n y := by funext y; exact syrRecipDiff_decomp n y
        rw [this]; exact summable_sq_add hsum_e hsum_s
      have hrew : transMass n = fun y => syrRecipDiff n y + (-extCut n y) := by
        funext y
        have hd := syrRecipDiff_decomp n y
        change syrRecipDiff n y = extCut n y + transMass n y at hd
        linarith
      have hneg_sq : Summable (fun y => (-extCut n y) ^ 2) := by
        simpa only [neg_sq] using hsum_e
      have hneg_norm : l2Norm (fun y => -extCut n y) = l2Norm (extCut n) := by
        unfold l2Norm l2NormSq; congr 1; exact tsum_congr fun y => neg_sq _
      rw [← hneg_norm]
      conv_lhs => rw [hrew]
      exact l2Norm_add_le hsum_b hneg_sq
    -- Contradiction: `L_C / (4 √N_M) ≤ l2Norm (transMass n) < L_C / (8 √N_M) + L_C / (8 √N_M) = L_C / (4 √N_M)`!
    have hbad1 := hN₂ n hn2
    have hbad2 := hN₃ n hn3
    have hhalf_eq : L_C / (8 * Real.sqrt (N_M : ℝ)) + L_C / (8 * Real.sqrt (N_M : ℝ)) =
        L_C / (4 * Real.sqrt (N_M : ℝ)) := by ring
    linarith
  · -- Forward: if every positive orbit is bounded, `escapeEnergy n → 0`
    intro hall
    -- Suffices to show `l2Norm (syrRecipDiff n) → 0`
    suffices hb0 : Tendsto (fun n : ℕ => l2Norm (syrRecipDiff n)) atTop (nhds 0) by
      have hsq := hb0.pow 2
      rw [zero_pow (by decide)] at hsq
      exact hsq.congr fun n => by rw [l2Norm_sq, escapeEnergy_eq_l2NormSq]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := (tendsto_order.mp sourceL1_tail_tendsto_zero).2 (ε / 3) (by linarith) |>.exists
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp extCut_l2Norm_tendsto_zero).2 (ε / 3) (by linarith))
    -- For fixed `M`, `l2Norm (transHead M n) → 0` since every `rDiscProd z (n - 1 - m) → 0`
    let I_M : Finset (Σ _ : ℕ, ℕ) :=
      (Finset.range M).sigma (fun m => (Finset.range (3 ^ (m + 1))).filter (fun z => z % 2 = 1))
    have hhead_tend : Tendsto (fun n : ℕ => l2Norm (transHead M n)) atTop (nhds 0) := by
      have hmaj : ∀ n : ℕ, M ≤ n →
          l2Norm (transHead M n) ≤ ∑ p ∈ I_M, |locSource p.1 p.2| * rDiscProd p.2 (n - 1 - p.1) := by
        intro n hn
        have h1 := (l2Norm_le_l1_of_support_lt (transHead_support_lt M n)).2
        refine h1.trans ?_
        have hval : ∀ y : ℕ, transHead M n y =
            ∑ p ∈ I_M, locSource p.1 p.2 *
              (if syrOdd p.2 (n - 1 - p.1) = y then rDiscProd p.2 (n - 1 - p.1) else 0) := by
          intro y
          unfold transHead
          rw [min_eq_left hn]
          simp_rw [discPushIter_eq_sum_of_support_lt (fun z hz => locSource_eq_zero_of_ge hz)
            (fun z hz => locSource_eq_zero_of_even hz)]
          dsimp only [I_M]
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun z _ => ?_
          dsimp only
          by_cases h1 : z % 2 = 1 <;> by_cases h2 : syrOdd z (n - 1 - m) = y <;> simp [h1, h2, mul_comm]
        calc ∑ y ∈ Finset.range (2 ^ n * 3 ^ (n + 1)), |transHead M n y|
            ≤ ∑ y ∈ Finset.range (2 ^ n * 3 ^ (n + 1)),
                ∑ p ∈ I_M, |locSource p.1 p.2| * (if syrOdd p.2 (n - 1 - p.1) = y then rDiscProd p.2 (n - 1 - p.1) else 0) := by
              refine Finset.sum_le_sum fun y _ => ?_
              rw [hval y]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
              rw [abs_mul]; split_ifs
              · rw [abs_of_nonneg (rDiscProd_nonneg_34a _ _)]
              · simp
          _ = ∑ p ∈ I_M, ∑ y ∈ Finset.range (2 ^ n * 3 ^ (n + 1)),
                |locSource p.1 p.2| * (if syrOdd p.2 (n - 1 - p.1) = y then rDiscProd p.2 (n - 1 - p.1) else 0) :=
              Finset.sum_comm
          _ ≤ ∑ p ∈ I_M, |locSource p.1 p.2| * rDiscProd p.2 (n - 1 - p.1) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp_m : p.1 < M := Finset.mem_range.mp (Finset.mem_sigma.mp hp).1
              have hp_z := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2
              have hlt : syrOdd p.2 (n - 1 - p.1) < 2 ^ n * 3 ^ (n + 1) := by
                have h1' := syrOdd_le_two_pow_mul hp_z.2 (n - 1 - p.1)
                have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (show n - 1 - p.1 ≤ n by omega)
                have h3 := Nat.pow_le_pow_right (by decide : 0 < 3) (show p.1 + 1 ≤ n + 1 by omega)
                have hpos2 : 0 < 2 ^ (n - 1 - p.1) := by positivity
                calc syrOdd p.2 (n - 1 - p.1) ≤ 2 ^ (n - 1 - p.1) * p.2 := h1'
                  _ < 2 ^ (n - 1 - p.1) * 3 ^ (p.1 + 1) := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hp_z.1) hpos2
                  _ ≤ 2 ^ n * 3 ^ (n + 1) := Nat.mul_le_mul h2 h3
              rw [Finset.sum_eq_single (syrOdd p.2 (n - 1 - p.1))]
              · simp
              · intro y _ hne; simp [Ne.symm hne]
              · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hlt))
      have hmaj_tend : Tendsto (fun n : ℕ => ∑ p ∈ I_M, |locSource p.1 p.2| * rDiscProd p.2 (n - 1 - p.1))
          atTop (nhds 0) := by
        have h0sum : ∑ p ∈ I_M, (0 : ℝ) = 0 := Finset.sum_const_zero
        rw [← h0sum]
        refine tendsto_finset_sum_34a I_M _ _ fun p hp => ?_
        have hp_z := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
        have hp_pos : 0 < p.2 := by omega
        have h0 := (rDiscProd_tendsto_zero_of_bdd hp_z (hall p.2 hp_pos)).comp (tendsto_sub_one_sub_atTop p.1)
        simpa using h0.const_mul |locSource p.1 p.2|
      exact squeeze_zero' (Eventually.of_forall fun n => l2Norm_nonneg _)
        (eventually_ge_atTop M |>.mono hmaj) hmaj_tend
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_order.mp hhead_tend).2 (ε / 3) (by linarith))
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (l2Norm_nonneg _)]
    have hsum_e := (exterior_l2_decay n).1
    have hsum_h := (l2Norm_le_l1_of_support_lt (transHead_support_lt M n)).1
    have hsum_t := (l2Norm_le_l1_of_support_lt (transTail_support_lt M n)).1
    have hsum_s := (l2Norm_le_l1_of_support_lt (transMass_support_lt n)).1
    have hle_tot : l2Norm (syrRecipDiff n) ≤ l2Norm (extCut n) + l2Norm (transHead M n) + l2Norm (transTail M n) := by
      have hd1 : syrRecipDiff n = fun y => extCut n y + transMass n y := by funext y; exact syrRecipDiff_decomp n y
      have hd2 : transMass n = fun y => transHead M n y + transTail M n y := by funext y; exact transMass_eq_head_add_tail M n y
      calc l2Norm (syrRecipDiff n)
          = l2Norm (fun y => extCut n y + transMass n y) := by rw [hd1]
        _ ≤ l2Norm (extCut n) + l2Norm (transMass n) := l2Norm_add_le hsum_e hsum_s
        _ = l2Norm (extCut n) + l2Norm (fun y => transHead M n y + transTail M n y) := by rw [hd2]
        _ ≤ l2Norm (extCut n) + (l2Norm (transHead M n) + l2Norm (transTail M n)) :=
            add_le_add le_rfl (l2Norm_add_le hsum_h hsum_t)
        _ = l2Norm (extCut n) + l2Norm (transHead M n) + l2Norm (transTail M n) := by ring
    linarith [hle_tot, hN₁ n (le_trans (le_max_left _ _) hn), hN₂ n (le_trans (le_max_right _ _) hn),
      transTail_l2_le M n, hM]

end EscapeEnergyEquivalence

/-! ## Section 4: Theorem 3 — Exact Cycle-Projection Equivalence & Full `Collatz.Conjecture` Corollary -/

section CycleProjectionEquivalence

/-- Depth-`j` cycle-leakage measure `Λ_j(x) = (1 - r(x)) R_j(x)`. -/
noncomputable def lambdaStep (j x : ℕ) : ℝ :=
  (1 - rDisc x) * syrRecip j x

/-- Limiting cycle-leakage measure `Λ(x) = (1 - r(x)) H(x) = 1_{x odd} * h(x) / (x (3 x + 1))`. -/
noncomputable def lambdaLim (x : ℕ) : ℝ :=
  (1 - rDisc x) * syrRecipLimit x

/-- Predicate: `y` is a periodic odd integer under the odd Syracuse map `U`. -/
def isPeriodicOdd (y : ℕ) : Prop :=
  y % 2 = 1 ∧ ∃ P : ℕ, 0 < P ∧ syrOdd y P = y

/-- Minimal positive odd-Syracuse period of a periodic odd integer `y` (`0` if nonperiodic). -/
noncomputable def minPeriod (y : ℕ) : ℕ :=
  if h : isPeriodicOdd y then Nat.find h.2 else 0

/-- Predicate: `z` is an odd integer whose forward `U`-orbit enters the cycle of the periodic odd integer `y`. -/
def inCycleBasin (z y : ℕ) : Prop :=
  z % 2 = 1 ∧ isPeriodicOdd y ∧ ∃ t : ℕ, syrOdd z t = y

/-- Limiting cycle projection `Π(Λ)(y) = ∑_C (M_C / |C|) 1_C(y)`. -/
noncomputable def cycleProjLim (y : ℕ) : ℝ :=
  if isPeriodicOdd y then (∑' z : ℕ, if inCycleBasin z y then lambdaLim z else 0) / (minPeriod y : ℝ) else 0

/-! ### 4.1 Elementary `ℓ¹`, `ℓ²`, Cesàro, and Undiscounted Pushforward `Q` Helpers -/

/-- General `ℓ² ≤ ℓ¹` bound for any `ℓ¹`-summable sequence on `ℕ`. -/
private theorem l2Norm_le_l1_of_summable {f : ℕ → ℝ} (hf : Summable (fun x => |f x|)) :
    Summable (fun x => (f x) ^ 2) ∧ l2Norm f ≤ ∑' x : ℕ, |f x| := by
  set S : ℝ := ∑' x : ℕ, |f x|
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ => abs_nonneg _
  have hdom : ∀ x : ℕ, (f x) ^ 2 ≤ S * |f x| := by
    intro x
    have hx : |f x| ≤ S := hf.le_tsum x (fun _ _ => abs_nonneg _)
    calc (f x) ^ 2 = |f x| * |f x| := by rw [← sq_abs, sq]
      _ ≤ S * |f x| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hsq : Summable (fun x => (f x) ^ 2) :=
    (hf.mul_left S).of_nonneg_of_le (fun _ => sq_nonneg _) hdom
  refine ⟨hsq, ?_⟩
  have hts : l2NormSq f ≤ S ^ 2 := by
    calc l2NormSq f = ∑' x : ℕ, (f x) ^ 2 := rfl
      _ ≤ ∑' x : ℕ, S * |f x| := hsq.tsum_le_tsum hdom (hf.mul_left S)
      _ = S * S := tsum_mul_left
      _ = S ^ 2 := by ring
  unfold l2Norm
  calc Real.sqrt (l2NormSq f) ≤ Real.sqrt (S ^ 2) := Real.sqrt_le_sqrt hts
    _ = S := Real.sqrt_sq hS_nn

/-- `l2Norm (c • f) = |c| * l2Norm f`. -/
private theorem l2Norm_const_mul (c : ℝ) (f : ℕ → ℝ) :
    l2Norm (fun y => c * f y) = |c| * l2Norm f := by
  unfold l2Norm l2NormSq
  have hrew : (fun y => (c * f y) ^ 2) = fun y => c ^ 2 * (f y) ^ 2 := by funext y; ring
  rw [hrew, tsum_mul_left, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Finite-sum Minkowski inequality in `ℓ²`. -/
private theorem l2Norm_finset_sum_le {α : Type*} (s : Finset α) (F : α → ℕ → ℝ)
    (hF : ∀ a ∈ s, Summable (fun y => (F a y) ^ 2)) :
    Summable (fun y => (∑ a ∈ s, F a y) ^ 2) ∧
      l2Norm (fun y => ∑ a ∈ s, F a y) ≤ ∑ a ∈ s, l2Norm (F a) := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨by simp, ?_⟩
    unfold l2Norm l2NormSq; simp
  | cons a s ha ih =>
    have ha_sum := hF a (Finset.mem_cons_self _ _)
    have ih' := ih fun b hb => hF b (Finset.mem_cons_of_mem hb)
    simp_rw [Finset.sum_cons]
    refine ⟨summable_sq_add ha_sum ih'.1, ?_⟩
    exact (l2Norm_add_le ha_sum ih'.1).trans (add_le_add le_rfl ih'.2)

/-- Cesàro mean of a nonnegative sequence tending to `0` tends to `0`. -/
private theorem cesaro_tendsto_zero_of_tendsto_zero {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    (ha0 : Tendsto a atTop (nhds 0)) :
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, a k) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_order.mp ha0).2 (ε / 2) (by linarith))
  set S : ℝ := ∑ k ∈ Finset.range K, a k
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ => ha_nn k
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * S / ε)
  refine ⟨max (max K 1) N₀, fun n hn => ?_⟩
  have hnK : K ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hnN : N₀ ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnn : 0 ≤ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, a k :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ha_nn k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hsplit : ∑ k ∈ Finset.range n, a k = S + ∑ k ∈ Finset.Ico K n, a k := by
    have := Finset.sum_range_add_sum_Ico a hnK
    linarith
  have htail : ∑ k ∈ Finset.Ico K n, a k ≤ ((n - K : ℕ) : ℝ) * (ε / 2) := by
    calc ∑ k ∈ Finset.Ico K n, a k
        ≤ ∑ _k ∈ Finset.Ico K n, (ε / 2) :=
          Finset.sum_le_sum fun k hk => (hK k (Finset.mem_Ico.mp hk).1).le
      _ = ((n - K : ℕ) : ℝ) * (ε / 2) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have htail2 : (1 / (n : ℝ)) * ∑ k ∈ Finset.Ico K n, a k ≤ ε / 2 := by
    have hnk_le : ((n - K : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n K
    calc (1 / (n : ℝ)) * ∑ k ∈ Finset.Ico K n, a k
        ≤ (1 / (n : ℝ)) * (((n - K : ℕ) : ℝ) * (ε / 2)) := mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ (1 / (n : ℝ)) * ((n : ℝ) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnk_le (by linarith)) (by positivity)
      _ = ε / 2 := by field_simp [hn_pos.ne']
  have hhead : (1 / (n : ℝ)) * S < ε / 2 := by
    have h1 : 2 * S / ε < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hnN)
    rw [div_lt_iff₀ hε] at h1
    rw [one_div, inv_mul_lt_iff₀ hn_pos]
    linarith
  rw [hsplit, mul_add]
  linarith

/-- Reciprocal-square tail bound `∑' k, 1 / (k + B)^2 ≤ 2 / B` for `1 ≤ B`. -/
private theorem inv_sq_tail_le_two_div_34a {B : ℕ} (hB : 1 ≤ B) :
    Summable (fun k : ℕ => (1 : ℝ) / ((k + B : ℕ) : ℝ) ^ 2) ∧
      (∑' k : ℕ, (1 : ℝ) / ((k + B : ℕ) : ℝ) ^ 2) ≤ 2 / (B : ℝ) := by
  have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K, (1 : ℝ) / ((k + B : ℕ) : ℝ) ^ 2 ≤ 2 / (B : ℝ) := by
    intro K
    have hle : ∀ j : ℕ, (1 : ℝ) / ((j + B : ℕ) : ℝ) ^ 2 ≤
        2 * ((1 : ℝ) / ((j + B : ℕ) : ℝ) - (1 : ℝ) / ((j + B + 1 : ℕ) : ℝ)) := by
      intro j
      have h1 : (0 : ℝ) < ((j + B : ℕ) : ℝ) := by exact_mod_cast (show 0 < j + B by omega)
      have h2 : (0 : ℝ) < ((j + B + 1 : ℕ) : ℝ) := by positivity
      have hsub : (1 : ℝ) / ((j + B : ℕ) : ℝ) - (1 : ℝ) / ((j + B + 1 : ℕ) : ℝ) =
          1 / (((j + B : ℕ) : ℝ) * ((j + B + 1 : ℕ) : ℝ)) := by
        field_simp [h1.ne', h2.ne']; push_cast; ring
      rw [hsub]
      have h1ge : (1 : ℝ) ≤ ((j + B : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j + B by omega)
      have hcmp : ((j + B : ℕ) : ℝ) * ((j + B + 1 : ℕ) : ℝ) ≤ 2 * ((j + B : ℕ) : ℝ) ^ 2 := by
        have hcast : ((j + B + 1 : ℕ) : ℝ) = ((j + B : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]; nlinarith
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have htel : ∀ n : ℕ,
        ∑ j ∈ Finset.range n, ((1 : ℝ) / ((j + B : ℕ) : ℝ) - (1 : ℝ) / ((j + B + 1 : ℕ) : ℝ)) =
        (1 : ℝ) / (B : ℝ) - (1 : ℝ) / ((n + B : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have hcast : (n + 1 + B : ℕ) = n + B + 1 := by omega
        rw [hcast]; ring
    calc ∑ j ∈ Finset.range K, (1 : ℝ) / ((j + B : ℕ) : ℝ) ^ 2
        ≤ ∑ j ∈ Finset.range K, 2 * ((1 : ℝ) / ((j + B : ℕ) : ℝ) - (1 : ℝ) / ((j + B + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun j _ => hle j
      _ = 2 * ((1 : ℝ) / (B : ℝ) - (1 : ℝ) / ((K + B : ℕ) : ℝ)) := by rw [← Finset.mul_sum, htel]
      _ ≤ 2 / (B : ℝ) := by
          have hnn : (0 : ℝ) ≤ 1 / ((K + B : ℕ) : ℝ) := by positivity
          have hrew : 2 * ((1 : ℝ) / (B : ℝ) - (1 : ℝ) / ((K + B : ℕ) : ℝ)) =
              2 / (B : ℝ) - 2 * (1 / ((K + B : ℕ) : ℝ)) := by ring
          linarith
  have hsum := summable_of_sum_range_le (fun _ => by positivity) hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

/-- `undiscPush` is a contraction on `ℓ¹(ℕ)` and preserves `ℓ¹`-summability. -/
private theorem undiscPush_summable_of_l1 {f : ℕ → ℝ} (hf : Summable (fun x => |f x|)) :
    (∀ y : ℕ, Summable (fun x => if x % 2 = 1 ∧ syr x = y then |f x| else 0)) ∧
    (∀ y : ℕ, Summable (fun x => if x % 2 = 1 ∧ syr x = y then f x else 0)) ∧
    Summable (fun y => |undiscPush f y|) ∧
    (∑' y : ℕ, |undiscPush f y|) ≤ ∑' x : ℕ, |f x| := by
  have hrow_abs : ∀ y : ℕ, Summable (fun x => if x % 2 = 1 ∧ syr x = y then |f x| else 0) := fun y =>
    hf.of_nonneg_of_le (fun x => by split_ifs <;> [exact abs_nonneg _; exact le_rfl])
      (fun x => by split_ifs <;> [exact le_rfl; exact abs_nonneg _])
  have hrow : ∀ y : ℕ, Summable (fun x => if x % 2 = 1 ∧ syr x = y then f x else 0) := fun y =>
    Summable.of_norm ((hrow_abs y).congr fun x => by split_ifs <;> simp)
  have hpart : ∀ N : ℕ, ∑ y ∈ Finset.range N, |undiscPush f y| ≤ ∑' x : ℕ, |f x| := by
    intro N
    have h1 : ∑ y ∈ Finset.range N, |undiscPush f y| ≤
        ∑ y ∈ Finset.range N, ∑' x : ℕ, (if x % 2 = 1 ∧ syr x = y then |f x| else 0) := by
      refine Finset.sum_le_sum fun y _ => ?_
      have h := norm_tsum_le_tsum_norm (hrow y).norm
      simp only [Real.norm_eq_abs] at h
      refine h.trans (le_of_eq (tsum_congr fun x => by split_ifs <;> simp))
    refine h1.trans ?_
    rw [← Summable.tsum_finsetSum (fun y _ => hrow_abs y)]
    refine (summable_sum fun y _ => hrow_abs y).tsum_le_tsum (fun x => ?_) hf
    by_cases hx : x % 2 = 1
    · by_cases hlt : syr x < N
      · rw [Finset.sum_eq_single (syr x)]
        · simp [hx]
        · intro y _ hne; simp [Ne.symm hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hlt))
      · have h0 : ∑ y ∈ Finset.range N, (if x % 2 = 1 ∧ syr x = y then |f x| else 0) = 0 :=
          Finset.sum_eq_zero fun y hy => by
            have : syr x ≠ y := by rw [Finset.mem_range] at hy; omega
            simp [this]
        rw [h0]; exact abs_nonneg _
    · simp [hx, abs_nonneg]
  have hsum := summable_of_sum_range_le (fun _ => abs_nonneg _) hpart
  exact ⟨hrow_abs, hrow, hsum, hsum.tsum_le_of_sum_range_le hpart⟩

private theorem undiscPush_nonneg {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (y : ℕ) :
    0 ≤ undiscPush f y :=
  tsum_nonneg fun x => by split_ifs <;> [exact hf x; exact le_rfl]

private theorem undiscPushIter_nonneg {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (k y : ℕ) :
    0 ≤ undiscPushIter k f y := by
  induction k generalizing y with
  | zero => exact hf y
  | succ k ih => exact undiscPush_nonneg ih y

private theorem undiscPushIter_l1_le {f : ℕ → ℝ} (hf : Summable (fun x => |f x|)) (k : ℕ) :
    Summable (fun y => |undiscPushIter k f y|) ∧
      (∑' y : ℕ, |undiscPushIter k f y|) ≤ ∑' x : ℕ, |f x| := by
  induction k with
  | zero => exact ⟨hf, le_rfl⟩
  | succ k ih =>
    have hstep := undiscPush_summable_of_l1 ih.1
    exact ⟨hstep.2.2.1, hstep.2.2.2.trans ih.2⟩

private theorem undiscPush_add_of_l1 {f g : ℕ → ℝ}
    (hf : Summable (fun x => |f x|)) (hg : Summable (fun x => |g x|)) (y : ℕ) :
    undiscPush (fun x => f x + g x) y = undiscPush f y + undiscPush g y := by
  unfold undiscPush
  have hfn : (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then f x + g x else 0) =
      fun x => (if x % 2 = 1 ∧ syr x = y then f x else 0) +
        (if x % 2 = 1 ∧ syr x = y then g x else 0) := by
    funext x; split_ifs <;> ring
  rw [hfn, Summable.tsum_add ((undiscPush_summable_of_l1 hf).2.1 y) ((undiscPush_summable_of_l1 hg).2.1 y)]

private theorem undiscPush_sub_of_l1 {f g : ℕ → ℝ}
    (hf : Summable (fun x => |f x|)) (hg : Summable (fun x => |g x|)) (y : ℕ) :
    undiscPush (fun x => f x - g x) y = undiscPush f y - undiscPush g y := by
  unfold undiscPush
  have hfn : (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then f x - g x else 0) =
      fun x => (if x % 2 = 1 ∧ syr x = y then f x else 0) -
        (if x % 2 = 1 ∧ syr x = y then g x else 0) := by
    funext x; split_ifs <;> ring
  rw [hfn, Summable.tsum_sub ((undiscPush_summable_of_l1 hf).2.1 y) ((undiscPush_summable_of_l1 hg).2.1 y)]

private theorem undiscPushIter_sub_of_l1 {f g : ℕ → ℝ}
    (hf : Summable (fun x => |f x|)) (hg : Summable (fun x => |g x|)) (k y : ℕ) :
    undiscPushIter k (fun x => f x - g x) y = undiscPushIter k f y - undiscPushIter k g y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    have hfun : undiscPushIter k (fun x => f x - g x) = fun z => undiscPushIter k f z - undiscPushIter k g z :=
      funext ih
    show undiscPush (undiscPushIter k (fun x => f x - g x)) y =
      undiscPush (undiscPushIter k f) y - undiscPush (undiscPushIter k g) y
    rw [hfun]
    exact undiscPush_sub_of_l1 (undiscPushIter_l1_le hf k).1 (undiscPushIter_l1_le hg k).1 y

private theorem undiscPushIter_eq_sum_of_support_lt {f : ℕ → ℝ} {B : ℕ}
    (hsupp : ∀ z, B ≤ z → f z = 0) (heven : ∀ z, z % 2 ≠ 1 → f z = 0) (k y : ℕ) :
    undiscPushIter k f y =
      ∑ z ∈ Finset.range B, if z % 2 = 1 ∧ syrOdd z k = y then f z else 0 := by
  induction k generalizing y with
  | zero =>
    by_cases hyB : y < B
    · rw [Finset.sum_eq_single y]
      · by_cases hyo : y % 2 = 1
        · simp [undiscPushIter, syrOdd_zero_34a, hyo]
        · simp [undiscPushIter, hyo, heven y hyo]
      · intro z _ hne; simp [syrOdd_zero_34a, hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hyB))
    · have h0 : f y = 0 := hsupp y (by omega)
      simp only [undiscPushIter, h0]
      symm
      refine Finset.sum_eq_zero fun z hz => ?_
      rw [Finset.mem_range] at hz
      have hne : syrOdd z 0 ≠ y := by rw [syrOdd_zero_34a]; omega
      simp [hne]
  | succ k ih =>
    show undiscPush (undiscPushIter k f) y = _
    unfold undiscPush
    have hbound : ∀ z : ℕ, 2 ^ k * B ≤ z → undiscPushIter k f z = 0 := by
      intro z hz
      rw [ih z]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_range] at hx
      split_ifs with h
      · exfalso
        have hle := syrOdd_le_two_pow_mul h.1 k
        have hpos2 : 0 < 2 ^ k := by positivity
        nlinarith
      · rfl
    rw [tsum_eq_sum (s := Finset.range (2 ^ k * B)) (fun x hx => by
      rw [Finset.mem_range, not_lt] at hx
      simp [hbound x hx])]
    simp_rw [ih]
    have hpull : ∀ x ∈ Finset.range (2 ^ k * B),
        (if x % 2 = 1 ∧ syr x = y then
          ∑ z ∈ Finset.range B, if z % 2 = 1 ∧ syrOdd z k = x then f z else 0 else 0) =
        ∑ z ∈ Finset.range B,
          if x % 2 = 1 ∧ syr x = y ∧ z % 2 = 1 ∧ syrOdd z k = x then f z else 0 := by
      intro x _
      split_ifs with h
      · exact Finset.sum_congr rfl fun z _ => by simp only [h, true_and]
      · symm; exact Finset.sum_eq_zero fun z _ => by
          by_cases hz : x % 2 = 1 ∧ syr x = y ∧ z % 2 = 1 ∧ syrOdd z k = x
          · exact False.elim (h ⟨hz.1, hz.2.1⟩)
          · simp only [hz, ↓reduceIte]
    rw [Finset.sum_congr rfl hpull, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.mem_range] at hz
    by_cases hzo : z % 2 = 1
    · have hlt : syrOdd z k < 2 ^ k * B := by
        have hle := syrOdd_le_two_pow_mul hzo k
        have hpos2 : 0 < 2 ^ k := by positivity
        nlinarith
      rw [Finset.sum_eq_single (syrOdd z k)]
      · have hsodd : syrOdd z k % 2 = 1 := syrOdd_odd_34a hzo k
        rw [syrOdd_succ_34a]
        simp only [hzo, hsodd, true_and, and_true]
      · intro x _ hne; simp [Ne.symm hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hlt))
    · simp [hzo]

/-- Exact point-mass formula for `undiscPushIter k f` on any odd-supported `ℓ¹` function `f`. -/
private theorem undiscPushIter_eq_tsum_of_l1 {f : ℕ → ℝ} (hf : Summable (fun x => |f x|))
    (heven : ∀ x, x % 2 ≠ 1 → f x = 0) (k y : ℕ) :
    undiscPushIter k f y = ∑' z : ℕ, if z % 2 = 1 ∧ syrOdd z k = y then f z else 0 := by
  have hsum_z : Summable (fun z : ℕ => if z % 2 = 1 ∧ syrOdd z k = y then f z else 0) :=
    Summable.of_norm (hf.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun z => by split_ifs <;> simp [Real.norm_eq_abs]))
  have ht1 : Tendsto (fun N : ℕ => ∑ z ∈ Finset.range N, if z % 2 = 1 ∧ syrOdd z k = y then f z else 0)
      atTop (nhds (∑' z : ℕ, if z % 2 = 1 ∧ syrOdd z k = y then f z else 0)) :=
    hsum_z.hasSum.tendsto_sum_nat
  have ht2 : Tendsto (fun N : ℕ => ∑ z ∈ Finset.range N, if z % 2 = 1 ∧ syrOdd z k = y then f z else 0)
      atTop (nhds (undiscPushIter k f y)) := by
    have htail_tend : Tendsto (fun N : ℕ => ∑' j : ℕ, |f (j + N)|) atTop (nhds 0) := by
      have h1 := hf.hasSum.tendsto_sum_nat
      have hrew : ∀ N : ℕ, ∑' j : ℕ, |f (j + N)| = (∑' x : ℕ, |f x|) - ∑ x ∈ Finset.range N, |f x| := by
        intro N; linarith [hf.sum_add_tsum_nat_add N]
      simp_rw [hrew]
      simpa using (tendsto_const_nhds (x := ∑' x : ℕ, |f x|)).sub h1
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm (a := fun N => ∑' j : ℕ, |f (j + N)|) (fun N => ?_) htail_tend
    let fN : ℕ → ℝ := fun z => if z < N then f z else 0
    have hfN_l1 : Summable (fun z => |fN z|) :=
      hf.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => by dsimp only [fN]; split_ifs <;> [exact le_rfl; exact abs_nonneg _])
    have heqN : undiscPushIter k fN y = ∑ z ∈ Finset.range N, if z % 2 = 1 ∧ syrOdd z k = y then f z else 0 := by
      rw [undiscPushIter_eq_sum_of_support_lt (B := N)
        (fun z hz => by dsimp only [fN]; simp [show ¬ z < N by omega])
        (fun z hz => by dsimp only [fN]; split_ifs <;> [exact heven z hz; rfl]) k y]
      exact Finset.sum_congr rfl fun z hz => by dsimp only [fN]; simp [Finset.mem_range.mp hz]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, ← heqN, abs_sub_comm, ← undiscPushIter_sub_of_l1 hf hfN_l1 k y]
    have hdiff_l1 : Summable (fun z => |f z - fN z|) := by
      refine hf.of_nonneg_of_le (fun _ => abs_nonneg _) fun z => ?_
      dsimp only [fN]; split_ifs <;> simp
    have hle1 : |undiscPushIter k (fun z => f z - fN z) y| ≤ ∑' z : ℕ, |undiscPushIter k (fun z => f z - fN z) z| :=
      (undiscPushIter_l1_le hdiff_l1 k).1.le_tsum y (fun _ _ => abs_nonneg _)
    have hle2 := (undiscPushIter_l1_le hdiff_l1 k).2
    have hts_eq : ∑' z : ℕ, |f z - fN z| = ∑' j : ℕ, |f (j + N)| := by
      have hsp := hdiff_l1.sum_add_tsum_nat_add N
      have h0 : ∑ z ∈ Finset.range N, |f z - fN z| = 0 :=
        Finset.sum_eq_zero fun z hz => by dsimp only [fN]; simp [Finset.mem_range.mp hz]
      rw [h0, zero_add] at hsp
      rw [← hsp]
      exact tsum_congr fun j => by dsimp only [fN]; simp [show ¬ j + N < N by omega]
    exact hle1.trans (hle2.trans (le_of_eq hts_eq))
  exact tendsto_nhds_unique ht2 ht1

/-! ### 4.2 `Λ_j → Λ` in `ℓ¹` and Equation (28) `Q^n R_0 = R_n + ∑_{j < n} Q^{n-j} Λ_j` -/

private theorem lambdaStep_nonneg (j x : ℕ) : 0 ≤ lambdaStep j x := by
  unfold lambdaStep syrRecip
  have h1 : 0 ≤ 1 - rDisc x := by linarith [rDisc_le_one_34a x]
  split_ifs
  · exact mul_nonneg h1 (div_nonneg (syrDensity_nonneg j x) (Nat.cast_nonneg x))
  · simp

private theorem lambdaStep_even (j x : ℕ) (hx : x % 2 ≠ 1) : lambdaStep j x = 0 := by
  simp [lambdaStep, syrRecip, hx]

private theorem lambdaStep_l1_summable (j : ℕ) : Summable (fun x : ℕ => |lambdaStep j x|) := by
  refine (summable_inv_sq_34a.mul_left ((2 : ℝ) ^ j)).of_nonneg_of_le (fun _ => abs_nonneg _) fun x => ?_
  rw [abs_of_nonneg (lambdaStep_nonneg j x)]
  unfold lambdaStep syrRecip
  by_cases hx : x % 2 = 1
  · simp only [hx, ↓reduceIte, one_sub_rDisc_34a]
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
    have hden : ((x + 1 : ℕ) : ℝ) ^ 2 ≤ (x : ℝ) * (3 * (x : ℝ) + 1) := by push_cast; nlinarith
    calc (1 / (3 * (x : ℝ) + 1)) * (syrDensity j x / (x : ℝ))
        = syrDensity j x / ((x : ℝ) * (3 * (x : ℝ) + 1)) := by
          have hx_ne : (x : ℝ) ≠ 0 := by positivity
          have h3_ne : 3 * (x : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hx_ne, h3_ne]
      _ ≤ (2 : ℝ) ^ j / ((x + 1 : ℕ) : ℝ) ^ 2 :=
          div_le_div₀ (by positivity) (syrDensity_le_two_pow j x) (by positivity) hden
      _ = (2 : ℝ) ^ j * (1 / ((x + 1 : ℕ) : ℝ) ^ 2) := by ring
  · simp only [hx, ↓reduceIte, mul_zero]; positivity

/-- Exact 1-step undiscounted pushforward of `R_j`: `Q R_j = R_{j+1} + Q Λ_j`. -/
private theorem undiscPush_syrRecip_hasSum (j y : ℕ) :
    HasSum (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then syrRecip j x else 0)
      (syrRecip (j + 1) y + undiscPush (lambdaStep j) y) := by
  have h1 := syrRecip_step_hasSum j y
  have h2 : HasSum (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then lambdaStep j x else 0)
      (undiscPush (lambdaStep j) y) :=
    ((undiscPush_summable_of_l1 (lambdaStep_l1_summable j)).2.1 y).hasSum
  refine (h1.add h2).congr_fun fun x => ?_
  split_ifs
  · unfold lambdaStep; ring
  · ring

/-- **Equation (28):** Exact decomposition `Q^n R_0 = R_n + ∑_{j < n} Q^{n - j} Λ_j`. -/
theorem undiscPushIter_syrRecip_zero_eq (n y : ℕ) :
    undiscPushIter n (syrRecip 0) y =
      syrRecip n y + ∑ j ∈ Finset.range n, undiscPushIter (n - j) (lambdaStep j) y := by
  induction n generalizing y with
  | zero => simp [undiscPushIter]
  | succ n ih =>
    show undiscPush (undiscPushIter n (syrRecip 0)) y = _
    unfold undiscPush
    have hfun : (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then undiscPushIter n (syrRecip 0) x else 0) =
        fun x => (if x % 2 = 1 ∧ syr x = y then syrRecip n x else 0) +
          ∑ j ∈ Finset.range n, if x % 2 = 1 ∧ syr x = y then undiscPushIter (n - j) (lambdaStep j) x else 0 := by
      funext x
      rw [ih x]
      split_ifs <;> simp
    have hs1 : Summable (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then syrRecip n x else 0) :=
      (undiscPush_syrRecip_hasSum n y).summable
    have hs2 : ∀ j ∈ Finset.range n,
        Summable (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then undiscPushIter (n - j) (lambdaStep j) x else 0) :=
      fun j _ => (undiscPush_summable_of_l1 (undiscPushIter_l1_le (lambdaStep_l1_summable j) (n - j)).1).2.1 y
    rw [hfun, Summable.tsum_add hs1 (summable_sum hs2), Summable.tsum_finsetSum hs2,
      (undiscPush_syrRecip_hasSum n y).tsum_eq, Finset.sum_range_succ]
    have hidx : ∀ j ∈ Finset.range n,
        (∑' x : ℕ, if x % 2 = 1 ∧ syr x = y then undiscPushIter (n - j) (lambdaStep j) x else 0) =
        undiscPushIter (n + 1 - j) (lambdaStep j) y := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hsub : n + 1 - j = (n - j) + 1 := by omega
      rw [hsub]; rfl
    rw [Finset.sum_congr rfl hidx, show n + 1 - n = 1 by omega]
    show syrRecip (n + 1) y + undiscPush (lambdaStep n) y + _ =
      syrRecip (n + 1) y + (_ + undiscPush (lambdaStep n) y)
    ring

/-- **Step 4.2 (`lambdaStep_diff_l1_summable`):** `∑_j ‖Λ_{j+1} - Λ_j‖₁ < ∞`, hence `Λ_j → Λ` in `ℓ¹` and `Λ ∈ ℓ¹`. -/
private theorem lambdaStep_l1_converges :
    Summable (fun x : ℕ => |lambdaLim x|) ∧
    Tendsto (fun j : ℕ => ∑' x : ℕ, |lambdaStep j x - lambdaLim x|) atTop (nhds 0) := by
  -- Bound `∑' x, |Λ_{j+1}(x) - Λ_j(x)|` using `b_j = E_j + ∑_{m < j} A^{j-1-m} D_m`
  have hdiff_le : ∀ j : ℕ,
      Summable (fun x : ℕ => |lambdaStep (j + 1) x - lambdaStep j x|) ∧
      (∑' x : ℕ, |lambdaStep (j + 1) x - lambdaStep j x|) ≤
        2 * (2 / 3 : ℝ) ^ j +
        ∑ m ∈ Finset.range j, ∑ z ∈ Finset.range (3 ^ (m + 1)),
          |locSource m z| * (rDiscProd z (j - 1 - m) - rDiscProd z (j - m)) := by
    intro j
    have hsub_l1 : Summable (fun x : ℕ => |lambdaStep (j + 1) x - lambdaStep j x|) :=
      ((lambdaStep_l1_summable (j + 1)).add (lambdaStep_l1_summable j)).of_nonneg_of_le
        (fun _ => abs_nonneg _) (fun x => abs_sub _ _)
    refine ⟨hsub_l1, ?_⟩
    -- Exterior piece `∑' x, (1 - r(x)) |E_j(x)| ≤ 2 * (2 / 3)^j`
    have hext_l1 : Summable (fun x : ℕ => (1 - rDisc x) * |extCut j x|) ∧
        (∑' x : ℕ, (1 - rDisc x) * |extCut j x|) ≤ 2 * (2 / 3 : ℝ) ^ j := by
      have hB : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by decide)
      have htail := inv_sq_tail_le_two_div_34a hB
      have hdom_shift : ∀ k : ℕ, (1 - rDisc (k + 3 ^ j)) * |extCut j (k + 3 ^ j)| ≤
          (2 : ℝ) ^ j * (1 / ((k + 3 ^ j : ℕ) : ℝ) ^ 2) := by
        intro k
        unfold extCut
        simp only [show 3 ^ j ≤ k + 3 ^ j by omega, ↓reduceIte, one_sub_rDisc_34a]
        unfold syrRecipDiff
        split_ifs with ho
        · have hx_pos : (0 : ℝ) < ((k + 3 ^ j : ℕ) : ℝ) := by positivity
          rw [abs_div, abs_of_pos hx_pos]
          have hdiff_le3 : |syrDiff j (k + 3 ^ j)| ≤ 3 * (2 : ℝ) ^ j := by
            unfold syrDiff
            have h1 := syrDensity_le_two_pow (j + 1) (k + 3 ^ j)
            have h0 := syrDensity_le_two_pow j (k + 3 ^ j)
            have hn1 := syrDensity_nonneg (j + 1) (k + 3 ^ j)
            have hn0 := syrDensity_nonneg j (k + 3 ^ j)
            rw [abs_le, pow_succ'] at *
            constructor <;> linarith
          have hden : 3 * ((k + 3 ^ j : ℕ) : ℝ) ≤ 3 * ((k + 3 ^ j : ℕ) : ℝ) + 1 := by linarith
          calc (1 / (3 * ((k + 3 ^ j : ℕ) : ℝ) + 1)) * (|syrDiff j (k + 3 ^ j)| / ((k + 3 ^ j : ℕ) : ℝ))
              ≤ (1 / (3 * ((k + 3 ^ j : ℕ) : ℝ))) * ((3 * (2 : ℝ) ^ j) / ((k + 3 ^ j : ℕ) : ℝ)) := by
                refine mul_le_mul (one_div_le_one_div_of_le (by positivity) hden)
                  (div_le_div_of_nonneg_right hdiff_le3 hx_pos.le) (by positivity) (by positivity)
            _ = (2 : ℝ) ^ j * (1 / ((k + 3 ^ j : ℕ) : ℝ) ^ 2) := by field_simp [hx_pos.ne']
        · rw [abs_zero, mul_zero]; positivity
      have hsum_shift : Summable (fun k : ℕ => (1 - rDisc (k + 3 ^ j)) * |extCut j (k + 3 ^ j)|) :=
        (htail.1.mul_left ((2 : ℝ) ^ j)).of_nonneg_of_le
          (fun k => mul_nonneg (by linarith [rDisc_le_one_34a (k + 3 ^ j)]) (abs_nonneg _)) hdom_shift
      have hsum : Summable (fun x : ℕ => (1 - rDisc x) * |extCut j x|) :=
        (summable_nat_add_iff (3 ^ j)).mp hsum_shift
      refine ⟨hsum, ?_⟩
      have h0 : ∑ x ∈ Finset.range (3 ^ j), (1 - rDisc x) * |extCut j x| = 0 :=
        Finset.sum_eq_zero fun x hx => by
          unfold extCut; simp [show ¬ 3 ^ j ≤ x by rw [Finset.mem_range] at hx; omega]
      have hsp := hsum.sum_add_tsum_nat_add (3 ^ j)
      rw [h0, zero_add] at hsp
      rw [← hsp]
      calc ∑' k : ℕ, (1 - rDisc (k + 3 ^ j)) * |extCut j (k + 3 ^ j)|
          ≤ ∑' k : ℕ, (2 : ℝ) ^ j * (1 / ((k + 3 ^ j : ℕ) : ℝ) ^ 2) :=
            hsum_shift.tsum_le_tsum hdom_shift (htail.1.mul_left ((2 : ℝ) ^ j))
        _ = (2 : ℝ) ^ j * ∑' k : ℕ, (1 / ((k + 3 ^ j : ℕ) : ℝ) ^ 2) := tsum_mul_left
        _ ≤ (2 : ℝ) ^ j * (2 / ((3 ^ j : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left htail.2 (by positivity)
        _ = 2 * (2 / 3 : ℝ) ^ j := by push_cast; rw [div_pow]; ring
    -- Transport piece for each `m < j`
    have htr_m : ∀ m ∈ Finset.range j,
        Summable (fun x : ℕ => (1 - rDisc x) * |discPushIter (j - 1 - m) (locSource m) x|) ∧
        (∑' x : ℕ, (1 - rDisc x) * |discPushIter (j - 1 - m) (locSource m) x|) ≤
          ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z| * (rDiscProd z (j - 1 - m) - rDiscProd z (j - m)) := by
      intro m hm
      rw [Finset.mem_range] at hm
      set k := j - 1 - m
      have hsupp : ∀ x : ℕ, x ∉ Finset.range (2 ^ k * 3 ^ (m + 1)) →
          (1 - rDisc x) * |discPushIter k (locSource m) x| = 0 := by
        intro x hx; rw [Finset.mem_range, not_lt] at hx
        rw [discPushIter_locSource_support m k x hx, abs_zero, mul_zero]
      refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
      rw [tsum_eq_sum hsupp]
      have hstep : ∀ x ∈ Finset.range (2 ^ k * 3 ^ (m + 1)),
          (1 - rDisc x) * |discPushIter k (locSource m) x| ≤
          ∑ z ∈ Finset.range (3 ^ (m + 1)),
            if z % 2 = 1 ∧ syrOdd z k = x then (1 - rDisc x) * (rDiscProd z k * |locSource m z|) else 0 := by
        intro x _
        rw [discPushIter_eq_sum_of_support_lt (fun z hz => locSource_eq_zero_of_ge hz)
          (fun z hz => locSource_eq_zero_of_even hz)]
        calc (1 - rDisc x) * |∑ z ∈ Finset.range (3 ^ (m + 1)),
                if z % 2 = 1 ∧ syrOdd z k = x then rDiscProd z k * locSource m z else 0|
            ≤ (1 - rDisc x) * ∑ z ∈ Finset.range (3 ^ (m + 1)),
                |if z % 2 = 1 ∧ syrOdd z k = x then rDiscProd z k * locSource m z else 0| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by linarith [rDisc_le_one_34a x])
          _ = ∑ z ∈ Finset.range (3 ^ (m + 1)),
                if z % 2 = 1 ∧ syrOdd z k = x then (1 - rDisc x) * (rDiscProd z k * |locSource m z|) else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun z _ => ?_
              split_ifs
              · rw [abs_mul, abs_of_nonneg (rDiscProd_nonneg_34a z k)]
              · simp
      calc ∑ x ∈ Finset.range (2 ^ k * 3 ^ (m + 1)), (1 - rDisc x) * |discPushIter k (locSource m) x|
          ≤ ∑ x ∈ Finset.range (2 ^ k * 3 ^ (m + 1)), ∑ z ∈ Finset.range (3 ^ (m + 1)),
              if z % 2 = 1 ∧ syrOdd z k = x then (1 - rDisc x) * (rDiscProd z k * |locSource m z|) else 0 :=
            Finset.sum_le_sum hstep
        _ = ∑ z ∈ Finset.range (3 ^ (m + 1)), ∑ x ∈ Finset.range (2 ^ k * 3 ^ (m + 1)),
              if z % 2 = 1 ∧ syrOdd z k = x then (1 - rDisc x) * (rDiscProd z k * |locSource m z|) else 0 :=
            Finset.sum_comm
        _ ≤ ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z| * (rDiscProd z k - rDiscProd z (j - m)) := by
            refine Finset.sum_le_sum fun z hz => ?_
            rw [Finset.mem_range] at hz
            have hjm : j - m = k + 1 := by omega
            rw [hjm, rDiscProd_succ_34a]
            by_cases hzo : z % 2 = 1
            · have hlt : syrOdd z k < 2 ^ k * 3 ^ (m + 1) := by
                have := syrOdd_le_two_pow_mul hzo k
                have h2 : 0 < 2 ^ k := by positivity
                nlinarith
              rw [Finset.sum_eq_single (syrOdd z k)]
              · simp only [hzo, and_self, ↓reduceIte]; apply le_of_eq; ring
              · intro x _ hne; simp [Ne.symm hne]
              · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hlt))
            · simp only [hzo, false_and, ↓reduceIte, Finset.sum_const_zero]
              have hle1 : rDiscProd z k * rDisc (syrOdd z k) ≤ rDiscProd z k :=
                mul_le_of_le_one_right (rDiscProd_nonneg_34a z k) (rDisc_le_one_34a _)
              exact mul_nonneg (abs_nonneg _) (by linarith)
    -- Combine exterior and transport pieces via `syrRecipDiff_decomp`
    have hpt : ∀ x : ℕ, |lambdaStep (j + 1) x - lambdaStep j x| ≤
        (1 - rDisc x) * |extCut j x| +
        ∑ m ∈ Finset.range j, (1 - rDisc x) * |discPushIter (j - 1 - m) (locSource m) x| := by
      intro x
      have heq : lambdaStep (j + 1) x - lambdaStep j x = (1 - rDisc x) * syrRecipDiff j x := by
        unfold lambdaStep syrRecip syrRecipDiff syrDiff
        split_ifs <;> ring
      rw [heq, abs_mul, abs_of_nonneg (by linarith [rDisc_le_one_34a x] : 0 ≤ 1 - rDisc x), syrRecipDiff_decomp j x]
      calc (1 - rDisc x) * |extCut j x + ∑ m ∈ Finset.range j, discPushIter (j - 1 - m) (locSource m) x|
          ≤ (1 - rDisc x) * (|extCut j x| + |∑ m ∈ Finset.range j, discPushIter (j - 1 - m) (locSource m) x|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (by linarith [rDisc_le_one_34a x])
        _ ≤ (1 - rDisc x) * (|extCut j x| + ∑ m ∈ Finset.range j, |discPushIter (j - 1 - m) (locSource m) x|) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
              (by linarith [rDisc_le_one_34a x])
        _ = (1 - rDisc x) * |extCut j x| +
              ∑ m ∈ Finset.range j, (1 - rDisc x) * |discPushIter (j - 1 - m) (locSource m) x| := by
            rw [mul_add, Finset.mul_sum]
    have hsum_rhs := hext_l1.1.add (summable_sum fun m hm => (htr_m m hm).1)
    calc ∑' x : ℕ, |lambdaStep (j + 1) x - lambdaStep j x|
        ≤ ∑' x : ℕ, ((1 - rDisc x) * |extCut j x| +
            ∑ m ∈ Finset.range j, (1 - rDisc x) * |discPushIter (j - 1 - m) (locSource m) x|) :=
          hsub_l1.tsum_le_tsum hpt hsum_rhs
      _ = (∑' x : ℕ, (1 - rDisc x) * |extCut j x|) +
            ∑ m ∈ Finset.range j, ∑' x : ℕ, (1 - rDisc x) * |discPushIter (j - 1 - m) (locSource m) x| := by
          rw [Summable.tsum_add hext_l1.1 (summable_sum fun m hm => (htr_m m hm).1),
            Summable.tsum_finsetSum fun m hm => (htr_m m hm).1]
      _ ≤ 2 * (2 / 3 : ℝ) ^ j +
            ∑ m ∈ Finset.range j, ∑ z ∈ Finset.range (3 ^ (m + 1)),
              |locSource m z| * (rDiscProd z (j - 1 - m) - rDiscProd z (j - m)) :=
          add_le_add hext_l1.2 (Finset.sum_le_sum fun m hm => (htr_m m hm).2)
  -- Sum over `j ∈ Finset.range J`: telescoping `rDiscProd` yields uniform bound `6 + ∑' m, sourceL1 m`!
  have hsum_inc : Summable (fun j : ℕ => ∑' x : ℕ, |lambdaStep (j + 1) x - lambdaStep j x|) := by
    refine summable_of_sum_range_le (fun j => tsum_nonneg fun _ => abs_nonneg _) (c := 6 + ∑' m : ℕ, sourceL1 m) fun J => ?_
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range J) => (hdiff_le j).2
    rw [Finset.sum_add_distrib] at h1
    refine h1.trans (add_le_add ?_ ?_)
    · -- `∑_{j < J} 2 * (2/3)^j ≤ 6`
      have hg : Summable (fun j : ℕ => 2 * (2 / 3 : ℝ) ^ j) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
      have hts : ∑' j : ℕ, 2 * (2 / 3 : ℝ) ^ j = 6 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      exact (hg.sum_le_tsum (Finset.range J) (fun _ _ => by positivity)).trans (le_of_eq hts)
    · -- Swap `j` and `m`, then telescope `∑_{k < J - 1 - m} (rDiscProd z k - rDiscProd z (k + 1)) ≤ 1`!
      have hswap : ∀ K : ℕ,
          ∑ j ∈ Finset.range K, ∑ m ∈ Finset.range j, ∑ z ∈ Finset.range (3 ^ (m + 1)),
              |locSource m z| * (rDiscProd z (j - 1 - m) - rDiscProd z (j - m)) =
          ∑ m ∈ Finset.range K, ∑ z ∈ Finset.range (3 ^ (m + 1)),
              |locSource m z| * ∑ k ∈ Finset.range (K - 1 - m), (rDiscProd z k - rDiscProd z (k + 1)) := by
        intro K
        induction K with
        | zero => simp
        | succ K ih =>
          rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
          have hlast : K + 1 - 1 - K = 0 := by omega
          rw [hlast, Finset.range_zero]
          simp only [Finset.sum_empty, mul_zero, Finset.sum_const_zero, add_zero]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_range] at hm
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ => ?_
          have hsub1 : K + 1 - 1 - m = (K - 1 - m) + 1 := by omega
          have hsub2 : K - m = (K - 1 - m) + 1 := by omega
          rw [hsub1, Finset.sum_range_succ, hsub2]; ring
      rw [hswap J]
      calc ∑ m ∈ Finset.range J, ∑ z ∈ Finset.range (3 ^ (m + 1)),
              |locSource m z| * ∑ k ∈ Finset.range (J - 1 - m), (rDiscProd z k - rDiscProd z (k + 1))
          ≤ ∑ m ∈ Finset.range J, sourceL1 m := by
            refine Finset.sum_le_sum fun m _ => ?_
            unfold sourceL1
            refine Finset.sum_le_sum fun z _ => ?_
            have htel : ∀ N : ℕ, ∑ k ∈ Finset.range N, (rDiscProd z k - rDiscProd z (k + 1)) = 1 - rDiscProd z N := by
              intro N
              induction N with
              | zero => simp [rDiscProd_zero_34a]
              | succ N ihN => rw [Finset.sum_range_succ, ihN]; ring
            rw [htel]
            exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [rDiscProd_nonneg_34a z (J - 1 - m)])
        _ ≤ ∑' m : ℕ, sourceL1 m :=
            sourceL1_summable.sum_le_tsum (Finset.range J) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  -- Deduce `|lambdaStep j x - lambdaLim x| ≤ ∑' i, |lambdaStep (i + 1 + j) x - lambdaStep (i + j) x|`
  have hpt_bound : ∀ j x : ℕ,
      |lambdaStep j x - lambdaLim x| ≤ ∑' i : ℕ, |lambdaStep (i + 1 + j) x - lambdaStep (i + j) x| := by
    intro j x
    have hsum_i : Summable (fun i : ℕ => |lambdaStep (i + 1 + j) x - lambdaStep (i + j) x|) := by
      refine ((summable_nat_add_iff j).mpr hsum_inc).of_nonneg_of_le (fun _ => abs_nonneg _) fun i => ?_
      rw [show i + 1 + j = i + j + 1 by omega]
      exact (hdiff_le (i + j)).1.le_tsum x (fun _ _ => abs_nonneg _)
    have hsum_i' : Summable (fun i : ℕ => lambdaStep (i + 1 + j) x - lambdaStep (i + j) x) :=
      Summable.of_norm (by simpa only [Real.norm_eq_abs] using hsum_i)
    have hlim_x : Tendsto (fun N : ℕ => lambdaStep (N + j) x) atTop (nhds (lambdaLim x)) := by
      unfold lambdaStep lambdaLim syrRecip syrRecipLimit
      by_cases hx : x % 2 = 1
      · simp only [hx, ↓reduceIte]
        have h1 := ((syracuse_density_pointwise_limit_exists.1 x hx).1.div_const (x : ℝ)).const_mul (1 - rDisc x)
        exact h1.comp (tendsto_add_atTop_nat j)
      · simp [hx]
    have htel_x : ∀ N : ℕ,
        ∑ i ∈ Finset.range N, (lambdaStep (i + 1 + j) x - lambdaStep (i + j) x) =
        lambdaStep (N + j) x - lambdaStep j x := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have hcast : N + 1 + j = N + j + 1 := by omega
        rw [hcast]; ring
    have heq : ∑' i : ℕ, (lambdaStep (i + 1 + j) x - lambdaStep (i + j) x) = lambdaLim x - lambdaStep j x := by
      have h1 := hsum_i'.hasSum.tendsto_sum_nat
      simp_rw [htel_x] at h1
      exact tendsto_nhds_unique h1 (hlim_x.sub tendsto_const_nhds)
    rw [abs_sub_comm, ← heq]
    have h := norm_tsum_le_tsum_norm hsum_i'.norm
    simpa only [Real.norm_eq_abs] using h
  -- Sum over `x` for each `j`
  have hl1_dist : ∀ j : ℕ,
      Summable (fun x : ℕ => |lambdaStep j x - lambdaLim x|) ∧
      (∑' x : ℕ, |lambdaStep j x - lambdaLim x|) ≤
        ∑' i : ℕ, ∑' x : ℕ, |lambdaStep (i + j + 1) x - lambdaStep (i + j) x| := by
    intro j
    have hpart : ∀ N : ℕ, ∑ x ∈ Finset.range N, |lambdaStep j x - lambdaLim x| ≤
        ∑' i : ℕ, ∑' x : ℕ, |lambdaStep (i + j + 1) x - lambdaStep (i + j) x| := by
      intro N
      have hsi : ∀ x ∈ Finset.range N, Summable (fun i : ℕ => |lambdaStep (i + 1 + j) x - lambdaStep (i + j) x|) := by
        intro x _
        refine ((summable_nat_add_iff j).mpr hsum_inc).of_nonneg_of_le (fun _ => abs_nonneg _) fun i => ?_
        rw [show i + 1 + j = i + j + 1 by omega]
        exact (hdiff_le (i + j)).1.le_tsum x (fun _ _ => abs_nonneg _)
      calc ∑ x ∈ Finset.range N, |lambdaStep j x - lambdaLim x|
          ≤ ∑ x ∈ Finset.range N, ∑' i : ℕ, |lambdaStep (i + 1 + j) x - lambdaStep (i + j) x| :=
            Finset.sum_le_sum fun x _ => hpt_bound j x
        _ = ∑' i : ℕ, ∑ x ∈ Finset.range N, |lambdaStep (i + 1 + j) x - lambdaStep (i + j) x| :=
            (Summable.tsum_finsetSum hsi).symm
        _ ≤ ∑' i : ℕ, ∑' x : ℕ, |lambdaStep (i + j + 1) x - lambdaStep (i + j) x| := by
            refine (summable_sum hsi).tsum_le_tsum (fun i => ?_) ((summable_nat_add_iff j).mpr hsum_inc)
            have hcast : i + 1 + j = i + j + 1 := by omega
            simp_rw [hcast]
            exact (hdiff_le (i + j)).1.sum_le_tsum (Finset.range N) (fun _ _ => abs_nonneg _)
    have hsum := summable_of_sum_range_le (fun _ => abs_nonneg _) hpart
    exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩
  have hlim_l1 : Summable (fun x : ℕ => |lambdaLim x|) := by
    refine ((lambdaStep_l1_summable 0).add (hl1_dist 0).1).of_nonneg_of_le (fun _ => abs_nonneg _) fun x => ?_
    have h1 := abs_sub_le (lambdaLim x) (lambdaStep 0 x) 0
    rw [sub_zero, sub_zero, abs_sub_comm (lambdaLim x)] at h1
    linarith
  refine ⟨hlim_l1, ?_⟩
  have htail_tend : Tendsto (fun j : ℕ => ∑' i : ℕ, ∑' x : ℕ, |lambdaStep (i + j + 1) x - lambdaStep (i + j) x|)
      atTop (nhds 0) := by
    have h1 := hsum_inc.hasSum.tendsto_sum_nat
    have hrew : ∀ j : ℕ, (∑' i : ℕ, ∑' x : ℕ, |lambdaStep (i + j + 1) x - lambdaStep (i + j) x|) =
        (∑' k : ℕ, ∑' x : ℕ, |lambdaStep (k + 1) x - lambdaStep k x|) -
          ∑ k ∈ Finset.range j, ∑' x : ℕ, |lambdaStep (k + 1) x - lambdaStep k x| := by
      intro j; linarith [hsum_inc.sum_add_tsum_nat_add j]
    simp_rw [hrew]
    simpa using (tendsto_const_nhds (x := ∑' k : ℕ, ∑' x : ℕ, |lambdaStep (k + 1) x - lambdaStep k x|)).sub h1
  exact squeeze_zero (fun j => tsum_nonneg fun _ => abs_nonneg _) (fun j => (hl1_dist j).2) htail_tend

private theorem lambdaLim_nonneg (x : ℕ) : 0 ≤ lambdaLim x := by
  unfold lambdaLim syrRecipLimit
  by_cases hx : x % 2 = 1
  · simp only [hx, ↓reduceIte]
    have h1 : 0 ≤ 1 - rDisc x := by linarith [rDisc_le_one_34a x]
    have h2 : 0 ≤ syrLimit x :=
      ge_of_tendsto' (syracuse_density_pointwise_limit_exists.1 x hx).1 (fun n => syrDensity_nonneg n x)
    exact mul_nonneg h1 (div_nonneg h2 (Nat.cast_nonneg x))
  · simp [hx]

private theorem lambdaLim_even (x : ℕ) (hx : x % 2 ≠ 1) : lambdaLim x = 0 := by
  simp [lambdaLim, syrRecipLimit, hx]

/-! ### 4.3 `R_n / n → 0` in `ℓ²` -/

/-- For every odd `z`, the Cesàro-scaled discounted orbit sum `(1/n) ∑_{k < n - 1 - m} r_k(z) δ_{U^k z}`
tends to `0` in `ℓ²` as `n → ∞`. -/
private theorem single_orbit_disc_cesaro_l2_tendsto_zero {z : ℕ} (hz : z % 2 = 1) (m : ℕ) :
    Tendsto (fun n : ℕ => l2Norm (fun y => (1 / (n : ℝ)) *
        ∑ k ∈ Finset.range (n - 1 - m), if syrOdd z k = y then rDiscProd z k else 0))
      atTop (nhds 0) := by
  by_cases hinj : Function.Injective (syrOdd z)
  · -- Nonperiodic orbit: pairwise orthogonal point masses, so `l2NormSq ≤ n / n^2 = 1 / n → 0`!
    have hbound : ∀ n : ℕ, 1 ≤ n →
        l2Norm (fun y => (1 / (n : ℝ)) * ∑ k ∈ Finset.range (n - 1 - m),
          if syrOdd z k = y then rDiscProd z k else 0) ≤ 1 / Real.sqrt (n : ℝ) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      set K := n - 1 - m
      let S : Finset ℕ := (Finset.range K).image (syrOdd z)
      have hsupp : ∀ y : ℕ, y ∉ S →
          ((1 / (n : ℝ)) * ∑ k ∈ Finset.range K, if syrOdd z k = y then rDiscProd z k else 0) ^ 2 = 0 := by
        intro y hy
        have h0 : ∑ k ∈ Finset.range K, (if syrOdd z k = y then rDiscProd z k else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hne : syrOdd z k ≠ y := fun h => hy (Finset.mem_image.mpr ⟨k, hk, h⟩)
            simp [hne]
        rw [h0, mul_zero, zero_pow (by decide)]
      have hsq : l2NormSq (fun y => (1 / (n : ℝ)) * ∑ k ∈ Finset.range K,
          if syrOdd z k = y then rDiscProd z k else 0) ≤ 1 / (n : ℝ) := by
        unfold l2NormSq
        rw [tsum_eq_sum hsupp]
        have hval : ∀ y ∈ S,
            ((1 / (n : ℝ)) * ∑ k ∈ Finset.range K, if syrOdd z k = y then rDiscProd z k else 0) ^ 2 ≤
            (1 / (n : ℝ)) ^ 2 := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨k₀, hk₀, rfl⟩
          rw [Finset.sum_eq_single k₀]
          · simp only [↓reduceIte]
            have hnn : 0 ≤ (1 / (n : ℝ)) * rDiscProd z k₀ := mul_nonneg (by positivity) (rDiscProd_nonneg_34a z k₀)
            have hle : (1 / (n : ℝ)) * rDiscProd z k₀ ≤ 1 / (n : ℝ) :=
              mul_le_of_le_one_right (by positivity) (rDiscProd_le_one_34a z k₀)
            exact pow_le_pow_left₀ hnn hle 2
          · intro k _ hne
            have hne' : syrOdd z k ≠ syrOdd z k₀ := fun h => hne (hinj h)
            simp [hne']
          · intro hnot; exact False.elim (hnot hk₀)
        calc ∑ y ∈ S, ((1 / (n : ℝ)) * ∑ k ∈ Finset.range K, if syrOdd z k = y then rDiscProd z k else 0) ^ 2
            ≤ ∑ _y ∈ S, (1 / (n : ℝ)) ^ 2 := Finset.sum_le_sum hval
          _ = (S.card : ℝ) * (1 / (n : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) * (1 / (n : ℝ)) ^ 2 := by
              have hcard : S.card ≤ n := le_trans Finset.card_image_le (by rw [Finset.card_range]; omega)
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
          _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
      calc l2Norm (fun y => (1 / (n : ℝ)) * ∑ k ∈ Finset.range K, if syrOdd z k = y then rDiscProd z k else 0)
          ≤ Real.sqrt (1 / (n : ℝ)) := Real.sqrt_le_sqrt hsq
        _ = 1 / Real.sqrt (n : ℝ) := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hsqrt_tend : Tendsto (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      exact (tendsto_inv_atTop_zero.comp h1).congr fun _ => (one_div _).symm
    exact squeeze_zero' (Eventually.of_forall fun _ => l2Norm_nonneg _)
      (eventually_ge_atTop 1 |>.mono hbound) hsqrt_tend
  · -- Eventually periodic orbit: `rDiscProd z k → 0`, so Cesàro `ℓ¹` (hence `ℓ²`) bound → `0`!
    unfold Function.Injective at hinj
    push Not at hinj
    rcases hinj with ⟨i, j, hij, hne⟩
    have hrep : ∃ t₀ P : ℕ, 0 < P ∧ syrOdd z (t₀ + P) = syrOdd z t₀ := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨i, j - i, by omega, by rw [Nat.add_sub_cancel' hlt.le]; exact hij.symm⟩
      · exact ⟨j, i - j, by omega, by rw [Nat.add_sub_cancel' hgt.le]; exact hij⟩
    rcases hrep with ⟨t₀, P, hP_pos, hP_eq⟩
    set y₀ := syrOdd z t₀
    have hy₀_odd : y₀ % 2 = 1 := syrOdd_odd_34a hz t₀
    have hy₀_per : syrOdd y₀ P = y₀ := by dsimp only [y₀]; rw [← syrOdd_add_34a, hP_eq]
    set q := rDiscProd y₀ P
    have hq_nn : 0 ≤ q := rDiscProd_nonneg_34a y₀ P
    have hq_lt1 : q < 1 := by
      obtain ⟨P', hP'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : P ≠ 0)
      have h1 := rDiscProd_succ_34a y₀ P'
      have h2 := rDiscProd_le_one_34a y₀ P'
      have h3 := rDisc_lt_one_34a (syrOdd y₀ P')
      have h4 := rDisc_pos_34a (syrOdd_pos_34a hy₀_odd P')
      have h5 := rDiscProd_pos_34a hy₀_odd P'
      dsimp only [q]; rw [hP', h1]; nlinarith
    have hmul_P : ∀ t : ℕ, rDiscProd y₀ (t * P) = q ^ t ∧ syrOdd y₀ (t * P) = y₀ := by
      intro t
      induction t with
      | zero => simp [rDiscProd, syrOdd_zero_34a]
      | succ t iht =>
        rw [Nat.succ_mul, rDiscProd_add_34a, syrOdd_add_34a, iht.2, iht.1, pow_succ, hy₀_per]
        exact ⟨rfl, rfl⟩
    have hr_tend : Tendsto (rDiscProd z) atTop (nhds 0) := by
      have hidx : Tendsto (fun k : ℕ => (k - t₀) / P) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => ⟨t₀ + b * P, fun k hk => (Nat.le_div_iff_mul_le hP_pos).mpr (by omega)⟩
      refine squeeze_zero (fun k => rDiscProd_nonneg_34a z k) (fun k => ?_)
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1).comp hidx)
      by_cases hkt : t₀ ≤ k
      · have hle_idx : t₀ + ((k - t₀) / P) * P ≤ k := by
          have := Nat.div_mul_le_self (k - t₀) P; omega
        calc rDiscProd z k ≤ rDiscProd z (t₀ + ((k - t₀) / P) * P) := rDiscProd_antitone_34a z hle_idx
          _ = rDiscProd z t₀ * rDiscProd y₀ (((k - t₀) / P) * P) := rDiscProd_add_34a z t₀ _
          _ = rDiscProd z t₀ * q ^ ((k - t₀) / P) := by rw [(hmul_P _).1]
          _ ≤ q ^ ((k - t₀) / P) := mul_le_of_le_one_left (pow_nonneg hq_nn _) (rDiscProd_le_one_34a z t₀)
      · have h0 : (k - t₀) / P = 0 := by rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_div]
        dsimp only [Function.comp_apply]; rw [h0, pow_zero]; exact rDiscProd_le_one_34a z k
    have hces := cesaro_tendsto_zero_of_tendsto_zero (fun k => rDiscProd_nonneg_34a z k) hr_tend
    refine squeeze_zero (fun _ => l2Norm_nonneg _) (fun n => ?_) hces
    set K := n - 1 - m
    let f : ℕ → ℝ := fun y => (1 / (n : ℝ)) * ∑ k ∈ Finset.range K, if syrOdd z k = y then rDiscProd z k else 0
    have hsupp : ∀ y, 2 ^ K * (z + 1) ≤ y → f y = 0 := by
      intro y hy
      dsimp only [f]
      have h0 : ∑ k ∈ Finset.range K, (if syrOdd z k = y then rDiscProd z k else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          rw [Finset.mem_range] at hk
          have h1 := syrOdd_le_two_pow_mul hz k
          have h2 : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hk.le
          have hne : syrOdd z k ≠ y := by nlinarith [show 0 < 2 ^ k by positivity]
          simp [hne]
      rw [h0, mul_zero]
    have hl2_le := (l2Norm_le_l1_of_support_lt hsupp).2
    refine hl2_le.trans ?_
    have hnn_f : ∀ y, 0 ≤ f y := fun y => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ => by split_ifs <;> [exact rDiscProd_nonneg_34a z k; exact le_rfl])
    calc ∑ y ∈ Finset.range (2 ^ K * (z + 1)), |f y|
        = ∑ y ∈ Finset.range (2 ^ K * (z + 1)), f y :=
          Finset.sum_congr rfl fun y _ => abs_of_nonneg (hnn_f y)
      _ = (1 / (n : ℝ)) * ∑ k ∈ Finset.range K, ∑ y ∈ Finset.range (2 ^ K * (z + 1)),
            if syrOdd z k = y then rDiscProd z k else 0 := by
          dsimp only [f]; rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (1 / (n : ℝ)) * ∑ k ∈ Finset.range K, rDiscProd z k := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
          by_cases hlt : syrOdd z k < 2 ^ K * (z + 1)
          · rw [Finset.sum_eq_single (syrOdd z k)]
            · simp
            · intro y _ hne; simp [Ne.symm hne]
            · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hlt))
          · have h0 : ∑ y ∈ Finset.range (2 ^ K * (z + 1)), (if syrOdd z k = y then rDiscProd z k else 0) = 0 :=
              Finset.sum_eq_zero fun y hy => by rw [Finset.mem_range] at hy; simp [show syrOdd z k ≠ y by omega]
            rw [h0]; exact rDiscProd_nonneg_34a z k
      _ ≤ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, rDiscProd z k :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (by omega)) (fun _ _ _ => rDiscProd_nonneg_34a z _)) (by positivity)

/-- `syrRecip n` is in `ℓ²` for every `n`, and `(1 / n) * l2Norm (syrRecip n) → 0`. -/
private theorem syrRecip_div_n_l2_tendsto_zero :
    (∀ n : ℕ, Summable (fun y : ℕ => (syrRecip n y) ^ 2)) ∧
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) * l2Norm (syrRecip n)) atTop (nhds 0) := by
  have hsum_R : ∀ n : ℕ, Summable (fun y : ℕ => (syrRecip n y) ^ 2) := by
    intro n
    refine (summable_inv_sq_34a.mul_left (((2 : ℝ) ^ n) ^ 2 * 4)).of_nonneg_of_le (fun _ => sq_nonneg _) fun y => ?_
    unfold syrRecip
    by_cases hy : y % 2 = 1
    · simp only [hy, ↓reduceIte]
      have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (show 1 ≤ y by omega)
      have h2y : ((y + 1 : ℕ) : ℝ) ≤ 2 * (y : ℝ) := by push_cast; linarith
      have hsq : ((y + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (y : ℝ) ^ 2 := by nlinarith
      calc (syrDensity n y / (y : ℝ)) ^ 2
          = (syrDensity n y) ^ 2 / (y : ℝ) ^ 2 := by rw [div_pow]
        _ ≤ ((2 : ℝ) ^ n) ^ 2 / (y : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (syrDensity_nonneg n y) (syrDensity_le_two_pow n y) 2) (sq_nonneg _)
        _ ≤ (((2 : ℝ) ^ n) ^ 2 * 4) * (1 / ((y + 1 : ℕ) : ℝ) ^ 2) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_nonneg ((2 : ℝ) ^ n)]
    · simp only [hy, ↓reduceIte, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (by positivity) (by positivity)
  refine ⟨hsum_R, ?_⟩
  -- Exact decomposition of `syrRecip n` by summing `b_j = E_j + ∑_{m < j} A^{j-1-m} D_m`:
  -- `R_n = R_0 + ∑_{j < n} E_j + ∑_{m < n} ∑_{k < n - 1 - m} A^k D_m`
  have hR_decomp : ∀ n y : ℕ,
      syrRecip n y = syrRecip 0 y + (∑ j ∈ Finset.range n, extCut j y) +
        ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (n - 1 - m), discPushIter k (locSource m) y := by
    intro n y
    have htel : syrRecip n y = syrRecip 0 y + ∑ j ∈ Finset.range n, syrRecipDiff j y := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ← ih]
        unfold syrRecip syrRecipDiff syrDiff; split_ifs <;> ring
    rw [htel]
    clear htel
    simp_rw [syrRecipDiff_decomp]
    rw [Finset.sum_add_distrib, ← add_assoc]
    congr 1
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hlast : n + 1 - 1 - n = 0 := by omega
      rw [hlast, Finset.range_zero, Finset.sum_empty, add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_range] at hm
      rw [show n + 1 - 1 - m = (n - 1 - m) + 1 by omega, Finset.sum_range_succ]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := (tendsto_order.mp sourceL1_tail_tendsto_zero).2 (ε / 4) (by linarith) |>.exists
  -- Term 1: `(1/n) * l2Norm (syrRecip 0) → 0`
  have hT1 : Tendsto (fun n : ℕ => (1 / (n : ℝ)) * l2Norm (syrRecip 0)) atTop (nhds 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (l2Norm (syrRecip 0))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp hT1).2 (ε / 4) (by linarith))
  -- Term 2: `(1/n) * ∑_{j < n} l2Norm (extCut j) → 0` by Cesàro mean
  have hT2 := cesaro_tendsto_zero_of_tendsto_zero (fun j => l2Norm_nonneg (extCut j)) extCut_l2Norm_tendsto_zero
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_order.mp hT2).2 (ε / 4) (by linarith))
  -- Term 3: fixed-`M` head `(1/n) * ∑_{p ∈ I_M} |D_{p.1}(p.2)| * l2Norm (∑_{k < n-1-p.1} r_k δ_{U^k p.2}) → 0`
  let I_M : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range M).sigma (fun m => (Finset.range (3 ^ (m + 1))).filter (fun z => z % 2 = 1))
  have hT3 : Tendsto (fun n : ℕ => ∑ p ∈ I_M, |locSource p.1 p.2| *
      l2Norm (fun y => (1 / (n : ℝ)) * ∑ k ∈ Finset.range (n - 1 - p.1),
        if syrOdd p.2 k = y then rDiscProd p.2 k else 0)) atTop (nhds 0) := by
    have h0 : ∑ _p ∈ I_M, (0 : ℝ) = 0 := Finset.sum_const_zero
    rw [← h0]
    refine tendsto_finset_sum_34a I_M _ _ fun p hp => ?_
    have hpz := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    simpa using (single_orbit_disc_cesaro_l2_tendsto_zero hpz p.1).const_mul |locSource p.1 p.2|
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp ((tendsto_order.mp hT3).2 (ε / 4) (by linarith))
  refine ⟨max (max (max M 1) N₁) (max N₂ N₃), fun n hn => ?_⟩
  have hnM : M ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
  have hnN1 : N₁ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hnN2 : N₂ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnN3 : N₃ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (l2Norm_nonneg _))]
  -- Split `R_n / n` into the 4 pieces in `ℓ²`
  let f0 : ℕ → ℝ := fun y => (1 / (n : ℝ)) * syrRecip 0 y
  let fE : ℕ → ℝ := fun y => (1 / (n : ℝ)) * ∑ j ∈ Finset.range n, extCut j y
  let fH : ℕ → ℝ := fun y => (1 / (n : ℝ)) * ∑ m ∈ Finset.range M,
    ∑ k ∈ Finset.range (n - 1 - m), discPushIter k (locSource m) y
  let fT : ℕ → ℝ := fun y => (1 / (n : ℝ)) * ∑ m ∈ Finset.Ico M n,
    ∑ k ∈ Finset.range (n - 1 - m), discPushIter k (locSource m) y
  have hsum_f0 : Summable (fun y => (f0 y) ^ 2) := by
    have : (fun y => (f0 y) ^ 2) = fun y => (1 / (n : ℝ)) ^ 2 * (syrRecip 0 y) ^ 2 := by funext y; dsimp only [f0]; ring
    rw [this]; exact (hsum_R 0).mul_left _
  have hE_fin := l2Norm_finset_sum_le (Finset.range n) extCut (fun j _ => (exterior_l2_decay j).1)
  have hsum_fE : Summable (fun y => (fE y) ^ 2) := by
    have : (fun y => (fE y) ^ 2) = fun y => (1 / (n : ℝ)) ^ 2 * (∑ j ∈ Finset.range n, extCut j y) ^ 2 := by
      funext y; dsimp only [fE]; ring
    rw [this]; exact hE_fin.1.mul_left _
  have hD_fin : ∀ m k : ℕ, Summable (fun y => (discPushIter k (locSource m) y) ^ 2) ∧
      l2Norm (discPushIter k (locSource m)) ≤ sourceL1 m := fun m k => by
    have h1 := l2Norm_le_l1_of_support_lt (discPushIter_locSource_support m k)
    exact ⟨h1.1, h1.2.trans (discPushIter_locSource_l1_le m k)⟩
  have hM_fin : ∀ s : Finset ℕ,
      Summable (fun y => (∑ m ∈ s, ∑ k ∈ Finset.range (n - 1 - m), discPushIter k (locSource m) y) ^ 2) := fun s =>
    (l2Norm_finset_sum_le s _ fun m _ =>
      (l2Norm_finset_sum_le (Finset.range (n - 1 - m)) (fun k => discPushIter k (locSource m))
        fun k _ => (hD_fin m k).1).1).1
  have hsum_fH : Summable (fun y => (fH y) ^ 2) := by
    have : (fun y => (fH y) ^ 2) = fun y => (1 / (n : ℝ)) ^ 2 *
        (∑ m ∈ Finset.range M, ∑ k ∈ Finset.range (n - 1 - m), discPushIter k (locSource m) y) ^ 2 := by
      funext y; dsimp only [fH]; ring
    rw [this]; exact (hM_fin (Finset.range M)).mul_left _
  have hsum_fT : Summable (fun y => (fT y) ^ 2) := by
    have : (fun y => (fT y) ^ 2) = fun y => (1 / (n : ℝ)) ^ 2 *
        (∑ m ∈ Finset.Ico M n, ∑ k ∈ Finset.range (n - 1 - m), discPushIter k (locSource m) y) ^ 2 := by
      funext y; dsimp only [fT]; ring
    rw [this]; exact (hM_fin (Finset.Ico M n)).mul_left _
  have hdecomp_n : (fun y => (1 / (n : ℝ)) * syrRecip n y) = fun y => (f0 y + fE y) + (fH y + fT y) := by
    funext y
    dsimp only [f0, fE, fH, fT]
    rw [hR_decomp n y, ← Finset.sum_range_add_sum_Ico
      (fun m => ∑ k ∈ Finset.range (n - 1 - m), discPushIter k (locSource m) y) hnM]
    ring
  have hnorm_tot : (1 / (n : ℝ)) * l2Norm (syrRecip n) ≤ l2Norm f0 + l2Norm fE + l2Norm fH + l2Norm fT := by
    have hscale : (1 / (n : ℝ)) * l2Norm (syrRecip n) = l2Norm (fun y => (1 / (n : ℝ)) * syrRecip n y) := by
      rw [l2Norm_const_mul, abs_of_pos (by positivity)]
    rw [hscale, hdecomp_n]
    have h1 := l2Norm_add_le (summable_sq_add hsum_f0 hsum_fE) (summable_sq_add hsum_fH hsum_fT)
    have h2 := l2Norm_add_le hsum_f0 hsum_fE
    have h3 := l2Norm_add_le hsum_fH hsum_fT
    linarith
  have hB0 : l2Norm f0 < ε / 4 := by
    have : l2Norm f0 = (1 / (n : ℝ)) * l2Norm (syrRecip 0) := by
      dsimp only [f0]; rw [l2Norm_const_mul, abs_of_pos (by positivity)]
    rw [this]; exact hN₁ n hnN1
  have hBE : l2Norm fE < ε / 4 := by
    have h1 : l2Norm fE = (1 / (n : ℝ)) * l2Norm (fun y => ∑ j ∈ Finset.range n, extCut j y) := by
      dsimp only [fE]; rw [l2Norm_const_mul, abs_of_pos (by positivity)]
    rw [h1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hE_fin.2 (by positivity)) (hN₂ n hnN2)
  have hBH : l2Norm fH < ε / 4 := by
    have hfH_eq : fH = fun y => ∑ p ∈ I_M, locSource p.1 p.2 *
        ((1 / (n : ℝ)) * ∑ k ∈ Finset.range (n - 1 - p.1), if syrOdd p.2 k = y then rDiscProd p.2 k else 0) := by
      funext y
      dsimp only [fH, I_M]
      rw [Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp_rw [discPushIter_eq_sum_of_support_lt (fun z hz => locSource_eq_zero_of_ge hz)
        (fun z hz => locSource_eq_zero_of_even hz)]
      rw [Finset.sum_comm, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hzo : z % 2 = 1
      · simp only [hzo, true_and, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      · simp only [hzo, false_and, ↓reduceIte, Finset.sum_const_zero, mul_zero]
    rw [hfH_eq]
    have hpiece_sq : ∀ p ∈ I_M, Summable (fun y : ℕ => (locSource p.1 p.2 *
        ((1 / (n : ℝ)) * ∑ k ∈ Finset.range (n - 1 - p.1), if syrOdd p.2 k = y then rDiscProd p.2 k else 0)) ^ 2) := by
      intro p hp
      have hpz := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      refine summable_of_ne_finset_zero (s := Finset.range (2 ^ (n - 1 - p.1) * (p.2 + 1))) fun y hy => ?_
      rw [Finset.mem_range, not_lt] at hy
      have h0 : ∑ k ∈ Finset.range (n - 1 - p.1), (if syrOdd p.2 k = y then rDiscProd p.2 k else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          rw [Finset.mem_range] at hk
          have h1 := syrOdd_le_two_pow_mul hpz k
          have h2 : 2 ^ k ≤ 2 ^ (n - 1 - p.1) := Nat.pow_le_pow_right (by decide) hk.le
          have hne : syrOdd p.2 k ≠ y := by nlinarith [show 0 < 2 ^ k by positivity]
          simp [hne]
      rw [h0, mul_zero, mul_zero, zero_pow (by decide)]
    have hle := (l2Norm_finset_sum_le I_M _ hpiece_sq).2
    have hnorm_p : ∀ p ∈ I_M,
        l2Norm (fun y => locSource p.1 p.2 *
          ((1 / (n : ℝ)) * ∑ k ∈ Finset.range (n - 1 - p.1), if syrOdd p.2 k = y then rDiscProd p.2 k else 0)) =
        |locSource p.1 p.2| * l2Norm (fun y => (1 / (n : ℝ)) *
          ∑ k ∈ Finset.range (n - 1 - p.1), if syrOdd p.2 k = y then rDiscProd p.2 k else 0) :=
      fun p _ => l2Norm_const_mul _ _
    rw [Finset.sum_congr rfl hnorm_p] at hle
    exact lt_of_le_of_lt hle (hN₃ n hnN3)
  have hBT : l2Norm fT < ε / 4 := by
    have h1 : l2Norm fT = (1 / (n : ℝ)) * l2Norm (fun y => ∑ m ∈ Finset.Ico M n,
        ∑ k ∈ Finset.range (n - 1 - m), discPushIter k (locSource m) y) := by
      dsimp only [fT]; rw [l2Norm_const_mul, abs_of_pos (by positivity)]
    rw [h1]
    have h2 := (l2Norm_finset_sum_le (Finset.Ico M n)
      (fun m y => ∑ k ∈ Finset.range (n - 1 - m), discPushIter k (locSource m) y)
      (fun m _ => (l2Norm_finset_sum_le (Finset.range (n - 1 - m)) (fun k => discPushIter k (locSource m))
        fun k _ => (hD_fin m k).1).1)).2
    have h3 : ∑ m ∈ Finset.Ico M n, l2Norm (fun y => ∑ k ∈ Finset.range (n - 1 - m), discPushIter k (locSource m) y) ≤
        (n : ℝ) * ∑' j : ℕ, sourceL1 (j + M) := by
      calc ∑ m ∈ Finset.Ico M n, l2Norm (fun y => ∑ k ∈ Finset.range (n - 1 - m), discPushIter k (locSource m) y)
          ≤ ∑ m ∈ Finset.Ico M n, ∑ k ∈ Finset.range (n - 1 - m), l2Norm (discPushIter k (locSource m)) :=
            Finset.sum_le_sum fun m _ =>
              (l2Norm_finset_sum_le (Finset.range (n - 1 - m)) (fun k => discPushIter k (locSource m))
                fun k _ => (hD_fin m k).1).2
        _ ≤ ∑ m ∈ Finset.Ico M n, ∑ _k ∈ Finset.range (n - 1 - m), sourceL1 m :=
            Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun k _ => (hD_fin m k).2
        _ ≤ ∑ m ∈ Finset.Ico M n, (n : ℝ) * sourceL1 m := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n - 1 - m ≤ n by omega))
              (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        _ = (n : ℝ) * ∑ m ∈ Finset.Ico M n, sourceL1 m := by rw [← Finset.mul_sum]
        _ ≤ (n : ℝ) * ∑' j : ℕ, sourceL1 (j + M) := by
            refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
            have hbi : ∑ m ∈ Finset.Ico M n, sourceL1 m = ∑ j ∈ Finset.range (n - M), sourceL1 (j + M) :=
              Finset.sum_nbij (fun m => m - M)
                (fun m hm => Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hm; omega))
                (fun m₁ hm₁ m₂ hm₂ h => by simp only [Finset.mem_coe, Finset.mem_Ico] at hm₁ hm₂; dsimp only at h; omega)
                (fun j hj => by
                  simp only [Finset.mem_coe, Finset.mem_range] at hj
                  exact ⟨j + M, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩)
                (fun m hm => by rw [Finset.mem_Ico] at hm; rw [Nat.sub_add_cancel hm.1])
            rw [hbi]
            exact ((summable_nat_add_iff M).mpr sourceL1_summable).sum_le_tsum _
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have h4 : (1 / (n : ℝ)) * l2Norm (fun y => ∑ m ∈ Finset.Ico M n,
        ∑ k ∈ Finset.range (n - 1 - m), discPushIter k (locSource m) y) ≤ ∑' j : ℕ, sourceL1 (j + M) := by
      calc (1 / (n : ℝ)) * _ ≤ (1 / (n : ℝ)) * ((n : ℝ) * ∑' j : ℕ, sourceL1 (j + M)) :=
            mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
        _ = ∑' j : ℕ, sourceL1 (j + M) := by field_simp [hn_pos.ne']
    exact lt_of_le_of_lt h4 hM
  linarith

/-! ### 4.4 Single-Point Cesàro Convergence of `Q^k δ_z` and Strong `ℓ²` Convergence `W_n → cycleProjLim` -/

private theorem minPeriod_spec {y : ℕ} (hy : isPeriodicOdd y) :
    0 < minPeriod y ∧ syrOdd y (minPeriod y) = y ∧
      ∀ r : ℕ, 0 < r → r < minPeriod y → syrOdd y r ≠ y := by
  have hdef : minPeriod y = Nat.find hy.2 := by unfold minPeriod; simp only [hy, ↓reduceDIte]
  rw [hdef]
  have hspec := Nat.find_spec hy.2
  refine ⟨hspec.1, hspec.2, fun r hr hlt heq => Nat.find_min hy.2 hlt ⟨hr, heq⟩⟩

private theorem syrOdd_mod_minPeriod {y : ℕ} (hy : isPeriodicOdd y) (k : ℕ) :
    syrOdd y k = syrOdd y (k % minPeriod y) := by
  have hsp := minPeriod_spec hy
  have hmul : ∀ q : ℕ, syrOdd y (q * minPeriod y) = y := by
    intro q
    induction q with
    | zero => simp [syrOdd_zero_34a]
    | succ q ih => rw [Nat.succ_mul, syrOdd_add_34a, ih, hsp.2.1]
  conv_lhs => rw [← Nat.div_add_mod k (minPeriod y), mul_comm (minPeriod y), syrOdd_add_34a, hmul]

private theorem syrOdd_injOn_minPeriod {y : ℕ} (hy : isPeriodicOdd y) :
    ∀ a b : ℕ, a < minPeriod y → b < minPeriod y → syrOdd y a = syrOdd y b → a = b := by
  have hsp := minPeriod_spec hy
  intro a b ha hb hab
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hcyc : syrOdd y (minPeriod y - (b - a)) = y := by
      have hstep : syrOdd y (a + (minPeriod y - b)) = syrOdd y (b + (minPeriod y - b)) := by
        rw [syrOdd_add_34a, syrOdd_add_34a, hab]
      rw [Nat.add_sub_cancel' hb.le, hsp.2.1] at hstep
      have hidx : a + (minPeriod y - b) = minPeriod y - (b - a) := by omega
      rwa [hidx] at hstep
    exact hsp.2.2 (minPeriod y - (b - a)) (by omega) (by omega) hcyc
  · have hstep : syrOdd y (b + (minPeriod y - a)) = syrOdd y (a + (minPeriod y - a)) := by
      rw [syrOdd_add_34a, syrOdd_add_34a, hab]
    rw [Nat.add_sub_cancel' ha.le, hsp.2.1] at hstep
    exact hsp.2.2 (b + (minPeriod y - a)) (by omega) (by omega) hstep

private theorem isPeriodicOdd_and_minPeriod_on_cycle {y : ℕ} (hy : isPeriodicOdd y) (r : ℕ) :
    isPeriodicOdd (syrOdd y r) ∧ minPeriod (syrOdd y r) = minPeriod y := by
  have hsp := minPeriod_spec hy
  have hper : isPeriodicOdd (syrOdd y r) := by
    refine ⟨syrOdd_odd_34a hy.1 r, minPeriod y, hsp.1, ?_⟩
    rw [← syrOdd_add_34a, Nat.add_comm, syrOdd_add_34a, hsp.2.1]
  refine ⟨hper, ?_⟩
  have hsp' := minPeriod_spec hper
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have : syrOdd (syrOdd y r) (minPeriod y) = syrOdd y r := by
      rw [← syrOdd_add_34a, Nat.add_comm, syrOdd_add_34a, hsp.2.1]
    exact hsp'.2.2 (minPeriod y) hsp.1 hgt this
  · by_contra hgt
    push Not at hgt
    -- Step `syrOdd y (r + minPeriod (syrOdd y r)) = syrOdd y r` forward to `y`
    have heq : syrOdd y (r + minPeriod (syrOdd y r)) = syrOdd y r := by
      rw [syrOdd_add_34a]; exact hsp'.2.1
    set rem := (minPeriod y - r % minPeriod y) % minPeriod y
    have hstep : syrOdd y (r + minPeriod (syrOdd y r) + rem) = syrOdd y (r + rem) := by
      rw [syrOdd_add_34a, heq, ← syrOdd_add_34a]
    have hry : syrOdd y (r + rem) = y := by
      rw [syrOdd_mod_minPeriod hy]
      have hmod : (r + rem) % minPeriod y = 0 := by
        have h1 : (r + (minPeriod y - r % minPeriod y)) % minPeriod y = 0 := by
          have hlt := Nat.mod_lt r hsp.1
          have h2 : r + (minPeriod y - r % minPeriod y) = (r / minPeriod y + 1) * minPeriod y := by
            have := Nat.div_add_mod r (minPeriod y)
            rw [add_mul, one_mul, mul_comm (r / minPeriod y)]
            omega
          rw [h2, Nat.mul_mod_left]
        dsimp only [rem]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1]
      rw [hmod, syrOdd_zero_34a]
    have hleft : syrOdd y (r + minPeriod (syrOdd y r) + rem) = syrOdd y (minPeriod (syrOdd y r)) := by
      rw [show r + minPeriod (syrOdd y r) + rem = (r + rem) + minPeriod (syrOdd y r) by omega,
        syrOdd_add_34a, hry]
    rw [hleft, hry] at hstep
    exact hsp.2.2 (minPeriod (syrOdd y r)) hsp'.1 hgt hstep

/-- Pointwise limit of the Cesàro average of a single odd unit mass `δ_z`:
`cycleProjPoint z y = 1 / |C|` if `z` enters the cycle of periodic `y`, else `0`. -/
private noncomputable def cycleProjPoint (z y : ℕ) : ℝ :=
  if inCycleBasin z y then 1 / (minPeriod y : ℝ) else 0

private theorem cycleProjPoint_nonneg (z y : ℕ) : 0 ≤ cycleProjPoint z y := by
  unfold cycleProjPoint; split_ifs <;> positivity

/-- Single-point Cesàro vector `(1 / n) * ∑_{k = 1}^{n} δ_{U^k z}`. -/
private noncomputable def cesaroPoint (z n y : ℕ) : ℝ :=
  if n = 0 then 0 else (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, if z % 2 = 1 ∧ syrOdd z (k + 1) = y then (1 : ℝ) else 0

/-- For every `z : ℕ`, `cycleProjPoint z` is finitely supported with `ℓ¹`-norm `≤ 1`, and
`cesaroPoint z n → cycleProjPoint z` in `ℓ²` as `n → ∞`. -/
private theorem cesaroPoint_tendsto_cycleProjPoint_l2 (z : ℕ) :
    Summable (fun y : ℕ => |cycleProjPoint z y|) ∧
    (∑' y : ℕ, |cycleProjPoint z y|) ≤ 1 ∧
    Tendsto (fun n : ℕ => l2Norm (fun y => cesaroPoint z n y - cycleProjPoint z y)) atTop (nhds 0) := by
  by_cases hzo : z % 2 = 1
  · by_cases hinj : Function.Injective (syrOdd z)
    · -- Escaping / nonrepeating odd orbit: `cycleProjPoint z = 0`, `l2Norm (cesaroPoint z n) = 1 / √n → 0`
      have hzero : ∀ y : ℕ, cycleProjPoint z y = 0 := by
        intro y
        unfold cycleProjPoint
        split_ifs with hb
        · exfalso
          rcases hb with ⟨_, hy, t, ht⟩
          have hsp := minPeriod_spec hy
          have heq : syrOdd z (t + minPeriod y) = syrOdd z t := by
            rw [syrOdd_add_34a, ht, hsp.2.1]
          have := hinj heq
          omega
        · rfl
      refine ⟨by simp [hzero], by simp [hzero], ?_⟩
      have hbound : ∀ n : ℕ, 1 ≤ n →
          l2Norm (fun y => cesaroPoint z n y - cycleProjPoint z y) ≤ 1 / Real.sqrt (n : ℝ) := by
        intro n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        let S : Finset ℕ := (Finset.range n).image (fun k => syrOdd z (k + 1))
        have hsupp : ∀ y : ℕ, y ∉ S → (cesaroPoint z n y - cycleProjPoint z y) ^ 2 = 0 := by
          intro y hy
          rw [hzero y, sub_zero]
          unfold cesaroPoint
          simp only [show n ≠ 0 by omega, ↓reduceIte]
          have h0 : ∑ k ∈ Finset.range n, (if z % 2 = 1 ∧ syrOdd z (k + 1) = y then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun k hk => by
              have hne : syrOdd z (k + 1) ≠ y := fun h => hy (Finset.mem_image.mpr ⟨k, hk, h⟩)
              simp [hne]
          rw [h0, mul_zero, zero_pow (by decide)]
        have hsq : l2NormSq (fun y => cesaroPoint z n y - cycleProjPoint z y) ≤ 1 / (n : ℝ) := by
          unfold l2NormSq
          rw [tsum_eq_sum hsupp]
          have hval : ∀ y ∈ S, (cesaroPoint z n y - cycleProjPoint z y) ^ 2 = (1 / (n : ℝ)) ^ 2 := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨k₀, hk₀, rfl⟩
            rw [hzero _, sub_zero]
            unfold cesaroPoint
            simp only [show n ≠ 0 by omega, ↓reduceIte]
            rw [Finset.sum_eq_single k₀]
            · simp [hzo]
            · intro k _ hne
              have hne' : syrOdd z (k + 1) ≠ syrOdd z (k₀ + 1) := fun h => hne (Nat.succ.inj (hinj h))
              simp [hne']
            · intro hnot; exact False.elim (hnot hk₀)
          rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
          have hcard : S.card ≤ n := le_trans Finset.card_image_le (by rw [Finset.card_range])
          calc (S.card : ℝ) * (1 / (n : ℝ)) ^ 2
              ≤ (n : ℝ) * (1 / (n : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
            _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
        calc l2Norm _ ≤ Real.sqrt (1 / (n : ℝ)) := Real.sqrt_le_sqrt hsq
          _ = 1 / Real.sqrt (n : ℝ) := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      have hsqrt_tend : Tendsto (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
        (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr fun _ => (one_div _).symm
      exact squeeze_zero' (Eventually.of_forall fun _ => l2Norm_nonneg _)
        (eventually_ge_atTop 1 |>.mono hbound) hsqrt_tend
    · -- Eventually periodic odd orbit: converges in `ℓ¹` (hence `ℓ²`) at rate `O(1 / n)` to uniform mass on cycle `C`!
      unfold Function.Injective at hinj
      push Not at hinj
      rcases hinj with ⟨i, j, hij, hne⟩
      have hrep : ∃ t₀ P : ℕ, 0 < P ∧ syrOdd z (t₀ + P) = syrOdd z t₀ := by
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨i, j - i, by omega, by rw [Nat.add_sub_cancel' hlt.le]; exact hij.symm⟩
        · exact ⟨j, i - j, by omega, by rw [Nat.add_sub_cancel' hgt.le]; exact hij⟩
      rcases hrep with ⟨t₀, P, hP_pos, hP_eq⟩
      set y₀ := syrOdd z t₀
      have hy₀_per : isPeriodicOdd y₀ :=
        ⟨syrOdd_odd_34a hzo t₀, P, hP_pos, by dsimp only [y₀]; rw [← syrOdd_add_34a, hP_eq]⟩
      set L := minPeriod y₀
      have hL_pos : 0 < L := (minPeriod_spec hy₀_per).1
      let C : Finset ℕ := (Finset.range L).image (syrOdd y₀)
      have hC_card : C.card = L := by
        rw [Finset.card_image_of_injOn (fun a ha b hb h =>
          syrOdd_injOn_minPeriod hy₀_per a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h),
          Finset.card_range]
      -- Characterize `inCycleBasin z y ↔ y ∈ C`
      have hbasin_iff : ∀ y : ℕ, inCycleBasin z y ↔ y ∈ C := by
        intro y
        constructor
        · rintro ⟨_, hy, t, rfl⟩
          -- For `m` large, `t + m * minPeriod (syrOdd z t) ≥ t₀`, so `syrOdd z t = syrOdd y₀ (...) ∈ C`!
          have hsp := minPeriod_spec hy
          have hmul : ∀ q : ℕ, syrOdd (syrOdd z t) (q * minPeriod (syrOdd z t)) = syrOdd z t := by
            intro q
            induction q with
            | zero => simp [syrOdd_zero_34a]
            | succ q ih => rw [Nat.succ_mul, syrOdd_add_34a, ih, hsp.2.1]
          have hge : t₀ ≤ t + t₀ * minPeriod (syrOdd z t) := by nlinarith [hsp.1]
          have heq : syrOdd z t = syrOdd y₀ (t + t₀ * minPeriod (syrOdd z t) - t₀) := by
            dsimp only [y₀]
            rw [← syrOdd_add_34a, Nat.add_sub_cancel' hge, syrOdd_add_34a, hmul t₀]
          rw [heq, syrOdd_mod_minPeriod hy₀_per]
          exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (Nat.mod_lt _ hL_pos), rfl⟩
        · intro hyC
          rcases Finset.mem_image.mp hyC with ⟨r, _, rfl⟩
          exact ⟨hzo, (isPeriodicOdd_and_minPeriod_on_cycle hy₀_per r).1, t₀ + r, by rw [syrOdd_add_34a]⟩
      have hval_C : ∀ y : ℕ, cycleProjPoint z y = if y ∈ C then 1 / (L : ℝ) else 0 := by
        intro y
        unfold cycleProjPoint
        by_cases hyC : y ∈ C
        · simp only [hyC, (hbasin_iff y).mpr hyC, ↓reduceIte]
          rcases Finset.mem_image.mp hyC with ⟨r, _, rfl⟩
          rw [(isPeriodicOdd_and_minPeriod_on_cycle hy₀_per r).2]
        · simp only [hyC, (hbasin_iff y).not.mpr hyC, ↓reduceIte]
      have hsum_pt : Summable (fun y : ℕ => |cycleProjPoint z y|) :=
        summable_of_ne_finset_zero (s := C) fun y hy => by rw [hval_C y]; simp [hy]
      have hl1_pt : ∑' y : ℕ, |cycleProjPoint z y| ≤ 1 := by
        rw [tsum_eq_sum (s := C) (fun y hy => by rw [hval_C y]; simp [hy])]
        have hrew : ∑ y ∈ C, |cycleProjPoint z y| = ∑ _y ∈ C, (1 / (L : ℝ)) :=
          Finset.sum_congr rfl fun y hy => by rw [hval_C y]; simp only [hy, ↓reduceIte]; rw [abs_of_pos (by positivity)]
        rw [hrew, Finset.sum_const, hC_card, nsmul_eq_mul]
        have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast hL_pos.ne'
        field_simp [hL_ne]; exact le_rfl
      refine ⟨hsum_pt, hl1_pt, ?_⟩
      -- Explicit `O(1 / n)` `ℓ¹` (hence `ℓ²`) convergence of `cesaroPoint z n` to `cycleProjPoint z`
      let T : Finset ℕ := (Finset.range t₀).image (fun k => syrOdd z (k + 1))
      let S : Finset ℕ := C ∪ T
      have hbound : ∀ n : ℕ, t₀ + 1 ≤ n →
          l2Norm (fun y => cesaroPoint z n y - cycleProjPoint z y) ≤
            ((3 * t₀ + L : ℕ) : ℝ) / (n : ℝ) := by
        intro n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hsupp_S : ∀ y : ℕ, y ∉ S → cesaroPoint z n y - cycleProjPoint z y = 0 := by
          intro y hy
          have hnotC : y ∉ C := fun h => hy (Finset.mem_union_left T h)
          have hnotT : y ∉ T := fun h => hy (Finset.mem_union_right C h)
          rw [hval_C y]; simp only [hnotC, ↓reduceIte, sub_zero]
          unfold cesaroPoint
          simp only [show n ≠ 0 by omega, ↓reduceIte]
          have h0 : ∑ k ∈ Finset.range n, (if z % 2 = 1 ∧ syrOdd z (k + 1) = y then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun k hk => by
              rw [Finset.mem_range] at hk
              by_cases hkt : k < t₀
              · have hne : syrOdd z (k + 1) ≠ y := fun h => hnotT (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hkt, h⟩)
                simp [hne]
              · have hmem : syrOdd z (k + 1) ∈ C := by
                  have h1 : syrOdd z (k + 1) = syrOdd y₀ (k + 1 - t₀) := by
                    dsimp only [y₀]; rw [← syrOdd_add_34a, Nat.add_sub_cancel' (by omega)]
                  rw [h1, syrOdd_mod_minPeriod hy₀_per]
                  exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (Nat.mod_lt _ hL_pos), rfl⟩
                have hne : syrOdd z (k + 1) ≠ y := fun h => hnotC (h ▸ hmem)
                simp [hne]
          rw [h0, mul_zero]
        have hl1_diff : Summable (fun y => |cesaroPoint z n y - cycleProjPoint z y|) :=
          summable_of_ne_finset_zero (s := S) fun y hy => by rw [hsupp_S y hy, abs_zero]
        refine (l2Norm_le_l1_of_summable hl1_diff).2.trans ?_
        rw [tsum_eq_sum (s := S) (fun y hy => by rw [hsupp_S y hy, abs_zero])]
        -- Split `S` into `C` and `T \ C`
        have hS_split : ∑ y ∈ S, |cesaroPoint z n y - cycleProjPoint z y| =
            (∑ y ∈ C, |cesaroPoint z n y - 1 / (L : ℝ)|) +
            ∑ y ∈ T \ C, |cesaroPoint z n y| := by
          have hu : S = C ∪ (T \ C) := by dsimp only [S]; exact (Finset.union_sdiff_self_eq_union).symm
          rw [hu, Finset.sum_union Finset.disjoint_sdiff]
          congr 1
          · exact Finset.sum_congr rfl fun y hy => by rw [hval_C y]; simp only [hy, ↓reduceIte]
          · exact Finset.sum_congr rfl fun y hy => by
              have hnotC : y ∉ C := (Finset.mem_sdiff.mp hy).2
              rw [hval_C y]; simp only [hnotC, ↓reduceIte, sub_zero]
        rw [hS_split]
        -- Piece 1: `∑_{y ∈ T \ C} |cesaroPoint z n y| ≤ t₀ / n`
        have hP1 : ∑ y ∈ T \ C, |cesaroPoint z n y| ≤ (t₀ : ℝ) / (n : ℝ) := by
          have hnn : ∀ y ∈ T \ C, 0 ≤ cesaroPoint z n y := fun y _ => by
            unfold cesaroPoint; split_ifs
            · exact le_rfl
            · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
          rw [Finset.sum_congr rfl fun y hy => abs_of_nonneg (hnn y hy)]
          calc ∑ y ∈ T \ C, cesaroPoint z n y
              = (1 / (n : ℝ)) * ∑ y ∈ T \ C, ∑ k ∈ Finset.range n,
                  if z % 2 = 1 ∧ syrOdd z (k + 1) = y then (1 : ℝ) else 0 := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun y _ => by unfold cesaroPoint; simp [show n ≠ 0 by omega]
            _ = (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, ∑ y ∈ T \ C,
                  if z % 2 = 1 ∧ syrOdd z (k + 1) = y then (1 : ℝ) else 0 := by rw [Finset.sum_comm]
            _ = (1 / (n : ℝ)) * ∑ k ∈ Finset.range t₀, ∑ y ∈ T \ C,
                  if z % 2 = 1 ∧ syrOdd z (k + 1) = y then (1 : ℝ) else 0 := by
                congr 1; symm
                refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
                rw [Finset.mem_range, not_lt] at hk
                refine Finset.sum_eq_zero fun y hy => ?_
                have hnotC : y ∉ C := (Finset.mem_sdiff.mp hy).2
                have hmem : syrOdd z (k + 1) ∈ C := by
                  have h1 : syrOdd z (k + 1) = syrOdd y₀ (k + 1 - t₀) := by
                    dsimp only [y₀]; rw [← syrOdd_add_34a, Nat.add_sub_cancel' (by omega)]
                  rw [h1, syrOdd_mod_minPeriod hy₀_per]
                  exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (Nat.mod_lt _ hL_pos), rfl⟩
                simp [show syrOdd z (k + 1) ≠ y from fun h => hnotC (h ▸ hmem)]
            _ ≤ (1 / (n : ℝ)) * ∑ _k ∈ Finset.range t₀, (1 : ℝ) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
                by_cases hmem : syrOdd z (k + 1) ∈ T \ C
                · rw [Finset.sum_eq_single (syrOdd z (k + 1))]
                  · simp [hzo]
                  · intro y _ hne; simp [Ne.symm hne]
                  · intro hnot; exact False.elim (hnot hmem)
                · have h0 : ∑ y ∈ T \ C, (if z % 2 = 1 ∧ syrOdd z (k + 1) = y then (1 : ℝ) else 0) = 0 :=
                    Finset.sum_eq_zero fun y hy => by simp [show syrOdd z (k + 1) ≠ y from fun h => hmem (h ▸ hy)]
                  rw [h0]; norm_num
            _ = (t₀ : ℝ) / (n : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; ring
        -- Piece 2: `∑_{y ∈ C} |cesaroPoint z n y - 1 / L| ≤ (2 * t₀ + L) / n`
        have hP2 : ∑ y ∈ C, |cesaroPoint z n y - 1 / (L : ℝ)| ≤ ((2 * t₀ + L : ℕ) : ℝ) / (n : ℝ) := by
          have hcnt : ∀ r : ℕ, r < L →
              let cnt : ℕ := ((Finset.Ico t₀ n).filter (fun k => syrOdd z (k + 1) = syrOdd y₀ r)).card
              (n - t₀) / L ≤ cnt ∧ cnt ≤ (n - t₀) / L + 1 := by
            intro r hr
            dsimp only
            set q := (n - t₀) / L
            let r' := (r + L - 1) % L
            have hr'_lt : r' < L := Nat.mod_lt _ hL_pos
            have hr'_mod : (r' + 1) % L = r := by
              dsimp only [r']
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have h1 : r + L - 1 + 1 = r + L := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
            have hhit_iff : ∀ k : ℕ, t₀ ≤ k → (syrOdd z (k + 1) = syrOdd y₀ r ↔ (k - t₀) % L = r') := by
              intro k hk
              have h1 : syrOdd z (k + 1) = syrOdd y₀ ((k + 1 - t₀) % L) := by
                have h2 : syrOdd z (k + 1) = syrOdd y₀ (k + 1 - t₀) := by
                  dsimp only [y₀]; rw [← syrOdd_add_34a, Nat.add_sub_cancel' (by omega)]
                rw [h2, syrOdd_mod_minPeriod hy₀_per]
              rw [h1]
              constructor
              · intro heq
                have hm := syrOdd_injOn_minPeriod hy₀_per _ _ (Nat.mod_lt _ hL_pos) hr heq
                have hstep : (k - t₀ + 1) % L = r := by rwa [show k + 1 - t₀ = k - t₀ + 1 by omega] at hm
                have h2 : ((k - t₀) % L + 1) % L = r := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hstep
                have hlt1 := Nat.mod_lt (k - t₀) hL_pos
                dsimp only [r']
                by_cases h0 : r = 0
                · subst h0
                  have : (k - t₀) % L + 1 = L := by
                    have hlt2 : (k - t₀) % L + 1 ≤ L := by omega
                    rcases lt_or_eq_of_le hlt2 with hlt3 | heq3
                    · rw [Nat.mod_eq_of_lt hlt3] at h2; omega
                    · exact heq3
                  have h3 : (0 + L - 1) % L = L - 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
                  omega
                · have hlt2 : (k - t₀) % L + 1 < L := by
                    by_contra hge
                    have : (k - t₀) % L + 1 = L := by omega
                    rw [this, Nat.mod_self] at h2; omega
                  rw [Nat.mod_eq_of_lt hlt2] at h2
                  have h3 : (r + L - 1) % L = r - 1 := by
                    rw [show r + L - 1 = (r - 1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  omega
              · intro hmod
                have h2 : (k + 1 - t₀) % L = r := by
                  rw [show k + 1 - t₀ = (k - t₀) + 1 by omega, Nat.add_mod, hmod]
                  have h := hr'_mod
                  rw [Nat.add_mod, Nat.mod_eq_of_lt hr'_lt] at h
                  exact h
                rw [h2]
            constructor
            · let emb : ℕ → ℕ := fun b => t₀ + b * L + r'
              have himg : (Finset.range q).image emb ⊆ (Finset.Ico t₀ n).filter (fun k => syrOdd z (k + 1) = syrOdd y₀ r) := by
                intro k hk
                rcases Finset.mem_image.mp hk with ⟨b, hb, rfl⟩
                rw [Finset.mem_range] at hb
                refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp only [emb]; omega, ?_⟩, ?_⟩
                · have hqL : q * L ≤ n - t₀ := Nat.div_mul_le_self (n - t₀) L
                  have hbq : (b + 1) * L ≤ q * L := Nat.mul_le_mul_right L hb
                  have hbl : b * L + r' < (b + 1) * L := by rw [add_mul, one_mul]; omega
                  dsimp only [emb]; omega
                · rw [hhit_iff _ (by dsimp only [emb]; omega)]
                  dsimp only [emb]
                  rw [show t₀ + b * L + r' - t₀ = r' + b * L by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr'_lt]
              have hinj_emb : Set.InjOn emb (Finset.range q) := fun b₁ _ b₂ _ h => by
                dsimp only [emb] at h; nlinarith
              calc q = (Finset.range q).card := (Finset.card_range q).symm
                _ = ((Finset.range q).image emb).card := (Finset.card_image_of_injOn hinj_emb).symm
                _ ≤ _ := Finset.card_le_card himg
            · let emb : ℕ → ℕ := fun b => t₀ + b * L + r'
              have hsub : (Finset.Ico t₀ n).filter (fun k => syrOdd z (k + 1) = syrOdd y₀ r) ⊆
                  (Finset.range (q + 1)).image emb := by
                intro k hk
                rcases Finset.mem_filter.mp hk with ⟨hIco, hhit⟩
                rcases Finset.mem_Ico.mp hIco with ⟨hkt, hkn⟩
                have hmod := (hhit_iff k hkt).mp hhit
                refine Finset.mem_image.mpr ⟨(k - t₀) / L, Finset.mem_range.mpr ?_, ?_⟩
                · have hle : (k - t₀) / L ≤ (n - t₀) / L := Nat.div_le_div_right (by omega)
                  omega
                · dsimp only [emb]
                  have hdm := Nat.div_add_mod (k - t₀) L
                  rw [hmod, mul_comm L] at hdm
                  omega
              exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
          have hsplit_y : ∀ y ∈ C,
              |cesaroPoint z n y - 1 / (L : ℝ)| ≤
                (1 / (n : ℝ)) * (∑ k ∈ Finset.range t₀, if z % 2 = 1 ∧ syrOdd z (k + 1) = y then (1 : ℝ) else 0) +
                |(1 / (n : ℝ)) * (((Finset.Ico t₀ n).filter (fun k => syrOdd z (k + 1) = y)).card : ℝ) - 1 / (L : ℝ)| := by
            intro y _
            unfold cesaroPoint
            simp only [show n ≠ 0 by omega, ↓reduceIte]
            rw [← Finset.sum_range_add_sum_Ico _ (by omega : t₀ ≤ n), mul_add]
            have hcard_eq : ∑ k ∈ Finset.Ico t₀ n, (if z % 2 = 1 ∧ syrOdd z (k + 1) = y then (1 : ℝ) else 0) =
                (((Finset.Ico t₀ n).filter (fun k => syrOdd z (k + 1) = y)).card : ℝ) := by
              simp only [hzo, true_and, Finset.sum_boole]
            rw [hcard_eq, add_sub_assoc]
            refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
            rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))]
          refine (Finset.sum_le_sum hsplit_y).trans ?_
          rw [Finset.sum_add_distrib]
          have hfirst : ∑ y ∈ C, (1 / (n : ℝ)) *
              (∑ k ∈ Finset.range t₀, if z % 2 = 1 ∧ syrOdd z (k + 1) = y then (1 : ℝ) else 0) ≤
              (t₀ : ℝ) / (n : ℝ) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            calc (1 / (n : ℝ)) * ∑ k ∈ Finset.range t₀, ∑ y ∈ C,
                    (if z % 2 = 1 ∧ syrOdd z (k + 1) = y then (1 : ℝ) else 0)
                ≤ (1 / (n : ℝ)) * ∑ _k ∈ Finset.range t₀, (1 : ℝ) := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
                  by_cases hm : syrOdd z (k + 1) ∈ C
                  · rw [Finset.sum_eq_single (syrOdd z (k + 1))]
                    · simp [hzo]
                    · intro y _ hne; simp [Ne.symm hne]
                    · intro hnot; exact False.elim (hnot hm)
                  · have h0 : ∑ y ∈ C, (if z % 2 = 1 ∧ syrOdd z (k + 1) = y then (1 : ℝ) else 0) = 0 :=
                      Finset.sum_eq_zero fun y hy => by simp [show syrOdd z (k + 1) ≠ y from fun h => hm (h ▸ hy)]
                    rw [h0]; norm_num
              _ = (t₀ : ℝ) / (n : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; ring
          have hsecond : ∑ y ∈ C, |(1 / (n : ℝ)) * (((Finset.Ico t₀ n).filter (fun k => syrOdd z (k + 1) = y)).card : ℝ) -
              1 / (L : ℝ)| ≤ ((t₀ + L : ℕ) : ℝ) / (n : ℝ) := by
            have hterm : ∀ y ∈ C,
                |(1 / (n : ℝ)) * (((Finset.Ico t₀ n).filter (fun k => syrOdd z (k + 1) = y)).card : ℝ) - 1 / (L : ℝ)| ≤
                ((t₀ : ℝ) / (L : ℝ) + 1) / (n : ℝ) := by
              intro y hy
              rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
              have hc := hcnt r (Finset.mem_range.mp hr)
              set cnt := ((Finset.Ico t₀ n).filter (fun k => syrOdd z (k + 1) = syrOdd y₀ r)).card
              have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
              have hdiv_hi : (((n - t₀) / L : ℕ) : ℝ) * (L : ℝ) ≤ ((n - t₀ : ℕ) : ℝ) := by
                exact_mod_cast Nat.div_mul_le_self (n - t₀) L
              have hdiv_lo : ((n - t₀ : ℕ) : ℝ) < ((((n - t₀) / L : ℕ) : ℝ) + 1) * (L : ℝ) := by
                have h1 : n - t₀ < ((n - t₀) / L + 1) * L := by
                  have hmod := Nat.mod_lt (n - t₀) hL_pos
                  have hdm := Nat.div_add_mod (n - t₀) L
                  nlinarith
                exact_mod_cast h1
              have hnt : ((n - t₀ : ℕ) : ℝ) = (n : ℝ) - (t₀ : ℝ) := Nat.cast_sub (by omega)
              have hc1 : (((n - t₀) / L : ℕ) : ℝ) ≤ (cnt : ℝ) := by exact_mod_cast hc.1
              have hc2 : (cnt : ℝ) ≤ (((n - t₀) / L : ℕ) : ℝ) + 1 := by exact_mod_cast hc.2
              have habs : |(cnt : ℝ) - (n : ℝ) / (L : ℝ)| ≤ (t₀ : ℝ) / (L : ℝ) + 1 := by
                rw [abs_le]
                constructor
                · have : ((n : ℝ) - (t₀ : ℝ)) / (L : ℝ) - 1 < (((n - t₀) / L : ℕ) : ℝ) := by
                    rw [sub_lt_iff_lt_add, div_lt_iff₀ hL_posR]; linarith
                  have hrew : ((n : ℝ) - (t₀ : ℝ)) / (L : ℝ) = (n : ℝ) / (L : ℝ) - (t₀ : ℝ) / (L : ℝ) := sub_div _ _ _
                  linarith
                · have : (((n - t₀) / L : ℕ) : ℝ) ≤ ((n : ℝ) - (t₀ : ℝ)) / (L : ℝ) := by
                    rw [le_div_iff₀ hL_posR]; linarith
                  have hrew : ((n : ℝ) - (t₀ : ℝ)) / (L : ℝ) = (n : ℝ) / (L : ℝ) - (t₀ : ℝ) / (L : ℝ) := sub_div _ _ _
                  have ht0_nn : (0 : ℝ) ≤ (t₀ : ℝ) / (L : ℝ) := by positivity
                  linarith
              have hfac : (1 / (n : ℝ)) * (cnt : ℝ) - 1 / (L : ℝ) =
                  ((cnt : ℝ) - (n : ℝ) / (L : ℝ)) / (n : ℝ) := by
                field_simp [hn_pos.ne', hL_posR.ne']
              rw [hfac, abs_div, abs_of_pos hn_pos]
              exact div_le_div_of_nonneg_right habs hn_pos.le
            calc ∑ y ∈ C, |(1 / (n : ℝ)) * (((Finset.Ico t₀ n).filter (fun k => syrOdd z (k + 1) = y)).card : ℝ) - 1 / (L : ℝ)|
                ≤ ∑ _y ∈ C, (((t₀ : ℝ) / (L : ℝ) + 1) / (n : ℝ)) := Finset.sum_le_sum hterm
              _ = (L : ℝ) * (((t₀ : ℝ) / (L : ℝ) + 1) / (n : ℝ)) := by rw [Finset.sum_const, hC_card, nsmul_eq_mul]
              _ = ((t₀ + L : ℕ) : ℝ) / (n : ℝ) := by
                  have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast hL_pos.ne'
                  push_cast; field_simp [hL_ne, hn_pos.ne']
          have hadd : (t₀ : ℝ) / (n : ℝ) + ((t₀ + L : ℕ) : ℝ) / (n : ℝ) = ((2 * t₀ + L : ℕ) : ℝ) / (n : ℝ) := by
            push_cast; ring
          linarith
        have htot : ((2 * t₀ + L : ℕ) : ℝ) / (n : ℝ) + (t₀ : ℝ) / (n : ℝ) = ((3 * t₀ + L : ℕ) : ℝ) / (n : ℝ) := by
          push_cast; ring
        linarith
      have hdiv_tend : Tendsto (fun n : ℕ => ((3 * t₀ + L : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ((3 * t₀ + L : ℕ) : ℝ)
      exact squeeze_zero' (Eventually.of_forall fun _ => l2Norm_nonneg _)
        (eventually_ge_atTop (t₀ + 1) |>.mono hbound) hdiv_tend
  · -- Even `z`: both `cesaroPoint z n` and `cycleProjPoint z` are identically `0`!
    have h0 : ∀ y : ℕ, cycleProjPoint z y = 0 := fun y => by
      unfold cycleProjPoint inCycleBasin; simp [hzo]
    have hc0 : ∀ n y : ℕ, cesaroPoint z n y = 0 := fun n y => by
      unfold cesaroPoint; split_ifs <;> simp [hzo]
    refine ⟨by simp [h0], by simp [h0], ?_⟩
    have hfn : (fun n : ℕ => l2Norm (fun y => cesaroPoint z n y - cycleProjPoint z y)) = fun _ => 0 := by
      funext n; unfold l2Norm l2NormSq; simp [h0, hc0]
    rw [hfn]; exact tendsto_const_nhds

/-- **Theorem 3A (`cycle_projection_strong_l2_convergence`):**
Strong `ℓ²` convergence `W_n → Π(Λ)` (`cycleWeight n → cycleProjLim` in `ℓ²(ℕ)`). -/
theorem cycle_projection_strong_l2_convergence :
    Summable (fun y : ℕ => (cycleProjLim y) ^ 2) ∧
    (∀ n : ℕ, Summable (fun y : ℕ => (cycleWeight n y) ^ 2)) ∧
    Tendsto (fun n : ℕ => l2Norm (fun y => cycleWeight n y - cycleProjLim y)) atTop (nhds 0) := by
  have hΛ_l1 := lambdaStep_l1_converges.1
  have hΛ_tend := lambdaStep_l1_converges.2
  have hΛ_sum : Summable lambdaLim :=
    hΛ_l1.congr fun x => abs_of_nonneg (lambdaLim_nonneg x)
  -- Express `cycleProjLim y = ∑' z, lambdaLim z * cycleProjPoint z y` and prove `ℓ¹` (hence `ℓ²`) summability
  have hproj_eq : ∀ y : ℕ, cycleProjLim y = ∑' z : ℕ, lambdaLim z * cycleProjPoint z y := by
    intro y
    unfold cycleProjLim cycleProjPoint
    by_cases hy : isPeriodicOdd y
    · simp only [hy, ↓reduceIte, div_eq_mul_inv, ← tsum_mul_right]
      exact tsum_congr fun z => by split_ifs <;> ring
    · simp only [hy, ↓reduceIte]
      have h0 : (fun z : ℕ => lambdaLim z * if inCycleBasin z y then 1 / (minPeriod y : ℝ) else 0) = fun _ => 0 := by
        funext z; have : ¬ inCycleBasin z y := fun h => hy h.2.1; simp [this]
      rw [h0, tsum_zero]
  have hproj_z_sum : ∀ y : ℕ, Summable (fun z : ℕ => lambdaLim z * cycleProjPoint z y) := fun y => by
    refine hΛ_sum.of_nonneg_of_le (fun z => mul_nonneg (lambdaLim_nonneg z) (cycleProjPoint_nonneg z y)) fun z => ?_
    have hle1 : cycleProjPoint z y ≤ 1 := by
      unfold cycleProjPoint
      split_ifs with hb
      · have hpos : (1 : ℝ) ≤ (minPeriod y : ℝ) := by exact_mod_cast (minPeriod_spec hb.2.1).1
        exact div_le_one_of_le₀ hpos (by positivity)
      · norm_num
    exact mul_le_of_le_one_right (lambdaLim_nonneg z) hle1
  have hproj_l1 : Summable (fun y : ℕ => |cycleProjLim y|) := by
    refine summable_of_sum_range_le (fun _ => abs_nonneg _) (c := ∑' z : ℕ, lambdaLim z) fun N => ?_
    have hnn : ∀ y, 0 ≤ cycleProjLim y := fun y => by
      rw [hproj_eq y]; exact tsum_nonneg fun z => mul_nonneg (lambdaLim_nonneg z) (cycleProjPoint_nonneg z y)
    rw [Finset.sum_congr rfl fun y _ => abs_of_nonneg (hnn y)]
    simp_rw [hproj_eq]
    rw [← Summable.tsum_finsetSum fun y _ => hproj_z_sum y]
    refine (summable_sum fun y _ => hproj_z_sum y).tsum_le_tsum (fun z => ?_) hΛ_sum
    rw [← Finset.mul_sum]
    have hpt := cesaroPoint_tendsto_cycleProjPoint_l2 z
    have hle1 : ∑ y ∈ Finset.range N, cycleProjPoint z y ≤ 1 := by
      have h1 : ∑ y ∈ Finset.range N, cycleProjPoint z y = ∑ y ∈ Finset.range N, |cycleProjPoint z y| :=
        Finset.sum_congr rfl fun y _ => (abs_of_nonneg (cycleProjPoint_nonneg z y)).symm
      rw [h1]
      exact (hpt.1.sum_le_tsum (Finset.range N) (fun _ _ => abs_nonneg _)).trans hpt.2.1
    exact mul_le_of_le_one_right (lambdaLim_nonneg z) hle1
  have hproj_l2 : Summable (fun y : ℕ => (cycleProjLim y) ^ 2) := (l2Norm_le_l1_of_summable hproj_l1).1
  -- `cycleWeight n` is in `ℓ²` for every `n` via Equation (28)
  have hW_l2 : ∀ n : ℕ, Summable (fun y : ℕ => (cycleWeight n y) ^ 2) := by
    intro n
    by_cases hn : n = 0
    · simp [cycleWeight, hn]
    · have hR_l2 := syrRecip_div_n_l2_tendsto_zero.1 n
      have hQ_l2 : Summable (fun y : ℕ => (∑ j ∈ Finset.range n, undiscPushIter (n - j) (lambdaStep j) y) ^ 2) :=
        (l2Norm_finset_sum_le (Finset.range n) (fun j => undiscPushIter (n - j) (lambdaStep j))
          fun j _ => (l2Norm_le_l1_of_summable (undiscPushIter_l1_le (lambdaStep_l1_summable j) (n - j)).1).1).1
      have htot := summable_sq_add hR_l2 hQ_l2
      have hrew : (fun y : ℕ => (cycleWeight n y) ^ 2) =
          fun y => (1 / (n : ℝ)) ^ 2 * (syrRecip n y + ∑ j ∈ Finset.range n, undiscPushIter (n - j) (lambdaStep j) y) ^ 2 := by
        funext y; unfold cycleWeight; simp only [hn, ↓reduceIte, undiscPushIter_syrRecip_zero_eq]; ring
      rw [hrew]
      exact htot.mul_left _
  refine ⟨hproj_l2, hW_l2, ?_⟩
  -- Strong `ℓ²` convergence `l2Norm (cycleWeight n - cycleProjLim) → 0`
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Tail of `lambdaLim`: pick `K` so `∑' j, |lambdaLim (j + K)| < ε / 8`
  have hΛ_tail_tend : Tendsto (fun K : ℕ => ∑' j : ℕ, lambdaLim (j + K)) atTop (nhds 0) := by
    have h1 := hΛ_sum.hasSum.tendsto_sum_nat
    have hrew : ∀ K : ℕ, ∑' j : ℕ, lambdaLim (j + K) = (∑' z : ℕ, lambdaLim z) - ∑ z ∈ Finset.range K, lambdaLim z := by
      intro K; linarith [hΛ_sum.sum_add_tsum_nat_add K]
    simp_rw [hrew]
    simpa using (tendsto_const_nhds (x := ∑' z : ℕ, lambdaLim z)).sub h1
  obtain ⟨K, hK⟩ := (tendsto_order.mp hΛ_tail_tend).2 (ε / 8) (by linarith) |>.exists
  -- Term A: `(1/n) * l2Norm (syrRecip n) < ε / 4` eventually
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp syrRecip_div_n_l2_tendsto_zero.2).2 (ε / 4) (by linarith))
  -- Term B: `(1/n) * ∑_{j < n} ‖Λ_j - Λ‖₁ < ε / 4` eventually
  have hB_tend := cesaro_tendsto_zero_of_tendsto_zero (fun j => tsum_nonneg fun _ => abs_nonneg _) hΛ_tend
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_order.mp hB_tend).2 (ε / 4) (by linarith))
  -- Term C (finite head `z < K`): `∑_{z < K} lambdaLim z * l2Norm (cesaroPoint z n - cycleProjPoint z) < ε / 4` eventually
  have hHead_tend : Tendsto (fun n : ℕ => ∑ z ∈ Finset.range K, lambdaLim z *
      l2Norm (fun y => cesaroPoint z n y - cycleProjPoint z y)) atTop (nhds 0) := by
    have h0 : ∑ _z ∈ Finset.range K, (0 : ℝ) = 0 := Finset.sum_const_zero
    rw [← h0]
    refine tendsto_finset_sum_34a (Finset.range K) _ _ fun z _ => ?_
    simpa using (cesaroPoint_tendsto_cycleProjPoint_l2 z).2.2.const_mul (lambdaLim z)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp ((tendsto_order.mp hHead_tend).2 (ε / 4) (by linarith))
  refine ⟨max (max 1 N₁) (max N₂ N₃), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hnN1 : N₁ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hnN2 : N₂ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnN3 : N₃ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (l2Norm_nonneg _)]
  -- Decompose `cycleWeight n - cycleProjLim = fA + fB + fH + fT_ces - fT_proj`
  let fA : ℕ → ℝ := fun y => (1 / (n : ℝ)) * syrRecip n y
  let fB : ℕ → ℝ := fun y => (1 / (n : ℝ)) * ∑ j ∈ Finset.range n,
    undiscPushIter (n - j) (fun z => lambdaStep j z - lambdaLim z) y
  let fH : ℕ → ℝ := fun y => ∑ z ∈ Finset.range K, lambdaLim z * (cesaroPoint z n y - cycleProjPoint z y)
  let fTc : ℕ → ℝ := fun y => ∑' j : ℕ, lambdaLim (j + K) * cesaroPoint (j + K) n y
  let fTp : ℕ → ℝ := fun y => ∑' j : ℕ, lambdaLim (j + K) * cycleProjPoint (j + K) y
  -- Pointwise identity `(1/n) ∑_{j < n} Q^{n-j} Λ = ∑' z, Λ(z) * cesaroPoint z n`
  have hces_Lam : ∀ y : ℕ, (1 / (n : ℝ)) * ∑ j ∈ Finset.range n, undiscPushIter (n - j) lambdaLim y =
      ∑' z : ℕ, lambdaLim z * cesaroPoint z n y := by
    intro y
    have hreidx : ∑ j ∈ Finset.range n, undiscPushIter (n - j) lambdaLim y =
        ∑ k ∈ Finset.range n, undiscPushIter (k + 1) lambdaLim y := by
      refine Finset.sum_nbij (fun j => n - 1 - j)
        (fun j hj => Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h => by simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂; dsimp only at h; omega)
        (fun k hk => by
          simp only [Finset.mem_coe, Finset.mem_range] at hk
          exact ⟨n - 1 - k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩)
        (fun j hj => by rw [Finset.mem_range] at hj; rw [show n - 1 - j + 1 = n - j by omega])
    rw [hreidx]
    simp_rw [undiscPushIter_eq_tsum_of_l1 hΛ_l1 lambdaLim_even]
    have hsum_k : ∀ k ∈ Finset.range n, Summable (fun z : ℕ => if z % 2 = 1 ∧ syrOdd z (k + 1) = y then lambdaLim z else 0) :=
      fun k _ => hΛ_sum.of_nonneg_of_le (fun z => by split_ifs <;> [exact lambdaLim_nonneg z; exact le_rfl])
        (fun z => by split_ifs <;> [exact le_rfl; exact lambdaLim_nonneg z])
    rw [← Summable.tsum_finsetSum hsum_k, ← tsum_mul_left]
    refine tsum_congr fun z => ?_
    unfold cesaroPoint
    simp only [show n ≠ 0 by omega, ↓reduceIte]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  have hces_z_sum : ∀ y : ℕ, Summable (fun z : ℕ => lambdaLim z * cesaroPoint z n y) := fun y => by
    refine hΛ_sum.of_nonneg_of_le (fun z => mul_nonneg (lambdaLim_nonneg z) (by
      unfold cesaroPoint; split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))) fun z => ?_
    have hle1 : cesaroPoint z n y ≤ 1 := by
      unfold cesaroPoint; simp only [show n ≠ 0 by omega, ↓reduceIte]
      calc (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, (if z % 2 = 1 ∧ syrOdd z (k + 1) = y then (1 : ℝ) else 0)
          ≤ (1 / (n : ℝ)) * ∑ _k ∈ Finset.range n, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num) (by positivity)
        _ = 1 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; field_simp [hn_pos.ne']
    exact mul_le_of_le_one_right (lambdaLim_nonneg z) hle1
  have hdecomp_W : (fun y => cycleWeight n y - cycleProjLim y) =
      fun y => (fA y + fB y) + (fH y + (fTc y + (-fTp y))) := by
    funext y
    unfold cycleWeight
    simp only [show n ≠ 0 by omega, ↓reduceIte, undiscPushIter_syrRecip_zero_eq, mul_add]
    have hdiff_Q : ∑ j ∈ Finset.range n, undiscPushIter (n - j) (lambdaStep j) y =
        (∑ j ∈ Finset.range n, undiscPushIter (n - j) (fun z => lambdaStep j z - lambdaLim z) y) +
        ∑ j ∈ Finset.range n, undiscPushIter (n - j) lambdaLim y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [undiscPushIter_sub_of_l1 (lambdaStep_l1_summable j) hΛ_l1]; ring
    rw [hdiff_Q, mul_add, hces_Lam y, hproj_eq y]
    have hsp_c := (hces_z_sum y).sum_add_tsum_nat_add K
    have hsp_p := (hproj_z_sum y).sum_add_tsum_nat_add K
    dsimp only [fA, fB, fH, fTc, fTp]
    rw [← hsp_c, ← hsp_p]
    have hsub_fin : (∑ z ∈ Finset.range K, lambdaLim z * cesaroPoint z n y) -
        (∑ z ∈ Finset.range K, lambdaLim z * cycleProjPoint z y) =
        ∑ z ∈ Finset.range K, lambdaLim z * (cesaroPoint z n y - cycleProjPoint z y) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    linarith
  -- `ℓ²` summability and norm bounds for all 5 pieces
  have hsum_fA : Summable (fun y => (fA y) ^ 2) := by
    have : (fun y => (fA y) ^ 2) = fun y => (1 / (n : ℝ)) ^ 2 * (syrRecip n y) ^ 2 := by funext y; dsimp only [fA]; ring
    rw [this]; exact (syrRecip_div_n_l2_tendsto_zero.1 n).mul_left _
  have hBA : l2Norm fA < ε / 4 := by
    have : l2Norm fA = (1 / (n : ℝ)) * l2Norm (syrRecip n) := by
      dsimp only [fA]; rw [l2Norm_const_mul, abs_of_pos (by positivity)]
    rw [this]; exact hN₁ n hnN1
  have hB_l1_j : ∀ j : ℕ, Summable (fun z => |lambdaStep j z - lambdaLim z|) := fun j =>
    ((lambdaStep_l1_summable j).add hΛ_l1).of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => abs_sub _ _)
  have hB_fin := l2Norm_finset_sum_le (Finset.range n)
    (fun j => undiscPushIter (n - j) (fun z => lambdaStep j z - lambdaLim z))
    (fun j _ => (l2Norm_le_l1_of_summable (undiscPushIter_l1_le (hB_l1_j j) (n - j)).1).1)
  have hsum_fB : Summable (fun y => (fB y) ^ 2) := by
    have : (fun y => (fB y) ^ 2) = fun y => (1 / (n : ℝ)) ^ 2 *
        (∑ j ∈ Finset.range n, undiscPushIter (n - j) (fun z => lambdaStep j z - lambdaLim z) y) ^ 2 := by
      funext y; dsimp only [fB]; ring
    rw [this]; exact hB_fin.1.mul_left _
  have hBB : l2Norm fB < ε / 4 := by
    have h1 : l2Norm fB = (1 / (n : ℝ)) * l2Norm (fun y => ∑ j ∈ Finset.range n,
        undiscPushIter (n - j) (fun z => lambdaStep j z - lambdaLim z) y) := by
      dsimp only [fB]; rw [l2Norm_const_mul, abs_of_pos (by positivity)]
    rw [h1]
    have h2 : (1 / (n : ℝ)) * l2Norm (fun y => ∑ j ∈ Finset.range n,
        undiscPushIter (n - j) (fun z => lambdaStep j z - lambdaLim z) y) ≤
        (1 / (n : ℝ)) * ∑ j ∈ Finset.range n, ∑' z : ℕ, |lambdaStep j z - lambdaLim z| := by
      refine mul_le_mul_of_nonneg_left (hB_fin.2.trans (Finset.sum_le_sum fun j _ => ?_)) (by positivity)
      exact (l2Norm_le_l1_of_summable (undiscPushIter_l1_le (hB_l1_j j) (n - j)).1).2.trans
        (undiscPushIter_l1_le (hB_l1_j j) (n - j)).2
    exact lt_of_le_of_lt h2 (hN₂ n hnN2)
  have hces_pt_sq : ∀ z : ℕ, Summable (fun y => (cesaroPoint z n y - cycleProjPoint z y) ^ 2) := fun z => by
    have h1 : Summable (fun y => (cesaroPoint z n y) ^ 2) := by
      refine summable_of_ne_finset_zero (s := (Finset.range n).image (fun k => syrOdd z (k + 1))) fun y hy => ?_
      unfold cesaroPoint; simp only [show n ≠ 0 by omega, ↓reduceIte]
      have h0 : ∑ k ∈ Finset.range n, (if z % 2 = 1 ∧ syrOdd z (k + 1) = y then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => by simp [show syrOdd z (k + 1) ≠ y from fun h => hy (Finset.mem_image.mpr ⟨k, hk, h⟩)]
      rw [h0, mul_zero, zero_pow (by decide)]
    have h2 := (l2Norm_le_l1_of_summable (cesaroPoint_tendsto_cycleProjPoint_l2 z).1).1
    exact summable_sq_sub h1 h2
  have hH_fin := l2Norm_finset_sum_le (Finset.range K)
    (fun z y => lambdaLim z * (cesaroPoint z n y - cycleProjPoint z y))
    (fun z _ => by
      have : (fun y => (lambdaLim z * (cesaroPoint z n y - cycleProjPoint z y)) ^ 2) =
          fun y => (lambdaLim z) ^ 2 * (cesaroPoint z n y - cycleProjPoint z y) ^ 2 := by funext y; ring
      rw [this]; exact (hces_pt_sq z).mul_left _)
  have hsum_fH : Summable (fun y => (fH y) ^ 2) := hH_fin.1
  have hBH : l2Norm fH < ε / 4 := by
    have hrew : ∑ z ∈ Finset.range K, l2Norm (fun y => lambdaLim z * (cesaroPoint z n y - cycleProjPoint z y)) =
        ∑ z ∈ Finset.range K, lambdaLim z * l2Norm (fun y => cesaroPoint z n y - cycleProjPoint z y) :=
      Finset.sum_congr rfl fun z _ => by rw [l2Norm_const_mul, abs_of_nonneg (lambdaLim_nonneg z)]
    exact lt_of_le_of_lt (by rw [← hrew]; exact hH_fin.2) (hN₃ n hnN3)
  have hTc_l1 : Summable (fun y => |fTc y|) ∧ (∑' y : ℕ, |fTc y|) ≤ ∑' j : ℕ, lambdaLim (j + K) := by
    have hpart : ∀ N : ℕ, ∑ y ∈ Finset.range N, |fTc y| ≤ ∑' j : ℕ, lambdaLim (j + K) := by
      intro N
      have hnn : ∀ y, 0 ≤ fTc y := fun y => tsum_nonneg fun j => mul_nonneg (lambdaLim_nonneg _) (by
        unfold cesaroPoint; split_ifs
        · exact le_rfl
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
      rw [Finset.sum_congr rfl fun y _ => abs_of_nonneg (hnn y)]
      dsimp only [fTc]
      have hsj : ∀ y ∈ Finset.range N, Summable (fun j : ℕ => lambdaLim (j + K) * cesaroPoint (j + K) n y) :=
        fun y _ => (summable_nat_add_iff K).mpr (hces_z_sum y)
      rw [← Summable.tsum_finsetSum hsj]
      refine (summable_sum hsj).tsum_le_tsum (fun j => ?_) ((summable_nat_add_iff K).mpr hΛ_sum)
      rw [← Finset.mul_sum]
      have hle1 : ∑ y ∈ Finset.range N, cesaroPoint (j + K) n y ≤ 1 := by
        unfold cesaroPoint; simp only [show n ≠ 0 by omega, ↓reduceIte]
        rw [← Finset.mul_sum, Finset.sum_comm]
        calc (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, ∑ y ∈ Finset.range N,
                (if (j + K) % 2 = 1 ∧ syrOdd (j + K) (k + 1) = y then (1 : ℝ) else 0)
            ≤ (1 / (n : ℝ)) * ∑ _k ∈ Finset.range n, (1 : ℝ) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
              by_cases hm : syrOdd (j + K) (k + 1) < N
              · rw [Finset.sum_eq_single (syrOdd (j + K) (k + 1))]
                · split_ifs <;> norm_num
                · intro y _ hne; simp [Ne.symm hne]
                · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hm))
              · have h0 : ∑ y ∈ Finset.range N,
                    (if (j + K) % 2 = 1 ∧ syrOdd (j + K) (k + 1) = y then (1 : ℝ) else 0) = 0 :=
                  Finset.sum_eq_zero fun y hy => by rw [Finset.mem_range] at hy; simp [show syrOdd (j + K) (k + 1) ≠ y by omega]
                rw [h0]; norm_num
          _ = 1 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; field_simp [hn_pos.ne']
      exact mul_le_of_le_one_right (lambdaLim_nonneg _) hle1
    have hsum := summable_of_sum_range_le (fun _ => abs_nonneg _) hpart
    exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩
  have hTp_l1 : Summable (fun y => |fTp y|) ∧ (∑' y : ℕ, |fTp y|) ≤ ∑' j : ℕ, lambdaLim (j + K) := by
    have hpart : ∀ N : ℕ, ∑ y ∈ Finset.range N, |fTp y| ≤ ∑' j : ℕ, lambdaLim (j + K) := by
      intro N
      have hnn : ∀ y, 0 ≤ fTp y := fun y => tsum_nonneg fun j => mul_nonneg (lambdaLim_nonneg _) (cycleProjPoint_nonneg _ _)
      rw [Finset.sum_congr rfl fun y _ => abs_of_nonneg (hnn y)]
      dsimp only [fTp]
      have hsj : ∀ y ∈ Finset.range N, Summable (fun j : ℕ => lambdaLim (j + K) * cycleProjPoint (j + K) y) :=
        fun y _ => (summable_nat_add_iff K).mpr (hproj_z_sum y)
      rw [← Summable.tsum_finsetSum hsj]
      refine (summable_sum hsj).tsum_le_tsum (fun j => ?_) ((summable_nat_add_iff K).mpr hΛ_sum)
      rw [← Finset.mul_sum]
      have hpt := cesaroPoint_tendsto_cycleProjPoint_l2 (j + K)
      have hle1 : ∑ y ∈ Finset.range N, cycleProjPoint (j + K) y ≤ 1 := by
        have h1 : ∑ y ∈ Finset.range N, cycleProjPoint (j + K) y = ∑ y ∈ Finset.range N, |cycleProjPoint (j + K) y| :=
          Finset.sum_congr rfl fun y _ => (abs_of_nonneg (cycleProjPoint_nonneg _ _)).symm
        rw [h1]
        exact (hpt.1.sum_le_tsum (Finset.range N) (fun _ _ => abs_nonneg _)).trans hpt.2.1
      exact mul_le_of_le_one_right (lambdaLim_nonneg _) hle1
    have hsum := summable_of_sum_range_le (fun _ => abs_nonneg _) hpart
    exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩
  have hsum_fTc := (l2Norm_le_l1_of_summable hTc_l1.1).1
  have hsum_fTp : Summable (fun y => (-fTp y) ^ 2) := by
    simpa only [neg_sq] using (l2Norm_le_l1_of_summable hTp_l1.1).1
  have hBTc : l2Norm fTc < ε / 8 := lt_of_le_of_lt ((l2Norm_le_l1_of_summable hTc_l1.1).2.trans hTc_l1.2) hK
  have hBTp : l2Norm (fun y => -fTp y) < ε / 8 := by
    have hneg : l2Norm (fun y => -fTp y) = l2Norm fTp := by
      unfold l2Norm l2NormSq; congr 1; exact tsum_congr fun y => neg_sq _
    rw [hneg]
    exact lt_of_le_of_lt ((l2Norm_le_l1_of_summable hTp_l1.1).2.trans hTp_l1.2) hK
  rw [hdecomp_W]
  have h1 := l2Norm_add_le (summable_sq_add hsum_fA hsum_fB)
    (summable_sq_add hsum_fH (summable_sq_add hsum_fTc hsum_fTp))
  have h2 := l2Norm_add_le hsum_fA hsum_fB
  have h3 := l2Norm_add_le hsum_fH (summable_sq_add hsum_fTc hsum_fTp)
  have h4 := l2Norm_add_le hsum_fTc hsum_fTp
  linarith

/-! ### 4.5 Strict Positivity of `cycleProjLim` on Every Odd Cycle, Frozen `Collatz.iter` Bridge, & Full `Collatz.Conjecture` Corollary -/

/-- `cycleProjLim y > 0` iff `y` lies on an odd Syracuse cycle (`isPeriodicOdd y`), proved unconditionally
from our uniform atom floor `β > 0`. -/
theorem cycleProjLim_pos_iff_isPeriodicOdd (y : ℕ) :
    0 < cycleProjLim y ↔ isPeriodicOdd y := by
  constructor
  · intro hpos
    by_contra hnot
    unfold cycleProjLim at hpos
    simp [hnot] at hpos
  · intro hy
    unfold cycleProjLim
    simp only [hy, ↓reduceIte]
    have hP_pos : (0 : ℝ) < (minPeriod y : ℝ) := by exact_mod_cast (minPeriod_spec hy).1
    refine div_pos ?_ hP_pos
    obtain ⟨β, hβ_pos, hβ_floor⟩ := syracuse_density_pointwise_limit_exists.2.2
    have hy_ndvd : ¬ 3 ∣ y := by
      have hsp := minPeriod_spec hy
      rw [← hsp.2.1]
      exact syrOdd_not_dvd_three_of_pos_34a hsp.1
    have hΛy_pos : 0 < lambdaLim y := by
      unfold lambdaLim syrRecipLimit
      simp only [hy.1, ↓reduceIte, one_sub_rDisc_34a]
      have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
      exact mul_pos (by positivity) (div_pos (lt_of_lt_of_le hβ_pos (hβ_floor y hy.1 hy_ndvd)) hy_pos)
    have hΛ_sum : Summable (fun z : ℕ => if inCycleBasin z y then lambdaLim z else 0) :=
      (lambdaStep_l1_converges.1.congr fun x => abs_of_nonneg (lambdaLim_nonneg x)).of_nonneg_of_le
        (fun z => by split_ifs <;> [exact lambdaLim_nonneg z; exact le_rfl])
        (fun z => by split_ifs <;> [exact le_rfl; exact lambdaLim_nonneg z])
    have hy_in : inCycleBasin y y := ⟨hy.1, hy, 0, syrOdd_zero_34a y⟩
    have hle := hΛ_sum.le_tsum y (fun z _ => by split_ifs <;> [exact lambdaLim_nonneg z; exact le_rfl])
    simp only [hy_in, ↓reduceIte] at hle
    exact lt_of_lt_of_le hΛy_pos hle

/-- Exact convergence of `cycleEnergy n` to `∑'_{y odd, y > 1} (cycleProjLim y)^2`. -/
theorem cycleEnergy_tendsto_limit :
    Tendsto cycleEnergy atTop
      (nhds (∑' y : ℕ, if y % 2 = 1 ∧ 1 < y then (cycleProjLim y) ^ 2 else 0)) := by
  obtain ⟨hproj_l2, hW_l2, hconv⟩ := cycle_projection_strong_l2_convergence
  let fLim : ℕ → ℝ := fun y => if y % 2 = 1 ∧ 1 < y then cycleProjLim y else 0
  let fW : ℕ → ℕ → ℝ := fun n y => if y % 2 = 1 ∧ 1 < y then cycleWeight n y else 0
  have hfLim_sq : Summable (fun y => (fLim y) ^ 2) :=
    hproj_l2.of_nonneg_of_le (fun _ => sq_nonneg _) (fun y => by dsimp only [fLim]; split_ifs <;> simp [sq_nonneg])
  have hfW_sq : ∀ n, Summable (fun y => (fW n y) ^ 2) := fun n =>
    (hW_l2 n).of_nonneg_of_le (fun _ => sq_nonneg _) (fun y => by dsimp only [fW]; split_ifs <;> simp [sq_nonneg])
  have hnorm_tend : Tendsto (fun n : ℕ => l2Norm (fW n)) atTop (nhds (l2Norm fLim)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm (a := fun n => l2Norm (fun y => cycleWeight n y - cycleProjLim y)) (fun n => ?_) hconv
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    refine (abs_l2Norm_sub_le (hfW_sq n) hfLim_sq).trans ?_
    unfold l2Norm l2NormSq
    refine Real.sqrt_le_sqrt ?_
    have hdiff_sq := summable_sq_sub (hW_l2 n) hproj_l2
    have hfdiff_sq := summable_sq_sub (hfW_sq n) hfLim_sq
    refine hfdiff_sq.tsum_le_tsum (fun y => ?_) hdiff_sq
    dsimp only [fW, fLim]; split_ifs <;> simp [sq_nonneg]
  have hsq_tend := hnorm_tend.pow 2
  rw [l2Norm_sq] at hsq_tend
  have hrhs : l2NormSq fLim = ∑' y : ℕ, if y % 2 = 1 ∧ 1 < y then (cycleProjLim y) ^ 2 else 0 := by
    unfold l2NormSq; exact tsum_congr fun y => by dsimp only [fLim]; split_ifs <;> simp
  rw [hrhs] at hsq_tend
  refine hsq_tend.congr fun n => ?_
  rw [l2Norm_sq]
  unfold l2NormSq cycleEnergy
  exact tsum_congr fun y => by dsimp only [fW]; split_ifs <;> simp

/-- Every forward iterate of `1` under frozen `Collatz.iter` stays in `{1, 2, 4}`. -/
private theorem iter_one_mem_trivial_cycle (t : ℕ) :
    Collatz.iter t 1 = 1 ∨ Collatz.iter t 1 = 2 ∨ Collatz.iter t 1 = 4 := by
  induction t with
  | zero => left; rfl
  | succ t ih =>
    have hstep : Collatz.iter (t + 1) 1 = Collatz.step (Collatz.iter t 1) := by
      have h1 : ∀ a b m, Collatz.iter (a + b) m = Collatz.iter b (Collatz.iter a m) := by
        intro a b m
        induction a generalizing m with
        | zero => simp [Collatz.iter]
        | succ a iha => rw [Nat.succ_add]; exact iha (Collatz.step m)
      simpa [Collatz.iter] using h1 t 1 1
    rw [hstep]
    rcases ih with h1 | h2 | h4
    · rw [h1]; right; right; decide
    · rw [h2]; left; decide
    · rw [h4]; right; left; decide

private theorem iter_add_34a (a b m : ℕ) :
    Collatz.iter (a + b) m = Collatz.iter b (Collatz.iter a m) := by
  induction a generalizing m with
  | zero => simp [Collatz.iter]
  | succ a ih => rw [Nat.succ_add]; exact ih (Collatz.step m)

private theorem iter_pos_34a {m : ℕ} (hm : 0 < m) (k : ℕ) : 0 < Collatz.iter k m := by
  induction k generalizing m with
  | zero => exact hm
  | succ k ih =>
    apply ih
    unfold Collatz.step
    split_ifs <;> omega

private theorem exists_iter_odd_34a {m : ℕ} (hm : 0 < m) :
    ∃ s : ℕ, (Collatz.iter s m) % 2 = 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases ho : m % 2 = 1
    · exact ⟨0, ho⟩
    · have hev : m % 2 = 0 := by omega
      have hstep : Collatz.step m = m / 2 := by unfold Collatz.step; simp [hev]
      obtain ⟨s, hs⟩ := ih (m / 2) (by omega) (by omega)
      exact ⟨s + 1, by change (Collatz.iter s (Collatz.step m)) % 2 = 1; rw [hstep]; exact hs⟩

/-- **Theorem 3B (`cycle_projection_vanishes_iff_no_nontrivial_cycles`):**
Purely arithmetic `ℓ²` equivalence to the no-nontrivial-cycles half of `Collatz.Conjecture`,
directly on frozen `Collatz.iter` (both in `4 < x` form and in trivial-cycle `{1, 2, 4}` form,
plus the odd Syracuse form). -/
theorem cycle_projection_vanishes_iff_no_nontrivial_cycles :
    (Tendsto cycleEnergy atTop (nhds 0) ↔
      ∀ x : ℕ, 4 < x → ∀ k : ℕ, 0 < k → Collatz.iter k x ≠ x) ∧
    (Tendsto cycleEnergy atTop (nhds 0) ↔
      ∀ x : ℕ, 0 < x → (∃ k : ℕ, 0 < k ∧ Collatz.iter k x = x) → x = 1 ∨ x = 2 ∨ x = 4) ∧
    (Tendsto cycleEnergy atTop (nhds 0) ↔
      ∀ y : ℕ, y % 2 = 1 → 1 < y → ∀ K : ℕ, 0 < K → syrOdd y K ≠ y) := by
  -- First prove equivalence with odd Syracuse cycles
  have hodd_iff : Tendsto cycleEnergy atTop (nhds 0) ↔
      ∀ y : ℕ, y % 2 = 1 → 1 < y → ∀ K : ℕ, 0 < K → syrOdd y K ≠ y := by
    have hlim := cycleEnergy_tendsto_limit
    have hsum_lim : Summable (fun y : ℕ => if y % 2 = 1 ∧ 1 < y then (cycleProjLim y) ^ 2 else 0) :=
      cycle_projection_strong_l2_convergence.1.of_nonneg_of_le
        (fun y => by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
        (fun y => by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
    constructor
    · intro hzero y hyo hy1 K hK hcy
      have heq0 : (∑' z : ℕ, if z % 2 = 1 ∧ 1 < z then (cycleProjLim z) ^ 2 else 0) = 0 :=
        tendsto_nhds_unique hlim hzero
      have hper : isPeriodicOdd y := ⟨hyo, K, hK, hcy⟩
      have hpos : 0 < (cycleProjLim y) ^ 2 := sq_pos_of_pos ((cycleProjLim_pos_iff_isPeriodicOdd y).mpr hper)
      have hle := hsum_lim.le_tsum y (fun z _ => by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
      simp only [hyo, hy1, and_self, ↓reduceIte] at hle
      linarith
    · intro hno
      have hfn0 : (fun y : ℕ => if y % 2 = 1 ∧ 1 < y then (cycleProjLim y) ^ 2 else 0) = fun _ => 0 := by
        funext y
        split_ifs with h
        · have hnp : ¬ isPeriodicOdd y := fun ⟨_, K, hK, hcy⟩ => hno y h.1 h.2 K hK hcy
          have h0 : cycleProjLim y = 0 := by unfold cycleProjLim; simp [hnp]
          rw [h0, zero_pow (by decide)]
        · rfl
      rwa [hfn0, tsum_zero] at hlim
  -- Bridge odd Syracuse cycles ↔ frozen `Collatz.iter` cycles
  have hbridge1 : (∀ y : ℕ, y % 2 = 1 → 1 < y → ∀ K : ℕ, 0 < K → syrOdd y K ≠ y) →
      (∀ x : ℕ, 0 < x → (∃ k : ℕ, 0 < k ∧ Collatz.iter k x = x) → x = 1 ∨ x = 2 ∨ x = 4) := by
    intro hno x hx ⟨k, hk_pos, hkx⟩
    obtain ⟨s, hs_odd⟩ := exists_iter_odd_34a hx
    set y := Collatz.iter s x
    have hky : Collatz.iter k y = y := by
      dsimp only [y]; rw [← iter_add_34a, Nat.add_comm, iter_add_34a, hkx]
    have hmul_k : ∀ q : ℕ, Collatz.iter (q * k) y = y := by
      intro q
      induction q with
      | zero => simp [Collatz.iter]
      | succ q ih => rw [Nat.succ_mul, iter_add_34a, ih, hky]
    -- `syrOdd y` is bounded (every `Collatz.iter t y` is `Collatz.iter (t % k) y`), so pigeonhole gives an odd cycle `y₁`!
    have hmod_k : ∀ t : ℕ, Collatz.iter t y = Collatz.iter (t % k) y := fun t => by
      conv_lhs => rw [← Nat.div_add_mod t k, mul_comm k, iter_add_34a, hmul_k]
    set B := ∑ r ∈ Finset.range k, Collatz.iter r y
    have hsyr_le : ∀ j : ℕ, syrOdd y j ≤ B := by
      intro j
      have hanch := (syr_scaled_product_eq_sum hs_odd j).1
      rw [hanch, hmod_k]
      exact Finset.single_le_sum (f := fun r => Collatz.iter r y) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.mod_lt _ hk_pos))
    have hrep : ∃ j₀ K : ℕ, 0 < K ∧ syrOdd y (j₀ + K) = syrOdd y j₀ := by
      let f : Fin (B + 2) → Fin (B + 1) := fun i => ⟨syrOdd y i.1, Nat.lt_succ_of_le (hsyr_le i.1)⟩
      have hnotinj : ¬ Function.Injective f := fun hinj => by
        have := Fintype.card_le_of_injective f hinj; simp at this
      unfold Function.Injective at hnotinj
      push Not at hnotinj
      rcases hnotinj with ⟨i, j, hij, hne⟩
      have hval : syrOdd y i.1 = syrOdd y j.1 := congrArg Fin.val hij
      have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
      · exact ⟨i.1, j.1 - i.1, by omega, by rw [Nat.add_sub_cancel' hlt.le]; exact hval.symm⟩
      · exact ⟨j.1, i.1 - j.1, by omega, by rw [Nat.add_sub_cancel' hgt.le]; exact hval⟩
    rcases hrep with ⟨j₀, K, hK_pos, hK_eq⟩
    set y₁ := syrOdd y j₀
    have hy₁_odd : y₁ % 2 = 1 := syrOdd_odd_34a hs_odd j₀
    have hy₁_per : syrOdd y₁ K = y₁ := by dsimp only [y₁]; rw [← syrOdd_add_34a, hK_eq]
    have hy₁_eq1 : y₁ = 1 := by
      by_contra hne1
      exact hno y₁ hy₁_odd (by omega) K hK_pos hy₁_per
    -- Now `Collatz.iter t₁ y = 1`, hence `x` is a forward iterate of `1`!
    set t₁ := syrValSum y j₀ + j₀
    have ht1 : Collatz.iter t₁ y = 1 := by
      rw [← hy₁_eq1]; exact (syr_scaled_product_eq_sum hs_odd j₀).1.symm
    have hmul_kx : ∀ q : ℕ, Collatz.iter (q * k) x = x := by
      intro q
      induction q with
      | zero => simp [Collatz.iter]
      | succ q ih => rw [Nat.succ_mul, iter_add_34a, ih, hkx]
    have hx_from_1 : Collatz.iter ((s + t₁) * k - (s + t₁)) 1 = x := by
      have hle : s + t₁ ≤ (s + t₁) * k := Nat.le_mul_of_pos_right _ hk_pos
      calc Collatz.iter ((s + t₁) * k - (s + t₁)) 1
          = Collatz.iter ((s + t₁) * k - (s + t₁)) (Collatz.iter (s + t₁) x) := by rw [iter_add_34a, ht1]
        _ = Collatz.iter ((s + t₁) + ((s + t₁) * k - (s + t₁))) x := (iter_add_34a _ _ _).symm
        _ = Collatz.iter ((s + t₁) * k) x := by rw [Nat.add_sub_cancel' hle]
        _ = x := hmul_kx (s + t₁)
    rw [← hx_from_1]
    exact iter_one_mem_trivial_cycle _
  have hbridge2 : (∀ x : ℕ, 0 < x → (∃ k : ℕ, 0 < k ∧ Collatz.iter k x = x) → x = 1 ∨ x = 2 ∨ x = 4) →
      (∀ x : ℕ, 4 < x → ∀ k : ℕ, 0 < k → Collatz.iter k x ≠ x) := by
    intro h x hx k hk heq
    have := h x (by omega) ⟨k, hk, heq⟩
    omega
  have hbridge3 : (∀ x : ℕ, 4 < x → ∀ k : ℕ, 0 < k → Collatz.iter k x ≠ x) →
      (∀ y : ℕ, y % 2 = 1 → 1 < y → ∀ K : ℕ, 0 < K → syrOdd y K ≠ y) := by
    intro h y hyo hy1 K hK hcy
    have hy_ndvd : ¬ 3 ∣ y := by rw [← hcy]; exact syrOdd_not_dvd_three_of_pos_34a hK
    have hy4 : 4 < y := by omega
    have hanch := (syr_scaled_product_eq_sum hyo K).1
    rw [hcy] at hanch
    exact h y hy4 (syrValSum y K + K) (by omega) hanch.symm
  exact ⟨hodd_iff.trans ⟨fun h => hbridge2 (hbridge1 h), hbridge3⟩,
    hodd_iff.trans ⟨hbridge1, fun h => hbridge3 (hbridge2 h)⟩, hodd_iff⟩

/-- **Crown-Jewel Corollary (`collatz_conjecture_iff_escape_and_cycle_energy_vanish`):**
`Collatz.Conjecture` is equivalent to the vanishing of the TWO completely decoupled, purely
arithmetic `ℓ²` energies `escapeEnergy` (boundedness) and `cycleEnergy` (no nontrivial cycles). -/
theorem collatz_conjecture_iff_escape_and_cycle_energy_vanish :
    Collatz.Conjecture ↔
      Tendsto escapeEnergy atTop (nhds 0) ∧ Tendsto cycleEnergy atTop (nhds 0) := by
  rw [escape_energy_vanishes_iff_all_orbits_bounded, cycle_projection_vanishes_iff_no_nontrivial_cycles.2.1]
  constructor
  · intro hconj
    refine ⟨?_, ?_⟩
    · intro n hn
      obtain ⟨k₀, hk₀⟩ := hconj n hn
      refine ⟨max 4 (∑ j ∈ Finset.range k₀, Collatz.iter j n), ?_⟩
      rintro _ ⟨k, rfl⟩
      by_cases hlt : k < k₀
      · exact le_trans (Finset.single_le_sum (f := fun j => Collatz.iter j n) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hlt)) (le_max_right _ _)
      · have h1 : Collatz.iter k n = Collatz.iter (k - k₀) 1 := by
          rw [← hk₀, ← iter_add_34a, Nat.add_sub_cancel' (by omega)]
        dsimp only
        rw [h1]
        rcases iter_one_mem_trivial_cycle (k - k₀) with h | h | h <;> rw [h] <;> exact le_trans (by omega) (le_max_left _ _)
    · intro x hx ⟨k, hk_pos, hkx⟩
      obtain ⟨t, ht⟩ := hconj x hx
      have hmul_kx : ∀ q : ℕ, Collatz.iter (q * k) x = x := by
        intro q
        induction q with
        | zero => simp [Collatz.iter]
        | succ q ih => rw [Nat.succ_mul, iter_add_34a, ih, hkx]
      have hx_from_1 : Collatz.iter (t * k - t) 1 = x := by
        have hle : t ≤ t * k := Nat.le_mul_of_pos_right t hk_pos
        calc Collatz.iter (t * k - t) 1
            = Collatz.iter (t * k - t) (Collatz.iter t x) := by rw [ht]
          _ = Collatz.iter (t + (t * k - t)) x := (iter_add_34a _ _ _).symm
          _ = Collatz.iter (t * k) x := by rw [Nat.add_sub_cancel' hle]
          _ = x := hmul_kx t
      rw [← hx_from_1]
      exact iter_one_mem_trivial_cycle _
  · rintro ⟨hbdd, hnocyc⟩ n hn
    obtain ⟨B, hB⟩ := hbdd n hn
    have hle : ∀ k : ℕ, Collatz.iter k n ≤ B := fun k => hB ⟨k, rfl⟩
    -- Pigeonhole on `Fin (B + 2) → Fin (B + 1)` gives `t₀, k > 0` with `iter (t₀ + k) n = iter t₀ n`
    have hrep : ∃ t₀ k : ℕ, 0 < k ∧ Collatz.iter (t₀ + k) n = Collatz.iter t₀ n := by
      let f : Fin (B + 2) → Fin (B + 1) := fun i => ⟨Collatz.iter i.1 n, Nat.lt_succ_of_le (hle i.1)⟩
      have hnotinj : ¬ Function.Injective f := fun hinj => by
        have := Fintype.card_le_of_injective f hinj; simp at this
      unfold Function.Injective at hnotinj
      push Not at hnotinj
      rcases hnotinj with ⟨i, j, hij, hne⟩
      have hval : Collatz.iter i.1 n = Collatz.iter j.1 n := congrArg Fin.val hij
      have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
      · exact ⟨i.1, j.1 - i.1, by omega, by rw [Nat.add_sub_cancel' hlt.le]; exact hval.symm⟩
      · exact ⟨j.1, i.1 - j.1, by omega, by rw [Nat.add_sub_cancel' hgt.le]; exact hval⟩
    rcases hrep with ⟨t₀, k, hk_pos, hkeq⟩
    set x := Collatz.iter t₀ n
    have hx_pos : 0 < x := iter_pos_34a hn t₀
    have hkx : Collatz.iter k x = x := by dsimp only [x]; rw [← iter_add_34a, hkeq]
    rcases hnocyc x hx_pos ⟨k, hk_pos, hkx⟩ with h1 | h2 | h4
    · exact ⟨t₀, h1⟩
    · exact ⟨t₀ + 1, by rw [iter_add_34a]; change Collatz.iter 1 x = 1; rw [h2]; decide⟩
    · exact ⟨t₀ + 2, by rw [iter_add_34a]; change Collatz.iter 2 x = 1; rw [h4]; decide⟩

end CycleProjectionEquivalence

/-! ## Section 5: Theorem 4 — Exact Mod-9 Coboundary Identity (`c = g + P u - u`) & `3n - 1` Contrast -/

section Mod9CoboundaryAndThreeNMinusOne

/-- Raw Collatz pushforward operator `(P f)(m) = f(2 m) + 1_{m ≡ 4 (mod 6)} f((m - 1) / 3)`. -/
def rawPush (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  f (2 * m) + if m % 6 = 4 then f ((m - 1) / 3) else 0

/-- Reciprocal-square cost weight `C(n) = 1 / (n + 1)^2`. -/
noncomputable def mod9Cost (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1) ^ 2

/-- Odd-unit restriction `q(n) = 1_{gcd(n, 6) = 1} C(n)`. -/
noncomputable def mod9UnitCost (n : ℕ) : ℝ :=
  if n % 2 = 1 ∧ ¬ 3 ∣ n then mod9Cost n else 0

/-- Mod-9 forcing function `c(n) = 1_{3 ∤ n} * (6 * 1_{n ≡ 2, 8 (mod 9)} - 1) * C(n)`. -/
noncomputable def mod9Forcing (n : ℕ) : ℝ :=
  if 3 ∣ n then 0 else (if n % 9 = 2 ∨ n % 9 = 8 then 6 * mod9Cost n else 0) - mod9Cost n

/-- Halving-chain cost `B(x) = 1_{gcd(x, 6) = 1} ∑_{i ≥ 0} C(2^i x)`. -/
noncomputable def mod9HalvingSum (x : ℕ) : ℝ :=
  if x % 2 = 1 ∧ ¬ 3 ∣ x then ∑' i : ℕ, mod9Cost (2 ^ i * x) else 0

/-- Positive odd-unit source `g(x) = (8 / 3) q(x) - B(x)`. -/
noncomputable def mod9SourceG (x : ℕ) : ℝ :=
  (8 / 3 : ℝ) * mod9UnitCost x - mod9HalvingSum x

/-- Nonnegative summable coboundary potential `u = (8/3)(q + P q) + 1_{m even, 3 ∤ m} ∑_{k ≥ 0} C(2^k m)`. -/
noncomputable def mod9CoboundaryU (m : ℕ) : ℝ :=
  (8 / 3 : ℝ) * (mod9UnitCost m + rawPush mod9UnitCost m) +
    if m % 2 = 0 ∧ ¬ 3 ∣ m then ∑' k : ℕ, mod9Cost (2 ^ k * m) else 0

/-- `3n - 1` Archimedean discount factor `r_-(x) = 3x / (3x - 1) > 1`. -/
noncomputable def rMinus (x : ℕ) : ℝ :=
  (3 * (x : ℝ)) / (3 * (x : ℝ) - 1)

/-- Cumulative `3n - 1` discount product `∏_{i < k} r_-(U_-^i x)`. -/
noncomputable def rMinusProd (x k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, rMinus (syrMinusIter i x)

private theorem mod9Cost_nonneg (n : ℕ) : 0 ≤ mod9Cost n := by
  unfold mod9Cost; positivity

private theorem mod9Cost_two_pow_le {x : ℕ} (hx : 1 ≤ x) (i : ℕ) :
    mod9Cost (2 ^ (i + 1) * x) ≤ (1 / 4 : ℝ) ^ i * mod9Cost x := by
  unfold mod9Cost
  have h1 : (2 : ℝ) ^ i * ((x : ℝ) + 1) ≤ ((2 ^ (i + 1) * x : ℕ) : ℝ) + 1 := by
    have hnat : 2 ^ i * (x + 1) ≤ 2 ^ (i + 1) * x + 1 := by
      rw [pow_succ']; nlinarith [Nat.one_le_pow i 2 (by decide)]
    exact_mod_cast hnat
  have hsq : ((2 : ℝ) ^ i) ^ 2 * ((x : ℝ) + 1) ^ 2 ≤ (((2 ^ (i + 1) * x : ℕ) : ℝ) + 1) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) h1 2
    simpa [mul_pow] using h
  have h4 : (4 : ℝ) ^ i = ((2 : ℝ) ^ i) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hden2 : (0 : ℝ) < ((2 : ℝ) ^ i) ^ 2 * ((x : ℝ) + 1) ^ 2 := by positivity
  calc 1 / (((2 ^ (i + 1) * x : ℕ) : ℝ) + 1) ^ 2
      ≤ 1 / (((2 : ℝ) ^ i) ^ 2 * ((x : ℝ) + 1) ^ 2) := one_div_le_one_div_of_le hden2 hsq
    _ = (1 / 4 : ℝ) ^ i * (1 / ((x : ℝ) + 1) ^ 2) := by
        rw [one_div_pow, h4, one_div_mul_one_div]

private theorem mod9Cost_halving_summable {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun i : ℕ => mod9Cost (2 ^ i * m)) ∧
    (∑' i : ℕ, mod9Cost (2 ^ i * m)) ≤ (7 / 3 : ℝ) * mod9Cost m := by
  have hgeom : Summable (fun i : ℕ => (1 / 4 : ℝ) ^ i * mod9Cost m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hshift : Summable (fun i : ℕ => mod9Cost (2 ^ (i + 1) * m)) :=
    hgeom.of_nonneg_of_le (fun _ => mod9Cost_nonneg _) (fun i => mod9Cost_two_pow_le hm i)
  have hsum : Summable (fun i : ℕ => mod9Cost (2 ^ i * m)) :=
    (summable_nat_add_iff 1).mp hshift
  refine ⟨hsum, ?_⟩
  have hsp := hsum.tsum_eq_zero_add
  simp only [pow_zero, one_mul] at hsp
  have htail : ∑' i : ℕ, mod9Cost (2 ^ (i + 1) * m) ≤ (4 / 3 : ℝ) * mod9Cost m := by
    calc ∑' i : ℕ, mod9Cost (2 ^ (i + 1) * m)
        ≤ ∑' i : ℕ, (1 / 4 : ℝ) ^ i * mod9Cost m := hshift.tsum_le_tsum (fun i => mod9Cost_two_pow_le hm i) hgeom
      _ = (∑' i : ℕ, (1 / 4 : ℝ) ^ i) * mod9Cost m := tsum_mul_right
      _ = (4 / 3 : ℝ) * mod9Cost m := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  rw [hsp]; linarith

/-- **Exact two-step pushforward identity (Equation (14)):**
`(8 / 3) * (P^2 q)(m) = 6 * C(m) * 1_{m ≡ 2, 8 (mod 9)}` for all `m ≥ 1`. -/
theorem mod9_exact_push_sq {m : ℕ} (hm : 1 ≤ m) :
    (8 / 3 : ℝ) * rawPush (rawPush mod9UnitCost) m =
      if m % 9 = 2 ∨ m % 9 = 8 then 6 * mod9Cost m else 0 := by
  have hP1 : ∀ k : ℕ, rawPush mod9UnitCost k = if k % 6 = 4 then mod9UnitCost ((k - 1) / 3) else 0 := by
    intro k
    unfold rawPush mod9UnitCost
    simp
  have hP2 : rawPush (rawPush mod9UnitCost) m = rawPush mod9UnitCost (2 * m) := by
    change rawPush mod9UnitCost (2 * m) +
        (if m % 6 = 4 then rawPush mod9UnitCost ((m - 1) / 3) else 0) =
      rawPush mod9UnitCost (2 * m)
    split_ifs with h4
    · rw [hP1 ((m - 1) / 3)]
      have hodd : ((m - 1) / 3) % 6 ≠ 4 := by omega
      simp [hodd]
    · simp
  rw [hP2, hP1 (2 * m)]
  by_cases hmod : m % 9 = 2 ∨ m % 9 = 8
  · simp only [hmod, ↓reduceIte]
    have h6 : (2 * m) % 6 = 4 := by omega
    have hx_odd : ((2 * m - 1) / 3) % 2 = 1 := by omega
    have hx_n3 : ¬ 3 ∣ ((2 * m - 1) / 3) := by omega
    simp only [h6, ↓reduceIte]
    have hunit : mod9UnitCost ((2 * m - 1) / 3) = mod9Cost ((2 * m - 1) / 3) := by
      unfold mod9UnitCost; simp only [hx_odd, hx_n3, not_false_eq_true, and_self, ↓reduceIte]
    rw [hunit]
    unfold mod9Cost
    have hx_eq : 3 * (((2 * m - 1) / 3 : ℕ) : ℝ) + 3 = 2 * ((m : ℝ) + 1) := by
      have hnat : 3 * ((2 * m - 1) / 3) + 3 = 2 * (m + 1) := by omega
      exact_mod_cast hnat
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hx_div : (((2 * m - 1) / 3 : ℕ) : ℝ) + 1 = (2 / 3 : ℝ) * ((m : ℝ) + 1) := by linarith
    rw [hx_div]
    field_simp [hm_pos.ne']
    ring
  · simp only [hmod, ↓reduceIte]
    split_ifs with h6
    · unfold mod9UnitCost
      have h3x : 3 ∣ ((2 * m - 1) / 3) := by omega
      simp [h3x]
    · ring

/-- Exact trivial-cycle forcing sum `c(1) + c(4) + c(2) = 239 / 900`. -/
theorem mod9_trivial_cycle_forcing :
    mod9Forcing 1 + mod9Forcing 4 + mod9Forcing 2 = 239 / 900 := by
  unfold mod9Forcing mod9Cost
  norm_num

/-- **Theorem 4A (`mod9_coboundary_identity`):**
Exact mod-9 coboundary identity `c(m) = g(m) + (P u)(m) - u(m)` for every `m ≥ 1` with `3 ∤ m`. -/
theorem mod9_coboundary_identity {m : ℕ} (hm : 1 ≤ m) (h3 : ¬ 3 ∣ m) :
    mod9Forcing m = mod9SourceG m + rawPush mod9CoboundaryU m - mod9CoboundaryU m := by
  let v : ℕ → ℝ := fun k => if k % 2 = 0 ∧ ¬ 3 ∣ k then ∑' i : ℕ, mod9Cost (2 ^ i * k) else 0
  have hu_eq : ∀ k : ℕ, mod9CoboundaryU k = (8 / 3 : ℝ) * (mod9UnitCost k + rawPush mod9UnitCost k) + v k :=
    fun _ => rfl
  have hPv_raw : rawPush mod9CoboundaryU m =
      (8 / 3 : ℝ) * (rawPush mod9UnitCost m + rawPush (rawPush mod9UnitCost) m) + rawPush v m := by
    have hadd : ∀ (f g : ℕ → ℝ) (k : ℕ), rawPush (fun x => f x + g x) k = rawPush f k + rawPush g k := by
      intro f g k; unfold rawPush; split_ifs <;> ring
    have hmul : ∀ (c : ℝ) (f : ℕ → ℝ) (k : ℕ), rawPush (fun x => c * f x) k = c * rawPush f k := by
      intro c f k; unfold rawPush; split_ifs <;> ring
    have hfun : mod9CoboundaryU = fun k => (8 / 3 : ℝ) * (mod9UnitCost k + rawPush mod9UnitCost k) + v k :=
      funext hu_eq
    rw [hfun, hadd, hmul, hadd]
  have hPv : rawPush v m = ∑' i : ℕ, mod9Cost (2 ^ (i + 1) * m) := by
    have h2 : rawPush v m = v (2 * m) := by
      unfold rawPush
      split_ifs with h4
      · have h0 : v ((m - 1) / 3) = 0 := by dsimp only [v]; simp [show ((m - 1) / 3) % 2 ≠ 0 by omega]
        rw [h0, add_zero]
      · rw [add_zero]
    rw [h2]
    dsimp only [v]
    have hev2 : (2 * m) % 2 = 0 := by omega
    have h32 : ¬ 3 ∣ 2 * m := by omega
    simp only [hev2, h32, not_false_eq_true, and_self, ↓reduceIte]
    exact tsum_congr fun i => by rw [show 2 ^ i * (2 * m) = 2 ^ (i + 1) * m by rw [pow_succ]; ring]
  have hv_diff : rawPush v m - v m - mod9HalvingSum m = -mod9Cost m := by
    rw [hPv]
    have hsp := (mod9Cost_halving_summable hm).1.tsum_eq_zero_add
    simp only [pow_zero, one_mul] at hsp
    by_cases hev : m % 2 = 0
    · have hv_m : v m = ∑' i : ℕ, mod9Cost (2 ^ i * m) := by dsimp only [v]; simp [hev, h3]
      have hB_m : mod9HalvingSum m = 0 := by unfold mod9HalvingSum; simp [show m % 2 ≠ 1 by omega]
      rw [hv_m, hB_m, hsp]; ring
    · have ho : m % 2 = 1 := by omega
      have hv_m : v m = 0 := by dsimp only [v]; simp [hev]
      have hB_m : mod9HalvingSum m = ∑' i : ℕ, mod9Cost (2 ^ i * m) := by unfold mod9HalvingSum; simp [ho, h3]
      rw [hv_m, hB_m, hsp]; ring
  rw [hPv_raw, hu_eq m]
  unfold mod9Forcing mod9SourceG
  simp only [h3, ↓reduceIte]
  have hpush2 := mod9_exact_push_sq hm
  linarith

/-- **Theorem 4B (`mod9_sourceG_pos_floor`):**
Strict positive lower bound `g(x) ≥ 1 / (3 * (x + 1)^2) > 0` on every odd unit `x` (`2 ∤ x`, `3 ∤ x`). -/
theorem mod9_sourceG_pos_floor {x : ℕ} (hodd : x % 2 = 1) (h3 : ¬ 3 ∣ x) :
    1 / (3 * ((x : ℝ) + 1) ^ 2) ≤ mod9SourceG x := by
  unfold mod9SourceG mod9UnitCost mod9HalvingSum
  simp only [hodd, h3, not_false_eq_true, and_self, ↓reduceIte]
  have hle := (mod9Cost_halving_summable (show 1 ≤ x by omega)).2
  have hfloor : (1 / 3 : ℝ) * mod9Cost x = 1 / (3 * ((x : ℝ) + 1) ^ 2) := by
    unfold mod9Cost; rw [one_div_mul_one_div]
  linarith

/-- **Theorem 4C (`mod9_coboundaryU_nonneg_and_summable`):**
The coboundary potential `u` is nonnegative everywhere and globally summable (`∑' m, u m < ∞`). -/
theorem mod9_coboundaryU_nonneg_and_summable :
    (∀ m : ℕ, 0 ≤ mod9CoboundaryU m) ∧ Summable mod9CoboundaryU := by
  have hq_nn : ∀ m : ℕ, 0 ≤ mod9UnitCost m := fun m => by
    unfold mod9UnitCost; split_ifs <;> [exact mod9Cost_nonneg m; exact le_rfl]
  have hPq_nn : ∀ m : ℕ, 0 ≤ rawPush mod9UnitCost m := fun m => by
    unfold rawPush; exact add_nonneg (hq_nn _) (by split_ifs <;> [exact hq_nn _; exact le_rfl])
  have hv_nn : ∀ m : ℕ, 0 ≤ (if m % 2 = 0 ∧ ¬ 3 ∣ m then ∑' k : ℕ, mod9Cost (2 ^ k * m) else 0) := fun m => by
    split_ifs
    · exact tsum_nonneg fun _ => mod9Cost_nonneg _
    · exact le_rfl
  have hu_nn : ∀ m : ℕ, 0 ≤ mod9CoboundaryU m := fun m => by
    unfold mod9CoboundaryU
    exact add_nonneg (mul_nonneg (by norm_num) (add_nonneg (hq_nn m) (hPq_nn m))) (hv_nn m)
  refine ⟨hu_nn, ?_⟩
  have hcost_sum : Summable mod9Cost := by
    refine summable_inv_sq_34a.congr fun n => ?_
    unfold mod9Cost; push_cast; rfl
  refine (hcost_sum.mul_left 29).of_nonneg_of_le hu_nn fun m => ?_
  unfold mod9CoboundaryU
  have hq_le : mod9UnitCost m ≤ mod9Cost m := by
    unfold mod9UnitCost; split_ifs <;> [exact le_rfl; exact mod9Cost_nonneg m]
  have hPq_le : rawPush mod9UnitCost m ≤ 9 * mod9Cost m := by
    unfold rawPush
    have h2 : mod9UnitCost (2 * m) = 0 := by unfold mod9UnitCost; simp
    rw [h2, zero_add]
    split_ifs with h4
    · have h1 : mod9UnitCost ((m - 1) / 3) ≤ mod9Cost ((m - 1) / 3) := by
        unfold mod9UnitCost; split_ifs <;> [exact le_rfl; exact mod9Cost_nonneg _]
      refine h1.trans ?_
      unfold mod9Cost
      have hlin : (m : ℝ) + 1 ≤ 3 * ((((m - 1) / 3 : ℕ) : ℝ) + 1) := by
        have hnat : m + 1 ≤ 3 * ((m - 1) / 3 + 1) := by omega
        exact_mod_cast hnat
      have hsq : ((m : ℝ) + 1) ^ 2 ≤ 9 * ((((m - 1) / 3 : ℕ) : ℝ) + 1) ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity) hlin 2
        linarith [show (3 * ((((m - 1) / 3 : ℕ) : ℝ) + 1)) ^ 2 = 9 * ((((m - 1) / 3 : ℕ) : ℝ) + 1) ^ 2 by ring]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    · exact mul_nonneg (by norm_num) (mod9Cost_nonneg m)
  have hv_le : (if m % 2 = 0 ∧ ¬ 3 ∣ m then ∑' k : ℕ, mod9Cost (2 ^ k * m) else 0) ≤ (7 / 3 : ℝ) * mod9Cost m := by
    split_ifs with hm
    · have hm1 : 1 ≤ m := by
        by_contra h0
        have : m = 0 := by omega
        subst this; exact hm.2 (dvd_zero 3)
      exact (mod9Cost_halving_summable hm1).2
    · exact mul_nonneg (by norm_num) (mod9Cost_nonneg m)
  linarith

/-- **Theorem 4D (`three_n_minus_one_visit_contrast`):**
Exact structural contrast for the `3n - 1` Syracuse dynamics: every discount factor satisfies
`r_-(x) > 1`, the `{5, 7}` cycle has exact multiplier `9 / 8 > 1`, the length-7 `17`-cycle
`[17, 25, 37, 55, 41, 61, 91]` has multiplier `> 1`, and the visit sum at `5` diverges. -/
theorem three_n_minus_one_visit_contrast :
    (∀ x : ℕ, 1 ≤ x → 1 < rMinus x) ∧
    (syrMinus 5 = 7 ∧ syrMinus 7 = 5 ∧ syrMinusIter 2 5 = 5 ∧ rMinusProd 5 2 = 9 / 8) ∧
    (syrMinusIter 7 17 = 17 ∧ 1 < rMinusProd 17 7) ∧
    ¬ Summable (fun j : ℕ => if syrMinusIter j 5 = 5 then rMinusProd 5 j else 0) := by
  have hr_gt1 : ∀ x : ℕ, 1 ≤ x → 1 < rMinus x := by
    intro x hx
    unfold rMinus
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    rw [one_lt_div (by linarith)]
    linarith
  have hsyrMinus_eq : ∀ {y a z : ℕ}, z % 2 = 1 → 2 ^ a * z = 3 * y - 1 → syrMinus y = z := by
    intro y a z hz heq
    have hsp := twoVal_unique_34a hz heq
    unfold syrMinus syrMinusVal
    rw [hsp.1, hsp.2]
  have h57 : syrMinus 5 = 7 := hsyrMinus_eq (a := 1) (by decide) (by norm_num)
  have h75 : syrMinus 7 = 5 := hsyrMinus_eq (a := 2) (by decide) (by norm_num)
  have h52 : syrMinusIter 2 5 = 5 := by
    change syrMinus (syrMinus 5) = 5; rw [h57, h75]
  have hr52 : rMinusProd 5 2 = 9 / 8 := by
    unfold rMinusProd rMinus
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    have h0 : syrMinusIter 0 5 = 5 := rfl
    have h1 : syrMinusIter 1 5 = 7 := h57
    rw [h0, h1]
    norm_num
  have h17_1 : syrMinus 17 = 25 := hsyrMinus_eq (a := 1) (by decide) (by norm_num)
  have h17_2 : syrMinus 25 = 37 := hsyrMinus_eq (a := 1) (by decide) (by norm_num)
  have h17_3 : syrMinus 37 = 55 := hsyrMinus_eq (a := 1) (by decide) (by norm_num)
  have h17_4 : syrMinus 55 = 41 := hsyrMinus_eq (a := 2) (by decide) (by norm_num)
  have h17_5 : syrMinus 41 = 61 := hsyrMinus_eq (a := 1) (by decide) (by norm_num)
  have h17_6 : syrMinus 61 = 91 := hsyrMinus_eq (a := 1) (by decide) (by norm_num)
  have h17_7_step : syrMinus 91 = 17 := hsyrMinus_eq (a := 4) (by decide) (by norm_num)
  have h17_vals :
      syrMinusIter 0 17 = 17 ∧ syrMinusIter 1 17 = 25 ∧ syrMinusIter 2 17 = 37 ∧
      syrMinusIter 3 17 = 55 ∧ syrMinusIter 4 17 = 41 ∧ syrMinusIter 5 17 = 61 ∧
      syrMinusIter 6 17 = 91 ∧ syrMinusIter 7 17 = 17 := by
    have hi0 : syrMinusIter 0 17 = 17 := rfl
    have hi1 : syrMinusIter 1 17 = 25 := h17_1
    have hi2 : syrMinusIter 2 17 = 37 := by change syrMinusIter 1 (syrMinus 17) = 37; rw [h17_1]; exact h17_2
    have hi3 : syrMinusIter 3 17 = 55 := by change syrMinusIter 2 (syrMinus 17) = 55; rw [h17_1]; change syrMinusIter 1 (syrMinus 25) = 55; rw [h17_2]; exact h17_3
    have hi4 : syrMinusIter 4 17 = 41 := by change syrMinusIter 3 (syrMinus 17) = 41; rw [h17_1]; change syrMinusIter 2 (syrMinus 25) = 41; rw [h17_2]; change syrMinusIter 1 (syrMinus 37) = 41; rw [h17_3]; exact h17_4
    have hi5 : syrMinusIter 5 17 = 61 := by change syrMinusIter 4 (syrMinus 17) = 61; rw [h17_1]; change syrMinusIter 3 (syrMinus 25) = 61; rw [h17_2]; change syrMinusIter 2 (syrMinus 37) = 61; rw [h17_3]; change syrMinusIter 1 (syrMinus 55) = 61; rw [h17_4]; exact h17_5
    have hi6 : syrMinusIter 6 17 = 91 := by change syrMinusIter 5 (syrMinus 17) = 91; rw [h17_1]; change syrMinusIter 4 (syrMinus 25) = 91; rw [h17_2]; change syrMinusIter 3 (syrMinus 37) = 91; rw [h17_3]; change syrMinusIter 2 (syrMinus 55) = 91; rw [h17_4]; change syrMinusIter 1 (syrMinus 41) = 91; rw [h17_5]; exact h17_6
    have hi7 : syrMinusIter 7 17 = 17 := by change syrMinusIter 6 (syrMinus 17) = 17; rw [h17_1]; change syrMinusIter 5 (syrMinus 25) = 17; rw [h17_2]; change syrMinusIter 4 (syrMinus 37) = 17; rw [h17_3]; change syrMinusIter 3 (syrMinus 55) = 17; rw [h17_4]; change syrMinusIter 2 (syrMinus 41) = 17; rw [h17_5]; change syrMinusIter 1 (syrMinus 61) = 17; rw [h17_6]; exact h17_7_step
    exact ⟨hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7⟩
  have h17_7 : syrMinusIter 7 17 = 17 := h17_vals.2.2.2.2.2.2.2
  have hr17_7 : 1 < rMinusProd 17 7 := by
    unfold rMinusProd
    have hge1 : ∀ i ∈ Finset.range 7, (1 : ℝ) < rMinus (syrMinusIter i 17) := by
      intro i hi
      apply hr_gt1
      fin_cases hi
      · rw [h17_vals.1]; decide
      · rw [h17_vals.2.1]; decide
      · rw [h17_vals.2.2.1]; decide
      · rw [h17_vals.2.2.2.1]; decide
      · rw [h17_vals.2.2.2.2.1]; decide
      · rw [h17_vals.2.2.2.2.2.1]; decide
      · rw [h17_vals.2.2.2.2.2.2.1]; decide
    have h1 : ∀ k : ℕ, (∀ i ∈ Finset.range (k + 1), (1 : ℝ) < rMinus (syrMinusIter i 17)) →
        1 < ∏ i ∈ Finset.range (k + 1), rMinus (syrMinusIter i 17) := by
      intro k hk
      induction k with
      | zero =>
        rw [Finset.prod_range_one]
        exact hk 0 (Finset.mem_range.mpr (by decide))
      | succ k ih =>
        rw [Finset.prod_range_succ]
        have hprev := ih fun i hi => hk i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
        have hlast := hk (k + 1) (Finset.mem_range.mpr (Nat.lt_succ_self _))
        nlinarith
    exact h1 6 hge1
  have hnot_sum : ¬ Summable (fun j : ℕ => if syrMinusIter j 5 = 5 then rMinusProd 5 j else 0) := by
    intro hsum
    have h0 := hsum.tendsto_atTop_zero
    have hsub : Tendsto (fun t : ℕ => if syrMinusIter (2 * t) 5 = 5 then rMinusProd 5 (2 * t) else 0)
        atTop (nhds 0) :=
      h0.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun t ht => by omega⟩)
    have heven : ∀ t : ℕ, syrMinusIter (2 * t) 5 = 5 ∧ rMinusProd 5 (2 * t) = (9 / 8 : ℝ) ^ t := by
      intro t
      induction t with
      | zero => simp [syrMinusIter, rMinusProd]
      | succ t ih =>
        have hadd : ∀ a b x, syrMinusIter (a + b) x = syrMinusIter b (syrMinusIter a x) := by
          intro a b x
          induction a generalizing x with
          | zero => simp [syrMinusIter]
          | succ a iha => rw [Nat.succ_add]; exact iha (syrMinus x)
        have hstep : syrMinusIter (2 * (t + 1)) 5 = 5 := by
          rw [show 2 * (t + 1) = 2 * t + 2 by omega, hadd, ih.1, h52]
        have hprod : rMinusProd 5 (2 * (t + 1)) = (9 / 8 : ℝ) ^ (t + 1) := by
          unfold rMinusProd
          rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ]
          have h2t : syrMinusIter (2 * t) 5 = 5 := ih.1
          have h2t1 : syrMinusIter (2 * t + 1) 5 = 7 := by rw [hadd, ih.1]; exact h57
          change rMinusProd 5 (2 * t) * rMinus (syrMinusIter (2 * t) 5) * rMinus (syrMinusIter (2 * t + 1) 5) = _
          rw [ih.2, h2t, h2t1, pow_succ]
          unfold rMinus; norm_num; ring
        exact ⟨hstep, hprod⟩
    have hge1 : ∀ t : ℕ, (1 : ℝ) ≤ if syrMinusIter (2 * t) 5 = 5 then rMinusProd 5 (2 * t) else 0 := by
      intro t
      rw [(heven t).1, (heven t).2]
      simp only [↓reduceIte]
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 9 / 8)
    have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto' hsub hge1
    linarith
  exact ⟨hr_gt1, ⟨h57, h75, h52, hr52⟩, ⟨h17_7, hr17_7⟩, hnot_sum⟩

end Mod9CoboundaryAndThreeNMinusOne

/-! ## Section 6: Axiom Audit for All Public Theorems -/

#print axioms syrDensityMod_zero
#print axioms syrDensity_zero
#print axioms syrDensityMod_nonneg
#print axioms syrDensity_nonneg
#print axioms syrDensityMod_zero_of_dvd_three
#print axioms syrDensity_zero_of_dvd_three
#print axioms syrDensity_step_exp
#print axioms syrDensity_step
#print axioms rDisc_ratio_eq
#print axioms syrRecip_step_hasSum
#print axioms syrRecip_step
#print axioms syrRecipDiff_step_hasSum
#print axioms syrRecipDiff_step
#print axioms syrDensity_le_two_pow
#print axioms syrDensityMod_le_two_pow
#print axioms abs_syrDiff_le
#print axioms locSource_eq_ite
#print axioms locSource_eq_zero_of_ge
#print axioms locSource_eq_zero_of_even
#print axioms discPush_eq_sum_of_support_lt
#print axioms discPushIter_eq_sum_of_support_lt
#print axioms syrRecipDiff_decomp
#print axioms source_l1_summable
#print axioms exterior_l2_decay
#print axioms syracuse_density_uniform_unit_floor
#print axioms deterministic_visit_bound
#print axioms syracuse_density_pointwise_abs_summable
#print axioms syracuse_density_pointwise_limit_exists
#print axioms escape_energy_limit_exists
#print axioms escape_energy_vanishes_iff_all_orbits_bounded
#print axioms undiscPushIter_syrRecip_zero_eq
#print axioms cycle_projection_strong_l2_convergence
#print axioms cycleProjLim_pos_iff_isPeriodicOdd
#print axioms cycleEnergy_tendsto_limit
#print axioms cycle_projection_vanishes_iff_no_nontrivial_cycles
#print axioms collatz_conjecture_iff_escape_and_cycle_energy_vanish
#print axioms mod9_exact_push_sq
#print axioms mod9_trivial_cycle_forcing
#print axioms mod9_coboundary_identity
#print axioms mod9_sourceG_pos_floor
#print axioms mod9_coboundaryU_nonneg_and_summable
#print axioms three_n_minus_one_visit_contrast

end Collatz.Wave34.DecoupledEscapeEnergyAndCycleProjection



