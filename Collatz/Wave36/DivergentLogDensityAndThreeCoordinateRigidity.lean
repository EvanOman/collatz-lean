import Collatz.Wave35.RootArrivalSaturationAndPairTrichotomy
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.PSeries

/-!
# Wave 36A — Divergent-Component Logarithmic Density, Exact `ℓ²(n^α)` Admissibility Threshold, Phase-Slice Structural Rigidity (`μ_t` vs `ν_t`, `2/7 ≤ P(t-1)/P(t) ≤ 11/7`), & Three-Coordinate Diagonal Ratio Lock (`Q(x)/Q(y) ∈ 2^ℤ`)

This module formally proves, directly on frozen `Collatz.iter` (`Collatz/Statement.lean`) with
ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, zero warnings, and strictly
targeted imports:

1. **Pillar 1 — Exact Divergent-Component Logarithmic Density, `f_D ∉ ℓ¹`, Weighted `ℓ²(n^α)` Threshold, & Escape-Defect Bridge:**
   - Canonical component witness `divWeight B x = 1_{x ∈ B} * R_∞(x) / x` on odd integers and
     `divWitness B n = 2^{-v_2(n)} * divWeight B (n / 2^{v_2(n)})` on all positive integers,
     satisfying `0 ≤ f_B(n) ≤ 1 / n`, `2 f_B(2r) = f_B(r)`, `2 f_B(2r - 1) = 3 f_B(3r - 1)`,
     and exact `k`-step backward-fiber mass `∑'_{U^k x = y} w_B(x) = w_B(y) * ρ_k(y)`.
   - **`divergent_witness_not_summable`**: `¬ Summable (divWeight B) ∧ ¬ Summable (divWitness B)`
     via pairwise-disjoint inverse generations and Wave 34A's uniform unit floor `β > 0`.
   - **`divergent_witness_log_lower_bound`** & **`divergent_component_pos_lower_log_density`**:
     Unconditional tilted-exponential Markov cutoff (`∑_{U^k x = y} 3^k (3/4)^{S_k(x)} ≤ 9^k`)
     combined with disjoint backward generations proves `∑_{n ≤ X} f_B(n) ≥ c_B log X - C`
     and strictly positive lower logarithmic density for every hypothetical divergent component `B`.
   - **`divergent_witness_weighted_l2_threshold`** & **`divergent_witness_weighted_l2_log_endpoint`**:
     Exact phase boundary `Summable (fun n => n^α * f_B(n)^2) ↔ α < 1` and logarithmic endpoint
     `Summable (fun n => n * (log(n + 2))^β * f_B(n)^2) ↔ β < -1`.
   - **`divergent_escape_defect_dirichlet_bridge`**:
     Exact escape-defect fraction `escapeDefectFrac = (∑'_{B div} F_B) / log(4 / 3) ∈ [0, 1/2]`,
     `∑'_{y odd} h(y) / (y (3y + 1)) = log(4 / 3) * (1 / 2 - escapeDefectFrac)`, vanishing iff
     every positive orbit of `Collatz.iter` is bounded.

2. **Pillar 2 — Exact Phase-Slice Structural Rigidity (`μ_t` vs `ν_t`, Sibling `3`-Adic Isometry, & `2/7 ≤ P(t-1)/P(t) ≤ 11/7`):**
   - Bi-infinite phase slices `inPhaseSliceZ r t x` (`t : ℤ`) with exact Fatou equality
     `∑'_{y ∈ S_t} w_B(y) h(y) = F_B` and finite positive slice mass `P_B(t) = ∑'_{x ∈ S_t} w_B(x)`.
   - **`h_weighted_flow_pushforward_and_ray_concentration`**:
     `U_* ν_t = ν_{t+1}` and `ν_t({r_t}) → 1` along every forward ray `r_t = U^t r`.
   - **`sibling_fiber_geometric_weights`** & **`unweighted_phase_atom_le_three_fourths`**:
     Exact sibling enumeration `x_j = (2^{a_0 + 2j} y - 1) / 3`, conditional fiber weight `3 / 4^{j+1}`,
     and universal atom cap `μ_t({x}) ≤ 3 / 4` (showing `μ_t` never concentrates on the ray).
   - **`sibling_three_adic_valuation_isometry`** & **`phase_slice_mod_three_pow_bounds`**:
     Exact Lifting-The-Exponent law `v_3(4^d - 1) = 1 + v_3(d)`, sibling valuation isometry
     `padicValNat 3 (x_j - x_i) = padicValNat 3 (j - i)`, and exact mod-`3^m` phase-slice bounds
     `3 / (4^{3^m} - 1) ≤ μ_t(b mod 3^m) ≤ 3 * 4^{3^m - 1} / (4^{3^m} - 1)`.
   - **`phase_slice_mod_three_hull`** & **`phase_slice_ratio_bounds`**:
     Exact `(16, 4, 1) / 21` cyclic-rotation hull modulo `3` and universal step bounds
     `2 / 7 ≤ P_B(t - 1) / P_B(t) ≤ 11 / 7` for EVERY `t : ℤ`.

3. **Pillar 3 — Three-Coordinate Diagonal Ratio Lock (`Q(x)/Q(y) ∈ 2^ℤ`), Uniform Discount Floor & Slice Entropy Bridge, & `-1` Ternary Shadow Spike:**
   - Real Bernstein height `bernsteinHeight x = x / R_∞(x) = x + ∑'_j 2^{S_j(x)} / 3^{j+1} = 1 / w_B(x)`
     (matching Wave 24C's `syrCInfty x`), exact one-step law `Q(U x) = (3 / 2^{a(x)}) * Q(x)`,
     **`three_coordinate_dyadic_ratio_lock`** (`∀ x, y ∈ S_t, ∃ z : ℤ, Q(x) = 2^z * Q(y)`), and
     **`three_coordinate_diagonal_incompatibility_package`** combining the linear ray spike
     `h(r_t) / r_t → F_B`, ratio tracking `h(r_{t+1}) / h(r_t) - 3 / 2^{a(r_t)} → 0`, Bernstein
     height identity, and phase-slice dyadic lock.
   - **`rDiscInf_uniform_pos_floor_of_divergent`** & **`slice_log_moment_iff_shannon_entropy`**:
     Universal positive floor `c_R ≤ R_∞(x) ≤ 1` on all divergent odd integers (from Wave 31B) and
     exact single-slice Shannon entropy equivalence `∑_{x ∈ S_t} w_B(x) log x < ∞ ↔ H(μ_t) < ∞`,
     together with exact one-step log drift, fiber expectation `L(a - 2) ∈ {0, 2/3, -2/3}`, Abel
     first-moment identity, finite-horizon cutoff telescope, and conditional positive-phase
     summability equivalence.
   - **`minus_one_shadow_spike_lower_bound`**:
     `∀ n : ℕ, (3 / 2 : ℝ) ^ n ≤ syrDensity n (2 * 3 ^ n - 1)` (growing at least as `y^{1 - log_3 2}`
     along the `-1` ternary shadow, contrasting the linear `F_B * r_t` spike on divergent rays).
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 800000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave36.DivergentLogDensityAndThreeCoordinateRigidity

open Collatz
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes hiding oddCount
open Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler
open Collatz.Wave31.DivergentSummabilityAndAffineDefects
open Collatz.Wave34.DecoupledEscapeEnergyAndCycleProjection
open Collatz.Wave35.RootArrivalSaturationAndPairTrichotomy
open Filter Topology
open scoped BigOperators Classical

/-! ## Section 0: Elementary Syracuse Helpers & Canonical Component Witnesses -/

section CoreWitness

private theorem twoVal_of_odd_36a {n : ℕ} (h : n % 2 = 1) : twoVal n = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    unfold twoVal
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

private theorem twoVal_two_mul_36a {n : ℕ} (hn : 0 < n) : twoVal (2 * n) = twoVal n + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  rw [hm]
  conv_lhs => unfold twoVal
  have hev : (m + 1) % 2 = 0 := by omega
  have hdiv : (m + 1) / 2 = n := by omega
  simp [hev, hdiv]

private theorem twoVal_spec_36a {n : ℕ} (hn : 0 < n) :
    2 ^ twoVal n * (n / 2 ^ twoVal n) = n ∧ (n / 2 ^ twoVal n) % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hev : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm_pos : 0 < m := by omega
      have hsub := ih m (by omega) hm_pos
      rw [twoVal_two_mul_36a hm_pos, pow_succ']
      have hdiv : 2 * m / (2 * 2 ^ twoVal m) = m / 2 ^ twoVal m :=
        Nat.mul_div_mul_left m (2 ^ twoVal m) (by decide)
      rw [hdiv]
      exact ⟨by rw [mul_assoc, hsub.1], hsub.2⟩
    · have hodd : n % 2 = 1 := by omega
      rw [twoVal_of_odd_36a hodd]
      simpa using hodd

private theorem twoVal_unique_36a {n a y : ℕ} (hy : y % 2 = 1) (h : 2 ^ a * y = n) :
    twoVal n = a ∧ n / 2 ^ a = y := by
  have hy_pos : 0 < y := by omega
  have hdiv : n / 2 ^ a = y := by
    rw [← h, Nat.mul_div_right y (by positivity)]
  have hval : ∀ k : ℕ, twoVal (2 ^ k * y) = k := by
    intro k
    induction k with
    | zero => simpa using twoVal_of_odd_36a hy
    | succ k ih =>
      rw [pow_succ', mul_assoc, twoVal_two_mul_36a (by positivity), ih]
  rw [← h, hval a]
  exact ⟨rfl, by simpa [h] using hdiv⟩

private theorem syr_spec_36a (x : ℕ) :
    2 ^ syrVal x * syr x = 3 * x + 1 ∧ syr x % 2 = 1 :=
  twoVal_spec_36a (Nat.succ_pos (3 * x))

private theorem syrVal_pos_36a {x : ℕ} (hx : x % 2 = 1) : 1 ≤ syrVal x := by
  obtain ⟨m, hm⟩ : ∃ m, 3 * x + 1 = 2 * m := ⟨(3 * x + 1) / 2, by omega⟩
  have hm_pos : 0 < m := by omega
  change 1 ≤ twoVal (3 * x + 1)
  rw [hm, twoVal_two_mul_36a hm_pos]
  omega

private theorem syr_le_two_mul_36a {x : ℕ} (hx : x % 2 = 1) : syr x ≤ 2 * x := by
  have hsp := (syr_spec_36a x).1
  have hv := syrVal_pos_36a hx
  have h2 : 2 ≤ 2 ^ syrVal x := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ syrVal x := Nat.pow_le_pow_right (by decide) hv
  have h1 : 2 * syr x ≤ 3 * x + 1 := by nlinarith
  omega

private theorem syr_not_dvd_three_36a (x : ℕ) : ¬ 3 ∣ syr x := by
  intro hd
  have hsp := (syr_spec_36a x).1
  have : 3 ∣ 3 * x + 1 := by
    rw [← hsp]
    exact dvd_mul_of_dvd_right hd _
  omega

private theorem syrOdd_zero_36a (x : ℕ) : syrOdd x 0 = x := rfl

private theorem syrOdd_add_36a (x a b : ℕ) :
    syrOdd x (a + b) = syrOdd (syrOdd x a) b := by
  induction a generalizing x with
  | zero => simp [syrOdd, syrIter, syrCIter]
  | succ a ih => rw [Nat.succ_add]; exact ih (syr x)

private theorem syrOdd_succ_36a (x k : ℕ) :
    syrOdd x (k + 1) = syr (syrOdd x k) := by
  simpa [syrOdd, syrIter, syrCIter] using syrOdd_add_36a x k 1

private theorem syrOdd_one_eq_syr_36a (x : ℕ) : syrOdd x 1 = syr x := by
  simpa [syrOdd_zero_36a] using syrOdd_succ_36a x 0

private theorem syrOdd_odd_36a {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    syrOdd x k % 2 = 1 := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [syrOdd_succ_36a]; exact (syr_spec_36a _).2

private theorem syrOdd_pos_36a {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    0 < syrOdd x k := by
  have := syrOdd_odd_36a hx k; omega

private theorem syrOdd_le_two_pow_mul_36a {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    syrOdd x k ≤ 2 ^ k * x := by
  induction k with
  | zero => simp [syrOdd_zero_36a]
  | succ k ih =>
    rw [syrOdd_succ_36a]
    calc syr (syrOdd x k) ≤ 2 * syrOdd x k := syr_le_two_mul_36a (syrOdd_odd_36a hx k)
      _ ≤ 2 * (2 ^ k * x) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) * x := by rw [pow_succ']; ring

private theorem syrValSum_zero_36a (x : ℕ) : syrValSum x 0 = 0 := rfl

private theorem syrValSum_succ_36a (x k : ℕ) :
    syrValSum x (k + 1) = syrValSum x k + syrVal (syrOdd x k) := by
  induction k generalizing x with
  | zero => simp [syrValSum, syrCValSum, syrOdd_zero_36a]
  | succ k ih =>
    change syrVal x + syrValSum (syr x) (k + 1) = (syrVal x + syrValSum (syr x) k) + syrVal (syrOdd x (k + 1))
    rw [ih (syr x), Nat.add_assoc]
    rfl

private theorem syrValSum_one_36a (x : ℕ) : syrValSum x 1 = syrVal x := by
  simpa [syrValSum_zero_36a, syrOdd_zero_36a] using syrValSum_succ_36a x 0

private theorem syrValSum_add_36a (x a b : ℕ) :
    syrValSum x (a + b) = syrValSum x a + syrValSum (syrOdd x a) b := by
  induction b with
  | zero => simp [syrValSum_zero_36a]
  | succ b ih =>
    rw [← Nat.add_assoc, syrValSum_succ_36a, syrValSum_succ_36a, syrOdd_add_36a, ih, Nat.add_assoc]

private theorem three_pow_mul_le_two_pow_mul_syrOdd_36a (x k : ℕ) :
    3 ^ k * x ≤ 2 ^ syrValSum x k * syrOdd x k := by
  induction k with
  | zero => simp [syrValSum_zero_36a, syrOdd_zero_36a]
  | succ k ih =>
    rw [pow_succ', syrValSum_succ_36a, pow_add, syrOdd_succ_36a]
    have hsp := (syr_spec_36a (syrOdd x k)).1
    calc 3 * 3 ^ k * x = 3 * (3 ^ k * x) := by ring
      _ ≤ 3 * (2 ^ syrValSum x k * syrOdd x k) := Nat.mul_le_mul_left 3 ih
      _ = 2 ^ syrValSum x k * (3 * syrOdd x k) := by ring
      _ ≤ 2 ^ syrValSum x k * (3 * syrOdd x k + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ = 2 ^ syrValSum x k * (2 ^ syrVal (syrOdd x k) * syr (syrOdd x k)) := by rw [← hsp]
      _ = 2 ^ syrValSum x k * 2 ^ syrVal (syrOdd x k) * syr (syrOdd x k) := by ring

private theorem rDiscProd_div_eq_36a {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    rDiscProd x k / (x : ℝ) = ((3 : ℝ) ^ k / (2 : ℝ) ^ syrValSum x k) / (syrOdd x k : ℝ) := by
  induction k with
  | zero => simp [rDiscProd, syrValSum_zero_36a, syrOdd_zero_36a]
  | succ k ih =>
    have hsucc : rDiscProd x (k + 1) = rDiscProd x k * rDisc (syrOdd x k) := by
      simp [rDiscProd, Finset.prod_range_succ]
    rw [hsucc, mul_div_right_comm, ih, syrValSum_succ_36a, syrOdd_succ_36a, pow_succ, pow_add]
    have hrat := rDisc_ratio_eq (syrOdd_odd_36a hx k) rfl
    calc ((3 : ℝ) ^ k / (2 : ℝ) ^ syrValSum x k) / (syrOdd x k : ℝ) * rDisc (syrOdd x k)
        = ((3 : ℝ) ^ k / (2 : ℝ) ^ syrValSum x k) * (rDisc (syrOdd x k) * (1 / (syrOdd x k : ℝ))) := by ring
      _ = ((3 : ℝ) ^ k / (2 : ℝ) ^ syrValSum x k) *
            ((3 / (2 : ℝ) ^ syrVal (syrOdd x k)) * (1 / (syr (syrOdd x k) : ℝ))) := by rw [hrat]
      _ = (3 : ℝ) ^ k * 3 / ((2 : ℝ) ^ syrValSum x k * (2 : ℝ) ^ syrVal (syrOdd x k)) /
            (syr (syrOdd x k) : ℝ) := by ring

private theorem syrOdd_injective_of_divergent_36a {x : ℕ} (hx : x % 2 = 1) (hdiv : IsDivergentOrbit x) :
    Function.Injective (syrOdd x) := by
  intro a b hab
  by_contra hne
  have hper : ∃ t₀ P : ℕ, 0 < P ∧ syrOdd x (t₀ + P) = syrOdd x t₀ := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨a, b - a, by omega, by rw [Nat.add_sub_cancel' hlt.le]; exact hab.symm⟩
    · exact ⟨b, a - b, by omega, by rw [Nat.add_sub_cancel' hgt.le]; exact hab⟩
  rcases hper with ⟨t₀, P, hP, hpeq⟩
  have hrep : ∀ m : ℕ, syrOdd x (t₀ + m * P) = syrOdd x t₀ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, syrOdd_add_36a, ih, ← syrOdd_add_36a, hpeq]
  obtain ⟨K₀, hK₀⟩ := (divergent_syrIter_tendsto_atTop.2.1 x hx hdiv).1 (syrOdd x t₀)
  have hge : K₀ ≤ t₀ + K₀ * P := by nlinarith
  have hlt := hK₀ (t₀ + K₀ * P) hge
  rw [hrep K₀] at hlt
  omega

theorem inDivComp_syrOdd_iff {B : DivComp} {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    inDivComp B x ↔ inDivComp B (syrOdd x k) := by
  refine Quotient.inductionOn B fun r => ?_
  rw [inDivComp_iff_coalesce, inDivComp_iff_coalesce]
  constructor
  · rintro ⟨_, a, b, hab⟩
    refine ⟨syrOdd_odd_36a hx k, a, b + k, ?_⟩
    rw [← syrOdd_add_36a, Nat.add_comm k a, syrOdd_add_36a, hab, ← syrOdd_add_36a]
  · rintro ⟨_, a, b, hab⟩
    refine ⟨hx, k + a, b, ?_⟩
    rw [syrOdd_add_36a, hab]

theorem inDivComp_syr_iff {B : DivComp} {x : ℕ} (hx : x % 2 = 1) :
    inDivComp B x ↔ inDivComp B (syr x) := by
  simpa [syrOdd_one_eq_syr_36a] using inDivComp_syrOdd_iff (B := B) hx 1

/-- Canonical odd-integer component weight `w_B(x) = 1_{x ∈ B} * R_∞(x) / x`. -/
noncomputable def divWeight (B : DivComp) (x : ℕ) : ℝ :=
  if inDivComp B x then rDiscInf x / (x : ℝ) else 0

/-- Full positive-integer membership in the Collatz component `B : DivComp`. -/
def inFullDivComp (B : DivComp) (n : ℕ) : Prop :=
  0 < n ∧ inDivComp B (n / 2 ^ twoVal n)

/-- Canonical full-`ℕ` divergent-component witness `f_B(2^k x) = 2^{-k} w_B(x)` (`n > 0`). -/
noncomputable def divWitness (B : DivComp) (n : ℕ) : ℝ :=
  if 0 < n then (1 / (2 : ℝ) ^ twoVal n) * divWeight B (n / 2 ^ twoVal n) else 0

theorem divWeight_nonneg (B : DivComp) (x : ℕ) : 0 ≤ divWeight B x := by
  unfold divWeight
  split_ifs
  · exact div_nonneg (rDiscInf_nonneg x) (Nat.cast_nonneg x)
  · exact le_rfl

theorem divWeight_pos {B : DivComp} {x : ℕ} (hx : inDivComp B x) : 0 < divWeight B x := by
  unfold divWeight
  simp only [hx, ↓reduceIte]
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by have := hx.1.1; omega)
  exact div_pos (rDiscInf_pos_of_divergent hx.1.1 hx.1.2) hx_pos

theorem divWeight_le_inv (B : DivComp) (x : ℕ) : divWeight B x ≤ 1 / (x : ℝ) := by
  unfold divWeight
  split_ifs with hx
  · exact div_le_div_of_nonneg_right (rDiscInf_le_one x) (Nat.cast_nonneg x)
  · positivity

theorem divWeight_step (B : DivComp) {x : ℕ} (hx : x % 2 = 1) :
    divWeight B x = (3 / (2 : ℝ) ^ syrVal x) * divWeight B (syr x) := by
  by_cases hin : inDivComp B x
  · have hin' : inDivComp B (syr x) := (inDivComp_syr_iff hx).mp hin
    unfold divWeight
    simp only [hin, hin', ↓reduceIte]
    have hinf : rDiscInf x = rDisc x * rDiscInf (syr x) := by
      have h1 := rDiscInf_eq_rDiscProd_mul x 1
      simpa [rDiscProd, syrOdd_one_eq_syr_36a, syrOdd_zero_36a] using h1
    rw [hinf]
    have hrat := rDisc_ratio_eq hx rfl
    calc rDisc x * rDiscInf (syr x) / (x : ℝ)
        = rDiscInf (syr x) * (rDisc x * (1 / (x : ℝ))) := by ring
      _ = rDiscInf (syr x) * ((3 / (2 : ℝ) ^ syrVal x) * (1 / (syr x : ℝ))) := by rw [hrat]
      _ = 3 / (2 : ℝ) ^ syrVal x * (rDiscInf (syr x) / (syr x : ℝ)) := by ring
  · have hin' : ¬ inDivComp B (syr x) := fun h => hin ((inDivComp_syr_iff hx).mpr h)
    simp [divWeight, hin, hin']

theorem divWeight_iter (B : DivComp) {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    divWeight B x = ((3 : ℝ) ^ k / (2 : ℝ) ^ syrValSum x k) * divWeight B (syrOdd x k) := by
  induction k with
  | zero => simp [syrValSum_zero_36a, syrOdd_zero_36a]
  | succ k ih =>
    rw [syrValSum_succ_36a, syrOdd_succ_36a, pow_succ, pow_add, ih]
    rw [divWeight_step B (syrOdd_odd_36a hx k)]
    ring

theorem divWitness_of_odd (B : DivComp) {x : ℕ} (hx : x % 2 = 1) :
    divWitness B x = divWeight B x := by
  unfold divWitness
  have hx_pos : 0 < x := by omega
  simp [hx_pos, twoVal_of_odd_36a hx]

theorem divWitness_nonneg (B : DivComp) (n : ℕ) : 0 ≤ divWitness B n := by
  unfold divWitness
  split_ifs
  · exact mul_nonneg (by positivity) (divWeight_nonneg B _)
  · exact le_rfl

theorem divWitness_le_inv (B : DivComp) (n : ℕ) : divWitness B n ≤ 1 / (n : ℝ) := by
  unfold divWitness
  split_ifs with hn
  · have hsp := (twoVal_spec_36a hn).1
    have hle := divWeight_le_inv B (n / 2 ^ twoVal n)
    calc (1 / (2 : ℝ) ^ twoVal n) * divWeight B (n / 2 ^ twoVal n)
        ≤ (1 / (2 : ℝ) ^ twoVal n) * (1 / ((n / 2 ^ twoVal n : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 / (((2 ^ twoVal n * (n / 2 ^ twoVal n) : ℕ) : ℝ)) := by
          push_cast; rw [one_div_mul_one_div]
      _ = 1 / (n : ℝ) := by rw [hsp]
  · positivity

theorem divWitness_zero_of_not_inFullDivComp (B : DivComp) {n : ℕ} (hn : ¬ inFullDivComp B n) :
    divWitness B n = 0 := by
  unfold divWitness
  split_ifs with hpos
  · have hnot : ¬ inDivComp B (n / 2 ^ twoVal n) := fun h => hn ⟨hpos, h⟩
    simp [divWeight, hnot]
  · rfl

theorem divWitness_spec (B : DivComp) :
    (∀ n : ℕ, 0 ≤ divWitness B n ∧ divWitness B n ≤ 1 / (n : ℝ)) ∧
    (∀ r : ℕ, 1 ≤ r → 2 * divWitness B (2 * r) = divWitness B r) ∧
    (∀ r : ℕ, 1 ≤ r → 2 * divWitness B (2 * r - 1) = 3 * divWitness B (3 * r - 1)) ∧
    (∀ x : ℕ, x % 2 = 1 → divWitness B x = divWeight B x) := by
  refine ⟨fun n => ⟨divWitness_nonneg B n, divWitness_le_inv B n⟩, ?_, ?_, fun x hx => divWitness_of_odd B hx⟩
  · intro r hr
    unfold divWitness
    have h2r : 0 < 2 * r := by omega
    have hr0 : 0 < r := by omega
    simp only [h2r, hr0, ↓reduceIte, twoVal_two_mul_36a hr0, pow_succ']
    have hdiv : 2 * r / (2 * 2 ^ twoVal r) = r / 2 ^ twoVal r :=
      Nat.mul_div_mul_left r (2 ^ twoVal r) (by decide)
    rw [hdiv]
    ring
  · intro r hr
    set x := 2 * r - 1
    have hx_odd : x % 2 = 1 := by omega
    have h3x : 3 * x + 1 = 2 * (3 * r - 1) := by omega
    have hsp := (syr_spec_36a x).1
    have hhv := syrVal_pos_36a hx_odd
    obtain ⟨a, ha⟩ : ∃ a, syrVal x = a + 1 := ⟨syrVal x - 1, by omega⟩
    have h2a : 2 ^ a * syr x = 3 * r - 1 := by
      rw [ha, pow_succ', mul_assoc] at hsp
      omega
    have hu := twoVal_unique_36a (syr_spec_36a x).2 h2a
    rw [divWitness_of_odd B hx_odd, divWeight_step B hx_odd, ha]
    unfold divWitness
    have h3r_pos : 0 < 3 * r - 1 := by omega
    simp only [h3r_pos, ↓reduceIte, hu.1, hu.2, pow_succ']
    ring

theorem divWeight_le_divWitness (B : DivComp) (x : ℕ) : divWeight B x ≤ divWitness B x := by
  by_cases hx : x % 2 = 1
  · rw [divWitness_of_odd B hx]
  · have h0 : divWeight B x = 0 := by
      unfold divWeight
      have hnot : ¬ inDivComp B x := fun h => hx h.1.1
      simp [hnot]
    rw [h0]
    exact divWitness_nonneg B x

/-- Exact `k`-step backward-fiber mass identity:
`∑'_{x odd, U^k x = y} w_B(x) = w_B(y) * ρ_k(y)` for every `y ∈ B` and every `k : ℕ`. -/
theorem divWeight_backward_fiber_hasSum (B : DivComp) {y : ℕ} (hy : inDivComp B y) (k : ℕ) :
    HasSum (fun x : ℕ => if x % 2 = 1 ∧ syrOdd x k = y then divWeight B x else 0)
      (divWeight B y * syrDensity k y) := by
  have hbase := (syrRecip_eq_tsum_preimages k hy.1.1).mul_left (rDiscInf y)
  have hrhs : rDiscInf y * (syrDensity k y / (y : ℝ)) = divWeight B y * syrDensity k y := by
    unfold divWeight; simp only [hy, ↓reduceIte]; ring
  rw [hrhs] at hbase
  refine hbase.congr_fun fun x => ?_
  split_ifs with hx
  · have hxin : inDivComp B x := (inDivComp_syrOdd_iff hx.1 k).mpr (hx.2.symm ▸ hy)
    unfold divWeight
    simp only [hxin, ↓reduceIte]
    have hmul : rDiscInf x = rDiscProd x k * rDiscInf y := by
      rw [← hx.2]; exact rDiscInf_eq_rDiscProd_mul x k
    rw [hmul]; ring
  · ring

end CoreWitness

/-! ## Section 1: Pillar 1 — Non-Summability, Positive Lower Logarithmic Density, Exact `ℓ²(n^α)` Threshold, & Escape-Defect Bridge -/

section Pillar1LogDensityAndWeightedL2

/-- **Pillar 1.1 (`divergent_witness_not_summable`):**
For every hypothetical divergent component `B : DivComp`, neither the odd canonical witness
`divWeight B` nor the full witness `divWitness B` is summable (`f_B ∉ ℓ¹`). -/
theorem divergent_witness_not_summable (B : DivComp) :
    ¬ Summable (divWeight B) ∧ ¬ Summable (divWitness B) := by
  suffices hodd : ¬ Summable (divWeight B) by
    refine ⟨hodd, fun hfull => hodd ?_⟩
    exact hfull.of_nonneg_of_le (divWeight_nonneg B) (divWeight_le_divWitness B)
  intro hsum
  set r := (Quotient.out B).1
  have hr_odd : r % 2 = 1 := (Quotient.out B).2.1
  have hr_in : inDivComp B r := ⟨(Quotient.out B).2, Quotient.out_eq B⟩
  set y₁ := syr r
  have hy₁_in : inDivComp B y₁ := (inDivComp_syr_iff hr_odd).mp hr_in
  have hy₁_odd : y₁ % 2 = 1 := hy₁_in.1.1
  have hy₁_div : IsDivergentOrbit y₁ := hy₁_in.1.2
  have hy₁_n3 : ¬ 3 ∣ y₁ := syr_not_dvd_three_36a r
  obtain ⟨β, hβ_pos, hβ_floor⟩ := syracuse_density_uniform_unit_floor
  have hw_pos : 0 < divWeight B y₁ := divWeight_pos hy₁_in
  have hc_pos : 0 < divWeight B y₁ * β := mul_pos hw_pos hβ_pos
  -- Each generation `k ≥ 1` has `divWeight B` mass at least `divWeight B y₁ * β`
  have hgen_ge : ∀ k : ℕ, 1 ≤ k →
      divWeight B y₁ * β ≤ ∑' x : ℕ, if x % 2 = 1 ∧ syrOdd x k = y₁ then divWeight B x else 0 := by
    intro k hk
    rw [(divWeight_backward_fiber_hasSum B hy₁_in k).tsum_eq]
    have hmod_n3 : ¬ 3 ∣ (y₁ : ZMod (3 ^ k)).val := by
      rw [ZMod.val_natCast]
      have hd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
      exact fun h => hy₁_n3 ((Nat.dvd_mod_iff hd).mp h)
    exact mul_le_mul_of_nonneg_left (hβ_floor k hk (y₁ : ZMod (3 ^ k)) hmod_n3) hw_pos.le
  -- Disjointness of inverse generations `G_k`
  have hdisj : ∀ x k₁ k₂ : ℕ, syrOdd x k₁ = y₁ → syrOdd x k₂ = y₁ → k₁ = k₂ := by
    intro x k₁ k₂ h1 h2
    by_contra hne
    have hinj := syrOdd_injective_of_divergent_36a hy₁_odd hy₁_div
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have heq : syrOdd y₁ (k₂ - k₁) = syrOdd y₁ 0 := by
        calc syrOdd y₁ (k₂ - k₁) = syrOdd (syrOdd x k₁) (k₂ - k₁) := by rw [h1]
          _ = syrOdd x (k₁ + (k₂ - k₁)) := (syrOdd_add_36a x k₁ _).symm
          _ = syrOdd x k₂ := by rw [Nat.add_sub_cancel' hlt.le]
          _ = syrOdd y₁ 0 := by rw [syrOdd_zero_36a, h2]
      have := hinj heq; omega
    · have heq : syrOdd y₁ (k₁ - k₂) = syrOdd y₁ 0 := by
        calc syrOdd y₁ (k₁ - k₂) = syrOdd (syrOdd x k₂) (k₁ - k₂) := by rw [h2]
          _ = syrOdd x (k₂ + (k₁ - k₂)) := (syrOdd_add_36a x k₂ _).symm
          _ = syrOdd x k₁ := by rw [Nat.add_sub_cancel' hgt.le]
          _ = syrOdd y₁ 0 := by rw [syrOdd_zero_36a, h1]
      have := hinj heq; omega
  -- Sum over `M` disjoint generations `k ∈ Icc 1 M` contradicts finiteness of `∑' x, divWeight B x`
  obtain ⟨M, hM⟩ := exists_nat_gt ((∑' x : ℕ, divWeight B x) / (divWeight B y₁ * β))
  have hsum_M : ∀ k ∈ Finset.Icc 1 M,
      Summable (fun x : ℕ => if x % 2 = 1 ∧ syrOdd x k = y₁ then divWeight B x else 0) :=
    fun k _ => (divWeight_backward_fiber_hasSum B hy₁_in k).summable
  have hle_tot : (M : ℝ) * (divWeight B y₁ * β) ≤ ∑' x : ℕ, divWeight B x := by
    calc (M : ℝ) * (divWeight B y₁ * β)
        = ∑ _k ∈ Finset.Icc 1 M, (divWeight B y₁ * β) := by simp
      _ ≤ ∑ k ∈ Finset.Icc 1 M,
            ∑' x : ℕ, if x % 2 = 1 ∧ syrOdd x k = y₁ then divWeight B x else 0 :=
          Finset.sum_le_sum fun k hk => hgen_ge k (Finset.mem_Icc.mp hk).1
      _ = ∑' x : ℕ, ∑ k ∈ Finset.Icc 1 M,
            if x % 2 = 1 ∧ syrOdd x k = y₁ then divWeight B x else 0 :=
          (Summable.tsum_finsetSum hsum_M).symm
      _ ≤ ∑' x : ℕ, divWeight B x := by
          refine (summable_sum hsum_M).tsum_le_tsum (fun x => ?_) hsum
          by_cases hex : ∃ k ∈ Finset.Icc 1 M, x % 2 = 1 ∧ syrOdd x k = y₁
          · rcases hex with ⟨k₀, hk₀, hxk₀⟩
            rw [Finset.sum_eq_single k₀]
            · simp [hxk₀]
            · intro k _ hne
              split_ifs with h
              · exfalso; exact hne (hdisj x k k₀ h.2 hxk₀.2)
              · rfl
            · intro hnot; exact False.elim (hnot hk₀)
          · push Not at hex
            have h0 : ∑ k ∈ Finset.Icc 1 M,
                (if x % 2 = 1 ∧ syrOdd x k = y₁ then divWeight B x else 0) = 0 :=
              Finset.sum_eq_zero fun k hk => by
                split_ifs with h
                · exact False.elim (hex k hk h.1 h.2)
                · rfl
            rw [h0]; exact divWeight_nonneg B x
  have hgt : ∑' x : ℕ, divWeight B x < (M : ℝ) * (divWeight B y₁ * β) := by
    exact (div_lt_iff₀ hc_pos).mp hM
  linarith

/-- One-step tilted geometric bound: `∑'_{z odd, syr z = y} 3 * (3/4)^{syrVal z} ≤ 9`. -/
private theorem syr_tilted_one_step_bound_36a (y : ℕ) :
    Summable (fun z : ℕ => if z % 2 = 1 ∧ syr z = y then (3 : ℝ) * (3 / 4 : ℝ) ^ syrVal z else 0) ∧
    (∑' z : ℕ, if z % 2 = 1 ∧ syr z = y then (3 : ℝ) * (3 / 4 : ℝ) ^ syrVal z else 0) ≤ 9 := by
  have hgeom : HasSum (fun a : ℕ => (3 : ℝ) * (3 / 4 : ℝ) ^ (a + 1)) 9 := by
    have h1 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
    have h2 := h1.mul_left ((3 : ℝ) * (3 / 4 : ℝ))
    have hrhs : (3 : ℝ) * (3 / 4 : ℝ) * (1 - 3 / 4 : ℝ)⁻¹ = 9 := by norm_num
    rw [hrhs] at h2
    refine h2.congr_fun fun a => ?_
    rw [pow_succ']; ring
  -- Inject `{z | z % 2 = 1 ∧ syr z = y}` into `ℕ` via `z ↦ syrVal z - 1`
  have hpart : ∀ K : ℕ,
      ∑ z ∈ Finset.range K, (if z % 2 = 1 ∧ syr z = y then (3 : ℝ) * (3 / 4 : ℝ) ^ syrVal z else 0) ≤ 9 := by
    intro K
    set S := (Finset.range K).filter (fun z => z % 2 = 1 ∧ syr z = y)
    have hrew : ∑ z ∈ Finset.range K, (if z % 2 = 1 ∧ syr z = y then (3 : ℝ) * (3 / 4 : ℝ) ^ syrVal z else 0) =
        ∑ z ∈ S, (3 : ℝ) * (3 / 4 : ℝ) ^ ((syrVal z - 1) + 1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs with hz
      · have hv := syrVal_pos_36a hz.1
        rw [Nat.sub_add_cancel hv]
      · rfl
    rw [hrew]
    have hinj : Set.InjOn (fun z : ℕ => syrVal z - 1) (S : Set ℕ) := by
      intro z₁ hz₁ z₂ hz₂ heq
      simp only [Finset.mem_coe, S, Finset.mem_filter] at hz₁ hz₂
      have hv1 := syrVal_pos_36a hz₁.2.1
      have hv2 := syrVal_pos_36a hz₂.2.1
      dsimp only at heq
      have hval : syrVal z₁ = syrVal z₂ := by omega
      have h1 := (syr_spec_36a z₁).1
      have h2 := (syr_spec_36a z₂).1
      rw [hz₁.2.2] at h1; rw [hz₂.2.2, ← hval] at h2
      omega
    rw [← Finset.sum_image hinj (f := fun a => (3 : ℝ) * (3 / 4 : ℝ) ^ (a + 1))]
    exact (hgeom.summable.sum_le_tsum _ fun _ _ => by positivity).trans_eq hgeom.tsum_eq
  have hnn : ∀ z : ℕ, 0 ≤ if z % 2 = 1 ∧ syr z = y then (3 : ℝ) * (3 / 4 : ℝ) ^ syrVal z else 0 :=
    fun z => by split_ifs <;> positivity
  have hs := summable_of_sum_range_le hnn hpart
  exact ⟨hs, hs.tsum_le_of_sum_range_le hpart⟩

/-- Unconditional `k`-step tilted exponential moment bound:
`∑'_{x odd, U^k x = y} 3^k * (3 / 4)^{S_k(x)} ≤ 9^k` for EVERY `k, y : ℕ`. -/
private theorem syr_tilted_preimage_bound_36a (k : ℕ) :
    ∀ y : ℕ,
      Summable (fun x : ℕ =>
        if x % 2 = 1 ∧ syrOdd x k = y then (3 : ℝ) ^ k * (3 / 4 : ℝ) ^ syrValSum x k else 0) ∧
      (∑' x : ℕ,
        if x % 2 = 1 ∧ syrOdd x k = y then (3 : ℝ) ^ k * (3 / 4 : ℝ) ^ syrValSum x k else 0) ≤
        (9 : ℝ) ^ k := by
  induction k with
  | zero =>
    intro y
    by_cases hy : y % 2 = 1
    · have hs : HasSum (fun x : ℕ =>
          if x % 2 = 1 ∧ syrOdd x 0 = y then (3 : ℝ) ^ 0 * (3 / 4 : ℝ) ^ syrValSum x 0 else 0) 1 := by
        refine (hasSum_ite_eq y (1 : ℝ)).congr_fun fun x => ?_
        by_cases hxy : x = y
        · subst hxy; simp [hy, syrOdd_zero_36a, syrValSum_zero_36a]
        · simp [syrOdd_zero_36a, hxy]
      exact ⟨hs.summable, by rw [hs.tsum_eq, pow_zero]⟩
    · have h0 : (fun x : ℕ =>
          if x % 2 = 1 ∧ syrOdd x 0 = y then (3 : ℝ) ^ 0 * (3 / 4 : ℝ) ^ syrValSum x 0 else 0) = fun _ => 0 := by
        funext x; split_ifs with h
        · exfalso; exact hy (h.2 ▸ h.1)
        · rfl
      rw [h0]; exact ⟨summable_zero, by simp⟩
  | succ k ih =>
    intro y
    have hstep := syr_tilted_one_step_bound_36a y
    have hnn : ∀ x : ℕ, 0 ≤ if x % 2 = 1 ∧ syrOdd x (k + 1) = y then
        (3 : ℝ) ^ (k + 1) * (3 / 4 : ℝ) ^ syrValSum x (k + 1) else 0 :=
      fun x => by split_ifs <;> positivity
    have hpart : ∀ K : ℕ,
        ∑ x ∈ Finset.range K,
          (if x % 2 = 1 ∧ syrOdd x (k + 1) = y then (3 : ℝ) ^ (k + 1) * (3 / 4 : ℝ) ^ syrValSum x (k + 1) else 0) ≤
          (9 : ℝ) ^ (k + 1) := by
      intro K
      set M := 2 ^ k * K + 1
      have hdecomp : ∑ x ∈ Finset.range K,
            (if x % 2 = 1 ∧ syrOdd x (k + 1) = y then (3 : ℝ) ^ (k + 1) * (3 / 4 : ℝ) ^ syrValSum x (k + 1) else 0) =
          ∑ z ∈ Finset.range M, ∑ x ∈ Finset.range K,
            if x % 2 = 1 ∧ syrOdd x k = z ∧ syr z = y then
              ((3 : ℝ) * (3 / 4 : ℝ) ^ syrVal z) * ((3 : ℝ) ^ k * (3 / 4 : ℝ) ^ syrValSum x k) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x hx => ?_
        by_cases hxo : x % 2 = 1
        · have hltM : syrOdd x k < M := by
            rw [Finset.mem_range] at hx
            have h1 := syrOdd_le_two_pow_mul_36a hxo k
            have h2 : 0 < 2 ^ k := by positivity
            dsimp only [M]; nlinarith
          rw [Finset.sum_eq_single (syrOdd x k)]
          · rw [syrOdd_succ_36a, syrValSum_succ_36a, pow_succ, pow_add]
            simp only [hxo, true_and]
            split_ifs <;> ring
          · intro z _ hne; simp [Ne.symm hne]
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hltM))
        · simp [hxo]
      rw [hdecomp]
      have hinner : ∀ z ∈ Finset.range M,
          ∑ x ∈ Finset.range K,
            (if x % 2 = 1 ∧ syrOdd x k = z ∧ syr z = y then
              ((3 : ℝ) * (3 / 4 : ℝ) ^ syrVal z) * ((3 : ℝ) ^ k * (3 / 4 : ℝ) ^ syrValSum x k) else 0) ≤
          (if z % 2 = 1 ∧ syr z = y then (3 : ℝ) * (3 / 4 : ℝ) ^ syrVal z else 0) * (9 : ℝ) ^ k := by
        intro z _
        by_cases hz : z % 2 = 1 ∧ syr z = y
        · have hfac : ∑ x ∈ Finset.range K,
                (if x % 2 = 1 ∧ syrOdd x k = z ∧ syr z = y then
                  ((3 : ℝ) * (3 / 4 : ℝ) ^ syrVal z) * ((3 : ℝ) ^ k * (3 / 4 : ℝ) ^ syrValSum x k) else 0) =
              ((3 : ℝ) * (3 / 4 : ℝ) ^ syrVal z) *
                ∑ x ∈ Finset.range K,
                  if x % 2 = 1 ∧ syrOdd x k = z then (3 : ℝ) ^ k * (3 / 4 : ℝ) ^ syrValSum x k else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [hz.2]
          rw [hfac]
          simp only [hz, and_self, ↓reduceIte]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact ((ih z).1.sum_le_tsum (Finset.range K) fun _ _ => by split_ifs <;> positivity).trans (ih z).2
        · simp only [hz, ↓reduceIte, zero_mul]
          have h0 : ∑ x ∈ Finset.range K,
              (if x % 2 = 1 ∧ syrOdd x k = z ∧ syr z = y then
                ((3 : ℝ) * (3 / 4 : ℝ) ^ syrVal z) * ((3 : ℝ) ^ k * (3 / 4 : ℝ) ^ syrValSum x k) else 0) = 0 :=
            Finset.sum_eq_zero fun x _ => by
              split_ifs with h
              · exfalso; exact hz ⟨h.2.1 ▸ syrOdd_odd_36a h.1 k, h.2.2⟩
              · rfl
          rw [h0]
      calc ∑ z ∈ Finset.range M, _
          ≤ ∑ z ∈ Finset.range M,
              (if z % 2 = 1 ∧ syr z = y then (3 : ℝ) * (3 / 4 : ℝ) ^ syrVal z else 0) * (9 : ℝ) ^ k :=
            Finset.sum_le_sum hinner
        _ = (∑ z ∈ Finset.range M,
              if z % 2 = 1 ∧ syr z = y then (3 : ℝ) * (3 / 4 : ℝ) ^ syrVal z else 0) * (9 : ℝ) ^ k :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 9 * (9 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right
              ((hstep.1.sum_le_tsum (Finset.range M) fun _ _ => by split_ifs <;> positivity).trans hstep.2)
              (by positivity)
        _ = (9 : ℝ) ^ (k + 1) := by rw [pow_succ']
    have hs := summable_of_sum_range_le hnn hpart
    exact ⟨hs, hs.tsum_le_of_sum_range_le hpart⟩

/-- Uniform truncated-generation mass floor: for every `B : DivComp` there exist `y₁ ∈ B`, `c₀ > 0`,
and `M₀ ≥ 1` such that EVERY inverse generation `G_k = {x odd | U^k x = y₁}` (`k ≥ 1`) retains
at least `c₀` of `divWeight B` mass inside `x ∈ [1, M₀ * 64^k]`. -/
private theorem divWeight_generation_truncated_floor_36a (B : DivComp) :
    ∃ y₁ : ℕ, inDivComp B y₁ ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ M₀ : ℕ, 1 ≤ M₀ ∧
      ∀ k : ℕ, 1 ≤ k →
        c₀ ≤ ∑ x ∈ Finset.Icc 1 (M₀ * 64 ^ k),
          if x % 2 = 1 ∧ syrOdd x k = y₁ then divWeight B x else 0 := by
  set r := (Quotient.out B).1
  have hr_odd : r % 2 = 1 := (Quotient.out B).2.1
  have hr_in : inDivComp B r := ⟨(Quotient.out B).2, Quotient.out_eq B⟩
  set y₁ := syr r
  have hy₁_in : inDivComp B y₁ := (inDivComp_syr_iff hr_odd).mp hr_in
  have hy₁_n3 : ¬ 3 ∣ y₁ := syr_not_dvd_three_36a r
  have hw_pos : 0 < divWeight B y₁ := divWeight_pos hy₁_in
  obtain ⟨β, hβ_pos, hβ_floor⟩ := syracuse_density_uniform_unit_floor
  -- Pick `L₀` so `(2 / 3)^L₀ ≤ β / 2`
  have h23 : Tendsto (fun L : ℕ => (2 / 3 : ℝ) ^ L) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨L₀, hL₀⟩ := (tendsto_order.mp h23).2 (β / 2) (by linarith) |>.exists
  set M₀ : ℕ := 2 ^ L₀ * y₁
  have hM₀_pos : 1 ≤ M₀ := by
    have hy₁_pos : 1 ≤ y₁ := by have := hy₁_in.1.1; omega
    have h2pos : 1 ≤ 2 ^ L₀ := Nat.one_le_pow L₀ 2 (by decide)
    dsimp only [M₀]; nlinarith
  refine ⟨y₁, hy₁_in, divWeight B y₁ * (β / 2), by positivity, M₀, hM₀_pos, fun k hk => ?_⟩
  -- Rewrite total fiber mass `∑' x, 1_{G_k} w(x) = w(y₁) * ρ_k(y₁) ≥ w(y₁) * β`
  have hfib := divWeight_backward_fiber_hasSum B hy₁_in k
  have hrho_ge : β ≤ syrDensity k y₁ := by
    have hmod_n3 : ¬ 3 ∣ (y₁ : ZMod (3 ^ k)).val := by
      rw [ZMod.val_natCast]
      have hd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
      exact fun h => hy₁_n3 ((Nat.dvd_mod_iff hd).mp h)
    exact hβ_floor k hk (y₁ : ZMod (3 ^ k)) hmod_n3
  -- Bound the tail `{x ∈ G_k | 6 * k + L₀ ≤ syrValSum x k}` via Markov + tilted bound `≤ 9^k`
  have htail_le :
      Summable (fun x : ℕ =>
        if x % 2 = 1 ∧ syrOdd x k = y₁ ∧ 6 * k + L₀ ≤ syrValSum x k then divWeight B x else 0) ∧
      (∑' x : ℕ,
        if x % 2 = 1 ∧ syrOdd x k = y₁ ∧ 6 * k + L₀ ≤ syrValSum x k then divWeight B x else 0) ≤
        divWeight B y₁ * (β / 2) := by
    have htilt := syr_tilted_preimage_bound_36a k y₁
    have hmaj_sum : Summable (fun x : ℕ =>
        (divWeight B y₁ * (2 / 3 : ℝ) ^ (6 * k + L₀)) *
          (if x % 2 = 1 ∧ syrOdd x k = y₁ then (3 : ℝ) ^ k * (3 / 4 : ℝ) ^ syrValSum x k else 0)) :=
      htilt.1.mul_left _
    have hdom : ∀ x : ℕ,
        (if x % 2 = 1 ∧ syrOdd x k = y₁ ∧ 6 * k + L₀ ≤ syrValSum x k then divWeight B x else 0) ≤
        (divWeight B y₁ * (2 / 3 : ℝ) ^ (6 * k + L₀)) *
          (if x % 2 = 1 ∧ syrOdd x k = y₁ then (3 : ℝ) ^ k * (3 / 4 : ℝ) ^ syrValSum x k else 0) := by
      intro x
      split_ifs with h1 h2
      · rw [divWeight_iter B h1.1 k, h1.2.1]
        have hpow : (2 / 3 : ℝ) ^ syrValSum x k ≤ (2 / 3 : ℝ) ^ (6 * k + L₀) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) h1.2.2
        have hident : (3 : ℝ) ^ k / (2 : ℝ) ^ syrValSum x k =
            (2 / 3 : ℝ) ^ syrValSum x k * ((3 : ℝ) ^ k * (3 / 4 : ℝ) ^ syrValSum x k) := by
          rw [div_pow, div_pow]
          have h2 : (2 : ℝ) ^ syrValSum x k ≠ 0 := by positivity
          have h3 : (3 : ℝ) ^ syrValSum x k ≠ 0 := by positivity
          have h4 : (4 : ℝ) ^ syrValSum x k = (2 : ℝ) ^ syrValSum x k * (2 : ℝ) ^ syrValSum x k := by
            rw [← mul_pow]; norm_num
          rw [h4]; field_simp [h2, h3]
        rw [hident]
        nlinarith [mul_nonneg hw_pos.le (show 0 ≤ (3 : ℝ) ^ k * (3 / 4 : ℝ) ^ syrValSum x k by positivity)]
      · exfalso; exact h2 ⟨h1.1, h1.2.1⟩
      · positivity
      · simp
    have hts := hmaj_sum.of_nonneg_of_le (fun x => by split_ifs <;> [exact divWeight_nonneg B x; exact le_rfl]) hdom
    refine ⟨hts, ?_⟩
    calc ∑' x : ℕ, _
        ≤ ∑' x : ℕ, (divWeight B y₁ * (2 / 3 : ℝ) ^ (6 * k + L₀)) *
            (if x % 2 = 1 ∧ syrOdd x k = y₁ then (3 : ℝ) ^ k * (3 / 4 : ℝ) ^ syrValSum x k else 0) :=
          hts.tsum_le_tsum hdom hmaj_sum
      _ = (divWeight B y₁ * (2 / 3 : ℝ) ^ (6 * k + L₀)) *
            ∑' x : ℕ, if x % 2 = 1 ∧ syrOdd x k = y₁ then (3 : ℝ) ^ k * (3 / 4 : ℝ) ^ syrValSum x k else 0 :=
          tsum_mul_left
      _ ≤ (divWeight B y₁ * (2 / 3 : ℝ) ^ (6 * k + L₀)) * (9 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left htilt.2 (by positivity)
      _ = divWeight B y₁ * (2 / 3 : ℝ) ^ L₀ * ((64 / 81 : ℝ) ^ k) := by
          rw [pow_add, pow_mul]
          have h64 : ((2 / 3 : ℝ) ^ 6) * 9 = 64 / 81 := by norm_num
          calc divWeight B y₁ * (((2 / 3 : ℝ) ^ 6) ^ k * (2 / 3 : ℝ) ^ L₀) * (9 : ℝ) ^ k
              = divWeight B y₁ * (2 / 3 : ℝ) ^ L₀ * ((((2 / 3 : ℝ) ^ 6) * 9) ^ k) := by rw [mul_pow]; ring
            _ = divWeight B y₁ * (2 / 3 : ℝ) ^ L₀ * (64 / 81 : ℝ) ^ k := by rw [h64]
      _ ≤ divWeight B y₁ * (2 / 3 : ℝ) ^ L₀ * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_one₀ (by norm_num) (by norm_num)
      _ ≤ divWeight B y₁ * (β / 2) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hL₀.le hw_pos.le
  -- Every `x ∈ G_k` with `syrValSum x k < 6 * k + L₀` lies in `Finset.Icc 1 (M₀ * 64^k)`!
  have hhead_le :
      (∑' x : ℕ, if x % 2 = 1 ∧ syrOdd x k = y₁ then divWeight B x else 0) ≤
      (∑ x ∈ Finset.Icc 1 (M₀ * 64 ^ k), if x % 2 = 1 ∧ syrOdd x k = y₁ then divWeight B x else 0) +
      (∑' x : ℕ,
        if x % 2 = 1 ∧ syrOdd x k = y₁ ∧ 6 * k + L₀ ≤ syrValSum x k then divWeight B x else 0) := by
    have hfin_tsum :
        (∑ x ∈ Finset.Icc 1 (M₀ * 64 ^ k), if x % 2 = 1 ∧ syrOdd x k = y₁ then divWeight B x else 0) =
        ∑' x : ℕ, if x ∈ Finset.Icc 1 (M₀ * 64 ^ k) then
          (if x % 2 = 1 ∧ syrOdd x k = y₁ then divWeight B x else 0) else 0 := by
      rw [tsum_eq_sum (s := Finset.Icc 1 (M₀ * 64 ^ k)) (fun x hx => by simp [hx])]
      exact Finset.sum_congr rfl fun x hx => by simp [hx]
    have hfin_sum : Summable (fun x : ℕ => if x ∈ Finset.Icc 1 (M₀ * 64 ^ k) then
        (if x % 2 = 1 ∧ syrOdd x k = y₁ then divWeight B x else 0) else 0) :=
      summable_of_ne_finset_zero (s := Finset.Icc 1 (M₀ * 64 ^ k)) (fun x hx => by simp [hx])
    rw [hfin_tsum, ← hfin_sum.tsum_add htail_le.1]
    refine hfib.summable.tsum_le_tsum (fun x => ?_) (hfin_sum.add htail_le.1)
    by_cases hx : x % 2 = 1 ∧ syrOdd x k = y₁
    · by_cases hbig : 6 * k + L₀ ≤ syrValSum x k
      · simp only [hx, hbig, and_self, ↓reduceIte]
        have hnn1 : 0 ≤ if x ∈ Finset.Icc 1 (M₀ * 64 ^ k) then divWeight B x else 0 := by
          split_ifs <;> [exact divWeight_nonneg B x; exact le_rfl]
        linarith
      · have hlt : syrValSum x k ≤ 6 * k + L₀ := by omega
        have hx1 : 1 ≤ x := by omega
        have hx_le : x ≤ M₀ * 64 ^ k := by
          have h1 := three_pow_mul_le_two_pow_mul_syrOdd_36a x k
          rw [hx.2] at h1
          have h3ge : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
          have h2le : 2 ^ syrValSum x k ≤ 2 ^ (6 * k + L₀) := Nat.pow_le_pow_right (by decide) hlt
          calc x = 1 * x := (one_mul x).symm
            _ ≤ 3 ^ k * x := Nat.mul_le_mul_right x h3ge
            _ ≤ 2 ^ syrValSum x k * y₁ := h1
            _ ≤ 2 ^ (6 * k + L₀) * y₁ := Nat.mul_le_mul_right y₁ h2le
            _ = (2 ^ L₀ * y₁) * (2 ^ 6) ^ k := by rw [pow_add, pow_mul]; ring
            _ = M₀ * 64 ^ k := by norm_num [M₀]
        have hmem : x ∈ Finset.Icc 1 (M₀ * 64 ^ k) := Finset.mem_Icc.mpr ⟨hx1, hx_le⟩
        simp [hx, hbig, hmem]
    · simp only [hx, ↓reduceIte]
      have hnot : ¬ (x % 2 = 1 ∧ syrOdd x k = y₁ ∧ 6 * k + L₀ ≤ syrValSum x k) := fun h => hx ⟨h.1, h.2.1⟩
      simp [hnot]
  rw [hfib.tsum_eq] at hhead_le
  have hge_tot : divWeight B y₁ * β ≤ divWeight B y₁ * syrDensity k y₁ :=
    mul_le_mul_of_nonneg_left hrho_ge hw_pos.le
  linarith [htail_le.2]

/-- **Pillar 1.2a (`divergent_witness_log_lower_bound`):**
Every hypothetical divergent component `B : DivComp` satisfies a logarithmic lower bound
`∑_{x ∈ [1, X]} w_B(x) ≥ c_B log X - C` and `∑_{n ∈ [1, X]} f_B(n) ≥ c_B log X - C`
with `c_B > 0`. -/
theorem divergent_witness_log_lower_bound (B : DivComp) :
    ∃ c_B : ℝ, 0 < c_B ∧ ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
      c_B * Real.log (X : ℝ) - C ≤ ∑ x ∈ Finset.Icc 1 X, divWeight B x ∧
      c_B * Real.log (X : ℝ) - C ≤ ∑ n ∈ Finset.Icc 1 X, divWitness B n := by
  obtain ⟨y₁, hy₁_in, c₀, hc₀_pos, M₀, hM₀_pos, hfloor⟩ := divWeight_generation_truncated_floor_36a B
  have hlog64_pos : 0 < Real.log (64 : ℝ) := Real.log_pos (by norm_num)
  set c_B : ℝ := c₀ / Real.log (64 : ℝ)
  have hcB_pos : 0 < c_B := div_pos hc₀_pos hlog64_pos
  set C : ℝ := c_B * Real.log (64 * (M₀ : ℝ)) + c₀
  -- Disjointness of inverse generations of `y₁`
  have hdisj : ∀ x k₁ k₂ : ℕ, syrOdd x k₁ = y₁ → syrOdd x k₂ = y₁ → k₁ = k₂ := by
    intro x k₁ k₂ h1 h2
    by_contra hne
    have hinj := syrOdd_injective_of_divergent_36a hy₁_in.1.1 hy₁_in.1.2
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have heq : syrOdd y₁ (k₂ - k₁) = syrOdd y₁ 0 := by
        calc syrOdd y₁ (k₂ - k₁) = syrOdd (syrOdd x k₁) (k₂ - k₁) := by rw [h1]
          _ = syrOdd x (k₁ + (k₂ - k₁)) := (syrOdd_add_36a x k₁ _).symm
          _ = syrOdd x k₂ := by rw [Nat.add_sub_cancel' hlt.le]
          _ = syrOdd y₁ 0 := by rw [syrOdd_zero_36a, h2]
      have := hinj heq; omega
    · have heq : syrOdd y₁ (k₁ - k₂) = syrOdd y₁ 0 := by
        calc syrOdd y₁ (k₁ - k₂) = syrOdd (syrOdd x k₂) (k₁ - k₂) := by rw [h2]
          _ = syrOdd x (k₂ + (k₁ - k₂)) := (syrOdd_add_36a x k₂ _).symm
          _ = syrOdd x k₁ := by rw [Nat.add_sub_cancel' hgt.le]
          _ = syrOdd y₁ 0 := by rw [syrOdd_zero_36a, h1]
      have := hinj heq; omega
  refine ⟨c_B, hcB_pos, C, fun X hX => ?_⟩
  suffices hodd : c_B * Real.log (X : ℝ) - C ≤ ∑ x ∈ Finset.Icc 1 X, divWeight B x by
    exact ⟨hodd, hodd.trans (Finset.sum_le_sum fun n _ => divWeight_le_divWitness B n)⟩
  set K : ℕ := Nat.log 64 (X / M₀)
  by_cases hXbig : 64 * M₀ ≤ X
  · have hq_pos : 0 < X / M₀ := by
      have : 1 ≤ X / M₀ := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
      omega
    have h64K : M₀ * 64 ^ K ≤ X := by
      have h1 : 64 ^ K ≤ X / M₀ := Nat.pow_log_le_self 64 (by omega)
      calc M₀ * 64 ^ K ≤ M₀ * (X / M₀) := Nat.mul_le_mul_left M₀ h1
        _ ≤ X := Nat.mul_div_le X M₀
    -- Sum over `k ∈ Finset.Icc 1 K`: each generation sits inside `[1, X]` and they are pairwise disjoint!
    have hsum_K : (K : ℝ) * c₀ ≤ ∑ x ∈ Finset.Icc 1 X, divWeight B x := by
      calc (K : ℝ) * c₀
          = ∑ _k ∈ Finset.Icc 1 K, c₀ := by simp
        _ ≤ ∑ k ∈ Finset.Icc 1 K,
              ∑ x ∈ Finset.Icc 1 (M₀ * 64 ^ k),
                if x % 2 = 1 ∧ syrOdd x k = y₁ then divWeight B x else 0 :=
            Finset.sum_le_sum fun k hk => hfloor k (Finset.mem_Icc.mp hk).1
        _ ≤ ∑ k ∈ Finset.Icc 1 K,
              ∑ x ∈ Finset.Icc 1 X,
                if x % 2 = 1 ∧ syrOdd x k = y₁ then divWeight B x else 0 := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
            have hsub : Finset.Icc 1 (M₀ * 64 ^ k) ⊆ Finset.Icc 1 X :=
              Finset.Icc_subset_Icc_right (le_trans (Nat.mul_le_mul_left M₀ (Nat.pow_le_pow_right (by decide) hkK)) h64K)
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> [exact divWeight_nonneg B _; exact le_rfl]
        _ = ∑ x ∈ Finset.Icc 1 X, ∑ k ∈ Finset.Icc 1 K,
              if x % 2 = 1 ∧ syrOdd x k = y₁ then divWeight B x else 0 := Finset.sum_comm
        _ ≤ ∑ x ∈ Finset.Icc 1 X, divWeight B x := by
            refine Finset.sum_le_sum fun x _ => ?_
            by_cases hex : ∃ k ∈ Finset.Icc 1 K, x % 2 = 1 ∧ syrOdd x k = y₁
            · rcases hex with ⟨k₀, hk₀, hxk₀⟩
              rw [Finset.sum_eq_single k₀]
              · simp [hxk₀]
              · intro k _ hne
                split_ifs with h
                · exfalso; exact hne (hdisj x k k₀ h.2 hxk₀.2)
                · rfl
              · intro hnot; exact False.elim (hnot hk₀)
            · push Not at hex
              have h0 : ∑ k ∈ Finset.Icc 1 K,
                  (if x % 2 = 1 ∧ syrOdd x k = y₁ then divWeight B x else 0) = 0 :=
                Finset.sum_eq_zero fun k hk => by
                  split_ifs with h
                  · exact False.elim (hex k hk h.1 h.2)
                  · rfl
              rw [h0]; exact divWeight_nonneg B x
    -- Lower bound `K` via `X < M₀ * 64^(K + 1) * 64` (in fact `X / M₀ < 64^(K + 1)` so `X < M₀ * 64^(K+1) + M₀ ≤ 64 * M₀ * 64^K`)
    have hX_lt : (X : ℝ) ≤ 64 * (M₀ : ℝ) * (64 : ℝ) ^ K := by
      have hlt : X / M₀ < 64 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 64) (X / M₀)
      have hnat : X < M₀ * 64 ^ (K + 1) := by
        have hdm := Nat.div_add_mod X M₀
        have hmod := Nat.mod_lt X (by omega : 0 < M₀)
        nlinarith
      have hreal : (X : ℝ) < (M₀ : ℝ) * (64 : ℝ) ^ (K + 1) := by exact_mod_cast hnat
      rw [pow_succ'] at hreal
      linarith
    have hlog_le : Real.log (X : ℝ) ≤ Real.log (64 * (M₀ : ℝ)) + (K : ℝ) * Real.log (64 : ℝ) := by
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
      calc Real.log (X : ℝ) ≤ Real.log (64 * (M₀ : ℝ) * (64 : ℝ) ^ K) :=
            Real.log_le_log hX_pos hX_lt
        _ = Real.log (64 * (M₀ : ℝ)) + Real.log ((64 : ℝ) ^ K) :=
            Real.log_mul (by positivity) (by positivity)
        _ = Real.log (64 * (M₀ : ℝ)) + (K : ℝ) * Real.log (64 : ℝ) := by rw [Real.log_pow]
    have hK_lb : c_B * Real.log (X : ℝ) - C ≤ (K : ℝ) * c₀ := by
      have hmul := mul_le_mul_of_nonneg_left hlog_le hcB_pos.le
      have hrew : c_B * ((K : ℝ) * Real.log (64 : ℝ)) = (K : ℝ) * c₀ := by
        dsimp only [c_B]; field_simp [hlog64_pos.ne']
      dsimp only [C]
      linarith
    exact hK_lb.trans hsum_K
  · -- Small `X < 64 * M₀`: LHS is `≤ 0` while RHS is `≥ 0`
    have hX_le : (X : ℝ) ≤ 64 * (M₀ : ℝ) := by exact_mod_cast (show X ≤ 64 * M₀ by omega)
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hlog_le : Real.log (X : ℝ) ≤ Real.log (64 * (M₀ : ℝ)) := Real.log_le_log hX_pos hX_le
    have hlhs_le : c_B * Real.log (X : ℝ) - C ≤ 0 := by
      dsimp only [C]
      nlinarith [mul_le_mul_of_nonneg_left hlog_le hcB_pos.le]
    exact hlhs_le.trans (Finset.sum_nonneg fun _ _ => divWeight_nonneg B _)

/-- **Pillar 1.2b (`divergent_component_pos_lower_log_density`):**
Every hypothetical divergent component `B : DivComp` has strictly positive lower logarithmic
density, both on odd integers `inDivComp B` and on all positive integers `inFullDivComp B`. -/
theorem divergent_component_pos_lower_log_density (B : DivComp) :
    ∃ c_B : ℝ, 0 < c_B ∧ ∀ᶠ X : ℕ in atTop,
      c_B ≤ (∑ x ∈ Finset.Icc 1 X, if inDivComp B x then (1 : ℝ) / (x : ℝ) else 0) / Real.log (X : ℝ) ∧
      c_B ≤ (∑ n ∈ Finset.Icc 1 X, if inFullDivComp B n then (1 : ℝ) / (n : ℝ) else 0) / Real.log (X : ℝ) := by
  obtain ⟨c₁, hc₁_pos, C, hlb⟩ := divergent_witness_log_lower_bound B
  refine ⟨c₁ / 2, by linarith, ?_⟩
  have hlog_atTop : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbig : ∀ᶠ X : ℕ in atTop, max 1 (2 * C / c₁) < Real.log (X : ℝ) ∧ 2 ≤ X :=
    (tendsto_atTop.mp hlog_atTop (max 1 (2 * C / c₁) + 1) |>.mono fun X hX => by linarith).and
      (eventually_ge_atTop 2)
  filter_upwards [hbig] with X ⟨hlogX, hX2⟩
  have hlog_pos : 0 < Real.log (X : ℝ) := lt_of_le_of_lt (le_max_left 1 _) hlogX |>.trans' zero_lt_one |> fun _ =>
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_left 1 _) hlogX.le)
  have hC_le : C ≤ (c₁ / 2) * Real.log (X : ℝ) := by
    have h1 : 2 * C / c₁ ≤ Real.log (X : ℝ) := le_trans (le_max_right 1 _) hlogX.le
    have h2 : 2 * C ≤ Real.log (X : ℝ) * c₁ := (div_le_iff₀ hc₁_pos).mp h1
    linarith
  have hlbX := hlb X (by omega)
  have hodd_le : ∑ x ∈ Finset.Icc 1 X, divWeight B x ≤
      ∑ x ∈ Finset.Icc 1 X, if inDivComp B x then (1 : ℝ) / (x : ℝ) else 0 :=
    Finset.sum_le_sum fun x _ => by
      by_cases hx : inDivComp B x
      · simp only [hx, ↓reduceIte]; exact divWeight_le_inv B x
      · simp [divWeight, hx]
  have hfull_le : ∑ n ∈ Finset.Icc 1 X, divWitness B n ≤
      ∑ n ∈ Finset.Icc 1 X, if inFullDivComp B n then (1 : ℝ) / (n : ℝ) else 0 :=
    Finset.sum_le_sum fun n _ => by
      by_cases hn : inFullDivComp B n
      · simp only [hn, ↓reduceIte]; exact divWitness_le_inv B n
      · simp [divWitness_zero_of_not_inFullDivComp B hn, hn]
  constructor <;> rw [le_div_iff₀ hlog_pos] <;> linarith

/-- Elementary harmonic sum upper bound `∑_{k=1}^X 1/k ≤ 1 + log X`. -/
private theorem harmonic_sum_le_one_add_log_36a {X : ℕ} (hX : 1 ≤ X) :
    ∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (X : ℝ) := by
  induction X with
  | zero => omega
  | succ X ih =>
    by_cases hX0 : X = 0
    · subst hX0; simp
    · have hX1 : 1 ≤ X := by omega
      have hsplit : Finset.Icc 1 (X + 1) = insert (X + 1) (Finset.Icc 1 X) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : X + 1 ∉ Finset.Icc 1 X := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hih := ih hX1
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
      have hXp1 : (0 : ℝ) < ((X + 1 : ℕ) : ℝ) := by positivity
      have hlog_step : (1 : ℝ) / ((X + 1 : ℕ) : ℝ) ≤ Real.log ((X + 1 : ℕ) : ℝ) - Real.log (X : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hXpos hXp1)
        rw [Real.log_div hXpos.ne' hXp1.ne'] at h1
        have hsub : (X : ℝ) / ((X + 1 : ℕ) : ℝ) - 1 = - (1 / ((X + 1 : ℕ) : ℝ)) := by
          field_simp [hXp1.ne']; push_cast; ring
        linarith
      linarith

/-- Elementary Finset Cauchy–Schwarz inequality `(∑ a_i b_i)^2 ≤ (∑ a_i^2) (∑ b_i^2)`. -/
private theorem finset_cauchy_schwarz_36a {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, (a i) ^ 2) * (∑ i ∈ s, (b i) ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
      2 * ((∑ i ∈ s, (a i) ^ 2) * (∑ j ∈ s, (b j) ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
        (a i) ^ 2 * (∑ j ∈ s, (b j) ^ 2) - 2 * (a i * b i) * (∑ j ∈ s, a j * b j) +
        (b i) ^ 2 * (∑ j ∈ s, (a j) ^ 2) := fun i _ => by
      have hsq : ∀ j ∈ s, (a i * b j - a j * b i) ^ 2 =
          (a i) ^ 2 * (b j) ^ 2 - 2 * (a i * b i) * (a j * b j) + (b i) ^ 2 * (a j) ^ 2 :=
        fun j _ => by ring
      rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

/-- Critical `α = 1` logarithmic lower bound: `∑_{n=1}^X n * f_B(n)^2 ≥ c₁ * log X` eventually. -/
private theorem critical_weighted_l2_log_lower_36a (B : DivComp) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ X : ℕ in atTop,
      c₁ * Real.log (X : ℝ) ≤ ∑ n ∈ Finset.Icc 1 X, (n : ℝ) * (divWitness B n) ^ 2 := by
  obtain ⟨c_B, hcB_pos, C, hlb⟩ := divergent_witness_log_lower_bound B
  refine ⟨c_B ^ 2 / 8, by positivity, ?_⟩
  have hlog_atTop : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbig : ∀ᶠ X : ℕ in atTop, max 1 (2 * C / c_B) < Real.log (X : ℝ) ∧ 2 ≤ X :=
    (tendsto_atTop.mp hlog_atTop (max 1 (2 * C / c_B) + 1) |>.mono fun X hX => by linarith).and
      (eventually_ge_atTop 2)
  filter_upwards [hbig] with X ⟨hlogX, hX2⟩
  have hlog_ge1 : 1 ≤ Real.log (X : ℝ) := le_trans (le_max_left 1 _) hlogX.le
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hC_le : C ≤ (c_B / 2) * Real.log (X : ℝ) := by
    have h1 : 2 * C / c_B ≤ Real.log (X : ℝ) := le_trans (le_max_right 1 _) hlogX.le
    have h2 : 2 * C ≤ Real.log (X : ℝ) * c_B := (div_le_iff₀ hcB_pos).mp h1
    linarith
  have hsum_lb : (c_B / 2) * Real.log (X : ℝ) ≤ ∑ n ∈ Finset.Icc 1 X, divWitness B n := by
    linarith [(hlb X (by omega)).2]
  -- Cauchy–Schwarz with `a_n = √n * f_B(n)` and `b_n = 1 / √n`
  have hcs := finset_cauchy_schwarz_36a (Finset.Icc 1 X)
    (fun n => Real.sqrt (n : ℝ) * divWitness B n) (fun n => 1 / Real.sqrt (n : ℝ))
  have hlhs_eq : ∑ n ∈ Finset.Icc 1 X, (Real.sqrt (n : ℝ) * divWitness B n) * (1 / Real.sqrt (n : ℝ)) =
      ∑ n ∈ Finset.Icc 1 X, divWitness B n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by have := (Finset.mem_Icc.mp hn).1; omega)
    have hs_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp [hs_ne]
  have ha_eq : ∑ n ∈ Finset.Icc 1 X, (Real.sqrt (n : ℝ) * divWitness B n) ^ 2 =
      ∑ n ∈ Finset.Icc 1 X, (n : ℝ) * (divWitness B n) ^ 2 := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hb_eq : ∑ n ∈ Finset.Icc 1 X, (1 / Real.sqrt (n : ℝ)) ^ 2 =
      ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [hlhs_eq, ha_eq, hb_eq] at hcs
  have hH_le : ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    linarith [harmonic_sum_le_one_add_log_36a (show 1 ≤ X by omega)]
  have hS_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 X, (n : ℝ) * (divWitness B n) ^ 2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hsq_lb : ((c_B / 2) * Real.log (X : ℝ)) ^ 2 ≤
      (∑ n ∈ Finset.Icc 1 X, (n : ℝ) * (divWitness B n) ^ 2) * (2 * Real.log (X : ℝ)) := by
    calc ((c_B / 2) * Real.log (X : ℝ)) ^ 2
        ≤ (∑ n ∈ Finset.Icc 1 X, divWitness B n) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsum_lb 2
      _ ≤ (∑ n ∈ Finset.Icc 1 X, (n : ℝ) * (divWitness B n) ^ 2) *
            (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) := hcs
      _ ≤ (∑ n ∈ Finset.Icc 1 X, (n : ℝ) * (divWitness B n) ^ 2) * (2 * Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_left hH_le hS_nn
  have hdiv : (c_B ^ 2 / 8) * Real.log (X : ℝ) * (2 * Real.log (X : ℝ)) =
      ((c_B / 2) * Real.log (X : ℝ)) ^ 2 := by ring
  nlinarith [hlog_pos]

/-- **Pillar 1.3a (`divergent_witness_weighted_l2_threshold`):**
For every hypothetical divergent component `B : DivComp` and every real exponent `α : ℝ`,
`divWitness B ∈ ℓ²(n^α)` if and only if `α < 1`. -/
theorem divergent_witness_weighted_l2_threshold (B : DivComp) (α : ℝ) :
    Summable (fun n : ℕ => (n : ℝ) ^ α * (divWitness B n) ^ 2) ↔ α < 1 := by
  constructor
  · intro hsum
    by_contra hge
    push Not at hge
    obtain ⟨c₁, hc₁_pos, hcrit⟩ := critical_weighted_l2_log_lower_36a B
    -- `n * f_B(n)^2 ≤ n^α * f_B(n)^2` for all `n ≥ 1`, so partial sums are bounded by `∑' n, n^α * f_B(n)^2`
    set T := ∑' n : ℕ, (n : ℝ) ^ α * (divWitness B n) ^ 2
    have hlog_atTop : Tendsto (fun X : ℕ => c₁ * Real.log (X : ℝ)) atTop atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc₁_pos
    obtain ⟨X, hX_crit, hX_gt⟩ :=
      (hcrit.and (tendsto_atTop.mp hlog_atTop (T + 1))).exists
    have hle_T : ∑ n ∈ Finset.Icc 1 X, (n : ℝ) * (divWitness B n) ^ 2 ≤ T := by
      calc ∑ n ∈ Finset.Icc 1 X, (n : ℝ) * (divWitness B n) ^ 2
          ≤ ∑ n ∈ Finset.Icc 1 X, (n : ℝ) ^ α * (divWitness B n) ^ 2 := by
            refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
            calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (n : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hn1 hge
        _ ≤ T := hsum.sum_le_tsum (Finset.Icc 1 X) fun n _ =>
            mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) α) (sq_nonneg _)
    linarith
  · intro hlt
    have hp : 1 < 2 - α := by linarith
    have hps : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (2 - α)) :=
      Real.summable_one_div_nat_rpow.mpr hp
    refine hps.of_nonneg_of_le (fun n => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) α) (sq_nonneg _))
      fun n => ?_
    cases n with
    | zero =>
      simp [divWitness]
      exact Real.rpow_nonneg le_rfl _
    | succ k =>
      have hn_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hle := divWitness_le_inv B (k + 1)
      calc ((k + 1 : ℕ) : ℝ) ^ α * (divWitness B (k + 1)) ^ 2
          ≤ ((k + 1 : ℕ) : ℝ) ^ α * (1 / ((k + 1 : ℕ) : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (divWitness_nonneg B _) hle 2)
              (Real.rpow_nonneg hn_pos.le α)
        _ = 1 / ((k + 1 : ℕ) : ℝ) ^ (2 - α) := by
            rw [Real.rpow_sub hn_pos, Real.rpow_two]
            have hrp : ((k + 1 : ℕ) : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn_pos α).ne'
            field_simp [hn_pos.ne', hrp]

/-- **Pillar 1.3b (`divergent_witness_weighted_l2_log_endpoint`):**
At the critical exponent `α = 1`, `divWitness B ∈ ℓ²(n · (log(n + 2))^β)` if and only if `β < -1`. -/
theorem divergent_witness_weighted_l2_log_endpoint (B : DivComp) (β : ℝ) :
    Summable (fun n : ℕ => (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ β * (divWitness B n) ^ 2) ↔ β < -1 := by
  have hlog_gt1 : ∀ n : ℕ, 1 ≤ n → 1 < Real.log ((n : ℝ) + 2) := by
    intro n hn
    have h3 : Real.exp 1 < (n : ℝ) + 2 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log ((n : ℝ) + 2) := Real.log_lt_log (Real.exp_pos 1) h3
  have hlog_pos_all : ∀ n : ℕ, 0 < Real.log ((n : ℝ) + 2) := fun n =>
    Real.log_pos (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
  constructor
  · intro hsum
    by_contra hge
    push Not at hge
    obtain ⟨c₁, hc₁_pos, hcrit⟩ := critical_weighted_l2_log_lower_36a B
    -- Pick integer base `M ≥ 2` with `c₁ * M ≥ 4`, and pack disjoint super-dyadic blocks `Ioc (2^(M^j)) (2^(M^(j+1)))`
    set M : ℕ := max 2 (Nat.ceil (4 / c₁))
    have hM2 : 2 ≤ M := le_max_left _ _
    have hc₁M : 4 ≤ c₁ * (M : ℝ) := by
      have h1 : 4 / c₁ ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
      have h2 := (div_le_iff₀ hc₁_pos).mp h1
      linarith
    set T := ∑' n : ℕ, (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ β * (divWitness B n) ^ 2
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hcrit
    -- Find `j₀` so `2^(M^j₀) ≥ max X₀ 2` and `1 ≤ M^j₀ * log 2`
    have hMj_atTop : Tendsto (fun j : ℕ => M ^ j) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < M)
    have h2M_atTop : Tendsto (fun j : ℕ => 2 ^ (M ^ j)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2)).comp hMj_atTop
    obtain ⟨j₀, hj₀⟩ :=
      ((tendsto_atTop.mp h2M_atTop (max X₀ 2)).and
        (tendsto_atTop.mp ((tendsto_natCast_atTop_atTop.comp hMj_atTop).const_mul_atTop hlog2_pos) 1)).exists_forall_of_atTop
    -- Each block `j ≥ j₀` contributes at least `1 / (2 * M)`!
    have hblock_ge : ∀ j : ℕ, j₀ ≤ j →
        (1 : ℝ) / (2 * (M : ℝ)) ≤
          ∑ n ∈ Finset.Ioc (2 ^ (M ^ j) : ℕ) (2 ^ (M ^ (j + 1)) : ℕ),
            (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ β * (divWitness B n) ^ 2 := by
      intro j hj
      set a : ℕ := 2 ^ (M ^ j)
      set b : ℕ := 2 ^ (M ^ (j + 1))
      have ha_ge : max X₀ 2 ≤ a := (hj₀ j hj).1
      have ha_ge2 : 2 ≤ a := le_trans (le_max_right _ _) ha_ge
      have hMj_log : 1 ≤ ((M ^ j : ℕ) : ℝ) * Real.log 2 := by
        simpa [Function.comp_apply, mul_comm] using (hj₀ j hj).2
      have hMj_pos : 1 ≤ M ^ j := Nat.one_le_pow j M (by omega)
      have hab : a < b := Nat.pow_lt_pow_right (by decide) (by rw [pow_succ]; nlinarith)
      have hb_geX : X₀ ≤ b := le_trans (le_max_left _ _) (le_trans ha_ge hab.le)
      -- Upper bound on `S(a) ≤ 1 + log a`
      have hSa_le : ∑ n ∈ Finset.Icc 1 a, (n : ℝ) * (divWitness B n) ^ 2 ≤ 1 + Real.log (a : ℝ) := by
        calc ∑ n ∈ Finset.Icc 1 a, (n : ℝ) * (divWitness B n) ^ 2
            ≤ ∑ n ∈ Finset.Icc 1 a, (1 : ℝ) / (n : ℝ) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by have := (Finset.mem_Icc.mp hn).1; omega)
              calc (n : ℝ) * (divWitness B n) ^ 2
                  ≤ (n : ℝ) * (1 / (n : ℝ)) ^ 2 :=
                    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (divWitness_nonneg B n) (divWitness_le_inv B n) 2) hn_pos.le
                _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
          _ ≤ 1 + Real.log (a : ℝ) := harmonic_sum_le_one_add_log_36a (by omega)
      -- Lower bound on `S(b) ≥ c₁ * log b`
      have hSb_ge : c₁ * Real.log (b : ℝ) ≤ ∑ n ∈ Finset.Icc 1 b, (n : ℝ) * (divWitness B n) ^ 2 :=
        hX₀ b hb_geX
      -- Difference `S(b) - S(a) = ∑_{n ∈ Ioc a b} n * f(n)^2 ≥ 2 * M^j * log 2`
      have hsplit : ∑ n ∈ Finset.Icc 1 b, (n : ℝ) * (divWitness B n) ^ 2 =
          (∑ n ∈ Finset.Icc 1 a, (n : ℝ) * (divWitness B n) ^ 2) +
          ∑ n ∈ Finset.Ioc a b, (n : ℝ) * (divWitness B n) ^ 2 := by
        have hunion : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Ioc a b := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        have hdis : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) := by
          rw [Finset.disjoint_left]; intro n h1 h2
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
        rw [hunion, Finset.sum_union hdis]
      have hloga : Real.log (a : ℝ) = ((M ^ j : ℕ) : ℝ) * Real.log 2 := by
        dsimp only [a]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have hlogb : Real.log (b : ℝ) = (M : ℝ) * (((M ^ j : ℕ) : ℝ) * Real.log 2) := by
        dsimp only [b]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, pow_succ', Nat.cast_mul]; ring
      have hdiff_ge : 2 * (((M ^ j : ℕ) : ℝ) * Real.log 2) ≤
          ∑ n ∈ Finset.Ioc a b, (n : ℝ) * (divWitness B n) ^ 2 := by
        have hcM : 4 * (((M ^ j : ℕ) : ℝ) * Real.log 2) ≤ c₁ * Real.log (b : ℝ) := by
          rw [hlogb]
          nlinarith [show 0 ≤ ((M ^ j : ℕ) : ℝ) * Real.log 2 by positivity]
        linarith
      -- On `n ∈ Ioc a b`, `log(n + 2) ≤ 2 * log b`, and `(log(n + 2))^β ≥ (log(n + 2))⁻¹ ≥ (2 * log b)⁻¹`
      have hlog_ub : ∀ n ∈ Finset.Ioc a b, Real.log ((n : ℝ) + 2) ≤ 2 * Real.log (b : ℝ) := by
        intro n hn
        have hnb : n ≤ b := (Finset.mem_Ioc.mp hn).2
        have hb2 : (n : ℝ) + 2 ≤ (b : ℝ) ^ 2 := by
          have hb_ge : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 2 ≤ b by omega)
          have hnbR : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast hnb
          nlinarith
        calc Real.log ((n : ℝ) + 2) ≤ Real.log ((b : ℝ) ^ 2) :=
              Real.log_le_log (by positivity) hb2
          _ = 2 * Real.log (b : ℝ) := by rw [Real.log_pow]; ring
      have hlogb_pos : 0 < Real.log (b : ℝ) := by rw [hlogb]; positivity
      calc (1 : ℝ) / (2 * (M : ℝ))
          ≤ (2 * (((M ^ j : ℕ) : ℝ) * Real.log 2)) / (2 * Real.log (b : ℝ)) := by
            rw [hlogb]
            have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
            have hMj_r : (0 : ℝ) < ((M ^ j : ℕ) : ℝ) := by exact_mod_cast hMj_pos
            have : (2 * (((M ^ j : ℕ) : ℝ) * Real.log 2)) / (2 * ((M : ℝ) * (((M ^ j : ℕ) : ℝ) * Real.log 2))) =
                1 / (M : ℝ) := by field_simp [hMpos.ne', hMj_r.ne', hlog2_pos.ne']
            rw [this]
            exact one_div_le_one_div_of_le hMpos (by linarith)
        _ ≤ (∑ n ∈ Finset.Ioc a b, (n : ℝ) * (divWitness B n) ^ 2) / (2 * Real.log (b : ℝ)) :=
            div_le_div_of_nonneg_right hdiff_ge (by positivity)
        _ = ∑ n ∈ Finset.Ioc a b, (n : ℝ) * (2 * Real.log (b : ℝ))⁻¹ * (divWitness B n) ^ 2 := by
            rw [div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ n ∈ Finset.Ioc a b, (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ β * (divWitness B n) ^ 2 := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
            have hgt1 := hlog_gt1 n hn1
            have h1 : (2 * Real.log (b : ℝ))⁻¹ ≤ (Real.log ((n : ℝ) + 2))⁻¹ :=
              inv_anti₀ (by linarith) (hlog_ub n hn)
            have h2 : (Real.log ((n : ℝ) + 2))⁻¹ ≤ (Real.log ((n : ℝ) + 2)) ^ β := by
              rw [← Real.rpow_neg_one]
              exact Real.rpow_le_rpow_of_exponent_le hgt1.le hge
            have hle' := h1.trans h2
            calc (n : ℝ) * (2 * Real.log (b : ℝ))⁻¹ * (divWitness B n) ^ 2
                = (2 * Real.log (b : ℝ))⁻¹ * ((n : ℝ) * (divWitness B n) ^ 2) := by ring
              _ ≤ (Real.log ((n : ℝ) + 2)) ^ β * ((n : ℝ) * (divWitness B n) ^ 2) :=
                  mul_le_mul_of_nonneg_right hle' (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _))
              _ = (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ β * (divWitness B n) ^ 2 := by ring
    -- Sum over `K` disjoint consecutive blocks `j₀, ..., j₀ + K - 1` to contradict `T < ∞`!
    obtain ⟨K, hK⟩ := exists_nat_gt (T * (2 * (M : ℝ)))
    have hdisj_union : ∀ N : ℕ,
        (N : ℝ) * (1 / (2 * (M : ℝ))) ≤
          ∑ n ∈ Finset.Ioc (2 ^ (M ^ j₀) : ℕ) (2 ^ (M ^ (j₀ + N)) : ℕ),
            (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ β * (divWitness B n) ^ 2 := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        have hle1 : 2 ^ (M ^ j₀) ≤ 2 ^ (M ^ (j₀ + N)) :=
          Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by omega))
        have hle2 : 2 ^ (M ^ (j₀ + N)) ≤ 2 ^ (M ^ (j₀ + N + 1)) :=
          Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by omega))
        have hunion : Finset.Ioc (2 ^ (M ^ j₀) : ℕ) (2 ^ (M ^ (j₀ + (N + 1))) : ℕ) =
            Finset.Ioc (2 ^ (M ^ j₀) : ℕ) (2 ^ (M ^ (j₀ + N)) : ℕ) ∪
            Finset.Ioc (2 ^ (M ^ (j₀ + N)) : ℕ) (2 ^ (M ^ (j₀ + N + 1)) : ℕ) := by
          ext n; simp only [Finset.mem_Ioc, Finset.mem_union]
          rw [show j₀ + (N + 1) = j₀ + N + 1 by omega]; omega
        have hdis : Disjoint (Finset.Ioc (2 ^ (M ^ j₀) : ℕ) (2 ^ (M ^ (j₀ + N)) : ℕ))
            (Finset.Ioc (2 ^ (M ^ (j₀ + N)) : ℕ) (2 ^ (M ^ (j₀ + N + 1)) : ℕ)) := by
          rw [Finset.disjoint_left]; intro n h1 h2
          simp only [Finset.mem_Ioc] at h1 h2; omega
        rw [hunion, Finset.sum_union hdis, Nat.cast_succ, add_mul, one_mul]
        exact add_le_add ih (hblock_ge (j₀ + N) (by omega))
    have hle_T := (hdisj_union K).trans (hsum.sum_le_tsum _ fun n _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg (hlog_pos_all n).le β)) (sq_nonneg _))
    have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by exact_mod_cast (show 0 < 2 * M by omega)
    have hlt : T < (K : ℝ) * (1 / (2 * (M : ℝ))) := by
      rw [mul_one_div, lt_div_iff₀ h2M_pos]; exact hK
    linarith
  · intro hlt
    -- Backward (`β < -1`): dyadic block condensation `2^k ≤ n < 2^(k+1)`!
    have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ β * (divWitness B n) ^ 2 :=
      fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg (hlog_pos_all n).le β)) (sq_nonneg _)
    have hp : 1 < -β := by linarith
    have hps : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ (-β)) :=
      Real.summable_one_div_nat_rpow.mpr hp
    set C₀ : ℝ := (Real.log (2 : ℝ)) ^ β
    have hC₀_pos : 0 < C₀ := Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) β
    have hblock : ∀ k : ℕ, 1 ≤ k →
        ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
          (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ β * (divWitness B n) ^ 2 ≤
          C₀ * ((1 : ℝ) / (k : ℝ) ^ (-β)) := by
      intro k hk
      have hterm : ∀ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
          (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ β * (divWitness B n) ^ 2 ≤
          (1 / (2 : ℝ) ^ k) * (C₀ * ((1 : ℝ) / (k : ℝ) ^ (-β))) := by
        intro n hn
        have hn_ge : 2 ^ k ≤ n := (Finset.mem_Ico.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          exact_mod_cast (show 0 < n by omega)
        have hlog_ge : ((k : ℝ) * Real.log 2) ≤ Real.log ((n : ℝ) + 2) := by
          have h1 : (2 : ℝ) ^ k ≤ (n : ℝ) + 2 := by
            have : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hn_ge
            linarith
          calc (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := (Real.log_pow 2 k).symm
            _ ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log (by positivity) h1
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
        have hrpow_le : (Real.log ((n : ℝ) + 2)) ^ β ≤ ((k : ℝ) * Real.log 2) ^ β :=
          Real.rpow_le_rpow_of_nonpos (mul_pos hk_pos hlog2_pos) hlog_ge (by linarith)
        have hpow_split : ((k : ℝ) * Real.log 2) ^ β = C₀ * ((1 : ℝ) / (k : ℝ) ^ (-β)) := by
          rw [Real.mul_rpow hk_pos.le hlog2_pos.le, one_div, ← Real.rpow_neg hk_pos.le, neg_neg]
          dsimp only [C₀]; ring
        have hinv_le : (1 : ℝ) / (n : ℝ) ≤ 1 / (2 : ℝ) ^ k :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn_ge)
        calc (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ β * (divWitness B n) ^ 2
            ≤ (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ β * (1 / (n : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (divWitness_nonneg B n) (divWitness_le_inv B n) 2)
                (mul_nonneg hn_pos.le (Real.rpow_nonneg (hlog_pos_all n).le β))
          _ = (1 / (n : ℝ)) * (Real.log ((n : ℝ) + 2)) ^ β := by field_simp [hn_pos.ne']
          _ ≤ (1 / (2 : ℝ) ^ k) * ((k : ℝ) * Real.log 2) ^ β :=
              mul_le_mul hinv_le hrpow_le (Real.rpow_nonneg (hlog_pos_all n).le β) (by positivity)
          _ = (1 / (2 : ℝ) ^ k) * (C₀ * ((1 : ℝ) / (k : ℝ) ^ (-β))) := by rw [hpow_split]
      calc ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ), _
          ≤ ∑ _n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
              (1 / (2 : ℝ) ^ k) * (C₀ * ((1 : ℝ) / (k : ℝ) ^ (-β))) := Finset.sum_le_sum hterm
        _ = ((Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ)).card : ℝ) *
              ((1 / (2 : ℝ) ^ k) * (C₀ * ((1 : ℝ) / (k : ℝ) ^ (-β)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = C₀ * ((1 : ℝ) / (k : ℝ) ^ (-β)) := by
            rw [Nat.card_Ico, show 2 ^ (k + 1) - 2 ^ k = 2 ^ k by rw [pow_succ]; omega,
              Nat.cast_pow, Nat.cast_ofNat]
            have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [h2k]
    -- Bound every partial sum `Finset.range N` by `f(0) + f(1) + C₀ * ∑' k, 1 / k^(-β)`
    set Bnd : ℝ :=
      (0 : ℝ) * (Real.log (0 + 2)) ^ β * (divWitness B 0) ^ 2 +
      (1 : ℝ) * (Real.log (1 + 2)) ^ β * (divWitness B 1) ^ 2 +
      C₀ * ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ (-β)
    refine summable_of_sum_range_le hnn (c := Bnd) fun N => ?_
    -- `Finset.range N ⊆ Finset.range (2^(N + 1))`
    have hsub : Finset.range N ⊆ Finset.range (2 ^ (N + 1)) :=
      Finset.range_mono (by
        have : N < 2 ^ N := Nat.lt_two_pow_self
        have : 2 ^ N ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ N)
        omega)
    have hdyad : ∀ K : ℕ,
        ∑ n ∈ Finset.range (2 ^ (K + 1) : ℕ),
          (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ β * (divWitness B n) ^ 2 =
        (∑ n ∈ Finset.range 2, (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ β * (divWitness B n) ^ 2) +
        ∑ k ∈ Finset.Icc 1 K, ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
          (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ β * (divWitness B n) ^ 2 := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        have hunion : Finset.range (2 ^ (K + 1 + 1) : ℕ) =
            Finset.range (2 ^ (K + 1) : ℕ) ∪ Finset.Ico (2 ^ (K + 1) : ℕ) (2 ^ (K + 1 + 1) : ℕ) := by
          ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          have : 2 ^ (K + 1) ≤ 2 ^ (K + 1 + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
          omega
        have hdis : Disjoint (Finset.range (2 ^ (K + 1) : ℕ)) (Finset.Ico (2 ^ (K + 1) : ℕ) (2 ^ (K + 1 + 1) : ℕ)) := by
          rw [Finset.disjoint_left]; intro n h1 h2
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hunion, Finset.sum_union hdis, ih, hIcc, Finset.sum_insert (by simp)]
        ring
    calc ∑ n ∈ Finset.range N, (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ β * (divWitness B n) ^ 2
        ≤ ∑ n ∈ Finset.range (2 ^ (N + 1) : ℕ),
            (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ β * (divWitness B n) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hnn n
      _ = (∑ n ∈ Finset.range 2, (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ β * (divWitness B n) ^ 2) +
          ∑ k ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
            (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ β * (divWitness B n) ^ 2 := hdyad N
      _ ≤ ((0 : ℝ) * (Real.log (0 + 2)) ^ β * (divWitness B 0) ^ 2 +
           (1 : ℝ) * (Real.log (1 + 2)) ^ β * (divWitness B 1) ^ 2) +
          ∑ k ∈ Finset.Icc 1 N, C₀ * ((1 : ℝ) / (k : ℝ) ^ (-β)) := by
          refine add_le_add ?_ (Finset.sum_le_sum fun k hk => hblock k (Finset.mem_Icc.mp hk).1)
          simp [Finset.sum_range_succ]
      _ ≤ Bnd := by
          dsimp only [Bnd]
          rw [← Finset.mul_sum]
          gcongr
          exact hps.sum_le_tsum (Finset.Icc 1 N) fun _ _ => by positivity

/-- Global escape-defect fraction `c_o = (∑'_{B : DivComp} F_B) / log(4 / 3)`. -/
noncomputable def escapeDefectFrac : ℝ :=
  (∑' B : DivComp, divFlux B) / Real.log (4 / 3)

/-- **Pillar 1.4 (`divergent_escape_defect_dirichlet_bridge`):**
Exact global conservation bridge linking Wave 35A's `global_harmonic_conservation` to the
escape-defect fraction `c_o = (∑'_{B div} F_B) / log(4 / 3)`:
`∑'_{y odd} h(y) / (y * (3y + 1)) = log(4 / 3) * (1 / 2 - c_o)`, with `0 ≤ c_o ≤ 1 / 2` and
`c_o = 0 ↔` every positive orbit of frozen `Collatz.iter` is bounded. -/
theorem divergent_escape_defect_dirichlet_bridge :
    (0 ≤ escapeDefectFrac ∧ escapeDefectFrac ≤ 1 / 2) ∧
    (∑' y : ℕ, if y % 2 = 1 then syrLimit y / ((y : ℝ) * (3 * (y : ℝ) + 1)) else 0) =
      Real.log (4 / 3) * (1 / 2 - escapeDefectFrac) ∧
    (escapeDefectFrac = 0 ↔
      ∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n))) := by
  have hlog_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hcons := global_harmonic_conservation
  have hD_nn : 0 ≤ harmonicDefectLim := by
    rw [harmonicDefectLim_eq]
    refine tsum_nonneg fun y => ?_
    split_ifs with hy
    · exact div_nonneg (syracuse_density_pointwise_limit_exists.1 y hy).2 (by positivity)
    · exact le_rfl
  have hF_nn : 0 ≤ ∑' B : DivComp, divFlux B := tsum_nonneg fun B => (divFlux_pos B).le
  have hfrac_bounds : 0 ≤ escapeDefectFrac ∧ escapeDefectFrac ≤ 1 / 2 := by
    unfold escapeDefectFrac
    refine ⟨div_nonneg hF_nn hlog_pos.le, ?_⟩
    rw [div_le_iff₀ hlog_pos]
    linarith
  have hbridge : (∑' y : ℕ, if y % 2 = 1 then syrLimit y / ((y : ℝ) * (3 * (y : ℝ) + 1)) else 0) =
      Real.log (4 / 3) * (1 / 2 - escapeDefectFrac) := by
    rw [← harmonicDefectLim_eq]
    unfold escapeDefectFrac
    field_simp [hlog_pos.ne']
    linarith
  have hiff : escapeDefectFrac = 0 ↔
      ∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n)) := by
    rw [← gammaDefect_vanishes_iff_all_orbits_bounded]
    unfold escapeDefectFrac
    rw [div_eq_zero_iff]
    constructor
    · rintro (hF0 | hlog0)
      · simpa [hF0] using gammaDefect_tendsto_neg_divFlux
      · exact False.elim (hlog_pos.ne' hlog0)
    · intro h0
      left
      have heq := tendsto_nhds_unique gammaDefect_tendsto_neg_divFlux h0
      linarith
  exact ⟨hfrac_bounds, hbridge, hiff⟩

end Pillar1LogDensityAndWeightedL2

/-! ## Section 2: Pillar 2 — Phase-Slice Structural Rigidity (`μ_t` vs `ν_t`, Sibling `3`-Adic Distribution, & `2/7 ≤ P(t-1)/P(t) ≤ 11/7`) -/

section Pillar2PhaseSliceRigidity

/-- Bi-infinite phase slice `S_t(r) = {x odd | ∃ a b, (b : ℤ) - a = t ∧ U^a x = U^b r}` (`t : ℤ`). -/
def inPhaseSliceZ (r : ℕ) (t : ℤ) (x : ℕ) : Prop :=
  x % 2 = 1 ∧ ∃ a b : ℕ, (b : ℤ) - (a : ℤ) = t ∧ syrOdd x a = syrOdd r b

theorem inPhaseSliceZ_nat_iff (r t x : ℕ) :
    inPhaseSliceZ r (t : ℤ) x ↔ inPhaseSlice r t x := by
  unfold inPhaseSliceZ inPhaseSlice
  constructor
  · rintro ⟨hxo, a, b, hba, heq⟩
    have hb : b = t + a := by omega
    exact ⟨hxo, a, hb ▸ heq⟩
  · rintro ⟨hxo, k, hk⟩
    exact ⟨hxo, k, t + k, by omega, hk⟩

theorem inPhaseSliceZ_syr_iff (r : ℕ) (t : ℤ) {x : ℕ} (hx : x % 2 = 1) :
    inPhaseSliceZ r t x ↔ inPhaseSliceZ r (t + 1) (syr x) := by
  unfold inPhaseSliceZ
  constructor
  · rintro ⟨_, a, b, hba, heq⟩
    refine ⟨(syr_spec_36a x).2, ?_⟩
    cases a with
    | zero =>
      refine ⟨0, b + 1, by omega, ?_⟩
      rw [syrOdd_zero_36a, syrOdd_succ_36a, ← heq, syrOdd_zero_36a]
    | succ a' =>
      refine ⟨a', b, by omega, ?_⟩
      simpa [syrOdd, syrIter, syrCIter] using heq
  · rintro ⟨_, a', b, hba, heq⟩
    refine ⟨hx, a' + 1, b, by omega, ?_⟩
    simpa [syrOdd, syrIter, syrCIter] using heq

theorem inPhaseSliceZ_inDivComp {B : DivComp} {r : ℕ} (hr : inDivComp B r) {t : ℤ} {x : ℕ}
    (hx : inPhaseSliceZ r t x) : inDivComp B x := by
  rcases hx with ⟨hxo, a, b, _, hab⟩
  have h1 : inDivComp B (syrOdd r b) := (inDivComp_syrOdd_iff hr.1.1 b).mp hr
  exact (inDivComp_syrOdd_iff hxo a).mpr (hab.symm ▸ h1)

theorem inPhaseSliceZ_unique {B : DivComp} {r : ℕ} (hr : inDivComp B r) {t₁ t₂ : ℤ} {x : ℕ}
    (h1 : inPhaseSliceZ r t₁ x) (h2 : inPhaseSliceZ r t₂ x) : t₁ = t₂ := by
  rcases h1 with ⟨_, a₁, b₁, ht₁, heq₁⟩
  rcases h2 with ⟨_, a₂, b₂, ht₂, heq₂⟩
  set M := max a₁ a₂
  have hM1 : syrOdd x M = syrOdd r (b₁ + (M - a₁)) := by
    calc syrOdd x M = syrOdd x (a₁ + (M - a₁)) := by congr 1; omega
      _ = syrOdd (syrOdd x a₁) (M - a₁) := syrOdd_add_36a _ _ _
      _ = syrOdd (syrOdd r b₁) (M - a₁) := by rw [heq₁]
      _ = syrOdd r (b₁ + (M - a₁)) := (syrOdd_add_36a _ _ _).symm
  have hM2 : syrOdd x M = syrOdd r (b₂ + (M - a₂)) := by
    calc syrOdd x M = syrOdd x (a₂ + (M - a₂)) := by congr 1; omega
      _ = syrOdd (syrOdd x a₂) (M - a₂) := syrOdd_add_36a _ _ _
      _ = syrOdd (syrOdd r b₂) (M - a₂) := by rw [heq₂]
      _ = syrOdd r (b₂ + (M - a₂)) := (syrOdd_add_36a _ _ _).symm
  have hbe := syrOdd_injective_of_divergent_36a hr.1.1 hr.1.2 (hM1.symm.trans hM2)
  omega

/-- Reusable fiber-summation lemma on phase slices: for nonnegative `f`, if every fiber `syr x = y`
above `y ∈ S_{t+1}` sums to `g y` and `∑'_{y ∈ S_{t+1}} g y` converges, then
`∑'_{x ∈ S_t} f x = ∑'_{y ∈ S_{t+1}} g y`. -/
private theorem tsum_phaseSlice_eq_tsum_fibers_36a {r : ℕ} {t : ℤ}
    {f g : ℕ → ℝ} (hf_nn : ∀ x : ℕ, 0 ≤ f x)
    (hfib : ∀ y : ℕ, inPhaseSliceZ r (t + 1) y →
      HasSum (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then f x else 0) (g y))
    (hg_sum : Summable (fun y : ℕ => if inPhaseSliceZ r (t + 1) y then g y else 0)) :
    HasSum (fun x : ℕ => if inPhaseSliceZ r t x then f x else 0)
      (∑' y : ℕ, if inPhaseSliceZ r (t + 1) y then g y else 0) := by
  have hg_nn : ∀ y : ℕ, inPhaseSliceZ r (t + 1) y → 0 ≤ g y := fun y hy => by
    rw [← (hfib y hy).tsum_eq]
    exact tsum_nonneg fun x => by split_ifs <;> [exact hf_nn x; exact le_rfl]
  have hf_slice_nn : ∀ x : ℕ, 0 ≤ if inPhaseSliceZ r t x then f x else 0 := fun x => by
    split_ifs <;> [exact hf_nn x; exact le_rfl]
  -- Upper bound on finite partial sums over `x < K`
  have hle_K : ∀ K : ℕ,
      ∑ x ∈ Finset.range K, (if inPhaseSliceZ r t x then f x else 0) ≤
        ∑' y : ℕ, if inPhaseSliceZ r (t + 1) y then g y else 0 := by
    intro K
    set M := 2 * K + 1
    have hdecomp : ∑ x ∈ Finset.range K, (if inPhaseSliceZ r t x then f x else 0) =
        ∑ y ∈ Finset.range M, ∑ x ∈ Finset.range K,
          if inPhaseSliceZ r (t + 1) y ∧ x % 2 = 1 ∧ syr x = y then f x else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      by_cases hxo : x % 2 = 1
      · have hltM : syr x < M := by
          rw [Finset.mem_range] at hx
          have := syr_le_two_mul_36a hxo
          dsimp only [M]; omega
        rw [Finset.sum_eq_single (syr x)]
        · simp [hxo, inPhaseSliceZ_syr_iff r t hxo]
        · intro y _ hne; simp [Ne.symm hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hltM))
      · have hnot : ¬ inPhaseSliceZ r t x := fun h => hxo h.1
        simp [hxo, hnot]
    rw [hdecomp]
    have hstep1 : ∑ y ∈ Finset.range M, ∑ x ∈ Finset.range K,
          (if inPhaseSliceZ r (t + 1) y ∧ x % 2 = 1 ∧ syr x = y then f x else 0) ≤
        ∑ y ∈ Finset.range M, if inPhaseSliceZ r (t + 1) y then g y else 0 := by
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : inPhaseSliceZ r (t + 1) y
      · simp only [hy, true_and, ↓reduceIte]
        exact ((hfib y hy).summable.sum_le_tsum (Finset.range K)
          fun x _ => by split_ifs <;> [exact hf_nn x; exact le_rfl]).trans_eq (hfib y hy).tsum_eq
      · simp [hy]
    exact hstep1.trans (hg_sum.sum_le_tsum (Finset.range M) fun y _ => by
      split_ifs with hy <;> [exact hg_nn y hy; exact le_rfl])
  have hs_x := summable_of_sum_range_le hf_slice_nn hle_K
  -- Reverse inequality: for every `Z`, `∑_{y < Z} 1_{y ∈ S_{t+1}} g y ≤ ∑'_x 1_{x ∈ S_t} f x`
  have hge_Z : ∀ Z : ℕ,
      ∑ y ∈ Finset.range Z, (if inPhaseSliceZ r (t + 1) y then g y else 0) ≤
        ∑' x : ℕ, if inPhaseSliceZ r t x then f x else 0 := by
    intro Z
    have hfibZ : ∀ y ∈ Finset.range Z,
        HasSum (fun x : ℕ => if inPhaseSliceZ r (t + 1) y ∧ x % 2 = 1 ∧ syr x = y then f x else 0)
          (if inPhaseSliceZ r (t + 1) y then g y else 0) := by
      intro y _
      by_cases hy : inPhaseSliceZ r (t + 1) y
      · simp only [hy, true_and, ↓reduceIte]; exact hfib y hy
      · simp only [hy, false_and, ↓reduceIte]; exact hasSum_zero
    have htotZ := hasSum_sum hfibZ
    rw [← htotZ.tsum_eq]
    refine htotZ.summable.tsum_le_tsum (fun x => ?_) hs_x
    by_cases hx : inPhaseSliceZ r t x
    · have hsy : inPhaseSliceZ r (t + 1) (syr x) := (inPhaseSliceZ_syr_iff r t hx.1).mp hx
      by_cases hlt : syr x < Z
      · rw [Finset.sum_eq_single (syr x)]
        · simp [hx, hsy, hx.1]
        · intro y _ hne; simp [Ne.symm hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hlt))
      · have h0 : ∑ y ∈ Finset.range Z,
            (if inPhaseSliceZ r (t + 1) y ∧ x % 2 = 1 ∧ syr x = y then f x else 0) = 0 :=
          Finset.sum_eq_zero fun y hy => by
            rw [Finset.mem_range] at hy; simp [show syr x ≠ y by omega]
        rw [h0]; exact hf_slice_nn x
    · have h0 : ∑ y ∈ Finset.range Z,
          (if inPhaseSliceZ r (t + 1) y ∧ x % 2 = 1 ∧ syr x = y then f x else 0) = 0 :=
        Finset.sum_eq_zero fun y _ => by
          split_ifs with h
          · exfalso; exact hx ((inPhaseSliceZ_syr_iff r t h.2.1).mpr (h.2.2.symm ▸ h.1))
          · rfl
      rw [h0]; exact hf_slice_nn x
  have heq : (∑' x : ℕ, if inPhaseSliceZ r t x then f x else 0) =
      ∑' y : ℕ, if inPhaseSliceZ r (t + 1) y then g y else 0 :=
    le_antisymm (hs_x.tsum_le_of_sum_range_le hle_K) (hg_sum.tsum_le_of_sum_range_le hge_Z)
  rw [← heq]
  exact hs_x.hasSum

/-- **Bi-infinite Phase-Slice Fatou Equality (`phase_slice_fatou_eq_int`):**
For EVERY `B : DivComp`, `r ∈ B`, and EVERY integer phase `t : ℤ`,
`∑'_{y ∈ S_t(r)} divWeight B y * syrLimit y = divFlux B`. -/
theorem phase_slice_fatou_eq_int (B : DivComp) {r : ℕ} (hr : inDivComp B r) (t : ℤ) :
    HasSum (fun y : ℕ => if inPhaseSliceZ r t y then divWeight B y * syrLimit y else 0)
      (divFlux B) := by
  have hnonneg_t : ∀ n : ℕ,
      HasSum (fun y : ℕ => if inPhaseSliceZ r (n : ℤ) y then divWeight B y * syrLimit y else 0)
        (divFlux B) := by
    intro n
    refine (phase_slice_fatou_eq B hr n).congr_fun fun y => ?_
    rw [inPhaseSliceZ_nat_iff]
    split_ifs with hy
    · have hin : inDivComp B y := inPhaseSliceZ_inDivComp hr ((inPhaseSliceZ_nat_iff r n y).mpr hy)
      unfold divWeight syrRecipLimit
      simp only [hin, hy.1, ↓reduceIte]; ring
    · rfl
  -- Step backward from `t + 1` to `t` using `syrRecipLimit_fixed_point` + `tsum_phaseSlice_eq_tsum_fibers_36a`
  have hstep_back : ∀ s : ℤ,
      HasSum (fun y : ℕ => if inPhaseSliceZ r (s + 1) y then divWeight B y * syrLimit y else 0) (divFlux B) →
      HasSum (fun x : ℕ => if inPhaseSliceZ r s x then divWeight B x * syrLimit x else 0) (divFlux B) := by
    intro s hs1
    have hfib : ∀ y : ℕ, inPhaseSliceZ r (s + 1) y →
        HasSum (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then divWeight B x * syrLimit x else 0)
          (divWeight B y * syrLimit y) := by
      intro y hy
      have hin_y : inDivComp B y := inPhaseSliceZ_inDivComp hr hy
      have h1 := (syrLimit_fixed_point hy.1).mul_left (divWeight B y)
      refine h1.congr_fun fun x => ?_
      split_ifs with hx
      · rw [divWeight_step B hx.1, hx.2]; ring
      · ring
    have hf_nn : ∀ x : ℕ, 0 ≤ divWeight B x * syrLimit x := fun x => by
      by_cases hx : inDivComp B x
      · exact mul_nonneg (divWeight_nonneg B x) (syracuse_density_pointwise_limit_exists.1 x hx.1.1).2
      · simp [divWeight, hx]
    have hres := tsum_phaseSlice_eq_tsum_fibers_36a hf_nn hfib hs1.summable
    rwa [hs1.tsum_eq] at hres
  cases t with
  | ofNat n => exact hnonneg_t n
  | negSucc n =>
    -- `Int.negSucc n = -(n + 1 : ℤ)`
    induction n with
    | zero =>
      have h0 := hnonneg_t 0
      exact hstep_back (-1) (by simpa using h0)
    | succ n ih =>
      exact hstep_back (Int.negSucc (n + 1)) (by
        have heq : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
        rw [heq]; exact ih)

/-- Minimum Syracuse preimage exponent `a_0(y) ∈ {1, 2}` for `3 ∤ y`. -/
def syrMinVal (y : ℕ) : ℕ :=
  if y % 3 = 1 then 2 else 1

/-- Explicit `j`-th Syracuse preimage sibling `x_j = (2^{a_0(y) + 2j} * y - 1) / 3`. -/
def sibling (y j : ℕ) : ℕ :=
  (2 ^ (syrMinVal y + 2 * j) * y - 1) / 3

private theorem two_pow_mod_three_36a (a : ℕ) :
    (2 ^ a) % 3 = if a % 2 = 0 then 1 else 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

private theorem sibling_spec_36a {y : ℕ} (hy : y % 2 = 1) (h3 : ¬ 3 ∣ y) (j : ℕ) :
    3 * sibling y j + 1 = 2 ^ (syrMinVal y + 2 * j) * y ∧
    sibling y j % 2 = 1 ∧
    syrVal (sibling y j) = syrMinVal y + 2 * j ∧
    syr (sibling y j) = y := by
  have hmod : (2 ^ (syrMinVal y + 2 * j) * y) % 3 = 1 := by
    rw [Nat.mul_mod, two_pow_mod_three_36a]
    unfold syrMinVal
    split_ifs <;> omega
  have ha1 : 1 ≤ syrMinVal y + 2 * j := by unfold syrMinVal; split_ifs <;> omega
  have h2a_ge : 2 ≤ 2 ^ (syrMinVal y + 2 * j) :=
    le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
  have h2ay_ge : 4 ≤ 2 ^ (syrMinVal y + 2 * j) * y := by
    by_cases hy1 : y = 1
    · subst hy1
      have hmin : syrMinVal 1 = 2 := rfl
      have hge4 : 4 ≤ 2 ^ (2 + 2 * j) :=
        le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
      simpa [hmin] using hge4
    · have : 3 ≤ y := by omega
      nlinarith
  have heq : 3 * sibling y j + 1 = 2 ^ (syrMinVal y + 2 * j) * y := by
    unfold sibling; omega
  have heven : (2 ^ (syrMinVal y + 2 * j) * y) % 2 = 0 := by
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : syrMinVal y + 2 * j ≠ 0)
    rw [hb, pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
  have hodd : sibling y j % 2 = 1 := by omega
  have hu := twoVal_unique_36a hy heq.symm
  refine ⟨heq, hodd, hu.1, ?_⟩
  change (3 * sibling y j + 1) / 2 ^ twoVal (3 * sibling y j + 1) = y
  rw [hu.1, hu.2]

theorem sibling_succ {y : ℕ} (hy : y % 2 = 1) (h3 : ¬ 3 ∣ y) (j : ℕ) :
    sibling y (j + 1) = 4 * sibling y j + 1 := by
  have h1 := (sibling_spec_36a hy h3 j).1
  have h2 := (sibling_spec_36a hy h3 (j + 1)).1
  have hpow : 2 ^ (syrMinVal y + 2 * (j + 1)) = 4 * 2 ^ (syrMinVal y + 2 * j) := by
    rw [show syrMinVal y + 2 * (j + 1) = (syrMinVal y + 2 * j) + 2 by omega, pow_add]; ring
  rw [hpow, mul_assoc, ← h1] at h2
  omega

private theorem sibling_bij_36a {y : ℕ} (hy : y % 2 = 1) (h3 : ¬ 3 ∣ y) :
    Function.Injective (sibling y) ∧
    ∀ x : ℕ, (x % 2 = 1 ∧ syr x = y) ↔ ∃ j : ℕ, sibling y j = x := by
  constructor
  · intro i j hij
    have h1 := (sibling_spec_36a hy h3 i).2.2.1
    have h2 := (sibling_spec_36a hy h3 j).2.2.1
    rw [hij] at h1
    omega
  · intro x
    constructor
    · rintro ⟨hx, hxy⟩
      have hsp := (syr_spec_36a x).1
      rw [hxy] at hsp
      have hv1 := syrVal_pos_36a hx
      have hmod : (2 ^ syrVal x * y) % 3 = 1 := by omega
      rw [Nat.mul_mod, two_pow_mod_three_36a] at hmod
      have hpar : syrMinVal y ≤ syrVal x ∧ (syrVal x - syrMinVal y) % 2 = 0 := by
        unfold syrMinVal; split_ifs at hmod ⊢ <;> omega
      refine ⟨(syrVal x - syrMinVal y) / 2, ?_⟩
      have ha : syrMinVal y + 2 * ((syrVal x - syrMinVal y) / 2) = syrVal x := by omega
      have h1 := (sibling_spec_36a hy h3 ((syrVal x - syrMinVal y) / 2)).1
      rw [ha] at h1
      omega
    · rintro ⟨j, rfl⟩
      have h := sibling_spec_36a hy h3 j
      exact ⟨h.2.1, h.2.2.2⟩

theorem inPhaseSliceZ_nonempty (B : DivComp) {r : ℕ} (hr : inDivComp B r) (t : ℤ) :
    ∃ x : ℕ, inPhaseSliceZ r t x := by
  -- Every odd `y` with `3 ∤ y` has a preimage `x` with `3 ∤ x` (e.g. among `sibling y 0, sibling y 1`)!
  have hpre_n3 : ∀ y : ℕ, y % 2 = 1 → ¬ 3 ∣ y → ∃ x : ℕ, x % 2 = 1 ∧ ¬ 3 ∣ x ∧ syr x = y := by
    intro y hy h3
    by_cases h0 : ¬ 3 ∣ sibling y 0
    · have hs := sibling_spec_36a hy h3 0
      exact ⟨sibling y 0, hs.2.1, h0, hs.2.2.2⟩
    · push Not at h0
      have hs1 := sibling_spec_36a hy h3 1
      have hstep := sibling_succ hy h3 0
      have h1n3 : ¬ 3 ∣ sibling y 1 := by rw [hstep]; omega
      exact ⟨sibling y 1, hs1.2.1, h1n3, hs1.2.2.2⟩
  cases t with
  | ofNat n =>
    exact ⟨syrOdd r n, syrOdd_odd_36a hr.1.1 n, 0, n, by simp, by rw [syrOdd_zero_36a]⟩
  | negSucc n =>
    -- Walk backward `n + 2` steps from `syr r ∈ S_1` (which satisfies `¬ 3 ∣ syr r`)!
    suffices hwalk : ∀ k : ℕ, ∃ x : ℕ, inPhaseSliceZ r (1 - (k : ℤ)) x ∧ ¬ 3 ∣ x by
      obtain ⟨x, hx, _⟩ := hwalk (n + 2)
      refine ⟨x, ?_⟩
      have heq : (1 : ℤ) - ((n + 2 : ℕ) : ℤ) = Int.negSucc n := by omega
      rwa [heq] at hx
    intro k
    induction k with
    | zero =>
      exact ⟨syr r, ⟨(syr_spec_36a r).2, 0, 1, by omega, by rw [syrOdd_zero_36a, syrOdd_one_eq_syr_36a]⟩,
        syr_not_dvd_three_36a r⟩
    | succ k ih =>
      rcases ih with ⟨y, hy_sl, hy_n3⟩
      obtain ⟨x, hx_odd, hx_n3, hxy⟩ := hpre_n3 y hy_sl.1 hy_n3
      refine ⟨x, ?_, hx_n3⟩
      rw [inPhaseSliceZ_syr_iff r _ hx_odd, hxy]
      have heq : (1 : ℤ) - ((k + 1 : ℕ) : ℤ) + 1 = 1 - (k : ℤ) := by omega
      rwa [heq]

/-- Unweighted phase-slice total mass `P_B(t) = ∑'_{x ∈ S_t(r)} divWeight B x`. -/
noncomputable def phaseMass (B : DivComp) (r : ℕ) (t : ℤ) : ℝ :=
  ∑' x : ℕ, if inPhaseSliceZ r t x then divWeight B x else 0

/-- `h`-weighted phase-slice probability measure `ν_t({x}) = 1_{x ∈ S_t} w_B(x) h(x) / F_B`. -/
noncomputable def nuWeight (B : DivComp) (r : ℕ) (t : ℤ) (x : ℕ) : ℝ :=
  if inPhaseSliceZ r t x then divWeight B x * syrLimit x / divFlux B else 0

/-- Unweighted phase-slice probability measure `μ_t({x}) = 1_{x ∈ S_t} w_B(x) / P_B(t)`. -/
noncomputable def muWeight (B : DivComp) (r : ℕ) (t : ℤ) (x : ℕ) : ℝ :=
  if inPhaseSliceZ r t x then divWeight B x / phaseMass B r t else 0

/-- **Exact Slice Mass Summability, Strict Positivity, & 1-Step Transfer Recursion (`phaseMass_spec`):**
For every `B : DivComp`, `r ∈ B`, and every `t : ℤ`:
1. `HasSum (fun x => if inPhaseSliceZ r t x then divWeight B x else 0) (phaseMass B r t)`,
2. `0 < phaseMass B r t`,
3. `HasSum (fun y => if inPhaseSliceZ r t y then divWeight B y * syrDensity 1 y else 0) (phaseMass B r (t - 1))`. -/
theorem phaseMass_spec (B : DivComp) {r : ℕ} (hr : inDivComp B r) (t : ℤ) :
    HasSum (fun x : ℕ => if inPhaseSliceZ r t x then divWeight B x else 0) (phaseMass B r t) ∧
    0 < phaseMass B r t ∧
    HasSum (fun y : ℕ => if inPhaseSliceZ r t y then divWeight B y * syrDensity 1 y else 0)
      (phaseMass B r (t - 1)) := by
  -- First prove summability of `1_{y ∈ S_s} w(y) * ρ_1(y)` for every `s : ℤ` via `ρ_1 ≤ (2 / β) * h`!
  have hrho1_sum : ∀ s : ℤ,
      Summable (fun y : ℕ => if inPhaseSliceZ r s y then divWeight B y * syrDensity 1 y else 0) := by
    intro s
    obtain ⟨β, hβ_pos, hdom⟩ := syrDensity_le_two_div_beta_mul_syrLimit
    have hfat := (phase_slice_fatou_eq_int B hr s).summable.mul_left (2 / β)
    refine hfat.of_nonneg_of_le (fun y => by
      split_ifs <;> [exact mul_nonneg (divWeight_nonneg B y) (syrDensity_nonneg 1 y); exact le_rfl]) fun y => ?_
    split_ifs with hy
    · have hle := hdom 1 le_rfl y hy.1
      calc divWeight B y * syrDensity 1 y
          ≤ divWeight B y * ((2 / β) * syrLimit y) := mul_le_mul_of_nonneg_left hle (divWeight_nonneg B y)
        _ = (2 / β) * (divWeight B y * syrLimit y) := by ring
    · simp
  -- Next prove for every `s : ℤ`, `HasSum (1_{x ∈ S_s} w(x)) (∑'_{y ∈ S_{s+1}} w(y) ρ_1(y))`!
  have hshift : ∀ s : ℤ,
      HasSum (fun x : ℕ => if inPhaseSliceZ r s x then divWeight B x else 0)
        (∑' y : ℕ, if inPhaseSliceZ r (s + 1) y then divWeight B y * syrDensity 1 y else 0) := by
    intro s
    refine tsum_phaseSlice_eq_tsum_fibers_36a (divWeight_nonneg B) (fun y hy => ?_) (hrho1_sum (s + 1))
    simpa [syrOdd_one_eq_syr_36a] using divWeight_backward_fiber_hasSum B (inPhaseSliceZ_inDivComp hr hy) 1
  have hs_t := hshift t
  have hhas_t : HasSum (fun x : ℕ => if inPhaseSliceZ r t x then divWeight B x else 0) (phaseMass B r t) := by
    unfold phaseMass; exact hs_t.summable.hasSum
  have hpos_t : 0 < phaseMass B r t := by
    obtain ⟨x₀, hx₀⟩ := inPhaseSliceZ_nonempty B hr t
    have hle := hhas_t.summable.le_tsum x₀ (fun x _ => by split_ifs <;> [exact divWeight_nonneg B x; exact le_rfl])
    simp only [hx₀, ↓reduceIte] at hle
    exact lt_of_lt_of_le (divWeight_pos (inPhaseSliceZ_inDivComp hr hx₀)) hle
  have hprev : HasSum (fun y : ℕ => if inPhaseSliceZ r t y then divWeight B y * syrDensity 1 y else 0)
      (phaseMass B r (t - 1)) := by
    have h1 := hshift (t - 1)
    rw [show t - 1 + 1 = t by omega] at h1
    have heq : phaseMass B r (t - 1) =
        ∑' y : ℕ, if inPhaseSliceZ r t y then divWeight B y * syrDensity 1 y else 0 := h1.tsum_eq
    rw [heq]
    exact (hrho1_sum t).hasSum
  exact ⟨hhas_t, hpos_t, hprev⟩

theorem muWeight_hasSum_one (B : DivComp) {r : ℕ} (hr : inDivComp B r) (t : ℤ) :
    HasSum (muWeight B r t) 1 := by
  have hsp := phaseMass_spec B hr t
  have h1 := hsp.1.div_const (phaseMass B r t)
  rw [div_self hsp.2.1.ne'] at h1
  refine h1.congr_fun fun x => ?_
  unfold muWeight; split_ifs <;> simp

/-- **Pillar 2.1 (`h_weighted_flow_pushforward_and_ray_concentration`):**
For every `B : DivComp` and `r ∈ B`, the `h`-weighted phase measures `ν_t` are probability
measures on `S_t(r)` satisfying exact pushforward `U_* ν_t = ν_{t+1}` for all `t : ℤ` and
complete forward-ray concentration `ν_t({r_t}) → 1` along `r_t = U^t r`. -/
theorem h_weighted_flow_pushforward_and_ray_concentration (B : DivComp) {r : ℕ} (hr : inDivComp B r) :
    (∀ t : ℤ, HasSum (nuWeight B r t) 1) ∧
    (∀ t : ℤ, ∀ z : ℕ,
      HasSum (fun x : ℕ => if x % 2 = 1 ∧ syr x = z then nuWeight B r t x else 0)
        (nuWeight B r (t + 1) z)) ∧
    Tendsto (fun t : ℕ => nuWeight B r (t : ℤ) (syrOdd r t)) atTop (nhds 1) := by
  have hF_pos : 0 < divFlux B := divFlux_pos B
  refine ⟨fun t => ?_, fun t z => ?_, ?_⟩
  · have h1 := (phase_slice_fatou_eq_int B hr t).div_const (divFlux B)
    rw [div_self hF_pos.ne'] at h1
    refine h1.congr_fun fun x => ?_
    unfold nuWeight; split_ifs <;> simp
  · by_cases hz : inPhaseSliceZ r (t + 1) z
    · have h1 := ((syrLimit_fixed_point hz.1).mul_left (divWeight B z)).div_const (divFlux B)
      have hrhs : divWeight B z * syrLimit z / divFlux B = nuWeight B r (t + 1) z := by
        unfold nuWeight; simp [hz]
      rw [hrhs] at h1
      refine h1.congr_fun fun x => ?_
      split_ifs with hx
      · have hxs : inPhaseSliceZ r t x := (inPhaseSliceZ_syr_iff r t hx.1).mpr (hx.2.symm ▸ hz)
        unfold nuWeight
        simp only [hxs, ↓reduceIte]
        rw [divWeight_step B hx.1, hx.2]; ring
      · simp
    · have h0 : nuWeight B r (t + 1) z = 0 := by unfold nuWeight; simp [hz]
      rw [h0]
      have hfn : (fun x : ℕ => if x % 2 = 1 ∧ syr x = z then nuWeight B r t x else 0) = fun _ => 0 := by
        funext x; split_ifs with hx
        · have hnot : ¬ inPhaseSliceZ r t x := fun h => hz (hx.2 ▸ (inPhaseSliceZ_syr_iff r t hx.1).mp h)
          unfold nuWeight; simp [hnot]
        · rfl
      rw [hfn]; exact hasSum_zero
  · have h1 := rDiscInf_tendsto_one_of_divergent hr.1.1 hr.1.2
    have h2 := divergent_ray_linear_spike B hr
    have hquot : Tendsto (fun t : ℕ =>
        rDiscInf (syrOdd r t) * (syrLimit (syrOdd r t) / (syrOdd r t : ℝ)) / divFlux B)
        atTop (nhds (1 * divFlux B / divFlux B)) :=
      (h1.mul h2).div_const (divFlux B)
    rw [one_mul, div_self hF_pos.ne'] at hquot
    refine hquot.congr fun t => ?_
    have hmem : inPhaseSliceZ r (t : ℤ) (syrOdd r t) :=
      ⟨syrOdd_odd_36a hr.1.1 t, 0, t, by omega, by rw [syrOdd_zero_36a]⟩
    have hin : inDivComp B (syrOdd r t) := (inDivComp_syrOdd_iff hr.1.1 t).mp hr
    unfold nuWeight divWeight
    simp only [hmem, hin, ↓reduceIte]; ring

/-- **Pillar 2.2a (`sibling_fiber_geometric_weights`):**
For every `B : DivComp` and odd `y ∈ B` with `3 ∤ y`:
1. `syr (4 * x + 1) = syr x` and `divWeight B (4 * x + 1) = (1 / 4) * divWeight B x`,
2. `divWeight B (sibling y j) = (1 / 4 : ℝ) ^ j * divWeight B (sibling y 0)`,
3. Exact conditional fiber probability `divWeight B (sibling y j) = (3 / 4^{j + 1}) * F_B(y)`. -/
theorem sibling_fiber_geometric_weights (B : DivComp) :
    (∀ x : ℕ, x % 2 = 1 →
      syr (4 * x + 1) = syr x ∧ syrVal (4 * x + 1) = syrVal x + 2 ∧
      divWeight B (4 * x + 1) = (1 / 4 : ℝ) * divWeight B x) ∧
    (∀ y : ℕ, inDivComp B y → ¬ 3 ∣ y → ∀ j : ℕ,
      divWeight B (sibling y j) = (1 / 4 : ℝ) ^ j * divWeight B (sibling y 0) ∧
      divWeight B (sibling y j) =
        (3 / (4 : ℝ) ^ (j + 1)) *
          ∑' x : ℕ, if x % 2 = 1 ∧ syr x = y then divWeight B x else 0) := by
  have hfour : ∀ x : ℕ, x % 2 = 1 →
      syr (4 * x + 1) = syr x ∧ syrVal (4 * x + 1) = syrVal x + 2 ∧
      divWeight B (4 * x + 1) = (1 / 4 : ℝ) * divWeight B x := by
    intro x hx
    have hsp := (syr_spec_36a x).1
    have h4eq : 2 ^ (syrVal x + 2) * syr x = 3 * (4 * x + 1) + 1 := by
      rw [pow_add]; norm_num; linarith
    have hu := twoVal_unique_36a (syr_spec_36a x).2 h4eq
    have hsyr4 : syr (4 * x + 1) = syr x := by
      change (3 * (4 * x + 1) + 1) / 2 ^ twoVal (3 * (4 * x + 1) + 1) = syr x
      rw [hu.1, hu.2]
    have hval4 : syrVal (4 * x + 1) = syrVal x + 2 := hu.1
    refine ⟨hsyr4, hval4, ?_⟩
    rw [divWeight_step B (by omega : (4 * x + 1) % 2 = 1), divWeight_step B hx, hsyr4, hval4, pow_add]
    ring
  refine ⟨hfour, fun y hy h3 j => ?_⟩
  have hpow : ∀ k : ℕ, divWeight B (sibling y k) = (1 / 4 : ℝ) ^ k * divWeight B (sibling y 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sibling_succ hy.1.1 h3 k, (hfour (sibling y k) (sibling_spec_36a hy.1.1 h3 k).2.1).2.2, ih, pow_succ']
      ring
  have hfib_eq : (∑' x : ℕ, if x % 2 = 1 ∧ syr x = y then divWeight B x else 0) =
      (4 / 3 : ℝ) * divWeight B (sibling y 0) := by
    have hbij := sibling_bij_36a hy.1.1 h3
    have hgeom : HasSum (fun k : ℕ => (1 / 4 : ℝ) ^ k * divWeight B (sibling y 0))
        ((4 / 3 : ℝ) * divWeight B (sibling y 0)) := by
      have h1 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).mul_right (divWeight B (sibling y 0))
      have hr : (1 - 1 / 4 : ℝ)⁻¹ = 4 / 3 := by norm_num
      rwa [hr] at h1
    have hlift : HasSum (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then divWeight B x else 0)
        ((4 / 3 : ℝ) * divWeight B (sibling y 0)) := by
      refine (hbij.1.hasSum_iff ?_).mp ?_
      · intro x hx
        split_ifs with h
        · exfalso; obtain ⟨k, hk⟩ := (hbij.2 x).mp h; exact hx ⟨k, hk⟩
        · rfl
      · refine hgeom.congr_fun fun k => ?_
        dsimp only [Function.comp_apply]
        have hs := sibling_spec_36a hy.1.1 h3 k
        simp only [hs.2.1, hs.2.2.2, and_self, ↓reduceIte, hpow k]
    exact hlift.tsum_eq
  refine ⟨hpow j, ?_⟩
  rw [hpow j, hfib_eq, pow_succ', one_div_pow]
  field_simp [show (4 : ℝ) ^ j ≠ 0 by positivity]

/-- **Pillar 2.2b (`unweighted_phase_atom_le_three_fourths`):**
For every `B : DivComp`, `r ∈ B`, every integer phase `t : ℤ`, and every point `x ∈ S_t(r)`,
`μ_t({x}) ≤ 3 / 4` (so unlike `ν_t`, the unweighted measure `μ_t` never concentrates on the forward ray). -/
theorem unweighted_phase_atom_le_three_fourths (B : DivComp) {r : ℕ} (hr : inDivComp B r)
    (t : ℤ) {x : ℕ} (hx : inPhaseSliceZ r t x) :
    muWeight B r t x ≤ 3 / 4 := by
  set y := syr x
  have hy_sl : inPhaseSliceZ r (t + 1) y := (inPhaseSliceZ_syr_iff r t hx.1).mp hx
  have hy_in : inDivComp B y := inPhaseSliceZ_inDivComp hr hy_sl
  have hy_n3 : ¬ 3 ∣ y := syr_not_dvd_three_36a x
  have hsp := phaseMass_spec B hr t
  have hbij := sibling_bij_36a hy_sl.1 hy_n3
  obtain ⟨j, hj⟩ := (hbij.2 x).mp ⟨hx.1, rfl⟩
  have hgeom := (sibling_fiber_geometric_weights B).2 y hy_in hy_n3 j
  have hfib_sum : Summable (fun z : ℕ => if z % 2 = 1 ∧ syr z = y then divWeight B z else 0) := by
    simpa [syrOdd_one_eq_syr_36a] using (divWeight_backward_fiber_hasSum B hy_in 1).summable
  have hfib_le : (∑' z : ℕ, if z % 2 = 1 ∧ syr z = y then divWeight B z else 0) ≤ phaseMass B r t := by
    rw [← hsp.1.tsum_eq]
    refine hfib_sum.tsum_le_tsum (fun z => ?_) hsp.1.summable
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 ((inPhaseSliceZ_syr_iff r t h1.1).mpr (h1.2.symm ▸ hy_sl))
    · exact divWeight_nonneg B z
    · exact le_rfl
  have hcoef : (3 / (4 : ℝ) ^ (j + 1)) ≤ 3 / 4 := by
    have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (j + 1) := by
      calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (4 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4
  have hwx_le : divWeight B x ≤ (3 / 4 : ℝ) * phaseMass B r t := by
    rw [← hj, hgeom.2]
    have hfib_nn : 0 ≤ ∑' z : ℕ, if z % 2 = 1 ∧ syr z = y then divWeight B z else 0 :=
      tsum_nonneg fun z => by split_ifs <;> [exact divWeight_nonneg B z; exact le_rfl]
    exact mul_le_mul hcoef hfib_le hfib_nn (by norm_num)
  unfold muWeight
  simp only [hx, ↓reduceIte]
  exact (div_le_iff₀ hsp.2.1).mpr hwx_le

/-- Lifting The Exponent (LTE) at `p = 3`: for every `d ≥ 1`, `v_3(4^d - 1) = 1 + v_3(d)`. -/
theorem padicValNat_three_four_pow_sub_one :
    ∀ d : ℕ, 1 ≤ d → padicValNat 3 (4 ^ d - 1) = 1 + padicValNat 3 d := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  simp only [Nat.padicValNat_def]
  have h4pow_mod3 : ∀ t : ℕ, (4 ^ t) % 3 = 1 := fun t => by
    induction t with
    | zero => simp
    | succ k ihk => rw [pow_succ, Nat.mul_mod, ihk]
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd
    have h4pos : 0 < 4 ^ d - 1 := by
      have : 4 ≤ 4 ^ d := le_trans (by norm_num : 4 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by decide) hd)
      omega
    by_cases h3d : 3 ∣ d
    · obtain ⟨m, rfl⟩ := h3d
      have hm1 : 1 ≤ m := by omega
      have hlt : m < 3 * m := by omega
      have h4m_ge : 4 ≤ 4 ^ m := le_trans (by norm_num : 4 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by decide) hm1)
      have hfac : 4 ^ (3 * m) - 1 = (4 ^ m - 1) * (4 ^ (2 * m) + 4 ^ m + 1) := by
        zify [show 1 ≤ 4 ^ (3 * m) by omega, show 1 ≤ 4 ^ m by omega]
        rw [show 3 * m = m * 3 by omega, show 2 * m = m * 2 by omega, pow_mul, pow_mul]
        ring
      have h4m_mod3 : (4 ^ m) % 3 = 1 := h4pow_mod3 m
      have hquad_mod9 : (4 ^ (2 * m) + 4 ^ m + 1) % 9 = 3 := by
        obtain ⟨q, hq⟩ : ∃ q, 4 ^ m = 3 * q + 1 := ⟨4 ^ m / 3, by omega⟩
        have h2m : 4 ^ (2 * m) = (4 ^ m) ^ 2 := by rw [Nat.mul_comm, pow_mul]
        rw [h2m, hq]
        have hexp : (3 * q + 1) ^ 2 + (3 * q + 1) + 1 = 9 * (q ^ 2 + q) + 3 := by ring
        rw [hexp]; omega
      have hquad_val : multiplicity 3 (4 ^ (2 * m) + 4 ^ m + 1) = 1 := by
        have hne : 4 ^ (2 * m) + 4 ^ m + 1 ≠ 0 := by omega
        have hd3 : 3 ^ 1 ∣ 4 ^ (2 * m) + 4 ^ m + 1 := by omega
        have hnd9 : ¬ 3 ^ 2 ∣ 4 ^ (2 * m) + 4 ^ m + 1 := by omega
        have hge := (multiplicity_dvd_iff_le hne).mp hd3
        have hlt2 : ¬ 2 ≤ multiplicity 3 (4 ^ (2 * m) + 4 ^ m + 1) := fun h => hnd9 ((multiplicity_dvd_iff_le hne).mpr h)
        omega
      have h4m1_ne : 4 ^ m - 1 ≠ 0 := by omega
      have hquad_ne : 4 ^ (2 * m) + 4 ^ m + 1 ≠ 0 := by omega
      rw [hfac, Nat.multiplicity_mul h4m1_ne hquad_ne, ih m hlt hm1, hquad_val,
        Nat.multiplicity_mul (by decide : (3 : ℕ) ≠ 0) (by omega : m ≠ 0), Nat.Prime.multiplicity_self]
      omega
    · -- `¬ 3 ∣ d`: `4^d % 9 ∈ {4, 7}`, so `3 ∣ (4^d - 1)` and `¬ 9 ∣ (4^d - 1)`!
      have hmod9 : ∀ k : ℕ, (4 ^ k) % 9 = if k % 3 = 0 then 1 else if k % 3 = 1 then 4 else 7 := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ, Nat.mul_mod, ihk]
          split_ifs <;> omega
      have hsub_mod9 : (4 ^ d - 1) % 9 = 3 ∨ (4 ^ d - 1) % 9 = 6 := by
        have hm := hmod9 d
        have hd_mod : d % 3 = 1 ∨ d % 3 = 2 := by omega
        have h4ge : 1 ≤ 4 ^ d := Nat.one_le_pow d 4 (by decide)
        rcases hd_mod with h1 | h2
        · left; simp only [h1, show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte] at hm; omega
        · right; simp only [h2, show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte] at hm; omega
      have hd3 : 3 ^ 1 ∣ 4 ^ d - 1 := by omega
      have hnd9 : ¬ 3 ^ 2 ∣ 4 ^ d - 1 := by omega
      have hge := (multiplicity_dvd_iff_le h4pos.ne').mp hd3
      have hlt2 : ¬ 2 ≤ multiplicity 3 (4 ^ d - 1) := fun h => hnd9 ((multiplicity_dvd_iff_le h4pos.ne').mpr h)
      have hv0 : multiplicity 3 d = 0 := multiplicity_eq_zero_of_not_dvd h3d
      omega

/-- **Pillar 2.3a (`sibling_three_adic_valuation_isometry`):**
For every odd `y` with `3 ∤ y` and all `i < j`,
`v_3(x_j - x_i) = v_3(j - i)`. -/
theorem sibling_three_adic_valuation_isometry {y : ℕ} (hy : y % 2 = 1) (h3 : ¬ 3 ∣ y)
    {i j : ℕ} (hij : i < j) :
    padicValNat 3 (sibling y j - sibling y i) = padicValNat 3 (j - i) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  simp only [Nat.padicValNat_def]
  have hi := (sibling_spec_36a hy h3 i).1
  have hj := (sibling_spec_36a hy h3 j).1
  have hlt_sib : sibling y i < sibling y j := by
    have hpow : 2 ^ (syrMinVal y + 2 * i) < 2 ^ (syrMinVal y + 2 * j) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    have hy_pos : 0 < y := by omega
    nlinarith
  have hdiff_eq : 3 * (sibling y j - sibling y i) =
      2 ^ (syrMinVal y + 2 * i) * y * (4 ^ (j - i) - 1) := by
    have hpow : 2 ^ (syrMinVal y + 2 * j) = 2 ^ (syrMinVal y + 2 * i) * 4 ^ (j - i) := by
      have : 4 ^ (j - i) = 2 ^ (2 * (j - i)) := by rw [pow_mul]; norm_num
      rw [this, ← pow_add]; congr 1; omega
    have h4ge : 1 ≤ 4 ^ (j - i) := Nat.one_le_pow _ 4 (by decide)
    zify [hlt_sib.le, h4ge]
    have hiZ : 3 * (sibling y i : ℤ) + 1 = (2 ^ (syrMinVal y + 2 * i) * y : ℕ) := by exact_mod_cast hi
    have hjZ : 3 * (sibling y j : ℤ) + 1 = (2 ^ (syrMinVal y + 2 * j) * y : ℕ) := by exact_mod_cast hj
    have hpowZ : (2 ^ (syrMinVal y + 2 * j) : ℤ) = (2 ^ (syrMinVal y + 2 * i) : ℤ) * (4 ^ (j - i) : ℤ) := by
      exact_mod_cast hpow
    push_cast at hiZ hjZ ⊢
    rw [hpowZ] at hjZ
    linarith
  have hval := congrArg (multiplicity 3) hdiff_eq
  have hy_ne : y ≠ 0 := by omega
  have h2_ne : 2 ^ (syrMinVal y + 2 * i) ≠ 0 := by positivity
  have h4_ne : 4 ^ (j - i) - 1 ≠ 0 := by
    have : 4 ≤ 4 ^ (j - i) := le_trans (by norm_num : 4 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hlte : multiplicity 3 (4 ^ (j - i) - 1) = 1 + multiplicity 3 (j - i) := by
    simpa only [Nat.padicValNat_def] using padicValNat_three_four_pow_sub_one (j - i) (by omega)
  rw [Nat.multiplicity_mul (by decide) (by omega), Nat.Prime.multiplicity_self,
    Nat.multiplicity_mul (Nat.mul_ne_zero h2_ne hy_ne) h4_ne,
    Nat.multiplicity_mul h2_ne hy_ne,
    Nat.multiplicity_pow (p := 3) 2 (syrMinVal y + 2 * i),
    multiplicity_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2),
    multiplicity_eq_zero_of_not_dvd h3, hlte] at hval
  omega

/-- Exact periodic bijection of `sibling y` modulo `3^m` (`m ≥ 1`). -/
private theorem sibling_mod_three_pow_unique_36a {y : ℕ} (hy : y % 2 = 1) (h3 : ¬ 3 ∣ y)
    {m : ℕ} (_hm : 1 ≤ m) (b : ℕ) :
    ∃ r₀ : ℕ, r₀ < 3 ^ m ∧ ∀ j : ℕ, sibling y j % 3 ^ m = b % 3 ^ m ↔ j % 3 ^ m = r₀ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  set M := 3 ^ m
  have hM_pos : 0 < M := by positivity
  -- Congruence criterion: `sibling y i ≡ sibling y j [MOD 3^m] ↔ i ≡ j [MOD 3^m]`
  have hcong : ∀ i j : ℕ, sibling y i % M = sibling y j % M ↔ i % M = j % M := by
    have hlt_case : ∀ i j : ℕ, i < j → (sibling y i % M = sibling y j % M ↔ i % M = j % M) := by
      intro i j hij
      have h1 := (sibling_spec_36a hy h3 i).1
      have h2 := (sibling_spec_36a hy h3 j).1
      have hlt_s : sibling y i < sibling y j := by
        have hpow : 2 ^ (syrMinVal y + 2 * i) < 2 ^ (syrMinVal y + 2 * j) :=
          Nat.pow_lt_pow_right (by decide) (by omega)
        have : 0 < y := by omega
        nlinarith
      have hiso : multiplicity 3 (sibling y j - sibling y i) = multiplicity 3 (j - i) := by
        simpa only [Nat.padicValNat_def] using sibling_three_adic_valuation_isometry hy h3 hij
      change sibling y i ≡ sibling y j [MOD M] ↔ i ≡ j [MOD M]
      rw [Nat.modEq_iff_dvd' hlt_s.le, Nat.modEq_iff_dvd' hij.le]
      rw [multiplicity_dvd_iff_le (by omega), multiplicity_dvd_iff_le (by omega), hiso]
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hlt_case i j hij
    · simp
    · simpa [eq_comm] using hlt_case j i hji
  -- `Fin M → Fin M` via `r ↦ ⟨sibling y r % M, ...⟩` is injective hence surjective!
  let f : Fin M → Fin M := fun r => ⟨sibling y r.1 % M, Nat.mod_lt _ hM_pos⟩
  have hfinj : Function.Injective f := by
    intro r₁ r₂ heq
    have hmod : sibling y r₁.1 % M = sibling y r₂.1 % M := congrArg Fin.val heq
    have hr := (hcong r₁.1 r₂.1).mp hmod
    rw [Nat.mod_eq_of_lt r₁.2, Nat.mod_eq_of_lt r₂.2] at hr
    exact Fin.ext hr
  have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
  obtain ⟨r₀, hr₀⟩ := hfsurj ⟨b % M, Nat.mod_lt _ hM_pos⟩
  refine ⟨r₀.1, r₀.2, fun j => ?_⟩
  have hr₀_eq : sibling y r₀.1 % M = b % M := congrArg Fin.val hr₀
  rw [← hr₀_eq, hcong j r₀.1, Nat.mod_eq_of_lt r₀.2]

/-- Exact geometric weight of a single residue class `r₀ < M` in `{j : ℕ}` under `3 / 4^{j + 1}`:
`∑'_{j ≡ r₀ (mod M)} 3 / 4^{j + 1} = 3 * 4^{M - 1 - r₀} / (4^M - 1)`. -/
private theorem geom_residue_class_hasSum_36a {M r₀ : ℕ} (hM : 1 ≤ M) (hr₀ : r₀ < M) :
    HasSum (fun j : ℕ => if j % M = r₀ then 3 / (4 : ℝ) ^ (j + 1) else 0)
      (3 * (4 : ℝ) ^ (M - 1 - r₀) / ((4 : ℝ) ^ M - 1)) := by
  have hM_pos : 0 < M := by omega
  have h4M_gt1 : (1 : ℝ) < (4 : ℝ) ^ M := by
    calc (1 : ℝ) < (4 : ℝ) ^ 1 := by norm_num
      _ ≤ (4 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hM
  have hgeom : HasSum (fun k : ℕ => (3 / (4 : ℝ) ^ (r₀ + 1)) * ((1 / (4 : ℝ) ^ M) ^ k))
      ((3 / (4 : ℝ) ^ (r₀ + 1)) * (1 - 1 / (4 : ℝ) ^ M)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity)
      ((div_lt_one (by positivity)).mpr h4M_gt1)).mul_left _
  have hrhs : (3 / (4 : ℝ) ^ (r₀ + 1)) * (1 - 1 / (4 : ℝ) ^ M)⁻¹ =
      3 * (4 : ℝ) ^ (M - 1 - r₀) / ((4 : ℝ) ^ M - 1) := by
    have h4M_ne : (4 : ℝ) ^ M ≠ 0 := by positivity
    have h4M1_ne : (4 : ℝ) ^ M - 1 ≠ 0 := by linarith
    have h4r_ne : (4 : ℝ) ^ (r₀ + 1) ≠ 0 := by positivity
    have hsplit : (4 : ℝ) ^ M = (4 : ℝ) ^ (r₀ + 1) * (4 : ℝ) ^ (M - 1 - r₀) := by
      rw [← pow_add]; congr 1; omega
    have hinv : (1 - 1 / (4 : ℝ) ^ M)⁻¹ = (4 : ℝ) ^ M / ((4 : ℝ) ^ M - 1) := by
      field_simp [h4M_ne, h4M1_ne]
    rw [hinv, hsplit]
    field_simp [h4r_ne, h4M1_ne]
  rw [hrhs] at hgeom
  have hinj : Function.Injective (fun k : ℕ => r₀ + k * M) := fun k₁ k₂ heq => by
    dsimp only at heq
    exact Nat.eq_of_mul_eq_mul_right hM_pos (by omega)
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro j hj
    split_ifs with hmod
    · exfalso; apply hj
      refine ⟨j / M, ?_⟩
      dsimp only
      have hdm := Nat.mod_add_div j M
      rw [mul_comm M (j / M), hmod] at hdm
      exact hdm
    · rfl
  · refine hgeom.congr_fun fun k => ?_
    dsimp only [Function.comp_apply]
    have hmod : (r₀ + k * M) % M = r₀ := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₀]
    simp only [hmod, ↓reduceIte, one_div_pow, ← pow_mul, mul_comm M k]
    rw [show r₀ + k * M + 1 = (r₀ + 1) + k * M by omega, pow_add]
    field_simp [show (4 : ℝ) ^ (r₀ + 1) ≠ 0 by positivity, show (4 : ℝ) ^ (k * M) ≠ 0 by positivity]

/-- **Pillar 2.3b (`phase_slice_mod_three_pow_bounds`):**
For every `B : DivComp`, `r ∈ B`, every integer phase `t : ℤ`, every `m ≥ 1`, and every residue `b : ℕ`:
`3 / (4^{3^m} - 1) ≤ μ_t(b mod 3^m) ≤ 3 * 4^{3^m - 1} / (4^{3^m} - 1)`. -/
theorem phase_slice_mod_three_pow_bounds (B : DivComp) {r : ℕ} (hr : inDivComp B r)
    (t : ℤ) {m : ℕ} (hm : 1 ≤ m) (b : ℕ) :
    (3 : ℝ) / ((4 : ℝ) ^ (3 ^ m) - 1) ≤
      (∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % 3 ^ m = b % 3 ^ m then muWeight B r t x else 0) ∧
    (∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % 3 ^ m = b % 3 ^ m then muWeight B r t x else 0) ≤
      3 * (4 : ℝ) ^ (3 ^ m - 1) / ((4 : ℝ) ^ (3 ^ m) - 1) := by
  set M := 3 ^ m
  have hM1 : 1 ≤ M := Nat.one_le_pow m 3 (by decide)
  have h4M_sub : (0 : ℝ) < (4 : ℝ) ^ M - 1 := by
    have : (4 : ℝ) ≤ (4 : ℝ) ^ M := le_trans (by norm_num : (4 : ℝ) ≤ 4 ^ 1) (pow_le_pow_right₀ (by norm_num) hM1)
    linarith
  have hsp := phaseMass_spec B hr t
  -- Fiberwise weight of `{x odd | syr x = y ∧ x % M = b % M}`
  let F : ℕ → ℝ := fun y => ∑' x : ℕ, if x % 2 = 1 ∧ syr x = y then divWeight B x else 0
  let G : ℕ → ℝ := fun y => ∑' x : ℕ, if x % 2 = 1 ∧ syr x = y ∧ x % M = b % M then divWeight B x else 0
  have hF_eq : ∀ y : ℕ, inPhaseSliceZ r (t + 1) y →
      F y = divWeight B y * syrDensity 1 y := fun y hy => by
    simpa [F, syrOdd_one_eq_syr_36a] using (divWeight_backward_fiber_hasSum B (inPhaseSliceZ_inDivComp hr hy) 1).tsum_eq
  have hF_hasSum : HasSum (fun y : ℕ => if inPhaseSliceZ r (t + 1) y then F y else 0) (phaseMass B r t) := by
    have h1 := (phaseMass_spec B hr (t + 1)).2.2
    rw [show t + 1 - 1 = t by omega] at h1
    refine h1.congr_fun fun y => ?_
    split_ifs with hy
    · exact hF_eq y hy
    · rfl
  have hfib_G : ∀ y : ℕ, inPhaseSliceZ r (t + 1) y →
      HasSum (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then (if x % M = b % M then divWeight B x else 0) else 0) (G y) ∧
      ((3 : ℝ) / ((4 : ℝ) ^ M - 1)) * F y ≤ G y ∧
      G y ≤ (3 * (4 : ℝ) ^ (M - 1) / ((4 : ℝ) ^ M - 1)) * F y := by
    intro y hy
    by_cases h3 : 3 ∣ y
    · have hzeroF : F y = 0 := by
        rw [hF_eq y hy, syrDensity_zero_of_dvd_three le_rfl h3, mul_zero]
      have hfn0 : (fun x : ℕ => if x % 2 = 1 ∧ syr x = y ∧ x % M = b % M then divWeight B x else 0) = fun _ => 0 := by
        funext x; split_ifs with h
        · exfalso; exact syr_not_dvd_three_36a x (h.2.1.symm ▸ h3)
        · rfl
      have hzeroG : G y = 0 := by simp [G, hfn0]
      refine ⟨?_, by simp [hzeroF, hzeroG], by simp [hzeroF, hzeroG]⟩
      rw [hzeroG]
      have hfn1 : (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then (if x % M = b % M then divWeight B x else 0) else 0) = fun _ => 0 := by
        funext x; split_ifs with h
        · exfalso; exact syr_not_dvd_three_36a x (h.2.symm ▸ h3)
        · rfl
        · rfl
      rw [hfn1]; exact hasSum_zero
    · have hy_in : inDivComp B y := inPhaseSliceZ_inDivComp hr hy
      obtain ⟨r₀, hr₀, hiff⟩ := sibling_mod_three_pow_unique_36a hy.1 h3 hm b
      have hbij := sibling_bij_36a hy.1 h3
      have hgeom := (geom_residue_class_hasSum_36a hM1 hr₀).mul_right (F y)
      have hG_has : HasSum (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then
            (if x % M = b % M then divWeight B x else 0) else 0)
          ((3 * (4 : ℝ) ^ (M - 1 - r₀) / ((4 : ℝ) ^ M - 1)) * F y) := by
        refine (hbij.1.hasSum_iff ?_).mp ?_
        · intro x hx
          by_cases h : x % 2 = 1 ∧ syr x = y
          · exfalso; obtain ⟨j, hj⟩ := (hbij.2 x).mp h; exact hx ⟨j, hj⟩
          · simp [h]
        · refine hgeom.congr_fun fun j => ?_
          dsimp only [Function.comp_apply]
          have hs := sibling_spec_36a hy.1 h3 j
          have hwt := ((sibling_fiber_geometric_weights B).2 y hy_in h3 j).2
          have hiff_j : sibling y j % M = b % M ↔ j % M = r₀ := hiff j
          simp only [hs.2.1, hs.2.2.2, and_self, ↓reduceIte, hiff_j]
          split_ifs
          · simpa [F] using hwt
          · ring
      have hG_eq : G y = (3 * (4 : ℝ) ^ (M - 1 - r₀) / ((4 : ℝ) ^ M - 1)) * F y := by
        have heq := hG_has.tsum_eq
        rw [← heq]; unfold G; refine tsum_congr fun x => by split_ifs <;> tauto
      have hF_nn : 0 ≤ F y := tsum_nonneg fun x => by split_ifs <;> [exact divWeight_nonneg B x; exact le_rfl]
      refine ⟨hG_eq ▸ hG_has, ?_, ?_⟩
      · rw [hG_eq]
        refine mul_le_mul_of_nonneg_right ?_ hF_nn
        refine div_le_div_of_nonneg_right ?_ h4M_sub.le
        have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ (M - 1 - r₀) := one_le_pow₀ (by norm_num)
        linarith
      · rw [hG_eq]
        refine mul_le_mul_of_nonneg_right ?_ hF_nn
        refine div_le_div_of_nonneg_right ?_ h4M_sub.le
        have hle : (4 : ℝ) ^ (M - 1 - r₀) ≤ (4 : ℝ) ^ (M - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
  have hG_sum : Summable (fun y : ℕ => if inPhaseSliceZ r (t + 1) y then G y else 0) := by
    refine (hF_hasSum.summable.mul_left (3 * (4 : ℝ) ^ (M - 1) / ((4 : ℝ) ^ M - 1))).of_nonneg_of_le
      (fun y => by
        by_cases hy : inPhaseSliceZ r (t + 1) y
        · simp only [hy, ↓reduceIte]; exact tsum_nonneg fun x => by split_ifs <;> [exact divWeight_nonneg B x; exact le_rfl]
        · simp [hy])
      fun y => ?_
    split_ifs with hy
    · exact (hfib_G y hy).2.2
    · simp
  have hslice_G := tsum_phaseSlice_eq_tsum_fibers_36a
    (f := fun x => if x % M = b % M then divWeight B x else 0)
    (fun x => by split_ifs <;> [exact divWeight_nonneg B x; exact le_rfl])
    (fun y hy => (hfib_G y hy).1) hG_sum
  have htot_eq : (∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % M = b % M then divWeight B x else 0) =
      ∑' y : ℕ, if inPhaseSliceZ r (t + 1) y then G y else 0 := by
    rw [← hslice_G.tsum_eq]
    refine tsum_congr fun x => by split_ifs <;> tauto
  have hmu_eq : (∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % M = b % M then muWeight B r t x else 0) =
      (∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % M = b % M then divWeight B x else 0) / phaseMass B r t := by
    rw [← tsum_div_const]
    refine tsum_congr fun x => ?_
    unfold muWeight; split_ifs <;> simp_all
  rw [hmu_eq, htot_eq]
  have hlow : ((3 : ℝ) / ((4 : ℝ) ^ M - 1)) * phaseMass B r t ≤
      ∑' y : ℕ, if inPhaseSliceZ r (t + 1) y then G y else 0 := by
    rw [← hF_hasSum.tsum_eq, ← tsum_mul_left]
    refine (hF_hasSum.summable.mul_left _).tsum_le_tsum (fun y => ?_) hG_sum
    split_ifs with hy
    · exact (hfib_G y hy).2.1
    · simp
  have hhigh : (∑' y : ℕ, if inPhaseSliceZ r (t + 1) y then G y else 0) ≤
      (3 * (4 : ℝ) ^ (M - 1) / ((4 : ℝ) ^ M - 1)) * phaseMass B r t := by
    rw [← hF_hasSum.tsum_eq, ← tsum_mul_left]
    refine hG_sum.tsum_le_tsum (fun y => ?_) (hF_hasSum.summable.mul_left _)
    split_ifs with hy
    · exact (hfib_G y hy).2.2
    · simp
  exact ⟨(le_div_iff₀ hsp.2.1).mpr hlow, (div_le_iff₀ hsp.2.1).mpr hhigh⟩

/-- **Pillar 2.4a (`phase_slice_mod_three_hull`):**
On every phase slice `S_t(r)` (`t : ℤ`), the mod-`3` distribution
`(μ_t(0 mod 3), μ_t(1 mod 3), μ_t(2 mod 3))` lies in the exact convex hull of the three cyclic
rotations of `(16, 4, 1) / 21`. -/
theorem phase_slice_mod_three_hull (B : DivComp) {r : ℕ} (hr : inDivComp B r) (t : ℤ) :
    ∃ p₀ p₁ p₂ : ℝ, 0 ≤ p₀ ∧ 0 ≤ p₁ ∧ 0 ≤ p₂ ∧ p₀ + p₁ + p₂ = 1 ∧
      (∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % 3 = 0 then muWeight B r t x else 0) =
        (16 / 21 : ℝ) * p₀ + (1 / 21 : ℝ) * p₁ + (4 / 21 : ℝ) * p₂ ∧
      (∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % 3 = 1 then muWeight B r t x else 0) =
        (4 / 21 : ℝ) * p₀ + (16 / 21 : ℝ) * p₁ + (1 / 21 : ℝ) * p₂ ∧
      (∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % 3 = 2 then muWeight B r t x else 0) =
        (1 / 21 : ℝ) * p₀ + (4 / 21 : ℝ) * p₁ + (16 / 21 : ℝ) * p₂ := by
  have hsp := phaseMass_spec B hr t
  let F : ℕ → ℝ := fun y => ∑' x : ℕ, if x % 2 = 1 ∧ syr x = y then divWeight B x else 0
  have hF_nn : ∀ y : ℕ, 0 ≤ F y := fun y =>
    tsum_nonneg fun x => by split_ifs <;> [exact divWeight_nonneg B x; exact le_rfl]
  have hF_hasSum : HasSum (fun y : ℕ => if inPhaseSliceZ r (t + 1) y then F y else 0) (phaseMass B r t) := by
    have h1 := (phaseMass_spec B hr (t + 1)).2.2
    rw [show t + 1 - 1 = t by omega] at h1
    refine h1.congr_fun fun y => ?_
    split_ifs with hy
    · simpa [F, syrOdd_one_eq_syr_36a] using
        (divWeight_backward_fiber_hasSum B (inPhaseSliceZ_inDivComp hr hy) 1).tsum_eq
    · rfl
  -- Partition `F y` by `sibling y 0 % 3 ∈ {0, 1, 2}`
  let W : ℕ → ℝ := fun c =>
    ∑' y : ℕ, if inPhaseSliceZ r (t + 1) y ∧ ¬ 3 ∣ y ∧ sibling y 0 % 3 = c then F y else 0
  have hW_sum : ∀ c : ℕ,
      Summable (fun y : ℕ => if inPhaseSliceZ r (t + 1) y ∧ ¬ 3 ∣ y ∧ sibling y 0 % 3 = c then F y else 0) := by
    intro c
    refine hF_hasSum.summable.of_nonneg_of_le
      (fun y => by split_ifs <;> [exact hF_nn y; exact le_rfl]) fun y => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 h1.1)
    · exact hF_nn y
    · exact le_rfl
  have hW_tot : W 0 + W 1 + W 2 = phaseMass B r t := by
    rw [← hF_hasSum.tsum_eq]
    dsimp only [W]
    rw [← (hW_sum 0).tsum_add (hW_sum 1), ← ((hW_sum 0).add (hW_sum 1)).tsum_add (hW_sum 2)]
    refine tsum_congr fun y => ?_
    by_cases hy : inPhaseSliceZ r (t + 1) y
    · by_cases h3 : 3 ∣ y
      · have hF0 : F y = 0 := by
          have h1 := (divWeight_backward_fiber_hasSum B (inPhaseSliceZ_inDivComp hr hy) 1).tsum_eq
          simpa [F, syrOdd_one_eq_syr_36a, syrDensity_zero_of_dvd_three le_rfl h3] using h1
        simp [hy, h3, hF0]
      · have hm : sibling y 0 % 3 < 3 := Nat.mod_lt _ (by decide)
        interval_cases hc : sibling y 0 % 3 <;> simp [hy, h3]
    · simp [hy]
  -- Exact sibling mod-3 progression: `sibling y j % 3 = (sibling y 0 + j) % 3`!
  have hsib_mod3 : ∀ y : ℕ, y % 2 = 1 → ¬ 3 ∣ y → ∀ j : ℕ,
      sibling y j % 3 = (sibling y 0 + j) % 3 := by
    intro y hy h3 j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sibling_succ hy h3 j]
      omega
  -- For each residue `b ∈ {0, 1, 2}`, compute `∑'_{x ∈ S_t, x % 3 = b} divWeight B x`
  have hres_eq : ∀ b : ℕ, b < 3 →
      (∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % 3 = b then divWeight B x else 0) =
      (3 * (4 : ℝ) ^ (2 - (b + 3 - 0) % 3) / 63) * W 0 +
      (3 * (4 : ℝ) ^ (2 - (b + 3 - 1) % 3) / 63) * W 1 +
      (3 * (4 : ℝ) ^ (2 - (b + 3 - 2) % 3) / 63) * W 2 := by
    intro b hb
    let coef : ℕ → ℝ := fun c => 3 * (4 : ℝ) ^ (2 - (b + 3 - c) % 3) / 63
    let G : ℕ → ℝ := fun y =>
      if ¬ 3 ∣ y then coef (sibling y 0 % 3) * F y else 0
    have hfib : ∀ y : ℕ, inPhaseSliceZ r (t + 1) y →
        HasSum (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then
          (if x % 3 = b then divWeight B x else 0) else 0) (G y) := by
      intro y hy
      by_cases h3 : 3 ∣ y
      · simp only [G, h3, not_true_eq_false, ↓reduceIte]
        have hfn0 : (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then (if x % 3 = b then divWeight B x else 0) else 0) = fun _ => 0 := by
          funext x; split_ifs with h
          · exfalso; exact syr_not_dvd_three_36a x (h.2.symm ▸ h3)
          · rfl
          · rfl
        rw [hfn0]; exact hasSum_zero
      · simp only [G, h3, not_false_eq_true, ↓reduceIte]
        set c := sibling y 0 % 3
        set r₀ := (b + 3 - c) % 3
        have hr₀ : r₀ < 3 := Nat.mod_lt _ (by decide)
        have hiff : ∀ j : ℕ, sibling y j % 3 = b ↔ j % 3 = r₀ := by
          intro j; rw [hsib_mod3 y hy.1 h3 j]
          have hc : c < 3 := Nat.mod_lt _ (by decide)
          dsimp only [r₀, c]; omega
        have hgeom := (geom_residue_class_hasSum_36a (M := 3) (r₀ := r₀) (by decide) hr₀).mul_right (F y)
        have hcoef_eq : (3 * (4 : ℝ) ^ (3 - 1 - r₀) / ((4 : ℝ) ^ 3 - 1)) * F y = coef c * F y := by
          dsimp only [coef, r₀]; norm_num
        rw [hcoef_eq] at hgeom
        have hbij := sibling_bij_36a hy.1 h3
        refine (hbij.1.hasSum_iff ?_).mp ?_
        · intro x hx
          by_cases h : x % 2 = 1 ∧ syr x = y
          · exfalso; obtain ⟨j, hj⟩ := (hbij.2 x).mp h; exact hx ⟨j, hj⟩
          · simp [h]
        · refine hgeom.congr_fun fun j => ?_
          dsimp only [Function.comp_apply]
          have hs := sibling_spec_36a hy.1 h3 j
          have hwt := ((sibling_fiber_geometric_weights B).2 y (inPhaseSliceZ_inDivComp hr hy) h3 j).2
          simp only [hs.2.1, hs.2.2.2, and_self, ↓reduceIte, hiff j]
          split_ifs
          · simpa [F] using hwt
          · ring
    have hG_sum : Summable (fun y : ℕ => if inPhaseSliceZ r (t + 1) y then G y else 0) := by
      refine hF_hasSum.summable.of_nonneg_of_le (fun y => by
        by_cases hy : inPhaseSliceZ r (t + 1) y
        · simp only [hy, ↓reduceIte, G]
          by_cases h3 : 3 ∣ y
          · simp [h3]
          · simp only [h3, not_false_eq_true, ↓reduceIte]
            exact mul_nonneg (by positivity) (hF_nn y)
        · simp [hy]) fun y => ?_
      by_cases hy : inPhaseSliceZ r (t + 1) y
      · simp only [hy, ↓reduceIte, G]
        by_cases h3 : 3 ∣ y
        · simp only [h3, not_true_eq_false, ↓reduceIte]; exact hF_nn y
        · simp only [h3, not_false_eq_true, ↓reduceIte]
          have hc_le : coef (sibling y 0 % 3) ≤ 1 := by
            dsimp only [coef]
            have : (4 : ℝ) ^ (2 - (b + 3 - sibling y 0 % 3) % 3) ≤ 16 := by
              calc (4 : ℝ) ^ (2 - (b + 3 - sibling y 0 % 3) % 3) ≤ (4 : ℝ) ^ 2 :=
                    pow_le_pow_right₀ (by norm_num) (by omega)
                _ = 16 := by norm_num
            linarith
          exact mul_le_of_le_one_left (hF_nn y) hc_le
      · simp [hy]
    have hslice := tsum_phaseSlice_eq_tsum_fibers_36a
      (f := fun x => if x % 3 = b then divWeight B x else 0)
      (fun x => by split_ifs <;> [exact divWeight_nonneg B x; exact le_rfl])
      hfib hG_sum
    have hlhs : (∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % 3 = b then divWeight B x else 0) =
        ∑' y : ℕ, if inPhaseSliceZ r (t + 1) y then G y else 0 := by
      rw [← hslice.tsum_eq]
      refine tsum_congr fun x => by split_ifs <;> tauto
    rw [hlhs]
    dsimp only [W]
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← ((hW_sum 0).mul_left _).tsum_add ((hW_sum 1).mul_left _),
      ← (((hW_sum 0).mul_left _).add ((hW_sum 1).mul_left _)).tsum_add ((hW_sum 2).mul_left _)]
    refine tsum_congr fun y => ?_
    by_cases hy : inPhaseSliceZ r (t + 1) y
    · by_cases h3 : 3 ∣ y
      · simp [G, hy, h3]
      · have hm : sibling y 0 % 3 < 3 := Nat.mod_lt _ (by decide)
        interval_cases hc : sibling y 0 % 3 <;> simp [G, coef, hy, h3, hc]
    · simp [hy]
  refine ⟨W 0 / phaseMass B r t, W 1 / phaseMass B r t, W 2 / phaseMass B r t,
    div_nonneg (tsum_nonneg fun _ => by split_ifs <;> [exact hF_nn _; exact le_rfl]) hsp.2.1.le,
    div_nonneg (tsum_nonneg fun _ => by split_ifs <;> [exact hF_nn _; exact le_rfl]) hsp.2.1.le,
    div_nonneg (tsum_nonneg fun _ => by split_ifs <;> [exact hF_nn _; exact le_rfl]) hsp.2.1.le,
    ?_, ?_, ?_, ?_⟩
  · rw [← add_div, ← add_div, hW_tot, div_self hsp.2.1.ne']
  · have hmu : (∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % 3 = 0 then muWeight B r t x else 0) =
        (∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % 3 = 0 then divWeight B x else 0) / phaseMass B r t := by
      rw [← tsum_div_const]; refine tsum_congr fun x => by unfold muWeight; split_ifs <;> simp_all
    rw [hmu, hres_eq 0 (by decide)]; norm_num; ring
  · have hmu : (∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % 3 = 1 then muWeight B r t x else 0) =
        (∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % 3 = 1 then divWeight B x else 0) / phaseMass B r t := by
      rw [← tsum_div_const]; refine tsum_congr fun x => by unfold muWeight; split_ifs <;> simp_all
    rw [hmu, hres_eq 1 (by decide)]; norm_num; ring
  · have hmu : (∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % 3 = 2 then muWeight B r t x else 0) =
        (∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % 3 = 2 then divWeight B x else 0) / phaseMass B r t := by
      rw [← tsum_div_const]; refine tsum_congr fun x => by unfold muWeight; split_ifs <;> simp_all
    rw [hmu, hres_eq 2 (by decide)]; norm_num; ring

/-- **Pillar 2.4b (`phase_slice_ratio_bounds`):**
For EVERY hypothetical divergent component `B : DivComp`, `r ∈ B`, and EVERY integer phase `t : ℤ`,
the consecutive phase-slice mass ratio obeys the exact universal bounds
`2 / 7 ≤ P_B(t - 1) / P_B(t) ≤ 11 / 7`. -/
theorem phase_slice_ratio_bounds (B : DivComp) {r : ℕ} (hr : inDivComp B r) (t : ℤ) :
    (2 : ℝ) / 7 ≤ phaseMass B r (t - 1) / phaseMass B r t ∧
    phaseMass B r (t - 1) / phaseMass B r t ≤ 11 / 7 := by
  have hsp := phaseMass_spec B hr t
  obtain ⟨p₀, p₁, p₂, hp₀, hp₁, hp₂, hp_sum, hm0, hm1, hm2⟩ := phase_slice_mod_three_hull B hr t
  -- Express `P_B(t - 1) / P_B(t) = ∑'_{x ∈ S_t} μ_t(x) * ρ_1(x) = μ_t(1 mod 3) + 2 * μ_t(2 mod 3)`
  have hmu_s : Summable (muWeight B r t) := (muWeight_hasSum_one B hr t).summable
  have hmu_r_sum : ∀ b : ℕ, Summable (fun x : ℕ => if inPhaseSliceZ r t x ∧ x % 3 = b then muWeight B r t x else 0) := by
    intro b
    refine hmu_s.of_nonneg_of_le (fun x => by
      by_cases hx : inPhaseSliceZ r t x ∧ x % 3 = b
      · simp only [hx, ↓reduceIte, muWeight]; exact div_nonneg (divWeight_nonneg B x) hsp.2.1.le
      · simp [hx])
      fun x => by
        by_cases hx : inPhaseSliceZ r t x ∧ x % 3 = b
        · simp [hx]
        · simp only [hx, ↓reduceIte, muWeight]
          split_ifs
          · exact div_nonneg (divWeight_nonneg B x) hsp.2.1.le
          · exact le_rfl
  have hratio_eq : phaseMass B r (t - 1) / phaseMass B r t =
      (∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % 3 = 1 then muWeight B r t x else 0) +
      2 * (∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % 3 = 2 then muWeight B r t x else 0) := by
    rw [← hsp.2.2.tsum_eq, ← tsum_div_const, ← tsum_mul_left,
      ← (hmu_r_sum 1).tsum_add ((hmu_r_sum 2).mul_left 2)]
    refine tsum_congr fun x => ?_
    rw [syrDensity_one_eq]
    by_cases hx : inPhaseSliceZ r t x
    · have hm : x % 3 < 3 := Nat.mod_lt x (by decide)
      unfold muWeight
      interval_cases h : x % 3
      · simp [hx]
      · simp [hx]
      · simp [hx]; ring
    · simp [hx]
  rw [hratio_eq, hm1, hm2]
  have hexact : ((4 / 21 : ℝ) * p₀ + (16 / 21 : ℝ) * p₁ + (1 / 21 : ℝ) * p₂) +
      2 * ((1 / 21 : ℝ) * p₀ + (4 / 21 : ℝ) * p₁ + (16 / 21 : ℝ) * p₂) =
      (2 / 7 : ℝ) * p₀ + (8 / 7 : ℝ) * p₁ + (11 / 7 : ℝ) * p₂ := by ring
  rw [hexact]
  constructor <;> nlinarith

end Pillar2PhaseSliceRigidity

/-! ## Section 3: Pillar 3 — Three-Coordinate Diagonal Ratio Lock (`Q(x)/Q(y) ∈ 2^ℤ`), Uniform Discount Floor & Slice Entropy Bridge, & `-1` Ternary Shadow Spike -/

section Pillar3ThreeCoordinateAndEntropy

/-- Real Bernstein height `Q(x) = x / R_∞(x)`. -/
noncomputable def bernsteinHeight (x : ℕ) : ℝ :=
  (x : ℝ) / rDiscInf x

/-- Exact identification `Q(x) = syrCInfty x = x + ∑'_j 2^{S_j(x)} / 3^{j+1} = 1 / w_B(x)`
on every divergent odd integer `x ∈ B`. -/
theorem bernsteinHeight_eq_syrCInfty (B : DivComp) {x : ℕ} (hx : inDivComp B x) :
    bernsteinHeight x = syrCInfty x ∧
    bernsteinHeight x = (x : ℝ) + ∑' j : ℕ, syrTerm x j ∧
    bernsteinHeight x = 1 / divWeight B x := by
  have hx_odd : x % 2 = 1 := hx.1.1
  have hx_div : IsDivergentOrbit x := hx.1.2
  have hinf_pos : 0 < rDiscInf x := rDiscInf_pos_of_divergent hx_odd hx_div
  have hscaled_eq : ∀ K : ℕ, syrScaled x K = (x : ℝ) / rDiscProd x K := by
    intro K
    have hprod := (syr_scaled_product_eq_sum hx_odd K).2.1
    rw [hprod, div_eq_mul_inv]
    congr 1
    unfold rDiscProd
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj_pos : (0 : ℝ) < (syrOdd x j : ℝ) := by exact_mod_cast syrOdd_pos_36a hx_odd j
    unfold rDisc
    field_simp [hj_pos.ne', show 3 * (syrOdd x j : ℝ) + 1 ≠ 0 by positivity]
  have hlim1 : Tendsto (syrScaled x) atTop (nhds (bernsteinHeight x)) := by
    have h1 : Tendsto (fun K : ℕ => (x : ℝ) / rDiscProd x K) atTop (nhds ((x : ℝ) / rDiscInf x)) :=
      tendsto_const_nhds.div (rDiscProd_tendsto_rDiscInf x) hinf_pos.ne'
    exact h1.congr fun K => (hscaled_eq K).symm
  have hdiv_syr := divergent_summable_syrTerm hx_odd hx_div
  have hQ_eq_c : bernsteinHeight x = syrCInfty x := tendsto_nhds_unique hlim1 hdiv_syr.2.1
  have hlim2 : Tendsto (syrScaled x) atTop (nhds ((x : ℝ) + ∑' j : ℕ, syrTerm x j)) := by
    have h2 : Tendsto (fun K : ℕ => (x : ℝ) + ∑ j ∈ Finset.range K, syrTerm x j)
        atTop (nhds ((x : ℝ) + ∑' j : ℕ, syrTerm x j)) :=
      tendsto_const_nhds.add hdiv_syr.1.hasSum.tendsto_sum_nat
    refine h2.congr fun K => ?_
    have := (syr_scaled_product_eq_sum hx_odd K).2.2.1
    simpa [syrPartialSum] using this.symm
  have hQ_eq_sum : bernsteinHeight x = (x : ℝ) + ∑' j : ℕ, syrTerm x j :=
    tendsto_nhds_unique hlim1 hlim2
  have hQ_eq_inv : bernsteinHeight x = 1 / divWeight B x := by
    unfold bernsteinHeight divWeight
    simp only [hx, ↓reduceIte, one_div_div]
  exact ⟨hQ_eq_c, hQ_eq_sum, hQ_eq_inv⟩

theorem bernsteinHeight_step {x : ℕ} (hx : x % 2 = 1) (hdiv : IsDivergentOrbit x) :
    bernsteinHeight (syr x) = (3 / (2 : ℝ) ^ syrVal x) * bernsteinHeight x := by
  let B : DivComp := Quotient.mk divCompSetoid ⟨x, hx, hdiv⟩
  have hin : inDivComp B x := ⟨⟨hx, hdiv⟩, rfl⟩
  have hin' : inDivComp B (syr x) := (inDivComp_syr_iff hx).mp hin
  rw [(bernsteinHeight_eq_syrCInfty B hin).2.2, (bernsteinHeight_eq_syrCInfty B hin').2.2,
    divWeight_step B hx]
  have hw_ne : divWeight B (syr x) ≠ 0 := (divWeight_pos hin').ne'
  have h2_ne : (2 : ℝ) ^ syrVal x ≠ 0 := by positivity
  field_simp [hw_ne, h2_ne]

theorem bernsteinHeight_iter {x : ℕ} (hx : x % 2 = 1) (hdiv : IsDivergentOrbit x) (k : ℕ) :
    bernsteinHeight (syrOdd x k) =
      ((3 : ℝ) ^ k / (2 : ℝ) ^ syrValSum x k) * bernsteinHeight x := by
  let B : DivComp := Quotient.mk divCompSetoid ⟨x, hx, hdiv⟩
  have hin : inDivComp B x := ⟨⟨hx, hdiv⟩, rfl⟩
  have hink : inDivComp B (syrOdd x k) := (inDivComp_syrOdd_iff hx k).mp hin
  rw [(bernsteinHeight_eq_syrCInfty B hin).2.2, (bernsteinHeight_eq_syrCInfty B hink).2.2,
    divWeight_iter B hx k]
  have hw_ne : divWeight B (syrOdd x k) ≠ 0 := (divWeight_pos hink).ne'
  have h3_ne : (3 : ℝ) ^ k ≠ 0 := by positivity
  have h2_ne : (2 : ℝ) ^ syrValSum x k ≠ 0 := by positivity
  field_simp [hw_ne, h3_ne, h2_ne]

/-- **Pillar 3.1a (`three_coordinate_dyadic_ratio_lock`):**
Every phase slice `S_t(r)` (`t : ℤ`) of a divergent component lies on a single multiplicative
dyadic lattice in the real Bernstein height coordinate `Q(x) = x / R_∞(x)`:
`∀ x y ∈ S_t(r), ∃ z : ℤ, Q(x) = 2^z * Q(y)`. -/
theorem three_coordinate_dyadic_ratio_lock (B : DivComp) {r : ℕ} (hr : inDivComp B r)
    (t : ℤ) {x y : ℕ} (hx : inPhaseSliceZ r t x) (hy : inPhaseSliceZ r t y) :
    ∃ z : ℤ, bernsteinHeight x = (2 : ℝ) ^ z * bernsteinHeight y := by
  have hx_in : inDivComp B x := inPhaseSliceZ_inDivComp hr hx
  have hy_in : inDivComp B y := inPhaseSliceZ_inDivComp hr hy
  rcases hx with ⟨hxo, a₁, b₁, ht₁, heq₁⟩
  rcases hy with ⟨hyo, a₂, b₂, ht₂, heq₂⟩
  set M := max a₁ a₂
  have hsynch : syrOdd x M = syrOdd y M := by
    have h1 : syrOdd x M = syrOdd r (b₁ + (M - a₁)) := by
      calc syrOdd x M = syrOdd x (a₁ + (M - a₁)) := by congr 1; omega
        _ = syrOdd (syrOdd x a₁) (M - a₁) := syrOdd_add_36a _ _ _
        _ = syrOdd (syrOdd r b₁) (M - a₁) := by rw [heq₁]
        _ = syrOdd r (b₁ + (M - a₁)) := (syrOdd_add_36a _ _ _).symm
    have h2 : syrOdd y M = syrOdd r (b₂ + (M - a₂)) := by
      calc syrOdd y M = syrOdd y (a₂ + (M - a₂)) := by congr 1; omega
        _ = syrOdd (syrOdd y a₂) (M - a₂) := syrOdd_add_36a _ _ _
        _ = syrOdd (syrOdd r b₂) (M - a₂) := by rw [heq₂]
        _ = syrOdd r (b₂ + (M - a₂)) := (syrOdd_add_36a _ _ _).symm
    rw [h1, h2]; congr 1; omega
  have hQ1 := bernsteinHeight_iter hxo hx_in.1.2 M
  have hQ2 := bernsteinHeight_iter hyo hy_in.1.2 M
  rw [hsynch] at hQ1
  have heq : ((3 : ℝ) ^ M / (2 : ℝ) ^ syrValSum x M) * bernsteinHeight x =
      ((3 : ℝ) ^ M / (2 : ℝ) ^ syrValSum y M) * bernsteinHeight y := hQ1.symm.trans hQ2
  refine ⟨(syrValSum x M : ℤ) - (syrValSum y M : ℤ), ?_⟩
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
  have h3_ne : (3 : ℝ) ^ M ≠ 0 := by positivity
  have h2x_ne : (2 : ℝ) ^ syrValSum x M ≠ 0 := by positivity
  have h2y_ne : (2 : ℝ) ^ syrValSum y M ≠ 0 := by positivity
  field_simp [h3_ne, h2x_ne, h2y_ne] at heq ⊢
  linarith

/-- **Pillar 3.1b (`three_coordinate_diagonal_incompatibility_package`):**
Simultaneous three-coordinate structural theorem for any divergent component `B : DivComp`
and basepoint `r ∈ B`:
1. Linear ternary trace spike `h(r_t) / r_t → F_B`,
2. Exact step-ratio tracking `h(r_{t+1}) / h(r_t) - 3 / 2^{a(r_t)} → 0`,
3. Exact real Bernstein height `Q(x) = x + ∑'_j 2^{S_j(x)} / 3^{j+1} = 1 / w_B(x)` for all `x ∈ B`,
4. Exact phase-slice dyadic ratio lock `Q(x) / Q(y) ∈ 2^ℤ` on every `S_t(r)` (`t : ℤ`). -/
theorem three_coordinate_diagonal_incompatibility_package (B : DivComp) {r : ℕ} (hr : inDivComp B r) :
    Tendsto (fun t : ℕ => syrLimit (syrOdd r t) / (syrOdd r t : ℝ)) atTop (nhds (divFlux B)) ∧
    Tendsto (fun t : ℕ =>
      syrLimit (syrOdd r (t + 1)) / syrLimit (syrOdd r t) - 3 / (2 : ℝ) ^ syrVal (syrOdd r t))
      atTop (nhds 0) ∧
    (∀ x : ℕ, inDivComp B x →
      bernsteinHeight x = (x : ℝ) + ∑' j : ℕ, syrTerm x j ∧ bernsteinHeight x = 1 / divWeight B x) ∧
    (∀ t : ℤ, ∀ x y : ℕ, inPhaseSliceZ r t x → inPhaseSliceZ r t y →
      ∃ z : ℤ, bernsteinHeight x = (2 : ℝ) ^ z * bernsteinHeight y) := by
  refine ⟨divergent_ray_linear_spike B hr, ?_,
    fun x hx => ⟨(bernsteinHeight_eq_syrCInfty B hx).2.1, (bernsteinHeight_eq_syrCInfty B hx).2.2⟩,
    fun t x y hx hy => three_coordinate_dyadic_ratio_lock B hr t hx hy⟩
  -- Prove `h(r_{t+1}) / h(r_t) - 3 / 2^{a(r_t)} → 0`
  have hspike := divergent_ray_linear_spike B hr
  have hspike_succ := hspike.comp (tendsto_add_atTop_nat 1)
  have hF_pos : 0 < divFlux B := divFlux_pos B
  have hr_atTop : Tendsto (fun t : ℕ => (syrOdd r t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun M => by
      obtain ⟨K, hK⟩ := (divergent_syrIter_tendsto_atTop.2.1 r hr.1.1 hr.1.2).1 M
      exact ⟨K, fun t ht => (hK t ht).le⟩)
  have herr_lim : Tendsto (fun t : ℕ =>
      ((syrLimit (syrOdd r (t + 1)) / (syrOdd r (t + 1) : ℝ)) /
        (syrLimit (syrOdd r t) / (syrOdd r t : ℝ))) *
      (1 + 1 / (3 * (syrOdd r t : ℝ))) - 1) atTop (nhds 0) := by
    have hq : Tendsto (fun t : ℕ =>
        (syrLimit (syrOdd r (t + 1)) / (syrOdd r (t + 1) : ℝ)) /
        (syrLimit (syrOdd r t) / (syrOdd r t : ℝ))) atTop (nhds (divFlux B / divFlux B)) :=
      hspike_succ.div hspike hF_pos.ne'
    rw [div_self hF_pos.ne'] at hq
    have h1r : Tendsto (fun t : ℕ => 1 + 1 / (3 * (syrOdd r t : ℝ))) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (hr_atTop.const_mul_atTop (by norm_num)))
    simpa using (hq.mul h1r).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hbound : Tendsto (fun t : ℕ =>
      (3 / 2 : ℝ) * |((syrLimit (syrOdd r (t + 1)) / (syrOdd r (t + 1) : ℝ)) /
        (syrLimit (syrOdd r t) / (syrOdd r t : ℝ))) *
      (1 + 1 / (3 * (syrOdd r t : ℝ))) - 1|) atTop (nhds 0) := by
    simpa using herr_lim.abs.const_mul (3 / 2 : ℝ)
  have hpos_h : ∀ᶠ t : ℕ in atTop, 0 < syrLimit (syrOdd r t) / (syrOdd r t : ℝ) :=
    (tendsto_order.mp hspike).1 0 hF_pos
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [hpos_h] with t ht
  rw [Real.norm_eq_abs]
  have hrt_pos : (0 : ℝ) < (syrOdd r t : ℝ) := by exact_mod_cast syrOdd_pos_36a hr.1.1 t
  have hrt1_pos : (0 : ℝ) < (syrOdd r (t + 1) : ℝ) := by exact_mod_cast syrOdd_pos_36a hr.1.1 (t + 1)
  have hht_ne : syrLimit (syrOdd r t) ≠ 0 := by
    intro h0; rw [h0, zero_div] at ht; exact lt_irrefl 0 ht
  have hsp : (2 : ℝ) ^ syrVal (syrOdd r t) * (syrOdd r (t + 1) : ℝ) = 3 * (syrOdd r t : ℝ) + 1 := by
    rw [syrOdd_succ_36a]; exact_mod_cast (syr_spec_36a (syrOdd r t)).1
  have h2_ne : (2 : ℝ) ^ syrVal (syrOdd r t) ≠ 0 := by positivity
  have hrat_r : (syrOdd r (t + 1) : ℝ) / (syrOdd r t : ℝ) =
      (3 / (2 : ℝ) ^ syrVal (syrOdd r t)) * (1 + 1 / (3 * (syrOdd r t : ℝ))) := by
    have hr1 : (syrOdd r (t + 1) : ℝ) = (3 * (syrOdd r t : ℝ) + 1) / (2 : ℝ) ^ syrVal (syrOdd r t) := by
      field_simp [h2_ne]; linarith
    rw [hr1]; field_simp [hrt_pos.ne', h2_ne]
  have hident : syrLimit (syrOdd r (t + 1)) / syrLimit (syrOdd r t) - 3 / (2 : ℝ) ^ syrVal (syrOdd r t) =
      (3 / (2 : ℝ) ^ syrVal (syrOdd r t)) *
        (((syrLimit (syrOdd r (t + 1)) / (syrOdd r (t + 1) : ℝ)) /
          (syrLimit (syrOdd r t) / (syrOdd r t : ℝ))) *
          (1 + 1 / (3 * (syrOdd r t : ℝ))) - 1) := by
    have hq : syrLimit (syrOdd r (t + 1)) / syrLimit (syrOdd r t) =
        ((syrLimit (syrOdd r (t + 1)) / (syrOdd r (t + 1) : ℝ)) /
          (syrLimit (syrOdd r t) / (syrOdd r t : ℝ))) *
        ((syrOdd r (t + 1) : ℝ) / (syrOdd r t : ℝ)) := by
      field_simp [hrt_pos.ne', hrt1_pos.ne', hht_ne]
    rw [hq, hrat_r]; ring
  rw [hident, abs_mul, abs_of_pos (by positivity)]
  have h32 : 3 / (2 : ℝ) ^ syrVal (syrOdd r t) ≤ 3 / 2 := by
    have hv : 1 ≤ syrVal (syrOdd r t) := syrVal_pos_36a (syrOdd_odd_36a hr.1.1 t)
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ syrVal (syrOdd r t) :=
      le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 1) (pow_le_pow_right₀ (by norm_num) hv)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
  exact mul_le_mul_of_nonneg_right h32 (abs_nonneg _)

/-- **Pillar 3.2a (`rDiscInf_uniform_pos_floor_of_divergent`):**
Universal positive lower bound on the infinite discount product `R_∞(x)` over ALL divergent
odd integers (derived unconditionally from Wave 31B's `divergent_shortcut_reciprocal_tail_bound`). -/
theorem rDiscInf_uniform_pos_floor_of_divergent :
    ∃ c_R : ℝ, 0 < c_R ∧ ∀ x : ℕ, x % 2 = 1 → IsDivergentOrbit x →
      c_R ≤ rDiscInf x ∧ rDiscInf x ≤ 1 := by
  set U : ℝ := 4 * shortcutRho / (1 - shortcutRho)
  refine ⟨Real.exp (-2 * U), Real.exp_pos _, fun x hx hdiv => ⟨?_, rDiscInf_le_one x⟩⟩
  have htail := divergent_shortcut_reciprocal_tail_bound hx hdiv
  have hrec := divergent_odd_reciprocal_summable hx hdiv
  -- `∑'_K 1 / syrOdd x K ≤ ∑'_k 1 / shortcutIter k x ≤ 4 * shortcutRho / (1 - shortcutRho)`
  have hsum_le_U : (∑' K : ℕ, (1 : ℝ) / (syrOdd x K : ℝ)) ≤ U := by
    have hL0 := htail.2.2 0
    have hpos_sc : ∀ k z : ℕ, 1 ≤ z → 1 ≤ shortcutIter k z := fun k => by
      induction k with
      | zero => intro z hz; simpa [shortcutIter] using hz
      | succ k ih =>
        intro z hz
        unfold shortcutIter
        apply ih
        unfold shortcut; split_ifs <;> omega
    have hts_eq : (∑' k : ℕ, if 2 ^ 0 ≤ shortcutIter k x then (1 : ℝ) / (shortcutIter k x : ℝ) else 0) =
        ∑' k : ℕ, (1 : ℝ) / (shortcutIter k x : ℝ) :=
      tsum_congr fun k => by simp [hpos_sc k x (by omega)]
    rw [hts_eq, pow_one] at hL0
    -- `syrOdd x K = shortcutIter (syrValSum x K) x` with `syrValSum x` strictly increasing
    have hinj : Function.Injective (syrValSum x) := by
      have hsm : StrictMono (syrValSum x) := strictMono_nat_of_lt_succ fun k => by
        rw [syrValSum_succ_36a]
        have := syrVal_pos_36a (syrOdd_odd_36a hx k); omega
      exact hsm.injective
    have hsc_eq : ∀ K : ℕ, shortcutIter (syrValSum x K) x = syrOdd x K := by
      intro K
      induction K with
      | zero => simp [syrValSum_zero_36a, syrOdd_zero_36a, shortcutIter]
      | succ K ih =>
        have hstep : ∀ y : ℕ, y % 2 = 1 → shortcutIter (syrVal y) y = syr y := by
          intro y hy
          have hsp := (syr_spec_36a y).1
          have hv := syrVal_pos_36a hy
          obtain ⟨a, ha⟩ : ∃ a, syrVal y = a + 1 := ⟨syrVal y - 1, by omega⟩
          have hsc1 : shortcut y = 2 ^ a * syr y := by
            unfold shortcut; simp only [show y % 2 ≠ 0 by omega, ↓reduceIte]
            rw [ha, pow_succ', mul_assoc] at hsp; omega
          have hhalf : ∀ m z : ℕ, shortcutIter m (2 ^ m * z) = z := by
            intro m; induction m with
            | zero => intro z; simp [shortcutIter]
            | succ m ihm =>
              intro z
              change shortcutIter m (shortcut (2 ^ (m + 1) * z)) = z
              have hev : shortcut (2 ^ (m + 1) * z) = 2 ^ m * z := by
                unfold shortcut
                rw [pow_succ', mul_assoc]
                simp [Nat.mul_mod_right]
              rw [hev]; exact ihm z
          rw [ha]
          change shortcutIter a (shortcut y) = syr y
          rw [hsc1]; exact hhalf a (syr y)
        have hadd : ∀ a b z : ℕ, shortcutIter (a + b) z = shortcutIter b (shortcutIter a z) := by
          intro a; induction a with
          | zero => intro b z; simp [shortcutIter]
          | succ a iha => intro b z; rw [Nat.succ_add]; exact iha b (shortcut z)
        rw [syrValSum_succ_36a, hadd, ih, syrOdd_succ_36a]
        exact hstep (syrOdd x K) (syrOdd_odd_36a hx K)
    have hsub : (∑' K : ℕ, (1 : ℝ) / (syrOdd x K : ℝ)) ≤
        ∑' k : ℕ, (1 : ℝ) / (shortcutIter k x : ℝ) := by
      refine hrec.tsum_le_of_sum_range_le fun N => ?_
      have hrew : ∑ K ∈ Finset.range N, (1 : ℝ) / (syrOdd x K : ℝ) =
          ∑ k ∈ (Finset.range N).image (syrValSum x), (1 : ℝ) / (shortcutIter k x : ℝ) := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        exact Finset.sum_congr rfl fun K _ => by rw [hsc_eq K]
      rw [hrew]
      exact htail.2.1.sum_le_tsum _ fun _ _ => by positivity
    exact hsub.trans hL0
  -- Exact lower bound `exp(-2 * ∑' 1 / syrOdd x K) ≤ rDiscProd x k` for every `k`
  have hge_k : ∀ k : ℕ, Real.exp (-2 * U) ≤ rDiscProd x k := by
    intro k
    have hexp_le : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → Real.exp (-2 * u) ≤ 1 - u := by
      intro u hu0 hu1
      have h1u : 0 < 1 - u := by linarith
      have hlin : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
      have hexp : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
      have hmul : 1 ≤ (1 - u) * Real.exp (2 * u) := hlin.trans (mul_le_mul_of_nonneg_left hexp h1u.le)
      calc Real.exp (-2 * u) = (Real.exp (2 * u))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
        _ ≤ 1 - u := by rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]; linarith
    have hprod_ge : ∀ i ∈ Finset.range k,
        Real.exp (-2 * ((1 : ℝ) / (syrOdd x i : ℝ))) ≤ rDisc (syrOdd x i) := by
      intro i _
      have hpos : (1 : ℝ) ≤ (syrOdd x i : ℝ) := by exact_mod_cast syrOdd_pos_36a hx i
      have hu1 : 1 / (3 * (syrOdd x i : ℝ) + 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hle_u : 1 / (3 * (syrOdd x i : ℝ) + 1) ≤ 1 / (syrOdd x i : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hr_eq : rDisc (syrOdd x i) = 1 - 1 / (3 * (syrOdd x i : ℝ) + 1) := by
        unfold rDisc; field_simp [show 3 * (syrOdd x i : ℝ) + 1 ≠ 0 by positivity]; ring
      rw [hr_eq]
      exact (Real.exp_le_exp.mpr (by linarith)).trans (hexp_le _ (by positivity) hu1)
    calc Real.exp (-2 * U)
        ≤ Real.exp (-2 * ∑' i : ℕ, (1 : ℝ) / (syrOdd x i : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ ≤ Real.exp (-2 * ∑ i ∈ Finset.range k, (1 : ℝ) / (syrOdd x i : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have := hrec.sum_le_tsum (Finset.range k) fun _ _ => by positivity
          linarith
      _ = ∏ i ∈ Finset.range k, Real.exp (-2 * ((1 : ℝ) / (syrOdd x i : ℝ))) := by
          rw [Finset.mul_sum, Real.exp_sum]
      _ ≤ rDiscProd x k := by
          unfold rDiscProd
          have hple : ∀ m : ℕ, (∀ i ∈ Finset.range m, Real.exp (-2 * ((1 : ℝ) / (syrOdd x i : ℝ))) ≤ rDisc (syrOdd x i)) →
              ∏ i ∈ Finset.range m, Real.exp (-2 * ((1 : ℝ) / (syrOdd x i : ℝ))) ≤
              ∏ i ∈ Finset.range m, rDisc (syrOdd x i) := by
            intro m; induction m with
            | zero => intro _; simp
            | succ m ihm =>
              intro hm
              rw [Finset.prod_range_succ, Finset.prod_range_succ]
              refine mul_le_mul (ihm fun i hi => hm i (Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega)))
                (hm m (Finset.mem_range.mpr (Nat.lt_succ_self m)))
                (Real.exp_pos _).le
                (Finset.prod_nonneg fun i hi => (Real.exp_pos _).le.trans (hm i (Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega))))
          exact hple k hprod_ge
  exact le_ciInf hge_k

/-- **Pillar 3.2b (`slice_log_moment_iff_shannon_entropy`):**
For EVERY divergent component `B : DivComp`, `r ∈ B`, and EVERY integer phase `t : ℤ`,
finiteness of the logarithmic moment `∑_{x ∈ S_t} w_B(x) log x < ∞` is unconditionally equivalent
to finiteness of the discrete Shannon entropy `H(μ_t) = ∑_{x ∈ S_t} (-μ_t(x) log μ_t(x)) < ∞`. -/
theorem slice_log_moment_iff_shannon_entropy (B : DivComp) {r : ℕ} (hr : inDivComp B r) (t : ℤ) :
    Summable (fun x : ℕ => if inPhaseSliceZ r t x then divWeight B x * Real.log (x : ℝ) else 0) ↔
    Summable (fun x : ℕ =>
      if inPhaseSliceZ r t x then -muWeight B r t x * Real.log (muWeight B r t x) else 0) := by
  have hsp := phaseMass_spec B hr t
  have hP_pos : 0 < phaseMass B r t := hsp.2.1
  obtain ⟨c_R, hcR_pos, hR_floor⟩ := rDiscInf_uniform_pos_floor_of_divergent
  -- On every `x ∈ S_t`: `log x + log P_t ≤ -log μ_t(x) ≤ log x + log P_t - log c_R`,
  -- AND `0 ≤ -log μ_t(x)` (since `μ_t(x) ≤ 3/4 < 1`), `0 ≤ log x` (since `x ≥ 1`)!
  have hlog_bounds : ∀ x : ℕ, inPhaseSliceZ r t x →
      Real.log (x : ℝ) + Real.log (phaseMass B r t) ≤ -Real.log (muWeight B r t x) ∧
      -Real.log (muWeight B r t x) ≤ Real.log (x : ℝ) + Real.log (phaseMass B r t) - Real.log c_R ∧
      0 ≤ -Real.log (muWeight B r t x) ∧
      0 ≤ Real.log (x : ℝ) := by
    intro x hx
    have hxin : inDivComp B x := inPhaseSliceZ_inDivComp hr hx
    have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by have := hx.1; omega)
    have hR := hR_floor x hx.1 hxin.1.2
    have hmu_eq : muWeight B r t x = rDiscInf x / ((x : ℝ) * phaseMass B r t) := by
      unfold muWeight divWeight; simp only [hx, hxin, ↓reduceIte]; ring
    have hmu_pos : 0 < muWeight B r t x := by
      rw [hmu_eq]; exact div_pos (lt_of_lt_of_le hcR_pos hR.1) (by positivity)
    have hmu_le1 : muWeight B r t x ≤ 1 :=
      (unweighted_phase_atom_le_three_fourths B hr t hx).trans (by norm_num)
    have hlog_eq : -Real.log (muWeight B r t x) =
        Real.log (x : ℝ) + Real.log (phaseMass B r t) - Real.log (rDiscInf x) := by
      rw [hmu_eq, Real.log_div (lt_of_lt_of_le hcR_pos hR.1).ne' (by positivity),
        Real.log_mul (by positivity) hP_pos.ne']
      ring
    have hR_log_le0 : Real.log (rDiscInf x) ≤ 0 := Real.log_nonpos (lt_of_lt_of_le hcR_pos hR.1).le hR.2
    have hR_log_ge : Real.log c_R ≤ Real.log (rDiscInf x) := Real.log_le_log hcR_pos hR.1
    refine ⟨by linarith, by linarith, ?_, Real.log_nonneg hx_ge1⟩
    linarith [Real.log_nonpos hmu_pos.le hmu_le1]
  have hmu_sum : Summable (muWeight B r t) := (muWeight_hasSum_one B hr t).summable
  have hmu_nn : ∀ x : ℕ, 0 ≤ muWeight B r t x := fun x => by
    unfold muWeight; split_ifs <;> [exact div_nonneg (divWeight_nonneg B x) hP_pos.le; exact le_rfl]
  constructor
  · intro hlog_sum
    have hdom : Summable (fun x : ℕ =>
        (if inPhaseSliceZ r t x then divWeight B x * Real.log (x : ℝ) else 0) / phaseMass B r t +
        (|Real.log (phaseMass B r t)| + |Real.log c_R|) * muWeight B r t x) :=
      (hlog_sum.div_const (phaseMass B r t)).add (hmu_sum.mul_left _)
    refine hdom.of_nonneg_of_le (fun x => by
      split_ifs with hx
      · have hb := hlog_bounds x hx
        have : -muWeight B r t x * Real.log (muWeight B r t x) =
            muWeight B r t x * (-Real.log (muWeight B r t x)) := by ring
        rw [this]; exact mul_nonneg (hmu_nn x) hb.2.2.1
      · exact le_rfl) fun x => ?_
    split_ifs with hx
    · have hb := hlog_bounds x hx
      have hrew1 : -muWeight B r t x * Real.log (muWeight B r t x) =
          muWeight B r t x * (-Real.log (muWeight B r t x)) := by ring
      have hrew2 : divWeight B x * Real.log (x : ℝ) / phaseMass B r t =
          muWeight B r t x * Real.log (x : ℝ) := by
        unfold muWeight; simp only [hx, ↓reduceIte]; ring
      rw [hrew1, hrew2]
      have hle_c : -Real.log (muWeight B r t x) ≤
          Real.log (x : ℝ) + (|Real.log (phaseMass B r t)| + |Real.log c_R|) := by
        have h1 := le_abs_self (Real.log (phaseMass B r t))
        have h2 := neg_le_abs (Real.log c_R)
        linarith [hb.2.1]
      calc muWeight B r t x * (-Real.log (muWeight B r t x))
          ≤ muWeight B r t x * (Real.log (x : ℝ) + (|Real.log (phaseMass B r t)| + |Real.log c_R|)) :=
            mul_le_mul_of_nonneg_left hle_c (hmu_nn x)
        _ = muWeight B r t x * Real.log (x : ℝ) +
            (|Real.log (phaseMass B r t)| + |Real.log c_R|) * muWeight B r t x := by ring
    · simp only [zero_div, zero_add]
      exact mul_nonneg (by positivity) (hmu_nn x)
  · intro hent_sum
    have hdom : Summable (fun x : ℕ =>
        phaseMass B r t *
          ((if inPhaseSliceZ r t x then -muWeight B r t x * Real.log (muWeight B r t x) else 0) +
           |Real.log (phaseMass B r t)| * muWeight B r t x)) :=
      (hent_sum.add (hmu_sum.mul_left _)).mul_left (phaseMass B r t)
    refine hdom.of_nonneg_of_le (fun x => by
      split_ifs with hx
      · exact mul_nonneg (divWeight_nonneg B x) (hlog_bounds x hx).2.2.2
      · exact le_rfl) fun x => ?_
    split_ifs with hx
    · have hb := hlog_bounds x hx
      have hdw : divWeight B x = phaseMass B r t * muWeight B r t x := by
        unfold muWeight; simp only [hx, ↓reduceIte]; field_simp [hP_pos.ne']
      rw [hdw, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hP_pos.le
      have hle_c : Real.log (x : ℝ) ≤ -Real.log (muWeight B r t x) + |Real.log (phaseMass B r t)| := by
        have h1 := neg_le_abs (Real.log (phaseMass B r t))
        linarith [hb.1]
      calc muWeight B r t x * Real.log (x : ℝ)
          ≤ muWeight B r t x * (-Real.log (muWeight B r t x) + |Real.log (phaseMass B r t)|) :=
            mul_le_mul_of_nonneg_left hle_c (hmu_nn x)
        _ = -muWeight B r t x * Real.log (muWeight B r t x) +
            |Real.log (phaseMass B r t)| * muWeight B r t x := by ring
    · exact mul_nonneg hP_pos.le (add_nonneg le_rfl (mul_nonneg (abs_nonneg _) (hmu_nn x)))

/-- Exact one-step logarithmic drift identity:
`log x - log (U x) = a(x) * log 2 - log 3 - log (1 + 1 / (3 x))`. -/
theorem syr_log_drift_eq {x : ℕ} (hx : x % 2 = 1) :
    Real.log (x : ℝ) - Real.log (syr x : ℝ) =
      (syrVal x : ℝ) * Real.log 2 - Real.log 3 - Real.log (1 + 1 / (3 * (x : ℝ))) := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hu_pos : (0 : ℝ) < (syr x : ℝ) := by exact_mod_cast (show 0 < syr x by have := (syr_spec_36a x).2; omega)
  have hsp : (2 : ℝ) ^ syrVal x * (syr x : ℝ) = (3 * (x : ℝ)) * (1 + 1 / (3 * (x : ℝ))) := by
    have hnat : (2 : ℝ) ^ syrVal x * (syr x : ℝ) = 3 * (x : ℝ) + 1 := by exact_mod_cast (syr_spec_36a x).1
    field_simp [hx_pos.ne']
    linarith
  have hlog := congrArg Real.log hsp
  rw [Real.log_mul (by positivity) hu_pos.ne', Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hx_pos.ne'] at hlog
  linarith

/-- Elementary arithmetic-geometric sum `∑'_{j : ℕ} j / 4^j = 4 / 9`. -/
private theorem hasSum_nat_div_four_pow_36a :
    HasSum (fun j : ℕ => (j : ℝ) / (4 : ℝ) ^ j) (4 / 9) := by
  have hpart : ∀ N : ℕ, 1 ≤ N →
      ∑ j ∈ Finset.range N, (j : ℝ) / (4 : ℝ) ^ j =
        (4 / 9 : ℝ) - (3 * (N : ℝ) + 1) / (9 * (4 : ℝ) ^ (N - 1)) := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      by_cases hN0 : N = 0
      · subst hN0; simp; norm_num
      · rw [Finset.sum_range_succ, ih (by omega)]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
        simp only [Nat.succ_sub_one]
        have h4ne : (4 : ℝ) ^ k ≠ 0 := by positivity
        rw [Nat.succ_eq_add_one, pow_succ]
        push_cast
        field_simp [h4ne]
        ring
  have htail : Tendsto (fun N : ℕ => (3 * (N : ℝ) + 1) / (9 * (4 : ℝ) ^ (N - 1))) atTop (nhds 0) := by
    have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hinv
    filter_upwards [eventually_ge_atTop 4] with N hN
    have h2ge : ∀ m : ℕ, m ≤ 2 ^ m := fun m => Nat.lt_two_pow_self.le
    have h4ge : (N - 1) ^ 2 ≤ 4 ^ (N - 1) := by
      have h1 := h2ge (N - 1)
      calc (N - 1) ^ 2 = (N - 1) * (N - 1) := sq _
        _ ≤ 2 ^ (N - 1) * 2 ^ (N - 1) := Nat.mul_le_mul h1 h1
        _ = (2 * 2) ^ (N - 1) := (Nat.mul_pow 2 2 _).symm
        _ = 4 ^ (N - 1) := by norm_num
    have h4geR : (((N - 1 : ℕ) : ℝ)) ^ 2 ≤ (4 : ℝ) ^ (N - 1) := by exact_mod_cast h4ge
    have hNR : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNm1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    rw [hNm1] at h4geR
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hlim : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, (j : ℝ) / (4 : ℝ) ^ j) atTop (nhds (4 / 9)) := by
    have hsub : Tendsto (fun N : ℕ => (4 / 9 : ℝ) - (3 * (N : ℝ) + 1) / (9 * (4 : ℝ) ^ (N - 1)))
        atTop (nhds (4 / 9 - 0)) := tendsto_const_nhds.sub htail
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (hpart N hN).symm
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity) _).mpr hlim

/-- **Exact Fiber Drift Expectation (`syrOp_val_sub_two_eq`):**
For every odd `y`, `L(a - 2)(y) = ∑'_{x odd, U x = y} (3 / 2^{a(x)}) * (a(x) - 2)` equals
`0` if `y ≡ 0 (mod 3)`, `2 / 3` if `y ≡ 1 (mod 3)`, and `-2 / 3` if `y ≡ 2 (mod 3)` (mean zero mod `3`). -/
theorem syrOp_val_sub_two_eq {y : ℕ} (hy : y % 2 = 1) :
    HasSum (fun x : ℕ =>
      if x % 2 = 1 ∧ syr x = y then (3 / (2 : ℝ) ^ syrVal x) * ((syrVal x : ℝ) - 2) else 0)
      (if y % 3 = 0 then 0 else if y % 3 = 1 then (2 / 3 : ℝ) else -(2 / 3 : ℝ)) := by
  by_cases h3 : 3 ∣ y
  · have hmod0 : y % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
    simp only [hmod0, ↓reduceIte]
    have hfn : (fun x : ℕ =>
        if x % 2 = 1 ∧ syr x = y then (3 / (2 : ℝ) ^ syrVal x) * ((syrVal x : ℝ) - 2) else 0) = fun _ => 0 := by
      funext x; split_ifs with h
      · exfalso; exact syr_not_dvd_three_36a x (h.2.symm ▸ h3)
      · rfl
    rw [hfn]; exact hasSum_zero
  · have hbij := sibling_bij_36a hy h3
    have hgeom0 : HasSum (fun j : ℕ => (1 : ℝ) / (4 : ℝ) ^ j) (4 / 3) := by
      have h1 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
      have hr : (1 - 1 / 4 : ℝ)⁻¹ = 4 / 3 := by norm_num
      rw [hr] at h1
      exact h1.congr_fun fun j => by rw [one_div_pow]
    have hgeom1 := hasSum_nat_div_four_pow_36a
    have hmod_ne0 : y % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
    refine (hbij.1.hasSum_iff ?_).mp ?_
    · intro x hx
      split_ifs with h
      · exfalso; obtain ⟨j, hj⟩ := (hbij.2 x).mp h; exact hx ⟨j, hj⟩
      · rfl
    · by_cases hmod1 : y % 3 = 1
      · simp only [hmod1, ↓reduceIte]
        have hsum := hgeom1.mul_left (3 / 2 : ℝ)
        have hrhs : (3 / 2 : ℝ) * (4 / 9) = 2 / 3 := by norm_num
        rw [hrhs] at hsum
        refine hsum.congr_fun fun j => ?_
        dsimp only [Function.comp_apply]
        have hs := sibling_spec_36a hy h3 j
        have ha : syrVal (sibling y j) = 2 + 2 * j := by rw [hs.2.2.1]; simp [syrMinVal, hmod1]
        simp only [hs.2.1, hs.2.2.2, and_self, ↓reduceIte, ha]
        rw [pow_add, pow_mul]; push_cast
        have h4 : ((2 : ℝ) ^ 2) ^ j = (4 : ℝ) ^ j := by norm_num
        rw [h4]; ring
      · simp only [hmod_ne0, hmod1, ↓reduceIte]
        have hsum := ((hgeom1.mul_left (3 : ℝ)).sub (hgeom0.mul_left (3 / 2 : ℝ)))
        have hrhs : (3 : ℝ) * (4 / 9) - (3 / 2 : ℝ) * (4 / 3) = -(2 / 3 : ℝ) := by norm_num
        rw [hrhs] at hsum
        refine hsum.congr_fun fun j => ?_
        dsimp only [Function.comp_apply]
        have hs := sibling_spec_36a hy h3 j
        have ha : syrVal (sibling y j) = 1 + 2 * j := by rw [hs.2.2.1]; simp [syrMinVal, hmod1]
        simp only [hs.2.1, hs.2.2.2, and_self, ↓reduceIte, ha]
        rw [pow_add, pow_mul]; push_cast
        have h4 : ((2 : ℝ) ^ 2) ^ j = (4 : ℝ) ^ j := by norm_num
        rw [h4]; ring

/-- **Exact Abel First-Moment Identity (`phase_mass_abel_sum_eq`):**
For every `B : DivComp`, `r ∈ B`, and `N : ℕ`:
`∑_{t < N} P_B(t) = (∑_{s ∈ [1, N]} s * (P_B(s - 1) - P_B(s))) + N * P_B(N)`,
where `P_B(s - 1) - P_B(s) = ∑'_{y ∈ S_s} w_B(y) * χ_3(y)`. -/
theorem phase_mass_abel_sum_eq (B : DivComp) {r : ℕ} (hr : inDivComp B r) (N : ℕ) :
    (∀ s : ℤ, HasSum (fun y : ℕ => if inPhaseSliceZ r s y then divWeight B y * chi3 y else 0)
      (phaseMass B r (s - 1) - phaseMass B r s)) ∧
    ∑ t ∈ Finset.range N, phaseMass B r (t : ℤ) =
      (∑ s ∈ Finset.Icc 1 N, (s : ℝ) * (phaseMass B r ((s : ℤ) - 1) - phaseMass B r (s : ℤ))) +
      (N : ℝ) * phaseMass B r (N : ℤ) := by
  constructor
  · intro s
    have hsp := phaseMass_spec B hr s
    have hsub := hsp.2.2.sub hsp.1
    refine hsub.congr_fun fun y => ?_
    split_ifs with hy
    · have hc : syrDensity 1 y - 1 = chi3 y := by
        have := syrDiff_zero_eq_chi3 y
        unfold syrDiff at this; rw [syrDensity_zero] at this; exact this
      rw [← hc]; ring
    · ring
  · induction N with
    | zero => simp
    | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [Finset.sum_range_succ, ih, hIcc, Finset.sum_insert (by simp)]
      have hcast : ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) := by omega
      rw [hcast, Nat.cast_succ]
      ring

/-- Exact finite-horizon logarithmic-cutoff telescope on `B_X(x) = min (log x) (log X)` and
conditional positive-phase summability / entropy bridge:
if the two mean-zero ternary cutoff discrepancies (`chi3` and `a - 2`) plus the height-cutoff
drift error stay uniformly bounded in `X`, then
`∑_{t ≥ 0} P_B(t) < ∞ ↔ H(μ_0) < ∞`. -/
theorem positive_phase_summable_iff_finite_slice_entropy_of_bounded_discrepancy
    (B : DivComp) {r : ℕ} (hr : inDivComp B r)
    (hdisc : ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
      |(∑' x : ℕ, if inPhaseSliceZ r 0 x then divWeight B x * min (Real.log (x : ℝ)) (Real.log (X : ℝ)) else 0) -
       Real.log (4 / 3) * (∑ t ∈ Finset.range X,
         ∑' x : ℕ, if inPhaseSliceZ r (t : ℤ) x ∧ x ≤ X then divWeight B x else 0)| ≤ C) :
    Summable (fun t : ℕ => phaseMass B r (t : ℤ)) ↔
    Summable (fun x : ℕ =>
      if inPhaseSliceZ r 0 x then -muWeight B r 0 x * Real.log (muWeight B r 0 x) else 0) := by
  rw [← slice_log_moment_iff_shannon_entropy B hr 0]
  rcases hdisc with ⟨C, hC⟩
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hsp0 := phaseMass_spec B hr 0
  have hM0_sum : ∀ X : ℕ, 1 ≤ X →
      Summable (fun x : ℕ => if inPhaseSliceZ r 0 x then divWeight B x * min (Real.log (x : ℝ)) (Real.log (X : ℝ)) else 0) := by
    intro X hX
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    refine (hsp0.1.summable.mul_right (Real.log (X : ℝ))).of_nonneg_of_le (fun x => by
      split_ifs with hx
      · have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by have := hx.1; omega)
        exact mul_nonneg (divWeight_nonneg B x) (le_min (Real.log_nonneg hx1) hlogX_nn)
      · exact le_rfl) fun x => by
      split_ifs with hx
      · exact mul_le_mul_of_nonneg_left (min_le_right _ _) (divWeight_nonneg B x)
      · simp
  constructor
  · intro hP_sum
    have hnn : ∀ x : ℕ, 0 ≤ if inPhaseSliceZ r 0 x then divWeight B x * Real.log (x : ℝ) else 0 := fun x => by
      split_ifs with hx
      · exact mul_nonneg (divWeight_nonneg B x) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by have := hx.1; omega)))
      · exact le_rfl
    refine summable_of_sum_range_le hnn (c := Real.log (4 / 3) * (∑' t : ℕ, phaseMass B r (t : ℤ)) + C) fun N => ?_
    set X := max 1 N
    have hX1 : 1 ≤ X := le_max_left _ _
    have hle_M : ∑ x ∈ Finset.range N, (if inPhaseSliceZ r 0 x then divWeight B x * Real.log (x : ℝ) else 0) ≤
        ∑' x : ℕ, if inPhaseSliceZ r 0 x then divWeight B x * min (Real.log (x : ℝ)) (Real.log (X : ℝ)) else 0 := by
      have hterm : ∑ x ∈ Finset.range N, (if inPhaseSliceZ r 0 x then divWeight B x * Real.log (x : ℝ) else 0) =
          ∑ x ∈ Finset.range N, if inPhaseSliceZ r 0 x then divWeight B x * min (Real.log (x : ℝ)) (Real.log (X : ℝ)) else 0 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        split_ifs with hxs
        · have hx_le : (x : ℝ) ≤ (X : ℝ) := by
            rw [Finset.mem_range] at hx
            exact_mod_cast (show x ≤ X by have := le_max_right 1 N; omega)
          have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by have := hxs.1; omega)
          rw [min_eq_left (Real.log_le_log hx_pos hx_le)]
        · rfl
      rw [hterm]
      exact (hM0_sum X hX1).sum_le_tsum (Finset.range N) fun x _ => by
        split_ifs with hx
        · exact mul_nonneg (divWeight_nonneg B x) (le_min (Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by have := hx.1; omega)))
            (Real.log_nonneg (by exact_mod_cast hX1)))
        · exact le_rfl
    have hA_le : (∑ t ∈ Finset.range X, (∑' x : ℕ, if inPhaseSliceZ r (t : ℤ) x ∧ x ≤ X then divWeight B x else 0)) ≤
        ∑' t : ℕ, phaseMass B r (t : ℤ) := by
      calc ∑ t ∈ Finset.range X, (∑' x : ℕ, if inPhaseSliceZ r (t : ℤ) x ∧ x ≤ X then divWeight B x else 0)
          ≤ ∑ t ∈ Finset.range X, phaseMass B r (t : ℤ) := by
            refine Finset.sum_le_sum fun t _ => ?_
            have hspt := phaseMass_spec B hr (t : ℤ)
            rw [← hspt.1.tsum_eq]
            have hsub_s : Summable (fun x : ℕ => if inPhaseSliceZ r (t : ℤ) x ∧ x ≤ X then divWeight B x else 0) :=
              hspt.1.summable.of_nonneg_of_le (fun _ => by split_ifs <;> [exact divWeight_nonneg B _; exact le_rfl])
                fun x => by
                  by_cases h : inPhaseSliceZ r (t : ℤ) x ∧ x ≤ X
                  · simp [h]
                  · simp only [h, ↓reduceIte]; split_ifs <;> [exact divWeight_nonneg B x; exact le_rfl]
            exact hsub_s.tsum_le_tsum (fun x => by
              by_cases h : inPhaseSliceZ r (t : ℤ) x ∧ x ≤ X
              · simp [h]
              · simp only [h, ↓reduceIte]; split_ifs <;> [exact divWeight_nonneg B x; exact le_rfl])
              hspt.1.summable
        _ ≤ ∑' t : ℕ, phaseMass B r (t : ℤ) :=
            hP_sum.sum_le_tsum (Finset.range X) fun t _ => (phaseMass_spec B hr (t : ℤ)).2.1.le
    have habs := (abs_le.mp (hC X hX1)).2
    nlinarith
  · intro hlog_sum
    -- Converse: `∑_{t < N} P_B(t) ≤ (∑'_{x ∈ S_0} w(x) log x + C) / log(4/3)` by sending `X → ∞` for fixed `N`!
    set L₀ := ∑' x : ℕ, if inPhaseSliceZ r 0 x then divWeight B x * Real.log (x : ℝ) else 0
    refine summable_of_sum_range_le (fun t => (phaseMass_spec B hr (t : ℤ)).2.1.le)
      (c := (L₀ + C) / Real.log (4 / 3)) fun N => ?_
    have hlim_t : ∀ t : ℕ,
        Tendsto (fun X : ℕ => ∑' x : ℕ, if inPhaseSliceZ r (t : ℤ) x ∧ x ≤ X then divWeight B x else 0)
          atTop (nhds (phaseMass B r (t : ℤ))) := by
      intro t
      have hspt := phaseMass_spec B hr (t : ℤ)
      have h1 := hspt.1.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      refine h1.congr fun X => ?_
      dsimp only [Function.comp_apply]
      rw [tsum_eq_sum (s := Finset.range (X + 1)) (fun x hx => by
        rw [Finset.mem_range, not_lt] at hx; simp [show ¬ x ≤ X by omega])]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx; simp [show x ≤ X by omega]
    have hlim_sum : Tendsto (fun X : ℕ =>
        ∑ t ∈ Finset.range N, (∑' x : ℕ, if inPhaseSliceZ r (t : ℤ) x ∧ x ≤ X then divWeight B x else 0))
        atTop (nhds (∑ t ∈ Finset.range N, phaseMass B r (t : ℤ))) := by
      induction N with
      | zero => simp
      | succ N ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (hlim_t N)
    refine le_of_tendsto hlim_sum ?_
    filter_upwards [eventually_ge_atTop (max 1 N)] with X hX
    have hX1 : 1 ≤ X := le_trans (le_max_left 1 N) hX
    have hXN : N ≤ X := le_trans (le_max_right 1 N) hX
    have hM_le_L₀ : (∑' x : ℕ, if inPhaseSliceZ r 0 x then divWeight B x * min (Real.log (x : ℝ)) (Real.log (X : ℝ)) else 0) ≤ L₀ := by
      refine (hM0_sum X hX1).tsum_le_tsum (fun x => ?_) hlog_sum
      split_ifs with hx
      · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (divWeight_nonneg B x)
      · exact le_rfl
    have hA_ge : (∑ t ∈ Finset.range N, (∑' x : ℕ, if inPhaseSliceZ r (t : ℤ) x ∧ x ≤ X then divWeight B x else 0)) ≤
        ∑ t ∈ Finset.range X, (∑' x : ℕ, if inPhaseSliceZ r (t : ℤ) x ∧ x ≤ X then divWeight B x else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hXN) fun _ _ _ =>
        tsum_nonneg fun _ => by split_ifs <;> [exact divWeight_nonneg B _; exact le_rfl]
    have habs := (abs_le.mp (hC X hX1)).1
    rw [le_div_iff₀ hlog43_pos]
    nlinarith

/-- **Pillar 3.3 (`minus_one_shadow_spike_lower_bound`):**
Along the `-1` ternary shadow `y_n = 2 * 3^n - 1`, the depth-`n` Syracuse density obeys
`ρ_n(2 * 3^n - 1) ≥ (3 / 2)^n` for EVERY `n : ℕ` (in particular growing at least as
`((2 * 3^n - 1) / 2)^{1 - log 2 / log 3}` for `n ≥ 1`, sharply contrasting the linear
`F_B * r_t` spike forced on divergent rays). -/
theorem minus_one_shadow_spike_lower_bound :
    (∀ n : ℕ, (3 / 2 : ℝ) ^ n ≤ syrDensity n (2 * 3 ^ n - 1)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (((2 * 3 ^ n - 1 : ℕ) : ℝ) / 2) ^ (1 - Real.log 2 / Real.log 3) ≤
        syrDensity n (2 * 3 ^ n - 1)) := by
  have hmain : ∀ n : ℕ, (3 / 2 : ℝ) ^ n ≤ syrDensity n (2 * 3 ^ n - 1) := by
    intro n
    induction n with
    | zero =>
      simp [syrDensity_zero]
    | succ n ih =>
      set y := 2 * 3 ^ (n + 1) - 1
      set x := 4 * 3 ^ n - 1
      have h3n_pos : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
      have hy_odd : y % 2 = 1 := by
        dsimp only [y]
        have : 2 ≤ 2 * 3 ^ (n + 1) := by rw [pow_succ]; nlinarith
        omega
      have hx_odd : x % 2 = 1 := by
        dsimp only [x]
        have : 4 ≤ 4 * 3 ^ n := by nlinarith
        omega
      have hsp_x : 2 ^ 1 * y = 3 * x + 1 := by
        dsimp only [x, y]; rw [pow_succ]; omega
      have hu := twoVal_unique_36a hy_odd hsp_x
      have hx_syr : syr x = y := by
        change (3 * x + 1) / 2 ^ twoVal (3 * x + 1) = y
        rw [hu.1, hu.2]
      have hx_val : syrVal x = 1 := hu.1
      -- `x ≡ 2 * 3^n - 1 [MOD 3^n]`, so `syrDensity n x = syrDensity n (2 * 3^n - 1)`!
      have hmod : (x : ZMod (3 ^ n)) = ((2 * 3 ^ n - 1 : ℕ) : ZMod (3 ^ n)) := by
        refine (ZMod.natCast_eq_natCast_iff _ _ _).mpr ?_
        have hx_split : x = 2 * 3 ^ n + (2 * 3 ^ n - 1) := by dsimp only [x]; omega
        rw [hx_split, Nat.ModEq, Nat.mul_add_mod_self_right]
      have hdens_eq : syrDensity n x = syrDensity n (2 * 3 ^ n - 1) := by
        unfold syrDensity; rw [hmod]
      have hstep := syrDensity_step n hy_odd
      have hle_single := hstep.summable.le_tsum x (fun z _ => by
        split_ifs <;> [exact mul_nonneg (by positivity) (syrDensity_nonneg n z); exact le_rfl])
      rw [hstep.tsum_eq] at hle_single
      simp only [hx_odd, hx_syr, and_self, ↓reduceIte, hx_val, pow_one, hdens_eq] at hle_single
      calc (3 / 2 : ℝ) ^ (n + 1)
          = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ n := by rw [pow_succ']
        _ ≤ (3 / 2 : ℝ) * syrDensity n (2 * 3 ^ n - 1) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ syrDensity (n + 1) y := hle_single
  refine ⟨hmain, fun n hn => ?_⟩
  have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log (2 : ℝ) < Real.log (3 : ℝ) := Real.log_lt_log (by norm_num) (by norm_num)
  have hexp_pos : 0 ≤ 1 - Real.log 2 / Real.log 3 := by
    have : Real.log 2 / Real.log 3 ≤ 1 := (div_le_one hlog3_pos).mpr hlog2_lt.le
    linarith
  have hpow_eq : ((3 : ℝ) ^ n) ^ (1 - Real.log 2 / Real.log 3) = (3 / 2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast (3 : ℝ) n, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (3 / 2 : ℝ) n,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    congr 1
    rw [Real.log_div (by norm_num) (by norm_num)]
    field_simp [hlog3_pos.ne']
  have hy_lt : ((2 * 3 ^ n - 1 : ℕ) : ℝ) / 2 ≤ (3 : ℝ) ^ n := by
    have h3n : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    have hnat : 2 * 3 ^ n - 1 ≤ 2 * 3 ^ n := Nat.sub_le _ _
    have hreal : ((2 * 3 ^ n - 1 : ℕ) : ℝ) ≤ 2 * (3 : ℝ) ^ n := by exact_mod_cast hnat
    linarith
  calc (((2 * 3 ^ n - 1 : ℕ) : ℝ) / 2) ^ (1 - Real.log 2 / Real.log 3)
      ≤ ((3 : ℝ) ^ n) ^ (1 - Real.log 2 / Real.log 3) :=
        Real.rpow_le_rpow (by positivity) hy_lt hexp_pos
    _ = (3 / 2 : ℝ) ^ n := hpow_eq
    _ ≤ syrDensity n (2 * 3 ^ n - 1) := hmain n

end Pillar3ThreeCoordinateAndEntropy

/-! ## Section 4: Axiom Hygiene Verification -/

#print axioms inDivComp_syrOdd_iff
#print axioms inDivComp_syr_iff
#print axioms divWeight_nonneg
#print axioms divWeight_pos
#print axioms divWeight_le_inv
#print axioms divWeight_step
#print axioms divWeight_iter
#print axioms divWitness_of_odd
#print axioms divWitness_nonneg
#print axioms divWitness_le_inv
#print axioms divWitness_zero_of_not_inFullDivComp
#print axioms divWitness_spec
#print axioms divWeight_le_divWitness
#print axioms divWeight_backward_fiber_hasSum
#print axioms divergent_witness_not_summable
#print axioms divergent_witness_log_lower_bound
#print axioms divergent_component_pos_lower_log_density
#print axioms divergent_witness_weighted_l2_threshold
#print axioms divergent_witness_weighted_l2_log_endpoint
#print axioms divergent_escape_defect_dirichlet_bridge
#print axioms inPhaseSliceZ_nat_iff
#print axioms inPhaseSliceZ_syr_iff
#print axioms inPhaseSliceZ_inDivComp
#print axioms inPhaseSliceZ_unique
#print axioms phase_slice_fatou_eq_int
#print axioms sibling_succ
#print axioms inPhaseSliceZ_nonempty
#print axioms phaseMass_spec
#print axioms muWeight_hasSum_one
#print axioms h_weighted_flow_pushforward_and_ray_concentration
#print axioms sibling_fiber_geometric_weights
#print axioms unweighted_phase_atom_le_three_fourths
#print axioms padicValNat_three_four_pow_sub_one
#print axioms sibling_three_adic_valuation_isometry
#print axioms phase_slice_mod_three_pow_bounds
#print axioms phase_slice_mod_three_hull
#print axioms phase_slice_ratio_bounds
#print axioms bernsteinHeight_eq_syrCInfty
#print axioms bernsteinHeight_step
#print axioms bernsteinHeight_iter
#print axioms three_coordinate_dyadic_ratio_lock
#print axioms three_coordinate_diagonal_incompatibility_package
#print axioms rDiscInf_uniform_pos_floor_of_divergent
#print axioms slice_log_moment_iff_shannon_entropy
#print axioms syr_log_drift_eq
#print axioms syrOp_val_sub_two_eq
#print axioms phase_mass_abel_sum_eq
#print axioms positive_phase_summable_iff_finite_slice_entropy_of_bounded_discrepancy
#print axioms minus_one_shadow_spike_lower_bound

end Collatz.Wave36.DivergentLogDensityAndThreeCoordinateRigidity
