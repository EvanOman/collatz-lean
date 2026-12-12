import Collatz.Wave36.DivergentLogDensityAndThreeCoordinateRigidity
import Collatz.Wave37.GramHankelPositivityAndMahlerBergman
import Collatz.Wave37.Wave37RedTeamAndRosettaStone
import Collatz.Theory.EffectiveLinearFormsAndPade

/-!
# Wave 38A — Negative-Time `2^a 3^b` Haar Equidistribution of Divergent Phase Slices, Unconditional Positive-Phase Summability / Slice Entropy Equivalence, Exact `H_2(1 / log₂ 3)` Binary Prefix-Set Dimension, & Master 11-Way Global-Equivalences Rosetta Stone

`Collatz.Conjecture` remains **open**. Every global equivalence and structural obstruction below
is anchored directly to frozen `Collatz.iter` (`Collatz/Statement.lean`) with ZERO `sorry`,
ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, zero warnings, and strictly targeted imports.

## Pillar 1 — Negative-Time `2^a 3^b` Haar Equidistribution & Unconditional Slice-Entropy Equivalence
- Exact fixed-clock shell transport `syrStepOpShell` and superpolynomial `L¹` mixing bound on
  mean-zero `3^b`-periodic tests via Wave 32B's `joint_affine_sublinear_extra_precision`.
- Exact crossing partition `crossingDepth b z` yielding summable unnormalized discrepancies over
  all integer phases `t : ℤ` for every mean-zero `3^b`-periodic test and (via the exact `a`-step
  dyadic lift `liftModTwoThree`) every mean-zero `(2^a * 3^b)`-periodic odd test.
- **`negative_time_mod_three_pow_haar_equidistribution`** &
  **`negative_time_mod_two_three_haar_equidistribution`**: as `k → ∞`,
  `P_B(-k) → F_B`, `P_B(-k, c mod 3^m) → F_B / 3^m`, `μ_{-k}(c mod 3^m) → 1 / 3^m`, and
  `P_B(-k, c mod 2^a 3^b) → F_B / (2^{a-1} 3^b)`, `μ_{-k}(c mod 2^a 3^b) → 1 / (2^{a-1} 3^b)`
  for every odd `c`, with summable unnormalized discrepancies across all `t : ℤ`.
- **`positive_phase_summable_iff_finite_slice_entropy_unconditional`**: closes Wave 36A's
  bounded-discrepancy caveat **100% unconditionally**:
  `Summable (fun t : ℕ => phaseMass B r (t : ℤ)) ↔ Summable (fun x : ℕ => if inPhaseSliceZ r 0 x then -muWeight B r 0 x * Real.log (muWeight B r 0 x) else 0)`.

## Pillar 2 — Exact Initial-Period Excess Criterion & Exact `H_2(1 / log₂ 3)` Binary Prefix-Set Dimension
- Exact single-period average identity `(1 / (2 * 3^k)) * ∑_{y < 2*3^k odd} ρ_k(y) = 1 / 2`,
  **`initial_period_excess_ge_two_divFlux`**, and
  **`initial_period_excess_le_zero_implies_all_orbits_bounded`**.
- Kernel-certified rational enclosure `949955 / 1000000 < H_2(1 / log₂ 3) < 949956 / 1000000`.
- Exact binary critical-drift prefix set `inCritPrefix m` (`2^{S_j(x)} ≤ 3^j` for `1 ≤ j ≤ m`),
  last-exit confinement `E_T ⊆ A_T ∩ P_{⌊T^{1/10}⌋}` via effective two-logarithm lower bounds,
  annular atomic mass lower bound `∑_{x ∈ A_T ∩ P_{⌊T^{1/10}⌋}} h(x)/x ≥ ∑_{B ∈ S} F_B - ε`,
  and exact Chernoff binary-cylinder cover bound `#(P_m mod 2^{B_m}) ≤ 2^{H_2(1/log₂ 3) * B_m}`
  giving **`divergent_prefix_set_hausdorff_dim_bound`** (box/Hausdorff dimension `≤ H_2(1/log₂ 3) < 0.95`).

## Pillar 3 — Master 11-Way Global-Equivalences Rosetta Stone & 7-Way No-Divergence Rosetta Stone
- **`collatz_eleven_way_rosetta_stone`**: single 11-way `List.TFAE` directly on frozen
  `Collatz.Conjecture`, uniting Wave 37B's 9-way Rosetta Stone with Wave 37A's Gram–Hankel
  determinant-ratio equivalence (`det H_N / det M_N → 0`) and mod-9 pointwise dual recurrence
  (`‖x_H‖_{ℓ¹} / H → 0`).
- **`collatz_no_divergence_seven_way_rosetta_stone`**: 7-way `List.TFAE` directly on frozen
  `Collatz.iter` combining Wave 37B's 6-way No-Divergence Rosetta Stone with exact Dirichlet
  escape-defect saturation `∑'_{y odd} h(y) / (y (3y + 1)) = (1/2) log(4/3)`, paired with the
  initial-period excess and annular prefix-mass sufficiency criteria.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave38.SliceEquidistributionAtomicDimensionAndElevenWayRosetta

open Collatz
open Collatz.Theory
open Collatz.Wave6.FineScale
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes hiding oddCount
open Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler
open Collatz.Wave31.DivergentSummabilityAndAffineDefects
open Collatz.Wave32.SuperpolynomialKrasikovAndCoalescence
open Collatz.Wave33.GlobalPotentialAndModNineEquivalences
open Collatz.Wave34.DecoupledEscapeEnergyAndCycleProjection
open Collatz.Wave35.RootArrivalSaturationAndPairTrichotomy
open Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly
open Collatz.Wave36.CycleFinitenessBarriersAndConwayBoundary
open Collatz.Wave36.DivergentLogDensityAndThreeCoordinateRigidity
open Collatz.Wave37.GramHankelPositivityAndMahlerBergman
open Collatz.Wave37.Wave37RedTeamAndRosettaStone
open Filter Topology
open scoped BigOperators Classical

/-! ## Section 0: Shared Elementary Syracuse Helpers -/

section Helpers38A

private theorem twoVal_of_odd_38a {n : ℕ} (h : n % 2 = 1) : twoVal n = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    unfold twoVal
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

private theorem twoVal_two_mul_38a {n : ℕ} (hn : 0 < n) : twoVal (2 * n) = twoVal n + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  rw [hm]
  conv_lhs => unfold twoVal
  have hev : (m + 1) % 2 = 0 := by omega
  have hdiv : (m + 1) / 2 = n := by omega
  simp [hev, hdiv]

private theorem twoVal_spec_38a {n : ℕ} (hn : 0 < n) :
    2 ^ twoVal n * (n / 2 ^ twoVal n) = n ∧ (n / 2 ^ twoVal n) % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hev : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm_pos : 0 < m := by omega
      have hsub := ih m (by omega) hm_pos
      rw [twoVal_two_mul_38a hm_pos, pow_succ']
      have hdiv : 2 * m / (2 * 2 ^ twoVal m) = m / 2 ^ twoVal m :=
        Nat.mul_div_mul_left m (2 ^ twoVal m) (by decide)
      rw [hdiv]
      exact ⟨by rw [mul_assoc, hsub.1], hsub.2⟩
    · have hodd : n % 2 = 1 := by omega
      rw [twoVal_of_odd_38a hodd]
      simpa using hodd

private theorem syr_spec_38a (x : ℕ) :
    2 ^ syrVal x * syr x = 3 * x + 1 ∧ syr x % 2 = 1 :=
  twoVal_spec_38a (Nat.succ_pos (3 * x))

private theorem syrVal_pos_38a {x : ℕ} (hx : x % 2 = 1) : 1 ≤ syrVal x := by
  obtain ⟨m, hm⟩ : ∃ m, 3 * x + 1 = 2 * m := ⟨(3 * x + 1) / 2, by omega⟩
  have hm_pos : 0 < m := by omega
  change 1 ≤ twoVal (3 * x + 1)
  rw [hm, twoVal_two_mul_38a hm_pos]
  omega

private theorem syrOdd_zero_38a (x : ℕ) : syrOdd x 0 = x := rfl

private theorem syrOdd_add_38a (x a b : ℕ) :
    syrOdd x (a + b) = syrOdd (syrOdd x a) b := by
  induction a generalizing x with
  | zero => simp [syrOdd, Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter]
  | succ a ih => rw [Nat.succ_add]; exact ih (syr x)

private theorem syrOdd_succ_38a (x k : ℕ) :
    syrOdd x (k + 1) = syr (syrOdd x k) := by
  simpa [syrOdd, Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter] using syrOdd_add_38a x k 1

private theorem syrOdd_odd_38a {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    syrOdd x k % 2 = 1 := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [syrOdd_succ_38a]; exact (syr_spec_38a _).2

private theorem syrOdd_pos_38a {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    0 < syrOdd x k := by
  have := syrOdd_odd_38a hx k; omega

private theorem syrValSum_zero_38a (x : ℕ) : syrValSum x 0 = 0 := rfl

private theorem syrValSum_succ_38a (x k : ℕ) :
    syrValSum x (k + 1) = syrValSum x k + syrVal (syrOdd x k) := by
  induction k generalizing x with
  | zero => simp [syrValSum, syrCValSum, syrOdd_zero_38a]
  | succ k ih =>
    change syrVal x + syrValSum (syr x) (k + 1) =
      (syrVal x + syrValSum (syr x) k) + syrVal (syrOdd x (k + 1))
    rw [ih (syr x), Nat.add_assoc]
    rfl

private theorem shortcutIter_syrValSum_eq_38a {x : ℕ} (hx : x % 2 = 1) (K : ℕ) :
    shortcutIter (syrValSum x K) x = syrOdd x K := by
  induction K with
  | zero => simp [syrValSum_zero_38a, syrOdd_zero_38a, shortcutIter]
  | succ K ih =>
    have hstep : ∀ y : ℕ, y % 2 = 1 → shortcutIter (syrVal y) y = syr y := by
      intro y hy
      have hsp := (syr_spec_38a y).1
      have hv := syrVal_pos_38a hy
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
    rw [syrValSum_succ_38a, hadd, ih, syrOdd_succ_38a]
    exact hstep (syrOdd x K) (syrOdd_odd_38a hx K)

private theorem syr_orbit_telescoping_prod_38a {x : ℕ} (hx : x % 2 = 1) (j : ℕ) :
    (2 : ℝ) ^ syrValSum x j / (3 : ℝ) ^ j =
      ((x : ℝ) / (syrOdd x j : ℝ)) *
        ∏ i ∈ Finset.range j, (1 + 1 / (3 * (syrOdd x i : ℝ))) := by
  induction j with
  | zero =>
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    simp [syrValSum_zero_38a, syrOdd_zero_38a, div_self hx_pos.ne']
  | succ j ih =>
    rw [syrValSum_succ_38a, pow_add, pow_succ, Finset.prod_range_succ, syrOdd_succ_38a]
    have hsp : (2 : ℝ) ^ syrVal (syrOdd x j) * (syr (syrOdd x j) : ℝ) =
        3 * (syrOdd x j : ℝ) + 1 := by exact_mod_cast (syr_spec_38a (syrOdd x j)).1
    have hj_pos : (0 : ℝ) < (syrOdd x j : ℝ) := by exact_mod_cast syrOdd_pos_38a hx j
    have hs_pos : (0 : ℝ) < (syr (syrOdd x j) : ℝ) := by
      exact_mod_cast (show 0 < syr (syrOdd x j) by have := (syr_spec_38a (syrOdd x j)).2; omega)
    have hstep : (2 : ℝ) ^ syrVal (syrOdd x j) / 3 =
        ((syrOdd x j : ℝ) / (syr (syrOdd x j) : ℝ)) * (1 + 1 / (3 * (syrOdd x j : ℝ))) := by
      field_simp [hj_pos.ne', hs_pos.ne']
      linarith
    calc ((2 : ℝ) ^ syrValSum x j * (2 : ℝ) ^ syrVal (syrOdd x j)) / ((3 : ℝ) ^ j * 3)
        = ((2 : ℝ) ^ syrValSum x j / (3 : ℝ) ^ j) * ((2 : ℝ) ^ syrVal (syrOdd x j) / 3) := by ring
      _ = (((x : ℝ) / (syrOdd x j : ℝ)) * ∏ i ∈ Finset.range j, (1 + 1 / (3 * (syrOdd x i : ℝ)))) *
          (((syrOdd x j : ℝ) / (syr (syrOdd x j) : ℝ)) * (1 + 1 / (3 * (syrOdd x j : ℝ)))) := by
          rw [ih, hstep]
      _ = ((x : ℝ) / (syr (syrOdd x j) : ℝ)) *
          ((∏ i ∈ Finset.range j, (1 + 1 / (3 * (syrOdd x i : ℝ)))) *
            (1 + 1 / (3 * (syrOdd x j : ℝ)))) := by
          field_simp [hj_pos.ne', hs_pos.ne']

end Helpers38A

/-! ## Section 1: Pillar 1 — Negative-Time `2^a 3^b` Haar Equidistribution & Unconditional Slice-Entropy Equivalence -/

section Pillar1EquidistributionAndEntropy

/-! ### 1.1 Exact Backward-Word Bijection, Fixed-Clock Shell Operator `L^j_s`, & Superpolynomial `L¹` Mixing -/

private theorem twoVal_unique_38a {n a y : ℕ} (hy : y % 2 = 1) (h : 2 ^ a * y = n) :
    twoVal n = a ∧ n / 2 ^ a = y := by
  have hy_pos : 0 < y := by omega
  have hdiv : n / 2 ^ a = y := by rw [← h, Nat.mul_div_right y (by positivity)]
  have hval : ∀ k : ℕ, twoVal (2 ^ k * y) = k := by
    intro k
    induction k with
    | zero => simpa using twoVal_of_odd_38a hy
    | succ k ih => rw [pow_succ', mul_assoc, twoVal_two_mul_38a (by positivity), ih]
  rw [← h, hval a]
  exact ⟨rfl, by simpa [h] using hdiv⟩

private theorem syr_le_two_mul_38a {x : ℕ} (hx : x % 2 = 1) : syr x ≤ 2 * x := by
  have hsp := (syr_spec_38a x).1
  have hv := syrVal_pos_38a hx
  have h2 : 2 ≤ 2 ^ syrVal x :=
    le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hv)
  have h1 : 2 * syr x ≤ 3 * x + 1 := by nlinarith
  omega

private theorem syrOdd_le_two_pow_mul_38a {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    syrOdd x k ≤ 2 ^ k * x := by
  induction k with
  | zero => simp [syrOdd_zero_38a]
  | succ k ih =>
    rw [syrOdd_succ_38a]
    calc syr (syrOdd x k) ≤ 2 * syrOdd x k := syr_le_two_mul_38a (syrOdd_odd_38a hx k)
      _ ≤ 2 * (2 ^ k * x) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) * x := by rw [pow_succ']; ring

private theorem syrOdd_one_eq_syr_38a (x : ℕ) : syrOdd x 1 = syr x := by
  simpa [syrOdd_zero_38a] using syrOdd_succ_38a x 0

private theorem syrValSum_add_38a (x a b : ℕ) :
    syrValSum x (a + b) = syrValSum x a + syrValSum (syrOdd x a) b := by
  induction b with
  | zero => simp [syrValSum_zero_38a]
  | succ b ih =>
    rw [← Nat.add_assoc, syrValSum_succ_38a, syrValSum_succ_38a, syrOdd_add_38a, ih, Nat.add_assoc]

/-- Reversed Syracuse valuation word `[a(U^{j-1} x), ..., a(x)]` matching Wave 32B's `backOffset`/`backPoint`. -/
def syrBackWord (x : ℕ) : ℕ → List ℕ
  | 0 => []
  | j + 1 => syrVal (syrOdd x j) :: syrBackWord x j

theorem syrBackWord_spec {x : ℕ} (hx : x % 2 = 1) (j : ℕ) :
    syrBackWord x j ∈ wordShell j (syrValSum x j) ∧
    3 ^ j * x + backOffset (syrBackWord x j) = 2 ^ syrValSum x j * syrOdd x j := by
  induction j with
  | zero =>
    simp [syrBackWord, wordShell, syrValSum_zero_38a, syrOdd_zero_38a, backOffset_nil]
  | succ j ih =>
    rcases ih with ⟨hmem, heq⟩
    rcases mem_wordShell.mp hmem with ⟨hlen, hpos, hsum⟩
    have hv : 1 ≤ syrVal (syrOdd x j) := syrVal_pos_38a (syrOdd_odd_38a hx j)
    have hmem' : syrBackWord x (j + 1) ∈ wordShell (j + 1) (syrValSum x (j + 1)) := by
      rw [mem_wordShell]
      refine ⟨by simp [syrBackWord, hlen], ?_, ?_⟩
      · intro e he
        simp only [syrBackWord, List.mem_cons] at he
        rcases he with rfl | he'
        · exact hv
        · exact hpos e he'
      · simp [syrBackWord, syrValSum_succ_38a, hsum, add_comm]
    refine ⟨hmem', ?_⟩
    rw [syrBackWord, backOffset_cons, hsum, syrValSum_succ_38a, syrOdd_succ_38a, pow_succ', pow_add]
    have hsp := (syr_spec_38a (syrOdd x j)).1
    calc 3 * 3 ^ j * x + (3 * backOffset (syrBackWord x j) + 2 ^ syrValSum x j)
        = 3 * (3 ^ j * x + backOffset (syrBackWord x j)) + 2 ^ syrValSum x j := by ring
      _ = 3 * (2 ^ syrValSum x j * syrOdd x j) + 2 ^ syrValSum x j := by rw [heq]
      _ = 2 ^ syrValSum x j * (3 * syrOdd x j + 1) := by ring
      _ = 2 ^ syrValSum x j * (2 ^ syrVal (syrOdd x j) * syr (syrOdd x j)) := by rw [← hsp]
      _ = 2 ^ syrValSum x j * 2 ^ syrVal (syrOdd x j) * syr (syrOdd x j) := by ring

theorem backPoint_syrBackWord_eq {x : ℕ} (hx : x % 2 = 1) (j b : ℕ) :
    backPoint (j + b) (syrBackWord x j) =
      (syrOdd x j : ZMod (3 ^ (j + b))) -
      (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ syrValSum x j *
        (x : ZMod (3 ^ (j + b))) := by
  have hsp := syrBackWord_spec hx j
  have hsum : (syrBackWord x j).sum = syrValSum x j := (mem_wordShell.mp hsp.1).2.2
  have hcast : ((3 ^ j * x + backOffset (syrBackWord x j) : ℕ) : ZMod (3 ^ (j + b))) =
      ((2 ^ syrValSum x j * syrOdd x j : ℕ) : ZMod (3 ^ (j + b))) := by rw [hsp.2]
  push_cast at hcast
  rw [backPoint_eq_inv_two_mul_backOffset, hsum]
  have hbo : (backOffset (syrBackWord x j) : ZMod (3 ^ (j + b))) =
      (2 : ZMod (3 ^ (j + b))) ^ syrValSum x j * (syrOdd x j : ZMod (3 ^ (j + b))) -
      (3 : ZMod (3 ^ (j + b))) ^ j * (x : ZMod (3 ^ (j + b))) := eq_sub_of_add_eq' hcast
  rw [hbo, mul_sub]
  have hinv : ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ syrValSum x j * (2 : ZMod (3 ^ (j + b))) ^ syrValSum x j = 1 := by
    rw [← mul_pow, mul_comm ((2 : ZMod (3 ^ (j + b)))⁻¹), two_mul_inv_zmod_three_pow, one_pow]
  calc ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ syrValSum x j *
          ((2 : ZMod (3 ^ (j + b))) ^ syrValSum x j * (syrOdd x j : ZMod (3 ^ (j + b)))) -
        ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ syrValSum x j *
          ((3 : ZMod (3 ^ (j + b))) ^ j * (x : ZMod (3 ^ (j + b))))
      = (((2 : ZMod (3 ^ (j + b)))⁻¹) ^ syrValSum x j * (2 : ZMod (3 ^ (j + b))) ^ syrValSum x j) *
          (syrOdd x j : ZMod (3 ^ (j + b))) -
        (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ syrValSum x j *
          (x : ZMod (3 ^ (j + b))) := by ring
    _ = (syrOdd x j : ZMod (3 ^ (j + b))) -
        (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ syrValSum x j *
          (x : ZMod (3 ^ (j + b))) := by rw [hinv, one_mul]

/-- Exact backward-word inversion: every `w ∈ wordShell j s` with `backPoint j w = y` produces
a unique odd integer `x` with `syrOdd x j = y`, `syrValSum x j = s`, and `syrBackWord x j = w`. -/
theorem wordShell_to_syrOdd (j : ℕ) :
    ∀ {s y : ℕ} {w : List ℕ}, y % 2 = 1 → w ∈ wordShell j s →
      backPoint j w = (y : ZMod (3 ^ j)) →
      ∃! x : ℕ, x % 2 = 1 ∧ syrOdd x j = y ∧ syrValSum x j = s ∧ syrBackWord x j = w := by
  induction j with
  | zero =>
    intro s y w hy hw _
    rcases mem_wordShell.mp hw with ⟨hlen, _, hsum⟩
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero hlen
    subst hw0
    simp only [List.sum_nil] at hsum
    subst hsum
    refine ⟨y, ⟨hy, rfl, rfl, rfl⟩, fun x hx => ?_⟩
    simpa [syrOdd_zero_38a] using hx.2.1
  | succ j ih =>
    intro s y w hy hw hbp
    rcases mem_wordShell.mp hw with ⟨hlen, hpos, hsum⟩
    cases w with
    | nil => simp at hlen
    | cons e w' =>
      have he1 : 1 ≤ e := hpos e List.mem_cons_self
      have hlen' : w'.length = j := by simpa using hlen
      have hsum' : e + w'.sum = s := by simpa using hsum
      have hw'_mem : w' ∈ wordShell j w'.sum :=
        mem_wordShell.mpr ⟨hlen', fun a ha => hpos a (List.mem_cons_of_mem e ha), rfl⟩
      -- Multiply `backPoint (j+1) (e :: w') = y` by `2^e` in `ZMod (3^(j+1))`
      have hmul : (3 : ZMod (3 ^ (j + 1))) * backPoint (j + 1) w' + 1 =
          (2 : ZMod (3 ^ (j + 1))) ^ e * (y : ZMod (3 ^ (j + 1))) := by
        have h1 := congrArg (fun z : ZMod (3 ^ (j + 1)) => (2 : ZMod (3 ^ (j + 1))) ^ e * z) hbp
        rw [backPoint_cons, ← mul_assoc, ← mul_pow, two_mul_inv_zmod_three_pow, one_pow, one_mul] at h1
        exact h1
      -- Hence `2^e * y ≡ 1 [MOD 3]`
      have hmod3 : (2 ^ e * y) % 3 = 1 := by
        have hp : coarseProjLe (show 1 ≤ j + 1 by omega)
            ((3 : ZMod (3 ^ (j + 1))) * backPoint (j + 1) w' + 1) =
            coarseProjLe (show 1 ≤ j + 1 by omega)
              ((2 : ZMod (3 ^ (j + 1))) ^ e * (y : ZMod (3 ^ (j + 1)))) := congrArg _ hmul
        simp only [map_add, map_mul, map_pow, map_ofNat, map_one, map_natCast] at hp
        have h3zero : (3 : ZMod (3 ^ 1)) = 0 := by decide
        rw [h3zero, zero_mul, zero_add] at hp
        have hcast : ((1 : ℕ) : ZMod (3 ^ 1)) = ((2 ^ e * y : ℕ) : ZMod (3 ^ 1)) := by
          simpa [Nat.cast_mul, Nat.cast_pow] using hp
        have hme := (ZMod.natCast_eq_natCast_iff 1 (2 ^ e * y) (3 ^ 1)).mp hcast
        rw [Nat.ModEq, pow_one] at hme
        exact hme.symm
      -- One backward step `z = (2^e * y - 1) / 3`
      set z : ℕ := (2 ^ e * y - 1) / 3
      have h2ey_ge : 4 ≤ 2 ^ e * y := by
        have h2e : 2 ≤ 2 ^ e := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) he1)
        by_cases hy1 : y = 1
        · subst hy1
          have he2 : 2 ≤ e := by
            by_contra hlt; have heq : e = 1 := by omega
            rw [heq] at hmod3; norm_num at hmod3
          have h4 : 4 ≤ 2 ^ e := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) he2)
          linarith
        · have : 3 ≤ y := by omega
          nlinarith
      have hz_eq : 3 * z + 1 = 2 ^ e * y := by dsimp only [z]; omega
      have h2e_even : (2 ^ e * y) % 2 = 0 := by
        obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
        rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
      have hz_odd : z % 2 = 1 := by omega
      have hu := twoVal_unique_38a hy hz_eq.symm
      have hz_syr : syr z = y := by
        change (3 * z + 1) / 2 ^ twoVal (3 * z + 1) = y
        rw [hu.1, hu.2]
      have hz_val : syrVal z = e := hu.1
      -- Show `backPoint j w' = (z : ZMod (3 ^ j))`
      have hbp_z : backPoint j w' = (z : ZMod (3 ^ j)) := by
        have h3z : (3 : ZMod (3 ^ (j + 1))) * backPoint (j + 1) w' =
            (3 : ZMod (3 ^ (j + 1))) * (z : ZMod (3 ^ (j + 1))) := by
          have hzcast : ((3 * z + 1 : ℕ) : ZMod (3 ^ (j + 1))) = ((2 ^ e * y : ℕ) : ZMod (3 ^ (j + 1))) := by
            rw [hz_eq]
          push_cast at hzcast
          exact add_right_cancel (hmul.trans hzcast.symm)
        have hcast_eq : ((3 * (backPoint (j + 1) w').val : ℕ) : ZMod (3 ^ (j + 1))) =
            ((3 * z : ℕ) : ZMod (3 ^ (j + 1))) := by
          push_cast; rw [ZMod.natCast_zmod_val]; exact h3z
        have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast_eq
        have hmod_mul : 3 * (backPoint (j + 1) w').val ≡ 3 * z [MOD 3 * 3 ^ j] := by
          have hpow : 3 ^ (j + 1) = 3 * 3 ^ j := pow_succ' 3 j
          simpa only [← hpow] using hmod
        have hmod' : (backPoint (j + 1) w').val ≡ z [MOD 3 ^ j] :=
          Nat.ModEq.mul_left_cancel' (by decide : (3 : ℕ) ≠ 0) hmod_mul
        have hproj : coarseProjLe (Nat.le_succ j) (backPoint (j + 1) w') = backPoint j w' :=
          coarseProjLe_backPoint (Nat.le_succ j) w'
        rw [← hproj, coarseProjLe_val_cast]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod'
      obtain ⟨x, ⟨hx_odd, hx_syr, hx_sum, hx_w⟩, huniq⟩ := ih hz_odd hw'_mem hbp_z
      refine ⟨x, ⟨hx_odd, ?_, ?_, ?_⟩, fun x' hx' => ?_⟩
      · rw [syrOdd_succ_38a, hx_syr, hz_syr]
      · rw [syrValSum_succ_38a, hx_syr, hx_sum, hz_val, add_comm, hsum']
      · rw [syrBackWord, hx_syr, hz_val, hx_w]
      · rcases hx' with ⟨hx'_odd, hx'_syr, hx'_sum, hx'_w⟩
        have hcons := List.cons.inj hx'_w
        have hzx' : syrOdd x' j = z := by
          have h1 := (syr_spec_38a (syrOdd x' j)).1
          rw [← syrOdd_succ_38a, hx'_syr, hcons.1] at h1
          omega
        have hsumx' : syrValSum x' j = w'.sum := by
          rw [syrValSum_succ_38a, hcons.1] at hx'_sum; omega
        exact huniq x' ⟨hx'_odd, hzx', hsumx', hcons.2⟩

/-- Exact `3^{j + b}`-periodic fixed-clock inverse transport `(L^j_s f)(y)` on `ZMod (3 ^ (j + b))`. -/
noncomputable def syrStepOpShellMod (b j s : ℕ) (f : ZMod (3 ^ b) → ℝ)
    (y : ZMod (3 ^ (j + b))) : ℝ :=
  (3 : ℝ) ^ j * ∑ r : ZMod (3 ^ b), f r *
    jointLaw (j + b) j s
      (y - (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s *
        (r.val : ZMod (3 ^ (j + b))))

private theorem zmod_cast_mul_three_pow_eq_38a (b j s : ℕ) (x : ℕ) :
    (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s *
      (((x : ZMod (3 ^ b)).val : ℕ) : ZMod (3 ^ (j + b))) =
    (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s * (x : ZMod (3 ^ (j + b))) := by
  have hmod : (x : ZMod (3 ^ b)).val ≡ x [MOD 3 ^ b] := by
    rw [ZMod.val_natCast]; exact Nat.mod_modEq x (3 ^ b)
  have hmul : 3 ^ j * (x : ZMod (3 ^ b)).val ≡ 3 ^ j * x [MOD 3 ^ (j + b)] := by
    rw [pow_add]; exact Nat.ModEq.mul_left' (3 ^ j) hmod
  have hcast : ((3 ^ j * (x : ZMod (3 ^ b)).val : ℕ) : ZMod (3 ^ (j + b))) =
      ((3 ^ j * x : ℕ) : ZMod (3 ^ (j + b))) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmul
  push_cast at hcast
  calc (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s *
          (((x : ZMod (3 ^ b)).val : ℕ) : ZMod (3 ^ (j + b)))
      = ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s * ((3 : ZMod (3 ^ (j + b))) ^ j *
          (((x : ZMod (3 ^ b)).val : ℕ) : ZMod (3 ^ (j + b)))) := by ring
    _ = ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s * ((3 : ZMod (3 ^ (j + b))) ^ j *
          (x : ZMod (3 ^ (j + b)))) := by rw [hcast]
    _ = _ := by ring

/-- Exact finite-fiber identification: for every odd `y`,
`∑'_{x odd, U^j x = y, S_j(x) = s} (3^j / 2^s) f(x mod 3^b) = syrStepOpShellMod b j s f (y mod 3^{j+b})`. -/
theorem syrStepOpShell_hasSum (b j s : ℕ) (f : ZMod (3 ^ b) → ℝ) {y : ℕ} (hy : y % 2 = 1) :
    HasSum (fun x : ℕ => if x % 2 = 1 ∧ syrOdd x j = y ∧ syrValSum x j = s then
        ((3 : ℝ) ^ j / (2 : ℝ) ^ s) * f (x : ZMod (3 ^ b)) else 0)
      (syrStepOpShellMod b j s f (y : ZMod (3 ^ (j + b)))) := by
  set W : Finset (List ℕ) := (wordShell j s).filter (fun w => backPoint j w = (y : ZMod (3 ^ j)))
  let invX : (w : List ℕ) → w ∈ W → ℕ := fun w hw =>
    (wordShell_to_syrOdd j hy (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2).choose
  have hinv_spec : ∀ (w : List ℕ) (hw : w ∈ W),
      invX w hw % 2 = 1 ∧ syrOdd (invX w hw) j = y ∧ syrValSum (invX w hw) j = s ∧
        syrBackWord (invX w hw) j = w := fun w hw =>
    (wordShell_to_syrOdd j hy (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2).choose_spec.1
  let Xset : Finset ℕ := W.attach.image (fun p => invX p.1 p.2)
  have hXset_iff : ∀ x : ℕ, x ∈ Xset ↔ x % 2 = 1 ∧ syrOdd x j = y ∧ syrValSum x j = s := by
    intro x
    simp only [Xset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hs := hinv_spec w hw
      exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
    · rintro ⟨hxo, hxy, hxs⟩
      have hsp := syrBackWord_spec hxo j
      have hmemW : syrBackWord x j ∈ W := by
        rw [Finset.mem_filter]
        refine ⟨hxs ▸ hsp.1, ?_⟩
        have hbp := backPoint_syrBackWord_eq hxo j 0
        simp only [hxy] at hbp
        have h3j : (3 : ZMod (3 ^ j)) ^ j = 0 := by
          change ((3 : ℕ) : ZMod (3 ^ j)) ^ j = 0
          rw [← Nat.cast_pow]; exact ZMod.natCast_self (3 ^ j)
        rw [h3j, zero_mul, zero_mul, sub_zero] at hbp
        exact hbp
      refine ⟨syrBackWord x j, hmemW, ?_⟩
      have huniq := (wordShell_to_syrOdd j hy (Finset.mem_filter.mp hmemW).1
        (Finset.mem_filter.mp hmemW).2).choose_spec.2
      exact (huniq x ⟨hxo, hxy, hxs, rfl⟩).symm
  have hfin : HasSum (fun x : ℕ => if x % 2 = 1 ∧ syrOdd x j = y ∧ syrValSum x j = s then
        ((3 : ℝ) ^ j / (2 : ℝ) ^ s) * f (x : ZMod (3 ^ b)) else 0)
      (∑ x ∈ Xset, ((3 : ℝ) ^ j / (2 : ℝ) ^ s) * f (x : ZMod (3 ^ b))) := by
    have hs : Summable (fun x : ℕ => if x % 2 = 1 ∧ syrOdd x j = y ∧ syrValSum x j = s then
        ((3 : ℝ) ^ j / (2 : ℝ) ^ s) * f (x : ZMod (3 ^ b)) else 0) :=
      summable_of_ne_finset_zero (s := Xset)
        (fun x hx => by simp [(hXset_iff x).not.mp hx])
    have heq : (∑' x : ℕ, if x % 2 = 1 ∧ syrOdd x j = y ∧ syrValSum x j = s then
        ((3 : ℝ) ^ j / (2 : ℝ) ^ s) * f (x : ZMod (3 ^ b)) else 0) =
        ∑ x ∈ Xset, ((3 : ℝ) ^ j / (2 : ℝ) ^ s) * f (x : ZMod (3 ^ b)) := by
      rw [tsum_eq_sum (s := Xset) (fun x hx => by simp [(hXset_iff x).not.mp hx])]
      exact Finset.sum_congr rfl fun x hx => by simp [(hXset_iff x).mp hx]
    rw [← heq]; exact hs.hasSum
  -- Evaluate the finite sum over `Xset` via bijection with `W`
  have hsum_eq : ∑ x ∈ Xset, ((3 : ℝ) ^ j / (2 : ℝ) ^ s) * f (x : ZMod (3 ^ b)) =
      syrStepOpShellMod b j s f (y : ZMod (3 ^ (j + b))) := by
    have hinj : Set.InjOn (fun p : {w // w ∈ W} => invX p.1 p.2) (W.attach : Set {w // w ∈ W}) := by
      intro p₁ _ p₂ _ heq
      dsimp only at heq
      have h1 := (hinv_spec p₁.1 p₁.2).2.2.2
      have h2 := (hinv_spec p₂.1 p₂.2).2.2.2
      rw [heq] at h1
      exact Subtype.ext (h1.symm.trans h2)
    rw [show Xset = W.attach.image (fun p => invX p.1 p.2) from rfl,
      Finset.sum_image hinj]
    -- Partition `W.attach` by `r = (invX p : ZMod (3^b))`
    have hfib : ∑ p ∈ W.attach, ((3 : ℝ) ^ j / (2 : ℝ) ^ s) * f (invX p.1 p.2 : ZMod (3 ^ b)) =
        ∑ r : ZMod (3 ^ b), ∑ p ∈ W.attach.filter (fun p => (invX p.1 p.2 : ZMod (3 ^ b)) = r),
          ((3 : ℝ) ^ j / (2 : ℝ) ^ s) * f r := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : {w // w ∈ W} => (invX p.1 p.2 : ZMod (3 ^ b)))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hfib]
    unfold syrStepOpShellMod jointLaw
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    -- Show card of fiber equals card of `(wordShell j s).filter (fun w => backPoint (j+b) w = y - 3^j 2^{-s} r.val)`
    set target : ZMod (3 ^ (j + b)) :=
      (y : ZMod (3 ^ (j + b))) -
        (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s * (r.val : ZMod (3 ^ (j + b)))
    have hcard : (W.attach.filter (fun p => (invX p.1 p.2 : ZMod (3 ^ b)) = r)).card =
        ((wordShell j s).filter (fun w => backPoint (j + b) w = target)).card := by
      have himg : (W.attach.filter (fun p => (invX p.1 p.2 : ZMod (3 ^ b)) = r)).image Subtype.val =
          (wordShell j s).filter (fun w => backPoint (j + b) w = target) := by
        ext w
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨w', hw', hr, rfl⟩
          have hs := hinv_spec w' hw'
          refine ⟨(Finset.mem_filter.mp hw').1, ?_⟩
          have hbp := backPoint_syrBackWord_eq hs.1 j b
          rw [hs.2.1, hs.2.2.1, hs.2.2.2, ← zmod_cast_mul_three_pow_eq_38a, hr] at hbp
          exact hbp
        · rintro ⟨hw_sh, hbp_t⟩
          have hproj_t : coarseProjLe (Nat.le_add_right j b) target = (y : ZMod (3 ^ j)) := by
            dsimp only [target]
            simp only [map_sub, map_mul, map_pow, map_ofNat, map_natCast]
            have h3j : (3 : ZMod (3 ^ j)) ^ j = 0 := by
              change ((3 : ℕ) : ZMod (3 ^ j)) ^ j = 0
              rw [← Nat.cast_pow]; exact ZMod.natCast_self (3 ^ j)
            rw [h3j, zero_mul, zero_mul, sub_zero]
          have hwW : w ∈ W := Finset.mem_filter.mpr ⟨hw_sh, by
            rw [← coarseProjLe_backPoint (Nat.le_add_right j b) w, hbp_t, hproj_t]⟩
          refine ⟨w, hwW, ?_, rfl⟩
          have hs := hinv_spec w hwW
          have hbp_x := backPoint_syrBackWord_eq hs.1 j b
          rw [hs.2.1, hs.2.2.1, hs.2.2.2, ← zmod_cast_mul_three_pow_eq_38a] at hbp_x
          have heq_t : (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s *
              (((invX w hwW : ZMod (3 ^ b)).val : ℕ) : ZMod (3 ^ (j + b))) =
              (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s *
                (r.val : ZMod (3 ^ (j + b))) := by
            have hsub : (y : ZMod (3 ^ (j + b))) - _ = (y : ZMod (3 ^ (j + b))) - _ :=
              hbp_x.symm.trans hbp_t
            exact sub_right_inj.mp hsub
          -- Multiply by `2^s` to cancel `2^{-s}`
          have hmul2 := congrArg (fun z : ZMod (3 ^ (j + b)) => (2 : ZMod (3 ^ (j + b))) ^ s * z) heq_t
          have h2inv : (2 : ZMod (3 ^ (j + b))) ^ s * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s = 1 := by
            rw [← mul_pow, two_mul_inv_zmod_three_pow, one_pow]
          have h3eq : (3 : ZMod (3 ^ (j + b))) ^ j *
                (((invX w hwW : ZMod (3 ^ b)).val : ℕ) : ZMod (3 ^ (j + b))) =
              (3 : ZMod (3 ^ (j + b))) ^ j * (r.val : ZMod (3 ^ (j + b))) := by
            calc (3 : ZMod (3 ^ (j + b))) ^ j * (((invX w hwW : ZMod (3 ^ b)).val : ℕ) : ZMod (3 ^ (j + b)))
                = ((2 : ZMod (3 ^ (j + b))) ^ s * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s) *
                    ((3 : ZMod (3 ^ (j + b))) ^ j * (((invX w hwW : ZMod (3 ^ b)).val : ℕ) : ZMod (3 ^ (j + b)))) := by
                  rw [h2inv, one_mul]
              _ = (2 : ZMod (3 ^ (j + b))) ^ s * ((3 : ZMod (3 ^ (j + b))) ^ j *
                    ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s * (((invX w hwW : ZMod (3 ^ b)).val : ℕ) : ZMod (3 ^ (j + b)))) := by ring
              _ = (2 : ZMod (3 ^ (j + b))) ^ s * ((3 : ZMod (3 ^ (j + b))) ^ j *
                    ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s * (r.val : ZMod (3 ^ (j + b)))) := hmul2
              _ = ((2 : ZMod (3 ^ (j + b))) ^ s * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s) *
                    ((3 : ZMod (3 ^ (j + b))) ^ j * (r.val : ZMod (3 ^ (j + b)))) := by ring
              _ = (3 : ZMod (3 ^ (j + b))) ^ j * (r.val : ZMod (3 ^ (j + b))) := by rw [h2inv, one_mul]
          have hcast3 : ((3 ^ j * (invX w hwW : ZMod (3 ^ b)).val : ℕ) : ZMod (3 ^ (j + b))) =
              ((3 ^ j * r.val : ℕ) : ZMod (3 ^ (j + b))) := by push_cast; exact h3eq
          have hmod3 := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast3
          rw [pow_add] at hmod3
          have hmodb : (invX w hwW : ZMod (3 ^ b)).val ≡ r.val [MOD 3 ^ b] :=
            Nat.ModEq.mul_left_cancel' (by positivity : (3 ^ j : ℕ) ≠ 0) hmod3
          rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmodb
          exact ZMod.val_injective (3 ^ b) hmodb
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    rw [hcard, one_div_pow]
    ring
  rwa [hsum_eq] at hfin

/-- Exact `L¹` mixing inequality for mean-zero `3^b`-periodic tests:
`∑'_s haarMean (j + b) |L^j_s f| ≤ haarMean b |f| * jointMixError (j + b) j j`. -/
theorem syrStepOpShellMod_l1_sum_le (b j : ℕ) (f : ZMod (3 ^ b) → ℝ)
    (hmean : ∑ r : ZMod (3 ^ b), f r = 0) :
    Summable (fun s : ℕ => haarMean (j + b) (fun y => |syrStepOpShellMod b j s f y|)) ∧
    (∑' s : ℕ, haarMean (j + b) (fun y => |syrStepOpShellMod b j s f y|)) ≤
      haarMean b (fun r => |f r|) * jointMixError (j + b) j j := by
  have hterm_le : ∀ s : ℕ,
      haarMean (j + b) (fun y => |syrStepOpShellMod b j s f y|) ≤
        haarMean b (fun r => |f r|) * (2 * fineTV (j + b) j (fun z => (jointLaw (j + b) j s z : ℂ))) := by
    intro s
    rw [two_mul_fineTV_jointLaw_le (Nat.le_add_right j b) j s, Nat.add_sub_cancel_left]
    -- For every `y : ZMod (3 ^ (j + b))`, subtract `(1 / 3^b) * jointLaw j j s (y mod 3^j)` inside the mean-zero sum
    have hpt : ∀ y : ZMod (3 ^ (j + b)),
        |syrStepOpShellMod b j s f y| ≤
          (3 : ℝ) ^ j * ∑ r : ZMod (3 ^ b), |f r| *
            |jointLaw (j + b) j s
              (y - (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s * (r.val : ZMod (3 ^ (j + b)))) -
              jointLaw j j s (coarseProjLe (Nat.le_add_right j b) y) / (3 : ℝ) ^ b| := by
      intro y
      unfold syrStepOpShellMod
      have hsub_zero : ∑ r : ZMod (3 ^ b), f r *
          (jointLaw j j s (coarseProjLe (Nat.le_add_right j b) y) / (3 : ℝ) ^ b) = 0 := by
        rw [← Finset.sum_mul, hmean, zero_mul]
      have hrew : ∑ r : ZMod (3 ^ b), f r *
            jointLaw (j + b) j s
              (y - (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s * (r.val : ZMod (3 ^ (j + b)))) =
          ∑ r : ZMod (3 ^ b), f r *
            (jointLaw (j + b) j s
              (y - (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s * (r.val : ZMod (3 ^ (j + b)))) -
              jointLaw j j s (coarseProjLe (Nat.le_add_right j b) y) / (3 : ℝ) ^ b) := by
        simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, hsub_zero, sub_zero]
      rw [hrew, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ j)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc |∑ r : ZMod (3 ^ b), _|
          ≤ ∑ r : ZMod (3 ^ b), |_| := Finset.abs_sum_le_sum_abs _ _
        _ = _ := Finset.sum_congr rfl fun r _ => abs_mul _ _
    -- Sum over `y : ZMod (3^(j+b))` and reindex by translation `z = y - shift(r)`!
    unfold haarMean
    calc (3 : ℝ) ^ (-(j + b : ℤ)) * ∑ y : ZMod (3 ^ (j + b)), |syrStepOpShellMod b j s f y|
        ≤ (3 : ℝ) ^ (-(j + b : ℤ)) * ∑ y : ZMod (3 ^ (j + b)),
            (3 : ℝ) ^ j * ∑ r : ZMod (3 ^ b), |f r| *
              |jointLaw (j + b) j s
                (y - (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s * (r.val : ZMod (3 ^ (j + b)))) -
                jointLaw j j s (coarseProjLe (Nat.le_add_right j b) y) / (3 : ℝ) ^ b| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hpt y) (by positivity)
      _ = (3 : ℝ) ^ (-(b : ℤ)) * ∑ r : ZMod (3 ^ b), |f r| *
            ∑ y : ZMod (3 ^ (j + b)),
              |jointLaw (j + b) j s
                (y - (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s * (r.val : ZMod (3 ^ (j + b)))) -
                jointLaw j j s (coarseProjLe (Nat.le_add_right j b) y) / (3 : ℝ) ^ b| := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          have hpow : (3 : ℝ) ^ (-(j + b : ℤ)) * (3 : ℝ) ^ j = (3 : ℝ) ^ (-(b : ℤ)) := by
            rw [← zpow_natCast (3 : ℝ) j, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
            congr 1; omega
          rw [← mul_assoc, hpow]
          congr 1
          refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
      _ = (3 : ℝ) ^ (-(b : ℤ)) * ∑ r : ZMod (3 ^ b), |f r| *
            ∑ z : ZMod (3 ^ (j + b)),
              |jointLaw (j + b) j s z - jointLaw j j s (coarseProjLe (Nat.le_add_right j b) z) / (3 : ℝ) ^ b| := by
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          congr 1
          set shift : ZMod (3 ^ (j + b)) :=
            (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s * (r.val : ZMod (3 ^ (j + b)))
          have hproj_shift : ∀ y : ZMod (3 ^ (j + b)),
              coarseProjLe (Nat.le_add_right j b) (y - shift) = coarseProjLe (Nat.le_add_right j b) y := by
            intro y
            dsimp only [shift]
            simp only [map_sub, map_mul, map_pow, map_ofNat, map_natCast]
            have h3j : (3 : ZMod (3 ^ j)) ^ j = 0 := by
              change ((3 : ℕ) : ZMod (3 ^ j)) ^ j = 0
              rw [← Nat.cast_pow]; exact ZMod.natCast_self (3 ^ j)
            rw [h3j, zero_mul, zero_mul, sub_zero]
          refine Fintype.sum_equiv (Equiv.subRight shift) _ _ fun y => ?_
          change |jointLaw (j + b) j s (y - shift) -
              jointLaw j j s (coarseProjLe (Nat.le_add_right j b) y) / (3 : ℝ) ^ b| =
            |jointLaw (j + b) j s (y - shift) -
              jointLaw j j s (coarseProjLe (Nat.le_add_right j b) (y - shift)) / (3 : ℝ) ^ b|
          rw [hproj_shift y]
      _ = ((3 : ℝ) ^ (-(b : ℤ)) * ∑ r : ZMod (3 ^ b), |f r|) *
            ∑ z : ZMod (3 ^ (j + b)),
              |jointLaw (j + b) j s z - jointLaw j j s (coarseProjLe (Nat.le_add_right j b) z) / (3 : ℝ) ^ b| := by
          rw [← Finset.sum_mul]; ring
  have hmaj : Summable (fun s : ℕ =>
      haarMean b (fun r => |f r|) * (2 * fineTV (j + b) j (fun z => (jointLaw (j + b) j s z : ℂ)))) :=
    (jointMixError_summable (Nat.le_add_right j b)).mul_left _
  have hs := hmaj.of_nonneg_of_le
    (fun s => haarMean_nonneg (fun _ => abs_nonneg _)) hterm_le
  refine ⟨hs, ?_⟩
  calc ∑' s : ℕ, haarMean (j + b) (fun y => |syrStepOpShellMod b j s f y|)
      ≤ ∑' s : ℕ, haarMean b (fun r => |f r|) *
          (2 * fineTV (j + b) j (fun z => (jointLaw (j + b) j s z : ℂ))) :=
        hs.tsum_le_tsum hterm_le hmaj
    _ = haarMean b (fun r => |f r|) * jointMixError (j + b) j j := by
        rw [tsum_mul_left]; rfl

/-- Superpolynomial decay of `∑'_s haarMean (j + b) |L^j_s f|` for every mean-zero `3^b`-periodic `f`,
directly from Wave 32B's `joint_affine_sublinear_extra_precision`. -/
theorem syrStepOpShellMod_l1_superpoly (b B : ℕ) (f : ZMod (3 ^ b) → ℝ)
    (hmean : ∑ r : ZMod (3 ^ b), f r = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, max 1 (b ^ 2) ≤ j →
      (∑' s : ℕ, haarMean (j + b) (fun y => |syrStepOpShellMod b j s f y|)) ≤
        C / (j : ℝ) ^ B := by
  obtain ⟨C₀, hC₀, hmix⟩ := joint_affine_sublinear_extra_precision B (θ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨(haarMean b (fun r => |f r|) + 1) * C₀, by
    have : 0 ≤ haarMean b (fun r => |f r|) := haarMean_nonneg (fun _ => abs_nonneg _)
    positivity, fun j hj => ?_⟩
  have hj1 : 1 ≤ j := le_trans (le_max_left _ _) hj
  have hjb : (b : ℝ) ≤ (j : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (b : ℝ) ^ 2 ≤ (j : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hj
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast (b : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg b)] at h2
    norm_num at h2
    exact h2
  have h1 := (syrStepOpShellMod_l1_sum_le b j f hmean).2
  have h2 := hmix j j b hj1 le_rfl hjb
  have hhm_nn : 0 ≤ haarMean b (fun r => |f r|) := haarMean_nonneg (fun _ => abs_nonneg _)
  calc ∑' s : ℕ, haarMean (j + b) (fun y => |syrStepOpShellMod b j s f y|)
      ≤ haarMean b (fun r => |f r|) * jointMixError (j + b) j j := h1
    _ ≤ haarMean b (fun r => |f r|) * (C₀ / (j : ℝ) ^ B) := mul_le_mul_of_nonneg_left h2 hhm_nn
    _ ≤ (haarMean b (fun r => |f r|) + 1) * (C₀ / (j : ℝ) ^ B) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (haarMean b (fun r => |f r|) + 1) * C₀ / (j : ℝ) ^ B := by ring

/-! ### 1.2 Exact Crossing Partition `inCrossingZone b j` & Uniform Master Discrepancy Bound -/

/-- Exact crossing zone `C_{b, j} = {x odd | 3^{j + b} ≤ x ∧ U x < 3^{j + b + 1}}`. -/
def inCrossingZone (b j x : ℕ) : Prop :=
  x % 2 = 1 ∧ 3 ^ (j + b) ≤ x ∧ syr x < 3 ^ (j + b + 1)

/-- Every odd integer `z ≥ 3^b` has a UNIQUE crossing depth `j : ℕ` with `U^j z ∈ C_{b, j}`. -/
theorem existsUnique_crossing_of_ge (b : ℕ) {z : ℕ} (hz : z % 2 = 1) (hzge : 3 ^ b ≤ z) :
    ∃! j : ℕ, inCrossingZone b j (syrOdd z j) := by
  -- Once `U^k z < 3^{k + b}`, it stays `< 3^{k + m + b}` for all `m ≥ 0` because `U u ≤ 2 u < 3 u`
  have hstay : ∀ k m : ℕ, syrOdd z k < 3 ^ (k + b) → syrOdd z (k + m) < 3 ^ (k + m + b) := by
    intro k m hk
    induction m with
    | zero => simpa using hk
    | succ m ih =>
      rw [← Nat.add_assoc, syrOdd_succ_38a]
      have h1 : syr (syrOdd z (k + m)) ≤ 2 * syrOdd z (k + m) :=
        syr_le_two_mul_38a (syrOdd_odd_38a hz (k + m))
      have h2 : 3 ^ (k + m + 1 + b) = 3 * 3 ^ (k + m + b) := by
        rw [show k + m + 1 + b = (k + m + b) + 1 by omega, pow_succ']
      omega
  -- Eventually `U^M z < 3^{M + b}` because `(2/3)^M * z → 0`
  have hex_lt : ∃ M : ℕ, syrOdd z M < 3 ^ (M + b) := by
    have h23 : Tendsto (fun M : ℕ => (2 / 3 : ℝ) ^ M * (z : ℝ)) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)).mul_const (z : ℝ)
    obtain ⟨M, hM⟩ := (tendsto_order.mp h23).2 1 zero_lt_one |>.exists
    refine ⟨M, ?_⟩
    have h1 : (syrOdd z M : ℝ) ≤ (2 : ℝ) ^ M * (z : ℝ) := by exact_mod_cast syrOdd_le_two_pow_mul_38a hz M
    have h2 : (2 : ℝ) ^ M * (z : ℝ) < (3 : ℝ) ^ M := by
      rw [div_pow, div_mul_eq_mul_div, div_lt_one (by positivity)] at hM
      exact hM
    have h3 : (3 : ℝ) ^ M ≤ (3 : ℝ) ^ (M + b) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_right M b)
    exact_mod_cast lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  rcases hex_lt with ⟨M, hM⟩
  let A := (Finset.range (M + 1)).filter (fun k => 3 ^ (k + b) ≤ syrOdd z k)
  have h0A : 0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos M), by
    simpa [syrOdd_zero_38a] using hzge⟩
  set j := A.max' ⟨0, h0A⟩
  have hj_mem := Finset.mem_filter.mp (Finset.max'_mem A ⟨0, h0A⟩)
  have hj_ltM : j < M := by
    have hle : j ≤ M := by have := Finset.mem_range.mp hj_mem.1; omega
    by_cases hjeq : j = M
    · have h1 : 3 ^ (j + b) ≤ syrOdd z j := hj_mem.2
      rw [hjeq] at h1; omega
    · omega
  have hj_next : syrOdd z (j + 1) < 3 ^ (j + 1 + b) := by
    by_contra hge; push Not at hge
    have hmem1 : j + 1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
    have := Finset.le_max' A (j + 1) hmem1; omega
  have hj_zone : inCrossingZone b j (syrOdd z j) :=
    ⟨syrOdd_odd_38a hz j, hj_mem.2, by
      rw [← syrOdd_succ_38a, show j + b + 1 = j + 1 + b by omega]; exact hj_next⟩
  refine ⟨j, hj_zone, fun k hk => ?_⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : syrOdd z (k + 1) < 3 ^ (k + 1 + b) := by
      rw [syrOdd_succ_38a, show k + 1 + b = k + b + 1 by omega]; exact hk.2.2
    have h2 := hstay (k + 1) (j - (k + 1)) h1
    rw [show k + 1 + (j - (k + 1)) = j by omega] at h2
    have h3 : 3 ^ (j + b) ≤ syrOdd z j := hj_mem.2
    omega
  · have h1 := hstay (j + 1) (k - (j + 1)) hj_next
    rw [show j + 1 + (k - (j + 1)) = k by omega] at h1
    have h3 : 3 ^ (k + b) ≤ syrOdd z k := hk.2.1
    omega

/-- Exact logarithmic approximation along a crossing trajectory:
if `U^j z ∈ C_{b, j}`, then `0 ≤ (log(U^j z) + S_j(z) log 2 - j log 3) - log z ≤ (2 / 3) * (2 / 3)^j`. -/
theorem crossing_log_approx {b j z : ℕ} (hz : z % 2 = 1) (hcz : inCrossingZone b j (syrOdd z j)) :
    0 ≤ (Real.log (syrOdd z j : ℝ) + (syrValSum z j : ℝ) * Real.log 2 - (j : ℝ) * Real.log 3) -
          Real.log (z : ℝ) ∧
    (Real.log (syrOdd z j : ℝ) + (syrValSum z j : ℝ) * Real.log 2 - (j : ℝ) * Real.log 3) -
          Real.log (z : ℝ) ≤ (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ j := by
  have hprod := syr_orbit_telescoping_prod_38a hz j
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hx_pos : (0 : ℝ) < (syrOdd z j : ℝ) := by exact_mod_cast syrOdd_pos_38a hz j
  have hlog_eq :
      (Real.log (syrOdd z j : ℝ) + (syrValSum z j : ℝ) * Real.log 2 - (j : ℝ) * Real.log 3) -
        Real.log (z : ℝ) =
      ∑ i ∈ Finset.range j, Real.log (1 + 1 / (3 * (syrOdd z i : ℝ))) := by
    have h1 := congrArg Real.log hprod
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_mul (div_pos hz_pos hx_pos).ne' (Finset.prod_pos fun _ _ => by positivity).ne',
      Real.log_div hz_pos.ne' hx_pos.ne',
      Real.log_prod fun _ _ => (by positivity : (1 : ℝ) + 1 / (3 * (syrOdd z _ : ℝ)) ≠ 0)] at h1
    linarith
  rw [hlog_eq]
  constructor
  · exact Finset.sum_nonneg fun i _ => Real.log_nonneg (by
      have : (0 : ℝ) ≤ 1 / (3 * (syrOdd z i : ℝ)) := by positivity
      linarith)
  · -- Each intermediate `U^i z` satisfies `2^{j - i} * U^i z ≥ U^j z ≥ 3^{j + b} ≥ 3^j`
    have hterm_le : ∀ i ∈ Finset.range j,
        Real.log (1 + 1 / (3 * (syrOdd z i : ℝ))) ≤ (2 : ℝ) ^ (j - i) / (3 * (3 : ℝ) ^ j) := by
      intro i hi
      have hij : i < j := Finset.mem_range.mp hi
      have hgrow : syrOdd z j ≤ 2 ^ (j - i) * syrOdd z i := by
        have h1 := syrOdd_le_two_pow_mul_38a (syrOdd_odd_38a hz i) (j - i)
        rwa [← syrOdd_add_38a, Nat.add_sub_of_le hij.le] at h1
      have h3j_le : 3 ^ j ≤ 2 ^ (j - i) * syrOdd z i :=
        le_trans (le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right j b)) hcz.2.1) hgrow
      have h3j_R : (3 : ℝ) ^ j ≤ (2 : ℝ) ^ (j - i) * (syrOdd z i : ℝ) := by exact_mod_cast h3j_le
      have hlog_le : Real.log (1 + 1 / (3 * (syrOdd z i : ℝ))) ≤ 1 / (3 * (syrOdd z i : ℝ)) := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (syrOdd z i : ℝ)) by positivity)]
      have hdiv_le : 1 / (3 * (syrOdd z i : ℝ)) ≤ (2 : ℝ) ^ (j - i) / (3 * (3 : ℝ) ^ j) := by
        have hi_pos : (0 : ℝ) < (syrOdd z i : ℝ) := by exact_mod_cast syrOdd_pos_38a hz i
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact hlog_le.trans hdiv_le
    have hsum_2 : ∑ i ∈ Finset.range j, (2 : ℝ) ^ (j - i) ≤ 2 * (2 : ℝ) ^ j := by
      have hrew : ∑ i ∈ Finset.range j, (2 : ℝ) ^ (j - i) = ∑ k ∈ Finset.range j, (2 : ℝ) ^ (k + 1) := by
        refine Finset.sum_bij (fun i _ => j - 1 - i) (fun i hi => Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega))
          (fun a ha b hb h => by rw [Finset.mem_range] at ha hb; omega)
          (fun k hk => ⟨j - 1 - k, Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega), by rw [Finset.mem_range] at hk; omega⟩)
          (fun i hi => by congr 1; rw [Finset.mem_range] at hi; omega)
      rw [hrew]
      have hgp : ∀ N : ℕ, ∑ k ∈ Finset.range N, (2 : ℝ) ^ (k + 1) = 2 * ((2 : ℝ) ^ N - 1) := fun N => by
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
      rw [hgp j]; linarith
    have h3pos : (0 : ℝ) < 3 * (3 : ℝ) ^ j := by positivity
    calc ∑ i ∈ Finset.range j, Real.log (1 + 1 / (3 * (syrOdd z i : ℝ)))
        ≤ ∑ i ∈ Finset.range j, (2 : ℝ) ^ (j - i) / (3 * (3 : ℝ) ^ j) := Finset.sum_le_sum hterm_le
      _ = (∑ i ∈ Finset.range j, (2 : ℝ) ^ (j - i)) / (3 * (3 : ℝ) ^ j) := (Finset.sum_div _ _ _).symm
      _ ≤ (2 * (2 : ℝ) ^ j) / (3 * (3 : ℝ) ^ j) := div_le_div_of_nonneg_right hsum_2 h3pos.le
      _ = (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ j := by rw [div_pow]; field_simp
      _ ≤ (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ j := le_rfl
    -- Wait: `(2/3) * (2/3)^j` vs `(2/9) * (2/3)^j`! Let's check: when `b = 0`, `3^{j+b} = 3^j`, so `2 / (3 * 3^j)` gives `(2/3) * (2/3)^j`!

/-- Elementary harmonic sum bound `∑_{k = 1}^M 1 / k ≤ 1 + Real.log M` for `M ≥ 1`. -/
private theorem harmonic_sum_le_one_add_log_38a {M : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases hM0 : M = 0
    · subst hM0; simp
    · have hM1 : 1 ≤ M := by omega
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ Real.log ((M + 1 : ℕ) : ℝ) - Real.log (M : ℝ) := by
        have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
        have hM1pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hMpos hM1pos)
        rw [Real.log_div hMpos.ne' hM1pos.ne'] at hlog
        have hsub : (M : ℝ) / ((M + 1 : ℕ) : ℝ) - 1 = -(1 / ((M + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hM1pos.ne']; ring
        linarith
      linarith [ih hM1]

/-- Complete-period odd sum of a `3^p`-periodic function on `[k * 2 * 3^p, (k + 1) * 2 * 3^p)`
equals `3^p * haarMean p g`. -/
private theorem odd_block_zmod_sum_eq_38a (p k : ℕ) (g : ZMod (3 ^ p) → ℝ) :
    ∑ x ∈ (Finset.Ico (k * (2 * 3 ^ p)) ((k + 1) * (2 * 3 ^ p))).filter (fun x => x % 2 = 1),
      g (x : ZMod (3 ^ p)) = (3 : ℝ) ^ p * haarMean p g := by
  have hset : (Finset.Ico (k * (2 * 3 ^ p)) ((k + 1) * (2 * 3 ^ p))).filter (fun x => x % 2 = 1) =
      (Finset.range (3 ^ p)).image (fun j : ℕ => k * (2 * 3 ^ p) + (2 * j + 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hodd⟩
      refine ⟨(x - k * (2 * 3 ^ p)) / 2, ?_, ?_⟩
      · have : (k + 1) * (2 * 3 ^ p) = k * (2 * 3 ^ p) + 2 * 3 ^ p := by ring
        omega
      · have hpar : (k * (2 * 3 ^ p)) % 2 = 0 := by
          rw [show k * (2 * 3 ^ p) = 2 * (k * 3 ^ p) by ring]; exact Nat.mul_mod_right 2 _
        omega
    · rintro ⟨j, hj, rfl⟩
      have : (k + 1) * (2 * 3 ^ p) = k * (2 * 3 ^ p) + 2 * 3 ^ p := by ring
      have hpar : (k * (2 * 3 ^ p)) % 2 = 0 := by
        rw [show k * (2 * 3 ^ p) = 2 * (k * 3 ^ p) by ring]; exact Nat.mul_mod_right 2 _
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hinj : Set.InjOn (fun j : ℕ => k * (2 * 3 ^ p) + (2 * j + 1)) (Finset.range (3 ^ p) : Set ℕ) := by
    intro a _ b _ h; dsimp only at h; omega
  rw [hset, Finset.sum_image hinj, ← Fin.sum_univ_eq_sum_range]
  let e : Fin (3 ^ p) → ZMod (3 ^ p) := fun j => ((k * (2 * 3 ^ p) + (2 * j.1 + 1) : ℕ) : ZMod (3 ^ p))
  have he_inj : Function.Injective e := by
    intro a b hab
    have hmod : k * (2 * 3 ^ p) + (2 * a.1 + 1) ≡ k * (2 * 3 ^ p) + (2 * b.1 + 1) [MOD 3 ^ p] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp hab
    have h2 : 2 * a.1 + 1 ≡ 2 * b.1 + 1 [MOD 3 ^ p] := Nat.ModEq.add_left_cancel' _ hmod
    have h3 : 2 * a.1 ≡ 2 * b.1 [MOD 3 ^ p] := Nat.ModEq.add_right_cancel' 1 h2
    have hcop : Nat.Coprime (3 ^ p) 2 := (show Nat.Coprime 3 2 by decide).pow_left p
    have h4 : a.1 ≡ b.1 [MOD 3 ^ p] := Nat.ModEq.cancel_left_of_coprime hcop h3
    rw [Nat.ModEq, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at h4
    exact Fin.ext h4
  have he_bij : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).mpr ⟨he_inj, by simp [ZMod.card]⟩
  have hsum : ∑ j : Fin (3 ^ p), g (e j) = ∑ z : ZMod (3 ^ p), g z :=
    Fintype.sum_bijective e he_bij _ _ fun _ => rfl
  rw [hsum]
  unfold haarMean
  rw [← mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity : (3 : ℝ) ^ p ≠ 0), one_mul]

/-- Harmonic block-averaging bound for nonnegative `3^p`-periodic functions on `[3^p, M * 3^p)`. -/
theorem odd_harmonic_periodic_sum_le (p M : ℕ) (hM : 1 ≤ M) {g : ZMod (3 ^ p) → ℝ}
    (hg : ∀ z, 0 ≤ g z) :
    ∑ x ∈ (Finset.Ico (3 ^ p) (M * 3 ^ p)).filter (fun x => x % 2 = 1),
      g (x : ZMod (3 ^ p)) / (x : ℝ) ≤ (2 + Real.log (M : ℝ)) * haarMean p g := by
  have h3p_pos : (0 : ℝ) < (3 : ℝ) ^ p := by positivity
  -- Cover `Ico (3^p) (M * 3^p)` by `Ico (3^p) (2 * 3^p)` plus blocks `k ∈ Icc 1 M` of `[k*(2*3^p), (k+1)*(2*3^p))`
  set S₀ := (Finset.Ico (3 ^ p) (2 * 3 ^ p)).filter (fun x => x % 2 = 1)
  let Blk : ℕ → Finset ℕ := fun k =>
    (Finset.Ico (k * (2 * 3 ^ p)) ((k + 1) * (2 * 3 ^ p))).filter (fun x => x % 2 = 1)
  have hsub : (Finset.Ico (3 ^ p) (M * 3 ^ p)).filter (fun x => x % 2 = 1) ⊆
      S₀ ∪ (Finset.Icc 1 M).biUnion Blk := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx
    by_cases hlt : x < 2 * 3 ^ p
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hx.1.1, hlt⟩, hx.2⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x / (2 * 3 ^ p), ?_, ?_⟩)
      · have hpos : 0 < 2 * 3 ^ p := by positivity
        have hlo : 1 ≤ x / (2 * 3 ^ p) := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
        have hhi : x / (2 * 3 ^ p) ≤ M := by
          have : x < M * (2 * 3 ^ p) := by nlinarith
          have := (Nat.div_lt_iff_lt_mul hpos).mpr this
          omega
        exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
      · have hpos : 0 < 2 * 3 ^ p := by positivity
        have hdm := Nat.div_add_mod x (2 * 3 ^ p)
        have hmlt := Nat.mod_lt x hpos
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hx.2⟩
        · rw [mul_comm (2 * 3 ^ p)] at hdm; omega
        · have : (x / (2 * 3 ^ p) + 1) * (2 * 3 ^ p) = (2 * 3 ^ p) * (x / (2 * 3 ^ p)) + 2 * 3 ^ p := by ring
          omega
  have hnn : ∀ x : ℕ, 0 ≤ g (x : ZMod (3 ^ p)) / (x : ℝ) := fun x => div_nonneg (hg _) (Nat.cast_nonneg x)
  have hS₀_le : ∑ x ∈ S₀, g (x : ZMod (3 ^ p)) / (x : ℝ) ≤ haarMean p g := by
    have hsub0 : S₀ ⊆ Blk 0 := by
      intro x hx
      simp only [S₀, Blk, Finset.mem_filter, Finset.mem_Ico, zero_mul, zero_add, one_mul] at hx ⊢
      exact ⟨⟨Nat.zero_le _, hx.1.2⟩, hx.2⟩
    calc ∑ x ∈ S₀, g (x : ZMod (3 ^ p)) / (x : ℝ)
        ≤ ∑ x ∈ S₀, g (x : ZMod (3 ^ p)) / (3 : ℝ) ^ p := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hge : (3 : ℝ) ^ p ≤ (x : ℝ) := by
            exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1
          exact div_le_div_of_nonneg_left (hg _) h3p_pos hge
      _ = (∑ x ∈ S₀, g (x : ZMod (3 ^ p))) / (3 : ℝ) ^ p := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ x ∈ Blk 0, g (x : ZMod (3 ^ p))) / (3 : ℝ) ^ p :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsub0 fun _ _ _ => hg _) h3p_pos.le
      _ = haarMean p g := by
          rw [odd_block_zmod_sum_eq_38a p 0 g, mul_div_cancel_left₀ _ h3p_pos.ne']
  have hBlk_le : ∀ k ∈ Finset.Icc 1 M,
      ∑ x ∈ Blk k, g (x : ZMod (3 ^ p)) / (x : ℝ) ≤ (1 / (2 * (k : ℝ))) * haarMean p g := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    calc ∑ x ∈ Blk k, g (x : ZMod (3 ^ p)) / (x : ℝ)
        ≤ ∑ x ∈ Blk k, g (x : ZMod (3 ^ p)) / ((k : ℝ) * (2 * (3 : ℝ) ^ p)) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hge : (k : ℝ) * (2 * (3 : ℝ) ^ p) ≤ (x : ℝ) := by
            exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1
          exact div_le_div_of_nonneg_left (hg _) (by positivity) hge
      _ = (∑ x ∈ Blk k, g (x : ZMod (3 ^ p))) / ((k : ℝ) * (2 * (3 : ℝ) ^ p)) := (Finset.sum_div _ _ _).symm
      _ = ((3 : ℝ) ^ p * haarMean p g) / ((k : ℝ) * (2 * (3 : ℝ) ^ p)) := by
          rw [odd_block_zmod_sum_eq_38a p k g]
      _ = (1 / (2 * (k : ℝ))) * haarMean p g := by field_simp [h3p_pos.ne', hk_pos.ne']
  have hhm_nn : 0 ≤ haarMean p g := haarMean_nonneg hg
  have hsum_union : ∀ (A B : Finset ℕ), ∑ x ∈ A ∪ B, g (x : ZMod (3 ^ p)) / (x : ℝ) ≤
      (∑ x ∈ A, g (x : ZMod (3 ^ p)) / (x : ℝ)) + ∑ x ∈ B, g (x : ZMod (3 ^ p)) / (x : ℝ) := by
    intro A B
    have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun x : ℕ => g (x : ZMod (3 ^ p)) / (x : ℝ))
    have hnn_int : 0 ≤ ∑ x ∈ A ∩ B, g (x : ZMod (3 ^ p)) / (x : ℝ) := Finset.sum_nonneg fun x _ => hnn x
    linarith
  have hsum_biUnion : ∀ (T : Finset ℕ), ∑ x ∈ T.biUnion Blk, g (x : ZMod (3 ^ p)) / (x : ℝ) ≤
      ∑ k ∈ T, ∑ x ∈ Blk k, g (x : ZMod (3 ^ p)) / (x : ℝ) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (hsum_union (Blk a) (s.biUnion Blk)).trans (add_le_add le_rfl ih)
  calc ∑ x ∈ (Finset.Ico (3 ^ p) (M * 3 ^ p)).filter (fun x => x % 2 = 1), g (x : ZMod (3 ^ p)) / (x : ℝ)
      ≤ ∑ x ∈ S₀ ∪ (Finset.Icc 1 M).biUnion Blk, g (x : ZMod (3 ^ p)) / (x : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hnn x
    _ ≤ (∑ x ∈ S₀, g (x : ZMod (3 ^ p)) / (x : ℝ)) +
          ∑ x ∈ (Finset.Icc 1 M).biUnion Blk, g (x : ZMod (3 ^ p)) / (x : ℝ) := hsum_union _ _
    _ ≤ haarMean p g + ∑ k ∈ Finset.Icc 1 M, ∑ x ∈ Blk k, g (x : ZMod (3 ^ p)) / (x : ℝ) :=
        add_le_add hS₀_le (hsum_biUnion _)
    _ ≤ haarMean p g + ∑ k ∈ Finset.Icc 1 M, (1 / (2 * (k : ℝ))) * haarMean p g :=
        add_le_add le_rfl (Finset.sum_le_sum hBlk_le)
    _ = (1 + (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) * haarMean p g := by
        rw [← Finset.sum_mul, Finset.mul_sum]
        have hrew : ∑ k ∈ Finset.Icc 1 M, (1 / (2 * (k : ℝ))) =
            ∑ k ∈ Finset.Icc 1 M, (1 / 2 : ℝ) * ((1 : ℝ) / (k : ℝ)) :=
          Finset.sum_congr rfl fun k _ => by ring
        rw [hrew]; ring
    _ ≤ (1 + (1 / 2 : ℝ) * (1 + Real.log (M : ℝ))) * haarMean p g :=
        mul_le_mul_of_nonneg_right (by linarith [harmonic_sum_le_one_add_log_38a hM]) hhm_nn
    _ ≤ (2 + Real.log (M : ℝ)) * haarMean p g := by
        have hlog_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
        nlinarith

/-- One-step `(4 / 3)`-tilted preimage bound: `∑'_{U z = y} 3 * (2 / 3)^{a(z)} ≤ 6`. -/
private theorem syr_tilted_two_thirds_one_step_38a (y : ℕ) :
    Summable (fun z : ℕ => if z % 2 = 1 ∧ syr z = y then (3 : ℝ) * (2 / 3 : ℝ) ^ syrVal z else 0) ∧
    (∑' z : ℕ, if z % 2 = 1 ∧ syr z = y then (3 : ℝ) * (2 / 3 : ℝ) ^ syrVal z else 0) ≤ 6 := by
  have hgeom : HasSum (fun a : ℕ => (3 : ℝ) * (2 / 3 : ℝ) ^ (a + 1)) 6 := by
    have h1 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)
    have h2 := h1.mul_left ((3 : ℝ) * (2 / 3 : ℝ))
    have hrhs : (3 : ℝ) * (2 / 3 : ℝ) * (1 - 2 / 3 : ℝ)⁻¹ = 6 := by norm_num
    rw [hrhs] at h2
    refine h2.congr_fun fun a => by rw [pow_succ']; ring
  have hpart : ∀ K : ℕ,
      ∑ z ∈ Finset.range K, (if z % 2 = 1 ∧ syr z = y then (3 : ℝ) * (2 / 3 : ℝ) ^ syrVal z else 0) ≤ 6 := by
    intro K
    set S := (Finset.range K).filter (fun z => z % 2 = 1 ∧ syr z = y)
    have hrew : ∑ z ∈ Finset.range K, (if z % 2 = 1 ∧ syr z = y then (3 : ℝ) * (2 / 3 : ℝ) ^ syrVal z else 0) =
        ∑ z ∈ S, (3 : ℝ) * (2 / 3 : ℝ) ^ ((syrVal z - 1) + 1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs with hz
      · rw [Nat.sub_add_cancel (syrVal_pos_38a hz.1)]
      · rfl
    rw [hrew]
    have hinj : Set.InjOn (fun z : ℕ => syrVal z - 1) (S : Set ℕ) := by
      intro z₁ hz₁ z₂ hz₂ heq
      simp only [Finset.mem_coe, S, Finset.mem_filter] at hz₁ hz₂
      have hv1 := syrVal_pos_38a hz₁.2.1
      have hv2 := syrVal_pos_38a hz₂.2.1
      dsimp only at heq
      have hval : syrVal z₁ = syrVal z₂ := by omega
      have h1 := (syr_spec_38a z₁).1
      have h2 := (syr_spec_38a z₂).1
      rw [hz₁.2.2] at h1; rw [hz₂.2.2, ← hval] at h2
      omega
    rw [← Finset.sum_image hinj (f := fun a => (3 : ℝ) * (2 / 3 : ℝ) ^ (a + 1))]
    exact (hgeom.summable.sum_le_tsum _ fun _ _ => by positivity).trans_eq hgeom.tsum_eq
  have hnn : ∀ z : ℕ, 0 ≤ if z % 2 = 1 ∧ syr z = y then (3 : ℝ) * (2 / 3 : ℝ) ^ syrVal z else 0 :=
    fun z => by split_ifs <;> positivity
  have hs := summable_of_sum_range_le hnn hpart
  exact ⟨hs, hs.tsum_le_of_sum_range_le hpart⟩

/-- `j`-step `(4 / 3)`-tilted preimage bound: `∑'_{U^j z = x} 3^j * (2 / 3)^{S_j(z)} ≤ 6^j`. -/
private theorem syr_tilted_two_thirds_iter_38a (j : ℕ) :
    ∀ x : ℕ,
      Summable (fun z : ℕ => if z % 2 = 1 ∧ syrOdd z j = x then (3 : ℝ) ^ j * (2 / 3 : ℝ) ^ syrValSum z j else 0) ∧
      (∑' z : ℕ, if z % 2 = 1 ∧ syrOdd z j = x then (3 : ℝ) ^ j * (2 / 3 : ℝ) ^ syrValSum z j else 0) ≤
        (6 : ℝ) ^ j := by
  induction j with
  | zero =>
    intro x
    by_cases hx : x % 2 = 1
    · have hs : HasSum (fun z : ℕ =>
          if z % 2 = 1 ∧ syrOdd z 0 = x then (3 : ℝ) ^ 0 * (2 / 3 : ℝ) ^ syrValSum z 0 else 0) 1 := by
        refine (hasSum_ite_eq x (1 : ℝ)).congr_fun fun z => ?_
        by_cases hzx : z = x
        · subst hzx; simp [hx, syrOdd_zero_38a, syrValSum_zero_38a]
        · simp [syrOdd_zero_38a, hzx]
      exact ⟨hs.summable, by rw [hs.tsum_eq, pow_zero]⟩
    · have h0 : (fun z : ℕ =>
          if z % 2 = 1 ∧ syrOdd z 0 = x then (3 : ℝ) ^ 0 * (2 / 3 : ℝ) ^ syrValSum z 0 else 0) = fun _ => 0 := by
        funext z; split_ifs with h
        · exfalso; exact hx (h.2 ▸ h.1)
        · rfl
      rw [h0]; exact ⟨summable_zero, by simp⟩
  | succ j ih =>
    intro x
    have hstep := syr_tilted_two_thirds_one_step_38a x
    have hnn : ∀ z : ℕ, 0 ≤ if z % 2 = 1 ∧ syrOdd z (j + 1) = x then
        (3 : ℝ) ^ (j + 1) * (2 / 3 : ℝ) ^ syrValSum z (j + 1) else 0 :=
      fun z => by split_ifs <;> positivity
    have hpart : ∀ K : ℕ,
        ∑ z ∈ Finset.range K,
          (if z % 2 = 1 ∧ syrOdd z (j + 1) = x then (3 : ℝ) ^ (j + 1) * (2 / 3 : ℝ) ^ syrValSum z (j + 1) else 0) ≤
          (6 : ℝ) ^ (j + 1) := by
      intro K
      set M := 2 ^ j * K + 1
      have hdecomp : ∑ z ∈ Finset.range K,
            (if z % 2 = 1 ∧ syrOdd z (j + 1) = x then (3 : ℝ) ^ (j + 1) * (2 / 3 : ℝ) ^ syrValSum z (j + 1) else 0) =
          ∑ u ∈ Finset.range M, ∑ z ∈ Finset.range K,
            if z % 2 = 1 ∧ syrOdd z j = u ∧ syr u = x then
              ((3 : ℝ) * (2 / 3 : ℝ) ^ syrVal u) * ((3 : ℝ) ^ j * (2 / 3 : ℝ) ^ syrValSum z j) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z hz => ?_
        by_cases hzo : z % 2 = 1
        · have hltM : syrOdd z j < M := by
            rw [Finset.mem_range] at hz
            have h1 := syrOdd_le_two_pow_mul_38a hzo j
            have h2 : 0 < 2 ^ j := by positivity
            dsimp only [M]; nlinarith
          rw [Finset.sum_eq_single (syrOdd z j)]
          · rw [syrOdd_succ_38a, syrValSum_succ_38a, pow_succ, pow_add]
            simp only [hzo, true_and]; split_ifs <;> ring
          · intro u _ hne; simp [Ne.symm hne]
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hltM))
        · simp [hzo]
      rw [hdecomp]
      have hinner : ∀ u ∈ Finset.range M,
          ∑ z ∈ Finset.range K,
            (if z % 2 = 1 ∧ syrOdd z j = u ∧ syr u = x then
              ((3 : ℝ) * (2 / 3 : ℝ) ^ syrVal u) * ((3 : ℝ) ^ j * (2 / 3 : ℝ) ^ syrValSum z j) else 0) ≤
          (if u % 2 = 1 ∧ syr u = x then (3 : ℝ) * (2 / 3 : ℝ) ^ syrVal u else 0) * (6 : ℝ) ^ j := by
        intro u _
        by_cases hu : u % 2 = 1 ∧ syr u = x
        · have hfac : ∑ z ∈ Finset.range K,
                (if z % 2 = 1 ∧ syrOdd z j = u ∧ syr u = x then
                  ((3 : ℝ) * (2 / 3 : ℝ) ^ syrVal u) * ((3 : ℝ) ^ j * (2 / 3 : ℝ) ^ syrValSum z j) else 0) =
              ((3 : ℝ) * (2 / 3 : ℝ) ^ syrVal u) *
                ∑ z ∈ Finset.range K,
                  if z % 2 = 1 ∧ syrOdd z j = u then (3 : ℝ) ^ j * (2 / 3 : ℝ) ^ syrValSum z j else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by simp [hu.2]
          rw [hfac]; simp only [hu, and_self, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left
            (((ih u).1.sum_le_tsum (Finset.range K) fun _ _ => by split_ifs <;> positivity).trans (ih u).2)
            (by positivity)
        · simp only [hu, ↓reduceIte, zero_mul]
          have h0 : ∑ z ∈ Finset.range K,
              (if z % 2 = 1 ∧ syrOdd z j = u ∧ syr u = x then
                ((3 : ℝ) * (2 / 3 : ℝ) ^ syrVal u) * ((3 : ℝ) ^ j * (2 / 3 : ℝ) ^ syrValSum z j) else 0) = 0 :=
            Finset.sum_eq_zero fun z _ => by
              split_ifs with h
              · exfalso; exact hu ⟨h.2.1 ▸ syrOdd_odd_38a h.1 j, h.2.2⟩
              · rfl
          rw [h0]
      calc ∑ u ∈ Finset.range M, _
          ≤ ∑ u ∈ Finset.range M,
              (if u % 2 = 1 ∧ syr u = x then (3 : ℝ) * (2 / 3 : ℝ) ^ syrVal u else 0) * (6 : ℝ) ^ j :=
            Finset.sum_le_sum hinner
        _ = (∑ u ∈ Finset.range M,
              if u % 2 = 1 ∧ syr u = x then (3 : ℝ) * (2 / 3 : ℝ) ^ syrVal u else 0) * (6 : ℝ) ^ j :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 6 * (6 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_right
              ((hstep.1.sum_le_tsum (Finset.range M) fun _ _ => by split_ifs <;> positivity).trans hstep.2)
              (by positivity)
        _ = (6 : ℝ) ^ (j + 1) := by rw [pow_succ']
    have hs := summable_of_sum_range_le hnn hpart
    exact ⟨hs, hs.tsum_le_of_sum_range_le hpart⟩

/-- Pointwise shell bound `∑'_s (1 + s) * (3^j * jointLaw j j s (x)) ≤ 4 * 6^j` for every odd `x`. -/
private theorem shell_first_moment_le_six_pow_38a (j : ℕ) {x : ℕ} (hx : x % 2 = 1) :
    Summable (fun s : ℕ => (1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j)))) ∧
    (∑' s : ℕ, (1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j)))) ≤ 4 * (6 : ℝ) ^ j := by
  have h1s_le : ∀ s : ℕ, 1 + (s : ℝ) ≤ 4 * (4 / 3 : ℝ) ^ s := fun s => by
    induction s with
    | zero => norm_num
    | succ s ih =>
      have hpow : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ s := one_le_pow₀ (by norm_num)
      push_cast; rw [pow_succ]; nlinarith
  have htilt := syr_tilted_two_thirds_iter_38a j x
  -- For each `s`, `3^j * jointLaw j j s x = ∑'_{U^j z = x, S_j(z) = s} 3^j / 2^s`
  have hshell_eq : ∀ s : ℕ,
      (3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j)) =
      ∑' z : ℕ, if z % 2 = 1 ∧ syrOdd z j = x ∧ syrValSum z j = s then (3 : ℝ) ^ j / (2 : ℝ) ^ s else 0 := by
    intro s
    have h1 := syrStepOpShell_hasSum 0 j s (fun _ => (1 : ℝ)) hx
    have hsub : syrStepOpShellMod 0 j s (fun _ => (1 : ℝ)) (x : ZMod (3 ^ (j + 0))) =
        (3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j)) := by
      unfold syrStepOpShellMod
      have huniv : (Finset.univ : Finset (ZMod (3 ^ 0))) = {0} :=
        Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ 0, fun z _ => by
          have : Subsingleton (ZMod (3 ^ 0)) := by change Subsingleton (ZMod 1); infer_instance
          exact Subsingleton.elim z 0⟩
      rw [huniv, Finset.sum_singleton]
      simp
    rw [← hsub, ← h1.tsum_eq]
    refine tsum_congr fun z => by split_ifs <;> ring
  have hpart : ∀ N : ℕ,
      ∑ s ∈ Finset.range N, (1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j))) ≤
        4 * (6 : ℝ) ^ j := by
    intro N
    have hterm : ∀ s ∈ Finset.range N,
        (1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j))) ≤
        ∑' z : ℕ, if z % 2 = 1 ∧ syrOdd z j = x ∧ syrValSum z j = s then
          4 * ((3 : ℝ) ^ j * (2 / 3 : ℝ) ^ syrValSum z j) else 0 := by
      intro s _
      rw [hshell_eq s, ← tsum_mul_left]
      have hss1 : Summable (fun z : ℕ => if z % 2 = 1 ∧ syrOdd z j = x ∧ syrValSum z j = s then
          (3 : ℝ) ^ j / (2 : ℝ) ^ s else 0) := by
        have h1 := syrStepOpShell_hasSum 0 j s (fun _ => (1 : ℝ)) hx
        exact h1.summable.congr fun z => by split_ifs <;> ring
      have hss2 : Summable (fun z : ℕ => if z % 2 = 1 ∧ syrOdd z j = x ∧ syrValSum z j = s then
          4 * ((3 : ℝ) ^ j * (2 / 3 : ℝ) ^ syrValSum z j) else 0) :=
        (htilt.1.mul_left 4).of_nonneg_of_le
          (fun z => by split_ifs <;> positivity)
          (fun z => by
            by_cases h1 : z % 2 = 1 ∧ syrOdd z j = x ∧ syrValSum z j = s
            · simp [h1]
            · simp only [h1, ↓reduceIte]; split_ifs <;> positivity)
      refine (hss1.mul_left _).tsum_le_tsum (fun z => ?_) hss2
      split_ifs with h
      · rw [h.2.2]
        have hpow_eq : (4 / 3 : ℝ) ^ s * ((3 : ℝ) ^ j / (2 : ℝ) ^ s) = (3 : ℝ) ^ j * (2 / 3 : ℝ) ^ s := by
          rw [div_pow, div_pow]
          have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
          have h3 : (3 : ℝ) ^ s ≠ 0 := by positivity
          have h4 : (4 : ℝ) ^ s = (2 : ℝ) ^ s * (2 : ℝ) ^ s := by rw [← mul_pow]; norm_num
          rw [h4]; field_simp [h2, h3]
        calc (1 + (s : ℝ)) * ((3 : ℝ) ^ j / (2 : ℝ) ^ s)
            ≤ (4 * (4 / 3 : ℝ) ^ s) * ((3 : ℝ) ^ j / (2 : ℝ) ^ s) :=
              mul_le_mul_of_nonneg_right (h1s_le s) (by positivity)
          _ = 4 * ((4 / 3 : ℝ) ^ s * ((3 : ℝ) ^ j / (2 : ℝ) ^ s)) := by ring
          _ = 4 * ((3 : ℝ) ^ j * (2 / 3 : ℝ) ^ s) := by rw [hpow_eq]
      · simp
    have hsum_s : ∀ s ∈ Finset.range N,
        Summable (fun z : ℕ => if z % 2 = 1 ∧ syrOdd z j = x ∧ syrValSum z j = s then
          4 * ((3 : ℝ) ^ j * (2 / 3 : ℝ) ^ syrValSum z j) else 0) := fun s _ =>
      (htilt.1.mul_left 4).of_nonneg_of_le (fun _ => by split_ifs <;> positivity) fun z => by
        by_cases h1 : z % 2 = 1 ∧ syrOdd z j = x ∧ syrValSum z j = s
        · simp [h1]
        · simp only [h1, ↓reduceIte]; split_ifs <;> positivity
    calc ∑ s ∈ Finset.range N, (1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j)))
        ≤ ∑ s ∈ Finset.range N, ∑' z : ℕ,
            if z % 2 = 1 ∧ syrOdd z j = x ∧ syrValSum z j = s then
              4 * ((3 : ℝ) ^ j * (2 / 3 : ℝ) ^ syrValSum z j) else 0 := Finset.sum_le_sum hterm
      _ = ∑' z : ℕ, ∑ s ∈ Finset.range N,
            if z % 2 = 1 ∧ syrOdd z j = x ∧ syrValSum z j = s then
              4 * ((3 : ℝ) ^ j * (2 / 3 : ℝ) ^ syrValSum z j) else 0 := (Summable.tsum_finsetSum hsum_s).symm
      _ ≤ ∑' z : ℕ, 4 * (if z % 2 = 1 ∧ syrOdd z j = x then (3 : ℝ) ^ j * (2 / 3 : ℝ) ^ syrValSum z j else 0) := by
          refine (summable_sum hsum_s).tsum_le_tsum (fun z => ?_) (htilt.1.mul_left 4)
          by_cases hz : z % 2 = 1 ∧ syrOdd z j = x
          · simp only [hz, true_and, ↓reduceIte]
            by_cases hlt : syrValSum z j < N
            · rw [Finset.sum_eq_single (syrValSum z j)]
              · simp
              · intro s _ hne; simp [Ne.symm hne]
              · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hlt))
            · have h0 : ∑ s ∈ Finset.range N,
                  (if syrValSum z j = s then 4 * ((3 : ℝ) ^ j * (2 / 3 : ℝ) ^ syrValSum z j) else 0) = 0 :=
                Finset.sum_eq_zero fun s hs => by rw [Finset.mem_range] at hs; simp [show syrValSum z j ≠ s by omega]
              rw [h0]; positivity
          · have h0 : ∑ s ∈ Finset.range N,
                (if z % 2 = 1 ∧ syrOdd z j = x ∧ syrValSum z j = s then
                  4 * ((3 : ℝ) ^ j * (2 / 3 : ℝ) ^ syrValSum z j) else 0) = 0 :=
              Finset.sum_eq_zero fun s _ => by
                split_ifs with h
                · exact False.elim (hz ⟨h.1, h.2.1⟩)
                · rfl
            rw [h0]; simp only [hz, ↓reduceIte, mul_zero, le_rfl]
      _ = 4 * ∑' z : ℕ, if z % 2 = 1 ∧ syrOdd z j = x then (3 : ℝ) ^ j * (2 / 3 : ℝ) ^ syrValSum z j else 0 :=
          tsum_mul_left
      _ ≤ 4 * (6 : ℝ) ^ j := mul_le_mul_of_nonneg_left htilt.2 (by norm_num)
  have hnn : ∀ s : ℕ, 0 ≤ (1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j))) :=
    fun s => mul_nonneg (by positivity) (mul_nonneg (by positivity) (jointLaw_nonneg _ _ _ _))
  have hs := summable_of_sum_range_le hnn hpart
  exact ⟨hs, hs.tsum_le_of_sum_range_le hpart⟩

/-- Geometric tail identity `∑'_{a ≥ A₀} (1 + a) / 2^a = (2 * A₀ + 4) / 2^{A₀}`. -/
private theorem hasSum_tail_linear_div_two_pow_38a (A₀ : ℕ) :
    HasSum (fun k : ℕ => (1 + ((A₀ + k : ℕ) : ℝ)) / (2 : ℝ) ^ (A₀ + k))
      ((2 * (A₀ : ℝ) + 4) / (2 : ℝ) ^ A₀) := by
  have h0 : HasSum (fun k : ℕ => (1 : ℝ) / (2 : ℝ) ^ k) 2 := by
    have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hr : (1 - 1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    rw [hr] at h
    exact h.congr_fun fun k => by rw [one_div_pow]
  have h1 : HasSum (fun k : ℕ => (k : ℝ) / (2 : ℝ) ^ k) 2 := by
    have hpart : ∀ N : ℕ, 1 ≤ N → ∑ k ∈ Finset.range N, (k : ℝ) / (2 : ℝ) ^ k =
        2 - ((N : ℝ) + 1) / (2 : ℝ) ^ (N - 1) := by
      intro N hN
      induction N with
      | zero => omega
      | succ N ih =>
        by_cases hN0 : N = 0
        · subst hN0; simp; norm_num
        · rw [Finset.sum_range_succ, ih (by omega)]
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
          simp only [Nat.succ_sub_one, Nat.succ_eq_add_one, pow_succ]
          push_cast
          have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
          field_simp [h2ne]; ring
    have htail : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / (2 : ℝ) ^ (N - 1)) atTop (nhds 0) := by
      have hbound : ∀ N : ℕ, 1 ≤ N → ((N : ℝ) + 1) / (2 : ℝ) ^ (N - 1) ≤ 8 * (3 / 4 : ℝ) ^ N := by
        intro N hN
        have hlin : (N : ℝ) + 1 ≤ 4 * (3 / 2 : ℝ) ^ N := by
          clear hN
          induction N with
          | zero => norm_num
          | succ n ih =>
            have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
            push_cast; rw [pow_succ]; nlinarith
        have h2pow : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hN]
        rw [div_le_iff₀ (by positivity)]
        have h34 : (3 / 4 : ℝ) ^ N * (2 : ℝ) ^ N = (3 / 2 : ℝ) ^ N := by
          rw [← mul_pow]; norm_num
        calc (N : ℝ) + 1 ≤ 4 * (3 / 2 : ℝ) ^ N := hlin
          _ = 4 * ((3 / 4 : ℝ) ^ N * (2 : ℝ) ^ N) := by rw [h34]
          _ = 8 * (3 / 4 : ℝ) ^ N * (2 : ℝ) ^ (N - 1) := by rw [h2pow]; ring
      refine squeeze_zero' (Eventually.of_forall fun _ => by positivity)
        (eventually_ge_atTop 1 |>.mono hbound) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)).const_mul (8 : ℝ)
    have hlim : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (k : ℝ) / (2 : ℝ) ^ k) atTop (nhds 2) := by
      have hsub : Tendsto (fun N : ℕ => 2 - ((N : ℝ) + 1) / (2 : ℝ) ^ (N - 1)) atTop (nhds (2 - 0)) :=
        tendsto_const_nhds.sub htail
      rw [sub_zero] at hsub
      exact hsub.congr' (eventually_ge_atTop 1 |>.mono fun N hN => (hpart N hN).symm)
    exact (hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity) _).mpr hlim
  have hcomb := ((h0.mul_left ((1 + (A₀ : ℝ)) / (2 : ℝ) ^ A₀)).add
    (h1.mul_left (1 / (2 : ℝ) ^ A₀)))
  have hrhs : (1 + (A₀ : ℝ)) / (2 : ℝ) ^ A₀ * 2 + 1 / (2 : ℝ) ^ A₀ * 2 =
      (2 * (A₀ : ℝ) + 4) / (2 : ℝ) ^ A₀ := by ring
  rw [hrhs] at hcomb
  refine hcomb.congr_fun fun k => ?_
  rw [pow_add]; push_cast
  have h2a : (2 : ℝ) ^ A₀ ≠ 0 := by positivity
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h2a, h2k]; ring

/-- **Master Uniform Weighted Crossing-Discrepancy Bound (`master_crossing_discrepancy_bound`):**
For EVERY `b : ℕ` and EVERY mean-zero `3^b`-periodic test `f : ZMod (3 ^ b) → ℝ`, there exists
a single constant `C > 0` (depending ONLY on `b` and `f`) such that for EVERY weight function
`W : ℕ → ℕ → ℕ → ℝ` satisfying `∀ x j s, |W x j s| ≤ 1 + Real.log (x : ℝ) + (s : ℝ)`:
`∑'_j ∑'_{x ∈ C_{b, j}} ∑'_s (1 / x) * |W x j s| * |L^j_s f (x)| ≤ C`. -/
theorem master_crossing_discrepancy_bound (b : ℕ) (f : ZMod (3 ^ b) → ℝ)
    (hmean : ∑ r : ZMod (3 ^ b), f r = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℕ → ℕ → ℕ → ℝ,
      (∀ x j s : ℕ, |W x j s| ≤ 1 + Real.log (x : ℝ) + (s : ℝ)) →
      (∀ j x : ℕ, Summable (fun s : ℕ =>
        (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|)) ∧
      (∀ j : ℕ, Summable (fun x : ℕ =>
        if inCrossingZone b j x then
          ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|
        else 0)) ∧
      Summable (fun j : ℕ => ∑' x : ℕ,
        if inCrossingZone b j x then
          ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|
        else 0) ∧
      (∑' j : ℕ, ∑' x : ℕ,
        if inCrossingZone b j x then
          ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|
        else 0) ≤ C := by
  -- Set `M_f = sup |f|`
  set Mf : ℝ := (∑ r : ZMod (3 ^ b), |f r|) + 1
  have hMf_pos : 0 < Mf := by
    have : 0 ≤ ∑ r : ZMod (3 ^ b), |f r| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hf_le_Mf : ∀ r : ZMod (3 ^ b), |f r| ≤ Mf := fun r => by
    have h1 : |f r| ≤ ∑ r' : ZMod (3 ^ b), |f r'| :=
      Finset.single_le_sum (f := fun r' : ZMod (3 ^ b) => |f r'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ r)
    linarith
  -- Pointwise domination `|syrStepOpShellMod b j s f x| ≤ Mf * (3^j * jointLaw j j s x)`
  have hshell_dom : ∀ (j s x : ℕ),
      |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| ≤
        Mf * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j))) := by
    intro j s x
    unfold syrStepOpShellMod
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ j)]
    have hsum_abs : |∑ r : ZMod (3 ^ b), f r *
          jointLaw (j + b) j s ((x : ZMod (3 ^ (j + b))) -
            (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s * (r.val : ZMod (3 ^ (j + b))))| ≤
        Mf * jointLaw j j s (x : ZMod (3 ^ j)) := by
      have hle1 : |∑ r : ZMod (3 ^ b), f r *
          jointLaw (j + b) j s ((x : ZMod (3 ^ (j + b))) -
            (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s * (r.val : ZMod (3 ^ (j + b))))| ≤
          ∑ r : ZMod (3 ^ b), Mf *
          jointLaw (j + b) j s ((x : ZMod (3 ^ (j + b))) -
            (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s * (r.val : ZMod (3 ^ (j + b)))) := by
        calc |∑ r : ZMod (3 ^ b), f r *
              jointLaw (j + b) j s ((x : ZMod (3 ^ (j + b))) -
                (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s * (r.val : ZMod (3 ^ (j + b))))|
            ≤ ∑ r : ZMod (3 ^ b), |f r *
              jointLaw (j + b) j s ((x : ZMod (3 ^ (j + b))) -
                (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s * (r.val : ZMod (3 ^ (j + b))))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ r : ZMod (3 ^ b), Mf *
              jointLaw (j + b) j s ((x : ZMod (3 ^ (j + b))) -
                (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s * (r.val : ZMod (3 ^ (j + b)))) := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [abs_mul, abs_of_nonneg (jointLaw_nonneg _ _ _ _)]
              exact mul_le_mul_of_nonneg_right (hf_le_Mf r) (jointLaw_nonneg _ _ _ _)
      -- The map `r ↦ x - 3^j * 2^{-s} * r.val` injects into the fiber `{z : ZMod (3^(j+b)) | coarseProjLe z = x}`!
      let φ : ZMod (3 ^ b) → ZMod (3 ^ (j + b)) := fun r =>
        (x : ZMod (3 ^ (j + b))) -
          (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s * (r.val : ZMod (3 ^ (j + b)))
      have hφ_inj : Function.Injective φ := by
        intro r₁ r₂ heq
        have hsub : (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s * (r₁.val : ZMod (3 ^ (j + b))) =
            (3 : ZMod (3 ^ (j + b))) ^ j * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s * (r₂.val : ZMod (3 ^ (j + b))) :=
          sub_right_inj.mp heq
        have hmul2 := congrArg (fun z : ZMod (3 ^ (j + b)) => (2 : ZMod (3 ^ (j + b))) ^ s * z) hsub
        have h2inv : (2 : ZMod (3 ^ (j + b))) ^ s * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s = 1 := by
          rw [← mul_pow, two_mul_inv_zmod_three_pow, one_pow]
        have h3eq : (3 : ZMod (3 ^ (j + b))) ^ j * (r₁.val : ZMod (3 ^ (j + b))) =
            (3 : ZMod (3 ^ (j + b))) ^ j * (r₂.val : ZMod (3 ^ (j + b))) := by
          calc (3 : ZMod (3 ^ (j + b))) ^ j * (r₁.val : ZMod (3 ^ (j + b)))
              = ((2 : ZMod (3 ^ (j + b))) ^ s * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s) *
                  ((3 : ZMod (3 ^ (j + b))) ^ j * (r₁.val : ZMod (3 ^ (j + b)))) := by rw [h2inv, one_mul]
            _ = (2 : ZMod (3 ^ (j + b))) ^ s * ((3 : ZMod (3 ^ (j + b))) ^ j *
                  ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s * (r₁.val : ZMod (3 ^ (j + b)))) := by ring
            _ = (2 : ZMod (3 ^ (j + b))) ^ s * ((3 : ZMod (3 ^ (j + b))) ^ j *
                  ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s * (r₂.val : ZMod (3 ^ (j + b)))) := hmul2
            _ = ((2 : ZMod (3 ^ (j + b))) ^ s * ((2 : ZMod (3 ^ (j + b)))⁻¹) ^ s) *
                  ((3 : ZMod (3 ^ (j + b))) ^ j * (r₂.val : ZMod (3 ^ (j + b)))) := by ring
            _ = (3 : ZMod (3 ^ (j + b))) ^ j * (r₂.val : ZMod (3 ^ (j + b))) := by rw [h2inv, one_mul]
        have hcast : ((3 ^ j * r₁.val : ℕ) : ZMod (3 ^ (j + b))) =
            ((3 ^ j * r₂.val : ℕ) : ZMod (3 ^ (j + b))) := by push_cast; exact h3eq
        have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
        rw [pow_add] at hmod
        have hmodb := Nat.ModEq.mul_left_cancel' (by positivity : (3 ^ j : ℕ) ≠ 0) hmod
        rw [Nat.ModEq, Nat.mod_eq_of_lt r₁.val_lt, Nat.mod_eq_of_lt r₂.val_lt] at hmodb
        exact ZMod.val_injective (3 ^ b) hmodb
      have hφ_sub : (Finset.univ : Finset (ZMod (3 ^ b))).image φ ⊆
          Finset.univ.filter (fun z : ZMod (3 ^ (j + b)) => coarseProjLe (Nat.le_add_right j b) z = (x : ZMod (3 ^ j))) := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨r, _, rfl⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [φ]; simp only [map_sub, map_mul, map_pow, map_ofNat, map_natCast]
        have h3j : (3 : ZMod (3 ^ j)) ^ j = 0 := by
          change ((3 : ℕ) : ZMod (3 ^ j)) ^ j = 0
          rw [← Nat.cast_pow]; exact ZMod.natCast_self (3 ^ j)
        rw [h3j, zero_mul, zero_mul, sub_zero]
      have hfib_sum : ∑ z ∈ Finset.univ.filter (fun z : ZMod (3 ^ (j + b)) =>
            coarseProjLe (Nat.le_add_right j b) z = (x : ZMod (3 ^ j))),
            jointLaw (j + b) j s z = jointLaw j j s (x : ZMod (3 ^ j)) := by
        have hcp := jointLaw_coarseProjLe (Nat.le_add_right j b) j s (x : ZMod (3 ^ j))
        unfold pushMass at hcp
        rw [← Finset.sum_filter] at hcp
        have hre := congrArg Complex.re hcp
        simpa [Complex.re_sum] using hre
      calc |∑ r : ZMod (3 ^ b), _|
          ≤ ∑ r : ZMod (3 ^ b), Mf * jointLaw (j + b) j s (φ r) := hle1
        _ = Mf * ∑ r : ZMod (3 ^ b), jointLaw (j + b) j s (φ r) := (Finset.mul_sum _ _ _).symm
        _ = Mf * ∑ z ∈ (Finset.univ : Finset (ZMod (3 ^ b))).image φ, jointLaw (j + b) j s z := by
            rw [Finset.sum_image (fun r₁ _ r₂ _ h => hφ_inj h)]
        _ ≤ Mf * ∑ z ∈ Finset.univ.filter (fun z : ZMod (3 ^ (j + b)) =>
              coarseProjLe (Nat.le_add_right j b) z = (x : ZMod (3 ^ j))), jointLaw (j + b) j s z :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hφ_sub fun _ _ _ => jointLaw_nonneg _ _ _ _) hMf_pos.le
        _ = Mf * jointLaw j j s (x : ZMod (3 ^ j)) := by rw [hfib_sum]
    calc (3 : ℝ) ^ j * |∑ r : ZMod (3 ^ b), _|
        ≤ (3 : ℝ) ^ j * (Mf * jointLaw j j s (x : ZMod (3 ^ j))) :=
          mul_le_mul_of_nonneg_left hsum_abs (by positivity)
      _ = Mf * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j))) := by ring
  -- Obtain superpolynomial `L¹` mixing bound with `B = 4`
  obtain ⟨C₄, hC₄_pos, hmix4⟩ := syrStepOpShellMod_l1_superpoly b 4 f hmean
  set J₀ : ℕ := max 1 (b ^ 2)
  -- Construct an explicit summable majorant `maj j` independent of `W`!
  -- Part 1 (`j < J₀`): trivial finite prefix `maj_head j`
  -- Part 2 (`j ≥ J₀`, Range 1A `s < 4*j`, Range 1B `s ≥ 4*j`, Range 2 overshoot `x ≥ 3^(3j+b)`):
  let maj : ℕ → ℝ := fun j =>
    (if j < J₀ then
      (2 + (2 * (j : ℝ)) * Real.log 3) * (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf * (4 * (6 : ℝ) ^ j)
    else
      (2 + (2 * (j : ℝ)) * Real.log 3) * (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3 + 4 * (j : ℝ)) * (C₄ / (j : ℝ) ^ 4) +
      (2 + (2 * (j : ℝ)) * Real.log 3) * (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf *
        (3 * (4 * (j : ℝ) + 1) * (16 / 27 : ℝ) ^ j)) +
    Mf * (4 * (6 : ℝ) ^ j) * 4 * (1 + (j + b + 1 : ℕ) * Real.log 3) *
      (1 + (j + b + 1 : ℕ) * Real.log 3) * ((8 * (j : ℝ) + 6) / (9 : ℝ) ^ j)
  -- Prove `Summable maj`
  have hmaj_sum : Summable maj := by
    have hfin_part : Summable (fun j : ℕ => if j < J₀ then
        (2 + (2 * (j : ℝ)) * Real.log 3) * (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf * (4 * (6 : ℝ) ^ j)
        else 0) :=
      summable_of_ne_finset_zero (s := Finset.range J₀) (fun j hj => by
        rw [Finset.mem_range] at hj; simp [hj])
    have hpoly_part : Summable (fun j : ℕ => if j < J₀ then 0 else
        (2 + (2 * (j : ℝ)) * Real.log 3) * (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3 + 4 * (j : ℝ)) *
          (C₄ / (j : ℝ) ^ 4)) := by
      have hp2 : Summable (fun j : ℕ => ((100 * ((b : ℝ) + 1) * C₄) * (1 / (j : ℝ) ^ 2))) :=
        (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left _
      refine hp2.of_nonneg_of_le (fun j => by
        split_ifs
        · exact le_rfl
        · have : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
          positivity) fun j => ?_
      split_ifs with hj
      · positivity
      · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by dsimp only [J₀] at hj; omega)
        have hlog3_le : Real.log (3 : ℝ) ≤ 2 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
        have hlog3_nn : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
        have hf1 : 2 + 2 * (j : ℝ) * Real.log 3 ≤ 6 * (j : ℝ) := by nlinarith
        have hf2 : 1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3 + 4 * (j : ℝ) ≤ 15 * ((b : ℝ) + 1) * (j : ℝ) := by
          nlinarith
        have hj4_pos : (0 : ℝ) < (j : ℝ) ^ 4 := by positivity
        have hj2_pos : (0 : ℝ) < (j : ℝ) ^ 2 := by positivity
        calc (2 + 2 * (j : ℝ) * Real.log 3) * (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3 + 4 * (j : ℝ)) *
              (C₄ / (j : ℝ) ^ 4)
            ≤ (6 * (j : ℝ)) * (15 * ((b : ℝ) + 1) * (j : ℝ)) * (C₄ / (j : ℝ) ^ 4) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul hf1 hf2 (by positivity) (by positivity)) (by positivity)
          _ = 90 * ((b : ℝ) + 1) * C₄ * (1 / (j : ℝ) ^ 2) := by field_simp [hj1, hj2_pos.ne', hj4_pos.ne']; ring
          _ ≤ 100 * ((b : ℝ) + 1) * C₄ * (1 / (j : ℝ) ^ 2) := by
              have : 0 ≤ ((b : ℝ) + 1) * C₄ * (1 / (j : ℝ) ^ 2) := by positivity
              linarith
    have hexp_bound : ∀ (r : ℝ), 0 ≤ r → r < 1 → ∀ K : ℕ,
        Summable (fun j : ℕ => ((j : ℝ) + 1) ^ K * r ^ j) := by
      intro r hr0 hr1 K
      -- Choose `q = (r + 1) / 2 ∈ (r, 1)`; `((j+1)^K) * (r/q)^j` is bounded!
      by_cases hr_zero : r = 0
      · subst hr_zero
        refine summable_of_ne_finset_zero (s := {0}) fun j hj => ?_
        have hjne : j ≠ 0 := by simpa using hj
        simp [zero_pow hjne]
      · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
        set q : ℝ := (r + 1) / 2
        have hq_pos : 0 < q := by dsimp only [q]; linarith
        have hq_lt1 : q < 1 := by dsimp only [q]; linarith
        have hrq_lt1 : r / q < 1 := (div_lt_one hq_pos).mpr (by dsimp only [q]; linarith)
        -- `((j+1)^K) * (r/q)^j → 0` hence bounded by some `Bnd`!
        have hlim : Tendsto (fun j : ℕ => ((j : ℝ) + 1) ^ K * (r / q) ^ j) atTop (nhds 0) := by
          have h1 : Tendsto (fun j : ℕ => (j : ℝ) ^ K * (r / q) ^ j) atTop (nhds 0) := by
            have := tendsto_pow_const_mul_const_pow_of_lt_one K (by positivity : (0 : ℝ) ≤ r / q) hrq_lt1
            simpa using this
          have h2 : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ K * (r / q) ^ (j + 1)) atTop (nhds 0) :=
            h1.comp (tendsto_add_atTop_nat 1)
          have h3 := h2.div_const (r / q)
          rw [zero_div] at h3
          refine h3.congr fun j => ?_
          push_cast; rw [pow_succ]; field_simp [div_ne_zero hr_pos.ne' hq_pos.ne']
        obtain ⟨N₀, hN₀⟩ := (tendsto_order.mp hlim).2 1 zero_lt_one |>.exists_forall_of_atTop
        set Bnd : ℝ := 1 + ∑ j ∈ Finset.range N₀, ((j : ℝ) + 1) ^ K * (r / q) ^ j
        have hbd : ∀ j : ℕ, ((j : ℝ) + 1) ^ K * (r / q) ^ j ≤ Bnd := fun j => by
          by_cases hlt : j < N₀
          · have h1 : ((j : ℝ) + 1) ^ K * (r / q) ^ j ≤ ∑ i ∈ Finset.range N₀, ((i : ℝ) + 1) ^ K * (r / q) ^ i :=
              Finset.single_le_sum (f := fun i : ℕ => ((i : ℝ) + 1) ^ K * (r / q) ^ i)
                (fun _ _ => by positivity) (Finset.mem_range.mpr hlt)
            linarith
          · have h1 := (hN₀ j (by omega)).le
            have h2 : 0 ≤ ∑ i ∈ Finset.range N₀, ((i : ℝ) + 1) ^ K * (r / q) ^ i :=
              Finset.sum_nonneg fun _ _ => by positivity
            linarith
        refine ((summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left Bnd).of_nonneg_of_le
          (fun _ => by positivity) fun j => ?_
        calc ((j : ℝ) + 1) ^ K * r ^ j
            = (((j : ℝ) + 1) ^ K * (r / q) ^ j) * q ^ j := by rw [div_pow]; field_simp [hq_pos.ne']
          _ ≤ Bnd * q ^ j := mul_le_mul_of_nonneg_right (hbd j) (by positivity)
    have h1627_part : Summable (fun j : ℕ => if j < J₀ then 0 else
        (2 + (2 * (j : ℝ)) * Real.log 3) * (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf *
          (3 * (4 * (j : ℝ) + 1) * (16 / 27 : ℝ) ^ j)) := by
      have hdom := (hexp_bound (16 / 27) (by norm_num) (by norm_num) 3).mul_left (1000 * ((b : ℝ) + 1) * Mf)
      refine hdom.of_nonneg_of_le (fun j => by
        split_ifs
        · exact le_rfl
        · have : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num); positivity) fun j => ?_
      split_ifs
      · positivity
      · have hlog3_le : Real.log (3 : ℝ) ≤ 2 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
        have hlog3_nn : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
        have ha : 2 + 2 * (j : ℝ) * Real.log 3 ≤ 4 * ((j : ℝ) + 1) := by nlinarith
        have hb : 1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3 ≤ 6 * ((b : ℝ) + 1) * ((j : ℝ) + 1) := by nlinarith
        have hc : 3 * (4 * (j : ℝ) + 1) ≤ 12 * ((j : ℝ) + 1) := by linarith
        have hprod : (2 + 2 * (j : ℝ) * Real.log 3) * (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) *
            Mf * (3 * (4 * (j : ℝ) + 1)) ≤ 1000 * ((b : ℝ) + 1) * Mf * ((j : ℝ) + 1) ^ 3 := by
          have h1 : (2 + 2 * (j : ℝ) * Real.log 3) * (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) ≤
              (4 * ((j : ℝ) + 1)) * (6 * ((b : ℝ) + 1) * ((j : ℝ) + 1)) :=
            mul_le_mul ha hb (by positivity) (by positivity)
          have h2 : (4 * ((j : ℝ) + 1)) * (6 * ((b : ℝ) + 1) * ((j : ℝ) + 1)) * Mf * (12 * ((j : ℝ) + 1)) =
              288 * ((b : ℝ) + 1) * Mf * ((j : ℝ) + 1) ^ 3 := by ring
          have h3 : (2 + 2 * (j : ℝ) * Real.log 3) * (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf *
              (3 * (4 * (j : ℝ) + 1)) ≤
              (4 * ((j : ℝ) + 1)) * (6 * ((b : ℝ) + 1) * ((j : ℝ) + 1)) * Mf * (12 * ((j : ℝ) + 1)) := by
            have h1m := mul_le_mul_of_nonneg_right h1 hMf_pos.le
            exact mul_le_mul h1m hc (by positivity) (by positivity)
          have hnn3 : 0 ≤ ((b : ℝ) + 1) * Mf * ((j : ℝ) + 1) ^ 3 := by positivity
          linarith
        have hrew : (2 + 2 * (j : ℝ) * Real.log 3) * (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf *
            (3 * (4 * (j : ℝ) + 1) * (16 / 27 : ℝ) ^ j) =
            ((2 + 2 * (j : ℝ) * Real.log 3) * (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf *
              (3 * (4 * (j : ℝ) + 1))) * (16 / 27 : ℝ) ^ j := by ring
        rw [hrew]
        calc _ ≤ (1000 * ((b : ℝ) + 1) * Mf * ((j : ℝ) + 1) ^ 3) * (16 / 27 : ℝ) ^ j :=
              mul_le_mul_of_nonneg_right hprod (by positivity)
          _ = 1000 * ((b : ℝ) + 1) * Mf * (((j : ℝ) + 1) ^ 3 * (16 / 27 : ℝ) ^ j) := by ring
    have hover_part : Summable (fun j : ℕ =>
        Mf * (4 * (6 : ℝ) ^ j) * 4 * (1 + (j + b + 1 : ℕ) * Real.log 3) *
          (1 + (j + b + 1 : ℕ) * Real.log 3) * ((8 * (j : ℝ) + 6) / (9 : ℝ) ^ j)) := by
      have hdom := (hexp_bound (2 / 3) (by norm_num) (by norm_num) 3).mul_left (5000 * ((b : ℝ) + 2) ^ 2 * Mf)
      refine hdom.of_nonneg_of_le (fun j => by
        have : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num); positivity) fun j => ?_
      have hlog3_le : Real.log (3 : ℝ) ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hlog3_nn : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
      have ha : 1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3 ≤ 3 * ((b : ℝ) + 2) * ((j : ℝ) + 1) := by
        push_cast; nlinarith
      have hb : 8 * (j : ℝ) + 6 ≤ 8 * ((j : ℝ) + 1) := by linarith
      have hpow : (6 : ℝ) ^ j / (9 : ℝ) ^ j = (2 / 3 : ℝ) ^ j := by rw [← div_pow]; norm_num
      have hrew : Mf * (4 * (6 : ℝ) ^ j) * 4 * (1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3) *
            (1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3) * ((8 * (j : ℝ) + 6) / (9 : ℝ) ^ j) =
          (16 * Mf * (1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3) *
            (1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3) * (8 * (j : ℝ) + 6)) * (2 / 3 : ℝ) ^ j := by
        rw [← hpow]; ring
      rw [hrew]
      have h1 : (1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3) * (1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3) ≤
          (3 * ((b : ℝ) + 2) * ((j : ℝ) + 1)) * (3 * ((b : ℝ) + 2) * ((j : ℝ) + 1)) :=
        mul_le_mul ha ha (by positivity) (by positivity)
      have h2 : 16 * Mf * ((1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3) * (1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3)) *
          (8 * (j : ℝ) + 6) ≤
          16 * Mf * ((3 * ((b : ℝ) + 2) * ((j : ℝ) + 1)) * (3 * ((b : ℝ) + 2) * ((j : ℝ) + 1))) *
            (8 * ((j : ℝ) + 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hb (by positivity) (by positivity)
      have h3 : 16 * Mf * ((3 * ((b : ℝ) + 2) * ((j : ℝ) + 1)) * (3 * ((b : ℝ) + 2) * ((j : ℝ) + 1))) *
          (8 * ((j : ℝ) + 1)) = 1152 * ((b : ℝ) + 2) ^ 2 * Mf * ((j : ℝ) + 1) ^ 3 := by ring
      have hnn3 : 0 ≤ ((b : ℝ) + 2) ^ 2 * Mf * ((j : ℝ) + 1) ^ 3 := by positivity
      calc (16 * Mf * (1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3) *
              (1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3) * (8 * (j : ℝ) + 6)) * (2 / 3 : ℝ) ^ j
          ≤ (5000 * ((b : ℝ) + 2) ^ 2 * Mf * ((j : ℝ) + 1) ^ 3) * (2 / 3 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 5000 * ((b : ℝ) + 2) ^ 2 * Mf * (((j : ℝ) + 1) ^ 3 * (2 / 3 : ℝ) ^ j) := by ring
    have hcomb := ((hfin_part.add hpoly_part).add h1627_part).add hover_part
    refine hcomb.congr fun j => ?_
    dsimp only [maj]
    split_ifs <;> ring
  refine ⟨(∑' j : ℕ, maj j) + 1, by
    have : 0 ≤ ∑' j : ℕ, maj j := tsum_nonneg fun j => by
      dsimp only [maj]
      have : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
      split_ifs <;> positivity
    linarith, fun W hW => ?_⟩
  -- For EVERY `(j, x)`, inner `s`-series is summable (dominated by `shell_first_moment_le_six_pow_38a`)
  have hinner_s : ∀ j x : ℕ,
      Summable (fun s : ℕ => (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|) := by
    intro j x
    by_cases hxo : x % 2 = 1
    · have hsh := (shell_first_moment_le_six_pow_38a j hxo).1
      have hlogx_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
      refine (hsh.mul_left ((1 / (x : ℝ)) * (1 + Real.log (x : ℝ)) * Mf)).of_nonneg_of_le
        (fun _ => by positivity) fun s => ?_
      have hWs : |W x j s| ≤ (1 + Real.log (x : ℝ)) * (1 + (s : ℝ)) := by
        have := hW x j s; nlinarith
      calc (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|
          ≤ (1 / (x : ℝ)) * ((1 + Real.log (x : ℝ)) * (1 + (s : ℝ))) *
              (Mf * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hWs (by positivity)) (hshell_dom j s x) (abs_nonneg _) (by positivity)
        _ = ((1 / (x : ℝ)) * (1 + Real.log (x : ℝ)) * Mf) *
              ((1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j)))) := by ring
    · -- Even `x`: use `1 + log x + s ≤ (1 + |log x|) * (1 + s)` and `jointLaw j j s x ≤ shellProb j s`!
      have hmgf := (shellProb_hasSum_mgf j (z := 3 / 2) (by norm_num) (by norm_num)).summable
      have h1s_le : ∀ s : ℕ, 1 + (s : ℝ) ≤ 4 * (3 / 2 : ℝ) ^ s := fun s => by
        induction s with
        | zero => norm_num
        | succ s ih =>
          have : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
          push_cast; rw [pow_succ]; nlinarith
      refine (hmgf.mul_left ((1 / (x : ℝ)) * (1 + |Real.log (x : ℝ)|) * Mf * (3 : ℝ) ^ j * 4)).of_nonneg_of_le
        (fun _ => by positivity) fun s => ?_
      have hjl : jointLaw j j s (x : ZMod (3 ^ j)) ≤ shellProb j s := by
        rw [← jointLaw_sum j j s]
        exact Finset.single_le_sum (fun _ _ => jointLaw_nonneg _ _ _ _) (Finset.mem_univ _)
      have hWs : |W x j s| ≤ (1 + |Real.log (x : ℝ)|) * (1 + (s : ℝ)) := by
        have h1 := hW x j s
        have h2 := le_abs_self (Real.log (x : ℝ))
        have h3 := abs_nonneg (Real.log (x : ℝ))
        have h4 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
        nlinarith
      calc (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|
          ≤ (1 / (x : ℝ)) * ((1 + |Real.log (x : ℝ)|) * (4 * (3 / 2 : ℝ) ^ s)) *
              (Mf * ((3 : ℝ) ^ j * shellProb j s)) := by
            have h1 : |W x j s| ≤ (1 + |Real.log (x : ℝ)|) * (4 * (3 / 2 : ℝ) ^ s) :=
              hWs.trans (mul_le_mul_of_nonneg_left (h1s_le s) (by positivity))
            have h2 := (hshell_dom j s x).trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hjl (by positivity)) hMf_pos.le)
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (abs_nonneg _) (by positivity)
        _ = ((1 / (x : ℝ)) * (1 + |Real.log (x : ℝ)|) * Mf * (3 : ℝ) ^ j * 4) *
              (shellProb j s * (3 / 2 : ℝ) ^ s) := by ring
  -- Bound each `j`: split `inCrossingZone b j x` into Range 1 (`x < 3^(3j+b)`) and Range 2 (`x ≥ 3^(3j+b)`)!
  have hlevel_bound : ∀ j : ℕ,
      Summable (fun x : ℕ => if inCrossingZone b j x then
        ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0) ∧
      (∑' x : ℕ, if inCrossingZone b j x then
        ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0) ≤ maj j := by
    intro j
    -- Range 1: finite set `R1 = (Ico (3^(j+b)) (3^(3*j+b))).filter (fun x => x % 2 = 1)`
    set R1 : Finset ℕ := (Finset.Ico (3 ^ (j + b)) (3 ^ (3 * j + b))).filter (fun x => x % 2 = 1)
    have hR1_le : ∑ x ∈ R1, ∑' s : ℕ,
        (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| ≤
        if j < J₀ then
          (2 + (2 * (j : ℝ)) * Real.log 3) * (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf * (4 * (6 : ℝ) ^ j)
        else
          (2 + (2 * (j : ℝ)) * Real.log 3) * (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3 + 4 * (j : ℝ)) * (C₄ / (j : ℝ) ^ 4) +
          (2 + (2 * (j : ℝ)) * Real.log 3) * (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf *
            (3 * (4 * (j : ℝ) + 1) * (16 / 27 : ℝ) ^ j) := by
      have hlogx_R1 : ∀ x ∈ R1, 0 ≤ Real.log (x : ℝ) ∧ Real.log (x : ℝ) ≤ (3 * (j : ℝ) + (b : ℝ)) * Real.log 3 := by
        intro x hx
        have hmem := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
        have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by have := (Finset.mem_filter.mp hx).2; omega)
        have hle : (x : ℝ) ≤ (3 : ℝ) ^ (3 * j + b) := by exact_mod_cast hmem.2.le
        refine ⟨Real.log_nonneg hx1, ?_⟩
        calc Real.log (x : ℝ) ≤ Real.log ((3 : ℝ) ^ (3 * j + b)) := Real.log_le_log (by linarith) hle
          _ = ((3 * j + b : ℕ) : ℝ) * Real.log 3 := Real.log_pow 3 _
          _ = (3 * (j : ℝ) + (b : ℝ)) * Real.log 3 := by push_cast; ring
      have hR1_rew : R1 = (Finset.Ico (3 ^ (j + b)) (3 ^ (2 * j) * 3 ^ (j + b))).filter (fun x => x % 2 = 1) := by
        dsimp only [R1]; congr 2; rw [← pow_add]; congr 1; omega
      have hlog32j : Real.log ((3 ^ (2 * j) : ℕ) : ℝ) = (2 * (j : ℝ)) * Real.log 3 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; push_cast; ring
      split_ifs with hj_small
      · -- `j < J₀`: use `shell_first_moment_le_six_pow_38a` directly
        have hpt : ∀ x ∈ R1, (∑' s : ℕ,
            (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|) ≤
            ((1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf * (4 * (6 : ℝ) ^ j)) / (x : ℝ) := by
          intro x hx
          have hxo : x % 2 = 1 := (Finset.mem_filter.mp hx).2
          have hlx := hlogx_R1 x hx
          have hsh := shell_first_moment_le_six_pow_38a j hxo
          have hdom_s : ∀ s : ℕ,
              (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| ≤
              ((1 / (x : ℝ)) * (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf) *
                ((1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j)))) := by
            intro s
            have hWs : |W x j s| ≤ (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * (1 + (s : ℝ)) := by
              have := hW x j s; nlinarith
            calc (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|
                ≤ (1 / (x : ℝ)) * ((1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * (1 + (s : ℝ))) *
                    (Mf * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j)))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hWs (by positivity)) (hshell_dom j s x) (abs_nonneg _) (by positivity)
              _ = _ := by ring
          calc ∑' s : ℕ, _
              ≤ ∑' s : ℕ, ((1 / (x : ℝ)) * (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf) *
                  ((1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j)))) :=
                (hinner_s j x).tsum_le_tsum hdom_s (hsh.1.mul_left _)
            _ = ((1 / (x : ℝ)) * (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf) *
                  ∑' s : ℕ, (1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j))) := tsum_mul_left
            _ ≤ ((1 / (x : ℝ)) * (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf) * (4 * (6 : ℝ) ^ j) :=
                mul_le_mul_of_nonneg_left hsh.2 (by positivity)
            _ = _ := by ring
        have hharm := odd_harmonic_periodic_sum_le (j + b) (3 ^ (2 * j)) (Nat.one_le_pow _ 3 (by decide))
          (g := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
        rw [haarMean_const, hlog32j] at hharm
        calc ∑ x ∈ R1, _
            ≤ ∑ x ∈ R1, ((1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf * (4 * (6 : ℝ) ^ j)) * ((1 : ℝ) / (x : ℝ)) := by
              refine Finset.sum_le_sum fun x hx => ?_
              rw [mul_one_div]; exact hpt x hx
          _ = ((1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf * (4 * (6 : ℝ) ^ j)) *
                ∑ x ∈ R1, (1 : ℝ) / (x : ℝ) := (Finset.mul_sum _ _ _).symm
          _ ≤ ((1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf * (4 * (6 : ℝ) ^ j)) *
                (2 + 2 * (j : ℝ) * Real.log 3) := by
              rw [hR1_rew]
              have : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
              exact mul_le_mul_of_nonneg_left (by simpa using hharm) (by positivity)
          _ = _ := by ring
      · -- `j ≥ J₀`: split `s < 4*j` (mixing!) and `s ≥ 4*j` (MGF tail!)
        have hj_ge : J₀ ≤ j := Nat.le_of_not_lt hj_small
        -- Split `∑'_s` into `s < 4*j` + `s ≥ 4*j`
        have hsplit_x : ∀ x ∈ R1,
            (∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|) ≤
            (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3 + 4 * (j : ℝ)) *
              (∑ s ∈ Finset.range (4 * j), |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|) / (x : ℝ) +
            (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf *
              (∑' s : ℕ, if 4 * j ≤ s then (1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j))) else 0) / (x : ℝ) := by
          intro x hx
          have hxo : x % 2 = 1 := (Finset.mem_filter.mp hx).2
          have hlx := hlogx_R1 x hx
          have hsh := (shell_first_moment_le_six_pow_38a j hxo).1
          have hhead_s : Summable (fun s : ℕ => if s < 4 * j then
              (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3 + 4 * (j : ℝ)) *
                |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| / (x : ℝ) else 0) :=
            summable_of_ne_finset_zero (s := Finset.range (4 * j)) fun s hs => by
              rw [Finset.mem_range] at hs; simp [hs]
          have htail_s : Summable (fun s : ℕ => if 4 * j ≤ s then
              (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf *
                ((1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j)))) / (x : ℝ) else 0) := by
            refine ((hsh.mul_left ((1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf)).div_const (x : ℝ)).of_nonneg_of_le
              (fun s => by split_ifs <;> [exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hMf_pos.le)
                (mul_nonneg (by positivity) (mul_nonneg (by positivity) (jointLaw_nonneg _ _ _ _)))) (Nat.cast_nonneg x); exact le_rfl])
              fun s => by split_ifs <;> [exact le_rfl; exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hMf_pos.le)
                (mul_nonneg (by positivity) (mul_nonneg (by positivity) (jointLaw_nonneg _ _ _ _)))) (Nat.cast_nonneg x)]
          have hpt_s : ∀ s : ℕ,
              (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| ≤
              (if s < 4 * j then (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3 + 4 * (j : ℝ)) *
                |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| / (x : ℝ) else 0) +
              (if 4 * j ≤ s then (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf *
                ((1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j)))) / (x : ℝ) else 0) := by
            intro s
            by_cases hlt : s < 4 * j
            · have hnot : ¬ 4 * j ≤ s := by omega
              simp only [hlt, hnot, ↓reduceIte, add_zero]
              have hs_le : (s : ℝ) ≤ 4 * (j : ℝ) := by exact_mod_cast hlt.le
              have hWs : |W x j s| ≤ 1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3 + 4 * (j : ℝ) := by
                have := hW x j s; linarith
              rw [one_div, mul_assoc, inv_mul_eq_div]
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hWs (abs_nonneg _)) (Nat.cast_nonneg x)
            · have hge : 4 * j ≤ s := by omega
              simp only [hlt, hge, ↓reduceIte, zero_add]
              have hWs : |W x j s| ≤ (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * (1 + (s : ℝ)) := by
                have := hW x j s; nlinarith
              rw [one_div, mul_assoc, inv_mul_eq_div]
              refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg x)
              calc |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|
                  ≤ ((1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * (1 + (s : ℝ))) *
                      (Mf * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j)))) :=
                    mul_le_mul hWs (hshell_dom j s x) (abs_nonneg _) (by positivity)
                _ = _ := by ring
          have hle := (hinner_s j x).tsum_le_tsum hpt_s (hhead_s.add htail_s)
          rw [hhead_s.tsum_add htail_s] at hle
          have hhead_eq : (∑' s : ℕ, if s < 4 * j then
              (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3 + 4 * (j : ℝ)) *
                |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| / (x : ℝ) else 0) =
              (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3 + 4 * (j : ℝ)) *
                (∑ s ∈ Finset.range (4 * j), |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|) / (x : ℝ) := by
            rw [tsum_eq_sum (s := Finset.range (4 * j)) (fun s hs => by rw [Finset.mem_range] at hs; simp [hs])]
            rw [Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun s hs => by rw [Finset.mem_range] at hs; simp [hs]
          have htail_eq : (∑' s : ℕ, if 4 * j ≤ s then
              (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf *
                ((1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j)))) / (x : ℝ) else 0) =
              (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf *
                (∑' s : ℕ, if 4 * j ≤ s then (1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j))) else 0) / (x : ℝ) := by
            rw [← tsum_mul_left, ← tsum_div_const]
            refine tsum_congr fun s => by split_ifs <;> ring
          rwa [hhead_eq, htail_eq] at hle
        -- Sum both pieces over `x ∈ R1` using `odd_harmonic_periodic_sum_le`!
        have hpiece1 : ∑ x ∈ R1, (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3 + 4 * (j : ℝ)) *
            (∑ s ∈ Finset.range (4 * j), |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|) / (x : ℝ) ≤
            (2 + (2 * (j : ℝ)) * Real.log 3) * (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3 + 4 * (j : ℝ)) *
              (C₄ / (j : ℝ) ^ 4) := by
          set g1 : ZMod (3 ^ (j + b)) → ℝ := fun z => ∑ s ∈ Finset.range (4 * j), |syrStepOpShellMod b j s f z|
          have hg1_nn : ∀ z, 0 ≤ g1 z := fun z => Finset.sum_nonneg fun _ _ => abs_nonneg _
          have hharm := odd_harmonic_periodic_sum_le (j + b) (3 ^ (2 * j)) (Nat.one_le_pow _ 3 (by decide)) hg1_nn
          rw [hlog32j] at hharm
          have hmean_g1 : haarMean (j + b) g1 ≤ C₄ / (j : ℝ) ^ 4 := by
            dsimp only [g1]; rw [haarMean_sum]
            have hsum_l1 := (syrStepOpShellMod_l1_sum_le b j f hmean).1
            exact (hsum_l1.sum_le_tsum (Finset.range (4 * j)) fun _ _ =>
              haarMean_nonneg fun _ => abs_nonneg _).trans (hmix4 j hj_ge)
          have hrew : ∑ x ∈ R1, (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3 + 4 * (j : ℝ)) *
                g1 (x : ZMod (3 ^ (j + b))) / (x : ℝ) =
              (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3 + 4 * (j : ℝ)) *
                ∑ x ∈ R1, g1 (x : ZMod (3 ^ (j + b))) / (x : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [hrew, hR1_rew]
          have hlog3_nn : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
          calc (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3 + 4 * (j : ℝ)) *
                ∑ x ∈ (Finset.Ico (3 ^ (j + b)) (3 ^ (2 * j) * 3 ^ (j + b))).filter (fun x : ℕ => x % 2 = 1),
                  g1 (x : ZMod (3 ^ (j + b))) / (x : ℝ)
              ≤ (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3 + 4 * (j : ℝ)) *
                  ((2 + 2 * (j : ℝ) * Real.log 3) * haarMean (j + b) g1) :=
                mul_le_mul_of_nonneg_left hharm (by positivity)
            _ ≤ (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3 + 4 * (j : ℝ)) *
                  ((2 + 2 * (j : ℝ) * Real.log 3) * (C₄ / (j : ℝ) ^ 4)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmean_g1 (by positivity)) (by positivity)
            _ = (2 + (2 * (j : ℝ)) * Real.log 3) * (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3 + 4 * (j : ℝ)) *
                  (C₄ / (j : ℝ) ^ 4) := by ring
        have hpiece2 : ∑ x ∈ R1, (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf *
            (∑' s : ℕ, if 4 * j ≤ s then (1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j))) else 0) / (x : ℝ) ≤
            (2 + (2 * (j : ℝ)) * Real.log 3) * (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf *
              (3 * (4 * (j : ℝ) + 1) * (16 / 27 : ℝ) ^ j) := by
          -- Define `3^{j + b}`-periodic function `g2(z) = ∑'_{s ≥ 4j} (1 + s) * 3^j * jointLaw j j s (z mod 3^j)`
          set g2 : ZMod (3 ^ (j + b)) → ℝ := fun z =>
            ∑' s : ℕ, if 4 * j ≤ s then
              (1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (coarseProjLe (Nat.le_add_right j b) z)) else 0
          have hg2_nn : ∀ z, 0 ≤ g2 z := fun z => tsum_nonneg fun s => by
            split_ifs <;> [exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (jointLaw_nonneg _ _ _ _)); exact le_rfl]
          have hg2_eq : ∀ x : ℕ,
              g2 (x : ZMod (3 ^ (j + b))) =
              ∑' s : ℕ, if 4 * j ≤ s then (1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j))) else 0 := by
            intro x; dsimp only [g2]; simp [map_natCast]
          -- Compute `haarMean (j + b) g2 = ∑'_{s ≥ 4j} (1 + s) * shellProb j s ≤ 3*(4j+1)*(16/27)^j`!
          have hg2_sum_s : ∀ z : ZMod (3 ^ (j + b)),
              Summable (fun s : ℕ => if 4 * j ≤ s then
                (1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (coarseProjLe (Nat.le_add_right j b) z)) else 0) := by
            intro z
            have hmgf := (shellProb_hasSum_mgf j (z := 3 / 2) (by norm_num) (by norm_num)).summable
            have h1s_le : ∀ s : ℕ, 1 + (s : ℝ) ≤ 4 * (3 / 2 : ℝ) ^ s := fun s => by
              induction s with
              | zero => norm_num
              | succ s ih => have : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ s := one_le_pow₀ (by norm_num); push_cast; rw [pow_succ]; nlinarith
            refine (hmgf.mul_left (4 * (3 : ℝ) ^ j)).of_nonneg_of_le
              (fun s => by split_ifs <;> [exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (jointLaw_nonneg _ _ _ _)); exact le_rfl])
              fun s => by
                split_ifs
                · have hjl : jointLaw j j s (coarseProjLe (Nat.le_add_right j b) z) ≤ shellProb j s := by
                    rw [← jointLaw_sum j j s]
                    exact Finset.single_le_sum (fun _ _ => jointLaw_nonneg _ _ _ _) (Finset.mem_univ _)
                  calc (1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (coarseProjLe (Nat.le_add_right j b) z))
                      ≤ (4 * (3 / 2 : ℝ) ^ s) * ((3 : ℝ) ^ j * shellProb j s) :=
                        mul_le_mul (h1s_le s) (mul_le_mul_of_nonneg_left hjl (by positivity))
                          (mul_nonneg (by positivity) (jointLaw_nonneg _ _ _ _)) (by positivity)
                    _ = 4 * (3 : ℝ) ^ j * (shellProb j s * (3 / 2 : ℝ) ^ s) := by ring
                · exact mul_nonneg (by positivity) (mul_nonneg (shellProb_nonneg j s) (by positivity))
          have hmean_g2 : haarMean (j + b) g2 ≤ 3 * (4 * (j : ℝ) + 1) * (16 / 27 : ℝ) ^ j := by
            unfold haarMean
            dsimp only [g2]
            rw [← Summable.tsum_finsetSum (fun z _ => hg2_sum_s z), ← tsum_mul_left]
            have hterm_g2 : ∀ s : ℕ,
                (3 : ℝ) ^ (-((j + b : ℕ) : ℤ)) * ∑ z : ZMod (3 ^ (j + b)),
                  (if 4 * j ≤ s then (1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (coarseProjLe (Nat.le_add_right j b) z)) else 0) =
                if 4 * j ≤ s then (1 + (s : ℝ)) * shellProb j s else 0 := by
              intro s
              split_ifs
              · rw [← Finset.mul_sum, ← Finset.mul_sum, coarseProjLe_sum (Nat.le_add_right j b),
                  Nat.add_sub_cancel_left, jointLaw_sum]
                have h3 : (3 : ℝ) ^ (-((j + b : ℕ) : ℤ)) * ((3 : ℝ) ^ j * (3 : ℝ) ^ b) = 1 := by
                  rw [← pow_add, ← zpow_natCast (3 : ℝ) (j + b), ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
                    neg_add_cancel, zpow_zero]
                calc (3 : ℝ) ^ (-((j + b : ℕ) : ℤ)) * ((1 + (s : ℝ)) * ((3 : ℝ) ^ j * ((3 : ℝ) ^ b * shellProb j s)))
                    = ((3 : ℝ) ^ (-((j + b : ℕ) : ℤ)) * ((3 : ℝ) ^ j * (3 : ℝ) ^ b)) * ((1 + (s : ℝ)) * shellProb j s) := by ring
                  _ = (1 + (s : ℝ)) * shellProb j s := by rw [h3, one_mul]
              · rw [Finset.sum_const_zero, mul_zero]
            have hts_g2 : (∑' s : ℕ, (3 : ℝ) ^ (-((j + b : ℕ) : ℤ)) * ∑ z : ZMod (3 ^ (j + b)),
                (if 4 * j ≤ s then (1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (coarseProjLe (Nat.le_add_right j b) z)) else 0)) =
                ∑' s : ℕ, if 4 * j ≤ s then (1 + (s : ℝ)) * shellProb j s else 0 :=
              tsum_congr hterm_g2
            rw [hts_g2]
            have hmgf := shellProb_hasSum_mgf j (z := 3 / 2) (by norm_num) (by norm_num)
            have h32 : ((3 / 2 : ℝ) / (2 - 3 / 2 : ℝ)) ^ j = (3 : ℝ) ^ j := by norm_num
            rw [h32] at hmgf
            have htail_dom : ∀ s : ℕ,
                (if 4 * j ≤ s then (1 + (s : ℝ)) * shellProb j s else 0) ≤
                (3 * (4 * (j : ℝ) + 1) * (16 / 81 : ℝ) ^ j) * (shellProb j s * (3 / 2 : ℝ) ^ s) := by
              intro s
              split_ifs with hs
              · set k := s - 4 * j
                have hs_eq : s = 4 * j + k := by omega
                have h1k : 1 + (k : ℝ) ≤ 3 * (3 / 2 : ℝ) ^ k := by
                  clear hs hs_eq
                  induction k with
                  | zero => norm_num
                  | succ k ih =>
                    have : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
                    push_cast; rw [pow_succ]; nlinarith
                have h1s : 1 + (s : ℝ) ≤ (4 * (j : ℝ) + 1) * (1 + (k : ℝ)) := by
                  have hsr : (s : ℝ) = 4 * (j : ℝ) + (k : ℝ) := by exact_mod_cast hs_eq
                  nlinarith
                have hpow_s : (3 / 2 : ℝ) ^ s = (81 / 16 : ℝ) ^ j * (3 / 2 : ℝ) ^ k := by
                  rw [hs_eq, pow_add, pow_mul]; norm_num
                have h1681 : (16 / 81 : ℝ) ^ j * (81 / 16 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
                have hcoef : 1 + (s : ℝ) ≤ (3 * (4 * (j : ℝ) + 1) * (16 / 81 : ℝ) ^ j) * (3 / 2 : ℝ) ^ s := by
                  rw [hpow_s]
                  calc 1 + (s : ℝ) ≤ (4 * (j : ℝ) + 1) * (1 + (k : ℝ)) := h1s
                    _ ≤ (4 * (j : ℝ) + 1) * (3 * (3 / 2 : ℝ) ^ k) :=
                        mul_le_mul_of_nonneg_left h1k (by positivity)
                    _ = 3 * (4 * (j : ℝ) + 1) * 1 * (3 / 2 : ℝ) ^ k := by ring
                    _ = 3 * (4 * (j : ℝ) + 1) * ((16 / 81 : ℝ) ^ j * (81 / 16 : ℝ) ^ j) * (3 / 2 : ℝ) ^ k := by rw [h1681]
                    _ = _ := by ring
                calc (1 + (s : ℝ)) * shellProb j s
                    ≤ ((3 * (4 * (j : ℝ) + 1) * (16 / 81 : ℝ) ^ j) * (3 / 2 : ℝ) ^ s) * shellProb j s :=
                      mul_le_mul_of_nonneg_right hcoef (shellProb_nonneg j s)
                  _ = _ := by ring
              · exact mul_nonneg (by positivity) (mul_nonneg (shellProb_nonneg j s) (by positivity))
            have hs_tail : Summable (fun s : ℕ => if 4 * j ≤ s then (1 + (s : ℝ)) * shellProb j s else 0) :=
              (hmgf.summable.mul_left _).of_nonneg_of_le
                (fun s => by split_ifs <;> [exact mul_nonneg (by positivity) (shellProb_nonneg j s); exact le_rfl]) htail_dom
            calc ∑' s : ℕ, (if 4 * j ≤ s then (1 + (s : ℝ)) * shellProb j s else 0)
                ≤ ∑' s : ℕ, (3 * (4 * (j : ℝ) + 1) * (16 / 81 : ℝ) ^ j) * (shellProb j s * (3 / 2 : ℝ) ^ s) :=
                  hs_tail.tsum_le_tsum htail_dom (hmgf.summable.mul_left _)
              _ = (3 * (4 * (j : ℝ) + 1) * (16 / 81 : ℝ) ^ j) * (3 : ℝ) ^ j := by rw [tsum_mul_left, hmgf.tsum_eq]
              _ = 3 * (4 * (j : ℝ) + 1) * (16 / 27 : ℝ) ^ j := by
                  rw [mul_assoc, ← mul_pow]; norm_num
          have hharm := odd_harmonic_periodic_sum_le (j + b) (3 ^ (2 * j)) (Nat.one_le_pow _ 3 (by decide)) hg2_nn
          rw [hlog32j] at hharm
          have hlog3_nn : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
          have hrew : ∑ x ∈ R1, (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf *
                (∑' s : ℕ, if 4 * j ≤ s then (1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j))) else 0) / (x : ℝ) =
              (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf *
                ∑ x ∈ R1, g2 (x : ZMod (3 ^ (j + b))) / (x : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by rw [hg2_eq x]; ring
          rw [hrew, hR1_rew]
          calc _ ≤ ((1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf) *
                ((2 + 2 * (j : ℝ) * Real.log 3) * haarMean (j + b) g2) :=
              mul_le_mul_of_nonneg_left hharm (by positivity)
            _ ≤ ((1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf) *
                ((2 + 2 * (j : ℝ) * Real.log 3) * (3 * (4 * (j : ℝ) + 1) * (16 / 27 : ℝ) ^ j)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmean_g2 (by positivity)) (by positivity)
            _ = _ := by ring
        calc ∑ x ∈ R1, _
            ≤ ∑ x ∈ R1, ((1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3 + 4 * (j : ℝ)) *
                  (∑ s ∈ Finset.range (4 * j), |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|) / (x : ℝ) +
                (1 + (3 * (j : ℝ) + (b : ℝ)) * Real.log 3) * Mf *
                  (∑' s : ℕ, if 4 * j ≤ s then (1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j))) else 0) / (x : ℝ)) :=
              Finset.sum_le_sum hsplit_x
          _ = (∑ x ∈ R1, _) + (∑ x ∈ R1, _) := Finset.sum_add_distrib
          _ ≤ _ := add_le_add hpiece1 hpiece2
    -- Range 2: overshoot `{x odd | 3^(3j+b) ≤ x ∧ syr x < 3^(j+b+1)}`!
    have hR2_bound :
        Summable (fun x : ℕ => if inCrossingZone b j x ∧ 3 ^ (3 * j + b) ≤ x then
          ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0) ∧
        (∑' x : ℕ, if inCrossingZone b j x ∧ 3 ^ (3 * j + b) ≤ x then
          ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0) ≤
          Mf * (4 * (6 : ℝ) ^ j) * 4 * (1 + (j + b + 1 : ℕ) * Real.log 3) *
            (1 + (j + b + 1 : ℕ) * Real.log 3) * ((8 * (j : ℝ) + 6) / (9 : ℝ) ^ j) := by
      -- For every `x` in Range 2: `y = syr x < 3^(j+b+1)`, `2^(syrVal x) > 9^j`, `x ≥ 2^(syrVal x) * y / 4`,
      -- `1 + log x ≤ (1 + (j + b + 1) * log 3) * (1 + syrVal x)`!
      set A₀ : ℕ := Nat.clog 2 (9 ^ j + 1)
      have h2A0_gt : 9 ^ j < 2 ^ A₀ := by
        dsimp only [A₀]
        have := Nat.le_pow_clog (by decide : 1 < 2) (9 ^ j + 1); omega
      have hA0_le : A₀ ≤ 4 * j + 1 := by
        refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
        have h9 : 9 ^ j ≤ 16 ^ j := Nat.pow_le_pow_left (by decide) j
        have h16 : 16 ^ j = 2 ^ (4 * j) := by rw [pow_mul]; norm_num
        have h2p : 2 ^ (4 * j + 1) = 2 * 2 ^ (4 * j) := pow_succ' 2 (4 * j)
        have h1le : 1 ≤ 2 ^ (4 * j) := Nat.one_le_pow _ 2 (by decide)
        omega
      have hterm_R2 : ∀ x : ℕ, inCrossingZone b j x → 3 ^ (3 * j + b) ≤ x →
          A₀ ≤ syrVal x ∧
          (∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|) ≤
            (Mf * (4 * (6 : ℝ) ^ j) * 4 * (1 + (j + b + 1 : ℕ) * Real.log 3)) *
              ((1 : ℝ) / (syr x : ℝ)) * ((1 + (syrVal x : ℝ)) / (2 : ℝ) ^ syrVal x) := by
        intro x hcz hxbig
        have hsp := (syr_spec_38a x).1
        have hy_lt : syr x < 3 ^ (j + b + 1) := hcz.2.2
        have h9_lt : 9 ^ j < 2 ^ syrVal x := by
          have h1 : 3 ^ (3 * j + b + 1) < 2 ^ syrVal x * syr x := by
            have : 3 ^ (3 * j + b + 1) = 3 * 3 ^ (3 * j + b) := pow_succ' 3 _
            omega
          have h2 : 3 ^ (3 * j + b + 1) = 9 ^ j * 3 ^ (j + b + 1) := by
            have : 9 ^ j = 3 ^ (2 * j) := by rw [pow_mul]; norm_num
            rw [this, ← pow_add]; congr 1; omega
          rw [h2] at h1
          by_contra hle; push Not at hle
          have hmul : 2 ^ syrVal x * syr x ≤ 9 ^ j * 3 ^ (j + b + 1) := Nat.mul_le_mul hle hy_lt.le
          omega
        have hA0_le_a : A₀ ≤ syrVal x := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h9_lt
        -- `x ≥ 2^a * y / 4` (since `3x + 1 = 2^a y ≥ 4`, `4x ≥ 3x + 1 = 2^a y`)
        have hx_ge : (2 : ℝ) ^ syrVal x * (syr x : ℝ) / 4 ≤ (x : ℝ) := by
          have hx1 : 1 ≤ x := by have := hcz.1; omega
          have hnat : 2 ^ syrVal x * syr x ≤ 4 * x := by omega
          have hr : (2 : ℝ) ^ syrVal x * (syr x : ℝ) ≤ 4 * (x : ℝ) := by exact_mod_cast hnat
          linarith
        -- `1 + log x ≤ (1 + (j + b + 1) * log 3) * (1 + syrVal x)`
        have hlogx_le : 1 + Real.log (x : ℝ) ≤ (1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3) * (1 + (syrVal x : ℝ)) := by
          have hx_le : (x : ℝ) ≤ (2 : ℝ) ^ syrVal x * (3 : ℝ) ^ (j + b + 1) := by
            have hnat : x ≤ 2 ^ syrVal x * 3 ^ (j + b + 1) := by nlinarith
            exact_mod_cast hnat
          have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by have := hcz.1; omega)
          have hl1 : Real.log (x : ℝ) ≤ (syrVal x : ℝ) * Real.log 2 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3 := by
            calc Real.log (x : ℝ) ≤ Real.log ((2 : ℝ) ^ syrVal x * (3 : ℝ) ^ (j + b + 1)) :=
                  Real.log_le_log hx_pos hx_le
              _ = (syrVal x : ℝ) * Real.log 2 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3 := by
                  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hlog3_nn : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
          have hs_nn : (0 : ℝ) ≤ (syrVal x : ℝ) := Nat.cast_nonneg _
          have hjb_nn : (0 : ℝ) ≤ ((j + b + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hprod_nn : (0 : ℝ) ≤ ((j + b + 1 : ℕ) : ℝ) * Real.log 3 * (syrVal x : ℝ) := by positivity
          have hmul2 : (syrVal x : ℝ) * Real.log 2 ≤ (syrVal x : ℝ) := by nlinarith
          nlinarith
        have hsh := shell_first_moment_le_six_pow_38a j hcz.1
        have hlogx_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by have := hcz.1; omega))
        have hdom_s : ∀ s : ℕ,
            (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| ≤
            ((1 / (x : ℝ)) * (1 + Real.log (x : ℝ)) * Mf) *
              ((1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j)))) := by
          intro s
          have hWs : |W x j s| ≤ (1 + Real.log (x : ℝ)) * (1 + (s : ℝ)) := by have := hW x j s; nlinarith
          calc _ ≤ (1 / (x : ℝ)) * ((1 + Real.log (x : ℝ)) * (1 + (s : ℝ))) *
                (Mf * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j)))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hWs (by positivity)) (hshell_dom j s x) (abs_nonneg _) (by positivity)
            _ = _ := by ring
        have hsum_le : (∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|) ≤
            ((1 / (x : ℝ)) * (1 + Real.log (x : ℝ)) * Mf) * (4 * (6 : ℝ) ^ j) := by
          calc ∑' s : ℕ, _
              ≤ ∑' s : ℕ, ((1 / (x : ℝ)) * (1 + Real.log (x : ℝ)) * Mf) *
                  ((1 + (s : ℝ)) * ((3 : ℝ) ^ j * jointLaw j j s (x : ZMod (3 ^ j)))) :=
                (hinner_s j x).tsum_le_tsum hdom_s (hsh.1.mul_left _)
            _ = ((1 / (x : ℝ)) * (1 + Real.log (x : ℝ)) * Mf) * _ := tsum_mul_left
            _ ≤ _ := mul_le_mul_of_nonneg_left hsh.2 (by positivity)
        have hinvx : 1 / (x : ℝ) ≤ 4 / ((2 : ℝ) ^ syrVal x * (syr x : ℝ)) := by
          have hy_pos : (0 : ℝ) < (syr x : ℝ) := by exact_mod_cast (show 0 < syr x by have := (syr_spec_38a x).2; omega)
          have h1 := one_div_le_one_div_of_le (show (0 : ℝ) < (2 : ℝ) ^ syrVal x * (syr x : ℝ) / 4 by positivity) hx_ge
          rwa [one_div_div] at h1
        refine ⟨hA0_le_a, hsum_le.trans ?_⟩
        have hlog3_nn : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
        calc ((1 / (x : ℝ)) * (1 + Real.log (x : ℝ)) * Mf) * (4 * (6 : ℝ) ^ j)
            ≤ ((4 / ((2 : ℝ) ^ syrVal x * (syr x : ℝ))) *
                ((1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3) * (1 + (syrVal x : ℝ))) * Mf) * (4 * (6 : ℝ) ^ j) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul hinvx hlogx_le (by positivity) (by positivity)) hMf_pos.le) (by positivity)
          _ = (Mf * (4 * (6 : ℝ) ^ j) * 4 * (1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3)) *
                ((1 : ℝ) / (syr x : ℝ)) * ((1 + (syrVal x : ℝ)) / (2 : ℝ) ^ syrVal x) := by ring
      -- Bound partial sums over `Finset.range K` by grouping by `(y, a)` with `1 ≤ y < 3^(j+b+1)` and `a ≥ A₀`!
      have hpart_R2 : ∀ K : ℕ,
          ∑ x ∈ Finset.range K, (if inCrossingZone b j x ∧ 3 ^ (3 * j + b) ≤ x then
            ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0) ≤
          Mf * (4 * (6 : ℝ) ^ j) * 4 * (1 + (j + b + 1 : ℕ) * Real.log 3) *
            (1 + (j + b + 1 : ℕ) * Real.log 3) * ((8 * (j : ℝ) + 6) / (9 : ℝ) ^ j) := by
        intro K
        set Cpre : ℝ := Mf * (4 * (6 : ℝ) ^ j) * 4 * (1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3)
        have hCpre_nn : 0 ≤ Cpre := by
          have : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num); positivity
        set S_K := (Finset.range K).filter (fun x => inCrossingZone b j x ∧ 3 ^ (3 * j + b) ≤ x)
        have hrew : ∑ x ∈ Finset.range K, (if inCrossingZone b j x ∧ 3 ^ (3 * j + b) ≤ x then
              ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0) =
            ∑ x ∈ S_K, ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| :=
          (Finset.sum_filter _ _).symm
        rw [hrew]
        -- Group `S_K` by `y = syr x ∈ Finset.Icc 1 (3^(j+b+1))`
        have hmaps : ∀ x ∈ S_K, syr x ∈ Finset.Icc 1 (3 ^ (j + b + 1)) := fun x hx => by
          have hmem := (Finset.mem_filter.mp hx).2
          exact Finset.mem_Icc.mpr ⟨by have := (syr_spec_38a x).2; omega, hmem.1.2.2.le⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        have hfib_y : ∀ y ∈ Finset.Icc 1 (3 ^ (j + b + 1)),
            ∑ x ∈ S_K.filter (fun x => syr x = y),
              (∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|) ≤
            Cpre * ((1 : ℝ) / (y : ℝ)) * ((8 * (j : ℝ) + 6) / (9 : ℝ) ^ j) := by
          intro y _
          -- Inject `x ↦ syrVal x - A₀` into `ℕ`
          have hinj : Set.InjOn (fun x : ℕ => syrVal x - A₀) ((S_K.filter (fun x => syr x = y)) : Set ℕ) := by
            intro x₁ hx₁ x₂ hx₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter, S_K] at hx₁ hx₂
            have hA1 := (hterm_R2 x₁ hx₁.1.2.1 hx₁.1.2.2).1
            have hA2 := (hterm_R2 x₂ hx₂.1.2.1 hx₂.1.2.2).1
            dsimp only at heq
            have hveq : syrVal x₁ = syrVal x₂ := by omega
            have h1 := (syr_spec_38a x₁).1
            have h2 := (syr_spec_38a x₂).1
            rw [hx₁.2] at h1; rw [hx₂.2, ← hveq] at h2; omega
          have hgeom := hasSum_tail_linear_div_two_pow_38a A₀
          have hsum_tail_le : ∑ x ∈ S_K.filter (fun x => syr x = y),
              (1 + (syrVal x : ℝ)) / (2 : ℝ) ^ syrVal x ≤ (8 * (j : ℝ) + 6) / (9 : ℝ) ^ j := by
            have hrew2 : ∑ x ∈ S_K.filter (fun x => syr x = y),
                (1 + (syrVal x : ℝ)) / (2 : ℝ) ^ syrVal x =
                ∑ x ∈ S_K.filter (fun x => syr x = y),
                  (1 + ((A₀ + (syrVal x - A₀) : ℕ) : ℝ)) / (2 : ℝ) ^ (A₀ + (syrVal x - A₀)) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
              rw [Nat.add_sub_of_le (hterm_R2 x hmem.1 hmem.2).1]
            rw [hrew2, ← Finset.sum_image hinj (f := fun k => (1 + ((A₀ + k : ℕ) : ℝ)) / (2 : ℝ) ^ (A₀ + k))]
            have hle1 := (hgeom.summable.sum_le_tsum
              ((S_K.filter (fun x => syr x = y)).image (fun x => syrVal x - A₀))
              fun _ _ => by positivity).trans_eq hgeom.tsum_eq
            have hA0R : (A₀ : ℝ) ≤ 4 * (j : ℝ) + 1 := by exact_mod_cast hA0_le
            have h2A0R : (9 : ℝ) ^ j ≤ (2 : ℝ) ^ A₀ := by exact_mod_cast h2A0_gt.le
            exact hle1.trans (div_le_div₀ (by positivity) (by linarith) (by positivity) h2A0R)
          calc ∑ x ∈ S_K.filter (fun x => syr x = y), _
              ≤ ∑ x ∈ S_K.filter (fun x => syr x = y),
                  Cpre * ((1 : ℝ) / (y : ℝ)) * ((1 + (syrVal x : ℝ)) / (2 : ℝ) ^ syrVal x) := by
                refine Finset.sum_le_sum fun x hx => ?_
                have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
                have hxy := (Finset.mem_filter.mp hx).2
                simpa [hxy, Cpre] using (hterm_R2 x hmem.1 hmem.2).2
            _ = Cpre * ((1 : ℝ) / (y : ℝ)) * ∑ x ∈ S_K.filter (fun x => syr x = y),
                  (1 + (syrVal x : ℝ)) / (2 : ℝ) ^ syrVal x := (Finset.mul_sum _ _ _).symm
            _ ≤ Cpre * ((1 : ℝ) / (y : ℝ)) * ((8 * (j : ℝ) + 6) / (9 : ℝ) ^ j) :=
                mul_le_mul_of_nonneg_left hsum_tail_le (by positivity)
        have hharm_y := harmonic_sum_le_one_add_log_38a (Nat.one_le_pow (j + b + 1) 3 (by decide))
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hharm_y
        calc ∑ y ∈ Finset.Icc (1 : ℕ) (3 ^ (j + b + 1)), ∑ x ∈ S_K.filter (fun x => syr x = y), _
            ≤ ∑ y ∈ Finset.Icc (1 : ℕ) (3 ^ (j + b + 1)), Cpre * ((1 : ℝ) / (y : ℝ)) * ((8 * (j : ℝ) + 6) / (9 : ℝ) ^ j) :=
              Finset.sum_le_sum hfib_y
          _ = Cpre * (∑ y ∈ Finset.Icc (1 : ℕ) (3 ^ (j + b + 1)), (1 : ℝ) / (y : ℝ)) * ((8 * (j : ℝ) + 6) / (9 : ℝ) ^ j) := by
              rw [Finset.mul_sum, Finset.sum_mul]
          _ ≤ Cpre * (1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3) * ((8 * (j : ℝ) + 6) / (9 : ℝ) ^ j) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hharm_y hCpre_nn) (by positivity)
      have hnn_R2 : ∀ x : ℕ, 0 ≤ if inCrossingZone b j x ∧ 3 ^ (3 * j + b) ≤ x then
          ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0 :=
        fun x => by
          by_cases h : inCrossingZone b j x ∧ 3 ^ (3 * j + b) ≤ x
          · simp only [h]; exact tsum_nonneg fun _ => by positivity
          · simp [h]
      have hs_R2 := summable_of_sum_range_le hnn_R2 hpart_R2
      exact ⟨hs_R2, hs_R2.tsum_le_of_sum_range_le hpart_R2⟩
    -- Combine Range 1 (finite `R1`) and Range 2 (`hR2_bound`)!
    have hR1_sum : Summable (fun x : ℕ => if x ∈ R1 then
        ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0) :=
      summable_of_ne_finset_zero (s := R1) (fun x hx => by simp [hx])
    have hdom_x : ∀ x : ℕ,
        (if inCrossingZone b j x then
          ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0) ≤
        (if x ∈ R1 then
          ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0) +
        (if inCrossingZone b j x ∧ 3 ^ (3 * j + b) ≤ x then
          ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0) := by
      intro x
      by_cases hcz : inCrossingZone b j x
      · by_cases hxbig : 3 ^ (3 * j + b) ≤ x
        · simp only [hcz, hxbig, and_self, ↓reduceIte]
          have hnn1 : 0 ≤ if x ∈ R1 then ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| *
              |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0 := by
            by_cases h1 : x ∈ R1
            · simp only [h1, ↓reduceIte]; exact tsum_nonneg fun _ => by positivity
            · simp [h1]
          linarith
        · have hxR1 : x ∈ R1 := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hcz.2.1, by omega⟩, hcz.1⟩
          simp [hcz, hxbig, hxR1]
      · simp only [hcz, false_and, ↓reduceIte, add_zero]
        by_cases h1 : x ∈ R1
        · simp only [h1, ↓reduceIte]; exact tsum_nonneg fun _ => by positivity
        · simp [h1]
    have hs_x := (hR1_sum.add hR2_bound.1).of_nonneg_of_le
      (fun x => by
        by_cases h : inCrossingZone b j x
        · simp only [h, ↓reduceIte]; exact tsum_nonneg fun _ => by positivity
        · simp [h]) hdom_x
    refine ⟨hs_x, ?_⟩
    calc ∑' x : ℕ, _
        ≤ ∑' x : ℕ, ((if x ∈ R1 then _ else 0) + (if inCrossingZone b j x ∧ 3 ^ (3 * j + b) ≤ x then _ else 0)) :=
          hs_x.tsum_le_tsum hdom_x (hR1_sum.add hR2_bound.1)
      _ = (∑ x ∈ R1, _) + (∑' x : ℕ, if inCrossingZone b j x ∧ 3 ^ (3 * j + b) ≤ x then _ else 0) := by
          rw [hR1_sum.tsum_add hR2_bound.1, tsum_eq_sum (s := R1) (fun x hx => by simp [hx])]
          congr 1; exact Finset.sum_congr rfl fun x hx => by simp [hx]
      _ ≤ maj j := add_le_add hR1_le hR2_bound.2
  -- Summing `hlevel_bound j` over `j : ℕ` finishes the theorem!
  have hs_j : Summable (fun j : ℕ => ∑' x : ℕ, if inCrossingZone b j x then
      ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0) :=
    hmaj_sum.of_nonneg_of_le
      (fun j => tsum_nonneg fun x => by
        by_cases h : inCrossingZone b j x
        · simp only [h, ↓reduceIte]; exact tsum_nonneg fun _ => by positivity
        · simp [h])
      (fun j => (hlevel_bound j).2)
  refine ⟨hinner_s, fun j => (hlevel_bound j).1, hs_j, ?_⟩
  exact (hs_j.tsum_le_tsum (fun j => (hlevel_bound j).2) hmaj_sum).trans (by linarith)

/-! ### 1.3 Negative-Time `3^m` & `2^a 3^b` Haar Equidistribution of Divergent Phase Slices -/

private theorem inPhaseSliceZ_syrOdd_iff_38a (r : ℕ) (t : ℤ) {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    inPhaseSliceZ r (t - (k : ℤ)) x ↔ inPhaseSliceZ r t (syrOdd x k) := by
  induction k generalizing t with
  | zero => simp [syrOdd_zero_38a]
  | succ k ih =>
    have hstep : inPhaseSliceZ r (t - ((k + 1 : ℕ) : ℤ)) x ↔ inPhaseSliceZ r ((t - 1) - (k : ℤ)) x := by
      have heq : t - ((k + 1 : ℕ) : ℤ) = (t - 1) - (k : ℤ) := by omega
      rw [heq]
    rw [hstep, ih (t - 1), syrOdd_succ_38a, inPhaseSliceZ_syr_iff r (t - 1) (syrOdd_odd_38a hx k)]
    have heq2 : t - 1 + 1 = t := by omega
    rw [heq2]

/-- Reusable 1-step phase-slice fiber summation lemma (nonnegative terms). -/
private theorem tsum_phaseSlice_eq_tsum_fibers_38a {r : ℕ} {t : ℤ}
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
          rw [Finset.mem_range] at hx; have := syr_le_two_mul_38a hxo; dsimp only [M]; omega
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
  have hge_Z : ∀ Z : ℕ,
      ∑ y ∈ Finset.range Z, (if inPhaseSliceZ r (t + 1) y then g y else 0) ≤
        ∑' x : ℕ, if inPhaseSliceZ r t x then f x else 0 := by
    intro Z
    have hfibZ : ∀ y ∈ Finset.range Z,
        HasSum (fun x : ℕ => if inPhaseSliceZ r (t + 1) y ∧ x % 2 = 1 ∧ syr x = y then f x else 0)
          (if inPhaseSliceZ r (t + 1) y then g y else 0) := fun y _ => by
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
          Finset.sum_eq_zero fun y hy => by rw [Finset.mem_range] at hy; simp [show syr x ≠ y by omega]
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

/-- Exact `k`-step backward-transport formula for `phaseMass`:
`P_B(t - k) = ∑'_{y ∈ S_t} divWeight B y * syrDensity k y`. -/
theorem phaseMass_sub_nat_hasSum (B : DivComp) {r : ℕ} (hr : inDivComp B r) (t : ℤ) (k : ℕ) :
    HasSum (fun y : ℕ => if inPhaseSliceZ r t y then divWeight B y * syrDensity k y else 0)
      (phaseMass B r (t - (k : ℤ))) := by
  induction k generalizing t with
  | zero =>
    simpa [syrDensity_zero] using (phaseMass_spec B hr t).1
  | succ k ih =>
    have hstep_sum : Summable (fun y : ℕ => if inPhaseSliceZ r t y then divWeight B y * syrDensity (k + 1) y else 0) := by
      obtain ⟨β, hβ_pos, hdom⟩ := syrDensity_le_two_div_beta_mul_syrLimit
      have hfat := (phase_slice_fatou_eq_int B hr t).summable.mul_left (2 / β)
      refine hfat.of_nonneg_of_le (fun y => by
        split_ifs <;> [exact mul_nonneg (divWeight_nonneg B y) (syrDensity_nonneg _ y); exact le_rfl]) fun y => ?_
      split_ifs with hy
      · have hle := hdom (k + 1) (by omega) y hy.1
        calc divWeight B y * syrDensity (k + 1) y
            ≤ divWeight B y * ((2 / β) * syrLimit y) := mul_le_mul_of_nonneg_left hle (divWeight_nonneg B y)
          _ = (2 / β) * (divWeight B y * syrLimit y) := by ring
      · simp
    have hfib : ∀ y : ℕ, inPhaseSliceZ r ((t - 1) + 1) y →
        HasSum (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then divWeight B x * syrDensity k x else 0)
          (divWeight B y * syrDensity (k + 1) y) := by
      intro y hy
      have h1 := (syrDensity_step k hy.1).mul_left (divWeight B y)
      refine h1.congr_fun fun x => ?_
      split_ifs with hx
      · rw [divWeight_step B hx.1, hx.2]; ring
      · ring
    have hshift := tsum_phaseSlice_eq_tsum_fibers_38a (r := r) (t := t - 1)
      (fun x => mul_nonneg (divWeight_nonneg B x) (syrDensity_nonneg k x))
      hfib (by simpa [sub_add_cancel] using hstep_sum)
    have hih := ih (t - 1)
    have ht_eq : t - 1 - (k : ℤ) = t - ((k + 1 : ℕ) : ℤ) := by omega
    rw [ht_eq] at hih
    have heq : (∑' y : ℕ, if inPhaseSliceZ r t y then divWeight B y * syrDensity (k + 1) y else 0) =
        phaseMass B r (t - ((k + 1 : ℕ) : ℤ)) := by
      have h1 := hshift.unique hih
      simpa [sub_add_cancel] using h1
    rw [← heq]
    exact hstep_sum.hasSum

/-- Negative-time slice-mass convergence: `P_B(-k) → F_B` as `k → ∞`. -/
theorem phaseMass_neg_tendsto_divFlux (B : DivComp) {r : ℕ} (hr : inDivComp B r) :
    Tendsto (fun k : ℕ => phaseMass B r (-(k : ℤ))) atTop (nhds (divFlux B)) := by
  obtain ⟨β, hβ_pos, hdom⟩ := syrDensity_le_two_div_beta_mul_syrLimit
  have hfat := phase_slice_fatou_eq_int B hr 0
  have hbound_sum : Summable (fun y : ℕ =>
      (2 / β) * (if inPhaseSliceZ r 0 y then divWeight B y * syrLimit y else 0)) :=
    hfat.summable.mul_left (2 / β)
  have hdc : Tendsto (fun k : ℕ =>
      ∑' y : ℕ, if inPhaseSliceZ r 0 y then divWeight B y * syrDensity (k + 1) y else 0)
      atTop (nhds (∑' y : ℕ, if inPhaseSliceZ r 0 y then divWeight B y * syrLimit y else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hbound_sum (fun y => ?_) ?_
    · by_cases hy : inPhaseSliceZ r 0 y
      · simp only [hy, ↓reduceIte]
        exact ((syracuse_density_pointwise_limit_exists.1 y hy.1).1.comp (tendsto_add_atTop_nat 1)).const_mul _
      · simp [hy]
    · filter_upwards with k y
      rw [Real.norm_eq_abs]
      by_cases hy : inPhaseSliceZ r 0 y
      · simp only [hy, ↓reduceIte]
        rw [abs_of_nonneg (mul_nonneg (divWeight_nonneg B y) (syrDensity_nonneg _ y))]
        have hle := hdom (k + 1) (by omega) y hy.1
        calc divWeight B y * syrDensity (k + 1) y
            ≤ divWeight B y * ((2 / β) * syrLimit y) := mul_le_mul_of_nonneg_left hle (divWeight_nonneg B y)
          _ = (2 / β) * (divWeight B y * syrLimit y) := by ring
      · simp [hy]
  rw [hfat.tsum_eq] at hdc
  have hdc' : Tendsto (fun k : ℕ => phaseMass B r (-((k + 1 : ℕ) : ℤ))) atTop (nhds (divFlux B)) := by
    refine hdc.congr fun k => ?_
    have h1 := phaseMass_sub_nat_hasSum B hr 0 (k + 1)
    simpa using h1.tsum_eq
  exact (tendsto_add_atTop_iff_nat 1).mp hdc'

/-- Unique crossing depth `j` of an odd `z ≥ 3^b` into `inCrossingZone b j`. -/
private noncomputable def crossingDepth (b z : ℕ) : ℕ :=
  if h : z % 2 = 1 ∧ 3 ^ b ≤ z then
    (existsUnique_crossing_of_ge b h.1 h.2).choose
  else 0

private lemma crossingDepth_spec {b z : ℕ} (hzo : z % 2 = 1) (hz : 3 ^ b ≤ z) :
    inCrossingZone b (crossingDepth b z) (syrOdd z (crossingDepth b z)) := by
  unfold crossingDepth
  simp only [hzo, hz, and_self, ↓reduceDIte]
  exact (existsUnique_crossing_of_ge b hzo hz).choose_spec.1

private lemma crossingDepth_eq_of_inCrossingZone {b j z : ℕ} (hzo : z % 2 = 1)
    (hcz : inCrossingZone b j (syrOdd z j)) :
    3 ^ b ≤ z ∧ crossingDepth b z = j := by
  have hz_ge : 3 ^ b ≤ z := by
    by_contra hlt; push Not at hlt
    have h1 := syrOdd_le_two_pow_mul_38a hzo j
    have h2 : 2 ^ j * z < 2 ^ j * 3 ^ b := Nat.mul_lt_mul_of_pos_left hlt (by positivity)
    have h3 : 2 ^ j * 3 ^ b ≤ 3 ^ j * 3 ^ b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) j)
    rw [← pow_add] at h3
    have := hcz.2.1; omega
  refine ⟨hz_ge, ?_⟩
  unfold crossingDepth
  simp only [hzo, hz_ge, and_self, ↓reduceDIte]
  exact ((existsUnique_crossing_of_ge b hzo hz_ge).choose_spec.2 j hcz).symm

/-- Modular weighted crossing-tail bound for a single phase slice `S_t`, reusable across
both `summable_phase_discrepancy_mod_three_pow` and the unconditional Shannon-entropy
proof in Section 1.4. -/
private theorem phase_slice_crossing_tail_weighted_bound_38a
    (B : DivComp) {r : ℕ} (hr : inDivComp B r)
    (b : ℕ) (f : ZMod (3 ^ b) → ℝ)
    (W : ℕ → ℕ → ℕ → ℝ) (t : ℤ)
    (MW : ℝ) (hMW_nn : 0 ≤ MW)
    (hW_bdd : ∀ j x s : ℕ, inCrossingZone b j x → |W x j s| ≤ MW)
    (hsum_s : ∀ j x : ℕ, Summable (fun s : ℕ =>
      (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|))
    (hsum_x : ∀ j : ℕ, Summable (fun x : ℕ =>
      if inCrossingZone b j x then
        ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|
      else 0))
    (hsum_j : Summable (fun j : ℕ => ∑' x : ℕ,
      if inCrossingZone b j x then
        ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|
      else 0)) :
    |∑' z : ℕ, if inPhaseSliceZ r t z ∧ 3 ^ b ≤ z then
        divWeight B z * f (z : ZMod (3 ^ b)) *
          W (syrOdd z (crossingDepth b z)) (crossingDepth b z) (syrValSum z (crossingDepth b z))
      else 0| ≤
      ∑' j : ℕ, ∑' x : ℕ,
        if inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
          ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|
        else 0 := by
  set Mf : ℝ := (∑ c : ZMod (3 ^ b), |f c|) + 1
  have hMf_pos : 0 < Mf := by
    have : 0 ≤ ∑ c : ZMod (3 ^ b), |f c| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hf_le : ∀ c : ZMod (3 ^ b), |f c| ≤ Mf := fun c => by
    have h1 : |f c| ≤ ∑ c' : ZMod (3 ^ b), |f c'| :=
      Finset.single_le_sum (f := fun c' : ZMod (3 ^ b) => |f c'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
    linarith
  have hsp := (phaseMass_spec B hr t).1.summable
  let g : ℕ → ℕ → ℝ := fun j z =>
    if inPhaseSliceZ r t z ∧ 3 ^ b ≤ z ∧ inCrossingZone b j (syrOdd z j) then
      divWeight B z * f (z : ZMod (3 ^ b)) * W (syrOdd z j) j (syrValSum z j) else 0
  have hg_tsum_j : ∀ z : ℕ,
      HasSum (fun j : ℕ => g j z)
        (if inPhaseSliceZ r t z ∧ 3 ^ b ≤ z then
          divWeight B z * f (z : ZMod (3 ^ b)) *
            W (syrOdd z (crossingDepth b z)) (crossingDepth b z) (syrValSum z (crossingDepth b z))
        else 0) := by
    intro z
    by_cases h : inPhaseSliceZ r t z ∧ 3 ^ b ≤ z
    · simp only [h.1, h.2, and_self, ↓reduceIte]
      set j₀ := crossingDepth b z
      have hj₀ : inCrossingZone b j₀ (syrOdd z j₀) := crossingDepth_spec h.1.1 h.2
      refine (hasSum_ite_eq j₀ _).congr_fun fun j => ?_
      dsimp only [g]
      by_cases hjeq : j = j₀
      · subst hjeq; simp [h, hj₀]
      · have hnot : ¬ inCrossingZone b j (syrOdd z j) := fun hc =>
          hjeq (crossingDepth_eq_of_inCrossingZone h.1.1 hc).2.symm
        simp [h, hjeq, hnot]
    · simp only [h, ↓reduceIte]
      have hfn : (fun j : ℕ => g j z) = fun _ => 0 := by
        funext j; dsimp only [g]
        have hnot : ¬ (inPhaseSliceZ r t z ∧ 3 ^ b ≤ z ∧ inCrossingZone b j (syrOdd z j)) :=
          fun ⟨a, c, _⟩ => h ⟨a, c⟩
        simp only [hnot, ↓reduceIte]
      rw [hfn]; exact hasSum_zero
  have hg_abs_sum : Summable (fun p : ℕ × ℕ => ‖g p.1 p.2‖) := by
    have hswap : Summable (fun p : ℕ × ℕ => ‖g p.2 p.1‖) := by
      rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
      refine ⟨fun z => ?_, ?_⟩
      · by_cases h : inPhaseSliceZ r t z ∧ 3 ^ b ≤ z
        · refine summable_of_ne_finset_zero (s := {crossingDepth b z}) fun j hj => ?_
          have hne : j ≠ crossingDepth b z := by simpa using hj
          dsimp only [g]
          have hnot : ¬ inCrossingZone b j (syrOdd z j) := fun hc =>
            hne (crossingDepth_eq_of_inCrossingZone h.1.1 hc).2.symm
          simp [h, hnot]
        · have hfn : (fun j : ℕ => ‖g j z‖) = fun _ => 0 := by
            funext j; dsimp only [g]
            have hnot : ¬ (inPhaseSliceZ r t z ∧ 3 ^ b ≤ z ∧ inCrossingZone b j (syrOdd z j)) :=
              fun ⟨a, c, _⟩ => h ⟨a, c⟩
            simp only [hnot, ↓reduceIte, norm_zero]
          rw [hfn]; exact summable_zero
      · refine (hsp.mul_right (Mf * MW)).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun z => ?_
        by_cases h : inPhaseSliceZ r t z ∧ 3 ^ b ≤ z
        · set j₀ := crossingDepth b z
          have hj₀ : inCrossingZone b j₀ (syrOdd z j₀) := crossingDepth_spec h.1.1 h.2
          rw [tsum_eq_single j₀ (fun j hne => by
            dsimp only [g]
            have hnot : ¬ inCrossingZone b j (syrOdd z j) := fun hc =>
              hne (crossingDepth_eq_of_inCrossingZone h.1.1 hc).2.symm
            simp [h, hnot])]
          dsimp only [g]
          simp only [h.1, h.2, hj₀, and_self, ↓reduceIte, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (divWeight_nonneg B z), mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hf_le _) (hW_bdd j₀ _ _ hj₀) (abs_nonneg _) hMf_pos.le)
            (divWeight_nonneg B z)
        · have hfn : (fun j : ℕ => ‖g j z‖) = fun _ => 0 := by
            funext j; dsimp only [g]
            have hnot : ¬ (inPhaseSliceZ r t z ∧ 3 ^ b ≤ z ∧ inCrossingZone b j (syrOdd z j)) :=
              fun ⟨a, c, _⟩ => h ⟨a, c⟩
            simp only [hnot, ↓reduceIte, norm_zero]
          rw [hfn, tsum_zero]
          by_cases hzt : inPhaseSliceZ r t z
          · simp only [hzt, ↓reduceIte]; exact mul_nonneg (divWeight_nonneg B z) (mul_nonneg hMf_pos.le hMW_nn)
          · simp only [hzt, ↓reduceIte, zero_mul, le_rfl]
    exact (hswap.comp_injective Prod.swap_injective).congr fun ⟨_, _⟩ => rfl
  have hfub_j : (∑' z : ℕ, if inPhaseSliceZ r t z ∧ 3 ^ b ≤ z then
        divWeight B z * f (z : ZMod (3 ^ b)) *
          W (syrOdd z (crossingDepth b z)) (crossingDepth b z) (syrValSum z (crossingDepth b z))
      else 0) = ∑' j : ℕ, ∑' z : ℕ, g j z := by
    have h1 : (∑' z : ℕ, if inPhaseSliceZ r t z ∧ 3 ^ b ≤ z then
          divWeight B z * f (z : ZMod (3 ^ b)) *
            W (syrOdd z (crossingDepth b z)) (crossingDepth b z) (syrValSum z (crossingDepth b z))
        else 0) = ∑' z : ℕ, ∑' j : ℕ, g j z := tsum_congr fun z => (hg_tsum_j z).tsum_eq.symm
    rw [h1]
    have hunc : Summable (Function.uncurry g) := hg_abs_sum.of_norm.congr fun ⟨_, _⟩ => rfl
    exact Summable.tsum_comm' hunc
      (fun j => ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hg_abs_sum).1 j |>.of_norm)
      (fun z => (hg_tsum_j z).summable)
  -- For each fixed `j`, bound `|∑'_z g j z|` via grouping over `(x, s) = (syrOdd z j, syrValSum z j)`
  have hgj_le : ∀ j : ℕ, |∑' z : ℕ, g j z| ≤
      ∑' x : ℕ, if inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
        ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0 := by
    intro j
    let hxs : ℕ → ℕ → ℝ := fun x z =>
      if inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x ∧ z % 2 = 1 ∧ syrOdd z j = x then
        divWeight B z * f (z : ZMod (3 ^ b)) * W x j (syrValSum z j) else 0
    have hhxs_eq : ∀ z : ℕ, HasSum (fun x : ℕ => hxs x z) (g j z) := by
      intro z
      by_cases hz : inPhaseSliceZ r t z ∧ 3 ^ b ≤ z ∧ inCrossingZone b j (syrOdd z j)
      · have hxs_mem : inPhaseSliceZ r (t + (j : ℤ)) (syrOdd z j) := by
          have h1 := (inPhaseSliceZ_syrOdd_iff_38a r (t + (j : ℤ)) hz.1.1 j).mp
          exact h1 (by simpa using hz.1)
        have hg_val : g j z = divWeight B z * f (z : ZMod (3 ^ b)) * W (syrOdd z j) j (syrValSum z j) := by
          dsimp only [g]; simp only [hz.1, hz.2.1, hz.2.2, and_self, ↓reduceIte]
        rw [hg_val]
        refine (hasSum_ite_eq (syrOdd z j) _).congr_fun fun x => ?_
        dsimp only [hxs]
        by_cases hxe : x = syrOdd z j
        · subst hxe; simp [hz, hxs_mem, hz.1.1]
        · simp [hxe, Ne.symm hxe]
      · have h0 : g j z = 0 := by dsimp only [g]; simp only [hz, ↓reduceIte]
        rw [h0]
        have hfn : (fun x : ℕ => hxs x z) = fun _ => 0 := by
          funext x; dsimp only [hxs]
          split_ifs with h
          · exfalso
            have hzt : inPhaseSliceZ r t z := by
              have h1 := (inPhaseSliceZ_syrOdd_iff_38a r (t + (j : ℤ)) h.2.2.1 j).mpr (h.2.2.2.symm ▸ h.2.1)
              simpa using h1
            have hczz : inCrossingZone b j (syrOdd z j) := h.2.2.2.symm ▸ h.1
            exact hz ⟨hzt, (crossingDepth_eq_of_inCrossingZone h.2.2.1 hczz).1, hczz⟩
          · rfl
        rw [hfn]; exact hasSum_zero
    have hhxs_abs : Summable (fun p : ℕ × ℕ => ‖hxs p.1 p.2‖) := by
      have hswap : Summable (fun p : ℕ × ℕ => ‖hxs p.2 p.1‖) := by
        rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
        refine ⟨fun z => summable_of_ne_finset_zero (s := {syrOdd z j}) fun x hx => by
          have hne : x ≠ syrOdd z j := by simpa using hx
          dsimp only [hxs]; simp [Ne.symm hne], ?_⟩
        refine (hsp.mul_right (Mf * MW)).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun z => ?_
        rw [tsum_eq_single (syrOdd z j) (fun x hne => by dsimp only [hxs]; simp [Ne.symm hne])]
        dsimp only [hxs]
        by_cases h1 : inCrossingZone b j (syrOdd z j) ∧ inPhaseSliceZ r (t + (j : ℤ)) (syrOdd z j) ∧ z % 2 = 1
        · have hzt : inPhaseSliceZ r t z := by
            have := (inPhaseSliceZ_syrOdd_iff_38a r (t + (j : ℤ)) h1.2.2 j).mpr h1.2.1; simpa using this
          simp only [h1.1, h1.2.1, h1.2.2, hzt, and_self, ↓reduceIte, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (divWeight_nonneg B z), mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hf_le _) (hW_bdd j _ _ h1.1) (abs_nonneg _) hMf_pos.le)
            (divWeight_nonneg B z)
        · have hL : (if inCrossingZone b j (syrOdd z j) ∧ inPhaseSliceZ r (t + (j : ℤ)) (syrOdd z j) ∧ z % 2 = 1 ∧ syrOdd z j = syrOdd z j then
              divWeight B z * f (z : ZMod (3 ^ b)) * W (syrOdd z j) j (syrValSum z j) else 0) = 0 := by
            split_ifs with hc
            · exact False.elim (h1 ⟨hc.1, hc.2.1, hc.2.2.1⟩)
            · rfl
          rw [hL, norm_zero]
          by_cases hzt : inPhaseSliceZ r t z
          · simp only [hzt, ↓reduceIte]; exact mul_nonneg (divWeight_nonneg B z) (mul_nonneg hMf_pos.le hMW_nn)
          · simp only [hzt, ↓reduceIte, zero_mul, le_rfl]
      exact (hswap.comp_injective Prod.swap_injective).congr fun ⟨_, _⟩ => rfl
    have hfub_x : (∑' z : ℕ, g j z) = ∑' x : ℕ, ∑' z : ℕ, hxs x z := by
      have h1 : (∑' z : ℕ, g j z) = ∑' z : ℕ, ∑' x : ℕ, hxs x z := tsum_congr fun z => (hhxs_eq z).tsum_eq.symm
      rw [h1]
      have hunc : Summable (Function.uncurry hxs) := hhxs_abs.of_norm.congr fun ⟨_, _⟩ => rfl
      exact Summable.tsum_comm' hunc
        (fun x => ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hhxs_abs).1 x |>.of_norm)
        (fun z => (hhxs_eq z).summable)
    have hfx_le : ∀ x : ℕ, |∑' z : ℕ, hxs x z| ≤
        if inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
          ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0 := by
      intro x
      by_cases hx : inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x
      · simp only [hx.1, hx.2, and_self, ↓reduceIte]
        have hfib_sum : Summable (fun z : ℕ => if z % 2 = 1 ∧ syrOdd z j = x then divWeight B z else 0) :=
          (divWeight_backward_fiber_hasSum B (inPhaseSliceZ_inDivComp hr hx.2) j).summable
        let hs_z : ℕ → ℕ → ℝ := fun s z =>
          if z % 2 = 1 ∧ syrOdd z j = x ∧ syrValSum z j = s then
            divWeight B z * f (z : ZMod (3 ^ b)) * W x j s else 0
        have hsz_abs : Summable (fun p : ℕ × ℕ => ‖hs_z p.1 p.2‖) := by
          have hswap : Summable (fun p : ℕ × ℕ => ‖hs_z p.2 p.1‖) := by
            rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
            refine ⟨fun z => summable_of_ne_finset_zero (s := {syrValSum z j}) fun s hs => by
              have hne : s ≠ syrValSum z j := by simpa using hs
              dsimp only [hs_z]; simp [Ne.symm hne], ?_⟩
            refine (hfib_sum.mul_right (Mf * MW)).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun z => ?_
            rw [tsum_eq_single (syrValSum z j) (fun s hne => by dsimp only [hs_z]; simp [Ne.symm hne])]
            dsimp only [hs_z]
            by_cases hz : z % 2 = 1 ∧ syrOdd z j = x
            · simp only [hz.1, hz.2, and_self, ↓reduceIte, Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (divWeight_nonneg B z), mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul (hf_le _) (hW_bdd j x _ hx.1) (abs_nonneg _) hMf_pos.le)
                (divWeight_nonneg B z)
            · have hL : (if z % 2 = 1 ∧ syrOdd z j = x ∧ syrValSum z j = syrValSum z j then
                  divWeight B z * f (z : ZMod (3 ^ b)) * W x j (syrValSum z j) else 0) = 0 := by
                split_ifs with hc
                · exact False.elim (hz ⟨hc.1, hc.2.1⟩)
                · rfl
              rw [hL]; simp only [hz, ↓reduceIte, norm_zero, zero_mul, le_rfl]
          exact (hswap.comp_injective Prod.swap_injective).congr fun ⟨_, _⟩ => rfl
        have hts_eq : (∑' z : ℕ, hxs x z) = ∑' s : ℕ, ∑' z : ℕ, hs_z s z := by
          have h1 : (∑' z : ℕ, hxs x z) = ∑' z : ℕ, ∑' s : ℕ, hs_z s z := by
            refine tsum_congr fun z => ?_
            rw [tsum_eq_single (syrValSum z j) (fun s hne => by dsimp only [hs_z]; simp [Ne.symm hne])]
            dsimp only [hxs, hs_z]
            simp [hx]
          rw [h1]
          have hunc : Summable (Function.uncurry hs_z) := hsz_abs.of_norm.congr fun ⟨_, _⟩ => rfl
          exact Summable.tsum_comm' hunc
            (fun s => ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hsz_abs).1 s |>.of_norm)
            (fun z => summable_of_ne_finset_zero (s := {syrValSum z j}) fun s hs => by
              have hne : s ≠ syrValSum z j := by simpa using hs
              dsimp only [hs_z]; simp [Ne.symm hne])
        have hshell_val : ∀ s : ℕ, (∑' z : ℕ, hs_z s z) =
            divWeight B x * W x j s * syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b))) := by
          intro s
          have hsh := (syrStepOpShell_hasSum b j s f hx.1.1).mul_left (divWeight B x * W x j s)
          rw [← hsh.tsum_eq]
          refine tsum_congr fun z => ?_
          dsimp only [hs_z]
          split_ifs with hz
          · rw [divWeight_iter B hz.1 j, hz.2.1, hz.2.2]; ring
          · ring
        rw [hts_eq]
        simp_rw [hshell_val]
        have hs_sum_wx : Summable (fun s : ℕ =>
            ‖divWeight B x * W x j s * syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))‖) := by
          refine (hsum_s j x).of_nonneg_of_le (fun _ => norm_nonneg _) fun s => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (divWeight_nonneg B x)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (divWeight_le_inv B x) (abs_nonneg _)) (abs_nonneg _)
        calc |∑' s : ℕ, divWeight B x * W x j s * syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|
            ≤ ∑' s : ℕ, ‖divWeight B x * W x j s * syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))‖ := by
              simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_sum_wx
          _ ≤ ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| := by
              refine hs_sum_wx.tsum_le_tsum (fun s => ?_) (hsum_s j x)
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (divWeight_nonneg B x)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (divWeight_le_inv B x) (abs_nonneg _)) (abs_nonneg _)
      · simp only [hx, ↓reduceIte]
        have h0 : (fun z : ℕ => hxs x z) = fun _ => 0 := by
          funext z; dsimp only [hxs]
          have hnot : ¬ (inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x ∧ z % 2 = 1 ∧ syrOdd z j = x) :=
            fun ⟨a, c, _, _⟩ => hx ⟨a, c⟩
          simp only [hnot, ↓reduceIte]
        rw [h0, tsum_zero, abs_zero]
    have hsum_rhs_x : Summable (fun x : ℕ => if inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
        ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0) :=
      (hsum_x j).of_nonneg_of_le
        (fun x => by by_cases h : inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x
                     · simp only [h.1, h.2, and_self, ↓reduceIte]; exact tsum_nonneg fun _ => by positivity
                     · simp only [h, ↓reduceIte, le_rfl])
        (fun x => by by_cases h : inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x
                     · simp only [h.1, h.2, and_self, ↓reduceIte, le_rfl]
                     · simp only [h, ↓reduceIte]
                       by_cases h1 : inCrossingZone b j x
                       · simp only [h1, ↓reduceIte]; exact tsum_nonneg fun _ => by positivity
                       · simp only [h1, ↓reduceIte, le_rfl])
    have hsum_lhs_x : Summable (fun x : ℕ => ‖∑' z : ℕ, hxs x z‖) :=
      hsum_rhs_x.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => by simpa [Real.norm_eq_abs] using hfx_le x)
    rw [hfub_x]
    calc |∑' x : ℕ, ∑' z : ℕ, hxs x z|
        ≤ ∑' x : ℕ, ‖∑' z : ℕ, hxs x z‖ := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_lhs_x
      _ ≤ ∑' x : ℕ, if inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
          ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0 :=
        hsum_lhs_x.tsum_le_tsum (fun x => by simpa [Real.norm_eq_abs] using hfx_le x) hsum_rhs_x
  have hsum_rhs_j : Summable (fun j : ℕ => ∑' x : ℕ,
      if inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
        ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0) :=
    hsum_j.of_nonneg_of_le
      (fun j => tsum_nonneg fun x => by
        by_cases h : inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x
        · simp only [h.1, h.2, and_self, ↓reduceIte]; exact tsum_nonneg fun _ => by positivity
        · simp only [h, ↓reduceIte, le_rfl])
      (fun j => by
        have hx_sub : Summable (fun x : ℕ => if inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
            ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0) :=
          (hsum_x j).of_nonneg_of_le
            (fun x => by by_cases h : inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x
                         · simp only [h.1, h.2, and_self, ↓reduceIte]; exact tsum_nonneg fun _ => by positivity
                         · simp only [h, ↓reduceIte, le_rfl])
            (fun x => by by_cases h : inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x
                         · simp only [h.1, h.2, and_self, ↓reduceIte, le_rfl]
                         · simp only [h, ↓reduceIte]
                           by_cases h1 : inCrossingZone b j x
                           · simp only [h1, ↓reduceIte]; exact tsum_nonneg fun _ => by positivity
                           · simp only [h1, ↓reduceIte, le_rfl])
        exact hx_sub.tsum_le_tsum (fun x => by
          by_cases h : inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x
          · simp only [h.1, h.2, and_self, ↓reduceIte, le_rfl]
          · simp only [h, ↓reduceIte]
            by_cases h1 : inCrossingZone b j x
            · simp only [h1, ↓reduceIte]; exact tsum_nonneg fun _ => by positivity
            · simp only [h1, ↓reduceIte, le_rfl]) (hsum_x j))
  have hsum_lhs_j : Summable (fun j : ℕ => ‖∑' z : ℕ, g j z‖) :=
    hsum_rhs_j.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by simpa [Real.norm_eq_abs] using hgj_le j)
  rw [hfub_j]
  calc |∑' j : ℕ, ∑' z : ℕ, g j z|
      ≤ ∑' j : ℕ, ‖∑' z : ℕ, g j z‖ := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_lhs_j
    _ ≤ ∑' j : ℕ, ∑' x : ℕ,
        if inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
          ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0 :=
      hsum_lhs_j.tsum_le_tsum (fun j => by simpa [Real.norm_eq_abs] using hgj_le j) hsum_rhs_j

/-- Summing the crossing-tail bound over ANY finite set of phases `F : Finset ℤ` is bounded by `C`
(using disjointness of phase slices `S_{t + j}`). -/
private theorem finset_sum_crossing_tail_weighted_le_38a
    {B : DivComp} {r : ℕ} (hr : inDivComp B r)
    (b : ℕ) (f : ZMod (3 ^ b) → ℝ)
    (W : ℕ → ℕ → ℕ → ℝ) (C : ℝ)
    (hsum_x : ∀ j : ℕ, Summable (fun x : ℕ =>
      if inCrossingZone b j x then
        ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|
      else 0))
    (hsum_j : Summable (fun j : ℕ => ∑' x : ℕ,
      if inCrossingZone b j x then
        ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|
      else 0))
    (htot_le : (∑' j : ℕ, ∑' x : ℕ, if inCrossingZone b j x then
        ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|
      else 0) ≤ C)
    (F : Finset ℤ) :
    ∑ t ∈ F, (∑' j : ℕ, ∑' x : ℕ,
      if inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
        ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|
      else 0) ≤ C := by
  have htx_sub : ∀ (t : ℤ) (j : ℕ), Summable (fun x : ℕ =>
      if inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
        ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0) :=
    fun t j => (hsum_x j).of_nonneg_of_le
      (fun x => by by_cases h : inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x
                   · simp only [h.1, h.2, and_self, ↓reduceIte]; exact tsum_nonneg fun _ => by positivity
                   · simp only [h, ↓reduceIte, le_rfl])
      (fun x => by by_cases h : inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x
                   · simp only [h.1, h.2, and_self, ↓reduceIte, le_rfl]
                   · simp only [h, ↓reduceIte]
                     by_cases h1 : inCrossingZone b j x
                     · simp only [h1, ↓reduceIte]; exact tsum_nonneg fun _ => by positivity
                     · simp only [h1, ↓reduceIte, le_rfl])
  have hts_j : ∀ t : ℤ, Summable (fun j : ℕ => ∑' x : ℕ,
      if inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
        ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0) :=
    fun t => hsum_j.of_nonneg_of_le
      (fun j => tsum_nonneg fun x => by
        by_cases h : inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x
        · simp only [h.1, h.2, and_self, ↓reduceIte]; exact tsum_nonneg fun _ => by positivity
        · simp only [h, ↓reduceIte, le_rfl])
      (fun j => (htx_sub t j).tsum_le_tsum (fun x => by
        by_cases h : inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x
        · simp only [h.1, h.2, and_self, ↓reduceIte, le_rfl]
        · simp only [h, ↓reduceIte]
          by_cases h1 : inCrossingZone b j x
          · simp only [h1, ↓reduceIte]; exact tsum_nonneg fun _ => by positivity
          · simp only [h1, ↓reduceIte, le_rfl]) (hsum_x j))
  rw [← Summable.tsum_finsetSum (fun t _ => hts_j t)]
  have hinner_j : ∀ j : ℕ,
      (∑ t ∈ F, ∑' x : ℕ,
        if inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
          ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0) ≤
      ∑' x : ℕ, if inCrossingZone b j x then
        ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0 := by
    intro j
    rw [← Summable.tsum_finsetSum (fun t _ => htx_sub t j)]
    refine (summable_sum fun t _ => htx_sub t j).tsum_le_tsum (fun x => ?_) (hsum_x j)
    by_cases hcz : inCrossingZone b j x
    · simp only [hcz, true_and, ↓reduceIte]
      by_cases hex : ∃ t ∈ F, inPhaseSliceZ r (t + (j : ℤ)) x
      · rcases hex with ⟨t₀, ht₀, hxt₀⟩
        rw [Finset.sum_eq_single t₀]
        · simp only [hxt₀, ↓reduceIte, le_rfl]
        · intro t _ hne
          have hnot : ¬ inPhaseSliceZ r (t + (j : ℤ)) x := fun h => by
            have := inPhaseSliceZ_unique hr h hxt₀; exact hne (by omega)
          simp only [hnot, ↓reduceIte]
        · intro hnot; exact False.elim (hnot ht₀)
      · push Not at hex
        have h0 : ∑ t ∈ F, (if inPhaseSliceZ r (t + (j : ℤ)) x then
            ∑' s : ℕ, (1 / (x : ℝ)) * |W x j s| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))| else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by simp only [hex t ht, ↓reduceIte]
        rw [h0]; exact tsum_nonneg fun _ => by positivity
    · simp only [hcz, false_and, ↓reduceIte, Finset.sum_const_zero, le_rfl]
  exact ((summable_sum fun t _ => hts_j t).tsum_le_tsum hinner_j hsum_j).trans htot_le

/-- **Summable Phase-Slice Discrepancies (`summable_phase_discrepancy_mod_three_pow`):**
For EVERY divergent component `B : DivComp`, `r ∈ B`, `b : ℕ`, and mean-zero `3^b`-periodic
test `f : ZMod (3 ^ b) → ℝ`, the unnormalized phase-slice discrepancies are summable across
ALL integer phases `t : ℤ`! -/
theorem summable_phase_discrepancy_mod_three_pow (B : DivComp) {r : ℕ} (hr : inDivComp B r)
    (b : ℕ) (f : ZMod (3 ^ b) → ℝ) (hmean : ∑ c : ZMod (3 ^ b), f c = 0) :
    Summable (fun t : ℤ =>
      |∑' z : ℕ, if inPhaseSliceZ r t z then divWeight B z * f (z : ZMod (3 ^ b)) else 0|) := by
  set Mf : ℝ := (∑ c : ZMod (3 ^ b), |f c|) + 1
  have hMf_pos : 0 < Mf := by
    have : 0 ≤ ∑ c : ZMod (3 ^ b), |f c| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hf_le : ∀ c : ZMod (3 ^ b), |f c| ≤ Mf := fun c => by
    have h1 : |f c| ≤ ∑ c' : ZMod (3 ^ b), |f c'| :=
      Finset.single_le_sum (f := fun c' : ZMod (3 ^ b) => |f c'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
    linarith
  obtain ⟨C, _, hmaster⟩ := master_crossing_discrepancy_bound b f hmean
  have hW_one : ∀ x j s : ℕ, |(1 : ℝ)| ≤ 1 + Real.log (x : ℝ) + (s : ℝ) := fun x j s => by
    rw [abs_one]
    have hlog : 0 ≤ Real.log (x : ℝ) := by
      cases x with
      | zero => simp
      | succ k => exact Real.log_nonneg (by exact_mod_cast (Nat.succ_pos k))
    have hs : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    linarith
  obtain ⟨hsum_s, hsum_x, hsum_j, htot_le⟩ := hmaster (fun _ _ _ => (1 : ℝ)) hW_one
  let headTerm : ℤ → ℝ := fun t =>
    ∑ z ∈ Finset.range (3 ^ b), if inPhaseSliceZ r t z then divWeight B z * |f (z : ZMod (3 ^ b))| else 0
  let tailTerm : ℤ → ℝ := fun t =>
    ∑' j : ℕ, ∑' x : ℕ,
      if inCrossingZone b j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
        ∑' s : ℕ, (1 / (x : ℝ)) * |(1 : ℝ)| * |syrStepOpShellMod b j s f (x : ZMod (3 ^ (j + b)))|
      else 0
  have hbound_t : ∀ t : ℤ,
      |∑' z : ℕ, if inPhaseSliceZ r t z then divWeight B z * f (z : ZMod (3 ^ b)) else 0| ≤
        headTerm t + tailTerm t := by
    intro t
    have hsp := (phaseMass_spec B hr t).1.summable
    have hsum_zf : Summable (fun z : ℕ => if inPhaseSliceZ r t z then divWeight B z * f (z : ZMod (3 ^ b)) else 0) := by
      refine (hsp.mul_right Mf).of_norm_bounded fun z => ?_
      rw [Real.norm_eq_abs]
      split_ifs with hz
      · rw [abs_mul, abs_of_nonneg (divWeight_nonneg B z)]
        exact mul_le_mul_of_nonneg_left (hf_le _) (divWeight_nonneg B z)
      · rw [abs_zero, zero_mul]
    have hsum_head : Summable (fun z : ℕ =>
        if inPhaseSliceZ r t z ∧ z < 3 ^ b then divWeight B z * f (z : ZMod (3 ^ b)) else 0) :=
      summable_of_ne_finset_zero (s := Finset.range (3 ^ b)) fun z hz => by
        rw [Finset.mem_range] at hz; simp [hz]
    have hsum_tail : Summable (fun z : ℕ =>
        if inPhaseSliceZ r t z ∧ 3 ^ b ≤ z then divWeight B z * f (z : ZMod (3 ^ b)) else 0) := by
      refine hsum_zf.norm.of_norm_bounded fun z => ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases h : inPhaseSliceZ r t z ∧ 3 ^ b ≤ z <;> simp [h]
    have hsplit : (∑' z : ℕ, if inPhaseSliceZ r t z then divWeight B z * f (z : ZMod (3 ^ b)) else 0) =
        (∑' z : ℕ, if inPhaseSliceZ r t z ∧ z < 3 ^ b then divWeight B z * f (z : ZMod (3 ^ b)) else 0) +
        (∑' z : ℕ, if inPhaseSliceZ r t z ∧ 3 ^ b ≤ z then divWeight B z * f (z : ZMod (3 ^ b)) else 0) := by
      rw [← hsum_head.tsum_add hsum_tail]
      refine tsum_congr fun z => ?_
      by_cases hz : inPhaseSliceZ r t z
      · by_cases hlt : z < 3 ^ b
        · simp [hz, hlt, show ¬ 3 ^ b ≤ z by omega]
        · simp [hz, hlt, show 3 ^ b ≤ z by omega]
      · simp [hz]
    have hhead_le : |∑' z : ℕ, if inPhaseSliceZ r t z ∧ z < 3 ^ b then divWeight B z * f (z : ZMod (3 ^ b)) else 0| ≤
        headTerm t := by
      rw [tsum_eq_sum (s := Finset.range (3 ^ b)) (fun z hz => by rw [Finset.mem_range] at hz; simp [hz])]
      calc |∑ z ∈ Finset.range (3 ^ b), if inPhaseSliceZ r t z ∧ z < 3 ^ b then divWeight B z * f (z : ZMod (3 ^ b)) else 0|
          ≤ ∑ z ∈ Finset.range (3 ^ b), |if inPhaseSliceZ r t z ∧ z < 3 ^ b then divWeight B z * f (z : ZMod (3 ^ b)) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = headTerm t := by
            refine Finset.sum_congr rfl fun z hz => ?_
            rw [Finset.mem_range] at hz
            by_cases hzt : inPhaseSliceZ r t z
            · simp only [hzt, hz, and_self, ↓reduceIte, abs_mul, abs_of_nonneg (divWeight_nonneg B z)]
            · simp [hzt]
    have htail_le : |∑' z : ℕ, if inPhaseSliceZ r t z ∧ 3 ^ b ≤ z then divWeight B z * f (z : ZMod (3 ^ b)) else 0| ≤
        tailTerm t := by
      simpa only [mul_one] using phase_slice_crossing_tail_weighted_bound_38a B hr b f
        (fun _ _ _ => (1 : ℝ)) t 1 zero_le_one (fun _ _ _ _ => by simp) hsum_s hsum_x hsum_j
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hhead_le htail_le)
  refine summable_of_sum_le (fun _ => abs_nonneg _) (c := (3 : ℝ) ^ b * Mf + C) fun F => ?_
  have hsum_head_F : ∑ t ∈ F, headTerm t ≤ (3 : ℝ) ^ b * Mf := by
    dsimp only [headTerm]
    rw [Finset.sum_comm]
    calc ∑ z ∈ Finset.range (3 ^ b), ∑ t ∈ F,
            (if inPhaseSliceZ r t z then divWeight B z * |f (z : ZMod (3 ^ b))| else 0)
        ≤ ∑ _z ∈ Finset.range (3 ^ b), Mf := by
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases hex : ∃ t ∈ F, inPhaseSliceZ r t z
          · rcases hex with ⟨t₀, ht₀, hzt₀⟩
            rw [Finset.sum_eq_single t₀]
            · simp only [hzt₀, ↓reduceIte]
              have hw1 : divWeight B z ≤ 1 := by
                have h1 := divWeight_le_inv B z
                have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by have := hzt₀.1; omega)
                exact h1.trans (div_le_one_of_le₀ hz1 (by positivity))
              calc divWeight B z * |f (z : ZMod (3 ^ b))| ≤ 1 * Mf :=
                    mul_le_mul hw1 (hf_le _) (abs_nonneg _) zero_le_one
                _ = Mf := one_mul Mf
            · intro t _ hne
              have hnot : ¬ inPhaseSliceZ r t z := fun h => hne (inPhaseSliceZ_unique hr h hzt₀)
              simp [hnot]
            · intro hnot; exact False.elim (hnot ht₀)
          · push Not at hex
            have h0 : ∑ t ∈ F, (if inPhaseSliceZ r t z then divWeight B z * |f (z : ZMod (3 ^ b))| else 0) = 0 :=
              Finset.sum_eq_zero fun t ht => by simp [hex t ht]
            rw [h0]; exact hMf_pos.le
      _ = (3 : ℝ) ^ b * Mf := by simp
  have hsum_tail_F : ∑ t ∈ F, tailTerm t ≤ C :=
    finset_sum_crossing_tail_weighted_le_38a hr b f (fun _ _ _ => (1 : ℝ)) C hsum_x hsum_j htot_le F
  calc ∑ t ∈ F, |∑' z : ℕ, if inPhaseSliceZ r t z then divWeight B z * f (z : ZMod (3 ^ b)) else 0|
      ≤ ∑ t ∈ F, (headTerm t + tailTerm t) := Finset.sum_le_sum fun t _ => hbound_t t
    _ = (∑ t ∈ F, headTerm t) + ∑ t ∈ F, tailTerm t := Finset.sum_add_distrib
    _ ≤ (3 : ℝ) ^ b * Mf + C := add_le_add hsum_head_F hsum_tail_F

/-- **Pillar 1.1 — Negative-Time `3^m` Haar Equidistribution (`negative_time_mod_three_pow_haar_equidistribution`):**
For EVERY divergent component `B : DivComp`, `r ∈ B`, modulus `3^m` (`m ≥ 1`), and residue `c : ℕ`:
1. Unnormalized discrepancies across ALL integer phases `t : ℤ` are summable,
2. Unnormalized slice mass `P_B(-k, c mod 3^m) → F_B / 3^m` as `k → ∞`,
3. Normalized slice probability `μ_{-k}(c mod 3^m) → 1 / 3^m` as `k → ∞`. -/
theorem negative_time_mod_three_pow_haar_equidistribution (B : DivComp) {r : ℕ} (hr : inDivComp B r)
    {m : ℕ} (_hm : 1 ≤ m) (c : ℕ) :
    Summable (fun t : ℤ =>
      |(∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % 3 ^ m = c % 3 ^ m then divWeight B x else 0) -
        phaseMass B r t / (3 : ℝ) ^ m|) ∧
    Tendsto (fun k : ℕ =>
      ∑' x : ℕ, if inPhaseSliceZ r (-(k : ℤ)) x ∧ x % 3 ^ m = c % 3 ^ m then divWeight B x else 0)
      atTop (nhds (divFlux B / (3 : ℝ) ^ m)) ∧
    Tendsto (fun k : ℕ =>
      ∑' x : ℕ, if inPhaseSliceZ r (-(k : ℤ)) x ∧ x % 3 ^ m = c % 3 ^ m then muWeight B r (-(k : ℤ)) x else 0)
      atTop (nhds (1 / (3 : ℝ) ^ m)) := by
  let f : ZMod (3 ^ m) → ℝ := fun z => (if z = (c : ZMod (3 ^ m)) then (1 : ℝ) else 0) - 1 / (3 : ℝ) ^ m
  have hmean : ∑ z : ZMod (3 ^ m), f z = 0 := by
    dsimp only [f]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ (c : ZMod (3 ^ m)),
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    simp only [Finset.mem_univ, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
    have h3 : (3 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h3]; ring
  have hdisc_eq : ∀ t : ℤ,
      (∑' x : ℕ, if inPhaseSliceZ r t x then divWeight B x * f (x : ZMod (3 ^ m)) else 0) =
      (∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % 3 ^ m = c % 3 ^ m then divWeight B x else 0) -
        phaseMass B r t / (3 : ℝ) ^ m := by
    intro t
    have hsp := phaseMass_spec B hr t
    have hs1 : Summable (fun x : ℕ => if inPhaseSliceZ r t x ∧ x % 3 ^ m = c % 3 ^ m then divWeight B x else 0) :=
      hsp.1.summable.of_nonneg_of_le
        (fun x => by split_ifs <;> [exact divWeight_nonneg B x; exact le_rfl])
        (fun x => by
          by_cases h : inPhaseSliceZ r t x ∧ x % 3 ^ m = c % 3 ^ m
          · simp [h]
          · simp only [h, ↓reduceIte]; split_ifs <;> [exact divWeight_nonneg B x; exact le_rfl])
    have hs2 : Summable (fun x : ℕ => if inPhaseSliceZ r t x then divWeight B x / (3 : ℝ) ^ m else 0) := by
      refine (hsp.1.summable.div_const ((3 : ℝ) ^ m)).congr fun x => by split_ifs <;> simp
    have h2eq : (∑' x : ℕ, if inPhaseSliceZ r t x then divWeight B x / (3 : ℝ) ^ m else 0) =
        phaseMass B r t / (3 : ℝ) ^ m := by
      rw [← hsp.1.tsum_eq, ← tsum_div_const]
      refine tsum_congr fun x => by split_ifs <;> simp
    rw [← h2eq, ← hs1.tsum_sub hs2]
    refine tsum_congr fun x => ?_
    have hiff : (x : ZMod (3 ^ m)) = (c : ZMod (3 ^ m)) ↔ x % 3 ^ m = c % 3 ^ m :=
      ZMod.natCast_eq_natCast_iff x c (3 ^ m)
    dsimp only [f]
    by_cases hx : inPhaseSliceZ r t x
    · by_cases hmod : x % 3 ^ m = c % 3 ^ m
      · simp [hx, hmod, hiff.mpr hmod]; ring
      · simp [hx, hmod, hiff.not.mpr hmod]; ring
    · simp [hx]
  have hsum_disc : Summable (fun t : ℤ =>
      |(∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % 3 ^ m = c % 3 ^ m then divWeight B x else 0) -
        phaseMass B r t / (3 : ℝ) ^ m|) := by
    simpa only [hdisc_eq] using summable_phase_discrepancy_mod_three_pow B hr m f hmean
  -- As `k → ∞`, the discrepancy at `t = -k` tends to `0`!
  have hneg_inj : Function.Injective (fun k : ℕ => -(k : ℤ)) := fun a b h => by dsimp only at h; omega
  have hsum_neg : Summable (fun k : ℕ =>
      |(∑' x : ℕ, if inPhaseSliceZ r (-(k : ℤ)) x ∧ x % 3 ^ m = c % 3 ^ m then divWeight B x else 0) -
        phaseMass B r (-(k : ℤ)) / (3 : ℝ) ^ m|) :=
    hsum_disc.comp_injective hneg_inj
  have hdiff_zero : Tendsto (fun k : ℕ =>
      (∑' x : ℕ, if inPhaseSliceZ r (-(k : ℤ)) x ∧ x % 3 ^ m = c % 3 ^ m then divWeight B x else 0) -
        phaseMass B r (-(k : ℤ)) / (3 : ℝ) ^ m) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Real.norm_eq_abs] using hsum_neg.tendsto_atTop_zero)
  have hP_lim := phaseMass_neg_tendsto_divFlux B hr
  have hunnorm : Tendsto (fun k : ℕ =>
      ∑' x : ℕ, if inPhaseSliceZ r (-(k : ℤ)) x ∧ x % 3 ^ m = c % 3 ^ m then divWeight B x else 0)
      atTop (nhds (divFlux B / (3 : ℝ) ^ m)) := by
    have h1 := hdiff_zero.add (hP_lim.div_const ((3 : ℝ) ^ m))
    rw [zero_add] at h1
    exact h1.congr fun k => by ring
  have hnorm : Tendsto (fun k : ℕ =>
      ∑' x : ℕ, if inPhaseSliceZ r (-(k : ℤ)) x ∧ x % 3 ^ m = c % 3 ^ m then muWeight B r (-(k : ℤ)) x else 0)
      atTop (nhds (1 / (3 : ℝ) ^ m)) := by
    have hq := hunnorm.div hP_lim (divFlux_pos B).ne'
    have hval : divFlux B / (3 : ℝ) ^ m / divFlux B = 1 / (3 : ℝ) ^ m := by
      field_simp [(divFlux_pos B).ne', show (3 : ℝ) ^ m ≠ 0 by positivity]
    rw [hval] at hq
    refine hq.congr fun k => ?_
    change (∑' x : ℕ, if inPhaseSliceZ r (-(k : ℤ)) x ∧ x % 3 ^ m = c % 3 ^ m then divWeight B x else 0) /
        phaseMass B r (-(k : ℤ)) = _
    rw [← tsum_div_const]
    refine tsum_congr fun x => ?_
    unfold muWeight
    by_cases h : inPhaseSliceZ r (-(k : ℤ)) x ∧ x % 3 ^ m = c % 3 ^ m
    · simp [h]
    · simp [h]
  exact ⟨hsum_disc, hunnorm, hnorm⟩

/-! #### Exact `a`-step dyadic lift `liftModTwoThree` for `(2^a * 3^b)` Haar Equidistribution -/

private theorem backOffset_append_singleton_38a (u : List ℕ) (e : ℕ) :
    backOffset (u ++ [e]) = 3 ^ u.length + 2 ^ e * backOffset u := by
  induction u with
  | nil => simp [backOffset_nil, backOffset_cons]
  | cons a u ih =>
    rw [List.cons_append, backOffset_cons, List.length_cons, List.sum_append, List.sum_singleton,
      ih, backOffset_cons, pow_succ', pow_add]
    ring

private theorem backOffset_odd_of_mem_wordShell_38a {m s : ℕ} (hm : 1 ≤ m) {w : List ℕ}
    (hw : w ∈ wordShell m s) : backOffset w % 2 = 1 := by
  rcases mem_wordShell.mp hw with ⟨hlen, hpos, _⟩
  induction m generalizing w s with
  | zero => omega
  | succ m ih =>
    cases w with
    | nil => simp at hlen
    | cons e w' =>
      cases m with
      | zero =>
        have hw' : w' = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
        subst hw'; simp [backOffset_cons, backOffset_nil]
      | succ m' =>
        have hw'_mem : w' ∈ wordShell (m' + 1) w'.sum :=
          mem_wordShell.mpr ⟨by simpa using hlen, fun a ha => hpos a (List.mem_cons_of_mem e ha), rfl⟩
        have hodd := ih (by omega) hw'_mem (by simpa using hlen) (fun a ha => hpos a (List.mem_cons_of_mem e ha))
        have hw'_sum_pos : 1 ≤ w'.sum := by
          cases w' with
          | nil => simp at hlen
          | cons e' w'' =>
            have := hpos e' (List.mem_cons_of_mem e List.mem_cons_self)
            simp; omega
        have h2pow_even : (2 ^ w'.sum) % 2 = 0 := by
          obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w'.sum ≠ 0)
          rw [ht, pow_succ']; exact Nat.mul_mod_right 2 _
        rw [backOffset_cons]; omega

/-- Generalized dyadic word probability identity:
for all `1 ≤ k ≤ m` and every odd `c`,
`∑'_s (1/2)^s * #{w ∈ wordShell m s | 2^k ∣ 3^m * c + backOffset w} = 1 / 2^{k - 1}`. -/
private theorem wordShell_two_pow_prob_hasSum_38a :
    ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, k ≤ m → ∀ c : ℕ, c % 2 = 1 →
      HasSum (fun s : ℕ => (1 / 2 : ℝ) ^ s *
          (((wordShell m s).filter (fun w => 2 ^ k ∣ 3 ^ m * c + backOffset w)).card : ℝ))
        (1 / (2 : ℝ) ^ (k - 1)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk1 m hkm c hc
    by_cases hk_one : k = 1
    · subst hk_one
      simp only [Nat.sub_self, pow_zero, div_one]
      refine (shellProb_hasSum_one m).congr_fun fun s => ?_
      unfold shellProb
      congr 2
      have hfilt : (wordShell m s).filter (fun w => 2 ^ 1 ∣ 3 ^ m * c + backOffset w) = wordShell m s := by
        ext w; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hw
        have hbo := backOffset_odd_of_mem_wordShell_38a hkm hw
        have h3m : (3 ^ m) % 2 = 1 := by
          clear hbo hw hkm; induction m with
          | zero => simp
          | succ n ihn => rw [pow_succ, Nat.mul_mod, ihn]
        have h3c : (3 ^ m * c) % 2 = 1 := by rw [Nat.mul_mod, h3m, hc]
        rw [pow_one]; omega
      rw [hfilt]
    · -- `k ≥ 2`, write `m = m' + 1` (`m' ≥ k - 1 ≥ 1`) and split `w = u ++ [e]` (`u ∈ wordShell m' s'`, `e ≥ 1`)!
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hm'1 : 1 ≤ m' := by omega
      set v := twoVal (3 * c + 1)
      have hv_spec := twoVal_spec_38a (Nat.succ_pos (3 * c))
      set c₁ := (3 * c + 1) / 2 ^ v
      have hc₁_odd : c₁ % 2 = 1 := hv_spec.2
      have h3c1 : 2 ^ v * c₁ = 3 * c + 1 := hv_spec.1
      have hv1 : 1 ≤ v := syrVal_pos_38a hc
      -- Rewrite each `s` count via `wordShell (m' + 1) s = biUnion over e ∈ [1, s] of (wordShell m' (s - e)).image (· ++ [e])`
      have hcard_split : ∀ s : ℕ,
          (((wordShell (m' + 1) s).filter (fun w => 2 ^ k ∣ 3 ^ (m' + 1) * c + backOffset w)).card : ℝ) =
          ∑ e ∈ Finset.Icc 1 s,
            (((wordShell m' (s - e)).filter (fun u =>
              2 ^ k ∣ 3 ^ m' * (2 ^ v * c₁) + 2 ^ e * backOffset u)).card : ℝ) := by
        intro s
        have h1 : ∀ P : List ℕ → Prop, [DecidablePred P] →
            ((wordShell (m' + 1) s).filter P).card =
            ∑ e ∈ Finset.Icc 1 s, ((wordShell m' (s - e)).filter (fun u => P (u ++ [e]))).card := by
          intro P _
          have hsum := wordShell_sum_append (α := ℕ) m' 1 s (fun w => if P w then 1 else 0)
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one] at hsum
          rw [hsum]
          -- Reindex `s₁ ∈ range (s + 1)` by `e = s - s₁ ∈ Icc 1 s` (since `wordShell 1 0 = ∅`, `wordShell 1 e = {[e]}`)
          have hws1 : ∀ e : ℕ, wordShell 1 e = if 1 ≤ e then {[e]} else ∅ := fun e => by
            ext w; simp only [mem_wordShell]
            split_ifs with he
            · simp only [Finset.mem_singleton]
              constructor
              · rintro ⟨hl, _, hsm⟩
                cases w with
                | nil => simp at hl
                | cons a w' =>
                  have hw' : w' = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
                  subst hw'; simp at hsm; simp [hsm]
              · rintro rfl; exact ⟨rfl, fun a ha => by simp at ha; omega, by simp⟩
            · simp only [Finset.notMem_empty, iff_false]
              rintro ⟨hl, hpos, hsm⟩
              cases w with
              | nil => simp at hl
              | cons a w' =>
                have := hpos a List.mem_cons_self; simp at hsm; omega
          have hrew : ∑ s₁ ∈ Finset.range (s + 1), ∑ u ∈ wordShell m' s₁, ∑ v' ∈ wordShell 1 (s - s₁),
                (if P (u ++ v') then 1 else 0) =
              ∑ s₁ ∈ Finset.range s, ∑ u ∈ wordShell m' s₁, (if P (u ++ [s - s₁]) then 1 else 0) := by
            rw [Finset.sum_range_succ, Nat.sub_self, hws1 0]
            simp only [show ¬ 1 ≤ 0 by decide, ↓reduceIte, Finset.sum_empty, Finset.sum_const_zero, add_zero]
            refine Finset.sum_congr rfl fun s₁ hs₁ => Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mem_range] at hs₁
            rw [hws1 (s - s₁), ite_eq_left (by omega), Finset.sum_singleton]
          rw [hrew]
          refine Finset.sum_bij (fun s₁ _ => s - s₁)
            (fun s₁ hs₁ => Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hs₁; omega))
            (fun a ha b hb h => by rw [Finset.mem_range] at ha hb; omega)
            (fun e he => ⟨s - e, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at he; omega), by rw [Finset.mem_Icc] at he; omega⟩)
            (fun s₁ hs₁ => by
              rw [Finset.mem_range] at hs₁
              rw [show s - (s - s₁) = s₁ by omega]
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one])
        have hnat := h1 (fun w => 2 ^ k ∣ 3 ^ (m' + 1) * c + backOffset w)
        rw [hnat, Nat.cast_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        congr 2; ext u; simp only [Finset.mem_filter, and_congr_right_iff]
        intro _
        rw [backOffset_append_singleton_38a]
        have heq_num : 3 ^ (m' + 1) * c + (3 ^ u.length + 2 ^ e * backOffset u) =
            3 ^ m' * (2 ^ v * c₁) + 2 ^ e * backOffset u := by
          have hu_len : u.length = m' := by
            --Wait: `u ∈ wordShell m' (s - e)` is available!
            exact (mem_wordShell.mp ‹_›).1
          rw [hu_len, h3c1, pow_succ']; ring
        rw [heq_num]
      by_cases hv_lt : v < k
      · -- Case 1: `v < k`: `2^k ∣ 3^{m'} 2^v c₁ + 2^e backOffset u` iff `e = v ∧ 2^{k - v} ∣ 3^{m'} c₁ + backOffset u`!
        have hcond : ∀ s e : ℕ, ∀ u ∈ wordShell m' (s - e),
            (2 ^ k ∣ 3 ^ m' * (2 ^ v * c₁) + 2 ^ e * backOffset u) ↔
              e = v ∧ 2 ^ (k - v) ∣ 3 ^ m' * c₁ + backOffset u := by
          intro s e u hu
          have hbo : backOffset u % 2 = 1 := backOffset_odd_of_mem_wordShell_38a hm'1 hu
          have h3m_odd : (3 ^ m') % 2 = 1 := by
            have hall : ∀ n : ℕ, (3 ^ n) % 2 = 1 := fun n => by
              induction n with
              | zero => simp
              | succ n ihn => rw [pow_succ, Nat.mul_mod, ihn]
            exact hall m'
          have hA_odd : (3 ^ m' * c₁) % 2 = 1 := by rw [Nat.mul_mod, h3m_odd, hc₁_odd]
          have hsplit_k : 2 ^ k = 2 ^ v * 2 ^ (k - v) := by rw [← pow_add, Nat.add_sub_of_le hv_lt.le]
          constructor
          · intro hdvd
            have he_eq : e = v := by
              by_contra hne
              rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
              · have hd2 : 2 ^ (e + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
                have hd_sum : 2 ^ (e + 1) ∣ 3 ^ m' * (2 ^ v * c₁) + 2 ^ e * backOffset u := hd2.trans hdvd
                have hd_left : 2 ^ (e + 1) ∣ 3 ^ m' * (2 ^ v * c₁) := by
                  have : 2 ^ (e + 1) ∣ 2 ^ v := Nat.pow_dvd_pow 2 (by omega)
                  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left this c₁) (3 ^ m')
                have hd_right : 2 ^ (e + 1) ∣ 2 ^ e * backOffset u := (Nat.dvd_add_right hd_left).mp hd_sum
                rw [pow_succ] at hd_right
                have hd2_bo : 2 ∣ backOffset u := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ e)).mp hd_right
                omega
              · have hd2 : 2 ^ (v + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
                have hd_sum : 2 ^ (v + 1) ∣ 3 ^ m' * (2 ^ v * c₁) + 2 ^ e * backOffset u := hd2.trans hdvd
                have hd_right : 2 ^ (v + 1) ∣ 2 ^ e * backOffset u :=
                  dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _
                have hd_left : 2 ^ (v + 1) ∣ 3 ^ m' * (2 ^ v * c₁) := (Nat.dvd_add_left hd_right).mp hd_sum
                have hrew : 3 ^ m' * (2 ^ v * c₁) = 2 ^ v * (3 ^ m' * c₁) := by ring
                rw [hrew, pow_succ] at hd_left
                have hd2_A : 2 ∣ 3 ^ m' * c₁ := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ v)).mp hd_left
                omega
            subst he_eq
            refine ⟨rfl, ?_⟩
            have hrew : 3 ^ m' * (2 ^ v * c₁) + 2 ^ v * backOffset u = 2 ^ v * (3 ^ m' * c₁ + backOffset u) := by ring
            rw [hrew, hsplit_k] at hdvd
            exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ v)).mp hdvd
          · rintro ⟨rfl, hd⟩
            rw [hsplit_k, show 3 ^ m' * (2 ^ v * c₁) + 2 ^ v * backOffset u =
              2 ^ v * (3 ^ m' * c₁ + backOffset u) by ring]
            exact Nat.mul_dvd_mul_left (2 ^ v) hd
        have hih := (ih (k - v) (by omega) (by omega) m' (by omega) c₁ hc₁_odd).mul_left ((1 / 2 : ℝ) ^ v)
        have hrhs : (1 / 2 : ℝ) ^ v * (1 / (2 : ℝ) ^ (k - v - 1)) = 1 / (2 : ℝ) ^ (k - 1) := by
          rw [one_div_pow, one_div_mul_one_div, ← pow_add]; congr 2; omega
        rw [hrhs] at hih
        have hinj : Function.Injective (fun s' : ℕ => s' + v) := fun a b h => by dsimp only at h; omega
        refine (hinj.hasSum_iff ?_).mp ?_
        · intro s hs
          have hslt : s < v := by
            by_contra hge; exact hs ⟨s - v, by dsimp only; omega⟩
          rw [hcard_split s]
          have h0 : ∑ e ∈ Finset.Icc 1 s,
              (((wordShell m' (s - e)).filter (fun u => 2 ^ k ∣ 3 ^ m' * (2 ^ v * c₁) + 2 ^ e * backOffset u)).card : ℝ) = 0 :=
            Finset.sum_eq_zero fun e he => by
              have hne : e ≠ v := by rw [Finset.mem_Icc] at he; omega
              have hemp : (wordShell m' (s - e)).filter (fun u => 2 ^ k ∣ 3 ^ m' * (2 ^ v * c₁) + 2 ^ e * backOffset u) = ∅ := by
                ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                intro hu hd; exact hne ((hcond s e u hu).mp hd).1
              simp [hemp]
          rw [h0, mul_zero]
        · refine hih.congr_fun fun s' => ?_
          dsimp only [Function.comp_apply]
          rw [hcard_split (s' + v)]
          rw [Finset.sum_eq_single v]
          · have hfilt : (wordShell m' (s' + v - v)).filter (fun u => 2 ^ k ∣ 3 ^ m' * (2 ^ v * c₁) + 2 ^ v * backOffset u) =
                (wordShell m' s').filter (fun u => 2 ^ (k - v) ∣ 3 ^ m' * c₁ + backOffset u) := by
              ext u; simp only [Nat.add_sub_cancel, Finset.mem_filter, and_congr_right_iff]
              intro hu
              simpa using hcond (s' + v) v u (by simpa using hu)
            rw [hfilt, pow_add]; ring
          · intro e _ hne
            have hemp : (wordShell m' (s' + v - e)).filter (fun u => 2 ^ k ∣ 3 ^ m' * (2 ^ v * c₁) + 2 ^ e * backOffset u) = ∅ := by
              ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro hu hd; exact hne ((hcond (s' + v) e u hu).mp hd).1
            simp [hemp]
          · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨hv1, by omega⟩))
      · -- Case 2: `k ≤ v`: `2^k ∣ 3^{m'} 2^v c₁ + 2^e backOffset u` iff `k ≤ e` (independent of `u`!)
        have hkv : k ≤ v := by omega
        have hcond : ∀ s e : ℕ, ∀ u ∈ wordShell m' (s - e),
            (2 ^ k ∣ 3 ^ m' * (2 ^ v * c₁) + 2 ^ e * backOffset u) ↔ k ≤ e := by
          intro s e u hu
          have hbo : backOffset u % 2 = 1 := backOffset_odd_of_mem_wordShell_38a hm'1 hu
          have hd_left : 2 ^ k ∣ 3 ^ m' * (2 ^ v * c₁) :=
            dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hkv) c₁) _
          rw [Nat.dvd_add_right hd_left]
          constructor
          · intro hd
            by_contra hlt
            have hd2 : 2 ^ (e + 1) ∣ 2 ^ e * backOffset u := (Nat.pow_dvd_pow 2 (by omega)).trans hd
            rw [pow_succ] at hd2
            have : 2 ∣ backOffset u := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ e)).mp hd2
            omega
          · intro hke; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hke) _
        -- Convolution of `(1_{e ≥ k} * 2^{-e})` and `shellProb m'` has sum `2^{-(k-1)} * 1 = 2^{-(k-1)}`!
        have htail_e : HasSum (fun e : ℕ => if k ≤ e then (1 / 2 : ℝ) ^ e else 0) (1 / (2 : ℝ) ^ (k - 1)) := by
          have hgeom := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((1 / 2 : ℝ) ^ k)
          have hrhs : (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ)⁻¹ = 1 / (2 : ℝ) ^ (k - 1) := by
            have hk_eq : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk_eq]
            rw [pow_succ, one_div_pow]; ring
          rw [hrhs] at hgeom
          have hinj : Function.Injective (fun j : ℕ => k + j) := fun a b h => by dsimp only at h; omega
          refine (hinj.hasSum_iff ?_).mp ?_
          · intro e he
            have : ¬ k ≤ e := fun h => he ⟨e - k, by dsimp only; omega⟩
            simp [this]
          · refine hgeom.congr_fun fun j => by
              dsimp only [Function.comp_apply]
              rw [ite_eq_left (Nat.le_add_right k j), pow_add]
        have hconv := hasSum_sum_range_mul_of_summable_norm htail_e.summable.norm (shellProb_hasSum_one m').summable.norm
        rw [htail_e.tsum_eq, (shellProb_hasSum_one m').tsum_eq, mul_one] at hconv
        refine hconv.congr_fun fun s => ?_
        rw [hcard_split s, Finset.mul_sum]
        have hrew : ∑ e ∈ Finset.range (s + 1), (if k ≤ e then (1 / 2 : ℝ) ^ e else 0) * shellProb m' (s - e) =
            ∑ e ∈ Finset.Icc 1 s, (if k ≤ e then (1 / 2 : ℝ) ^ e else 0) * shellProb m' (s - e) := by
          rw [Finset.sum_range_succ']
          have h0 : ¬ k ≤ 0 := by omega
          simp only [h0, ↓reduceIte, zero_mul, add_zero]
          refine Finset.sum_bij (fun i _ => i + 1)
            (fun i hi => Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hi; omega))
            (fun a _ b _ h => by omega)
            (fun e he => ⟨e - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at he; omega), by rw [Finset.mem_Icc] at he; omega⟩)
            (fun _ _ => rfl)
        rw [hrew]
        refine Finset.sum_congr rfl fun e he => ?_
        have hse : e ≤ s := (Finset.mem_Icc.mp he).2
        by_cases hke : k ≤ e
        · have hfilt : (wordShell m' (s - e)).filter (fun u => 2 ^ k ∣ 3 ^ m' * (2 ^ v * c₁) + 2 ^ e * backOffset u) =
              wordShell m' (s - e) := by
            ext u; simp only [Finset.mem_filter, and_iff_left_iff_imp]
            intro hu; exact (hcond s e u hu).mpr hke
          rw [hfilt, ite_eq_left hke]
          unfold shellProb
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hse]
        · have hemp : (wordShell m' (s - e)).filter (fun u => 2 ^ k ∣ 3 ^ m' * (2 ^ v * c₁) + 2 ^ e * backOffset u) = ∅ := by
            ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hu hd; exact hke ((hcond s e u hu).mp hd)
          rw [hemp, ite_eq_right hke]; simp

/-- Exact `3^{a + b}`-periodic `a`-step dyadic-ternary lift `(L^a 1_{· ≡ c mod 2^a 3^b})(y)`. -/
noncomputable def liftModTwoThree (a b c : ℕ) (y : ZMod (3 ^ (a + b))) : ℝ :=
  ∑' s : ℕ, (3 : ℝ) ^ a * (1 / 2 : ℝ) ^ s *
    (((wordShell a s).filter (fun w =>
      2 ^ a ∣ 3 ^ a * c + backOffset w ∧
      backPoint (a + b) w =
        y - (3 : ZMod (3 ^ (a + b))) ^ a * ((2 : ZMod (3 ^ (a + b)))⁻¹) ^ s *
          ((c : ZMod (3 ^ b)).val : ZMod (3 ^ (a + b))))).card : ℝ)

private theorem liftModTwoThree_term_summable_38a (a b c : ℕ) (y : ZMod (3 ^ (a + b))) :
    Summable (fun s : ℕ => (3 : ℝ) ^ a * (1 / 2 : ℝ) ^ s *
      (((wordShell a s).filter (fun w =>
        2 ^ a ∣ 3 ^ a * c + backOffset w ∧
        backPoint (a + b) w =
          y - (3 : ZMod (3 ^ (a + b))) ^ a * ((2 : ZMod (3 ^ (a + b)))⁻¹) ^ s *
            ((c : ZMod (3 ^ b)).val : ZMod (3 ^ (a + b))))).card : ℝ)) := by
  refine ((shellProb_summable a).mul_left ((3 : ℝ) ^ a)).of_nonneg_of_le (fun _ => by positivity) fun s => ?_
  unfold shellProb
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_filter_le _ _) (by positivity))
    (by positivity)

/-- Exact Haar mean `haarMean (a + b) (liftModTwoThree a b c) = 1 / (2^{a - 1} * 3^b)` for `a ≥ 1`, `c` odd. -/
theorem haarMean_liftModTwoThree {a b c : ℕ} (ha : 1 ≤ a) (hc : c % 2 = 1) :
    haarMean (a + b) (liftModTwoThree a b c) = 1 / ((2 : ℝ) ^ (a - 1) * (3 : ℝ) ^ b) := by
  unfold haarMean liftModTwoThree
  rw [← Summable.tsum_finsetSum (fun y _ => liftModTwoThree_term_summable_38a a b c y), ← tsum_mul_left]
  have hterm : ∀ s : ℕ,
      (3 : ℝ) ^ (-(a + b : ℤ)) * ∑ y : ZMod (3 ^ (a + b)),
        (3 : ℝ) ^ a * (1 / 2 : ℝ) ^ s *
          (((wordShell a s).filter (fun w =>
            2 ^ a ∣ 3 ^ a * c + backOffset w ∧
            backPoint (a + b) w =
              y - (3 : ZMod (3 ^ (a + b))) ^ a * ((2 : ZMod (3 ^ (a + b)))⁻¹) ^ s *
                ((c : ZMod (3 ^ b)).val : ZMod (3 ^ (a + b))))).card : ℝ) =
      (1 / (3 : ℝ) ^ b) * ((1 / 2 : ℝ) ^ s *
        (((wordShell a s).filter (fun w => 2 ^ a ∣ 3 ^ a * c + backOffset w)).card : ℝ)) := by
    intro s
    set shift : ZMod (3 ^ (a + b)) :=
      (3 : ZMod (3 ^ (a + b))) ^ a * ((2 : ZMod (3 ^ (a + b)))⁻¹) ^ s *
        ((c : ZMod (3 ^ b)).val : ZMod (3 ^ (a + b)))
    rw [← Finset.mul_sum]
    have hcard_sum : ∑ y : ZMod (3 ^ (a + b)),
        (((wordShell a s).filter (fun w => 2 ^ a ∣ 3 ^ a * c + backOffset w ∧ backPoint (a + b) w = y - shift)).card : ℝ) =
        (((wordShell a s).filter (fun w => 2 ^ a ∣ 3 ^ a * c + backOffset w)).card : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := (wordShell a s).filter (fun w => 2 ^ a ∣ 3 ^ a * c + backOffset w))
        (t := (Finset.univ : Finset (ZMod (3 ^ (a + b)))))
        (f := fun w => backPoint (a + b) w + shift)
        (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1; ext w; simp only [Finset.mem_filter, and_assoc]
      constructor
      · rintro ⟨hw, hd, hbp⟩; exact ⟨hw, hd, by rw [hbp, sub_add_cancel]⟩
      · rintro ⟨hw, hd, hbp⟩; exact ⟨hw, hd, eq_sub_of_add_eq hbp⟩
    rw [hcard_sum]
    have hpow : (3 : ℝ) ^ (-((a + b : ℕ) : ℤ)) * (3 : ℝ) ^ a = 1 / (3 : ℝ) ^ b := by
      rw [← zpow_natCast (3 : ℝ) a, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
        show -((a + b : ℕ) : ℤ) + (a : ℤ) = -(b : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
    calc (3 : ℝ) ^ (-((a + b : ℕ) : ℤ)) * ((3 : ℝ) ^ a * (1 / 2 : ℝ) ^ s *
            (((wordShell a s).filter (fun w => 2 ^ a ∣ 3 ^ a * c + backOffset w)).card : ℝ))
        = ((3 : ℝ) ^ (-((a + b : ℕ) : ℤ)) * (3 : ℝ) ^ a) * ((1 / 2 : ℝ) ^ s *
            (((wordShell a s).filter (fun w => 2 ^ a ∣ 3 ^ a * c + backOffset w)).card : ℝ)) := by ring
      _ = (1 / (3 : ℝ) ^ b) * ((1 / 2 : ℝ) ^ s *
            (((wordShell a s).filter (fun w => 2 ^ a ∣ 3 ^ a * c + backOffset w)).card : ℝ)) := by rw [hpow]
  have hts_eq : (∑' s : ℕ, (3 : ℝ) ^ (-((a + b : ℕ) : ℤ)) * ∑ y : ZMod (3 ^ (a + b)),
        (3 : ℝ) ^ a * (1 / 2 : ℝ) ^ s *
          (((wordShell a s).filter (fun w =>
            2 ^ a ∣ 3 ^ a * c + backOffset w ∧
            backPoint (a + b) w =
              y - (3 : ZMod (3 ^ (a + b))) ^ a * ((2 : ZMod (3 ^ (a + b)))⁻¹) ^ s *
                ((c : ZMod (3 ^ b)).val : ZMod (3 ^ (a + b))))).card : ℝ)) =
      ∑' s : ℕ, (1 / (3 : ℝ) ^ b) * ((1 / 2 : ℝ) ^ s *
        (((wordShell a s).filter (fun w => 2 ^ a ∣ 3 ^ a * c + backOffset w)).card : ℝ)) :=
    tsum_congr hterm
  rw [hts_eq]
  have hhas := (wordShell_two_pow_prob_hasSum_38a a ha a le_rfl c hc).mul_left (1 / (3 : ℝ) ^ b)
  rw [hhas.tsum_eq]
  ring

/-- Exact `a`-step backward-fiber identity for `1_{x ≡ c mod 2^a 3^b}` on every odd `y`. -/
theorem liftModTwoThree_fiber_hasSum {a b c y : ℕ} (hy : y % 2 = 1) :
    HasSum (fun x : ℕ =>
      if x % 2 = 1 ∧ syrOdd x a = y ∧ x % (2 ^ a * 3 ^ b) = c % (2 ^ a * 3 ^ b) then
        (3 : ℝ) ^ a / (2 : ℝ) ^ syrValSum x a else 0)
      (liftModTwoThree a b c (y : ZMod (3 ^ (a + b)))) := by
  -- For each `s`, sum over `x` with `syrValSum x a = s` gives the exact `s`-th term of `liftModTwoThree`!
  have hshell : ∀ s : ℕ,
      HasSum (fun x : ℕ =>
        if x % 2 = 1 ∧ syrOdd x a = y ∧ syrValSum x a = s ∧ x % (2 ^ a * 3 ^ b) = c % (2 ^ a * 3 ^ b) then
          (3 : ℝ) ^ a / (2 : ℝ) ^ s else 0)
        ((3 : ℝ) ^ a * (1 / 2 : ℝ) ^ s *
          (((wordShell a s).filter (fun w =>
            2 ^ a ∣ 3 ^ a * c + backOffset w ∧
            backPoint (a + b) w =
              (y : ZMod (3 ^ (a + b))) - (3 : ZMod (3 ^ (a + b))) ^ a * ((2 : ZMod (3 ^ (a + b)))⁻¹) ^ s *
                ((c : ZMod (3 ^ b)).val : ZMod (3 ^ (a + b))))).card : ℝ)) := by
    intro s
    set target : ZMod (3 ^ (a + b)) :=
      (y : ZMod (3 ^ (a + b))) - (3 : ZMod (3 ^ (a + b))) ^ a * ((2 : ZMod (3 ^ (a + b)))⁻¹) ^ s *
        ((c : ZMod (3 ^ b)).val : ZMod (3 ^ (a + b)))
    set W : Finset (List ℕ) := (wordShell a s).filter (fun w =>
      2 ^ a ∣ 3 ^ a * c + backOffset w ∧ backPoint (a + b) w = target)
    have hW_proj : ∀ w ∈ W, w ∈ wordShell a s ∧ backPoint a w = (y : ZMod (3 ^ a)) := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hw_sh, _, hbp⟩
      refine ⟨hw_sh, ?_⟩
      rw [← coarseProjLe_backPoint (Nat.le_add_right a b) w, hbp]
      dsimp only [target]
      simp only [map_sub, map_mul, map_pow, map_ofNat, map_natCast]
      have h3a : (3 : ZMod (3 ^ a)) ^ a = 0 := by
        change ((3 : ℕ) : ZMod (3 ^ a)) ^ a = 0; rw [← Nat.cast_pow]; exact ZMod.natCast_self (3 ^ a)
      rw [h3a, zero_mul, zero_mul, sub_zero]
    let invX : (w : List ℕ) → w ∈ W → ℕ := fun w hw =>
      (wordShell_to_syrOdd a hy (hW_proj w hw).1 (hW_proj w hw).2).choose
    have hinv_spec : ∀ (w : List ℕ) (hw : w ∈ W),
        invX w hw % 2 = 1 ∧ syrOdd (invX w hw) a = y ∧ syrValSum (invX w hw) a = s ∧
          syrBackWord (invX w hw) a = w := fun w hw =>
      (wordShell_to_syrOdd a hy (hW_proj w hw).1 (hW_proj w hw).2).choose_spec.1
    -- CRT equivalence: `x % (2^a * 3^b) = c % (2^a * 3^b) ↔ x % 2^a = c % 2^a ∧ x % 3^b = c % 3^b`
    have hcrt : ∀ x : ℕ, x % (2 ^ a * 3 ^ b) = c % (2 ^ a * 3 ^ b) ↔
        x % 2 ^ a = c % 2 ^ a ∧ (x : ZMod (3 ^ b)) = (c : ZMod (3 ^ b)) := fun x => by
      have hcop : Nat.Coprime (2 ^ a) (3 ^ b) :=
        ((show Nat.Coprime 2 3 by decide).pow_left a).pow_right b
      change x ≡ c [MOD 2 ^ a * 3 ^ b] ↔ x ≡ c [MOD 2 ^ a] ∧ (x : ZMod (3 ^ b)) = (c : ZMod (3 ^ b))
      rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop, ZMod.natCast_eq_natCast_iff]
    -- Under `syrValSum x a = s` (hence `a ≤ s`!), `2^a ∣ 3^a * c + backOffset (syrBackWord x a) ↔ x % 2^a = c % 2^a`!
    have h2a_iff : ∀ x : ℕ, x % 2 = 1 → syrOdd x a = y → syrValSum x a = s →
        (2 ^ a ∣ 3 ^ a * c + backOffset (syrBackWord x a) ↔ x % 2 ^ a = c % 2 ^ a) := by
      intro x hxo hxy hxs
      have hsp := syrBackWord_spec hxo a
      have ha_le_s : a ≤ s := by
        have hlen_le_sum : ∀ w : List ℕ, (∀ e ∈ w, 1 ≤ e) → w.length ≤ w.sum := fun w => by
          induction w with
          | nil => intro _; simp
          | cons e w' ih =>
            intro hpos
            have he := hpos e List.mem_cons_self
            have hw' := ih (fun u hu => hpos u (List.mem_cons_of_mem e hu))
            simp; omega
        rcases mem_wordShell.mp (hxs ▸ hsp.1) with ⟨hlen, hpos, hsum⟩
        rw [← hlen, ← hsum]
        exact hlen_le_sum _ hpos
      have h2s_dvd : 2 ^ a ∣ 2 ^ s * y := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 ha_le_s) y
      have heq_s : 3 ^ a * x + backOffset (syrBackWord x a) = 2 ^ s * y := by rw [← hxs, ← hxy]; exact hsp.2
      have hcop : Nat.Coprime (2 ^ a) (3 ^ a) :=
        ((show Nat.Coprime 2 3 by decide).pow_left a).pow_right a
      constructor
      · intro hd
        have h1 : 3 ^ a * c + backOffset (syrBackWord x a) ≡ 0 [MOD 2 ^ a] := Nat.modEq_zero_iff_dvd.mpr hd
        have h2 : 3 ^ a * x + backOffset (syrBackWord x a) ≡ 0 [MOD 2 ^ a] :=
          Nat.modEq_zero_iff_dvd.mpr (heq_s ▸ h2s_dvd)
        have h3 : 3 ^ a * x ≡ 3 ^ a * c [MOD 2 ^ a] := Nat.ModEq.add_right_cancel' _ (h2.trans h1.symm)
        exact Nat.ModEq.cancel_left_of_coprime hcop h3
      · intro hmod
        have h1 : 3 ^ a * x ≡ 3 ^ a * c [MOD 2 ^ a] := Nat.ModEq.mul_left (3 ^ a) hmod
        have h2 : 3 ^ a * x + backOffset (syrBackWord x a) ≡ 3 ^ a * c + backOffset (syrBackWord x a) [MOD 2 ^ a] :=
          Nat.ModEq.add_right _ h1
        have h3 : 3 ^ a * c + backOffset (syrBackWord x a) ≡ 0 [MOD 2 ^ a] :=
          h2.symm.trans (Nat.modEq_zero_iff_dvd.mpr (heq_s ▸ h2s_dvd))
        exact Nat.modEq_zero_iff_dvd.mp h3
    -- Under `x % 2 = 1 ∧ syrOdd x a = y ∧ syrValSum x a = s`, `backPoint (a+b) (syrBackWord x a) = target ↔ (x : ZMod (3^b)) = c`!
    have h3b_iff : ∀ x : ℕ, x % 2 = 1 → syrOdd x a = y → syrValSum x a = s →
        (backPoint (a + b) (syrBackWord x a) = target ↔ (x : ZMod (3 ^ b)) = (c : ZMod (3 ^ b))) := by
      intro x hxo hxy hxs
      have hbp := backPoint_syrBackWord_eq hxo a b
      rw [hxy, hxs, ← zmod_cast_mul_three_pow_eq_38a] at hbp
      rw [hbp]; dsimp only [target]
      constructor
      · intro heq
        have hsub := sub_right_inj.mp heq
        have hmul2 := congrArg (fun z : ZMod (3 ^ (a + b)) => (2 : ZMod (3 ^ (a + b))) ^ s * z) hsub
        have h2inv : (2 : ZMod (3 ^ (a + b))) ^ s * ((2 : ZMod (3 ^ (a + b)))⁻¹) ^ s = 1 := by
          rw [← mul_pow, two_mul_inv_zmod_three_pow, one_pow]
        have h3eq : (3 : ZMod (3 ^ (a + b))) ^ a * (((x : ZMod (3 ^ b)).val : ℕ) : ZMod (3 ^ (a + b))) =
            (3 : ZMod (3 ^ (a + b))) ^ a * (((c : ZMod (3 ^ b)).val : ℕ) : ZMod (3 ^ (a + b))) := by
          calc (3 : ZMod (3 ^ (a + b))) ^ a * (((x : ZMod (3 ^ b)).val : ℕ) : ZMod (3 ^ (a + b)))
              = ((2 : ZMod (3 ^ (a + b))) ^ s * ((2 : ZMod (3 ^ (a + b)))⁻¹) ^ s) *
                  ((3 : ZMod (3 ^ (a + b))) ^ a * (((x : ZMod (3 ^ b)).val : ℕ) : ZMod (3 ^ (a + b)))) := by rw [h2inv, one_mul]
            _ = (2 : ZMod (3 ^ (a + b))) ^ s * ((3 : ZMod (3 ^ (a + b))) ^ a *
                  ((2 : ZMod (3 ^ (a + b)))⁻¹) ^ s * (((x : ZMod (3 ^ b)).val : ℕ) : ZMod (3 ^ (a + b)))) := by ring
            _ = (2 : ZMod (3 ^ (a + b))) ^ s * ((3 : ZMod (3 ^ (a + b))) ^ a *
                  ((2 : ZMod (3 ^ (a + b)))⁻¹) ^ s * (((c : ZMod (3 ^ b)).val : ℕ) : ZMod (3 ^ (a + b)))) := hmul2
            _ = ((2 : ZMod (3 ^ (a + b))) ^ s * ((2 : ZMod (3 ^ (a + b)))⁻¹) ^ s) *
                  ((3 : ZMod (3 ^ (a + b))) ^ a * (((c : ZMod (3 ^ b)).val : ℕ) : ZMod (3 ^ (a + b)))) := by ring
            _ = _ := by rw [h2inv, one_mul]
        have hcast3 : ((3 ^ a * (x : ZMod (3 ^ b)).val : ℕ) : ZMod (3 ^ (a + b))) =
            ((3 ^ a * (c : ZMod (3 ^ b)).val : ℕ) : ZMod (3 ^ (a + b))) := by push_cast; exact h3eq
        have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast3
        rw [pow_add] at hmod
        have hmodb := Nat.ModEq.mul_left_cancel' (by positivity : (3 ^ a : ℕ) ≠ 0) hmod
        rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmodb
        exact ZMod.val_injective (3 ^ b) hmodb
      · intro heq; rw [heq]
    set Xset : Finset ℕ := W.attach.image (fun p => invX p.1 p.2)
    have hinj : Set.InjOn (fun p : {w // w ∈ W} => invX p.1 p.2) (W.attach : Set {w // w ∈ W}) := by
      intro p₁ _ p₂ _ heq; dsimp only at heq
      have h1 := (hinv_spec p₁.1 p₁.2).2.2.2; have h2 := (hinv_spec p₂.1 p₂.2).2.2.2
      rw [heq] at h1; exact Subtype.ext (h1.symm.trans h2)
    have hX_iff : ∀ x : ℕ, x ∈ Xset ↔ x % 2 = 1 ∧ syrOdd x a = y ∧ syrValSum x a = s ∧
        x % (2 ^ a * 3 ^ b) = c % (2 ^ a * 3 ^ b) := by
      intro x
      simp only [Xset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hs := hinv_spec w hw
        rcases Finset.mem_filter.mp hw with ⟨_, hd2, hbp⟩
        refine ⟨hs.1, hs.2.1, hs.2.2.1, (hcrt _).mpr ⟨?_, ?_⟩⟩
        · exact (h2a_iff _ hs.1 hs.2.1 hs.2.2.1).mp (hs.2.2.2.symm ▸ hd2)
        · exact (h3b_iff _ hs.1 hs.2.1 hs.2.2.1).mp (hs.2.2.2.symm ▸ hbp)
      · rintro ⟨hxo, hxy, hxs, hmod⟩
        rcases (hcrt x).mp hmod with ⟨h2, h3⟩
        have hsp := syrBackWord_spec hxo a
        have hwW : syrBackWord x a ∈ W := Finset.mem_filter.mpr
          ⟨hxs ▸ hsp.1, (h2a_iff x hxo hxy hxs).mpr h2, (h3b_iff x hxo hxy hxs).mpr h3⟩
        refine ⟨syrBackWord x a, hwW, ?_⟩
        exact ((wordShell_to_syrOdd a hy (hW_proj _ hwW).1 (hW_proj _ hwW).2).choose_spec.2
          x ⟨hxo, hxy, hxs, rfl⟩).symm
    have hfin : HasSum (fun x : ℕ => if x % 2 = 1 ∧ syrOdd x a = y ∧ syrValSum x a = s ∧
        x % (2 ^ a * 3 ^ b) = c % (2 ^ a * 3 ^ b) then (3 : ℝ) ^ a / (2 : ℝ) ^ s else 0)
        ((3 : ℝ) ^ a * (1 / 2 : ℝ) ^ s * (W.card : ℝ)) := by
      have hs : Summable (fun x : ℕ => if x % 2 = 1 ∧ syrOdd x a = y ∧ syrValSum x a = s ∧
          x % (2 ^ a * 3 ^ b) = c % (2 ^ a * 3 ^ b) then (3 : ℝ) ^ a / (2 : ℝ) ^ s else 0) :=
        summable_of_ne_finset_zero (s := Xset)
          (fun x hx => by simp [(hX_iff x).not.mp hx])
      have heq_sum : (∑' x : ℕ, if x % 2 = 1 ∧ syrOdd x a = y ∧ syrValSum x a = s ∧
            x % (2 ^ a * 3 ^ b) = c % (2 ^ a * 3 ^ b) then (3 : ℝ) ^ a / (2 : ℝ) ^ s else 0) =
          (3 : ℝ) ^ a * (1 / 2 : ℝ) ^ s * (W.card : ℝ) := by
        rw [tsum_eq_sum (s := Xset) (fun x hx => by simp [(hX_iff x).not.mp hx])]
        have h1 : ∑ x ∈ Xset, (if x % 2 = 1 ∧ syrOdd x a = y ∧ syrValSum x a = s ∧
              x % (2 ^ a * 3 ^ b) = c % (2 ^ a * 3 ^ b) then (3 : ℝ) ^ a / (2 : ℝ) ^ s else 0) =
            ∑ _x ∈ Xset, (3 : ℝ) ^ a / (2 : ℝ) ^ s :=
          Finset.sum_congr rfl fun x hx => by simp [(hX_iff x).mp hx]
        rw [h1, Finset.sum_const, nsmul_eq_mul,
          show Xset.card = W.card by rw [show Xset = W.attach.image _ from rfl, Finset.card_image_of_injective _ (fun _ _ h => hinj (Finset.mem_coe.mpr (Finset.mem_attach _ _)) (Finset.mem_coe.mpr (Finset.mem_attach _ _)) h), Finset.card_attach]]
        rw [one_div_pow]; ring
      rw [← heq_sum]; exact hs.hasSum
    exact hfin
  -- Sum over `s : ℕ` using nonnegativity & `Summable.tsum_comm`!
  let g : ℕ → ℕ → ℝ := fun s x =>
    if x % 2 = 1 ∧ syrOdd x a = y ∧ syrValSum x a = s ∧ x % (2 ^ a * 3 ^ b) = c % (2 ^ a * 3 ^ b) then
      (3 : ℝ) ^ a / (2 : ℝ) ^ s else 0
  have hg_nn : ∀ s x : ℕ, 0 ≤ g s x := fun s x => by dsimp only [g]; split_ifs <;> positivity
  have hg_prod : Summable (fun p : ℕ × ℕ => g p.1 p.2) := by
    rw [summable_prod_of_nonneg (fun p => hg_nn p.1 p.2)]
    refine ⟨fun s => (hshell s).summable, ?_⟩
    have hts : (fun s : ℕ => ∑' x : ℕ, g s x) = fun s =>
        (3 : ℝ) ^ a * (1 / 2 : ℝ) ^ s *
          (((wordShell a s).filter (fun w =>
            2 ^ a ∣ 3 ^ a * c + backOffset w ∧
            backPoint (a + b) w =
              (y : ZMod (3 ^ (a + b))) - (3 : ZMod (3 ^ (a + b))) ^ a * ((2 : ZMod (3 ^ (a + b)))⁻¹) ^ s *
                ((c : ZMod (3 ^ b)).val : ZMod (3 ^ (a + b))))).card : ℝ) :=
      funext fun s => (hshell s).tsum_eq
    rw [hts]
    exact liftModTwoThree_term_summable_38a a b c (y : ZMod (3 ^ (a + b)))
  have hg_prod_sw : Summable (fun p : ℕ × ℕ => g p.2 p.1) :=
    hg_prod.comp_injective Prod.swap_injective
  have hsum_x : Summable (fun x : ℕ => ∑' s : ℕ, g s x) :=
    ((summable_prod_of_nonneg (fun p => hg_nn p.2 p.1)).mp hg_prod_sw).2
  have hts_eq : (∑' x : ℕ, ∑' s : ℕ, g s x) = liftModTwoThree a b c (y : ZMod (3 ^ (a + b))) := by
    have hunc : Summable (Function.uncurry g) := hg_prod.congr fun ⟨_, _⟩ => rfl
    rw [Summable.tsum_comm hunc]
    unfold liftModTwoThree
    exact tsum_congr fun s => (hshell s).tsum_eq
  rw [← hts_eq]
  refine hsum_x.hasSum.congr_fun fun x => ?_
  rw [tsum_eq_single (syrValSum x a) (fun s hne => by dsimp only [g]; simp [Ne.symm hne])]
  dsimp only [g]; split_ifs <;> simp_all

/-- **Pillar 1.2 — Negative-Time `2^a * 3^b` Haar Equidistribution (`negative_time_mod_two_three_haar_equidistribution`):**
For EVERY divergent component `B : DivComp`, `r ∈ B`, every `a ≥ 1`, `b : ℕ`, and every odd
residue `c` (`c % 2 = 1`):
1. Unnormalized discrepancies across ALL integer phases `t : ℤ` are summable,
2. Unnormalized slice mass `P_B(-k, c mod 2^a 3^b) → F_B / (2^{a - 1} * 3^b)` as `k → ∞`,
3. Normalized slice probability `μ_{-k}(c mod 2^a 3^b) → 1 / (2^{a - 1} * 3^b)` as `k → ∞`. -/
theorem negative_time_mod_two_three_haar_equidistribution (B : DivComp) {r : ℕ} (hr : inDivComp B r)
    {a : ℕ} (ha : 1 ≤ a) (b : ℕ) {c : ℕ} (hc : c % 2 = 1) :
    Summable (fun t : ℤ =>
      |(∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % (2 ^ a * 3 ^ b) = c % (2 ^ a * 3 ^ b) then divWeight B x else 0) -
        phaseMass B r t / ((2 : ℝ) ^ (a - 1) * (3 : ℝ) ^ b)|) ∧
    Tendsto (fun k : ℕ =>
      ∑' x : ℕ, if inPhaseSliceZ r (-(k : ℤ)) x ∧ x % (2 ^ a * 3 ^ b) = c % (2 ^ a * 3 ^ b) then divWeight B x else 0)
      atTop (nhds (divFlux B / ((2 : ℝ) ^ (a - 1) * (3 : ℝ) ^ b))) ∧
    Tendsto (fun k : ℕ =>
      ∑' x : ℕ, if inPhaseSliceZ r (-(k : ℤ)) x ∧ x % (2 ^ a * 3 ^ b) = c % (2 ^ a * 3 ^ b) then
        muWeight B r (-(k : ℤ)) x else 0)
      atTop (nhds (1 / ((2 : ℝ) ^ (a - 1) * (3 : ℝ) ^ b))) := by
  set M := 2 ^ a * 3 ^ b
  set D : ℝ := (2 : ℝ) ^ (a - 1) * (3 : ℝ) ^ b
  have hD_pos : 0 < D := by positivity
  -- Define mean-zero `3^{a + b}`-periodic difference `φ(y) = liftModTwoThree a b c y - syrDensityMod a (y mod 3^a) / D`!
  let φ : ZMod (3 ^ (a + b)) → ℝ := fun y =>
    liftModTwoThree a b c y - syrDensityMod a (coarseProjLe (Nat.le_add_right a b) y) / D
  have hmean_φ : ∑ y : ZMod (3 ^ (a + b)), φ y = 0 := by
    have hhm1 : haarMean (a + b) (liftModTwoThree a b c) = 1 / D := haarMean_liftModTwoThree ha hc
    have hhm2 : haarMean (a + b) (fun y => syrDensityMod a (coarseProjLe (Nat.le_add_right a b) y) / D) = 1 / D := by
      unfold haarMean
      rw [← Finset.sum_div, coarseProjLe_sum (Nat.le_add_right a b), Nat.add_sub_cancel_left]
      have hsum_rho : ∑ z : ZMod (3 ^ a), syrDensityMod a z = (3 : ℝ) ^ a := by
        unfold syrDensityMod; rw [← Finset.mul_sum, Collatz.Theory.syrLaw_sum_one, mul_one]
      rw [hsum_rho]
      have h3 : (3 : ℝ) ^ (-(a + b : ℤ)) * ((3 : ℝ) ^ b * (3 : ℝ) ^ a) = 1 := by
        rw [mul_comm ((3 : ℝ) ^ b), ← pow_add, ← zpow_natCast (3 : ℝ) (a + b),
          ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
        have : -(a + b : ℤ) + ((a + b : ℕ) : ℤ) = 0 := by omega
        rw [this, zpow_zero]
      calc (3 : ℝ) ^ (-(a + b : ℤ)) * ((3 : ℝ) ^ b * (3 : ℝ) ^ a / D)
          = ((3 : ℝ) ^ (-(a + b : ℤ)) * ((3 : ℝ) ^ b * (3 : ℝ) ^ a)) / D := by ring
        _ = 1 / D := by rw [h3]
    have hhm0 : haarMean (a + b) φ = 0 := by
      dsimp only [φ]; rw [haarMean_sub, hhm1, hhm2, sub_self]
    unfold haarMean at hhm0
    exact (mul_eq_zero.mp hhm0).resolve_left (by positivity)
  -- Express `P_B(t, c mod M) = ∑'_{y ∈ S_{t + a}} divWeight B y * liftModTwoThree a b c y`!
  have hlift_slice : ∀ t : ℤ,
      HasSum (fun y : ℕ => if inPhaseSliceZ r (t + (a : ℤ)) y then
          divWeight B y * liftModTwoThree a b c (y : ZMod (3 ^ (a + b))) else 0)
        (∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % M = c % M then divWeight B x else 0) := by
    intro t
    have hsp := (phaseMass_spec B hr t).1.summable
    let g : ℕ → ℕ → ℝ := fun y x =>
      if inPhaseSliceZ r (t + (a : ℤ)) y ∧ x % 2 = 1 ∧ syrOdd x a = y ∧ x % M = c % M then divWeight B x else 0
    have hg_nn : ∀ y x : ℕ, 0 ≤ g y x := fun y x => by dsimp only [g]; split_ifs <;> [exact divWeight_nonneg B x; exact le_rfl]
    have hg_prod : Summable (fun p : ℕ × ℕ => g p.2 p.1) := by
      rw [summable_prod_of_nonneg (fun p => hg_nn p.2 p.1)]
      refine ⟨fun x => summable_of_ne_finset_zero (s := {syrOdd x a}) fun y hy => by
        have hne : y ≠ syrOdd x a := by simpa using hy
        dsimp only [g]; simp [Ne.symm hne], ?_⟩
      refine hsp.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => hg_nn _ _) fun x => ?_
      rw [tsum_eq_single (syrOdd x a) (fun y hne => by dsimp only [g]; simp [Ne.symm hne])]
      dsimp only [g]
      by_cases h : inPhaseSliceZ r (t + (a : ℤ)) (syrOdd x a) ∧ x % 2 = 1 ∧ x % M = c % M
      · have hxt : inPhaseSliceZ r t x := by
          have := (inPhaseSliceZ_syrOdd_iff_38a r (t + (a : ℤ)) h.2.1 a).mpr h.1; simpa using this
        simp [h, hxt]
      · have hL : (if inPhaseSliceZ r (t + (a : ℤ)) (syrOdd x a) ∧ x % 2 = 1 ∧ syrOdd x a = syrOdd x a ∧ x % M = c % M then
            divWeight B x else 0) = 0 := by
          split_ifs with hc
          · exact False.elim (h ⟨hc.1, hc.2.1, hc.2.2.2⟩)
          · rfl
        rw [hL]
        by_cases hxt : inPhaseSliceZ r t x
        · simp only [hxt, ↓reduceIte]; exact divWeight_nonneg B x
        · simp only [hxt, ↓reduceIte, le_rfl]
    have hg_prod_sw : Summable (fun p : ℕ × ℕ => g p.1 p.2) :=
      (hg_prod.comp_injective Prod.swap_injective).congr fun ⟨_, _⟩ => rfl
    have hsum_y : Summable (fun y : ℕ => ∑' x : ℕ, g y x) :=
      ((summable_prod_of_nonneg (fun p => hg_nn p.1 p.2)).mp hg_prod_sw).2
    have hfib_y : ∀ y : ℕ, (∑' x : ℕ, g y x) =
        if inPhaseSliceZ r (t + (a : ℤ)) y then
          divWeight B y * liftModTwoThree a b c (y : ZMod (3 ^ (a + b))) else 0 := by
      intro y
      by_cases hy : inPhaseSliceZ r (t + (a : ℤ)) y
      · simp only [hy, ↓reduceIte]
        have h1 := (liftModTwoThree_fiber_hasSum (a := a) (b := b) (c := c) hy.1).mul_left (divWeight B y)
        rw [← h1.tsum_eq]
        refine tsum_congr fun x => ?_
        dsimp only [g]
        by_cases h2' : x % 2 = 1 ∧ syrOdd x a = y ∧ x % (2 ^ a * 3 ^ b) = c % (2 ^ a * 3 ^ b)
        · simp only [hy, h2'.1, h2'.2.1, h2'.2.2, M, and_self, ↓reduceIte]
          rw [divWeight_iter B h2'.1 a, h2'.2.1]; ring
        · have hL : (if inPhaseSliceZ r (t + (a : ℤ)) y ∧ x % 2 = 1 ∧ syrOdd x a = y ∧ x % M = c % M then
              divWeight B x else 0) = 0 := by
            split_ifs with hc1
            · exact False.elim (h2' ⟨hc1.2.1, hc1.2.2.1, hc1.2.2.2⟩)
            · rfl
          have hR : (if x % 2 = 1 ∧ syrOdd x a = y ∧ x % (2 ^ a * 3 ^ b) = c % (2 ^ a * 3 ^ b) then
              (3 : ℝ) ^ a / (2 : ℝ) ^ syrValSum x a else 0) = 0 := by
            simp only [h2', ↓reduceIte]
          rw [hL, hR, mul_zero]
      · simp only [hy, ↓reduceIte]
        have h0 : (fun x : ℕ => g y x) = fun _ => 0 := by funext x; dsimp only [g]; simp [hy]
        rw [h0, tsum_zero]
    have hts_eq : (∑' y : ℕ, ∑' x : ℕ, g y x) =
        ∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % M = c % M then divWeight B x else 0 := by
      have hunc : Summable (Function.uncurry g) := hg_prod_sw.congr fun ⟨_, _⟩ => rfl
      rw [← Summable.tsum_comm hunc]
      refine tsum_congr fun x => ?_
      rw [tsum_eq_single (syrOdd x a) (fun y hne => by dsimp only [g]; simp [Ne.symm hne])]
      dsimp only [g]
      by_cases h : inPhaseSliceZ r t x ∧ x % M = c % M
      · have hy : inPhaseSliceZ r (t + (a : ℤ)) (syrOdd x a) := by
          have := (inPhaseSliceZ_syrOdd_iff_38a r (t + (a : ℤ)) h.1.1 a).mp; exact this (by simpa using h.1)
        simp [h, hy, h.1.1]
      · have hL : (if inPhaseSliceZ r (t + (a : ℤ)) (syrOdd x a) ∧ x % 2 = 1 ∧ syrOdd x a = syrOdd x a ∧ x % M = c % M then
            divWeight B x else 0) = 0 := by
          split_ifs with hc1
          · exact False.elim (h ⟨by have := (inPhaseSliceZ_syrOdd_iff_38a r (t + (a : ℤ)) hc1.2.1 a).mpr hc1.1; simpa using this, hc1.2.2.2⟩)
          · rfl
        rw [hL]; simp only [h, ↓reduceIte]
    simp_rw [hfib_y] at hsum_y hts_eq
    rw [← hts_eq]; exact hsum_y.hasSum
  -- Relate the discrepancy at `t` to `∑'_{y ∈ S_{t + a}} divWeight B y * φ y`!
  have hdisc_eq : ∀ t : ℤ,
      (∑' y : ℕ, if inPhaseSliceZ r (t + (a : ℤ)) y then divWeight B y * φ (y : ZMod (3 ^ (a + b))) else 0) =
      (∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % M = c % M then divWeight B x else 0) -
        phaseMass B r t / D := by
    intro t
    have h1 := hlift_slice t
    have h2 : HasSum (fun y : ℕ => if inPhaseSliceZ r (t + (a : ℤ)) y then
          divWeight B y * (syrDensity a y / D) else 0) (phaseMass B r t / D) := by
      have hp := (phaseMass_sub_nat_hasSum B hr (t + (a : ℤ)) a).div_const D
      have ht_eq : t + (a : ℤ) - (a : ℤ) = t := by omega
      rw [ht_eq] at hp
      refine hp.congr_fun fun y => by split_ifs <;> ring
    have hsub := h1.sub h2
    rw [← hsub.tsum_eq]
    refine tsum_congr fun y => ?_
    by_cases hy : inPhaseSliceZ r (t + (a : ℤ)) y
    · simp only [hy, ↓reduceIte]
      dsimp only [φ]; unfold syrDensity
      simp only [map_natCast]; ring
    · simp [hy]
  have hbase_sum := summable_phase_discrepancy_mod_three_pow B hr (a + b) φ hmean_φ
  have hshift_inj : Function.Injective (fun t : ℤ => t + (a : ℤ)) := fun x y h => by dsimp only at h; omega
  have hsum_disc : Summable (fun t : ℤ =>
      |(∑' x : ℕ, if inPhaseSliceZ r t x ∧ x % M = c % M then divWeight B x else 0) -
        phaseMass B r t / D|) := by
    have h1 := hbase_sum.comp_injective hshift_inj
    exact h1.congr fun t => by dsimp only [Function.comp_apply]; rw [hdisc_eq t]
  have hneg_inj : Function.Injective (fun k : ℕ => -(k : ℤ)) := fun x y h => by dsimp only at h; omega
  have hdiff_zero : Tendsto (fun k : ℕ =>
      (∑' x : ℕ, if inPhaseSliceZ r (-(k : ℤ)) x ∧ x % M = c % M then divWeight B x else 0) -
        phaseMass B r (-(k : ℤ)) / D) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      have h := (hsum_disc.comp_injective hneg_inj).tendsto_atTop_zero
      exact h.congr fun k => by simp only [Function.comp_apply, Real.norm_eq_abs])
  have hP_lim := phaseMass_neg_tendsto_divFlux B hr
  have hunnorm : Tendsto (fun k : ℕ =>
      ∑' x : ℕ, if inPhaseSliceZ r (-(k : ℤ)) x ∧ x % M = c % M then divWeight B x else 0)
      atTop (nhds (divFlux B / D)) := by
    have h1 := hdiff_zero.add (hP_lim.div_const D)
    rw [zero_add] at h1
    exact h1.congr fun k => by ring
  have hnorm : Tendsto (fun k : ℕ =>
      ∑' x : ℕ, if inPhaseSliceZ r (-(k : ℤ)) x ∧ x % M = c % M then muWeight B r (-(k : ℤ)) x else 0)
      atTop (nhds (1 / D)) := by
    have hq := hunnorm.div hP_lim (divFlux_pos B).ne'
    have hval : divFlux B / D / divFlux B = 1 / D := by field_simp [(divFlux_pos B).ne', hD_pos.ne']
    rw [hval] at hq
    refine hq.congr fun k => ?_
    change (∑' x : ℕ, if inPhaseSliceZ r (-(k : ℤ)) x ∧ x % M = c % M then divWeight B x else 0) /
        phaseMass B r (-(k : ℤ)) = _
    rw [← tsum_div_const]
    refine tsum_congr fun x => ?_
    unfold muWeight
    by_cases h : inPhaseSliceZ r (-(k : ℤ)) x ∧ x % M = c % M
    · simp [h]
    · simp [h]
  exact ⟨hsum_disc, hunnorm, hnorm⟩

/-! ### Section 1.4: Unconditional Positive-Phase Summability ↔ Finite Slice Shannon Entropy -/

/-- Finite-sum `Tendsto` helper for `ℕ → ℝ` sequences. -/
private theorem tendsto_finset_sum_38a {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun n : ℕ => ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 := (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using h1

/-- **Forward Phase-Mass Decay (`phaseMass_pos_tendsto_zero`):**
For every divergent component `B : DivComp` and `r ∈ B`, the unweighted positive-phase
slice mass decays to zero: `Tendsto (fun n : ℕ => phaseMass B r (n : ℤ)) atTop (nhds 0)`. -/
theorem phaseMass_pos_tendsto_zero (B : DivComp) {r : ℕ} (hr : inDivComp B r) :
    Tendsto (fun n : ℕ => phaseMass B r (n : ℤ)) atTop (nhds 0) := by
  obtain ⟨β, hβ_pos, hβ_dom⟩ := syrDensity_le_two_div_beta_mul_syrLimit
  have hF_pos : 0 < divFlux B := divFlux_pos B
  have hray := (h_weighted_flow_pushforward_and_ray_concentration B hr).2.2
  have hr_nat : Tendsto (fun n : ℕ => syrOdd r (n + 1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M => by
      obtain ⟨K, hK⟩ := (divergent_syrIter_tendsto_atTop.2.1 r hr.1.1 hr.1.2).1 M
      exact ⟨K, fun t ht => (hK (t + 1) (by omega)).le⟩
  have hr_atTop : Tendsto (fun n : ℕ => (syrOdd r (n + 1) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hr_nat
  have hbound_lim : Tendsto (fun n : ℕ =>
      (2 : ℝ) / (syrOdd r (n + 1) : ℝ) +
      (2 / β) * divFlux B * (1 - nuWeight B r ((n + 1 : ℕ) : ℤ) (syrOdd r (n + 1))))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (2 : ℝ) / (syrOdd r (n + 1) : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hr_atTop
    have h2 : Tendsto (fun n : ℕ => 1 - nuWeight B r ((n + 1 : ℕ) : ℤ) (syrOdd r (n + 1)))
        atTop (nhds (1 - 1)) :=
      tendsto_const_nhds.sub (hray.comp (tendsto_add_atTop_nat 1))
    rw [sub_self] at h2
    simpa using h1.add (h2.const_mul ((2 / β) * divFlux B))
  refine squeeze_zero (fun n => (phaseMass_spec B hr (n : ℤ)).2.1.le) (fun n => ?_) hbound_lim
  -- `phaseMass B r n = ∑'_{y ∈ S_{n+1}} w_B(y) * ρ_1(y)`
  have hstep := (phaseMass_spec B hr ((n + 1 : ℕ) : ℤ)).2.2
  have hsub1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
  rw [hsub1] at hstep
  have hfat := phase_slice_fatou_eq_int B hr ((n + 1 : ℕ) : ℤ)
  set rn := syrOdd r (n + 1)
  have hrn_mem : inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) rn :=
    ⟨syrOdd_odd_38a hr.1.1 (n + 1), 0, n + 1, by omega, by rw [syrOdd_zero_38a]⟩
  have h2b_nn : 0 ≤ (2 : ℝ) / β := div_nonneg (by norm_num) hβ_pos.le
  have hsum_rest : Summable (fun y : ℕ =>
      if inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y ∧ y ≠ rn then
        (2 / β) * (divWeight B y * syrLimit y) else 0) := by
    refine (hfat.summable.mul_left (2 / β)).of_nonneg_of_le
      (fun y => by
        split_ifs with h
        · exact mul_nonneg h2b_nn
            (mul_nonneg (divWeight_nonneg B y) (syracuse_density_pointwise_limit_exists.1 y h.1.1).2)
        · exact le_rfl)
      fun y => by
        by_cases h1 : inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y ∧ y ≠ rn
        · have hL : (if inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y ∧ y ≠ rn then
              (2 / β) * (divWeight B y * syrLimit y) else 0) = (2 / β) * (divWeight B y * syrLimit y) := by
            split_ifs; rfl
          rw [hL]; simp only [h1.1, ↓reduceIte, le_rfl]
        · have hL : (if inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y ∧ y ≠ rn then
              (2 / β) * (divWeight B y * syrLimit y) else 0) = 0 := by
            split_ifs; rfl
          rw [hL]
          by_cases hy : inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y
          · simp only [hy, ↓reduceIte]
            exact mul_nonneg h2b_nn
              (mul_nonneg (divWeight_nonneg B y) (syracuse_density_pointwise_limit_exists.1 y hy.1).2)
          · simp only [hy, ↓reduceIte, mul_zero, le_rfl]
  have hdom_sum : Summable (fun y : ℕ =>
      (if y = rn then (2 : ℝ) / (rn : ℝ) else 0) +
      (if inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y ∧ y ≠ rn then
        (2 / β) * (divWeight B y * syrLimit y) else 0)) :=
    (summable_of_ne_finset_zero (s := {rn}) fun y hy => by
      have hne : y ≠ rn := by simpa using hy
      simp [hne]).add hsum_rest
  have hle_pt : ∀ y : ℕ,
      (if inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y then divWeight B y * syrDensity 1 y else 0) ≤
      (if y = rn then (2 : ℝ) / (rn : ℝ) else 0) +
      (if inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y ∧ y ≠ rn then
        (2 / β) * (divWeight B y * syrLimit y) else 0) := by
    intro y
    by_cases hy : inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y
    · by_cases heq : y = rn
      · subst heq
        simp only [hrn_mem, ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
        have hrho2 : syrDensity 1 rn ≤ 2 := by
          rw [syrDensity_one_eq]; split_ifs <;> norm_num
        have hw := divWeight_le_inv B rn
        calc divWeight B rn * syrDensity 1 rn
            ≤ (1 / (rn : ℝ)) * 2 := mul_le_mul hw hrho2 (syrDensity_nonneg 1 rn) (by positivity)
          _ = 2 / (rn : ℝ) := by ring
      · have hL : (if inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y then divWeight B y * syrDensity 1 y else 0) =
            divWeight B y * syrDensity 1 y := by simp only [hy, ↓reduceIte]
        have hR1 : (if y = rn then (2 : ℝ) / (rn : ℝ) else 0) = 0 := by simp only [heq, ↓reduceIte]
        have hR2 : (if inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y ∧ y ≠ rn then
              (2 / β) * (divWeight B y * syrLimit y) else 0) =
            (2 / β) * (divWeight B y * syrLimit y) := by
          split_ifs with hc
          · rfl
          · exact False.elim (hc ⟨hy, heq⟩)
        rw [hL, hR1, hR2, zero_add]
        have hdom := hβ_dom 1 le_rfl y hy.1
        calc divWeight B y * syrDensity 1 y
            ≤ divWeight B y * ((2 / β) * syrLimit y) :=
              mul_le_mul_of_nonneg_left hdom (divWeight_nonneg B y)
          _ = (2 / β) * (divWeight B y * syrLimit y) := by ring
    · simp only [hy, false_and, ↓reduceIte, add_zero]
      split_ifs <;> positivity
  have hrest_eq : (∑' y : ℕ, if inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y ∧ y ≠ rn then
        (2 / β) * (divWeight B y * syrLimit y) else 0) =
      (2 / β) * divFlux B * (1 - nuWeight B r ((n + 1 : ℕ) : ℤ) rn) := by
    have hsplit : (∑' y : ℕ, if inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y then divWeight B y * syrLimit y else 0) =
        (∑' y : ℕ, if y = rn then divWeight B rn * syrLimit rn else 0) +
        (∑' y : ℕ, if inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y ∧ y ≠ rn then divWeight B y * syrLimit y else 0) := by
      have hs1 : Summable (fun y : ℕ => if y = rn then divWeight B rn * syrLimit rn else 0) :=
        summable_of_ne_finset_zero (s := {rn}) fun y hy => by simp [show y ≠ rn by simpa using hy]
      have hs2 : Summable (fun y : ℕ =>
          if inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y ∧ y ≠ rn then divWeight B y * syrLimit y else 0) :=
        hfat.summable.of_nonneg_of_le
          (fun y => by
            split_ifs with h
            · exact mul_nonneg (divWeight_nonneg B y) (syracuse_density_pointwise_limit_exists.1 y h.1.1).2
            · exact le_rfl)
          fun y => by
            by_cases h1 : inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y ∧ y ≠ rn
            · have hL : (if inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y ∧ y ≠ rn then
                  divWeight B y * syrLimit y else 0) = divWeight B y * syrLimit y := by
                split_ifs; rfl
              rw [hL]; simp only [h1.1, ↓reduceIte, le_rfl]
            · have hL : (if inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y ∧ y ≠ rn then
                  divWeight B y * syrLimit y else 0) = 0 := by
                split_ifs; rfl
              rw [hL]
              by_cases hy : inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y
              · simp only [hy, ↓reduceIte]
                exact mul_nonneg (divWeight_nonneg B y) (syracuse_density_pointwise_limit_exists.1 y hy.1).2
              · simp only [hy, ↓reduceIte, le_rfl]
      rw [← hs1.tsum_add hs2]
      refine tsum_congr fun y => ?_
      by_cases heq : y = rn
      · subst heq
        simp only [hrn_mem, ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
      · by_cases hy : inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y
        · have hR2 : (if inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y ∧ y ≠ rn then divWeight B y * syrLimit y else 0) =
              divWeight B y * syrLimit y := by
            split_ifs with hc
            · rfl
            · exact False.elim (hc ⟨hy, heq⟩)
          rw [hR2]; simp only [hy, heq, ↓reduceIte, zero_add]
        · simp only [hy, heq, false_and, ↓reduceIte, add_zero]
    have hpt_rn : (∑' y : ℕ, if y = rn then divWeight B rn * syrLimit rn else 0) =
        divWeight B rn * syrLimit rn := (hasSum_ite_eq rn _).tsum_eq
    rw [hfat.tsum_eq, hpt_rn] at hsplit
    have hrest_inner : (∑' y : ℕ, if inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y ∧ y ≠ rn then divWeight B y * syrLimit y else 0) =
        divFlux B - divWeight B rn * syrLimit rn := by linarith
    have hmul_out : (∑' y : ℕ, if inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y ∧ y ≠ rn then
          (2 / β) * (divWeight B y * syrLimit y) else 0) =
        (2 / β) * (∑' y : ℕ, if inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y ∧ y ≠ rn then divWeight B y * syrLimit y else 0) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun y => by split_ifs <;> ring
    rw [hmul_out, hrest_inner]
    unfold nuWeight
    simp only [hrn_mem, ↓reduceIte]
    field_simp [hF_pos.ne', hβ_pos.ne']
  rw [← hstep.tsum_eq]
  calc (∑' y : ℕ, if inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y then divWeight B y * syrDensity 1 y else 0)
      ≤ ∑' y : ℕ, ((if y = rn then (2 : ℝ) / (rn : ℝ) else 0) +
          (if inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y ∧ y ≠ rn then
            (2 / β) * (divWeight B y * syrLimit y) else 0)) :=
        hstep.summable.tsum_le_tsum hle_pt hdom_sum
    _ = (∑' y : ℕ, if y = rn then (2 : ℝ) / (rn : ℝ) else 0) +
        (∑' y : ℕ, if inPhaseSliceZ r ((n + 1 : ℕ) : ℤ) y ∧ y ≠ rn then
          (2 / β) * (divWeight B y * syrLimit y) else 0) :=
        Summable.tsum_add
          (summable_of_ne_finset_zero (s := {rn}) fun y hy => by simp [show y ≠ rn by simpa using hy])
          hsum_rest
    _ = (2 : ℝ) / (rn : ℝ) + (2 / β) * divFlux B * (1 - nuWeight B r ((n + 1 : ℕ) : ℤ) rn) := by
        rw [(hasSum_ite_eq rn _).tsum_eq, hrest_eq]

/-- Uniform crossing-zone error series:
`∑'_j (2/3)^j * ∑'_{x ∈ C_{b, j}} (1 / x) * ρ_j(x) < ∞`. -/
private theorem crossing_zone_exp_rho_sum_le_38a (b : ℕ) :
    ∃ C_err : ℝ, 0 < C_err ∧
      (∀ j : ℕ, Summable (fun x : ℕ =>
        if inCrossingZone b j x then (1 / (x : ℝ)) * syrDensity j x else 0)) ∧
      Summable (fun j : ℕ => (2 / 3 : ℝ) ^ j * ∑' x : ℕ,
        if inCrossingZone b j x then (1 / (x : ℝ)) * syrDensity j x else 0) ∧
      (∑' j : ℕ, (2 / 3 : ℝ) ^ j * ∑' x : ℕ,
        if inCrossingZone b j x then (1 / (x : ℝ)) * syrDensity j x else 0) ≤ C_err := by
  have hrho_le_pow : ∀ j x : ℕ, syrDensity j x ≤ (3 : ℝ) ^ j := by
    intro j x
    unfold syrDensity syrDensityMod
    have hlaw_le1 : syrLaw j (x : ZMod (3 ^ j)) ≤ 1 := by
      have h1 := Finset.single_le_sum (f := syrLaw j)
        (fun z _ => syrLaw_nonneg j z) (Finset.mem_univ (x : ZMod (3 ^ j)))
      rwa [Collatz.Theory.syrLaw_sum_one] at h1
    calc (3 : ℝ) ^ j * syrLaw j (x : ZMod (3 ^ j)) ≤ (3 : ℝ) ^ j * 1 :=
          mul_le_mul_of_nonneg_left hlaw_le1 (by positivity)
      _ = (3 : ℝ) ^ j := mul_one _
  let maj : ℕ → ℝ := fun j =>
    (2 / 3 : ℝ) ^ j * ((2 + 2 * (j : ℝ) * Real.log 3) +
      16 * (1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3) * (1 / 3 : ℝ) ^ j)
  have hmaj_sum : Summable maj := by
    have hs1 : Summable (fun j : ℕ => (2 / 3 : ℝ) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hs2 : Summable (fun j : ℕ => (j : ℝ) * (2 / 3 : ℝ) ^ j) := by
      have h1 := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 5 / 6) (by norm_num : (5 / 6 : ℝ) < 1)).mul_left (4 : ℝ)
      refine h1.of_nonneg_of_le (fun _ => by positivity) fun j => ?_
      have hj : (j : ℝ) ≤ 4 * (5 / 4 : ℝ) ^ j := by
        induction j with
        | zero => norm_num
        | succ k ih =>
          have hpow : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          push_cast; rw [pow_succ]; nlinarith
      calc (j : ℝ) * (2 / 3 : ℝ) ^ j ≤ (4 * (5 / 4 : ℝ) ^ j) * (2 / 3 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_right hj (by positivity)
        _ = 4 * ((5 / 4 : ℝ) * (2 / 3 : ℝ)) ^ j := by rw [mul_assoc, ← mul_pow]
        _ = 4 * (5 / 6 : ℝ) ^ j := by norm_num
    have hs3 : Summable (fun j : ℕ => (2 / 9 : ℝ) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hs4 : Summable (fun j : ℕ => (j : ℝ) * (2 / 9 : ℝ) ^ j) :=
      hs2.of_nonneg_of_le (fun _ => by positivity) fun j =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) j) (Nat.cast_nonneg j)
    have hcomb := (((hs1.mul_left 2).add (hs2.mul_left (2 * Real.log 3))).add
      ((hs3.mul_left (16 * (1 + ((b + 1 : ℕ) : ℝ) * Real.log 3))).add
       (hs4.mul_left (16 * Real.log 3))))
    refine hcomb.congr fun j => ?_
    dsimp only [maj]
    have hpow29 : (2 / 3 : ℝ) ^ j * (1 / 3 : ℝ) ^ j = (2 / 9 : ℝ) ^ j := by
      rw [← mul_pow]; norm_num
    rw [← hpow29]; push_cast; ring
  have hper_j : ∀ j : ℕ,
      Summable (fun x : ℕ => if inCrossingZone b j x then (1 / (x : ℝ)) * syrDensity j x else 0) ∧
      (∑' x : ℕ, if inCrossingZone b j x then (1 / (x : ℝ)) * syrDensity j x else 0) ≤
        (2 + 2 * (j : ℝ) * Real.log 3) +
        16 * (1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3) * (1 / 3 : ℝ) ^ j := by
    intro j
    -- Range 1: `3^(j + b) ≤ x < 3^(3 * j + b)`
    set R1 := (Finset.Ico (3 ^ (j + b)) (3 ^ (3 * j + b))).filter (fun x => x % 2 = 1)
    have hR1_le : ∑ x ∈ R1, (1 / (x : ℝ)) * syrDensity j x ≤ 2 + 2 * (j : ℝ) * Real.log 3 := by
      let g : ZMod (3 ^ (j + b)) → ℝ := fun z => syrDensityMod j (coarseProjLe (Nat.le_add_right j b) z)
      have hg_nn : ∀ z, 0 ≤ g z := fun z => mul_nonneg (by positivity) (syrLaw_nonneg j _)
      have hhm : haarMean (j + b) g = 1 := by
        unfold haarMean g
        rw [coarseProjLe_sum (Nat.le_add_right j b), Nat.add_sub_cancel_left]
        have hsum_rho : ∑ z : ZMod (3 ^ j), syrDensityMod j z = (3 : ℝ) ^ j := by
          unfold syrDensityMod; rw [← Finset.mul_sum, Collatz.Theory.syrLaw_sum_one, mul_one]
        rw [hsum_rho, mul_comm ((3 : ℝ) ^ b), ← pow_add, ← zpow_natCast (3 : ℝ) (j + b),
          ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
      have hharm := odd_harmonic_periodic_sum_le (j + b) (3 ^ (2 * j)) (Nat.one_le_pow _ 3 (by decide)) hg_nn
      rw [hhm, mul_one] at hharm
      have hR1_rew : R1 = (Finset.Ico (3 ^ (j + b)) (3 ^ (2 * j) * 3 ^ (j + b))).filter (fun x => x % 2 = 1) := by
        dsimp only [R1]; congr 2; rw [← pow_add]; congr 1; omega
      have hlog32j : Real.log ((3 ^ (2 * j) : ℕ) : ℝ) = 2 * (j : ℝ) * Real.log 3 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; push_cast; ring
      rw [hlog32j] at hharm
      rw [hR1_rew]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) hharm
      dsimp only [g]; unfold syrDensity; simp only [map_natCast]; ring
    -- Range 2: `x ≥ 3^(3 * j + b)`
    set A₀ := Nat.clog 2 (9 ^ j + 1)
    have h2A0_gt : 9 ^ j < 2 ^ A₀ := by
      have h1 : 9 ^ j + 1 ≤ 2 ^ A₀ := Nat.le_pow_clog (by decide : 1 < 2) (9 ^ j + 1)
      omega
    have hR2_part : ∀ K : ℕ,
        ∑ x ∈ Finset.range K, (if inCrossingZone b j x ∧ 3 ^ (3 * j + b) ≤ x then
            (1 / (x : ℝ)) * syrDensity j x else 0) ≤
          16 * (1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3) * (1 / 3 : ℝ) ^ j := by
      intro K
      set S_K := (Finset.range K).filter (fun x => inCrossingZone b j x ∧ 3 ^ (3 * j + b) ≤ x)
      have hrew : ∑ x ∈ Finset.range K, (if inCrossingZone b j x ∧ 3 ^ (3 * j + b) ≤ x then
            (1 / (x : ℝ)) * syrDensity j x else 0) =
          ∑ x ∈ S_K, (1 / (x : ℝ)) * syrDensity j x := by
        rw [Finset.sum_filter]
      rw [hrew]
      have hmaps : ∀ x ∈ S_K, syr x ∈ Finset.Icc 1 (3 ^ (j + b + 1)) := by
        intro x hx
        have hcz := (Finset.mem_filter.mp hx).2.1
        rw [Finset.mem_Icc]
        exact ⟨by have := (syr_spec_38a x).2; omega, hcz.2.2.le⟩
      have hterm : ∀ x ∈ S_K, A₀ ≤ syrVal x ∧
          (1 / (x : ℝ)) * syrDensity j x ≤ (3 : ℝ) ^ j * 4 * (1 / (syr x : ℝ)) * (1 / (2 : ℝ) ^ syrVal x) := by
        intro x hx
        have hmem := (Finset.mem_filter.mp hx).2
        have hsp := (syr_spec_38a x).1
        have hgeA0 : A₀ ≤ syrVal x := by
          by_contra hlt; push Not at hlt
          have h2le : 2 ^ syrVal x ≤ 9 ^ j := by
            have hlt1 : 2 ^ syrVal x < 9 ^ j + 1 :=
              (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hlt
            omega
          have h93 : 9 ^ j * 3 ^ (j + b + 1) = 3 * 3 ^ (3 * j + b) := by
            have h9 : 9 ^ j = 3 ^ (2 * j) := by rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_mul]
            rw [h9, ← pow_add, ← pow_succ']; congr 1; omega
          have hlt2 : 2 ^ syrVal x * syr x < 9 ^ j * 3 ^ (j + b + 1) :=
            Nat.mul_lt_mul_of_le_of_lt h2le hmem.1.2.2 (by positivity)
          rw [h93] at hlt2; omega
        refine ⟨hgeA0, ?_⟩
        have hx_pos : (0 : ℝ) < (x : ℝ) := by
          have : 1 ≤ x := by have := hmem.1.1; omega
          exact_mod_cast this
        have h4x : (2 : ℝ) ^ syrVal x * (syr x : ℝ) ≤ 4 * (x : ℝ) := by
          have h1 : 2 ^ syrVal x * syr x = 3 * x + 1 := hsp
          have hx1 : 1 ≤ x := by have := hmem.1.1; omega
          exact_mod_cast (show 2 ^ syrVal x * syr x ≤ 4 * x by omega)
        have hinv : 1 / (x : ℝ) ≤ 4 * (1 / (syr x : ℝ)) * (1 / (2 : ℝ) ^ syrVal x) := by
          have hy_pos : (0 : ℝ) < (syr x : ℝ) := by exact_mod_cast (show 0 < syr x by have := (syr_spec_38a x).2; omega)
          have h2_pos : (0 : ℝ) < (2 : ℝ) ^ syrVal x := by positivity
          rw [show 4 * (1 / (syr x : ℝ)) * (1 / (2 : ℝ) ^ syrVal x) = 4 / ((2 : ℝ) ^ syrVal x * (syr x : ℝ)) by ring,
            div_le_div_iff₀ hx_pos (by positivity)]
          linarith
        calc (1 / (x : ℝ)) * syrDensity j x
            ≤ (4 * (1 / (syr x : ℝ)) * (1 / (2 : ℝ) ^ syrVal x)) * (3 : ℝ) ^ j :=
              mul_le_mul hinv (hrho_le_pow j x) (syrDensity_nonneg j x) (by positivity)
          _ = (3 : ℝ) ^ j * 4 * (1 / (syr x : ℝ)) * (1 / (2 : ℝ) ^ syrVal x) := by ring
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfib_le : ∀ y ∈ Finset.Icc 1 (3 ^ (j + b + 1)),
          ∑ x ∈ S_K.filter (fun x => syr x = y), (1 / (x : ℝ)) * syrDensity j x ≤
            (3 : ℝ) ^ j * 4 * (1 / (y : ℝ)) * (2 / (9 : ℝ) ^ j) := by
        intro y _
        have hinj : Set.InjOn (fun x => syrVal x - A₀) (S_K.filter (fun x => syr x = y) : Set ℕ) := by
          intro x₁ hx₁ x₂ hx₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
          have h1 := (syr_spec_38a x₁).1; have h2 := (syr_spec_38a x₂).1
          have hsub : syrVal x₁ - A₀ = syrVal x₂ - A₀ := heq
          have ha1 : A₀ ≤ syrVal x₁ := (hterm x₁ hx₁.1).1
          have ha2 : A₀ ≤ syrVal x₂ := (hterm x₂ hx₂.1).1
          have hveq : syrVal x₁ = syrVal x₂ := by omega
          rw [hx₁.2] at h1; rw [hx₂.2, ← hveq] at h2; omega
        have hgeom : HasSum (fun k : ℕ => (1 : ℝ) / (2 : ℝ) ^ (A₀ + k)) (2 / (2 : ℝ) ^ A₀) := by
          have h0 : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k) 2 := by
            have h1 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
            rwa [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h1
          have h1 := h0.mul_left (1 / (2 : ℝ) ^ A₀)
          rw [show (1 / (2 : ℝ) ^ A₀) * 2 = 2 / (2 : ℝ) ^ A₀ by ring] at h1
          refine h1.congr_fun fun k => ?_
          rw [pow_add, one_div_pow]; ring
        have hsum_2 : ∑ x ∈ S_K.filter (fun x => syr x = y), (1 / (2 : ℝ) ^ syrVal x) ≤ 2 / (9 : ℝ) ^ j := by
          have hrew2 : ∑ x ∈ S_K.filter (fun x => syr x = y), (1 / (2 : ℝ) ^ syrVal x) =
              ∑ x ∈ S_K.filter (fun x => syr x = y), (1 / (2 : ℝ) ^ (A₀ + (syrVal x - A₀))) :=
            Finset.sum_congr rfl fun x hx => by
              rw [Nat.add_sub_of_le (hterm x (Finset.mem_filter.mp hx).1).1]
          rw [hrew2, ← Finset.sum_image hinj (f := fun k => (1 : ℝ) / (2 : ℝ) ^ (A₀ + k))]
          have hle1 := (hgeom.summable.sum_le_tsum
            ((S_K.filter (fun x => syr x = y)).image (fun x => syrVal x - A₀))
            fun _ _ => by positivity).trans_eq hgeom.tsum_eq
          have h2A0R : (9 : ℝ) ^ j ≤ (2 : ℝ) ^ A₀ := by exact_mod_cast h2A0_gt.le
          exact hle1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) h2A0R)
        calc ∑ x ∈ S_K.filter (fun x => syr x = y), (1 / (x : ℝ)) * syrDensity j x
            ≤ ∑ x ∈ S_K.filter (fun x => syr x = y),
                (3 : ℝ) ^ j * 4 * (1 / (y : ℝ)) * (1 / (2 : ℝ) ^ syrVal x) := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hxy := (Finset.mem_filter.mp hx).2
              simpa [hxy] using (hterm x (Finset.mem_filter.mp hx).1).2
          _ = (3 : ℝ) ^ j * 4 * (1 / (y : ℝ)) * ∑ x ∈ S_K.filter (fun x => syr x = y), (1 / (2 : ℝ) ^ syrVal x) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (3 : ℝ) ^ j * 4 * (1 / (y : ℝ)) * (2 / (9 : ℝ) ^ j) :=
              mul_le_mul_of_nonneg_left hsum_2 (by positivity)
      have hharm_y := harmonic_sum_le_one_add_log_38a (Nat.one_le_pow (j + b + 1) 3 (by decide))
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hharm_y
      calc ∑ y ∈ Finset.Icc (1 : ℕ) (3 ^ (j + b + 1)), ∑ x ∈ S_K.filter (fun x => syr x = y), (1 / (x : ℝ)) * syrDensity j x
          ≤ ∑ y ∈ Finset.Icc (1 : ℕ) (3 ^ (j + b + 1)), (3 : ℝ) ^ j * 4 * (1 / (y : ℝ)) * (2 / (9 : ℝ) ^ j) :=
            Finset.sum_le_sum hfib_le
        _ = ((3 : ℝ) ^ j * 4 * (2 / (9 : ℝ) ^ j)) * ∑ y ∈ Finset.Icc (1 : ℕ) (3 ^ (j + b + 1)), (1 / (y : ℝ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ((3 : ℝ) ^ j * 4 * (2 / (9 : ℝ) ^ j)) * (1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3) :=
            mul_le_mul_of_nonneg_left hharm_y (by positivity)
        _ ≤ 16 * (1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3) * (1 / 3 : ℝ) ^ j := by
            have h39 : (3 : ℝ) ^ j / (9 : ℝ) ^ j = (1 / 3 : ℝ) ^ j := by
              rw [← div_pow]; norm_num
            have heq : ((3 : ℝ) ^ j * 4 * (2 / (9 : ℝ) ^ j)) * (1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3) =
                8 * (1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3) * ((3 : ℝ) ^ j / (9 : ℝ) ^ j) := by ring
            rw [heq, h39]
            have hlog3_nn : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
            have h1_nn : 0 ≤ (1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3) * (1 / 3 : ℝ) ^ j := by positivity
            linarith
    have hnn_x : ∀ x : ℕ, 0 ≤ if inCrossingZone b j x then (1 / (x : ℝ)) * syrDensity j x else 0 := fun x => by
      split_ifs <;> [exact mul_nonneg (by positivity) (syrDensity_nonneg j x); exact le_rfl]
    have hpart_tot : ∀ K : ℕ,
        ∑ x ∈ Finset.range K, (if inCrossingZone b j x then (1 / (x : ℝ)) * syrDensity j x else 0) ≤
          (2 + 2 * (j : ℝ) * Real.log 3) +
          16 * (1 + ((j + b + 1 : ℕ) : ℝ) * Real.log 3) * (1 / 3 : ℝ) ^ j := by
      intro K
      have hsplit : ∑ x ∈ Finset.range K, (if inCrossingZone b j x then (1 / (x : ℝ)) * syrDensity j x else 0) =
          (∑ x ∈ Finset.range K, if inCrossingZone b j x ∧ x < 3 ^ (3 * j + b) then (1 / (x : ℝ)) * syrDensity j x else 0) +
          (∑ x ∈ Finset.range K, if inCrossingZone b j x ∧ 3 ^ (3 * j + b) ≤ x then (1 / (x : ℝ)) * syrDensity j x else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hcz : inCrossingZone b j x
        · by_cases hlt : x < 3 ^ (3 * j + b)
          · simp [hcz, hlt, show ¬ 3 ^ (3 * j + b) ≤ x by omega]
          · simp [hcz, hlt, show 3 ^ (3 * j + b) ≤ x by omega]
        · simp [hcz]
      rw [hsplit]
      have h1_le : ∑ x ∈ Finset.range K, (if inCrossingZone b j x ∧ x < 3 ^ (3 * j + b) then
            (1 / (x : ℝ)) * syrDensity j x else 0) ≤ ∑ x ∈ R1, (1 / (x : ℝ)) * syrDensity j x := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (s := (Finset.range K).filter (fun x => inCrossingZone b j x ∧ x < 3 ^ (3 * j + b)))
          (t := R1) ?_ (fun x _ _ => mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg x)) (syrDensity_nonneg j x))
        intro x hx
        have hmem := (Finset.mem_filter.mp hx).2
        rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨hmem.1.2.1, hmem.2⟩, hmem.1.1⟩
      exact add_le_add (h1_le.trans hR1_le) (hR2_part K)
    have hsx := summable_of_sum_range_le hnn_x hpart_tot
    exact ⟨hsx, hsx.tsum_le_of_sum_range_le hpart_tot⟩
  have hsum_j : Summable (fun j : ℕ => (2 / 3 : ℝ) ^ j * ∑' x : ℕ,
      if inCrossingZone b j x then (1 / (x : ℝ)) * syrDensity j x else 0) :=
    hmaj_sum.of_nonneg_of_le
      (fun j => mul_nonneg (by positivity) (tsum_nonneg fun x => by
        split_ifs <;> [exact mul_nonneg (by positivity) (syrDensity_nonneg j x); exact le_rfl]))
      (fun j => mul_le_mul_of_nonneg_left (hper_j j).2 (by positivity))
  refine ⟨(∑' j : ℕ, maj j) + 1, ?_, fun j => (hper_j j).1, hsum_j, ?_⟩
  · have hlog3_nn : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
    have hnn : 0 ≤ ∑' j : ℕ, maj j := tsum_nonneg fun j => by
      dsimp only [maj]
      exact mul_nonneg (by positivity)
        (add_nonneg (add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg j)) hlog3_nn))
          (mul_nonneg (mul_nonneg (by norm_num)
            (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hlog3_nn))) (by positivity)))
    linarith
  · have hle := hsum_j.tsum_le_tsum
      (fun j => mul_le_mul_of_nonneg_left (hper_j j).2 (by positivity)) hmaj_sum
    linarith

/-- Uniform `O(1)` bound (independent of `X ≥ 1` and `N : ℕ`) on the `χ_3`-weighted
truncated-log sum over positive phase slices `1 ≤ t ≤ N`. -/
private theorem chi3_log_cutoff_uniform_bound_38a (B : DivComp) {r : ℕ} (hr : inDivComp B r) :
    ∃ C₁ : ℝ, ∀ X : ℕ, 1 ≤ X → ∀ N : ℕ,
      |∑ t ∈ Finset.Icc 1 N, ∑' y : ℕ,
        if inPhaseSliceZ r (t : ℤ) y then
          divWeight B y * chi3 y * min (Real.log (y : ℝ)) (Real.log (X : ℝ)) else 0| ≤ C₁ := by
  let chi3Mod : ZMod (3 ^ 1) → ℝ := fun z => if z = 0 then -1 else if z = 1 then 0 else 1
  have hmean_chi3 : ∑ z : ZMod (3 ^ 1), chi3Mod z = 0 := by
    have hval : (∑ z : Fin 3, if (z : ZMod 3) = 0 then (-1 : ℝ) else if (z : ZMod 3) = 1 then 0 else 1) = 0 := by
      rw [Fin.sum_univ_three]
      have h20 : ((2 : Fin 3) : ZMod 3) ≠ 0 := by decide
      have h21 : ((2 : Fin 3) : ZMod 3) ≠ 1 := by decide
      simp [h20, h21]
    exact hval
  have hchi3_eq : ∀ y : ℕ, chi3 y = chi3Mod (y : ZMod (3 ^ 1)) := by
    intro y
    unfold chi3; dsimp only [chi3Mod]
    have hmod : y % 3 < 3 := Nat.mod_lt y (by decide)
    have hcast : (y : ZMod (3 ^ 1)) = ((y % 3 : ℕ) : ZMod (3 ^ 1)) := by
      refine (ZMod.natCast_eq_natCast_iff _ _ _).mpr ?_
      simpa using (Nat.mod_modEq y 3).symm
    rw [hcast]
    interval_cases h : y % 3
    · simp
    · simp
    · have h20 : (2 : ZMod (3 ^ 1)) ≠ 0 := by decide
      have h21 : (2 : ZMod (3 ^ 1)) ≠ 1 := by decide
      simp [h20, h21]
  obtain ⟨C_m, hCm_pos, hmaster⟩ := master_crossing_discrepancy_bound 1 chi3Mod hmean_chi3
  obtain ⟨C_err, hCerr_pos, hCerr_x, hCerr_j, hCerr_tot⟩ := crossing_zone_exp_rho_sum_le_38a 1
  refine ⟨C_m + C_err, fun X hX N => ?_⟩
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  let BX : ℕ → ℝ := fun y => min (Real.log (y : ℝ)) (Real.log (X : ℝ))
  let WX : ℕ → ℕ → ℕ → ℝ := fun x j s =>
    max 0 (min (Real.log (x : ℝ) + (s : ℝ) * Real.log 2 - (j : ℝ) * Real.log 3) (Real.log (X : ℝ)))
  have hWX_le_lin : ∀ x j s : ℕ, |WX x j s| ≤ 1 + Real.log (x : ℝ) + (s : ℝ) := by
    intro x j s
    have hnn : 0 ≤ WX x j s := le_max_left _ _
    rw [abs_of_nonneg hnn]
    have hlogx_nn : 0 ≤ Real.log (x : ℝ) := by
      cases x with
      | zero => simp
      | succ k => exact Real.log_nonneg (by exact_mod_cast (Nat.succ_pos k))
    have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlog3_nn : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
    refine max_le (by linarith [Nat.cast_nonneg (α := ℝ) s]) ?_
    exact (min_le_left _ _).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) j])
  have hWX_bdd : ∀ j x s : ℕ, inCrossingZone 1 j x → |WX x j s| ≤ Real.log (X : ℝ) := fun j x s _ => by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le hlogX_nn (min_le_right _ _)
  have hWX_eq_on_cz : ∀ j x s : ℕ, inCrossingZone 1 j x →
      WX x j s = min (Real.log (x : ℝ) + (s : ℝ) * Real.log 2 - (j : ℝ) * Real.log 3) (Real.log (X : ℝ)) := by
    intro j x s hcz
    have hx_ge : (3 : ℝ) ^ j ≤ (x : ℝ) := by
      have : 3 ^ j ≤ 3 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ j)
      exact_mod_cast this.trans hcz.2.1
    have hlogx : (j : ℝ) * Real.log 3 ≤ Real.log (x : ℝ) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hx_ge
    have hlog2_nn : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    exact max_eq_right (le_min (by nlinarith [Nat.cast_nonneg (α := ℝ) s]) hlogX_nn)
  obtain ⟨hsum_s, hsum_x, hsum_j, htot_le⟩ := hmaster WX hWX_le_lin
  -- For each `t ∈ Icc 1 N`, split into main term (`WX`) + log-approximation error (`BX - WX`)
  have hslice_bound : ∀ t : ℤ,
      |∑' y : ℕ, if inPhaseSliceZ r t y then divWeight B y * chi3 y * BX y else 0| ≤
      (∑' j : ℕ, ∑' x : ℕ, if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
          ∑' s : ℕ, (1 / (x : ℝ)) * |WX x j s| * |syrStepOpShellMod 1 j s chi3Mod (x : ZMod (3 ^ (j + 1)))|
        else 0) +
      (∑' j : ℕ, (2 / 3 : ℝ) ^ j * ∑' x : ℕ,
        if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
          (1 / (x : ℝ)) * syrDensity j x else 0) := by
    intro t
    have hsp := (phaseMass_spec B hr t).1.summable
    have hBX_bdd : ∀ y : ℕ, inPhaseSliceZ r t y → 0 ≤ BX y ∧ BX y ≤ Real.log (X : ℝ) := fun y hy =>
      ⟨le_min (Real.log_nonneg (by exact_mod_cast (show 1 ≤ y by have := hy.1; omega))) hlogX_nn, min_le_right _ _⟩
    have hchi3_le1 : ∀ y : ℕ, |chi3 y| ≤ 1 := fun y => by unfold chi3; split_ifs <;> norm_num
    -- On `y < 3`, the only odd integer is `y = 1` where `BX 1 = 0`, so `y < 3` contributes 0!
    have hlt3_zero : ∀ y : ℕ, inPhaseSliceZ r t y → y < 3 → BX y = 0 := fun y hy hlt => by
      have hy1 : y = 1 := by have := hy.1; omega
      subst hy1; dsimp only [BX]; simp [min_eq_left hlogX_nn]
    let mainF : ℕ → ℝ := fun y =>
      if inPhaseSliceZ r t y ∧ 3 ^ 1 ≤ y then
        divWeight B y * chi3Mod (y : ZMod (3 ^ 1)) *
          WX (syrOdd y (crossingDepth 1 y)) (crossingDepth 1 y) (syrValSum y (crossingDepth 1 y))
      else 0
    let errF : ℕ → ℝ := fun y =>
      if inPhaseSliceZ r t y ∧ 3 ^ 1 ≤ y then
        divWeight B y * chi3 y *
          (BX y - WX (syrOdd y (crossingDepth 1 y)) (crossingDepth 1 y) (syrValSum y (crossingDepth 1 y)))
      else 0
    have hmain_sum : Summable mainF := by
      refine (hsp.mul_right (Real.log (X : ℝ))).of_norm_bounded fun y => ?_
      dsimp only [mainF]
      rw [Real.norm_eq_abs]
      by_cases h : inPhaseSliceZ r t y ∧ 3 ^ 1 ≤ y
      · simp only [h.1, h.2, and_self, ↓reduceIte, abs_mul, abs_of_nonneg (divWeight_nonneg B y), ← hchi3_eq y]
        have hcz := crossingDepth_spec h.1.1 h.2
        calc divWeight B y * |chi3 y| * |WX _ _ _|
            ≤ divWeight B y * 1 * Real.log (X : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hchi3_le1 y) (divWeight_nonneg B y))
                (hWX_bdd _ _ _ hcz) (abs_nonneg _) (mul_nonneg (divWeight_nonneg B y) zero_le_one)
          _ = divWeight B y * Real.log (X : ℝ) := by ring
      · simp only [h, ↓reduceIte, abs_zero]
        split_ifs
        · exact mul_nonneg (divWeight_nonneg B y) hlogX_nn
        · simp
    have herr_sum : Summable errF := by
      refine (hsp.mul_right (2 * Real.log (X : ℝ))).of_norm_bounded fun y => ?_
      dsimp only [errF]
      rw [Real.norm_eq_abs]
      by_cases h : inPhaseSliceZ r t y ∧ 3 ^ 1 ≤ y
      · simp only [h.1, h.2, and_self, ↓reduceIte, abs_mul, abs_of_nonneg (divWeight_nonneg B y)]
        have hcz := crossingDepth_spec h.1.1 h.2
        have hdiff_le : |BX y - WX (syrOdd y (crossingDepth 1 y)) (crossingDepth 1 y) (syrValSum y (crossingDepth 1 y))| ≤
            2 * Real.log (X : ℝ) := by
          have hb1 := hBX_bdd y h.1
          have hb2 := hWX_bdd _ _ (syrValSum y (crossingDepth 1 y)) hcz
          have habs := abs_sub_le (BX y) 0 (WX (syrOdd y (crossingDepth 1 y)) (crossingDepth 1 y) (syrValSum y (crossingDepth 1 y)))
          rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hb1.1] at habs
          linarith
        calc divWeight B y * |chi3 y| * |BX y - WX _ _ _|
            ≤ divWeight B y * 1 * (2 * Real.log (X : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hchi3_le1 y) (divWeight_nonneg B y))
                hdiff_le (abs_nonneg _) (mul_nonneg (divWeight_nonneg B y) zero_le_one)
          _ = divWeight B y * (2 * Real.log (X : ℝ)) := by ring
      · simp only [h, ↓reduceIte, abs_zero]
        split_ifs
        · exact mul_nonneg (divWeight_nonneg B y) (by linarith)
        · simp
    have hdecomp : (∑' y : ℕ, if inPhaseSliceZ r t y then divWeight B y * chi3 y * BX y else 0) =
        (∑' y : ℕ, mainF y) + (∑' y : ℕ, errF y) := by
      rw [← hmain_sum.tsum_add herr_sum]
      refine tsum_congr fun y => ?_
      dsimp only [mainF, errF]
      by_cases hy : inPhaseSliceZ r t y
      · by_cases h3 : 3 ^ 1 ≤ y
        · simp only [hy, h3, and_self, ↓reduceIte, ← hchi3_eq y]; ring
        · have hlt : y < 3 := by omega
          simp only [hy, h3, and_false, ↓reduceIte, hlt3_zero y hy hlt, mul_zero, add_zero]
      · simp [hy]
    have hmain_le : |∑' y : ℕ, mainF y| ≤
        ∑' j : ℕ, ∑' x : ℕ, if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
          ∑' s : ℕ, (1 / (x : ℝ)) * |WX x j s| * |syrStepOpShellMod 1 j s chi3Mod (x : ZMod (3 ^ (j + 1)))|
        else 0 :=
      phase_slice_crossing_tail_weighted_bound_38a B hr 1 chi3Mod WX t (Real.log (X : ℝ)) hlogX_nn hWX_bdd
        hsum_s hsum_x hsum_j
    -- Bound `|∑'_y errF y|` by grouping over `(j, x)` using `crossing_log_approx` + `divWeight_backward_fiber_hasSum`!
    have herr_le : |∑' y : ℕ, errF y| ≤
        ∑' j : ℕ, (2 / 3 : ℝ) ^ j * ∑' x : ℕ,
          if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
            (1 / (x : ℝ)) * syrDensity j x else 0 := by
      have hmin_lip : ∀ a c d : ℝ, |min a d - min c d| ≤ |a - c| := fun a c d => by
        rcases le_total a d with ha | ha <;> rcases le_total c d with hc | hc
        · rw [min_eq_left ha, min_eq_left hc]
        · rw [min_eq_left ha, min_eq_right hc, abs_le]
          have h1 := abs_le.mp (le_refl |a - c|)
          constructor <;> linarith
        · rw [min_eq_right ha, min_eq_left hc, abs_le]
          have h1 := abs_le.mp (le_refl |a - c|)
          constructor <;> linarith
        · rw [min_eq_right ha, min_eq_right hc, sub_self, abs_zero]; exact abs_nonneg _
      have hpt_err : ∀ y : ℕ, ‖errF y‖ ≤
          if inPhaseSliceZ r t y ∧ 3 ^ 1 ≤ y then
            (2 / 3 : ℝ) ^ (crossingDepth 1 y) * divWeight B y else 0 := by
        intro y
        dsimp only [errF]; rw [Real.norm_eq_abs]
        by_cases h : inPhaseSliceZ r t y ∧ 3 ^ 1 ≤ y
        · simp only [h.1, h.2, and_self, ↓reduceIte, abs_mul, abs_of_nonneg (divWeight_nonneg B y)]
          have hcz := crossingDepth_spec h.1.1 h.2
          rw [hWX_eq_on_cz _ _ _ hcz]
          have hlip := hmin_lip (Real.log (y : ℝ))
            (Real.log (syrOdd y (crossingDepth 1 y) : ℝ) + (syrValSum y (crossingDepth 1 y) : ℝ) * Real.log 2 -
              (crossingDepth 1 y : ℝ) * Real.log 3) (Real.log (X : ℝ))
          have hca := crossing_log_approx h.1.1 hcz
          have habs_ca : |Real.log (y : ℝ) - (Real.log (syrOdd y (crossingDepth 1 y) : ℝ) +
              (syrValSum y (crossingDepth 1 y) : ℝ) * Real.log 2 - (crossingDepth 1 y : ℝ) * Real.log 3)| ≤
              (2 / 3 : ℝ) ^ (crossingDepth 1 y) := by
            rw [abs_sub_comm, abs_of_nonneg hca.1]
            exact hca.2.trans (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) (crossingDepth 1 y)])
          calc divWeight B y * |chi3 y| * |BX y - _|
              ≤ divWeight B y * 1 * (2 / 3 : ℝ) ^ (crossingDepth 1 y) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hchi3_le1 y) (divWeight_nonneg B y))
                  (hlip.trans habs_ca) (abs_nonneg _) (mul_nonneg (divWeight_nonneg B y) zero_le_one)
            _ = (2 / 3 : ℝ) ^ (crossingDepth 1 y) * divWeight B y := by ring
        · simp only [h, ↓reduceIte, abs_zero, le_rfl]
      -- Sum `‖errF y‖` by grouping over unique `(j, x)` via finite partial sums (`sum_range_le`)
      have hpart_err : ∀ K : ℕ,
          ∑ y ∈ Finset.range K, ‖errF y‖ ≤
          ∑' j : ℕ, (2 / 3 : ℝ) ^ j * ∑' x : ℕ,
            if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
              (1 / (x : ℝ)) * syrDensity j x else 0 := by
        intro K
        set J := (Finset.range K).sup (crossingDepth 1) + 1
        have hsum_K : ∑ y ∈ Finset.range K, ‖errF y‖ ≤
            ∑ j ∈ Finset.range J, (2 / 3 : ℝ) ^ j * ∑ y ∈ Finset.range K,
              if inPhaseSliceZ r t y ∧ 3 ^ 1 ≤ y ∧ crossingDepth 1 y = j then divWeight B y else 0 := by
          calc ∑ y ∈ Finset.range K, ‖errF y‖
              ≤ ∑ y ∈ Finset.range K, if inPhaseSliceZ r t y ∧ 3 ^ 1 ≤ y then
                  (2 / 3 : ℝ) ^ (crossingDepth 1 y) * divWeight B y else 0 :=
                Finset.sum_le_sum fun y _ => hpt_err y
            _ = ∑ y ∈ Finset.range K, ∑ j ∈ Finset.range J,
                  if inPhaseSliceZ r t y ∧ 3 ^ 1 ≤ y ∧ crossingDepth 1 y = j then
                    (2 / 3 : ℝ) ^ j * divWeight B y else 0 := by
                refine Finset.sum_congr rfl fun y hy => ?_
                have hltJ : crossingDepth 1 y < J := by
                  have hle := Finset.le_sup (f := crossingDepth 1) hy
                  dsimp only [J]; omega
                rw [Finset.sum_eq_single (crossingDepth 1 y)]
                · by_cases h : inPhaseSliceZ r t y ∧ 3 ^ 1 ≤ y <;> simp [h]
                · intro j _ hne; simp [Ne.symm hne]
                · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hltJ))
            _ = ∑ j ∈ Finset.range J, (2 / 3 : ℝ) ^ j * ∑ y ∈ Finset.range K,
                  if inPhaseSliceZ r t y ∧ 3 ^ 1 ≤ y ∧ crossingDepth 1 y = j then divWeight B y else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
        have hper_jK : ∀ j ∈ Finset.range J,
            (∑ y ∈ Finset.range K, if inPhaseSliceZ r t y ∧ 3 ^ 1 ≤ y ∧ crossingDepth 1 y = j then divWeight B y else 0) ≤
            ∑' x : ℕ, if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
              (1 / (x : ℝ)) * syrDensity j x else 0 := by
          intro j _
          set Xset := (Finset.range K).image (fun y => syrOdd y j)
          have hfib : (∑ y ∈ Finset.range K, if inPhaseSliceZ r t y ∧ 3 ^ 1 ≤ y ∧ crossingDepth 1 y = j then divWeight B y else 0) =
              ∑ x ∈ Xset, ∑ y ∈ Finset.range K,
                if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x ∧ y % 2 = 1 ∧ syrOdd y j = x ∧
                   inPhaseSliceZ r t y ∧ 3 ^ 1 ≤ y ∧ crossingDepth 1 y = j then divWeight B y else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y hy => ?_
            by_cases h : inPhaseSliceZ r t y ∧ 3 ^ 1 ≤ y ∧ crossingDepth 1 y = j
            · have hcz : inCrossingZone 1 j (syrOdd y j) := h.2.2 ▸ crossingDepth_spec h.1.1 h.2.1
              have hxs : inPhaseSliceZ r (t + (j : ℤ)) (syrOdd y j) := by
                have := (inPhaseSliceZ_syrOdd_iff_38a r (t + (j : ℤ)) h.1.1 j).mp
                exact this (by simpa using h.1)
              rw [Finset.sum_eq_single (syrOdd y j)]
              · simp [h, hcz, hxs, h.1.1]
              · intro x _ hne; simp [Ne.symm hne]
              · intro hnot; exact False.elim (hnot (Finset.mem_image_of_mem _ hy))
            · simp only [h, ↓reduceIte]
              symm; refine Finset.sum_eq_zero fun x _ => ?_
              split_ifs with hc
              · exact False.elim hc.2.2.2.2
              · rfl
          rw [hfib]
          have hsub_x : Summable (fun x : ℕ => if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
              (1 / (x : ℝ)) * syrDensity j x else 0) :=
            (hCerr_x j).of_nonneg_of_le
              (fun x => by
                by_cases h : inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x
                · simp only [h.1, h.2, and_self, ↓reduceIte]; exact mul_nonneg (by positivity) (syrDensity_nonneg j x)
                · simp only [h, ↓reduceIte, le_rfl])
              fun x => by
                by_cases h : inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x
                · simp only [h.1, h.2, and_self, ↓reduceIte, le_rfl]
                · simp only [h, ↓reduceIte]
                  by_cases h1 : inCrossingZone 1 j x
                  · simp only [h1, ↓reduceIte]; exact mul_nonneg (by positivity) (syrDensity_nonneg j x)
                  · simp only [h1, ↓reduceIte, le_rfl]
          refine (Finset.sum_le_sum fun x _ => ?_).trans
            (hsub_x.sum_le_tsum Xset fun x _ => by
              by_cases h : inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x
              · simp only [h.1, h.2, and_self, ↓reduceIte]; exact mul_nonneg (by positivity) (syrDensity_nonneg j x)
              · simp only [h, ↓reduceIte, le_rfl])
          by_cases hx : inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x
          · have hR_eq : (if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
                (1 / (x : ℝ)) * syrDensity j x else 0) = (1 / (x : ℝ)) * syrDensity j x := by
              simp only [hx.1, hx.2, and_self, ↓reduceIte]
            rw [hR_eq]
            have hbw := divWeight_backward_fiber_hasSum B (inPhaseSliceZ_inDivComp hr hx.2) j
            calc ∑ y ∈ Finset.range K, (if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x ∧
                    y % 2 = 1 ∧ syrOdd y j = x ∧ inPhaseSliceZ r t y ∧ 3 ^ 1 ≤ y ∧ crossingDepth 1 y = j then
                    divWeight B y else 0)
                ≤ ∑ y ∈ Finset.range K, if y % 2 = 1 ∧ syrOdd y j = x then divWeight B y else 0 := by
                  refine Finset.sum_le_sum fun y _ => ?_
                  split_ifs with h1 h2
                  · exact le_rfl
                  · exact False.elim (h2 ⟨h1.2.2.1, h1.2.2.2.1⟩)
                  · exact divWeight_nonneg B y
                  · exact le_rfl
              _ ≤ divWeight B x * syrDensity j x :=
                  (hbw.summable.sum_le_tsum (Finset.range K) fun _ _ => by
                    split_ifs <;> [exact divWeight_nonneg B _; exact le_rfl]).trans_eq hbw.tsum_eq
              _ ≤ (1 / (x : ℝ)) * syrDensity j x :=
                  mul_le_mul_of_nonneg_right (divWeight_le_inv B x) (syrDensity_nonneg j x)
          · simp only [hx, ↓reduceIte]
            have h0 : ∑ y ∈ Finset.range K, (if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x ∧
                y % 2 = 1 ∧ syrOdd y j = x ∧ inPhaseSliceZ r t y ∧ 3 ^ 1 ≤ y ∧ crossingDepth 1 y = j then
                divWeight B y else 0) = 0 :=
              Finset.sum_eq_zero fun y _ => by
                split_ifs with hc
                · exact False.elim (hx ⟨hc.1, hc.2.1⟩)
                · rfl
            rw [h0]
        have hsub_j : Summable (fun j : ℕ => (2 / 3 : ℝ) ^ j * ∑' x : ℕ,
            if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
              (1 / (x : ℝ)) * syrDensity j x else 0) :=
          hCerr_j.of_nonneg_of_le
            (fun j => mul_nonneg (by positivity) (tsum_nonneg fun x => by
              split_ifs <;> [exact mul_nonneg (by positivity) (syrDensity_nonneg j x); exact le_rfl]))
            fun j => mul_le_mul_of_nonneg_left (by
              have hsub_x : Summable (fun x : ℕ => if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
                  (1 / (x : ℝ)) * syrDensity j x else 0) :=
                (hCerr_x j).of_nonneg_of_le
                  (fun x => by split_ifs <;> [exact mul_nonneg (by positivity) (syrDensity_nonneg j x); exact le_rfl])
                  fun x => by
                    by_cases h : inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x
                    · simp only [h.1, h.2, and_self, ↓reduceIte, le_rfl]
                    · simp only [h, ↓reduceIte]
                      split_ifs <;> [exact mul_nonneg (by positivity) (syrDensity_nonneg j x); exact le_rfl]
              exact hsub_x.tsum_le_tsum (fun x => by
                by_cases h : inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x
                · simp only [h.1, h.2, and_self, ↓reduceIte, le_rfl]
                · simp only [h, ↓reduceIte]
                  split_ifs <;> [exact mul_nonneg (by positivity) (syrDensity_nonneg j x); exact le_rfl]) (hCerr_x j))
              (by positivity)
        calc ∑ y ∈ Finset.range K, ‖errF y‖
            ≤ ∑ j ∈ Finset.range J, (2 / 3 : ℝ) ^ j * ∑ y ∈ Finset.range K,
                if inPhaseSliceZ r t y ∧ 3 ^ 1 ≤ y ∧ crossingDepth 1 y = j then divWeight B y else 0 := hsum_K
          _ ≤ ∑ j ∈ Finset.range J, (2 / 3 : ℝ) ^ j * ∑' x : ℕ,
                if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
                  (1 / (x : ℝ)) * syrDensity j x else 0 :=
              Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hper_jK j hj) (by positivity)
          _ ≤ ∑' j : ℕ, (2 / 3 : ℝ) ^ j * ∑' x : ℕ,
                if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
                  (1 / (x : ℝ)) * syrDensity j x else 0 :=
              hsub_j.sum_le_tsum (Finset.range J) fun j _ => mul_nonneg (by positivity) (tsum_nonneg fun _ => by
                split_ifs <;> [exact mul_nonneg (by positivity) (syrDensity_nonneg j _); exact le_rfl])
      have hnorm_sum := summable_of_sum_range_le (fun _ => norm_nonneg _) hpart_err
      calc |∑' y : ℕ, errF y|
          ≤ ∑' y : ℕ, ‖errF y‖ := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ _ := hnorm_sum.tsum_le_of_sum_range_le hpart_err
    rw [hdecomp]
    exact (abs_add_le _ _).trans (add_le_add hmain_le herr_le)
  -- Sum over `F = (Finset.Icc 1 N).image Nat.cast`
  set F : Finset ℤ := (Finset.Icc 1 N).image (fun t : ℕ => (t : ℤ))
  have hinj_nat : Set.InjOn (fun t : ℕ => (t : ℤ)) (Finset.Icc 1 N : Set ℕ) :=
    fun _ _ _ _ h => Int.ofNat.inj h
  have hmain_F : ∑ t ∈ F, (∑' j : ℕ, ∑' x : ℕ, if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
        ∑' s : ℕ, (1 / (x : ℝ)) * |WX x j s| * |syrStepOpShellMod 1 j s chi3Mod (x : ZMod (3 ^ (j + 1)))|
      else 0) ≤ C_m :=
    finset_sum_crossing_tail_weighted_le_38a hr 1 chi3Mod WX C_m hsum_x hsum_j htot_le F
  have herr_F : ∑ t ∈ F, (∑' j : ℕ, (2 / 3 : ℝ) ^ j * ∑' x : ℕ,
        if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
          (1 / (x : ℝ)) * syrDensity j x else 0) ≤ C_err := by
    have htx_sub : ∀ (t : ℤ) (j : ℕ), Summable (fun x : ℕ =>
        if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
          (1 / (x : ℝ)) * syrDensity j x else 0) :=
      fun t j => (hCerr_x j).of_nonneg_of_le
        (fun x => by split_ifs <;> [exact mul_nonneg (by positivity) (syrDensity_nonneg j x); exact le_rfl])
        fun x => by
          by_cases h : inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x
          · simp only [h.1, h.2, and_self, ↓reduceIte, le_rfl]
          · simp only [h, ↓reduceIte]
            split_ifs <;> [exact mul_nonneg (by positivity) (syrDensity_nonneg j x); exact le_rfl]
    have htj_sub : ∀ t : ℤ, Summable (fun j : ℕ => (2 / 3 : ℝ) ^ j * ∑' x : ℕ,
        if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
          (1 / (x : ℝ)) * syrDensity j x else 0) :=
      fun t => hCerr_j.of_nonneg_of_le
        (fun j => mul_nonneg (by positivity) (tsum_nonneg fun _ => by
          split_ifs <;> [exact mul_nonneg (by positivity) (syrDensity_nonneg j _); exact le_rfl]))
        fun j => mul_le_mul_of_nonneg_left ((htx_sub t j).tsum_le_tsum (fun x => by
          by_cases h : inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x
          · simp only [h.1, h.2, and_self, ↓reduceIte, le_rfl]
          · simp only [h, ↓reduceIte]
            split_ifs <;> [exact mul_nonneg (by positivity) (syrDensity_nonneg j x); exact le_rfl]) (hCerr_x j))
          (by positivity)
    rw [← Summable.tsum_finsetSum (fun t _ => htj_sub t)]
    refine ((summable_sum fun t _ => htj_sub t).tsum_le_tsum (fun j => ?_) hCerr_j).trans hCerr_tot
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Summable.tsum_finsetSum (fun t _ => htx_sub t j)]
    refine (summable_sum fun t _ => htx_sub t j).tsum_le_tsum (fun x => ?_) (hCerr_x j)
    by_cases hcz : inCrossingZone 1 j x
    · simp only [hcz, true_and, ↓reduceIte]
      by_cases hex : ∃ t ∈ F, inPhaseSliceZ r (t + (j : ℤ)) x
      · rcases hex with ⟨t₀, ht₀, hxt₀⟩
        rw [Finset.sum_eq_single t₀]
        · simp [hxt₀]
        · intro t _ hne
          have hnot : ¬ inPhaseSliceZ r (t + (j : ℤ)) x := fun h => by
            have := inPhaseSliceZ_unique hr h hxt₀; exact hne (by omega)
          simp [hnot]
        · intro hnot; exact False.elim (hnot ht₀)
      · push Not at hex
        have h0 : ∑ t ∈ F, (if inPhaseSliceZ r (t + (j : ℤ)) x then (1 / (x : ℝ)) * syrDensity j x else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by simp [hex t ht]
        rw [h0]; exact mul_nonneg (by positivity) (syrDensity_nonneg j x)
    · simp only [hcz, false_and, ↓reduceIte, Finset.sum_const_zero, le_rfl]
  calc |∑ t ∈ Finset.Icc 1 N, ∑' y : ℕ, if inPhaseSliceZ r (t : ℤ) y then divWeight B y * chi3 y * BX y else 0|
      ≤ ∑ t ∈ Finset.Icc 1 N, |∑' y : ℕ, if inPhaseSliceZ r (t : ℤ) y then divWeight B y * chi3 y * BX y else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t ∈ F, |∑' y : ℕ, if inPhaseSliceZ r t y then divWeight B y * chi3 y * BX y else 0| := by
        dsimp only [F]
        exact (Finset.sum_image (f := fun t : ℤ =>
          |∑' y : ℕ, if inPhaseSliceZ r t y then divWeight B y * chi3 y * BX y else 0|) hinj_nat).symm
    _ ≤ ∑ t ∈ F, ((∑' j : ℕ, ∑' x : ℕ, if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
            ∑' s : ℕ, (1 / (x : ℝ)) * |WX x j s| * |syrStepOpShellMod 1 j s chi3Mod (x : ZMod (3 ^ (j + 1)))|
          else 0) +
          (∑' j : ℕ, (2 / 3 : ℝ) ^ j * ∑' x : ℕ,
            if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
              (1 / (x : ℝ)) * syrDensity j x else 0)) :=
        Finset.sum_le_sum fun t _ => hslice_bound t
    _ = _ + _ := Finset.sum_add_distrib
    _ ≤ C_m + C_err := add_le_add hmain_F herr_F

/-- Mean-zero mod-`3` fiber drift `ψ_3(y) = L(a - 2)(y)` on `ZMod (3 ^ 1)`. -/
private noncomputable def psi3Mod : ZMod (3 ^ 1) → ℝ :=
  fun z => if z = 0 then 0 else if z = 1 then (2 / 3 : ℝ) else -(2 / 3 : ℝ)

private lemma psi3Mod_nat_eq (y : ℕ) :
    psi3Mod (y : ZMod (3 ^ 1)) =
      if y % 3 = 0 then 0 else if y % 3 = 1 then (2 / 3 : ℝ) else -(2 / 3 : ℝ) := by
  dsimp only [psi3Mod]
  have hmod : y % 3 < 3 := Nat.mod_lt y (by decide)
  have hcast : (y : ZMod (3 ^ 1)) = ((y % 3 : ℕ) : ZMod (3 ^ 1)) := by
    refine (ZMod.natCast_eq_natCast_iff _ _ _).mpr ?_
    simpa using (Nat.mod_modEq y 3).symm
  rw [hcast]
  interval_cases h : y % 3
  · simp
  · simp
  · have h20 : (2 : ZMod (3 ^ 1)) ≠ 0 := by decide
    have h21 : (2 : ZMod (3 ^ 1)) ≠ 1 := by decide
    simp [h20, h21]

/-- Uniform `O(1)` bound (independent of `X ≥ 1` and `N : ℕ`) on the `L(a - 2)`-weighted
cutoff sum `∑_{t ∈ Icc 1 N} ∑'_{y ∈ S_t, y ≤ X} w_B(y) * ψ_3(y)`. -/
private theorem psi3_cutoff_uniform_bound_38a (B : DivComp) {r : ℕ} (hr : inDivComp B r) :
    ∃ C₂ : ℝ, ∀ X : ℕ, 1 ≤ X → ∀ N : ℕ,
      |∑ t ∈ Finset.Icc 1 N, ∑' y : ℕ,
        if inPhaseSliceZ r (t : ℤ) y ∧ y ≤ X then
          divWeight B y * psi3Mod (y : ZMod (3 ^ 1)) else 0| ≤ C₂ := by
  have hmean_psi : ∑ z : ZMod (3 ^ 1), psi3Mod z = 0 := by
    have hval : (∑ z : Fin 3, if (z : ZMod 3) = 0 then (0 : ℝ) else if (z : ZMod 3) = 1 then (2 / 3 : ℝ) else -(2 / 3 : ℝ)) = 0 := by
      rw [Fin.sum_univ_three]
      have h20 : ((2 : Fin 3) : ZMod 3) ≠ 0 := by decide
      have h21 : ((2 : Fin 3) : ZMod 3) ≠ 1 := by decide
      simp [h20, h21]
    exact hval
  have hpsi_le1 : ∀ z : ZMod (3 ^ 1), |psi3Mod z| ≤ 1 := fun z => by
    dsimp only [psi3Mod]; split_ifs <;> norm_num
  obtain ⟨C_p, hCp_pos, hmaster⟩ := master_crossing_discrepancy_bound 1 psi3Mod hmean_psi
  refine ⟨3 + C_p + 21, fun X hX N => ?_⟩
  let Wind : ℕ → ℕ → ℕ → ℝ := fun x j s =>
    if (2 : ℝ) ^ s / (3 : ℝ) ^ j * (x : ℝ) ≤ (X : ℝ) then 1 else 0
  have hWind_lin : ∀ x j s : ℕ, |Wind x j s| ≤ 1 + Real.log (x : ℝ) + (s : ℝ) := fun x j s => by
    have hle1 : |Wind x j s| ≤ 1 := by dsimp only [Wind]; split_ifs <;> norm_num
    have hlogx : 0 ≤ Real.log (x : ℝ) := by
      cases x with
      | zero => simp
      | succ k => exact Real.log_nonneg (by exact_mod_cast (Nat.succ_pos k))
    linarith [Nat.cast_nonneg (α := ℝ) s]
  obtain ⟨hsum_s, hsum_x, hsum_j, htot_le⟩ := hmaster Wind hWind_lin
  set F : Finset ℤ := (Finset.Icc 1 N).image (fun t : ℕ => (t : ℤ))
  have hinj_nat : Set.InjOn (fun t : ℕ => (t : ℤ)) (Finset.Icc 1 N : Set ℕ) :=
    fun _ _ _ _ h => Int.ofNat.inj h
  -- Crossing multiplicative approximation: for odd `y ≥ 3`, `y ≤ (2^s / 3^j) * x ≤ y * (1 + 2 * (2/3)^j)`
  have hmult_approx : ∀ y : ℕ, y % 2 = 1 → 3 ^ 1 ≤ y →
      (y : ℝ) ≤ (2 : ℝ) ^ syrValSum y (crossingDepth 1 y) / (3 : ℝ) ^ (crossingDepth 1 y) *
          (syrOdd y (crossingDepth 1 y) : ℝ) ∧
      (2 : ℝ) ^ syrValSum y (crossingDepth 1 y) / (3 : ℝ) ^ (crossingDepth 1 y) *
          (syrOdd y (crossingDepth 1 y) : ℝ) ≤
        (y : ℝ) * (1 + 2 * (2 / 3 : ℝ) ^ (crossingDepth 1 y)) := by
    intro y hyo hy3
    set j := crossingDepth 1 y
    have hcz := crossingDepth_spec hyo hy3
    have hca := crossing_log_approx hyo hcz
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
    have hx_pos : (0 : ℝ) < (syrOdd y j : ℝ) := by exact_mod_cast syrOdd_pos_38a hyo j
    have hlog_lhs : Real.log ((2 : ℝ) ^ syrValSum y j / (3 : ℝ) ^ j * (syrOdd y j : ℝ)) =
        Real.log (syrOdd y j : ℝ) + (syrValSum y j : ℝ) * Real.log 2 - (j : ℝ) * Real.log 3 := by
      rw [Real.log_mul (by positivity) hx_pos.ne', Real.log_div (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]; ring
    have hexp_le : ∀ u : ℝ, 0 ≤ u → u ≤ 2 / 3 → Real.exp u ≤ 1 + 3 * u := fun u hu0 hu23 => by
      have h1u_pos : 0 < 1 - u := by linarith
      have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      have hprod : 1 ≤ (1 - u) * (1 + 3 * u) := by nlinarith
      calc Real.exp u = (Real.exp (-u))⁻¹ := by rw [Real.exp_neg, inv_inv]
        _ ≤ (1 - u)⁻¹ := inv_anti₀ h1u_pos h1
        _ ≤ 1 + 3 * u := by rw [inv_le_iff_one_le_mul₀ h1u_pos]; linarith
    constructor
    · rw [← Real.exp_log hy_pos, ← Real.exp_log (show 0 < (2 : ℝ) ^ syrValSum y j / (3 : ℝ) ^ j * (syrOdd y j : ℝ) by positivity)]
      exact Real.exp_le_exp.mpr (by rw [hlog_lhs]; linarith [hca.1])
    · have h23_le1 : (2 / 3 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hratio : ((2 : ℝ) ^ syrValSum y j / (3 : ℝ) ^ j * (syrOdd y j : ℝ)) / (y : ℝ) ≤
          1 + 2 * (2 / 3 : ℝ) ^ j := by
        rw [← Real.exp_log (show 0 < ((2 : ℝ) ^ syrValSum y j / (3 : ℝ) ^ j * (syrOdd y j : ℝ)) / (y : ℝ) by positivity),
          Real.log_div (by positivity) hy_pos.ne', hlog_lhs]
        exact (Real.exp_le_exp.mpr hca.2).trans
          ((hexp_le _ (by positivity) (by nlinarith)).trans (by linarith))
      exact ((div_le_iff₀ hy_pos).mp hratio).trans_eq (mul_comm _ _)
  -- Split each slice `t ∈ F` into head (`y < 3`), main (`y ≥ 3`, `Wind`), and indicator discrepancy (`y ≥ 3`, `1_{y ≤ X} - Wind`)
  have hslice_decomp : ∀ t : ℤ,
      |∑' y : ℕ, if inPhaseSliceZ r t y ∧ y ≤ X then divWeight B y * psi3Mod (y : ZMod (3 ^ 1)) else 0| ≤
      (∑ y ∈ Finset.range 3, if inPhaseSliceZ r t y then divWeight B y else 0) +
      (∑' j : ℕ, ∑' x : ℕ, if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
          ∑' s : ℕ, (1 / (x : ℝ)) * |Wind x j s| * |syrStepOpShellMod 1 j s psi3Mod (x : ZMod (3 ^ (j + 1)))|
        else 0) +
      (∑ y ∈ Finset.Icc 3 X,
        if inPhaseSliceZ r t y ∧
           (X : ℝ) < (2 : ℝ) ^ syrValSum y (crossingDepth 1 y) / (3 : ℝ) ^ (crossingDepth 1 y) *
             (syrOdd y (crossingDepth 1 y) : ℝ) then
          divWeight B y else 0) := by
    intro t
    have hsp := (phaseMass_spec B hr t).1.summable
    let headF : ℕ → ℝ := fun y =>
      if inPhaseSliceZ r t y ∧ y ≤ X ∧ y < 3 then divWeight B y * psi3Mod (y : ZMod (3 ^ 1)) else 0
    let mainF : ℕ → ℝ := fun y =>
      if inPhaseSliceZ r t y ∧ 3 ^ 1 ≤ y then
        divWeight B y * psi3Mod (y : ZMod (3 ^ 1)) *
          Wind (syrOdd y (crossingDepth 1 y)) (crossingDepth 1 y) (syrValSum y (crossingDepth 1 y))
      else 0
    let discF : ℕ → ℝ := fun y =>
      if inPhaseSliceZ r t y ∧ 3 ^ 1 ≤ y ∧ y ≤ X ∧
         (X : ℝ) < (2 : ℝ) ^ syrValSum y (crossingDepth 1 y) / (3 : ℝ) ^ (crossingDepth 1 y) *
           (syrOdd y (crossingDepth 1 y) : ℝ) then
        divWeight B y * psi3Mod (y : ZMod (3 ^ 1)) else 0
    have hhead_sum : Summable headF :=
      summable_of_ne_finset_zero (s := Finset.range 3) fun y hy => by
        rw [Finset.mem_range] at hy; dsimp only [headF]; simp [hy]
    have hdisc_sum : Summable discF :=
      summable_of_ne_finset_zero (s := Finset.Icc 3 X) fun y hy => by
        rw [Finset.mem_Icc] at hy; dsimp only [discF]
        split_ifs with hc
        · exact False.elim (hy ⟨by simpa using hc.2.1, hc.2.2.1⟩)
        · rfl
    have hmain_sum : Summable mainF := by
      refine hsp.of_norm_bounded fun y => ?_
      dsimp only [mainF]; rw [Real.norm_eq_abs]
      by_cases h : inPhaseSliceZ r t y ∧ 3 ^ 1 ≤ y
      · simp only [h.1, h.2, and_self, ↓reduceIte, abs_mul, abs_of_nonneg (divWeight_nonneg B y)]
        have hw1 : |Wind (syrOdd y (crossingDepth 1 y)) (crossingDepth 1 y) (syrValSum y (crossingDepth 1 y))| ≤ 1 := by
          dsimp only [Wind]; split_ifs <;> norm_num
        calc divWeight B y * |psi3Mod _| * |Wind _ _ _|
            ≤ divWeight B y * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hpsi_le1 _) (divWeight_nonneg B y))
                hw1 (abs_nonneg _) (mul_nonneg (divWeight_nonneg B y) zero_le_one)
          _ = divWeight B y := by ring
      · simp only [h, ↓reduceIte, abs_zero]
        split_ifs <;> [exact divWeight_nonneg B y; exact le_rfl]
    have hEq : (∑' y : ℕ, if inPhaseSliceZ r t y ∧ y ≤ X then divWeight B y * psi3Mod (y : ZMod (3 ^ 1)) else 0) =
        (∑' y : ℕ, headF y) + (∑' y : ℕ, mainF y) + (∑' y : ℕ, discF y) := by
      rw [← hhead_sum.tsum_add hmain_sum, ← (hhead_sum.add hmain_sum).tsum_add hdisc_sum]
      refine tsum_congr fun y => ?_
      dsimp only [headF, mainF, discF]
      by_cases hy : inPhaseSliceZ r t y
      · by_cases h3 : 3 ^ 1 ≤ y
        · have hm := (hmult_approx y hy.1 h3).1
          by_cases hleX : y ≤ X
          · by_cases hgt : (X : ℝ) < (2 : ℝ) ^ syrValSum y (crossingDepth 1 y) / (3 : ℝ) ^ (crossingDepth 1 y) *
                (syrOdd y (crossingDepth 1 y) : ℝ)
            · have hWind0 : Wind (syrOdd y (crossingDepth 1 y)) (crossingDepth 1 y) (syrValSum y (crossingDepth 1 y)) = 0 := by
                dsimp only [Wind]; simp [not_le.mpr hgt]
              simp only [hy, h3, hleX, hgt, show ¬ y < 3 by omega, hWind0,
                and_self, and_false, ↓reduceIte, mul_zero, zero_add]
            · have hWind1 : Wind (syrOdd y (crossingDepth 1 y)) (crossingDepth 1 y) (syrValSum y (crossingDepth 1 y)) = 1 := by
                dsimp only [Wind]; simp [not_lt.mp hgt]
              simp only [hy, h3, hleX, hgt, show ¬ y < 3 by omega, hWind1,
                and_self, and_false, ↓reduceIte, mul_one, zero_add, add_zero]
          · have hgt : (X : ℝ) < (2 : ℝ) ^ syrValSum y (crossingDepth 1 y) / (3 : ℝ) ^ (crossingDepth 1 y) *
                (syrOdd y (crossingDepth 1 y) : ℝ) := by
              have hXy : (X : ℝ) < (y : ℝ) := by exact_mod_cast (show X < y by omega)
              linarith
            have hWind0 : Wind (syrOdd y (crossingDepth 1 y)) (crossingDepth 1 y) (syrValSum y (crossingDepth 1 y)) = 0 := by
              dsimp only [Wind]; simp [not_le.mpr hgt]
            simp only [hy, h3, hleX, hWind0, show ¬ y < 3 by omega,
              and_self, and_false, false_and, ↓reduceIte, mul_zero, add_zero]
        · have hlt3 : y < 3 := by omega
          have hnot3 : ¬ 3 ≤ y := by omega
          by_cases hleX : y ≤ X
          · simp [hy, hnot3, hlt3, hleX]
          · simp [hy, hnot3, hlt3, hleX]
      · simp [hy]
    have hhead_le : |∑' y : ℕ, headF y| ≤ ∑ y ∈ Finset.range 3, if inPhaseSliceZ r t y then divWeight B y else 0 := by
      rw [tsum_eq_sum (s := Finset.range 3) (fun y hy => by rw [Finset.mem_range] at hy; dsimp only [headF]; simp [hy])]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      dsimp only [headF]
      by_cases h : inPhaseSliceZ r t y ∧ y ≤ X ∧ y < 3
      · simp only [h.1, h.2.1, h.2.2, and_self, ↓reduceIte, abs_mul, abs_of_nonneg (divWeight_nonneg B y)]
        exact (mul_le_mul_of_nonneg_left (hpsi_le1 _) (divWeight_nonneg B y)).trans_eq (mul_one _)
      · simp only [h, ↓reduceIte, abs_zero]
        split_ifs <;> [exact divWeight_nonneg B y; exact le_rfl]
    have hmain_le : |∑' y : ℕ, mainF y| ≤
        ∑' j : ℕ, ∑' x : ℕ, if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
          ∑' s : ℕ, (1 / (x : ℝ)) * |Wind x j s| * |syrStepOpShellMod 1 j s psi3Mod (x : ZMod (3 ^ (j + 1)))|
        else 0 :=
      phase_slice_crossing_tail_weighted_bound_38a B hr 1 psi3Mod Wind t 1 zero_le_one
        (fun _ _ _ _ => by dsimp only [Wind]; split_ifs <;> norm_num) hsum_s hsum_x hsum_j
    have hdisc_le : |∑' y : ℕ, discF y| ≤
        ∑ y ∈ Finset.Icc 3 X,
          if inPhaseSliceZ r t y ∧
             (X : ℝ) < (2 : ℝ) ^ syrValSum y (crossingDepth 1 y) / (3 : ℝ) ^ (crossingDepth 1 y) *
               (syrOdd y (crossingDepth 1 y) : ℝ) then
            divWeight B y else 0 := by
      rw [tsum_eq_sum (s := Finset.Icc 3 X) (fun y hy => by
        rw [Finset.mem_Icc] at hy; dsimp only [discF]
        split_ifs with hc
        · exact False.elim (hy ⟨by simpa using hc.2.1, hc.2.2.1⟩)
        · rfl)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
      rw [Finset.mem_Icc] at hy
      dsimp only [discF]
      by_cases h : inPhaseSliceZ r t y ∧
          (X : ℝ) < (2 : ℝ) ^ syrValSum y (crossingDepth 1 y) / (3 : ℝ) ^ (crossingDepth 1 y) *
            (syrOdd y (crossingDepth 1 y) : ℝ)
      · simp only [h.1, h.2, show 3 ^ 1 ≤ y by omega, hy.2, and_self, ↓reduceIte, abs_mul,
          abs_of_nonneg (divWeight_nonneg B y)]
        exact (mul_le_mul_of_nonneg_left (hpsi_le1 _) (divWeight_nonneg B y)).trans_eq (mul_one _)
      · have hnot : ¬ (inPhaseSliceZ r t y ∧ 3 ^ 1 ≤ y ∧ y ≤ X ∧
            (X : ℝ) < (2 : ℝ) ^ syrValSum y (crossingDepth 1 y) / (3 : ℝ) ^ (crossingDepth 1 y) *
              (syrOdd y (crossingDepth 1 y) : ℝ)) := fun hc => h ⟨hc.1, hc.2.2.2⟩
        simp only [hnot, h, ↓reduceIte, abs_zero, le_rfl]
    rw [hEq]
    calc |(∑' y : ℕ, headF y) + (∑' y : ℕ, mainF y) + (∑' y : ℕ, discF y)|
        ≤ |(∑' y : ℕ, headF y) + (∑' y : ℕ, mainF y)| + |∑' y : ℕ, discF y| := abs_add_le _ _
      _ ≤ (|∑' y : ℕ, headF y| + |∑' y : ℕ, mainF y|) + |∑' y : ℕ, discF y| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add hhead_le hmain_le) hdisc_le
  -- Sum the three pieces over `F`
  have hhead_F : ∑ t ∈ F, ∑ y ∈ Finset.range 3, (if inPhaseSliceZ r t y then divWeight B y else 0) ≤ 3 := by
    rw [Finset.sum_comm]
    calc ∑ y ∈ Finset.range 3, ∑ t ∈ F, (if inPhaseSliceZ r t y then divWeight B y else 0)
        ≤ ∑ _y ∈ Finset.range 3, (1 : ℝ) := by
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases hex : ∃ t ∈ F, inPhaseSliceZ r t y
          · rcases hex with ⟨t₀, ht₀, hyt₀⟩
            rw [Finset.sum_eq_single t₀]
            · simp only [hyt₀, ↓reduceIte]
              have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (show 1 ≤ y by have := hyt₀.1; omega)
              exact (divWeight_le_inv B y).trans (div_le_one_of_le₀ hy1 (by positivity))
            · intro t _ hne; simp [show ¬ inPhaseSliceZ r t y from fun h => hne (inPhaseSliceZ_unique hr h hyt₀)]
            · intro hnot; exact False.elim (hnot ht₀)
          · push Not at hex
            have h0 : ∑ t ∈ F, (if inPhaseSliceZ r t y then divWeight B y else 0) = 0 :=
              Finset.sum_eq_zero fun t ht => by simp [hex t ht]
            rw [h0]; norm_num
      _ = 3 := by simp
  have hmain_F : ∑ t ∈ F, (∑' j : ℕ, ∑' x : ℕ, if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
        ∑' s : ℕ, (1 / (x : ℝ)) * |Wind x j s| * |syrStepOpShellMod 1 j s psi3Mod (x : ZMod (3 ^ (j + 1)))|
      else 0) ≤ C_p :=
    finset_sum_crossing_tail_weighted_le_38a hr 1 psi3Mod Wind C_p hsum_x hsum_j htot_le F
  have hdisc_F : ∑ t ∈ F, ∑ y ∈ Finset.Icc 3 X,
        (if inPhaseSliceZ r t y ∧
           (X : ℝ) < (2 : ℝ) ^ syrValSum y (crossingDepth 1 y) / (3 : ℝ) ^ (crossingDepth 1 y) *
             (syrOdd y (crossingDepth 1 y) : ℝ) then
          divWeight B y else 0) ≤ 21 := by
    rw [Finset.sum_comm]
    set S_bad := (Finset.Icc 3 X).filter (fun y =>
      y % 2 = 1 ∧ (X : ℝ) < (2 : ℝ) ^ syrValSum y (crossingDepth 1 y) / (3 : ℝ) ^ (crossingDepth 1 y) *
        (syrOdd y (crossingDepth 1 y) : ℝ))
    have hstep1 : ∑ y ∈ Finset.Icc 3 X, ∑ t ∈ F,
          (if inPhaseSliceZ r t y ∧
             (X : ℝ) < (2 : ℝ) ^ syrValSum y (crossingDepth 1 y) / (3 : ℝ) ^ (crossingDepth 1 y) *
               (syrOdd y (crossingDepth 1 y) : ℝ) then
            divWeight B y else 0) ≤
        ∑ y ∈ S_bad, (1 / (y : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hex : ∃ t ∈ F, inPhaseSliceZ r t y
      · rcases hex with ⟨t₀, ht₀, hyt₀⟩
        rw [Finset.sum_eq_single t₀]
        · by_cases hgt : (X : ℝ) < (2 : ℝ) ^ syrValSum y (crossingDepth 1 y) / (3 : ℝ) ^ (crossingDepth 1 y) *
              (syrOdd y (crossingDepth 1 y) : ℝ)
          · simp only [hyt₀, hyt₀.1, hgt, and_self, ↓reduceIte]
            exact divWeight_le_inv B y
          · simp [hgt]
        · intro t _ hne
          have hnot : ¬ inPhaseSliceZ r t y := fun h => hne (inPhaseSliceZ_unique hr h hyt₀)
          simp [hnot]
        · intro hnot; exact False.elim (hnot ht₀)
      · push Not at hex
        have h0 : ∑ t ∈ F, (if inPhaseSliceZ r t y ∧
              (X : ℝ) < (2 : ℝ) ^ syrValSum y (crossingDepth 1 y) / (3 : ℝ) ^ (crossingDepth 1 y) *
                (syrOdd y (crossingDepth 1 y) : ℝ) then divWeight B y else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by simp [hex t ht]
        rw [h0]; split_ifs <;> positivity
    -- Partition `S_bad` by `j = crossingDepth 1 y`!
    set J := S_bad.sup (crossingDepth 1) + 1
    have hmaps : ∀ y ∈ S_bad, crossingDepth 1 y ∈ Finset.range J := fun y hy => by
      rw [Finset.mem_range]; have := Finset.le_sup (f := crossingDepth 1) hy; dsimp only [J]; omega
    have hbucket : ∀ j ∈ Finset.range J,
        ∑ y ∈ S_bad.filter (fun y => crossingDepth 1 y = j), (1 / (y : ℝ)) ≤ 7 * (2 / 3 : ℝ) ^ j := by
      intro j _
      by_cases hemp : (S_bad.filter (fun y => crossingDepth 1 y = j)).Nonempty
      · rcases hemp with ⟨y₀, hy₀⟩
        have hy₀_mem := Finset.mem_filter.mp hy₀
        have hy₀_bad := Finset.mem_filter.mp hy₀_mem.1
        have hy₀_Icc := Finset.mem_Icc.mp hy₀_bad.1
        have hcz₀ : inCrossingZone 1 j (syrOdd y₀ j) := hy₀_mem.2 ▸ crossingDepth_spec hy₀_bad.2.1 (by omega)
        -- `3^(j+1) ≤ syrOdd y₀ j ≤ 2^j * y₀ ≤ 2^j * X`, so `3 / X ≤ (2/3)^j`!
        have h3X : 3 ^ (j + 1) ≤ 2 ^ j * X := by
          have h1 := syrOdd_le_two_pow_mul_38a hy₀_bad.2.1 j
          have h2 : 2 ^ j * y₀ ≤ 2 ^ j * X := Nat.mul_le_mul_left _ hy₀_Icc.2
          exact hcz₀.2.1.trans (h1.trans h2)
        have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
        have h3_div_X : 3 / (X : ℝ) ≤ (2 / 3 : ℝ) ^ j := by
          have h3XR : (3 : ℝ) * (3 : ℝ) ^ j ≤ (2 : ℝ) ^ j * (X : ℝ) := by
            have : (3 ^ (j + 1) : ℝ) ≤ ((2 ^ j * X : ℕ) : ℝ) := by exact_mod_cast h3X
            push_cast at this; rw [pow_succ'] at this; exact this
          rw [div_pow, div_le_div_iff₀ hX_pos (by positivity)]
          linarith
        -- Every `y` in the `j`-bucket satisfies `L < y ≤ X` where `L = ⌊X / (1 + 2*(2/3)^j)⌋₊`
        set δ : ℝ := 2 * (2 / 3 : ℝ) ^ j
        have hδ_nn : 0 ≤ δ := by positivity
        have hδ_le2 : δ ≤ 2 := by
          have : (2 / 3 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          dsimp only [δ]; linarith
        set L : ℕ := Nat.floor ((X : ℝ) / (1 + δ))
        have hsub_Ioc : S_bad.filter (fun y => crossingDepth 1 y = j) ⊆ Finset.Ioc L X := by
          intro y hy
          have hym := Finset.mem_filter.mp hy
          have hyb := Finset.mem_filter.mp hym.1
          have hyI := Finset.mem_Icc.mp hyb.1
          rw [Finset.mem_Ioc]
          refine ⟨?_, hyI.2⟩
          have hm := (hmult_approx y hyb.2.1 (by omega)).2
          rw [hym.2] at hm
          have hgt := hyb.2.2
          rw [hym.2] at hgt
          have hy_gt : (X : ℝ) / (1 + δ) < (y : ℝ) := by
            rw [div_lt_iff₀ (by positivity)]
            dsimp only [δ]; linarith
          exact (Nat.floor_lt (by positivity)).mpr hy_gt
        have hcard_le : ((S_bad.filter (fun y => crossingDepth 1 y = j)).card : ℝ) ≤ δ * (X : ℝ) + 1 := by
          have hc1 : (S_bad.filter (fun y => crossingDepth 1 y = j)).card ≤ X - L := by
            simpa [Nat.card_Ioc] using Finset.card_le_card hsub_Ioc
          have hL_le_X : L ≤ X := Nat.floor_le_of_le (div_le_self hX_pos.le (by linarith))
          have hL_gt : (X : ℝ) / (1 + δ) - 1 < (L : ℝ) := Nat.sub_one_lt_floor _
          have hcR : ((S_bad.filter (fun y => crossingDepth 1 y = j)).card : ℝ) ≤ (X : ℝ) - (L : ℝ) := by
            have : ((S_bad.filter (fun y => crossingDepth 1 y = j)).card : ℝ) ≤ ((X - L : ℕ) : ℝ) := by exact_mod_cast hc1
            rwa [Nat.cast_sub hL_le_X] at this
          have hfrac : (X : ℝ) - (X : ℝ) / (1 + δ) ≤ δ * (X : ℝ) := by
            have h1 : (X : ℝ) - (X : ℝ) / (1 + δ) = δ * (X : ℝ) / (1 + δ) := by
              field_simp [show (1 + δ : ℝ) ≠ 0 by positivity]; ring
            rw [h1]; exact div_le_self (by positivity) (by linarith)
          linarith
        have hterm_le : ∀ y ∈ S_bad.filter (fun y => crossingDepth 1 y = j), (1 / (y : ℝ)) ≤ 3 / (X : ℝ) := by
          intro y hy
          have hym := Finset.mem_filter.mp hy
          have hyb := Finset.mem_filter.mp hym.1
          have hyI := Finset.mem_Icc.mp hyb.1
          have hm := (hmult_approx y hyb.2.1 (by omega)).2
          rw [hym.2] at hm
          have hgt := hyb.2.2; rw [hym.2] at hgt
          have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
          rw [div_le_div_iff₀ hy_pos hX_pos]
          have : (X : ℝ) < (y : ℝ) * (1 + δ) := by dsimp only [δ]; linarith
          nlinarith
        calc ∑ y ∈ S_bad.filter (fun y => crossingDepth 1 y = j), (1 / (y : ℝ))
            ≤ ∑ _y ∈ S_bad.filter (fun y => crossingDepth 1 y = j), (3 / (X : ℝ)) := Finset.sum_le_sum hterm_le
          _ = ((S_bad.filter (fun y => crossingDepth 1 y = j)).card : ℝ) * (3 / (X : ℝ)) := by simp
          _ ≤ (δ * (X : ℝ) + 1) * (3 / (X : ℝ)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = 3 * δ + 3 / (X : ℝ) := by field_simp [hX_pos.ne']
          _ ≤ 6 * (2 / 3 : ℝ) ^ j + (2 / 3 : ℝ) ^ j := by dsimp only [δ]; linarith
          _ = 7 * (2 / 3 : ℝ) ^ j := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty]; positivity
    have hgeom7 : HasSum (fun j : ℕ => 7 * (2 / 3 : ℝ) ^ j) 21 := by
      have h1 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (by norm_num : (2 / 3 : ℝ) < 1)).mul_left (7 : ℝ)
      rwa [show (7 : ℝ) * (1 - 2 / 3 : ℝ)⁻¹ = 21 by norm_num] at h1
    calc ∑ y ∈ Finset.Icc 3 X, ∑ t ∈ F, _
        ≤ ∑ y ∈ S_bad, (1 / (y : ℝ)) := hstep1
      _ = ∑ j ∈ Finset.range J, ∑ y ∈ S_bad.filter (fun y => crossingDepth 1 y = j), (1 / (y : ℝ)) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ j ∈ Finset.range J, 7 * (2 / 3 : ℝ) ^ j := Finset.sum_le_sum hbucket
      _ ≤ 21 := (hgeom7.summable.sum_le_tsum (Finset.range J) fun _ _ => by positivity).trans_eq hgeom7.tsum_eq
  calc |∑ t ∈ Finset.Icc 1 N, ∑' y : ℕ, if inPhaseSliceZ r (t : ℤ) y ∧ y ≤ X then divWeight B y * psi3Mod (y : ZMod (3 ^ 1)) else 0|
      ≤ ∑ t ∈ Finset.Icc 1 N, |∑' y : ℕ, if inPhaseSliceZ r (t : ℤ) y ∧ y ≤ X then divWeight B y * psi3Mod (y : ZMod (3 ^ 1)) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t ∈ F, |∑' y : ℕ, if inPhaseSliceZ r t y ∧ y ≤ X then divWeight B y * psi3Mod (y : ZMod (3 ^ 1)) else 0| := by
        dsimp only [F]
        exact (Finset.sum_image (f := fun t : ℤ =>
          |∑' y : ℕ, if inPhaseSliceZ r t y ∧ y ≤ X then divWeight B y * psi3Mod (y : ZMod (3 ^ 1)) else 0|) hinj_nat).symm
    _ ≤ ∑ t ∈ F, (((∑ y ∈ Finset.range 3, if inPhaseSliceZ r t y then divWeight B y else 0) +
          (∑' j : ℕ, ∑' x : ℕ, if inCrossingZone 1 j x ∧ inPhaseSliceZ r (t + (j : ℤ)) x then
            ∑' s : ℕ, (1 / (x : ℝ)) * |Wind x j s| * |syrStepOpShellMod 1 j s psi3Mod (x : ZMod (3 ^ (j + 1)))|
          else 0)) +
          (∑ y ∈ Finset.Icc 3 X,
            if inPhaseSliceZ r t y ∧
               (X : ℝ) < (2 : ℝ) ^ syrValSum y (crossingDepth 1 y) / (3 : ℝ) ^ (crossingDepth 1 y) *
                 (syrOdd y (crossingDepth 1 y) : ℝ) then
              divWeight B y else 0)) :=
        Finset.sum_le_sum fun t _ => hslice_decomp t
    _ = ((∑ t ∈ F, _) + (∑ t ∈ F, _)) + (∑ t ∈ F, _) := by simp only [Finset.sum_add_distrib]
    _ ≤ 3 + C_p + 21 := add_le_add (add_le_add hhead_F hmain_F) hdisc_F

/-- Elementary factorial-log inequality `∑_{y ∈ Icc 1 X} log (X / y) ≤ X`. -/
private theorem sum_log_div_le_self_38a (X : ℕ) (hX : 1 ≤ X) :
    ∑ y ∈ Finset.Icc 1 X, Real.log ((X : ℝ) / (y : ℝ)) ≤ (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hfac_pos : (0 : ℝ) < (Nat.factorial X : ℝ) := by exact_mod_cast Nat.factorial_pos X
  have hsum_eq : ∑ y ∈ Finset.Icc 1 X, Real.log ((X : ℝ) / (y : ℝ)) =
      Real.log ((X : ℝ) ^ X / (Nat.factorial X : ℝ)) := by
    have hprod_eq : ∏ y ∈ Finset.Icc 1 X, ((X : ℝ) / (y : ℝ)) = (X : ℝ) ^ X / (Nat.factorial X : ℝ) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
      congr 1
      clear hX hX_pos hfac_pos
      induction X with
      | zero => simp
      | succ n ih =>
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp), ih, Nat.factorial_succ, Nat.cast_mul]
    rw [← hprod_eq, Real.log_prod]
    intro y hy
    rw [Finset.mem_Icc] at hy
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
    exact (div_pos hX_pos hy_pos).ne'
  rw [hsum_eq]
  have htaylor : (X : ℝ) ^ X / (Nat.factorial X : ℝ) ≤ Real.exp (X : ℝ) := by
    have h1 := Real.sum_le_exp_of_nonneg hX_pos.le (X + 1)
    exact (Finset.single_le_sum (f := fun k : ℕ => (X : ℝ) ^ k / (Nat.factorial k : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self X))).trans h1
  calc Real.log ((X : ℝ) ^ X / (Nat.factorial X : ℝ))
      ≤ Real.log (Real.exp (X : ℝ)) := Real.log_le_log (div_pos (pow_pos hX_pos X) hfac_pos) htaylor
    _ = (X : ℝ) := Real.log_exp _

/-- Elementary harmonic-squares tail bound: `∑_{x ∈ Icc 1 X} 1 / x^2 ≤ 2`. -/
private theorem sum_inv_sq_le_two_38a (X : ℕ) :
    ∑ x ∈ Finset.Icc 1 X, (1 : ℝ) / ((x : ℝ) ^ 2) ≤ 2 := by
  induction X with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; norm_num
    · have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      -- Stronger inductive claim `∑_{x ∈ Icc 1 n} 1 / x^2 ≤ 2 - 1 / n` for `n ≥ 1`
      suffices hstrong : ∀ m : ℕ, 1 ≤ m → ∑ x ∈ Finset.Icc 1 m, (1 : ℝ) / ((x : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) by
        exact (hstrong (n + 1) (by omega)).trans (by linarith [show (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) by positivity])
      intro m hm
      clear ih hIcc hn n
      induction m with
      | zero => omega
      | succ k ihk =>
        by_cases hk : k = 0
        · subst hk; norm_num
        · have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp)]
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
          have hstep : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
            push_cast
            have h1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
            rw [div_sub_div _ _ hk_pos.ne' h1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          linarith [ihk (by omega)]

/-- Uniform `O(1)` bound (independent of `X ≥ 1` and `N : ℕ`) on the crossing-edge and
`O(1/x)` logarithmic drift errors in the `B_X(x) = min (log x) (log X)` telescope. -/
private theorem crossing_edge_cutoff_uniform_bound_38a (B : DivComp) {r : ℕ} (hr : inDivComp B r) :
    ∃ C₃ : ℝ, ∀ X : ℕ, 1 ≤ X → ∀ N : ℕ,
      |∑ t ∈ Finset.range N, ∑' x : ℕ,
        if inPhaseSliceZ r (t : ℤ) x then
          divWeight B x *
            ((min (Real.log (x : ℝ)) (Real.log (X : ℝ)) - min (Real.log (syr x : ℝ)) (Real.log (X : ℝ))) -
             (if x ≤ X then Real.log (4 / 3) else 0) -
             (if syr x ≤ X then ((syrVal x : ℝ) - 2) * Real.log 2 else 0))
        else 0| ≤ C₃ := by
  refine ⟨33, fun X hX N => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hlog2_nn : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_two_lt_d9]
  -- Pointwise decomposition of the residual `res x`:
  -- Case 1: `x ≤ X ∧ syr x ≤ X`: residual is `-Real.log (1 + 1 / (3 * x))`, abs `≤ 1 / (3 * x)`
  -- Case 2: `x ≤ X ∧ X < syr x`: `syr x ≤ 2 * x`, so `X < 2 * x`, abs `≤ 2`
  -- Case 3: `X < x ∧ syr x ≤ X`: `res x = Real.log (X / syr x) - (syrVal x - 2) * Real.log 2`, abs `≤ Real.log (X / syr x) + (syrVal x + 2)`
  -- Case 4: `X < x ∧ X < syr x`: residual is `0`!
  let res : ℕ → ℝ := fun x =>
    (min (Real.log (x : ℝ)) (Real.log (X : ℝ)) - min (Real.log (syr x : ℝ)) (Real.log (X : ℝ))) -
    (if x ≤ X then Real.log (4 / 3) else 0) -
    (if syr x ≤ X then ((syrVal x : ℝ) - 2) * Real.log 2 else 0)
  have hres_bound : ∀ x : ℕ, x % 2 = 1 →
      |res x| ≤
        (if x ≤ X then 1 / (3 * (x : ℝ)) else 0) +
        (if x ≤ X ∧ X < syr x then 2 else 0) +
        (if X < x ∧ syr x ≤ X then Real.log ((X : ℝ) / (syr x : ℝ)) + ((syrVal x : ℝ) + 2) else 0) := by
    intro x hxo
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hu_pos : (0 : ℝ) < (syr x : ℝ) := by exact_mod_cast (show 0 < syr x by have := (syr_spec_38a x).2; omega)
    by_cases hxX : x ≤ X <;> by_cases huX : syr x ≤ X
    · have hminx : min (Real.log (x : ℝ)) (Real.log (X : ℝ)) = Real.log (x : ℝ) :=
        min_eq_left (Real.log_le_log hx_pos (by exact_mod_cast hxX))
      have hminu : min (Real.log (syr x : ℝ)) (Real.log (X : ℝ)) = Real.log (syr x : ℝ) :=
        min_eq_left (Real.log_le_log hu_pos (by exact_mod_cast huX))
      have hdrift := syr_log_drift_eq hxo
      have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
        rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      have hres_eq : res x = -Real.log (1 + 1 / (3 * (x : ℝ))) := by
        dsimp only [res]; simp only [hxX, huX, ↓reduceIte, hminx, hminu]; linarith
      rw [hres_eq, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 1 / (3 * (x : ℝ)) by positivity]))]
      have hle : Real.log (1 + 1 / (3 * (x : ℝ))) ≤ 1 / (3 * (x : ℝ)) := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (3 * (x : ℝ)) by positivity)
        linarith
      simp only [hxX, show ¬ (X < syr x) by omega, show ¬ (X < x) by omega, and_false, false_and, ↓reduceIte, add_zero]
      exact hle
    · have hminx : min (Real.log (x : ℝ)) (Real.log (X : ℝ)) = Real.log (x : ℝ) :=
        min_eq_left (Real.log_le_log hx_pos (by exact_mod_cast hxX))
      have hminu : min (Real.log (syr x : ℝ)) (Real.log (X : ℝ)) = Real.log (X : ℝ) :=
        min_eq_right (Real.log_le_log hX_pos (by exact_mod_cast (show X ≤ syr x by omega)))
      have hu_le2x : syr x ≤ 2 * x := by
        have h1 := (syr_spec_38a x).1
        have hv : 1 ≤ syrVal x := syrVal_pos_38a hxo
        have h2 : 2 ≤ 2 ^ syrVal x := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hv)
        have hmul : 2 * syr x ≤ 2 ^ syrVal x * syr x := Nat.mul_le_mul_right _ h2
        omega
      have hX_le2x : (X : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast (show X ≤ 2 * x by omega)
      have hlog_diff : -Real.log 2 ≤ Real.log (x : ℝ) - Real.log (X : ℝ) ∧ Real.log (x : ℝ) - Real.log (X : ℝ) ≤ 0 := by
        constructor
        · have : Real.log (X : ℝ) ≤ Real.log (2 * (x : ℝ)) := Real.log_le_log hX_pos hX_le2x
          rw [Real.log_mul (by norm_num) hx_pos.ne'] at this; linarith
        · linarith [Real.log_le_log hx_pos (show (x : ℝ) ≤ (X : ℝ) by exact_mod_cast hxX)]
      have hlog43_b : 0 ≤ Real.log (4 / 3 : ℝ) ∧ Real.log (4 / 3 : ℝ) ≤ 1 :=
        ⟨Real.log_nonneg (by norm_num), (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)⟩
      have hres_eq : res x = (Real.log (x : ℝ) - Real.log (X : ℝ)) - Real.log (4 / 3) := by
        dsimp only [res]; simp only [hxX, huX, ↓reduceIte, hminx, hminu, sub_zero]
      rw [hres_eq]
      have habs_le2 : |(Real.log (x : ℝ) - Real.log (X : ℝ)) - Real.log (4 / 3)| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith
      simp only [hxX, show X < syr x by omega, show ¬ (X < x) by omega, and_self, false_and, ↓reduceIte, add_zero]
      linarith [show (0 : ℝ) ≤ 1 / (3 * (x : ℝ)) by positivity]
    · have hminx : min (Real.log (x : ℝ)) (Real.log (X : ℝ)) = Real.log (X : ℝ) :=
        min_eq_right (Real.log_le_log hX_pos (by exact_mod_cast (show X ≤ x by omega)))
      have hminu : min (Real.log (syr x : ℝ)) (Real.log (X : ℝ)) = Real.log (syr x : ℝ) :=
        min_eq_left (Real.log_le_log hu_pos (by exact_mod_cast huX))
      have hres_eq : res x = Real.log ((X : ℝ) / (syr x : ℝ)) - ((syrVal x : ℝ) - 2) * Real.log 2 := by
        dsimp only [res]; simp only [hxX, huX, ↓reduceIte, hminx, hminu, sub_zero, Real.log_div hX_pos.ne' hu_pos.ne']
      rw [hres_eq]
      have hlog_nn : 0 ≤ Real.log ((X : ℝ) / (syr x : ℝ)) :=
        Real.log_nonneg ((one_le_div hu_pos).mpr (by exact_mod_cast huX))
      have ha_abs : |((syrVal x : ℝ) - 2) * Real.log 2| ≤ (syrVal x : ℝ) + 2 := by
        rw [abs_mul, abs_of_nonneg hlog2_nn]
        have h1 : |(syrVal x : ℝ) - 2| ≤ (syrVal x : ℝ) + 2 := by
          rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (syrVal x)]
        nlinarith [abs_nonneg ((syrVal x : ℝ) - 2)]
      simp only [hxX, huX, show X < x by omega, false_and, and_self, ↓reduceIte, zero_add]
      calc |Real.log ((X : ℝ) / (syr x : ℝ)) - ((syrVal x : ℝ) - 2) * Real.log 2|
          ≤ |Real.log ((X : ℝ) / (syr x : ℝ))| + |((syrVal x : ℝ) - 2) * Real.log 2| := abs_sub _ _
        _ ≤ Real.log ((X : ℝ) / (syr x : ℝ)) + ((syrVal x : ℝ) + 2) := by
            rw [abs_of_nonneg hlog_nn]; linarith
    · have hminx : min (Real.log (x : ℝ)) (Real.log (X : ℝ)) = Real.log (X : ℝ) :=
        min_eq_right (Real.log_le_log hX_pos (by exact_mod_cast (show X ≤ x by omega)))
      have hminu : min (Real.log (syr x : ℝ)) (Real.log (X : ℝ)) = Real.log (X : ℝ) :=
        min_eq_right (Real.log_le_log hX_pos (by exact_mod_cast (show X ≤ syr x by omega)))
      have hres_eq : res x = 0 := by
        dsimp only [res]; simp only [hxX, huX, ↓reduceIte, hminx, hminu, sub_self]
      rw [hres_eq, abs_zero]
      simp only [hxX, huX, false_and, and_false, ↓reduceIte, add_zero, le_rfl]
  -- Bound the sum over `t ∈ range N` by summing the three pieces over ALL `x` (using slice disjointness!)
  -- Piece 3 upper bound per fixed `y ∈ Icc 1 X`:
  have hpiece3_y : ∀ y ∈ Finset.Icc 1 X, ∀ K : ℕ,
      ∑ x ∈ (Finset.range K).filter (fun x => x % 2 = 1 ∧ syr x = y ∧ X < x),
        divWeight B x * (Real.log ((X : ℝ) / (y : ℝ)) + ((syrVal x : ℝ) + 2)) ≤
      (20 + 8 * Real.log ((X : ℝ) / (y : ℝ))) / (X : ℝ) := by
    intro y hy K
    rw [Finset.mem_Icc] at hy
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
    have hlog_nn : 0 ≤ Real.log ((X : ℝ) / (y : ℝ)) :=
      Real.log_nonneg ((one_le_div hy_pos).mpr (by exact_mod_cast hy.2))
    -- Minimum exponent `a₀` with `2^{a₀} * y > 3 * X`
    set a₀ := Nat.clog 2 ((3 * X) / y + 1)
    have h2a0_gt : 3 * X < 2 ^ a₀ * y := by
      have h1 : (3 * X) / y + 1 ≤ 2 ^ a₀ := Nat.le_pow_clog (by decide : 1 < 2) _
      have h2 := Nat.mul_le_mul_right y h1
      have h3 := Nat.div_add_mod (3 * X) y
      have h4 := Nat.mod_lt (3 * X) (show 0 < y by omega)
      nlinarith
    have ha0_le_log : (a₀ : ℝ) ≤ 4 + 2 * Real.log ((X : ℝ) / (y : ℝ)) := by
      by_cases ha0 : a₀ = 0
      · rw [ha0]; push_cast; linarith
      · have hlt : 2 ^ (a₀ - 1) < (3 * X) / y + 1 :=
          (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega)
        have hle : 2 ^ (a₀ - 1) * y ≤ 3 * X := by
          have : 2 ^ (a₀ - 1) ≤ (3 * X) / y := by omega
          exact (Nat.mul_le_mul_right y this).trans (Nat.div_mul_le_self (3 * X) y)
        have hleR : (2 : ℝ) ^ (a₀ - 1) ≤ 3 * ((X : ℝ) / (y : ℝ)) := by
          rw [show 3 * ((X : ℝ) / (y : ℝ)) = (3 * (X : ℝ)) / (y : ℝ) by ring, le_div_iff₀ hy_pos]
          have : (2 : ℝ) ^ (a₀ - 1) * (y : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast hle
          linarith
        have hlog_ineq : ((a₀ - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log 3 + Real.log ((X : ℝ) / (y : ℝ)) := by
          rw [← Real.log_pow, ← Real.log_mul (by norm_num) (div_pos hX_pos hy_pos).ne']
          exact Real.log_le_log (by positivity) hleR
        have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hlog3_le : Real.log 3 ≤ 3 / 2 := by
          have h2 : Real.log (3 : ℝ) = Real.log (3 / 2 : ℝ) + Real.log 2 := by
            rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
          have h3 : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
          linarith [Real.log_two_lt_d9]
        have ha_sub : ((a₀ - 1 : ℕ) : ℝ) = (a₀ : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ a₀), Nat.cast_one]
        rw [ha_sub] at hlog_ineq
        nlinarith
    set Sy := (Finset.range K).filter (fun x => x % 2 = 1 ∧ syr x = y ∧ X < x)
    have ha_ge : ∀ x ∈ Sy, a₀ ≤ syrVal x := by
      intro x hx
      have hm := (Finset.mem_filter.mp hx).2
      have hsp := (syr_spec_38a x).1; rw [hm.2.1] at hsp
      by_contra hlt; push Not at hlt
      have h2lt : 2 ^ syrVal x < (3 * X) / y + 1 := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hlt
      have h2le : 2 ^ syrVal x ≤ (3 * X) / y := by omega
      have h3 : 2 ^ syrVal x * y ≤ 3 * X := (Nat.mul_le_mul_right y h2le).trans (Nat.div_mul_le_self (3 * X) y)
      omega
    have hinj : Set.InjOn (fun x => syrVal x - a₀) (Sy : Set ℕ) := by
      intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_coe] at hx₁ hx₂
      have hm1 := (Finset.mem_filter.mp hx₁).2; have hm2 := (Finset.mem_filter.mp hx₂).2
      have h1 := (syr_spec_38a x₁).1; have h2 := (syr_spec_38a x₂).1
      have hsub : syrVal x₁ - a₀ = syrVal x₂ - a₀ := heq
      have ha1 : a₀ ≤ syrVal x₁ := ha_ge x₁ hx₁
      have ha2 : a₀ ≤ syrVal x₂ := ha_ge x₂ hx₂
      have hveq : syrVal x₁ = syrVal x₂ := by omega
      rw [hm1.2.1] at h1; rw [hm2.2.1, ← hveq] at h2; omega
    have hpt : ∀ x ∈ Sy,
        divWeight B x * (Real.log ((X : ℝ) / (y : ℝ)) + ((syrVal x : ℝ) + 2)) ≤
        (4 / (3 * (X : ℝ))) *
          ((6 + 3 * Real.log ((X : ℝ) / (y : ℝ)) + ((syrVal x - a₀ : ℕ) : ℝ)) / (2 : ℝ) ^ (syrVal x - a₀)) := by
      intro x hx
      have hm := (Finset.mem_filter.mp hx).2
      have hsp := (syr_spec_38a x).1; rw [hm.2.1] at hsp
      have hx1 : 1 ≤ x := by omega
      have h4x : 2 ^ syrVal x * y ≤ 4 * x := by omega
      have hge := ha_ge x hx
      have h2split : (2 : ℝ) ^ syrVal x * (y : ℝ) = (2 : ℝ) ^ a₀ * (y : ℝ) * (2 : ℝ) ^ (syrVal x - a₀) := by
        rw [mul_comm ((2 : ℝ) ^ a₀ * (y : ℝ)), ← mul_assoc, ← pow_add,
          Nat.add_comm (syrVal x - a₀) a₀, Nat.add_sub_of_le hge]
      have h3X_le : 3 * (X : ℝ) ≤ (2 : ℝ) ^ a₀ * (y : ℝ) := by exact_mod_cast h2a0_gt.le
      have hwx : divWeight B x ≤ (4 / (3 * (X : ℝ))) * (1 / (2 : ℝ) ^ (syrVal x - a₀)) := by
        have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
        have h4xR : (3 * (X : ℝ)) * (2 : ℝ) ^ (syrVal x - a₀) ≤ 4 * (x : ℝ) := by
          have h1 : (2 : ℝ) ^ syrVal x * (y : ℝ) ≤ 4 * (x : ℝ) := by exact_mod_cast h4x
          rw [h2split] at h1
          have h2 : (3 * (X : ℝ)) * (2 : ℝ) ^ (syrVal x - a₀) ≤ ((2 : ℝ) ^ a₀ * (y : ℝ)) * (2 : ℝ) ^ (syrVal x - a₀) :=
            mul_le_mul_of_nonneg_right h3X_le (by positivity)
          linarith
        have hinv : 1 / (x : ℝ) ≤ (4 / (3 * (X : ℝ))) * (1 / (2 : ℝ) ^ (syrVal x - a₀)) := by
          rw [show (4 / (3 * (X : ℝ))) * (1 / (2 : ℝ) ^ (syrVal x - a₀)) =
              4 / ((3 * (X : ℝ)) * (2 : ℝ) ^ (syrVal x - a₀)) by ring,
            div_le_div_iff₀ hx_pos (by positivity)]
          linarith
        exact (divWeight_le_inv B x).trans hinv
      have hval_le : Real.log ((X : ℝ) / (y : ℝ)) + ((syrVal x : ℝ) + 2) ≤
          6 + 3 * Real.log ((X : ℝ) / (y : ℝ)) + ((syrVal x - a₀ : ℕ) : ℝ) := by
        have hcast : (syrVal x : ℝ) = (a₀ : ℝ) + ((syrVal x - a₀ : ℕ) : ℝ) := by
          exact_mod_cast (Nat.add_sub_of_le hge).symm
        linarith
      calc divWeight B x * (Real.log ((X : ℝ) / (y : ℝ)) + ((syrVal x : ℝ) + 2))
          ≤ ((4 / (3 * (X : ℝ))) * (1 / (2 : ℝ) ^ (syrVal x - a₀))) *
              (6 + 3 * Real.log ((X : ℝ) / (y : ℝ)) + ((syrVal x - a₀ : ℕ) : ℝ)) :=
            mul_le_mul hwx hval_le (by positivity) (by positivity)
        _ = (4 / (3 * (X : ℝ))) *
              ((6 + 3 * Real.log ((X : ℝ) / (y : ℝ)) + ((syrVal x - a₀ : ℕ) : ℝ)) / (2 : ℝ) ^ (syrVal x - a₀)) := by ring
    have hgeom_comb : HasSum (fun k : ℕ => (6 + 3 * Real.log ((X : ℝ) / (y : ℝ)) + (k : ℝ)) / (2 : ℝ) ^ k)
        (14 + 6 * Real.log ((X : ℝ) / (y : ℝ))) := by
      have h0 : HasSum (fun k : ℕ => (1 : ℝ) / (2 : ℝ) ^ k) 2 := by
        have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        rw [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h
        exact h.congr_fun fun k => by rw [one_div_pow]
      have h1 : HasSum (fun k : ℕ => (1 + (k : ℝ)) / (2 : ℝ) ^ k) 4 := by
        simpa using hasSum_tail_linear_div_two_pow_38a 0
      have hcomb := (h0.mul_left (5 + 3 * Real.log ((X : ℝ) / (y : ℝ)))).add h1
      have hrhs : (5 + 3 * Real.log ((X : ℝ) / (y : ℝ))) * 2 + 4 = 14 + 6 * Real.log ((X : ℝ) / (y : ℝ)) := by ring
      rw [hrhs] at hcomb
      exact hcomb.congr_fun fun k => by ring
    calc ∑ x ∈ Sy, divWeight B x * (Real.log ((X : ℝ) / (y : ℝ)) + ((syrVal x : ℝ) + 2))
        ≤ ∑ x ∈ Sy, (4 / (3 * (X : ℝ))) *
            ((6 + 3 * Real.log ((X : ℝ) / (y : ℝ)) + ((syrVal x - a₀ : ℕ) : ℝ)) / (2 : ℝ) ^ (syrVal x - a₀)) :=
          Finset.sum_le_sum hpt
      _ = (4 / (3 * (X : ℝ))) * ∑ x ∈ Sy,
            ((6 + 3 * Real.log ((X : ℝ) / (y : ℝ)) + ((syrVal x - a₀ : ℕ) : ℝ)) / (2 : ℝ) ^ (syrVal x - a₀)) :=
          (Finset.mul_sum _ _ _).symm
      _ = (4 / (3 * (X : ℝ))) * ∑ k ∈ Sy.image (fun x => syrVal x - a₀),
            ((6 + 3 * Real.log ((X : ℝ) / (y : ℝ)) + (k : ℝ)) / (2 : ℝ) ^ k) := by
          rw [Finset.sum_image hinj]
      _ ≤ (4 / (3 * (X : ℝ))) * (14 + 6 * Real.log ((X : ℝ) / (y : ℝ))) :=
          mul_le_mul_of_nonneg_left
            ((hgeom_comb.summable.sum_le_tsum (Sy.image (fun x => syrVal x - a₀)) fun _ _ => by positivity).trans_eq
              hgeom_comb.tsum_eq) (by positivity)
      _ ≤ (20 + 8 * Real.log ((X : ℝ) / (y : ℝ))) / (X : ℝ) := by
          rw [show (4 / (3 * (X : ℝ))) * (14 + 6 * Real.log ((X : ℝ) / (y : ℝ))) =
              (56 / 3 + 8 * Real.log ((X : ℝ) / (y : ℝ))) / (X : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by linarith) hX_pos.le
  -- Total finite-`K` bound over ALL odd `x < K`: `≤ 1 + 4 + 28 = 33`!
  have htot_K : ∀ K : ℕ,
      ∑ x ∈ Finset.range K, (if x % 2 = 1 then divWeight B x * |res x| else 0) ≤ 33 := by
    intro K
    have hsplit_K : ∑ x ∈ Finset.range K, (if x % 2 = 1 then divWeight B x * |res x| else 0) ≤
        (∑ x ∈ Finset.range K, if x % 2 = 1 ∧ x ≤ X then divWeight B x * (1 / (3 * (x : ℝ))) else 0) +
        (∑ x ∈ Finset.range K, if x % 2 = 1 ∧ x ≤ X ∧ X < syr x then divWeight B x * 2 else 0) +
        (∑ x ∈ Finset.range K, if x % 2 = 1 ∧ X < x ∧ syr x ≤ X then
            divWeight B x * (Real.log ((X : ℝ) / (syr x : ℝ)) + ((syrVal x : ℝ) + 2)) else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hxo : x % 2 = 1
      · simp only [hxo, true_and, ↓reduceIte]
        have hb := mul_le_mul_of_nonneg_left (hres_bound x hxo) (divWeight_nonneg B x)
        refine hb.trans_eq ?_
        split_ifs <;> ring
      · simp [hxo]
    have hp1 : ∑ x ∈ Finset.range K, (if x % 2 = 1 ∧ x ≤ X then divWeight B x * (1 / (3 * (x : ℝ))) else 0) ≤ 1 := by
      rw [← Finset.sum_filter]
      set S1 := (Finset.range K).filter (fun x => x % 2 = 1 ∧ x ≤ X)
      have hsub1 : S1 ⊆ Finset.Icc 1 X := fun x hx => by
        have hm := (Finset.mem_filter.mp hx).2
        rw [Finset.mem_Icc]; omega
      calc ∑ x ∈ S1, divWeight B x * (1 / (3 * (x : ℝ)))
          ≤ ∑ x ∈ S1, (1 : ℝ) / (3 * (x : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun x _ => ?_
            calc divWeight B x * (1 / (3 * (x : ℝ)))
                ≤ (1 / (x : ℝ)) * (1 / (3 * (x : ℝ))) :=
                  mul_le_mul_of_nonneg_right (divWeight_le_inv B x) (by positivity)
              _ = 1 / (3 * (x : ℝ) ^ 2) := by ring
        _ ≤ ∑ x ∈ Finset.Icc 1 X, (1 : ℝ) / (3 * (x : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => by positivity
        _ = (1 / 3 : ℝ) * ∑ x ∈ Finset.Icc 1 X, (1 : ℝ) / ((x : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (1 / 3 : ℝ) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two_38a X) (by norm_num)
        _ ≤ 1 := by norm_num
    have hp2 : ∑ x ∈ Finset.range K, (if x % 2 = 1 ∧ x ≤ X ∧ X < syr x then divWeight B x * 2 else 0) ≤ 4 := by
      rw [← Finset.sum_filter]
      set S2 := (Finset.range K).filter (fun x => x % 2 = 1 ∧ x ≤ X ∧ X < syr x)
      have hsub2 : S2 ⊆ Finset.Icc 1 X := fun x hx => by
        have hm := (Finset.mem_filter.mp hx).2
        rw [Finset.mem_Icc]; omega
      have hpt2 : ∀ x ∈ S2, divWeight B x * 2 ≤ 4 / (X : ℝ) := by
        intro x hx
        have hm := (Finset.mem_filter.mp hx).2
        have hu_le2x : syr x ≤ 2 * x := by
          have h1 := (syr_spec_38a x).1
          have hv : 1 ≤ syrVal x := syrVal_pos_38a hm.1
          have h2 : 2 ≤ 2 ^ syrVal x := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hv)
          have hmul : 2 * syr x ≤ 2 ^ syrVal x * syr x := Nat.mul_le_mul_right _ h2
          omega
        have hX_le2x : (X : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast (show X ≤ 2 * x by omega)
        have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
        have hinv : 1 / (x : ℝ) ≤ 2 / (X : ℝ) := by
          rw [div_le_div_iff₀ hx_pos hX_pos]; linarith
        calc divWeight B x * 2 ≤ (1 / (x : ℝ)) * 2 := mul_le_mul_of_nonneg_right (divWeight_le_inv B x) (by norm_num)
          _ ≤ (2 / (X : ℝ)) * 2 := mul_le_mul_of_nonneg_right hinv (by norm_num)
          _ = 4 / (X : ℝ) := by ring
      calc ∑ x ∈ S2, divWeight B x * 2
          ≤ ∑ _x ∈ S2, (4 / (X : ℝ)) := Finset.sum_le_sum hpt2
        _ = (S2.card : ℝ) * (4 / (X : ℝ)) := by simp
        _ ≤ (X : ℝ) * (4 / (X : ℝ)) := by
            have hcard : S2.card ≤ X := by simpa [Nat.card_Icc] using Finset.card_le_card hsub2
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = 4 := by field_simp [hX_pos.ne']
    have hp3 : ∑ x ∈ Finset.range K, (if x % 2 = 1 ∧ X < x ∧ syr x ≤ X then
          divWeight B x * (Real.log ((X : ℝ) / (syr x : ℝ)) + ((syrVal x : ℝ) + 2)) else 0) ≤ 28 := by
      rw [← Finset.sum_filter]
      set S3 := (Finset.range K).filter (fun x => x % 2 = 1 ∧ X < x ∧ syr x ≤ X)
      have hmaps : ∀ x ∈ S3, syr x ∈ Finset.Icc 1 X := fun x hx => by
        have hm := (Finset.mem_filter.mp hx).2
        rw [Finset.mem_Icc]
        exact ⟨by have := (syr_spec_38a x).2; omega, hm.2.2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfib3 : ∀ y ∈ Finset.Icc 1 X,
          ∑ x ∈ S3.filter (fun x => syr x = y),
            divWeight B x * (Real.log ((X : ℝ) / (syr x : ℝ)) + ((syrVal x : ℝ) + 2)) ≤
          (20 + 8 * Real.log ((X : ℝ) / (y : ℝ))) / (X : ℝ) := by
        intro y hy
        have hfilt_eq : S3.filter (fun x => syr x = y) =
            (Finset.range K).filter (fun x => x % 2 = 1 ∧ syr x = y ∧ X < x) := by
          ext x; simp only [Finset.mem_filter, S3]
          rw [Finset.mem_Icc] at hy
          constructor
          · rintro ⟨⟨hxK, hxo, hXlt, _⟩, hxy⟩; exact ⟨hxK, hxo, hxy, hXlt⟩
          · rintro ⟨hxK, hxo, hxy, hXlt⟩; exact ⟨⟨hxK, hxo, hXlt, hxy ▸ hy.2⟩, hxy⟩
        rw [hfilt_eq]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun x hx => by
          rw [(Finset.mem_filter.mp hx).2.2.1])) (hpiece3_y y hy K)
      calc ∑ y ∈ Finset.Icc 1 X, ∑ x ∈ S3.filter (fun x => syr x = y),
              divWeight B x * (Real.log ((X : ℝ) / (syr x : ℝ)) + ((syrVal x : ℝ) + 2))
          ≤ ∑ y ∈ Finset.Icc 1 X, (20 + 8 * Real.log ((X : ℝ) / (y : ℝ))) / (X : ℝ) :=
            Finset.sum_le_sum hfib3
        _ = (1 / (X : ℝ)) * (∑ _y ∈ Finset.Icc 1 X, (20 : ℝ) +
              8 * ∑ y ∈ Finset.Icc 1 X, Real.log ((X : ℝ) / (y : ℝ))) := by
            rw [Finset.mul_sum (a := (8 : ℝ)), ← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (1 / (X : ℝ)) * (20 * (X : ℝ) + 8 * (X : ℝ)) := by
            have hconst : ∑ _y ∈ Finset.Icc 1 X, (20 : ℝ) = 20 * (X : ℝ) := by
              simp [Nat.card_Icc]; ring
            rw [hconst]
            exact mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_log_div_le_self_38a X hX) (by norm_num)))
              (by positivity)
        _ = 28 := by field_simp [hX_pos.ne']; ring
    linarith
  -- Deduce per-slice summability & uniform finite-`N` bound `≤ 33` by sending `K → ∞`!
  have hsum_abs_t : ∀ t : ℕ, Summable (fun x : ℕ =>
      if inPhaseSliceZ r (t : ℤ) x then divWeight B x * |res x| else 0) := by
    intro t
    refine summable_of_sum_range_le
      (fun x => by split_ifs <;> [exact mul_nonneg (divWeight_nonneg B x) (abs_nonneg _); exact le_rfl])
      (c := 33) fun K => ?_
    calc ∑ x ∈ Finset.range K, (if inPhaseSliceZ r (t : ℤ) x then divWeight B x * |res x| else 0)
        ≤ ∑ x ∈ Finset.range K, (if x % 2 = 1 then divWeight B x * |res x| else 0) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases h : inPhaseSliceZ r (t : ℤ) x
          · simp only [h, h.1, ↓reduceIte, le_rfl]
          · simp only [h, ↓reduceIte]
            split_ifs <;> [exact mul_nonneg (divWeight_nonneg B x) (abs_nonneg _); exact le_rfl]
      _ ≤ 33 := htot_K K
  have hsum_N_abs : ∑ t ∈ Finset.range N, ∑' x : ℕ,
      (if inPhaseSliceZ r (t : ℤ) x then divWeight B x * |res x| else 0) ≤ 33 := by
    have hlim : Tendsto (fun K : ℕ => ∑ t ∈ Finset.range N, ∑ x ∈ Finset.range K,
          if inPhaseSliceZ r (t : ℤ) x then divWeight B x * |res x| else 0)
        atTop (nhds (∑ t ∈ Finset.range N, ∑' x : ℕ,
          if inPhaseSliceZ r (t : ℤ) x then divWeight B x * |res x| else 0)) :=
      tendsto_finset_sum_38a (Finset.range N) fun t _ => (hsum_abs_t t).hasSum.tendsto_sum_nat
    refine le_of_tendsto hlim (Eventually.of_forall fun K => ?_)
    rw [Finset.sum_comm]
    calc ∑ x ∈ Finset.range K, ∑ t ∈ Finset.range N,
            (if inPhaseSliceZ r (t : ℤ) x then divWeight B x * |res x| else 0)
        ≤ ∑ x ∈ Finset.range K, (if x % 2 = 1 then divWeight B x * |res x| else 0) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hex : ∃ t ∈ Finset.range N, inPhaseSliceZ r (t : ℤ) x
          · rcases hex with ⟨t₀, ht₀, hxt₀⟩
            rw [Finset.sum_eq_single t₀]
            · simp [hxt₀, hxt₀.1]
            · intro t _ hne
              have hnot : ¬ inPhaseSliceZ r (t : ℤ) x := fun h => by
                have := inPhaseSliceZ_unique hr h hxt₀; exact hne (Int.ofNat.inj this)
              simp [hnot]
            · intro hnot; exact False.elim (hnot ht₀)
          · push Not at hex
            have h0 : ∑ t ∈ Finset.range N, (if inPhaseSliceZ r (t : ℤ) x then divWeight B x * |res x| else 0) = 0 :=
              Finset.sum_eq_zero fun t ht => by simp [hex t ht]
            rw [h0]; split_ifs <;> [exact mul_nonneg (divWeight_nonneg B x) (abs_nonneg _); exact le_rfl]
      _ ≤ 33 := htot_K K
  calc |∑ t ∈ Finset.range N, ∑' x : ℕ, if inPhaseSliceZ r (t : ℤ) x then divWeight B x * res x else 0|
      ≤ ∑ t ∈ Finset.range N, |∑' x : ℕ, if inPhaseSliceZ r (t : ℤ) x then divWeight B x * res x else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ Finset.range N, ∑' x : ℕ, (if inPhaseSliceZ r (t : ℤ) x then divWeight B x * |res x| else 0) := by
        refine Finset.sum_le_sum fun t _ => ?_
        have hnorm_eq : (fun x : ℕ => ‖if inPhaseSliceZ r (t : ℤ) x then divWeight B x * res x else 0‖) =
            fun x : ℕ => if inPhaseSliceZ r (t : ℤ) x then divWeight B x * |res x| else 0 := by
          funext x; split_ifs
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (divWeight_nonneg B x)]
          · rw [norm_zero]
        have hns : Summable (fun x : ℕ => ‖if inPhaseSliceZ r (t : ℤ) x then divWeight B x * res x else 0‖) := by
          rw [hnorm_eq]; exact hsum_abs_t t
        have hle := norm_tsum_le_tsum_norm hns
        rwa [Real.norm_eq_abs, hnorm_eq] at hle
    _ ≤ 33 := hsum_N_abs

/-- Exact unconditional logarithmic-cutoff identity:
`∃ C : ℝ, ∀ X ≥ 1, |M_0(X) - log(4/3) * A(X)| ≤ C`,
where `A(X) = ∑_{x ∈ Icc 1 X, ∃ t : ℕ, x ∈ S_t} w_B(x)`. -/
private theorem positive_phase_log_cutoff_identity_38a (B : DivComp) {r : ℕ} (hr : inDivComp B r) :
    ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
      |(∑' x : ℕ, if inPhaseSliceZ r 0 x then divWeight B x * min (Real.log (x : ℝ)) (Real.log (X : ℝ)) else 0) -
       Real.log (4 / 3) * (∑ x ∈ Finset.Icc 1 X,
         if ∃ t : ℕ, inPhaseSliceZ r (t : ℤ) x then divWeight B x else 0)| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := chi3_log_cutoff_uniform_bound_38a B hr
  obtain ⟨C₂, hC₂⟩ := psi3_cutoff_uniform_bound_38a B hr
  obtain ⟨C₃, hC₃⟩ := crossing_edge_cutoff_uniform_bound_38a B hr
  refine ⟨C₁ + Real.log 2 * C₂ + C₃, fun X hX => ?_⟩
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hlog2_nn : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  let BX : ℕ → ℝ := fun x => min (Real.log (x : ℝ)) (Real.log (X : ℝ))
  let res : ℕ → ℝ := fun x =>
    (BX x - BX (syr x)) - (if x ≤ X then Real.log (4 / 3) else 0) -
    (if syr x ≤ X then ((syrVal x : ℝ) - 2) * Real.log 2 else 0)
  let M : ℕ → ℝ := fun t =>
    ∑' x : ℕ, if inPhaseSliceZ r (t : ℤ) x then divWeight B x * BX x else 0
  let AN : ℕ → ℝ := fun N =>
    ∑ t ∈ Finset.range N, ∑ x ∈ Finset.Icc 1 X, if inPhaseSliceZ r (t : ℤ) x then divWeight B x else 0
  have hBX_bdd : ∀ x : ℕ, x % 2 = 1 → 0 ≤ BX x ∧ BX x ≤ Real.log (X : ℝ) := fun x hx =>
    ⟨le_min (Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))) hlogX_nn, min_le_right _ _⟩
  -- Exact one-step identity on each slice `t : ℕ`
  have hstep : ∀ t : ℕ,
      M t - M (t + 1) =
        (∑' y : ℕ, if inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y then divWeight B y * chi3 y * BX y else 0) +
        Real.log (4 / 3) * (∑ x ∈ Finset.Icc 1 X, if inPhaseSliceZ r (t : ℤ) x then divWeight B x else 0) +
        Real.log 2 * (∑' y : ℕ, if inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y ∧ y ≤ X then
            divWeight B y * psi3Mod (y : ZMod (3 ^ 1)) else 0) +
        (∑' x : ℕ, if inPhaseSliceZ r (t : ℤ) x then divWeight B x * res x else 0) := by
    intro t
    have hsp_t := (phaseMass_spec B hr (t : ℤ)).1.summable
    have hsp_t1 := (phaseMass_spec B hr ((t + 1 : ℕ) : ℤ)).1.summable
    -- Step A: `∑'_{x ∈ S_t} w_B(x) BX(U x) = M (t + 1) + ∑'_{y ∈ S_{t+1}} w_B(y) chi3 y BX y`
    have hpush_BX : HasSum (fun x : ℕ => if inPhaseSliceZ r (t : ℤ) x then divWeight B x * BX (syr x) else 0)
        (M (t + 1) + ∑' y : ℕ, if inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y then divWeight B y * chi3 y * BX y else 0) := by
      have hfib_BX : ∀ y : ℕ, inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y →
          HasSum (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then divWeight B x * BX (syr x) else 0)
            (divWeight B y * syrDensity 1 y * BX y) := by
        intro y hy
        have hbw := (divWeight_backward_fiber_hasSum B (inPhaseSliceZ_inDivComp hr hy) 1).mul_right (BX y)
        refine hbw.congr_fun fun x => ?_
        have h1 : syrOdd x 1 = syr x := syrOdd_one_eq_syr_38a x
        rw [h1]
        split_ifs with hx
        · rw [hx.2]
        · ring
      -- Use `tsum_phaseSlice_eq_tsum_fibers` via `syrDensity 1 y ≤ 2` and `BX y ≤ log X`
      have hg_sum : Summable (fun y : ℕ =>
          if inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y then divWeight B y * syrDensity 1 y * BX y else 0) := by
        refine (hsp_t1.mul_right (2 * Real.log (X : ℝ))).of_nonneg_of_le
          (fun y => by
            split_ifs with hy
            · exact mul_nonneg (mul_nonneg (divWeight_nonneg B y) (syrDensity_nonneg 1 y)) (hBX_bdd y hy.1).1
            · exact le_rfl)
          fun y => by
            split_ifs with hy
            · have hrho2 : syrDensity 1 y ≤ 2 := by rw [syrDensity_one_eq]; split_ifs <;> norm_num
              calc divWeight B y * syrDensity 1 y * BX y
                  ≤ divWeight B y * 2 * Real.log (X : ℝ) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hrho2 (divWeight_nonneg B y))
                      (hBX_bdd y hy.1).2 (hBX_bdd y hy.1).1 (mul_nonneg (divWeight_nonneg B y) (by norm_num))
                _ = divWeight B y * (2 * Real.log (X : ℝ)) := by ring
            · simp
      -- Pull back along fibers using `phase_slice` Fubini on nonnegative terms
      have hf_nn : ∀ x : ℕ, 0 ≤ if inPhaseSliceZ r (t : ℤ) x then divWeight B x * BX (syr x) else 0 := fun x => by
        split_ifs with hx
        · exact mul_nonneg (divWeight_nonneg B x) (hBX_bdd (syr x) (syr_spec_38a x).2).1
        · exact le_rfl
      have hf_sum : Summable (fun x : ℕ => if inPhaseSliceZ r (t : ℤ) x then divWeight B x * BX (syr x) else 0) := by
        refine (hsp_t.mul_right (Real.log (X : ℝ))).of_nonneg_of_le hf_nn fun x => ?_
        split_ifs with hx
        · exact mul_le_mul_of_nonneg_left (hBX_bdd (syr x) (syr_spec_38a x).2).2 (divWeight_nonneg B x)
        · simp
      have hts_eq : (∑' x : ℕ, if inPhaseSliceZ r (t : ℤ) x then divWeight B x * BX (syr x) else 0) =
          ∑' y : ℕ, if inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y then divWeight B y * syrDensity 1 y * BX y else 0 := by
        -- Prove equality by `le_antisymm` of partial sums (zero infinite Fubini!)
        refine le_antisymm ?_ ?_
        · refine hf_sum.tsum_le_of_sum_range_le fun K => ?_
          set Yset := (Finset.range K).image syr
          have hrew : ∑ x ∈ Finset.range K, (if inPhaseSliceZ r (t : ℤ) x then divWeight B x * BX (syr x) else 0) =
              ∑ y ∈ Yset, ∑ x ∈ Finset.range K,
                if inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y ∧ x % 2 = 1 ∧ syr x = y then divWeight B x * BX (syr x) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x hx => ?_
            by_cases hxt : inPhaseSliceZ r (t : ℤ) x
            · have hsy : inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) (syr x) := by
                have := (inPhaseSliceZ_syr_iff r (t : ℤ) hxt.1).mp hxt
                simpa [Nat.cast_add, Nat.cast_one] using this
              rw [Finset.sum_eq_single (syr x)]
              · simp only [hxt, hsy, hxt.1, and_self, ↓reduceIte]
              · intro y _ hne; simp [Ne.symm hne]
              · intro hnot; exact False.elim (hnot (Finset.mem_image_of_mem syr hx))
            · simp only [hxt, ↓reduceIte]; symm
              refine Finset.sum_eq_zero fun y _ => ?_
              split_ifs with hc
              · exfalso; apply hxt
                have := (inPhaseSliceZ_syr_iff r (t : ℤ) hc.2.1).mpr
                exact this (by simpa [hc.2.2, Nat.cast_add, Nat.cast_one] using hc.1)
              · rfl
          rw [hrew]
          refine (Finset.sum_le_sum fun y _ => ?_).trans
            (hg_sum.sum_le_tsum Yset fun y _ => by
              split_ifs with hy
              · exact mul_nonneg (mul_nonneg (divWeight_nonneg B y) (syrDensity_nonneg 1 y)) (hBX_bdd y hy.1).1
              · exact le_rfl)
          by_cases hy : inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y
          · simp only [hy, true_and, ↓reduceIte]
            exact ((hfib_BX y hy).summable.sum_le_tsum (Finset.range K) fun x _ => by
              split_ifs with hx
              · exact mul_nonneg (divWeight_nonneg B x) (hBX_bdd (syr x) (syr_spec_38a x).2).1
              · exact le_rfl).trans_eq (hfib_BX y hy).tsum_eq
          · simp only [hy, false_and, ↓reduceIte, Finset.sum_const_zero, le_rfl]
        · refine hg_sum.tsum_le_of_sum_range_le fun Z => ?_
          have hfibZ : ∀ y ∈ Finset.range Z,
              HasSum (fun x : ℕ => if inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y ∧ x % 2 = 1 ∧ syr x = y then
                  divWeight B x * BX (syr x) else 0)
                (if inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y then divWeight B y * syrDensity 1 y * BX y else 0) := by
            intro y _
            by_cases hy : inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y
            · simp only [hy, true_and, ↓reduceIte]; exact hfib_BX y hy
            · simp only [hy, false_and, ↓reduceIte]; exact hasSum_zero
          have htotZ := hasSum_sum hfibZ
          rw [← htotZ.tsum_eq]
          refine htotZ.summable.tsum_le_tsum (fun x => ?_) hf_sum
          by_cases hxt : inPhaseSliceZ r (t : ℤ) x
          · have hsy : inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) (syr x) := by
              have := (inPhaseSliceZ_syr_iff r (t : ℤ) hxt.1).mp hxt
              simpa [Nat.cast_add, Nat.cast_one] using this
            by_cases hltZ : syr x < Z
            · rw [Finset.sum_eq_single (syr x)]
              · simp only [hxt, hsy, hxt.1, and_self, ↓reduceIte, le_rfl]
              · intro y _ hne; simp [Ne.symm hne]
              · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hltZ))
            · have h0 : ∑ y ∈ Finset.range Z, (if inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y ∧ x % 2 = 1 ∧ syr x = y then
                  divWeight B x * BX (syr x) else 0) = 0 :=
                Finset.sum_eq_zero fun y hy => by rw [Finset.mem_range] at hy; simp [show syr x ≠ y by omega]
              rw [h0]; exact hf_nn x
          · have h0 : ∑ y ∈ Finset.range Z, (if inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y ∧ x % 2 = 1 ∧ syr x = y then
                divWeight B x * BX (syr x) else 0) = 0 :=
              Finset.sum_eq_zero fun y _ => by
                split_ifs with hc
                · exfalso; apply hxt
                  have := (inPhaseSliceZ_syr_iff r (t : ℤ) hc.2.1).mpr
                  exact this (by simpa [hc.2.2, Nat.cast_add, Nat.cast_one] using hc.1)
                · rfl
            rw [h0]; exact hf_nn x
      -- Split `syrDensity 1 y = 1 + chi3 y`
      have hM_t1_sum : Summable (fun y : ℕ => if inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y then divWeight B y * BX y else 0) := by
        refine (hsp_t1.mul_right (Real.log (X : ℝ))).of_nonneg_of_le
          (fun y => by split_ifs with hy <;> [exact mul_nonneg (divWeight_nonneg B y) (hBX_bdd y hy.1).1; exact le_rfl])
          fun y => by split_ifs with hy <;> [exact mul_le_mul_of_nonneg_left (hBX_bdd y hy.1).2 (divWeight_nonneg B y); simp]
      have hchi_t1_sum : Summable (fun y : ℕ =>
          if inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y then divWeight B y * chi3 y * BX y else 0) := by
        refine (hsp_t1.mul_right (Real.log (X : ℝ))).of_norm_bounded fun y => ?_
        rw [Real.norm_eq_abs]
        split_ifs with hy
        · rw [abs_mul, abs_mul, abs_of_nonneg (divWeight_nonneg B y), abs_of_nonneg (hBX_bdd y hy.1).1]
          have hchi1 : |chi3 y| ≤ 1 := by unfold chi3; split_ifs <;> norm_num
          calc divWeight B y * |chi3 y| * BX y
              ≤ divWeight B y * 1 * Real.log (X : ℝ) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hchi1 (divWeight_nonneg B y))
                  (hBX_bdd y hy.1).2 (hBX_bdd y hy.1).1 (mul_nonneg (divWeight_nonneg B y) zero_le_one)
            _ = divWeight B y * Real.log (X : ℝ) := by ring
        · rw [abs_zero, zero_mul]
      have hsplit_rho : (∑' y : ℕ, if inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y then divWeight B y * syrDensity 1 y * BX y else 0) =
          M (t + 1) + ∑' y : ℕ, if inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y then divWeight B y * chi3 y * BX y else 0 := by
        dsimp only [M]
        rw [← hM_t1_sum.tsum_add hchi_t1_sum]
        refine tsum_congr fun y => ?_
        split_ifs with hy
        · have hc : syrDensity 1 y = 1 + chi3 y := by
            have := syrDiff_zero_eq_chi3 y; unfold syrDiff at this; rw [syrDensity_zero] at this; linarith
          rw [hc]; ring
        · ring
      rw [← hsplit_rho, ← hts_eq]
      exact hf_sum.hasSum
    -- Step B: `∑'_{x ∈ S_t, U x ≤ X} w_B(x) * ((a(x) - 2) * log 2) = log 2 * ∑'_{y ∈ S_{t+1}, y ≤ X} w_B(y) * psi3Mod y`
    have hpsi_push : HasSum (fun x : ℕ =>
          if inPhaseSliceZ r (t : ℤ) x ∧ syr x ≤ X then divWeight B x * (((syrVal x : ℝ) - 2) * Real.log 2) else 0)
        (Real.log 2 * ∑' y : ℕ, if inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y ∧ y ≤ X then
          divWeight B y * psi3Mod (y : ZMod (3 ^ 1)) else 0) := by
      have hfib_y : ∀ y ∈ Finset.Icc 1 X,
          HasSum (fun x : ℕ => if inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y ∧ x % 2 = 1 ∧ syr x = y then
              divWeight B x * (((syrVal x : ℝ) - 2) * Real.log 2) else 0)
            (if inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y then
              Real.log 2 * (divWeight B y * psi3Mod (y : ZMod (3 ^ 1))) else 0) := by
        intro y _
        by_cases hy : inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y
        · simp only [hy, true_and, ↓reduceIte]
          have hs := ((syrOp_val_sub_two_eq hy.1).mul_left (divWeight B y)).mul_left (Real.log 2)
          rw [← psi3Mod_nat_eq y] at hs
          refine hs.congr_fun fun x => ?_
          split_ifs with hx
          · rw [divWeight_step B hx.1, hx.2]; ring
          · ring
        · simp only [hy, false_and, ↓reduceIte]; exact hasSum_zero
      have hsum_Icc := hasSum_sum hfib_y
      have hrhs_eq : ∑ y ∈ Finset.Icc 1 X, (if inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y then
            Real.log 2 * (divWeight B y * psi3Mod (y : ZMod (3 ^ 1))) else 0) =
          Real.log 2 * ∑' y : ℕ, if inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y ∧ y ≤ X then
            divWeight B y * psi3Mod (y : ZMod (3 ^ 1)) else 0 := by
        rw [tsum_eq_sum (s := Finset.Icc 1 X) (fun y hy => by
          rw [Finset.mem_Icc] at hy
          split_ifs with hc
          · exact False.elim (hy ⟨by have := hc.1.1; omega, hc.2⟩)
          · rfl), Finset.mul_sum]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [Finset.mem_Icc] at hy
        by_cases h1 : inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y
        · simp only [h1, hy.2, and_self, ↓reduceIte]
        · simp only [h1, false_and, ↓reduceIte, mul_zero]
      rw [hrhs_eq] at hsum_Icc
      refine hsum_Icc.congr_fun fun x => ?_
      by_cases hx : inPhaseSliceZ r (t : ℤ) x ∧ syr x ≤ X
      · have hsy_mem : syr x ∈ Finset.Icc 1 X := by
          rw [Finset.mem_Icc]; exact ⟨by have := (syr_spec_38a x).2; omega, hx.2⟩
        have hsy_sl : inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) (syr x) := by
          have := (inPhaseSliceZ_syr_iff r (t : ℤ) hx.1.1).mp hx.1
          simpa [Nat.cast_add, Nat.cast_one] using this
        rw [Finset.sum_eq_single (syr x)]
        · simp only [hx.1, hx.2, hsy_sl, hx.1.1, and_self, ↓reduceIte]
        · intro y _ hne; simp [Ne.symm hne]
        · intro hnot; exact False.elim (hnot hsy_mem)
      · simp only [hx, ↓reduceIte]
        symm; refine Finset.sum_eq_zero fun y hy => ?_
        rw [Finset.mem_Icc] at hy
        split_ifs with hc
        · exfalso; apply hx
          refine ⟨?_, hc.2.2.symm ▸ hy.2⟩
          have := (inPhaseSliceZ_syr_iff r (t : ℤ) hc.2.1).mpr
          exact this (by simpa [hc.2.2, Nat.cast_add, Nat.cast_one] using hc.1)
        · rfl
    -- Step C: Combine `M t - hpush_BX` with `1_{x ≤ X} * log(4/3)` + `hpsi_push` + `res`!
    have hM_t_has : HasSum (fun x : ℕ => if inPhaseSliceZ r (t : ℤ) x then divWeight B x * BX x else 0) (M t) := by
      have hs : Summable (fun x : ℕ => if inPhaseSliceZ r (t : ℤ) x then divWeight B x * BX x else 0) :=
        (hsp_t.mul_right (Real.log (X : ℝ))).of_nonneg_of_le
          (fun x => by split_ifs with hx <;> [exact mul_nonneg (divWeight_nonneg B x) (hBX_bdd x hx.1).1; exact le_rfl])
          fun x => by split_ifs with hx <;> [exact mul_le_mul_of_nonneg_left (hBX_bdd x hx.1).2 (divWeight_nonneg B x); simp]
      exact hs.hasSum
    have hA_t_has : HasSum (fun x : ℕ => if inPhaseSliceZ r (t : ℤ) x ∧ x ≤ X then divWeight B x * Real.log (4 / 3) else 0)
        (Real.log (4 / 3) * ∑ x ∈ Finset.Icc 1 X, if inPhaseSliceZ r (t : ℤ) x then divWeight B x else 0) := by
      have hs : Summable (fun x : ℕ => if inPhaseSliceZ r (t : ℤ) x ∧ x ≤ X then divWeight B x * Real.log (4 / 3) else 0) :=
        summable_of_ne_finset_zero (s := Finset.Icc 1 X) fun x hx => by
          rw [Finset.mem_Icc] at hx
          split_ifs with hc
          · exact False.elim (hx ⟨by have := hc.1.1; omega, hc.2⟩)
          · rfl
      have heq : (∑' x : ℕ, if inPhaseSliceZ r (t : ℤ) x ∧ x ≤ X then divWeight B x * Real.log (4 / 3) else 0) =
          Real.log (4 / 3) * ∑ x ∈ Finset.Icc 1 X, if inPhaseSliceZ r (t : ℤ) x then divWeight B x else 0 := by
        rw [tsum_eq_sum (s := Finset.Icc 1 X) (fun x hx => by
          rw [Finset.mem_Icc] at hx
          split_ifs with hc
          · exact False.elim (hx ⟨by have := hc.1.1; omega, hc.2⟩)
          · rfl), Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_Icc] at hx
        by_cases h1 : inPhaseSliceZ r (t : ℤ) x
        · simp only [h1, hx.2, and_self, ↓reduceIte]; ring
        · simp only [h1, false_and, ↓reduceIte, mul_zero]
      rw [← heq]; exact hs.hasSum
    have hres_has := ((hM_t_has.sub hpush_BX).sub hA_t_has).sub hpsi_push
    have hres_congr : HasSum (fun x : ℕ => if inPhaseSliceZ r (t : ℤ) x then divWeight B x * res x else 0)
        (M t - (M (t + 1) + ∑' y : ℕ, if inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y then divWeight B y * chi3 y * BX y else 0) -
          Real.log (4 / 3) * (∑ x ∈ Finset.Icc 1 X, if inPhaseSliceZ r (t : ℤ) x then divWeight B x else 0) -
          Real.log 2 * ∑' y : ℕ, if inPhaseSliceZ r ((t + 1 : ℕ) : ℤ) y ∧ y ≤ X then
            divWeight B y * psi3Mod (y : ZMod (3 ^ 1)) else 0) := by
      refine hres_has.congr_fun fun x => ?_
      dsimp only [res]
      by_cases hx : inPhaseSliceZ r (t : ℤ) x
      · by_cases h1 : x ≤ X <;> by_cases h2 : syr x ≤ X <;> simp [hx, h1, h2] <;> ring
      · simp [hx]
    linarith [hres_congr.tsum_eq]
  -- Telescope `hstep` from `t = 0` to `N - 1`
  have htele : ∀ N : ℕ,
      |M 0 - M N - Real.log (4 / 3) * AN N| ≤ C₁ + Real.log 2 * C₂ + C₃ := by
    intro N
    have hsum_t : M 0 - M N = ∑ t ∈ Finset.range N, (M t - M (t + 1)) := by
      induction N with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ← ih]; ring
    have hIcc_eq : ∀ f : ℕ → ℝ, ∑ t ∈ Finset.range N, f (t + 1) = ∑ t ∈ Finset.Icc 1 N, f t := fun f => by
      clear hsum_t
      induction N with
      | zero => simp
      | succ n ih =>
        have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hnot : n + 1 ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
        rw [Finset.sum_range_succ, ih, hI, Finset.sum_insert hnot]; ring
    have hident : M 0 - M N - Real.log (4 / 3) * AN N =
        (∑ t ∈ Finset.Icc 1 N, ∑' y : ℕ, if inPhaseSliceZ r (t : ℤ) y then divWeight B y * chi3 y * BX y else 0) +
        Real.log 2 * (∑ t ∈ Finset.Icc 1 N, ∑' y : ℕ, if inPhaseSliceZ r (t : ℤ) y ∧ y ≤ X then
            divWeight B y * psi3Mod (y : ZMod (3 ^ 1)) else 0) +
        (∑ t ∈ Finset.range N, ∑' x : ℕ, if inPhaseSliceZ r (t : ℤ) x then divWeight B x * res x else 0) := by
      rw [hsum_t]
      simp_rw [hstep]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum,
        hIcc_eq (fun s => ∑' y : ℕ, if inPhaseSliceZ r (s : ℤ) y then divWeight B y * chi3 y * BX y else 0),
        hIcc_eq (fun s => ∑' y : ℕ, if inPhaseSliceZ r (s : ℤ) y ∧ y ≤ X then divWeight B y * psi3Mod (y : ZMod (3 ^ 1)) else 0)]
      dsimp only [AN]; ring
    rw [hident]
    have hb1 := hC₁ X hX N
    have hb2 := hC₂ X hX N
    have hb3 := hC₃ X hX N
    set T1 := ∑ t ∈ Finset.Icc 1 N, ∑' y : ℕ, if inPhaseSliceZ r (t : ℤ) y then divWeight B y * chi3 y * BX y else 0
    set T2 := ∑ t ∈ Finset.Icc 1 N, ∑' y : ℕ, if inPhaseSliceZ r (t : ℤ) y ∧ y ≤ X then divWeight B y * psi3Mod (y : ZMod (3 ^ 1)) else 0
    set T3 := ∑ t ∈ Finset.range N, ∑' x : ℕ, if inPhaseSliceZ r (t : ℤ) x then divWeight B x * res x else 0
    calc |(T1 + Real.log 2 * T2) + T3|
        ≤ |T1 + Real.log 2 * T2| + |T3| := abs_add_le _ _
      _ ≤ (|T1| + |Real.log 2 * T2|) + |T3| := add_le_add (abs_add_le _ _) le_rfl
      _ = |T1| + Real.log 2 * |T2| + |T3| := by rw [abs_mul, abs_of_nonneg hlog2_nn]
      _ ≤ C₁ + Real.log 2 * C₂ + C₃ :=
          add_le_add (add_le_add hb1 (mul_le_mul_of_nonneg_left hb2 hlog2_nn)) hb3
  -- Pass `N → ∞`: `M N → 0` (`phaseMass_pos_tendsto_zero`) and `AN N` is eventually constant `= A(X)`!
  have hM_lim : Tendsto M atTop (nhds 0) := by
    have hbound_lim : Tendsto (fun N : ℕ => Real.log (X : ℝ) * phaseMass B r (N : ℤ)) atTop (nhds 0) := by
      simpa using (phaseMass_pos_tendsto_zero B hr).const_mul (Real.log (X : ℝ))
    refine squeeze_zero (fun N => tsum_nonneg fun x => by
        split_ifs with hx
        · exact mul_nonneg (divWeight_nonneg B x) (hBX_bdd x hx.1).1
        · exact le_rfl)
      (fun N => ?_) hbound_lim
    have hsp := (phaseMass_spec B hr (N : ℤ)).1
    have hMN_sum : Summable (fun x : ℕ => if inPhaseSliceZ r (N : ℤ) x then divWeight B x * BX x else 0) :=
      (hsp.summable.mul_right (Real.log (X : ℝ))).of_nonneg_of_le
        (fun x => by split_ifs with hx <;> [exact mul_nonneg (divWeight_nonneg B x) (hBX_bdd x hx.1).1; exact le_rfl])
        fun x => by split_ifs with hx <;> [exact mul_le_mul_of_nonneg_left (hBX_bdd x hx.1).2 (divWeight_nonneg B x); simp]
    calc M N ≤ ∑' x : ℕ, (if inPhaseSliceZ r (N : ℤ) x then divWeight B x else 0) * Real.log (X : ℝ) :=
          hMN_sum.tsum_le_tsum (fun x => by
            split_ifs with hx
            · exact mul_le_mul_of_nonneg_left (hBX_bdd x hx.1).2 (divWeight_nonneg B x)
            · simp) (hsp.summable.mul_right _)
      _ = Real.log (X : ℝ) * phaseMass B r (N : ℤ) := by rw [tsum_mul_right, hsp.tsum_eq, mul_comm]
  let phaseOf : ℕ → ℕ := fun x => if h : ∃ t : ℕ, inPhaseSliceZ r (t : ℤ) x then h.choose else 0
  set T := (Finset.Icc 1 X).sup phaseOf + 1
  have hAN_ev : ∀ N : ℕ, T ≤ N →
      AN N = ∑ x ∈ Finset.Icc 1 X, if ∃ t : ℕ, inPhaseSliceZ r (t : ℤ) x then divWeight B x else 0 := by
    intro N hN
    dsimp only [AN]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    by_cases hex : ∃ t : ℕ, inPhaseSliceZ r (t : ℤ) x
    · simp only [hex, ↓reduceIte]
      have ht0 : inPhaseSliceZ r (phaseOf x : ℤ) x := by
        dsimp only [phaseOf]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec
      have hltN : phaseOf x < N := by
        have := Finset.le_sup (f := phaseOf) hx; dsimp only [T] at hN; omega
      rw [Finset.sum_eq_single (phaseOf x)]
      · simp [ht0]
      · intro t _ hne
        have hnot : ¬ inPhaseSliceZ r (t : ℤ) x := fun h => by
          have := inPhaseSliceZ_unique hr h ht0; exact hne (Int.ofNat.inj this)
        simp [hnot]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hltN))
    · simp only [hex, ↓reduceIte]
      exact Finset.sum_eq_zero fun t _ => by simp [show ¬ inPhaseSliceZ r (t : ℤ) x from fun h => hex ⟨t, h⟩]
  have hAN_lim : Tendsto AN atTop
      (nhds (∑ x ∈ Finset.Icc 1 X, if ∃ t : ℕ, inPhaseSliceZ r (t : ℤ) x then divWeight B x else 0)) :=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop T] with N hN; exact (hAN_ev N hN).symm)
  have hlim_abs : Tendsto (fun N : ℕ => |M 0 - M N - Real.log (4 / 3) * AN N|) atTop
      (nhds (|M 0 - 0 - Real.log (4 / 3) *
        (∑ x ∈ Finset.Icc 1 X, if ∃ t : ℕ, inPhaseSliceZ r (t : ℤ) x then divWeight B x else 0)|)) :=
    ((tendsto_const_nhds.sub hM_lim).sub (hAN_lim.const_mul (Real.log (4 / 3)))).abs
  rw [sub_zero] at hlim_abs
  exact le_of_tendsto hlim_abs (Eventually.of_forall htele)

/-- **Pillar 1.3 — Unconditional Positive-Phase Summability ↔ Finite Slice Shannon Entropy
(`positive_phase_summable_iff_finite_slice_entropy_unconditional`):**
Closes Wave 36A's bounded-discrepancy caveat **100% UNCONDITIONALLY**:
for EVERY divergent component `B : DivComp` and basepoint `r ∈ B`, with ZERO discrepancy
hypotheses,
`Summable (fun t : ℕ => phaseMass B r (t : ℤ)) ↔ FiniteSliceEntropy(μ_0)`. -/
theorem positive_phase_summable_iff_finite_slice_entropy_unconditional
    (B : DivComp) {r : ℕ} (hr : inDivComp B r) :
    Summable (fun t : ℕ => phaseMass B r (t : ℤ)) ↔
    Summable (fun x : ℕ =>
      if inPhaseSliceZ r 0 x then -muWeight B r 0 x * Real.log (muWeight B r 0 x) else 0) := by
  rw [← slice_log_moment_iff_shannon_entropy B hr 0]
  obtain ⟨C, hC⟩ := positive_phase_log_cutoff_identity_38a B hr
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
    -- Bound `A(X)` by `∑'_t P_B(t)`: pick `T` larger than the unique phase `t(x)` of every `x ∈ Icc 1 X`
    let phaseOf : ℕ → ℕ := fun x => if h : ∃ t : ℕ, inPhaseSliceZ r (t : ℤ) x then h.choose else 0
    set T := (Finset.Icc 1 X).sup phaseOf + 1
    have hA_le : (∑ x ∈ Finset.Icc 1 X, if ∃ t : ℕ, inPhaseSliceZ r (t : ℤ) x then divWeight B x else 0) ≤
        ∑' t : ℕ, phaseMass B r (t : ℤ) := by
      have hA_eq : (∑ x ∈ Finset.Icc 1 X, if ∃ t : ℕ, inPhaseSliceZ r (t : ℤ) x then divWeight B x else 0) =
          ∑ t ∈ Finset.range T, ∑ x ∈ Finset.Icc 1 X, if inPhaseSliceZ r (t : ℤ) x then divWeight B x else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x hx => ?_
        by_cases hex : ∃ t : ℕ, inPhaseSliceZ r (t : ℤ) x
        · simp only [hex, ↓reduceIte]
          have ht0 : inPhaseSliceZ r (phaseOf x : ℤ) x := by dsimp only [phaseOf]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec
          have hltT : phaseOf x < T := by have := Finset.le_sup (f := phaseOf) hx; dsimp only [T]; omega
          rw [Finset.sum_eq_single (phaseOf x)]
          · simp [ht0]
          · intro t _ hne
            have hnot : ¬ inPhaseSliceZ r (t : ℤ) x := fun h => by
              have := inPhaseSliceZ_unique hr h ht0; exact hne (Int.ofNat.inj this)
            simp [hnot]
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hltT))
        · simp only [hex, ↓reduceIte]; symm
          exact Finset.sum_eq_zero fun t _ => by simp [show ¬ inPhaseSliceZ r (t : ℤ) x from fun h => hex ⟨t, h⟩]
      rw [hA_eq]
      calc ∑ t ∈ Finset.range T, ∑ x ∈ Finset.Icc 1 X, (if inPhaseSliceZ r (t : ℤ) x then divWeight B x else 0)
          ≤ ∑ t ∈ Finset.range T, phaseMass B r (t : ℤ) :=
            Finset.sum_le_sum fun t _ =>
              ((phaseMass_spec B hr (t : ℤ)).1.summable.sum_le_tsum (Finset.Icc 1 X)
                fun _ _ => by split_ifs <;> [exact divWeight_nonneg B _; exact le_rfl]).trans_eq
                (phaseMass_spec B hr (t : ℤ)).1.tsum_eq
        _ ≤ ∑' t : ℕ, phaseMass B r (t : ℤ) :=
            hP_sum.sum_le_tsum (Finset.range T) fun t _ => (phaseMass_spec B hr (t : ℤ)).2.1.le
    have habs := (abs_le.mp (hC X hX1)).2
    nlinarith
  · intro hlog_sum
    set L₀ := ∑' x : ℕ, if inPhaseSliceZ r 0 x then divWeight B x * Real.log (x : ℝ) else 0
    refine summable_of_sum_range_le (fun t => (phaseMass_spec B hr (t : ℤ)).2.1.le)
      (c := (L₀ + C) / Real.log (4 / 3)) fun N => ?_
    have hlim_t : ∀ t : ℕ,
        Tendsto (fun X : ℕ => ∑ x ∈ Finset.Icc 1 X, if inPhaseSliceZ r (t : ℤ) x then divWeight B x else 0)
          atTop (nhds (phaseMass B r (t : ℤ))) := by
      intro t
      have h1 := (phaseMass_spec B hr (t : ℤ)).1.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      refine h1.congr fun X => ?_
      dsimp only [Function.comp_apply]
      have h0 : (if inPhaseSliceZ r (t : ℤ) 0 then divWeight B 0 else 0) = 0 := by
        simp [show ¬ inPhaseSliceZ r (t : ℤ) 0 from fun h => by have := h.1; omega]
      have hrew : Finset.range (X + 1) = insert 0 (Finset.Icc 1 X) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrew, Finset.sum_insert (by simp), h0, zero_add]
    have hlim_N : Tendsto (fun X : ℕ =>
        ∑ t ∈ Finset.range N, ∑ x ∈ Finset.Icc 1 X, if inPhaseSliceZ r (t : ℤ) x then divWeight B x else 0)
        atTop (nhds (∑ t ∈ Finset.range N, phaseMass B r (t : ℤ))) :=
      tendsto_finset_sum_38a (Finset.range N) fun t _ => hlim_t t
    refine le_of_tendsto hlim_N (Eventually.of_forall fun X => ?_)
    by_cases hX0 : X = 0
    · subst hX0
      simp only [show Finset.Icc 1 0 = ∅ from by decide, Finset.sum_empty, Finset.sum_const_zero]
      have hM0_nn : 0 ≤ L₀ := tsum_nonneg fun x => by
        split_ifs with hx
        · exact mul_nonneg (divWeight_nonneg B x) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by have := hx.1; omega)))
        · exact le_rfl
      have hA1_nn : 0 ≤ ∑ x ∈ Finset.Icc 1 1, if ∃ t : ℕ, inPhaseSliceZ r (t : ℤ) x then divWeight B x else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact divWeight_nonneg B _; exact le_rfl]
      have hM1_le : (∑' x : ℕ, if inPhaseSliceZ r 0 x then divWeight B x * min (Real.log (x : ℝ)) (Real.log (1 : ℝ)) else 0) ≤ L₀ := by
        refine (hM0_sum 1 le_rfl).tsum_le_tsum (fun x => ?_) hlog_sum
        split_ifs with hx
        · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (divWeight_nonneg B x)
        · exact le_rfl
      have habs1 := (abs_le.mp (hC 1 le_rfl)).1
      exact div_nonneg (by nlinarith) hlog43_pos.le
    · have hX1 : 1 ≤ X := by omega
      have hle_A : (∑ t ∈ Finset.range N, ∑ x ∈ Finset.Icc 1 X, if inPhaseSliceZ r (t : ℤ) x then divWeight B x else 0) ≤
          ∑ x ∈ Finset.Icc 1 X, if ∃ t : ℕ, inPhaseSliceZ r (t : ℤ) x then divWeight B x else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hex : ∃ t ∈ Finset.range N, inPhaseSliceZ r (t : ℤ) x
        · rcases hex with ⟨t₀, ht₀, hxt₀⟩
          rw [Finset.sum_eq_single t₀]
          · simp [hxt₀, show ∃ t : ℕ, inPhaseSliceZ r (t : ℤ) x from ⟨t₀, hxt₀⟩]
          · intro t _ hne
            have hnot : ¬ inPhaseSliceZ r (t : ℤ) x := fun h => by
              have := inPhaseSliceZ_unique hr h hxt₀; exact hne (Int.ofNat.inj this)
            simp [hnot]
          · intro hnot; exact False.elim (hnot ht₀)
        · push Not at hex
          have h0 : ∑ t ∈ Finset.range N, (if inPhaseSliceZ r (t : ℤ) x then divWeight B x else 0) = 0 :=
            Finset.sum_eq_zero fun t ht => by simp [hex t ht]
          rw [h0]; split_ifs <;> [exact divWeight_nonneg B x; exact le_rfl]
      have hM_le : (∑' x : ℕ, if inPhaseSliceZ r 0 x then divWeight B x * min (Real.log (x : ℝ)) (Real.log (X : ℝ)) else 0) ≤ L₀ := by
        refine (hM0_sum X hX1).tsum_le_tsum (fun x => ?_) hlog_sum
        split_ifs with hx
        · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (divWeight_nonneg B x)
        · exact le_rfl
      have habs := (abs_le.mp (hC X hX1)).1
      rw [le_div_iff₀ hlog43_pos]
      nlinarith

end Pillar1EquidistributionAndEntropy

/-! ## Section 2: Pillar 2 — Exact Initial-Period Excess Criterion & Exact `H_2(1 / log₂ 3)` Binary Prefix-Set Dimension -/

section Pillar2PeriodExcessAndAtomicDimension

/-! ### 2.1 Exact Initial-Period Excess Criterion for No-Divergence -/

/-- Odd positive integers strictly below `N`. -/
def oddBelow (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun y => y % 2 = 1)

/-- Exact single-period excess `Δ_k = (1 / (2 * 3^k)) * ∑_{y < 2 * 3^k odd} (h(y) - ρ_k(y))`. -/
noncomputable def periodExcess (k : ℕ) : ℝ :=
  (1 / (2 * (3 : ℝ) ^ k)) * ∑ y ∈ oddBelow (2 * 3 ^ k), (syrLimit y - syrDensity k y)

/-- **Pillar 2.1a — Exact Complete-Period Average Identity:**
For every `k : ℕ`, `(1 / (2 * 3^k)) * ∑_{y < 2 * 3^k odd} ρ_k(y) = 1 / 2`. -/
theorem initial_period_syrDensity_mean_eq_half (k : ℕ) :
    (1 / (2 * (3 : ℝ) ^ k)) * ∑ y ∈ oddBelow (2 * 3 ^ k), syrDensity k y = 1 / 2 := by
  have h3k_pos : 0 < 3 ^ k := by positivity
  -- Bijection `j ↦ 2 * j + 1` between `Finset.range (3 ^ k)` and `oddBelow (2 * 3 ^ k)`
  have hodd_eq : oddBelow (2 * 3 ^ k) = (Finset.range (3 ^ k)).image (fun j : ℕ => 2 * j + 1) := by
    ext y
    simp only [oddBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hy, hodd⟩
      exact ⟨y / 2, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by omega, by omega⟩
  have h2j_inj : Set.InjOn (fun j : ℕ => 2 * j + 1) (Finset.range (3 ^ k) : Set ℕ) := by
    intro a _ b _ h; dsimp only at h; omega
  rw [hodd_eq, Finset.sum_image h2j_inj]
  -- Bijection `j ↦ ((2 * j + 1 : ℕ) : ZMod (3 ^ k))` from `Fin (3 ^ k)` to `ZMod (3 ^ k)`
  have hsum_zmod : ∑ j ∈ Finset.range (3 ^ k), syrDensity k (2 * j + 1) =
      ∑ z : ZMod (3 ^ k), syrDensityMod k z := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => syrDensity k (2 * j + 1))]
    let e : Fin (3 ^ k) → ZMod (3 ^ k) := fun j => ((2 * j.1 + 1 : ℕ) : ZMod (3 ^ k))
    have he_inj : Function.Injective e := by
      intro a b hab
      have hmod : 2 * a.1 + 1 ≡ 2 * b.1 + 1 [MOD 3 ^ k] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp hab
      have h2mod : 2 * a.1 ≡ 2 * b.1 [MOD 3 ^ k] := Nat.ModEq.add_right_cancel' 1 hmod
      have hcop : Nat.Coprime (3 ^ k) 2 := (show Nat.Coprime 3 2 by decide).pow_left k
      have hab_mod : a.1 ≡ b.1 [MOD 3 ^ k] := Nat.ModEq.cancel_left_of_coprime hcop h2mod
      rw [Nat.ModEq, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at hab_mod
      exact Fin.ext hab_mod
    have he_bij : Function.Bijective e :=
      (Fintype.bijective_iff_injective_and_card e).mpr ⟨he_inj, by simp [ZMod.card]⟩
    exact Fintype.sum_bijective e he_bij _ _ fun j => rfl
  rw [hsum_zmod]
  have hsum_rho : ∑ z : ZMod (3 ^ k), syrDensityMod k z = (3 : ℝ) ^ k := by
    unfold syrDensityMod
    rw [← Finset.mul_sum, Collatz.Theory.syrLaw_sum_one, mul_one]
  rw [hsum_rho]
  have h3ne : (3 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h3ne]

theorem periodExcess_eq_cesaroMeanLimit_sub_half (k : ℕ) :
    periodExcess k = cesaroMeanLimit (2 * 3 ^ k) - 1 / 2 := by
  have hset : oddBelow (2 * 3 ^ k) = (Finset.Icc 1 (2 * 3 ^ k)).filter (fun y => y % 2 = 1) := by
    ext y
    simp only [oddBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hy, hodd⟩; exact ⟨⟨by omega, by omega⟩, hodd⟩
    · rintro ⟨⟨_, hy⟩, hodd⟩; exact ⟨by omega, hodd⟩
  unfold periodExcess
  rw [Finset.sum_sub_distrib, mul_sub, initial_period_syrDensity_mean_eq_half k, hset]
  unfold cesaroMeanLimit
  push_cast
  ring

/-- **Pillar 2.1b — Initial-Period Excess Lower Bound (`initial_period_excess_ge_two_divFlux`):**
Every finite set `S` of distinct divergent components forces `Δ_k ≥ 2 * ∑_{B ∈ S} F_B - ε`
eventually (and `liminf Δ_k ≥ 2 * ∑_{B ∈ S} F_B` whenever `periodExcess` is cobounded). -/
theorem initial_period_excess_ge_two_divFlux (S : Finset DivComp) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      2 * (∑ B ∈ S, divFlux B) - ε ≤ periodExcess k) ∧
    (Filter.IsCoboundedUnder (· ≥ ·) atTop periodExcess →
      2 * (∑ B ∈ S, divFlux B) ≤ liminf periodExcess atTop) := by
  have h23 : Tendsto (fun k : ℕ => 2 * 3 ^ k) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun M => ⟨M, fun k hk => ?_⟩
    have h1 : k < 3 ^ k := Nat.lt_pow_self (by decide : 1 < 3)
    omega
  have hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      2 * (∑ B ∈ S, divFlux B) - ε ≤ periodExcess k := by
    intro ε hε
    have h1 := h23.eventually (cesaro_mean_excess_of_divergent S ε hε)
    exact h1.mono fun k hk => by
      rw [periodExcess_eq_cesaroMeanLimit_sub_half k]
      linarith
  refine ⟨hev, fun hcb => ?_⟩
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  refine Filter.le_liminf_of_le hcb ?_
  exact (hev (2 * (∑ B ∈ S, divFlux B) - b) (sub_pos.mpr hb)).mono fun _ hk => by linarith

/-- **Pillar 2.1c — Initial-Period Excess Boundedness Criterion:**
If `periodExcess k` drops arbitrarily close to `≤ 0` along infinitely many periods `k`
(equivalently, if `periodExcess` is cobounded with `liminf periodExcess ≤ 0`), then every
positive orbit of frozen `Collatz.iter` is bounded. -/
theorem initial_period_excess_le_zero_implies_all_orbits_bounded :
    ((∀ ε : ℝ, 0 < ε → ∃ᶠ k : ℕ in atTop, periodExcess k ≤ ε) →
      ∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n))) ∧
    ((Filter.IsCoboundedUnder (· ≥ ·) atTop periodExcess ∧ liminf periodExcess atTop ≤ 0) →
      ∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n))) := by
  have hfreq_imp : (∀ ε : ℝ, 0 < ε → ∃ᶠ k : ℕ in atTop, periodExcess k ≤ ε) →
      ∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n)) := by
    intro hfreq n hn
    by_contra hunb
    have hdiv_n : IsDivergentOrbit n := by
      intro B; by_contra hle; push Not at hle
      exact hunb ⟨B, by rintro _ ⟨k, rfl⟩; exact hle k⟩
    have hodd := divergent_syrIter_tendsto_atTop.2.2.1 n hn hdiv_n
    let B₀ : DivComp := Quotient.mk divCompSetoid ⟨n / 2 ^ twoVal n, hodd⟩
    have hFpos : 0 < divFlux B₀ := divFlux_pos B₀
    have hev := (initial_period_excess_ge_two_divFlux {B₀}).1 (divFlux B₀ / 2) (by linarith)
    simp only [Finset.sum_singleton] at hev
    have hfr := hfreq (divFlux B₀ / 2) (by linarith)
    rcases (hfr.and_eventually hev).exists with ⟨k, hle, hge⟩
    linarith
  refine ⟨hfreq_imp, ?_⟩
  rintro ⟨hcb, hlim⟩
  refine hfreq_imp fun ε hε => ?_
  have hlt : liminf periodExcess atTop < ε := lt_of_le_of_lt hlim hε
  have hfr : ∃ᶠ k : ℕ in atTop, periodExcess k < ε := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    have hge : ∀ᶠ k : ℕ in atTop, ε ≤ periodExcess k := hnot.mono fun _ h => not_lt.mp h
    have hle := Filter.le_liminf_of_le hcb hge
    linarith
  exact hfr.mono fun _ h => h.le

/-! ### 2.2 Certified Binary Entropy Enclosure `H_2(1 / log₂ 3) ∈ (0.949955, 0.949956)` -/

/-- Binary Shannon entropy `H_2(p) = -(p log p + (1 - p) log (1 - p)) / log 2`. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2

/-- Critical Collatz drift ratio `p_crit = 1 / log₂ 3 = log 2 / log 3`. -/
noncomputable def pCrit : ℝ := Real.log 2 / Real.log 3

/-- Elementary Gibbs/KL proof that `binaryEntropy` is strictly decreasing on `(1 / 2, 1)`. -/
theorem binaryEntropy_strictAntiOn_half_one {p₁ p₂ : ℝ}
    (hp₁ : 1 / 2 < p₁) (h12 : p₁ < p₂) (hp₂ : p₂ < 1) :
    binaryEntropy p₂ < binaryEntropy p₁ := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hp1_pos : 0 < p₁ := by linarith
  have hq1_pos : 0 < 1 - p₁ := by linarith
  have hp2_pos : 0 < p₂ := by linarith
  have hq2_pos : 0 < 1 - p₂ := by linarith
  -- Gibbs inequality: `p₂ log(p₁ / p₂) + (1 - p₂) log((1 - p₁)/(1 - p₂)) ≤ 0`
  have hkl1 : Real.log (p₁ / p₂) ≤ p₁ / p₂ - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hp1_pos hp2_pos)
  have hkl2 : Real.log ((1 - p₁) / (1 - p₂)) ≤ (1 - p₁) / (1 - p₂) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hq1_pos hq2_pos)
  have hkl_nonneg : 0 ≤ p₂ * Real.log (p₂ / p₁) + (1 - p₂) * Real.log ((1 - p₂) / (1 - p₁)) := by
    have h1 : p₂ * Real.log (p₁ / p₂) ≤ p₁ - p₂ := by
      have hm := mul_le_mul_of_nonneg_left hkl1 hp2_pos.le
      have heq : p₂ * (p₁ / p₂ - 1) = p₁ - p₂ := by field_simp [hp2_pos.ne']
      linarith
    have h2 : (1 - p₂) * Real.log ((1 - p₁) / (1 - p₂)) ≤ (1 - p₁) - (1 - p₂) := by
      have hm := mul_le_mul_of_nonneg_left hkl2 hq2_pos.le
      have heq : (1 - p₂) * ((1 - p₁) / (1 - p₂) - 1) = (1 - p₁) - (1 - p₂) := by
        field_simp [hq2_pos.ne']
      linarith
    rw [Real.log_div hp1_pos.ne' hp2_pos.ne'] at h1
    rw [Real.log_div hq1_pos.ne' hq2_pos.ne'] at h2
    rw [Real.log_div hp2_pos.ne' hp1_pos.ne', Real.log_div hq2_pos.ne' hq1_pos.ne']
    linarith
  -- Slope term: `(p₂ - p₁) * log(p₁ / (1 - p₁)) > 0`
  have hgt1 : 1 < p₁ / (1 - p₁) := (one_lt_div hq1_pos).mpr (by linarith)
  have hslope : 0 < (p₂ - p₁) * Real.log (p₁ / (1 - p₁)) :=
    mul_pos (by linarith) (Real.log_pos hgt1)
  have hident :
      (p₂ * Real.log p₂ + (1 - p₂) * Real.log (1 - p₂)) -
      (p₁ * Real.log p₁ + (1 - p₁) * Real.log (1 - p₁)) =
      (p₂ - p₁) * Real.log (p₁ / (1 - p₁)) +
      (p₂ * Real.log (p₂ / p₁) + (1 - p₂) * Real.log ((1 - p₂) / (1 - p₁))) := by
    rw [Real.log_div hp1_pos.ne' hq1_pos.ne', Real.log_div hp2_pos.ne' hp1_pos.ne',
      Real.log_div hq2_pos.ne' hq1_pos.ne']
    ring
  unfold binaryEntropy
  refine div_lt_div_of_pos_right ?_ hlog2
  linarith

/-- **Pillar 2.2 — Kernel-Certified Binary Entropy Enclosure (`binaryEntropy_inv_log2_three_bracket`):**
`949955 / 1000000 < H_2(1 / log₂ 3) < 949956 / 1000000`, proved purely via kernel-evaluated
integer Taylor enclosures (`logSeries_enclosure` & `log_two_three_enclosure`), ZERO `native_decide`. -/
theorem binaryEntropy_inv_log2_three_bracket :
    (949955 / 1000000 : ℝ) < binaryEntropy pCrit ∧
    binaryEntropy pCrit < (949956 / 1000000 : ℝ) := by
  have hlog23 := Collatz.Theory.EffectiveLinearFormsAndPade.log_two_three_enclosure 10 14 12
  have h2_lo_val : Collatz.Theory.EffectiveLinearFormsAndPade.log2Lo 10 14 12 ≥ 6931471774 := by decide
  have h2_hi_val : Collatz.Theory.EffectiveLinearFormsAndPade.log2Hi 10 14 12 ≤ 6931471880 := by decide
  have h3_lo_val : Collatz.Theory.EffectiveLinearFormsAndPade.log3Lo 10 14 12 ≥ 10986122837 := by decide
  have h3_hi_val : Collatz.Theory.EffectiveLinearFormsAndPade.log3Hi 10 14 12 ≤ 10986123004 := by decide
  have hlog2_lo : (6931471774 / 10000000000 : ℝ) ≤ Real.log 2 := by
    have h1 : (6931471774 : ℝ) ≤ (Collatz.Theory.EffectiveLinearFormsAndPade.log2Lo 10 14 12 : ℝ) := by
      exact_mod_cast h2_lo_val
    linarith [hlog23.1]
  have hlog2_hi : Real.log 2 ≤ (6931471880 / 10000000000 : ℝ) := by
    have h1 : (Collatz.Theory.EffectiveLinearFormsAndPade.log2Hi 10 14 12 : ℝ) ≤ 6931471880 := by
      exact_mod_cast h2_hi_val
    linarith [hlog23.2.1]
  have hlog3_lo : (10986122837 / 10000000000 : ℝ) ≤ Real.log 3 := by
    have h1 : (10986122837 : ℝ) ≤ (Collatz.Theory.EffectiveLinearFormsAndPade.log3Lo 10 14 12 : ℝ) := by
      exact_mod_cast h3_lo_val
    linarith [hlog23.2.2.1]
  have hlog3_hi : Real.log 3 ≤ (10986123004 / 10000000000 : ℝ) := by
    have h1 : (Collatz.Theory.EffectiveLinearFormsAndPade.log3Hi 10 14 12 : ℝ) ≤ 10986123004 := by
      exact_mod_cast h3_hi_val
    linarith [hlog23.2.2.2]
  have hlog2_pos : 0 < Real.log (2 : ℝ) := by linarith
  have hlog3_pos : 0 < Real.log (3 : ℝ) := by linarith
  -- Bracket `pCrit = log 2 / log 3` inside `(6309297/10^7, 6309298/10^7)`
  set p_lo : ℝ := 6309297 / 10000000
  set p_hi : ℝ := 6309298 / 10000000
  have hp_lo_lt : p_lo < pCrit := by
    unfold pCrit
    rw [lt_div_iff₀ hlog3_pos]
    dsimp only [p_lo]; nlinarith
  have hp_hi_gt : pCrit < p_hi := by
    unfold pCrit
    rw [div_lt_iff₀ hlog3_pos]
    dsimp only [p_hi]; nlinarith
  -- Monotonicity of `binaryEntropy` on `(1/2, 1)` reduces to evaluating at `p_lo` and `p_hi`
  have hmono_lo : binaryEntropy p_hi < binaryEntropy pCrit :=
    binaryEntropy_strictAntiOn_half_one (by dsimp only [p_lo] at hp_lo_lt; linarith) hp_hi_gt (by dsimp only [p_hi]; norm_num)
  have hmono_hi : binaryEntropy pCrit < binaryEntropy p_lo :=
    binaryEntropy_strictAntiOn_half_one (by dsimp only [p_lo]; norm_num) hp_lo_lt (by dsimp only [p_hi] at hp_hi_gt; linarith)
  -- Certified enclosures for the four small-argument logs via `logSeries_enclosure`
  have hs1 := Collatz.Theory.EffectiveLinearFormsAndPade.logSeries_enclosure (a := 1072109) (b := 20000000) (by decide) 12 10
  have hs2 := Collatz.Theory.EffectiveLinearFormsAndPade.logSeries_enclosure (a := 118594) (b := 7500000) (by decide) 10 10
  have hs3 := Collatz.Theory.EffectiveLinearFormsAndPade.logSeries_enclosure (a := 536053) (b := 10000000) (by decide) 12 10
  have hs4 := Collatz.Theory.EffectiveLinearFormsAndPade.logSeries_enclosure (a := 59298) (b := 3750000) (by decide) 10 10
  have hv1_hi : Collatz.Theory.EffectiveLinearFormsAndPade.logSeriesHi 1072109 20000000 12 10 ≤ 550957260 := by decide
  have hv2_hi : Collatz.Theory.EffectiveLinearFormsAndPade.logSeriesHi 118594 7500000 10 10 ≤ 159388870 := by decide
  have hv3_lo : Collatz.Theory.EffectiveLinearFormsAndPade.logSeriesLo 536053 10000000 12 10 ≥ 550955660 := by decide
  have hv4_lo : Collatz.Theory.EffectiveLinearFormsAndPade.logSeriesLo 59298 3750000 10 10 ≥ 159391550 := by decide
  -- Upper bound on `-log p_lo` and `-log (1 - p_lo)`
  have hnl_plo_hi : -Real.log p_lo ≤ (4605608490 / 10000000000 : ℝ) := by
    have hsplit : p_lo = (2 / 3 : ℝ) * (1 - ((1072109 : ℕ) : ℝ) / ((20000000 : ℕ) : ℝ)) := by
      dsimp only [p_lo]; norm_num
    have hl : -Real.log p_lo = Real.log 3 - Real.log 2 + (-Real.log (1 - ((1072109 : ℕ) : ℝ) / ((20000000 : ℕ) : ℝ))) := by
      rw [hsplit, Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
      ring
    have h1 : (Collatz.Theory.EffectiveLinearFormsAndPade.logSeriesHi 1072109 20000000 12 10 : ℝ) ≤ 550957260 := by
      exact_mod_cast hv1_hi
    have h2 : -Real.log (1 - ((1072109 : ℕ) : ℝ) / ((20000000 : ℕ) : ℝ)) ≤ 550957260 / 10000000000 := by
      linarith [hs1.2]
    linarith
  have hnl_qlo_hi : -Real.log (1 - p_lo) ≤ (9967681673 / 10000000000 : ℝ) := by
    have hsplit : 1 - p_lo = (3 / 8 : ℝ) * (1 - ((118594 : ℕ) : ℝ) / ((7500000 : ℕ) : ℝ)) := by
      dsimp only [p_lo]; norm_num
    have hl : -Real.log (1 - p_lo) = 3 * Real.log 2 - Real.log 3 +
        (-Real.log (1 - ((118594 : ℕ) : ℝ) / ((7500000 : ℕ) : ℝ))) := by
      rw [hsplit, Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
        show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast; ring
    have h1 : (Collatz.Theory.EffectiveLinearFormsAndPade.logSeriesHi 118594 7500000 10 10 : ℝ) ≤ 159388870 := by
      exact_mod_cast hv2_hi
    have h2 : -Real.log (1 - ((118594 : ℕ) : ℝ) / ((7500000 : ℕ) : ℝ)) ≤ 159388870 / 10000000000 := by
      linarith [hs2.2]
    linarith
  -- Lower bound on `-log p_hi` and `-log (1 - p_hi)`
  have hnl_phi_lo : (4605606617 / 10000000000 : ℝ) ≤ -Real.log p_hi := by
    have hsplit : p_hi = (2 / 3 : ℝ) * (1 - ((536053 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ)) := by
      dsimp only [p_hi]; norm_num
    have hl : -Real.log p_hi = Real.log 3 - Real.log 2 + (-Real.log (1 - ((536053 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ))) := by
      rw [hsplit, Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
      ring
    have h1 : (550955660 : ℝ) ≤ (Collatz.Theory.EffectiveLinearFormsAndPade.logSeriesLo 536053 10000000 12 10 : ℝ) := by
      exact_mod_cast hv3_lo
    have h2 : 550955660 / 10000000000 ≤ -Real.log (1 - ((536053 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ)) := by
      linarith [hs3.1]
    linarith
  have hnl_qhi_lo : (9967683868 / 10000000000 : ℝ) ≤ -Real.log (1 - p_hi) := by
    have hsplit : 1 - p_hi = (3 / 8 : ℝ) * (1 - ((59298 : ℕ) : ℝ) / ((3750000 : ℕ) : ℝ)) := by
      dsimp only [p_hi]; norm_num
    have hl : -Real.log (1 - p_hi) = 3 * Real.log 2 - Real.log 3 +
        (-Real.log (1 - ((59298 : ℕ) : ℝ) / ((3750000 : ℕ) : ℝ))) := by
      rw [hsplit, Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
        show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast; ring
    have h1 : (159391550 : ℝ) ≤ (Collatz.Theory.EffectiveLinearFormsAndPade.logSeriesLo 59298 3750000 10 10 : ℝ) := by
      exact_mod_cast hv4_lo
    have h2 : 159391550 / 10000000000 ≤ -Real.log (1 - ((59298 : ℕ) : ℝ) / ((3750000 : ℕ) : ℝ)) := by
      linarith [hs4.1]
    linarith
  -- Combine lower and upper bounds
  constructor
  · refine lt_trans ?_ hmono_lo
    unfold binaryEntropy
    rw [lt_div_iff₀ hlog2_pos]
    have hnum : (949955 / 1000000 : ℝ) * Real.log 2 < p_hi * (-Real.log p_hi) + (1 - p_hi) * (-Real.log (1 - p_hi)) := by
      dsimp only [p_hi]; nlinarith
    linarith
  · refine lt_trans hmono_hi ?_
    unfold binaryEntropy
    rw [div_lt_iff₀ hlog2_pos]
    have hnum : p_lo * (-Real.log p_lo) + (1 - p_lo) * (-Real.log (1 - p_lo)) < (949956 / 1000000 : ℝ) * Real.log 2 := by
      dsimp only [p_lo]; nlinarith
    linarith

/-! ### 2.3 Critical-Drift Binary Prefix Set `P_m`, Last-Exit Confinement, Annular Atomic Mass, & Exact `H_2(1 / log₂ 3)` Cover Bound -/

/-- Exact level-`m` binary critical-drift prefix set `P_m`: odd integers `x` whose first `m`
Syracuse valuation sums stay below the critical line `2^{S_j(x)} ≤ 3^j` (`S_j(x) ≤ ⌊j log₂ 3⌋`). -/
def inCritPrefix (m x : ℕ) : Prop :=
  x % 2 = 1 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ m → 2 ^ syrValSum x j ≤ 3 ^ j

/-- Exact binary length `B_m = ⌊m log₂ 3⌋`. -/
noncomputable def critBitLen (m : ℕ) : ℕ :=
  Nat.floor ((m : ℝ) * (Real.log 3 / Real.log 2))

theorem syrValSum_le_critBitLen_iff {x : ℕ} (j : ℕ) :
    syrValSum x j ≤ critBitLen j ↔ 2 ^ syrValSum x j ≤ 3 ^ j := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  unfold critBitLen
  rw [Nat.le_floor_iff (by positivity), mul_div_assoc', le_div_iff₀ hlog2]
  have h2pow : (syrValSum x j : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ syrValSum x j) :=
    (Real.log_pow 2 _).symm
  have h3pow : (j : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ j) :=
    (Real.log_pow 3 _).symm
  rw [h2pow, h3pow, Real.log_le_log_iff (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

/-- Last-exit set `E_T = {x odd | x ≤ T ∧ ∀ j ≥ 1, T < U^j x}`. -/
def lastExitSet (T x : ℕ) : Prop :=
  x % 2 = 1 ∧ x ≤ T ∧ ∀ j : ℕ, 1 ≤ j → T < syrOdd x j

/-- Multiplicative exit annulus `A_T = {x odd | (2T - 1)/3 < x ≤ T}`. -/
def exitAnnulus (T x : ℕ) : Prop :=
  x % 2 = 1 ∧ 2 * T < 3 * x + 1 ∧ x ≤ T

/-- **Pillar 2.3a — Last-Exit Confinement (`lastExit_mem_annulus_and_critPrefix`):**
For every `T ≥ 1`, every last exit `x ∈ E_T` lies in the annulus `A_T` AND satisfies the
critical-drift prefix condition `inCritPrefix m x` for every `m` with `m ^ 10 ≤ T` (in particular
for `m = Nat.floor ((T : ℝ) ^ (1 / 10 : ℝ))`). -/
theorem lastExit_mem_annulus_and_critPrefix {T x : ℕ} (hT : 1 ≤ T) (hx : lastExitSet T x) :
    exitAnnulus T x ∧ ∀ m : ℕ, m ^ 10 ≤ T → inCritPrefix m x := by
  rcases hx with ⟨hxo, hxle, hgt⟩
  have h1gt : T < syr x := by simpa [syrOdd_succ_38a, syrOdd_zero_38a] using hgt 1 le_rfl
  have hsp1 := (syr_spec_38a x).1
  have hv1 : 1 ≤ syrVal x := syrVal_pos_38a hxo
  have h2ge : 2 ≤ 2 ^ syrVal x :=
    le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hv1)
  have h3x_gt : 2 * T < 3 * x + 1 := by nlinarith
  have hann : exitAnnulus T x := ⟨hxo, h3x_gt, hxle⟩
  refine ⟨hann, fun m hm => ⟨hxo, fun j hj1 hjm => ?_⟩⟩
  by_cases hj_one : j = 1
  · subst hj_one
    have hs1 : syrValSum x 1 = syrVal x := by
      simpa [syrValSum_zero_38a, syrOdd_zero_38a] using syrValSum_succ_38a x 0
    rw [hs1, pow_one]
    by_contra hbig
    have hv2 : 2 ≤ syrVal x := by
      have : 4 ≤ 2 ^ syrVal x := by
        have hlt : 3 < 2 ^ syrVal x := Nat.lt_of_not_ge hbig
        omega
      by_contra hlt2
      have hv_eq : syrVal x = 1 := by omega
      rw [hv_eq] at this; norm_num at this
    have h4le : 4 ≤ 2 ^ syrVal x :=
      le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hv2)
    nlinarith
  · have hj2 : 2 ≤ j := by omega
    by_contra hbig
    have hgt_pow : (3 : ℝ) ^ j < (2 : ℝ) ^ syrValSum x j := by
      exact_mod_cast Nat.lt_of_not_ge hbig
    -- Upper bound `S_j log 2 - j log 3 < j / (2 T)` via telescoping product
    have hprod := syr_orbit_telescoping_prod_38a hxo j
    have h3x_ge : (2 : ℝ) * (T : ℝ) ≤ 3 * (x : ℝ) := by
      have : 2 * T ≤ 3 * x := by omega
      exact_mod_cast this
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    have hxj_gt : (x : ℝ) < (syrOdd x j : ℝ) := by
      have : x < syrOdd x j := lt_of_le_of_lt hxle (hgt j hj1)
      exact_mod_cast this
    have hratio_lt : (x : ℝ) / (syrOdd x j : ℝ) < 1 := (div_lt_one (by linarith)).mpr hxj_gt
    have hterm_le : ∀ i ∈ Finset.range j,
        1 + 1 / (3 * (syrOdd x i : ℝ)) ≤ Real.exp (1 / (2 * (T : ℝ))) := by
      intro i _
      have hi_ge : (x : ℝ) ≤ (syrOdd x i : ℝ) := by
        cases i with
        | zero => simp [syrOdd_zero_38a]
        | succ k =>
          have : x < syrOdd x (k + 1) := lt_of_le_of_lt hxle (hgt (k + 1) (by omega))
          exact_mod_cast this.le
      have hinv : 1 / (3 * (syrOdd x i : ℝ)) ≤ 1 / (2 * (T : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      calc 1 + 1 / (3 * (syrOdd x i : ℝ))
          ≤ 1 + 1 / (2 * (T : ℝ)) := by linarith
        _ ≤ Real.exp (1 / (2 * (T : ℝ))) := by linarith [Real.add_one_le_exp (1 / (2 * (T : ℝ)))]
    have hprod_le : (∏ i ∈ Finset.range j, (1 + 1 / (3 * (syrOdd x i : ℝ)))) ≤
        Real.exp ((j : ℝ) / (2 * (T : ℝ))) := by
      calc ∏ i ∈ Finset.range j, (1 + 1 / (3 * (syrOdd x i : ℝ)))
          ≤ ∏ _i ∈ Finset.range j, Real.exp (1 / (2 * (T : ℝ))) := by
            gcongr with i hi
            exact hterm_le i hi
        _ = Real.exp (∑ _i ∈ Finset.range j, (1 / (2 * (T : ℝ)))) := (Real.exp_sum _ _).symm
        _ = Real.exp ((j : ℝ) / (2 * (T : ℝ))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; congr 1; ring
    have hquot_lt : (2 : ℝ) ^ syrValSum x j / (3 : ℝ) ^ j < Real.exp ((j : ℝ) / (2 * (T : ℝ))) := by
      rw [hprod]
      have h1 : ((x : ℝ) / (syrOdd x j : ℝ)) * (∏ i ∈ Finset.range j, (1 + 1 / (3 * (syrOdd x i : ℝ)))) <
          1 * (∏ i ∈ Finset.range j, (1 + 1 / (3 * (syrOdd x i : ℝ)))) :=
        mul_lt_mul_of_pos_right hratio_lt (Finset.prod_pos fun _ _ => by positivity)
      linarith
    have hlog_lt : (syrValSum x j : ℝ) * Real.log 2 - (j : ℝ) * Real.log 3 < (j : ℝ) / (2 * (T : ℝ)) := by
      have h1 := Real.log_lt_log (by positivity) hquot_lt
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp] at h1
      exact h1
    -- Lower bound `1 / j^9 ≤ S_j log 2 - j log 3` from effective two-logarithm theorem
    have h2log := Collatz.Theory.EffectiveLinearFormsAndPade.two_log_power_bound_nine_of_two_le
      (syrValSum x j) j hj2
    have hdiff_pos : 0 < (syrValSum x j : ℝ) * Real.log 2 - (j : ℝ) * Real.log 3 := by
      have h1 := Real.log_lt_log (by positivity) hgt_pow
      rw [Real.log_pow, Real.log_pow] at h1
      linarith
    rw [abs_of_pos hdiff_pos] at h2log
    have hj10_le : (j : ℝ) ^ 10 ≤ (T : ℝ) := by
      have hnat : j ^ 10 ≤ T := le_trans (Nat.pow_le_pow_left hjm 10) hm
      exact_mod_cast hnat
    have hj9_pos : (0 : ℝ) < (j : ℝ) ^ 9 := by positivity
    have hlt_inv : 1 / (j : ℝ) ^ 9 < (j : ℝ) / (2 * (T : ℝ)) := lt_of_le_of_lt h2log hlog_lt
    rw [div_lt_div_iff₀ hj9_pos (by positivity)] at hlt_inv
    have hj10_eq : (j : ℝ) * (j : ℝ) ^ 9 = (j : ℝ) ^ 10 := by ring
    linarith

/-- **Pillar 2.3b — Annular Critical-Prefix Mass Lower Bound (`divergent_annular_critPrefix_mass_lower_bound`):**
For every finite set `S` of distinct divergent components, the finite-horizon annular mass
supported on `A_T ∩ P_{⌊T^{1/10}⌋}` (with NO infinite-future condition in the sum) is
eventually at least `∑_{B ∈ S} F_B - ε`. -/
theorem divergent_annular_critPrefix_mass_lower_bound (S : Finset DivComp) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
      (∑ B ∈ S, divFlux B) - ε ≤
        ∑ x ∈ (Finset.Icc 1 T).filter (fun x =>
          exitAnnulus T x ∧ inCritPrefix (Nat.floor ((T : ℝ) ^ (1 / 10 : ℝ))) x),
          syrLimit x / (x : ℝ) := by
  intro ε hε
  let rOf : DivComp → ℕ := fun B => (Quotient.out B).1
  have hr_odd : ∀ B : DivComp, rOf B % 2 = 1 := fun B => (Quotient.out B).2.1
  have hr_div : ∀ B : DivComp, IsDivergentOrbit (rOf B) := fun B => (Quotient.out B).2.2
  have hr_in : ∀ B : DivComp, inDivComp B (rOf B) := fun B => ⟨(Quotient.out B).2, Quotient.out_eq B⟩
  set η : ℝ := ε / ((S.card : ℝ) + 1)
  have hη_pos : 0 < η := by positivity
  -- For each `B ∈ S`, pick `K_B` so `h(U^t r_B) / U^t r_B ≥ F_B - η` for all `t ≥ K_B`
  have hK_ex : ∀ B : DivComp, ∃ K : ℕ, ∀ t ≥ K,
      divFlux B - η ≤ syrLimit (syrOdd (rOf B) t) / (syrOdd (rOf B) t : ℝ) := by
    intro B
    have hsp := divergent_ray_linear_spike B (hr_in B)
    obtain ⟨K, hK⟩ := (tendsto_order.mp hsp).1 (divFlux B - η) (by linarith) |>.exists_forall_of_atTop
    exact ⟨K, fun t ht => (hK t ht).le⟩
  choose KOf hKOf using hK_ex
  set T₀ : ℕ := 1 + ∑ B ∈ S, ∑ t ∈ Finset.range (KOf B + 1), syrOdd (rOf B) t
  have hT₀_ge : ∀ B ∈ S, ∀ t ≤ KOf B, syrOdd (rOf B) t < T₀ := fun B hB t ht => by
    have h1 := Finset.single_le_sum (f := fun t' => syrOdd (rOf B) t') (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : t < KOf B + 1))
    have h2 := Finset.single_le_sum (f := fun B' => ∑ t' ∈ Finset.range (KOf B' + 1), syrOdd (rOf B') t')
      (fun _ _ => Nat.zero_le _) hB
    dsimp only [T₀]; omega
  filter_upwards [eventually_ge_atTop T₀] with T hT
  have hT1 : 1 ≤ T := by dsimp only [T₀] at hT; omega
  -- For each `B ∈ S`, find the last exit time `t_B` from `[1, T]` along `syrOdd (rOf B)`
  have ht_ex : ∀ B : DivComp, B ∈ S →
      ∃ t : ℕ, KOf B ≤ t ∧ syrOdd (rOf B) t ≤ T ∧ ∀ j : ℕ, 1 ≤ j → T < syrOdd (rOf B) (t + j) := by
    intro B hB
    obtain ⟨M, hM⟩ := (divergent_syrIter_tendsto_atTop.2.1 (rOf B) (hr_odd B) (hr_div B)).1 T
    let A := (Finset.range (M + 1)).filter (fun t => syrOdd (rOf B) t ≤ T)
    have h0_le : syrOdd (rOf B) (KOf B) ≤ T := le_trans (hT₀_ge B hB (KOf B) le_rfl).le hT
    have hKB_lt : KOf B < M := by
      by_contra hge; push Not at hge
      have := hM (KOf B) hge; omega
    have hA_ne : A.Nonempty := ⟨KOf B, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0_le⟩⟩
    set t := A.max' hA_ne
    have ht_mem := Finset.mem_filter.mp (Finset.max'_mem A hA_ne)
    have ht_geK : KOf B ≤ t := Finset.le_max' A (KOf B)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0_le⟩)
    refine ⟨t, ht_geK, ht_mem.2, fun j hj => ?_⟩
    by_cases hltM : t + j < M + 1
    · by_contra hle; push Not at hle
      have hmem : t + j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltM, hle⟩
      have := Finset.le_max' A (t + j) hmem; omega
    · exact hM (t + j) (by omega)
  let tOf : DivComp → ℕ := fun B => if h : B ∈ S then (ht_ex B h).choose else 0
  let xOf : DivComp → ℕ := fun B => syrOdd (rOf B) (tOf B)
  -- Check `m = ⌊T^{1/10}⌋` satisfies `m^10 ≤ T`
  set m := Nat.floor ((T : ℝ) ^ (1 / 10 : ℝ))
  have hm10 : m ^ 10 ≤ T := by
    have h1 : (m : ℝ) ≤ (T : ℝ) ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
    have h2 : ((m : ℝ)) ^ (10 : ℕ) ≤ ((T : ℝ) ^ (1 / 10 : ℝ)) ^ (10 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg m) h1 10
    have h3 : ((T : ℝ) ^ (1 / 10 : ℝ)) ^ (10 : ℕ) = (T : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg T)]
      norm_num
    rw [h3] at h2
    exact_mod_cast h2
  set F := (Finset.Icc 1 T).filter (fun x => exitAnnulus T x ∧ inCritPrefix m x)
  have hx_mem : ∀ B ∈ S, xOf B ∈ F := by
    intro B hB
    have hspec : KOf B ≤ tOf B ∧ syrOdd (rOf B) (tOf B) ≤ T ∧
        ∀ j : ℕ, 1 ≤ j → T < syrOdd (rOf B) (tOf B + j) := by
      dsimp only [tOf]; simp only [hB, ↓reduceDIte]; exact (ht_ex B hB).choose_spec
    have hle : lastExitSet T (xOf B) := by
      refine ⟨syrOdd_odd_38a (hr_odd B) _, hspec.2.1, fun j hj => ?_⟩
      dsimp only [xOf]
      rw [← syrOdd_add_38a]
      exact hspec.2.2 j hj
    have hconf := lastExit_mem_annulus_and_critPrefix hT1 hle
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨syrOdd_pos_38a (hr_odd B) _, hspec.2.1⟩,
      hconf.1, hconf.2 m hm10⟩
  have hx_inj : Set.InjOn xOf (S : Set DivComp) := by
    intro B₁ _ B₂ _ heq
    have hq : (Quotient.mk divCompSetoid (Quotient.out B₁) : DivComp) =
        Quotient.mk divCompSetoid (Quotient.out B₂) :=
      Quotient.sound ⟨tOf B₁, tOf B₂, heq⟩
    rwa [Quotient.out_eq B₁, Quotient.out_eq B₂] at hq
  have hsub : S.image xOf ⊆ F := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨B, hB, rfl⟩; exact hx_mem B hB
  have hnn : ∀ x ∈ F, 0 ≤ syrLimit x / (x : ℝ) := fun x hx => by
    have hodd : x % 2 = 1 := (Finset.mem_filter.mp hx).2.1.1
    exact div_nonneg (syracuse_density_pointwise_limit_exists.1 x hodd).2 (Nat.cast_nonneg x)
  have hsum_ge : ∑ B ∈ S, (divFlux B - η) ≤ ∑ x ∈ F, syrLimit x / (x : ℝ) := by
    calc ∑ B ∈ S, (divFlux B - η)
        ≤ ∑ B ∈ S, syrLimit (xOf B) / (xOf B : ℝ) := by
          refine Finset.sum_le_sum fun B hB => ?_
          have hgeK : KOf B ≤ tOf B := by
            dsimp only [tOf]; simp only [hB, ↓reduceDIte]; exact (ht_ex B hB).choose_spec.1
          exact hKOf B (tOf B) hgeK
      _ = ∑ x ∈ S.image xOf, syrLimit x / (x : ℝ) :=
          (Finset.sum_image (f := fun x => syrLimit x / (x : ℝ)) hx_inj).symm
      _ ≤ ∑ x ∈ F, syrLimit x / (x : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ => hnn x hx
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_ge
  have hSη : (S.card : ℝ) * η ≤ ε := by
    dsimp only [η]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Binary parity-vector encoding of `x` over `S` shortcut Collatz steps. -/
def shortcutParityBits (S x : ℕ) : Fin S → Bool :=
  fun k => decide (shortcutIter k.1 x % 2 = 1)

private theorem shortcut_mod_two_pow_38a (k : ℕ) :
    ∀ x y : ℕ, x % 2 ^ (k + 1) = y % 2 ^ (k + 1) →
      shortcut x % 2 ^ k = shortcut y % 2 ^ k := by
  intro x y hmod
  have hpar : x % 2 = y % 2 := by
    have hd : 2 ∣ 2 ^ (k + 1) := by rw [pow_succ']; exact dvd_mul_right 2 _
    have h1 := congrArg (· % 2) hmod
    simpa [Nat.mod_mod_of_dvd _ hd] using h1
  have hdiv_mod : ∀ n : ℕ, (n / 2) % 2 ^ k = (n % (2 * 2 ^ k)) / 2 := fun n =>
    (Nat.mod_mul_right_div_self n 2 (2 ^ k)).symm
  unfold shortcut
  by_cases hx : x % 2 = 0
  · have hy : y % 2 = 0 := by omega
    simp only [hx, hy, ↓reduceIte]
    have hx2 : x % (2 * 2 ^ k) = y % (2 * 2 ^ k) := by simpa [pow_succ'] using hmod
    rw [hdiv_mod x, hdiv_mod y, hx2]
  · have hy : y % 2 ≠ 0 := by omega
    simp only [hx, hy, ↓reduceIte]
    have h3 : (3 * x + 1) % (2 * 2 ^ k) = (3 * y + 1) % (2 * 2 ^ k) := by
      have hx2 : x % (2 * 2 ^ k) = y % (2 * 2 ^ k) := by simpa [pow_succ'] using hmod
      rw [Nat.add_mod, Nat.mul_mod, hx2, ← Nat.mul_mod, ← Nat.add_mod]
    rw [hdiv_mod (3 * x + 1), hdiv_mod (3 * y + 1), h3]

private theorem shortcutIter_mod_two_pow_38a (k : ℕ) :
    ∀ (d x y : ℕ), x % 2 ^ (k + d) = y % 2 ^ (k + d) →
      shortcutIter k x % 2 ^ d = shortcutIter k y % 2 ^ d := by
  induction k with
  | zero => intro d x y h; simpa [shortcutIter] using h
  | succ k ih =>
    intro d x y h
    change shortcutIter k (shortcut x) % 2 ^ d = shortcutIter k (shortcut y) % 2 ^ d
    refine ih d (shortcut x) (shortcut y) ?_
    refine shortcut_mod_two_pow_38a (k + d) x y ?_
    simpa [Nat.succ_add] using h

private theorem shortcutParityBits_mod_eq_38a (S x y : ℕ) (h : x % 2 ^ S = y % 2 ^ S) :
    shortcutParityBits S x = shortcutParityBits S y := by
  funext k
  unfold shortcutParityBits
  have hk : k.1 < S := k.2
  have hdvd : 2 ^ (k.1 + 1) ∣ 2 ^ S := Nat.pow_dvd_pow 2 (by omega)
  have hmod : x % 2 ^ (k.1 + 1) = y % 2 ^ (k.1 + 1) := by
    have := congrArg (· % 2 ^ (k.1 + 1)) h
    simpa [Nat.mod_mod_of_dvd _ hdvd] using this
  have hstep := shortcutIter_mod_two_pow_38a k.1 1 x y hmod
  simp only [pow_one] at hstep
  simp [hstep]

/-- Terras's bijection: `x mod 2^S ↦ shortcutParityBits S x` is injective on `ZMod (2 ^ S)`. -/
theorem shortcutParityBits_injective_zmod (S : ℕ) :
    Function.Injective (fun z : ZMod (2 ^ S) => shortcutParityBits S z.val) := by
  induction S with
  | zero =>
    intro a b _
    have : Subsingleton (ZMod (2 ^ 0)) := by change Subsingleton (ZMod 1); infer_instance
    exact Subsingleton.elim a b
  | succ S ih =>
    intro a b hab
    have hbit0 : a.val % 2 = b.val % 2 := by
      have h0 := congrFun hab ⟨0, Nat.succ_pos S⟩
      simp only [shortcutParityBits, shortcutIter] at h0
      have hiff : a.val % 2 = 1 ↔ b.val % 2 = 1 := decide_eq_decide.mp h0
      omega
    have htail : shortcutParityBits S (shortcut a.val) = shortcutParityBits S (shortcut b.val) := by
      funext k
      have hk := congrFun hab ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
      exact hk
    have htail_zmod : (shortcut a.val : ZMod (2 ^ S)) = (shortcut b.val : ZMod (2 ^ S)) := by
      apply ih
      dsimp only
      have ha_mod : ((shortcut a.val : ZMod (2 ^ S)).val) % 2 ^ S = shortcut a.val % 2 ^ S := by
        rw [ZMod.val_natCast, Nat.mod_mod]
      have hb_mod : ((shortcut b.val : ZMod (2 ^ S)).val) % 2 ^ S = shortcut b.val % 2 ^ S := by
        rw [ZMod.val_natCast, Nat.mod_mod]
      rw [shortcutParityBits_mod_eq_38a S _ _ ha_mod, shortcutParityBits_mod_eq_38a S _ _ hb_mod]
      exact htail
    have hsc_mod : shortcut a.val % 2 ^ S = shortcut b.val % 2 ^ S := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).mp htail_zmod
      exact this
    have hab_mod : a.val % 2 ^ (S + 1) = b.val % 2 ^ (S + 1) := by
      have ha_lt : a.val < 2 ^ (S + 1) := a.val_lt
      have hb_lt : b.val < 2 ^ (S + 1) := b.val_lt
      have h2pow : 2 ^ (S + 1) = 2 * 2 ^ S := pow_succ' 2 S
      unfold shortcut at hsc_mod
      by_cases ha0 : a.val % 2 = 0
      · have hb0 : b.val % 2 = 0 := by omega
        simp only [ha0, hb0, ↓reduceIte] at hsc_mod
        have ha_div_lt : a.val / 2 < 2 ^ S := by omega
        have hb_div_lt : b.val / 2 < 2 ^ S := by omega
        rw [Nat.mod_eq_of_lt ha_div_lt, Nat.mod_eq_of_lt hb_div_lt] at hsc_mod
        rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt]; omega
      · have hb0 : b.val % 2 ≠ 0 := by omega
        simp only [ha0, hb0, ↓reduceIte] at hsc_mod
        have h3eq : (3 * a.val + 1) / 2 ≡ (3 * b.val + 1) / 2 [MOD 2 ^ S] := hsc_mod
        have h2mul : 2 * ((3 * a.val + 1) / 2) ≡ 2 * ((3 * b.val + 1) / 2) [MOD 2 * 2 ^ S] :=
          Nat.ModEq.mul_left' 2 h3eq
        have h3a : 2 * ((3 * a.val + 1) / 2) = 3 * a.val + 1 := by omega
        have h3b : 2 * ((3 * b.val + 1) / 2) = 3 * b.val + 1 := by omega
        rw [h3a, h3b, ← pow_succ'] at h2mul
        have h3mod : 3 * a.val ≡ 3 * b.val [MOD 2 ^ (S + 1)] := Nat.ModEq.add_right_cancel' 1 h2mul
        have hcop : Nat.Coprime (2 ^ (S + 1)) 3 := (show Nat.Coprime 2 3 by decide).pow_left (S + 1)
        exact Nat.ModEq.cancel_left_of_coprime hcop h3mod
    rw [Nat.mod_eq_of_lt a.val_lt, Nat.mod_eq_of_lt b.val_lt] at hab_mod
    exact ZMod.val_injective (2 ^ (S + 1)) hab_mod

/-- The exact finite set of binary cylinders mod `2^{B_m}` hit by `inCritPrefix m`. -/
noncomputable def critPrefixCylinders (m : ℕ) : Finset (ZMod (2 ^ critBitLen m)) :=
  Finset.univ.filter (fun z =>
    m ≤ (Finset.univ.filter (fun k : Fin (critBitLen m) =>
      shortcutParityBits (critBitLen m) z.val k = true)).card)

/-- **Pillar 2.3c — Exact Binary Cover Count & Chernoff Entropy Bound (`critPrefix_binary_cover_count_le`):**
1. Every `x ∈ P_m` maps into `critPrefixCylinders m` modulo `2^{B_m}`.
2. `(critPrefixCylinders m).card ≤ ∑_{j = m}^{B_m} Nat.choose B_m j ≤ 2^{H_2(1 / log₂ 3) * B_m}`
   for EVERY `m ≥ 1` (with ZERO `ε` slack and ZERO Stirling approximation!). -/
theorem critPrefix_binary_cover_count_le (m : ℕ) (hm : 1 ≤ m) :
    (∀ x : ℕ, inCritPrefix m x → (x : ZMod (2 ^ critBitLen m)) ∈ critPrefixCylinders m) ∧
    ((critPrefixCylinders m).card : ℝ) ≤ (2 : ℝ) ^ (binaryEntropy pCrit * (critBitLen m : ℝ)) := by
  set B := critBitLen m
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_lt3 : Real.log (2 : ℝ) < Real.log (3 : ℝ) := Real.log_lt_log (by norm_num) (by norm_num)
  have hp_pos : 0 < pCrit := div_pos hlog2 hlog3
  have hp_lt1 : pCrit < 1 := (div_lt_one hlog3).mpr hlog2_lt3
  have hp_gt_half : 1 / 2 < pCrit := by
    unfold pCrit
    rw [div_lt_div_iff₀ (by norm_num) hlog3]
    have h1 : Real.log (3 : ℝ) < Real.log (4 : ℝ) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h1
    push_cast at h1; linarith
  -- Part 1: Every `x ∈ P_m` has at least `m` odd steps in `shortcutIter 0..B-1`
  have hmem : ∀ x : ℕ, inCritPrefix m x → (x : ZMod (2 ^ B)) ∈ critPrefixCylinders m := by
    intro x hx
    have hSm_le : syrValSum x m ≤ B := (syrValSum_le_critBitLen_iff m).mpr (hx.2 m hm le_rfl)
    have hmod : ((x : ZMod (2 ^ B)).val) % 2 ^ B = x % 2 ^ B := by
      rw [ZMod.val_natCast, Nat.mod_mod]
    have hbits_eq : shortcutParityBits B (x : ZMod (2 ^ B)).val = shortcutParityBits B x :=
      shortcutParityBits_mod_eq_38a B _ _ hmod
    unfold critPrefixCylinders
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hbits_eq]
    -- `i ∈ range m ↦ ⟨syrValSum x i, ...⟩` injects into `{k : Fin B | parityBit k = true}`
    have hsm : StrictMono (syrValSum x) := strictMono_nat_of_lt_succ fun k => by
      rw [syrValSum_succ_38a]
      have := syrVal_pos_38a (syrOdd_odd_38a hx.1 k); omega
    let g : Fin m → Fin B := fun i =>
      ⟨syrValSum x i.1, lt_of_lt_of_le (hsm i.2) hSm_le⟩
    have hg_inj : Function.Injective g := fun a b h =>
      Fin.ext (hsm.injective (congrArg Fin.val h))
    have hg_sub : (Finset.univ : Finset (Fin m)).image g ⊆
        Finset.univ.filter (fun k : Fin B => shortcutParityBits B x k = true) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold shortcutParityBits
      dsimp only [g]
      rw [shortcutIter_syrValSum_eq_38a hx.1 i.1, decide_eq_true_iff]
      exact syrOdd_odd_38a hx.1 i.1
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ = ((Finset.univ : Finset (Fin m)).image g).card := (Finset.card_image_of_injective _ hg_inj).symm
      _ ≤ (Finset.univ.filter (fun k : Fin B => shortcutParityBits B x k = true)).card :=
          Finset.card_le_card hg_sub
  -- Part 2: Cardinality bound `≤ ∑_{j = m}^B C(B, j) ≤ 2^{H_2(pCrit) * B}`
  have hcard_le : (critPrefixCylinders m).card ≤ ∑ j ∈ Finset.Icc m B, Nat.choose B j := by
    let Φ : ZMod (2 ^ B) → Fin B → Bool := fun z => shortcutParityBits B z.val
    have hΦ_inj : Function.Injective Φ := shortcutParityBits_injective_zmod B
    set W : Finset (Fin B → Bool) :=
      Finset.univ.filter (fun v => m ≤ (Finset.univ.filter (fun k : Fin B => v k = true)).card)
    have hmap : (critPrefixCylinders m).image Φ ⊆ W := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨z, hz, rfl⟩
      unfold critPrefixCylinders at hz
      rw [Finset.mem_filter] at hz
      dsimp only [W]
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hz.2⟩
    have hcard_W : W.card = ∑ j ∈ Finset.Icc m B, Nat.choose B j := by
      -- Map each `v : Fin B → Bool` bijectively to `S = {k | v k = true} : Finset (Fin B)`
      let toSet : (Fin B → Bool) ≃ Finset (Fin B) :=
        { toFun := fun v => Finset.univ.filter (fun k => v k = true)
          invFun := fun s k => decide (k ∈ s)
          left_inv := fun v => by funext k; simp
          right_inv := fun s => by ext k; simp }
      have hW_eq : W.card = (Finset.univ.filter (fun s : Finset (Fin B) => m ≤ s.card)).card := by
        rw [← Finset.card_image_of_injective W toSet.injective]
        congr 1; ext s
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, W]
        constructor
        · rintro ⟨v, hv, rfl⟩; exact hv
        · intro hs; exact ⟨toSet.symm s, by simpa [toSet] using hs, toSet.apply_symm_apply s⟩
      rw [hW_eq]
      -- Fiberwise by `s.card ∈ Finset.Icc m B`
      rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.Icc m B)
        (fun s hs => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hs).2, by
          have := Finset.card_le_univ s; simpa using this⟩)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : m ≤ j := (Finset.mem_Icc.mp hj).1
      have hfilt : (Finset.univ.filter (fun s : Finset (Fin B) => m ≤ s.card)).filter (fun s => s.card = j) =
          Finset.powersetCard j (Finset.univ : Finset (Fin B)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
          Finset.subset_univ]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · intro h; exact ⟨h ▸ hjm, h⟩
      rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    calc (critPrefixCylinders m).card
        = ((critPrefixCylinders m).image Φ).card := (Finset.card_image_of_injective _ hΦ_inj).symm
      _ ≤ W.card := Finset.card_le_card hmap
      _ = ∑ j ∈ Finset.Icc m B, Nat.choose B j := hcard_W
  -- Exact Chernoff inequality: `∑_{j = m}^B C(B, j) ≤ 2^{H_2(pCrit) * B}`
  have hB_le : pCrit * (B : ℝ) ≤ (m : ℝ) := by
    have h1 : (B : ℝ) ≤ (m : ℝ) * (Real.log 3 / Real.log 2) :=
      Nat.floor_le (by positivity)
    have h2 : pCrit * (B : ℝ) ≤ pCrit * ((m : ℝ) * (Real.log 3 / Real.log 2)) :=
      mul_le_mul_of_nonneg_left h1 hp_pos.le
    have h3 : pCrit * ((m : ℝ) * (Real.log 3 / Real.log 2)) = (m : ℝ) := by
      unfold pCrit; field_simp [hlog2.ne', hlog3.ne']
    linarith
  have hq_pos : 0 < 1 - pCrit := by linarith
  have hratio_gt1 : 1 ≤ pCrit / (1 - pCrit) := by
    rw [one_le_div hq_pos]; linarith
  have hbase_eq : (2 : ℝ) ^ (-(binaryEntropy pCrit * (B : ℝ))) =
      (pCrit / (1 - pCrit)) ^ (pCrit * (B : ℝ)) * (1 - pCrit) ^ B := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos (div_pos hp_pos hq_pos),
      ← Real.rpow_natCast (1 - pCrit) B, Real.rpow_def_of_pos hq_pos, ← Real.exp_add]
    congr 1
    unfold binaryEntropy
    rw [Real.log_div hp_pos.ne' hq_pos.ne']
    field_simp [hlog2.ne']
    ring
  have hterm_ge : ∀ j ∈ Finset.Icc m B,
      (2 : ℝ) ^ (-(binaryEntropy pCrit * (B : ℝ))) ≤ pCrit ^ j * (1 - pCrit) ^ (B - j) := by
    intro j hj
    have hjm : m ≤ j := (Finset.mem_Icc.mp hj).1
    have hjB : j ≤ B := (Finset.mem_Icc.mp hj).2
    have hjp : pCrit * (B : ℝ) ≤ (j : ℝ) := hB_le.trans (by exact_mod_cast hjm)
    rw [hbase_eq]
    have hpow_le : (pCrit / (1 - pCrit)) ^ (pCrit * (B : ℝ)) ≤ (pCrit / (1 - pCrit)) ^ (j : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hratio_gt1 hjp
    rw [Real.rpow_natCast] at hpow_le
    have hmul : (pCrit / (1 - pCrit)) ^ j * (1 - pCrit) ^ B = pCrit ^ j * (1 - pCrit) ^ (B - j) := by
      rw [div_pow]
      have hsplit : (1 - pCrit) ^ B = (1 - pCrit) ^ j * (1 - pCrit) ^ (B - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjB]
      rw [hsplit]
      field_simp [show (1 - pCrit) ^ j ≠ 0 by positivity]
    calc (pCrit / (1 - pCrit)) ^ (pCrit * (B : ℝ)) * (1 - pCrit) ^ B
        ≤ (pCrit / (1 - pCrit)) ^ j * (1 - pCrit) ^ B :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = pCrit ^ j * (1 - pCrit) ^ (B - j) := hmul
  have hbinom_one : ∑ j ∈ Finset.range (B + 1), (Nat.choose B j : ℝ) * pCrit ^ j * (1 - pCrit) ^ (B - j) = 1 := by
    have h := add_pow pCrit (1 - pCrit) B
    rw [add_sub_cancel, one_pow] at h
    calc ∑ j ∈ Finset.range (B + 1), (Nat.choose B j : ℝ) * pCrit ^ j * (1 - pCrit) ^ (B - j)
        = ∑ j ∈ Finset.range (B + 1), pCrit ^ j * (1 - pCrit) ^ (B - j) * (Nat.choose B j : ℝ) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = 1 := h.symm
  have hchernoff : (2 : ℝ) ^ (-(binaryEntropy pCrit * (B : ℝ))) *
      (∑ j ∈ Finset.Icc m B, (Nat.choose B j : ℝ)) ≤ 1 := by
    calc (2 : ℝ) ^ (-(binaryEntropy pCrit * (B : ℝ))) * (∑ j ∈ Finset.Icc m B, (Nat.choose B j : ℝ))
        = ∑ j ∈ Finset.Icc m B, (Nat.choose B j : ℝ) * (2 : ℝ) ^ (-(binaryEntropy pCrit * (B : ℝ))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ j ∈ Finset.Icc m B, (Nat.choose B j : ℝ) * (pCrit ^ j * (1 - pCrit) ^ (B - j)) :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hterm_ge j hj) (Nat.cast_nonneg _)
      _ = ∑ j ∈ Finset.Icc m B, (Nat.choose B j : ℝ) * pCrit ^ j * (1 - pCrit) ^ (B - j) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ j ∈ Finset.range (B + 1), (Nat.choose B j : ℝ) * pCrit ^ j * (1 - pCrit) ^ (B - j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2))
            (fun _ _ _ => by positivity)
      _ = 1 := hbinom_one
  refine ⟨hmem, ?_⟩
  have hcard_real : ((critPrefixCylinders m).card : ℝ) ≤ ∑ j ∈ Finset.Icc m B, (Nat.choose B j : ℝ) := by
    exact_mod_cast hcard_le
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (binaryEntropy pCrit * (B : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hinv : (2 : ℝ) ^ (-(binaryEntropy pCrit * (B : ℝ))) = ((2 : ℝ) ^ (binaryEntropy pCrit * (B : ℝ)))⁻¹ :=
    Real.rpow_neg (by norm_num) _
  rw [hinv] at hchernoff
  have hle_sum : ∑ j ∈ Finset.Icc m B, (Nat.choose B j : ℝ) ≤ (2 : ℝ) ^ (binaryEntropy pCrit * (B : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hchernoff hpos2.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos2.ne', one_mul, mul_one] at hmul
    exact hmul
  exact hcard_real.trans hle_sum

/-- **Pillar 2.4 — Master Binary Prefix-Set Hausdorff Dimension & Divergent Atomic Mass Package
(`divergent_prefix_set_hausdorff_dim_bound`):**
Unites:
1. Exact binary entropy bracket `949955 / 1000000 < H_2(1 / log₂ 3) < 949956 / 1000000` (`< 95 / 100`),
2. Exact binary-cylinder cover bound `#(P_m mod 2^{B_m}) ≤ 2^{H_2(1 / log₂ 3) * B_m}` for all `m ≥ 1`,
3. Vanishing `s`-dimensional Hausdorff/box cover sum `#(P_m mod 2^{B_m}) * (2^{-B_m})^s → 0` for
   EVERY `s > H_2(1 / log₂ 3)` (hence Hausdorff/box dimension `≤ H_2(1 / log₂ 3) < 0.95`),
4. Divergent annular atomic mass lower bound: every finite set `S` of divergent components forces
   mass `≥ ∑_{B ∈ S} F_B - ε` on `A_T ∩ P_{⌊T^{1/10}⌋}` eventually! -/
theorem divergent_prefix_set_hausdorff_dim_bound :
    ((949955 / 1000000 : ℝ) < binaryEntropy pCrit ∧ binaryEntropy pCrit < (949956 / 1000000 : ℝ)) ∧
    (∀ m : ℕ, 1 ≤ m →
      ((critPrefixCylinders m).card : ℝ) ≤ (2 : ℝ) ^ (binaryEntropy pCrit * (critBitLen m : ℝ))) ∧
    (∀ s : ℝ, binaryEntropy pCrit < s →
      Tendsto (fun m : ℕ => ((critPrefixCylinders m).card : ℝ) * ((2 : ℝ) ^ (-(critBitLen m : ℝ))) ^ s)
        atTop (nhds 0)) ∧
    (∀ S : Finset DivComp, ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
      (∑ B ∈ S, divFlux B) - ε ≤
        ∑ x ∈ (Finset.Icc 1 T).filter (fun x =>
          exitAnnulus T x ∧ inCritPrefix (Nat.floor ((T : ℝ) ^ (1 / 10 : ℝ))) x),
          syrLimit x / (x : ℝ)) := by
  refine ⟨binaryEntropy_inv_log2_three_bracket, fun m hm => (critPrefix_binary_cover_count_le m hm).2,
    ?_, fun S ε hε => divergent_annular_critPrefix_mass_lower_bound S ε hε⟩
  intro s hs
  set δ : ℝ := s - binaryEntropy pCrit
  have hδ : 0 < δ := sub_pos.mpr hs
  -- `critBitLen m ≥ m` for every `m : ℕ` (since `log 3 / log 2 > 1`)
  have hBm_ge : ∀ m : ℕ, m ≤ critBitLen m := fun m => by
    unfold critBitLen
    rw [Nat.le_floor_iff (by positivity)]
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hge1 : (1 : ℝ) ≤ Real.log 3 / Real.log 2 :=
      (one_le_div hlog2).mpr (Real.log_le_log (by norm_num) (by norm_num))
    nlinarith
  have hbase_lt1 : (2 : ℝ) ^ (-δ) < 1 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by linarith))
  have hgeom : Tendsto (fun m : ℕ => ((2 : ℝ) ^ (-δ)) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _) hbase_lt1
  refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ hgeom
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hcov := (critPrefix_binary_cover_count_le m hm).2
  have hpow_comb : (2 : ℝ) ^ (binaryEntropy pCrit * (critBitLen m : ℝ)) *
      ((2 : ℝ) ^ (-(critBitLen m : ℝ))) ^ s = ((2 : ℝ) ^ (-δ)) ^ (critBitLen m) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) (critBitLen m),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; dsimp only [δ]; ring
  calc ((critPrefixCylinders m).card : ℝ) * ((2 : ℝ) ^ (-(critBitLen m : ℝ))) ^ s
      ≤ (2 : ℝ) ^ (binaryEntropy pCrit * (critBitLen m : ℝ)) * ((2 : ℝ) ^ (-(critBitLen m : ℝ))) ^ s :=
        mul_le_mul_of_nonneg_right hcov (Real.rpow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
    _ = ((2 : ℝ) ^ (-δ)) ^ (critBitLen m) := hpow_comb
    _ ≤ ((2 : ℝ) ^ (-δ)) ^ m :=
        pow_le_pow_of_le_one (Real.rpow_nonneg (by norm_num) _) hbase_lt1.le (hBm_ge m)

end Pillar2PeriodExcessAndAtomicDimension

/-! ## Section 3: Pillar 3 — Master 11-Way Global-Equivalences Rosetta Stone & 7-Way No-Divergence Rosetta Stone -/

section Pillar3ElevenWayRosetta

/-- **Pillar 3.1 — Master 11-Way Global-Equivalences Rosetta Stone (`collatz_eleven_way_rosetta_stone`):**
Directly on frozen `Collatz.Conjecture` (`Collatz/Statement.lean`), unites all nine characterizations
from Wave 37B (`collatz_global_equivalences_rosetta_stone`) with Wave 37A's Gram–Hankel determinant
ratio vanishing (`det H_N / det M_N → 0`) and mod-9 pointwise dual recurrence (`‖x_H‖_{ℓ¹} / H → 0`). -/
theorem collatz_eleven_way_rosetta_stone :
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
      (∀ n : ℕ, 1 ≤ n → ∃ w : List DeMolSym, DeMolReaches (List.replicate n .α) w ∧ DeMolHalting w),
      -- (10) Gram–Hankel determinant ratio vanishing det H_N / det M_N → 0 (Wave 37A)
      Tendsto (fun N : ℕ => (hankelMatrix N).det / (shiftedHankelMatrix N).det) atTop (nhds 0),
      -- (11) Mod-9 pointwise dual recurrence ‖x_H‖_{ℓ¹} / H → 0 (Wave 37A)
      Tendsto (fun H : ℕ => (∑' n : ℕ, (dualIter H n : ℝ)) / (H : ℝ)) atTop (nhds 0)
    ] := by
  have h12 : Collatz.Conjecture ↔ _ := mod9_signed_sublinear_iff_conjecture.symm
  have h13 : Collatz.Conjecture ↔ _ := collatz_conjecture_iff_escape_and_cycle_energy_vanish
  have h14 : Collatz.Conjecture ↔ _ := root_arrival_saturation_iff_conjecture
  have h15 : Collatz.Conjecture ↔ _ := collatz_conjecture_iff_pair_collision_sublinear
  have h16 : Collatz.Conjecture ↔ _ := collatz_conjecture_iff_pair_collision_diff_vanishes
  have h17 : Collatz.Conjecture ↔ _ := combined_arithmetic_operators_iff_conjecture
  have h18 : Collatz.Conjecture ↔ _ := electrical_poincare_iff_conjecture
  have h19 : Collatz.Conjecture ↔ _ := collatz_conjecture_iff_de_mol_tag_halting.2
  have h110 : Collatz.Conjecture ↔ _ := collatz_conjecture_iff_det_ratio_vanishes
  have h111 : Collatz.Conjecture ↔ _ := mod9_pointwise_dual_recurrence_iff_conjecture
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_have 1 ↔ 4 := h14
  tfae_have 1 ↔ 5 := h15
  tfae_have 1 ↔ 6 := h16
  tfae_have 1 ↔ 7 := h17
  tfae_have 1 ↔ 8 := h18
  tfae_have 1 ↔ 9 := h19
  tfae_have 1 ↔ 10 := h110
  tfae_have 1 ↔ 11 := h111
  tfae_finish

/-- **Pillar 3.2 — Master 7-Way No-Divergence Rosetta Stone (`collatz_no_divergence_seven_way_rosetta_stone`):**
Upgrades Wave 37B's 6-way No-Divergence `List.TFAE` to a 7-way `List.TFAE` directly on frozen
`Collatz.iter`, adding exact Dirichlet escape-defect saturation
`∑'_{y odd} h(y) / (y (3y + 1)) = (1/2) log(4/3)` (Wave 36A), together with the three
global sufficiency criteria (initial-period excess `Δ_k`, ordinary Cesàro mean, and annular
critical-prefix mass). -/
theorem collatz_no_divergence_seven_way_rosetta_stone :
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
        liminf (fun t : ℕ => syrLimit (syrOdd x t) / (syrOdd x t : ℝ)) atTop = 0),
      -- (7) Exact Dirichlet escape-defect saturation: ∑'_{y odd} h(y)/(y(3y+1)) = (1/2) log(4/3) (Wave 36A)
      ((∑' y : ℕ, if y % 2 = 1 then syrLimit y / ((y : ℝ) * (3 * (y : ℝ) + 1)) else 0) =
        (1 / 2 : ℝ) * Real.log (4 / 3))
    ] := by
  have h17 : (∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n))) ↔
      ((∑' y : ℕ, if y % 2 = 1 then syrLimit y / ((y : ℝ) * (3 * (y : ℝ) + 1)) else 0) =
        (1 / 2 : ℝ) * Real.log (4 / 3)) := by
    have hb := divergent_escape_defect_dirichlet_bridge
    have hlog_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
    rw [← hb.2.2, hb.2.1]
    constructor
    · intro h0; rw [h0]; ring
    · intro heq
      have h1 : Real.log (4 / 3) * escapeDefectFrac = 0 := by linarith
      rcases mul_eq_zero.mp h1 with hlog0 | hc0
      · exact False.elim (hlog_pos.ne' hlog0)
      · exact hc0
  tfae_have 1 ↔ 2 := escape_energy_vanishes_iff_all_orbits_bounded.symm
  tfae_have 1 ↔ 3 := gammaDefect_vanishes_iff_all_orbits_bounded.symm
  tfae_have 1 ↔ 4 := moving_spike_vanishes_iff_all_orbits_bounded.symm
  tfae_have 1 ↔ 5 := div_operator_injective_iff_all_orbits_bounded.symm
  tfae_have 1 ↔ 6 := all_orbits_bounded_iff_aperiodic_sublinear_liminf
  tfae_have 1 ↔ 7 := h17
  tfae_finish

/-- Companion sufficiency package bundling the initial-period excess criterion, ordinary Cesàro
mean criterion, and annular critical-prefix mass criterion for No-Divergence. -/
theorem collatz_no_divergence_sufficiency_package :
    ((∀ ε : ℝ, 0 < ε → ∃ᶠ k : ℕ in atTop, periodExcess k ≤ ε) →
      ∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n))) ∧
    ((∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℕ in atTop, cesaroMeanLimit X ≤ 1 / 2 + ε) →
      ∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n))) ∧
    ((∀ ε : ℝ, 0 < ε → ∃ᶠ T : ℕ in atTop,
        ∑ x ∈ (Finset.Icc 1 T).filter (fun x =>
          exitAnnulus T x ∧ inCritPrefix (Nat.floor ((T : ℝ) ^ (1 / 10 : ℝ))) x),
          syrLimit x / (x : ℝ) ≤ ε) →
      ∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n))) := by
  refine ⟨initial_period_excess_le_zero_implies_all_orbits_bounded.1,
    ordinary_mean_le_half_implies_all_orbits_bounded, ?_⟩
  intro hfreq n hn
  by_contra hunb
  have hdiv_n : IsDivergentOrbit n := by
    intro B; by_contra hle; push Not at hle
    exact hunb ⟨B, by rintro _ ⟨k, rfl⟩; exact hle k⟩
  have hodd := divergent_syrIter_tendsto_atTop.2.2.1 n hn hdiv_n
  let B₀ : DivComp := Quotient.mk divCompSetoid ⟨n / 2 ^ twoVal n, hodd⟩
  have hFpos : 0 < divFlux B₀ := divFlux_pos B₀
  have hev := divergent_annular_critPrefix_mass_lower_bound {B₀} (divFlux B₀ / 3) (by linarith)
  simp only [Finset.sum_singleton] at hev
  have hfr := hfreq (divFlux B₀ / 3) (by linarith)
  rcases (hfr.and_eventually hev).exists with ⟨T, hle, hge⟩
  linarith

end Pillar3ElevenWayRosetta

#print axioms syrBackWord_spec
#print axioms backPoint_syrBackWord_eq
#print axioms wordShell_to_syrOdd
#print axioms syrStepOpShell_hasSum
#print axioms syrStepOpShellMod_l1_sum_le
#print axioms syrStepOpShellMod_l1_superpoly
#print axioms existsUnique_crossing_of_ge
#print axioms crossing_log_approx
#print axioms odd_harmonic_periodic_sum_le
#print axioms master_crossing_discrepancy_bound
#print axioms phaseMass_sub_nat_hasSum
#print axioms phaseMass_neg_tendsto_divFlux
#print axioms summable_phase_discrepancy_mod_three_pow
#print axioms negative_time_mod_three_pow_haar_equidistribution
#print axioms haarMean_liftModTwoThree
#print axioms liftModTwoThree_fiber_hasSum
#print axioms negative_time_mod_two_three_haar_equidistribution
#print axioms phaseMass_pos_tendsto_zero
#print axioms positive_phase_summable_iff_finite_slice_entropy_unconditional
#print axioms initial_period_syrDensity_mean_eq_half
#print axioms periodExcess_eq_cesaroMeanLimit_sub_half
#print axioms initial_period_excess_ge_two_divFlux
#print axioms initial_period_excess_le_zero_implies_all_orbits_bounded
#print axioms binaryEntropy_strictAntiOn_half_one
#print axioms binaryEntropy_inv_log2_three_bracket
#print axioms syrValSum_le_critBitLen_iff
#print axioms lastExit_mem_annulus_and_critPrefix
#print axioms divergent_annular_critPrefix_mass_lower_bound
#print axioms shortcutParityBits_injective_zmod
#print axioms critPrefix_binary_cover_count_le
#print axioms divergent_prefix_set_hausdorff_dim_bound
#print axioms collatz_eleven_way_rosetta_stone
#print axioms collatz_no_divergence_seven_way_rosetta_stone
#print axioms collatz_no_divergence_sufficiency_package

end Collatz.Wave38.SliceEquidistributionAtomicDimensionAndElevenWayRosetta
