import Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Wave 24C — Coupled Archimedean + `2`-Adic `c_∞` / Mahler-`3/2` Divergent-Orbit Obstructions on Frozen `Collatz.iter`

This module formalizes the exact coupled Archimedean and `2`-adic `c_∞` / Mahler-`3/2` theory of
divergent orbits directly on frozen `Collatz.iter`, proving new unconditional obstructions on
divergent orbits and cleanly separating `3n + 1` from both `3n - 1` and `5n + 1`:

## Pillar 1 — Exact Syracuse Product-Sum Identity, `c_∞ < ∞ ↔ ∑ 1 / x_j < ∞`, & `3n - 1` Reversal
- **`syr_scaled_product_eq_sum`:** For EVERY odd `x₀` and EVERY `K : ℕ`, anchored directly to
  frozen `Collatz.iter` (`syrOdd x₀ K = Collatz.iter (syrValSum x₀ K + K) x₀`), the scaled sequence
  `syrScaled x₀ K = (2^{S_K} / 3^K) · x_K` satisfies BOTH the exact product formula
  `x₀ · ∏_{j < K} (1 + 1 / (3 x_j))` AND the exact additive sum formula
  `x₀ + ∑_{j < K} 2^{S_j} / 3^{j + 1} = x₀ + syrCarry x₀ K / 3^K`, and is strictly increasing.
- **`divergent_c_infty_exists_iff`:** Exact four-way equivalence for every odd `x₀`:
  `(∃ L, Tendsto (syrScaled x₀) atTop (nhds L)) ↔ BddAbove (Set.range (syrScaled x₀)) ↔
   Summable (syrTerm x₀) ↔ Summable (fun j => 1 / (syrOdd x₀ j : ℝ))`,
  with finite limit `syrCInfty x₀ = x₀ + ∑' j, 2^{S_j} / 3^{j + 1} > x₀`.
- **`divergent_poly_growth_has_finite_c_infty`:** Every orbit with quadratic growth
  `C · (j + 1)^2 ≤ x_j` OR exponential sub-`log₂ 3` drift (`∃ p q, 2^p < 3^q ∧ ∀ᶠ j, q · S_j ≤ p · j`)
  automatically has a finite positive limit `syrCInfty x₀ ∈ (x₀, ∞)`.
- **`c_infty_monotonicity_reverses_on_3n_minus_1`:** On `3n - 1`, the exact same scaled product
  `y₀ · ∏_{j < K} (1 - 1 / (3 y_j)) = y₀ - ∑_{j < K} 2^{S_j^{(-)}} / 3^{j + 1}` is strictly
  DECREASING and unconditionally converges to a limit `L ∈ [0, y₀)`, proving a clean Archimedean
  monotonicity separation between `3n + 1` and `3n - 1`.

## Pillar 2 — Exact Mahler-`3/2` Tail `T_K`, `3n - 1` Shadow Recurrence, Strict `T_K > 1` Floor & Coupled `2`-Adic/Archimedean Obstructions
- **`mahler_tail_series_and_three_n_minus_one_recurrence`:** For every odd `x₀` with finite `c_∞`,
  the exact Archimedean tail `T_K = (3^K / 2^{S_K}) · c_∞ - x_K` equals the convergent tail series
  `∑' r, 2^{S_{K + r} - S_K} / 3^{r + 1}` AND obeys the **exact `3n - 1` Syracuse recurrence**
  `2^{a_K} · T_{K + 1} = 3 · T_K - 1` with the EXACT SAME valuations `a_K = syrVal x_K`!
- **`divergent_mahler_tail_gt_one`:** Exact strict Mahler-`3/2` floor `1 < T_K` (and hence
  `x_K + 1 < (3^K / 2^{S_K}) · c_∞`) for ALL `K`, sharpened to BOTH the exact valuation-run floor
  `1 + (2 / 3)^{v_2(x_K + 1)} < T_K` AND the upcoming-valuation floor `(2^{a_K} + 1) / 3 < T_K`.
- **`divergent_simultaneous_two_adic_archimedean_lock`:** Simultaneous Archimedean convergence
  `0 < c_∞ - x₀ - P_K = (2^{S_K} / 3^K) · T_K → 0` and exact `2`-adic integer divisibility
  `2^{S_K} ∣ (3^K x₀ + syrCarry x₀ K)` for the same rational partial sum `P_K = syrCarry x₀ K / 3^K`.
- **`divergent_rational_c_infty_forces_unbounded_2adic_denom`:** If `c_∞ = p / q ∈ ℚ`, then every
  `T_K` is a positive rational `r_K : ℚ` whose reduced denominator satisfies
  `2^{S_K + v_2(q) - v_2(p)} ∣ r_K.den` for all `K` with `v_2(p) < S_K + v_2(q)` (in particular
  for all `K > v_2(p)`), forcing exponential `2`-adic denominator explosion `r_K.den ≥ 2^{K - v_2(p)}`.
- **`divergent_no_bounded_denom_or_periodic_shadow`:** Unconditionally (even without assuming
  `c_∞ ∈ ℚ`), any repeated tail value `T_{K₁} = T_{K₂}` (`K₁ < K₂`) forces `c_∞ ∈ ℚ`; hence for
  every fixed denominator `D ≥ 1`, `D · T_K ∈ ℤ` holds for at most finitely many `K`, every real
  value `t` is hit at most finitely often by `T_K`, neither `T_K` nor `a_K` can be eventually
  periodic.
- **`divergent_no_monotone_a1_dominance`:** Exact `L = v_2(x_K + 1)` run law and bounce-back
  `T_{K + L - 1} > 5 / 3`: dipping into `(1, 1 + (2/3)^M)` forces `2^{M + 1} ∣ (x_K + 1)` and `M`
  consecutive `a = 1` steps followed by a bounce strictly above `5 / 3`; hence `T_K` cannot tend to `1`.

## Pillar 3 — Universal Divergent-Orbit Drift (`lim sup S_K / K ≤ log₂ 3`), `2`-Adic Box-Counting Dimension `≤ 21/22 < 1`, `3n + 1` vs `5n + 1` Separation, & Honest Mahler Wall
- **`divergent_syrIter_tendsto_atTop`:** Directly on frozen `Collatz.iter`, `IsDivergentOrbit x₀`
  implies permanent escape `Tendsto (syrOdd x₀) atTop atTop` (via pigeonhole) and unconditionally
  rules out eventually periodic valuation sequences (even without assuming `c_∞ < ∞`).
- **`divergent_syracuse_limsup_le_log2_3`:** Unconditionally for EVERY divergent orbit on frozen
  `Collatz.iter` (without assuming `c_∞ < ∞`), every rational slope `p / q > log₂ 3` (`3^q < 2^p`)
  satisfies eventually `q · S_K < p · K`; when `c_∞ < ∞`, eventually `2^{S_K} < 3^K` and
  `2^{S_K} / 3^K → 0`.
- **`divergent_two_adic_box_dim_and_5n1_separation`:** Explicit `2`-adic box-counting dimension
  `(syrShortCount 3 K M)^22 ≤ (2^M)^21` (`≤ 21 / 22 < 1`) covering every divergent `3n + 1` tail,
  contrasted against `5n + 1`'s exact product-sum identity and `> 1 / 2` density of exponential
  growth `(5/4)^K · n < syr5Iter K n` with finite `c_∞^{(5)}`.
- **`wave24c_honest_wall`:** Explicitly constructs an aperiodic sub-`log₂ 3` valuation sequence
  satisfying `1 < T_K ≤ 20`, `2^{a_K} T_{K + 1} = 3 T_K - 1`, `2 S_K ≤ 3 K + 1`, and unique odd
  `2`-adic realization at every finite horizon `K`, demonstrating honestly why local `2`-adic
  realizability and Archimedean tail positivity alone do not resolve global Collatz divergence.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler

open Collatz
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes
open Filter Topology

/-! ## Section 0: Shared Self-Contained Elementary Helpers -/

section SharedHelpers

private theorem iter_add_24c (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => rw [Nat.succ_add]; exact ih (Collatz.step n)

private theorem iter_halve_24c (a y : ℕ) :
    Collatz.iter a (2 ^ a * y) = y := by
  induction a with
  | zero => simp [Collatz.iter]
  | succ a ih =>
    have hstep : Collatz.step (2 ^ (a + 1) * y) = 2 ^ a * y := by
      unfold Collatz.step
      have hev : (2 ^ (a + 1) * y) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
      simp only [hev, ↓reduceIte]
      rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]
    show Collatz.iter a (Collatz.step (2 ^ (a + 1) * y)) = y
    rw [hstep]
    exact ih

private theorem twoVal_of_odd_24c {n : ℕ} (h : n % 2 = 1) : twoVal n = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    unfold twoVal
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

private theorem twoVal_two_mul_24c {n : ℕ} (hn : 0 < n) : twoVal (2 * n) = twoVal n + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  rw [hm]
  conv_lhs => unfold twoVal
  have hev : (m + 1) % 2 = 0 := by omega
  have hdiv : (m + 1) / 2 = n := by omega
  simp [hev, hdiv]

private theorem twoVal_spec_24c {n : ℕ} (hn : 0 < n) :
    2 ^ twoVal n * (n / 2 ^ twoVal n) = n ∧ (n / 2 ^ twoVal n) % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hev : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm_pos : 0 < m := by omega
      have hsub := ih m (by omega) hm_pos
      rw [twoVal_two_mul_24c hm_pos, pow_succ']
      have hdiv : 2 * m / (2 * 2 ^ twoVal m) = m / 2 ^ twoVal m :=
        Nat.mul_div_mul_left m (2 ^ twoVal m) (by decide)
      rw [hdiv]
      exact ⟨by rw [mul_assoc, hsub.1], hsub.2⟩
    · have hodd : n % 2 = 1 := by omega
      rw [twoVal_of_odd_24c hodd]
      simpa using hodd

private theorem twoVal_unique_24c {n a y : ℕ} (hy : y % 2 = 1) (h : 2 ^ a * y = n) :
    twoVal n = a ∧ n / 2 ^ a = y := by
  have hy_pos : 0 < y := by omega
  have hdiv : n / 2 ^ a = y := by
    rw [← h, Nat.mul_div_right y (by positivity)]
  have hval : ∀ k : ℕ, twoVal (2 ^ k * y) = k := by
    intro k
    induction k with
    | zero => simpa using twoVal_of_odd_24c hy
    | succ k ih =>
      rw [pow_succ', mul_assoc, twoVal_two_mul_24c (by positivity), ih]
  rw [← h, hval a]
  exact ⟨rfl, by simpa [h] using hdiv⟩

private theorem three_pow_odd_24c (k : ℕ) : (3 ^ k) % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem syrC_spec_24c {c x : ℕ} :
    2 ^ syrCVal c x * syrC c x = c * x + 1 ∧ (syrC c x) % 2 = 1 := by
  exact twoVal_spec_24c (Nat.succ_pos _)

private theorem syrCVal_pos_24c {c x : ℕ} (hc : c % 2 = 1) (hx : x % 2 = 1) :
    1 ≤ syrCVal c x := by
  have hev : (c * x + 1) % 2 = 0 := by
    have : (c * x) % 2 = 1 := by rw [Nat.mul_mod, hc, hx]
    omega
  obtain ⟨m, hm⟩ : ∃ m, c * x + 1 = 2 * m := ⟨(c * x + 1) / 2, by omega⟩
  have hm_pos : 0 < m := by omega
  unfold syrCVal
  rw [hm, twoVal_two_mul_24c hm_pos]
  omega

private theorem syrCIter_add_24c (c a b x : ℕ) :
    syrCIter c (a + b) x = syrCIter c b (syrCIter c a x) := by
  induction a generalizing x with
  | zero => simp [syrCIter]
  | succ a ih => rw [Nat.succ_add]; exact ih (syrC c x)

private theorem syrCValSum_add_24c (c x a b : ℕ) :
    syrCValSum c x (a + b) = syrCValSum c x a + syrCValSum c (syrCIter c a x) b := by
  induction a generalizing x with
  | zero => simp [syrCValSum, syrCIter]
  | succ a ih =>
    rw [Nat.succ_add]
    change syrCVal c x + syrCValSum c (syrC c x) (a + b) =
      (syrCVal c x + syrCValSum c (syrC c x) a) + syrCValSum c (syrCIter c a (syrC c x)) b
    rw [ih (syrC c x)]
    omega

private theorem syrCIter_succ_24c (c k x : ℕ) :
    syrCIter c (k + 1) x = syrC c (syrCIter c k x) := by
  simpa [syrCIter] using syrCIter_add_24c c k 1 x

private theorem syrCValSum_succ_24c (c x k : ℕ) :
    syrCValSum c x (k + 1) = syrCValSum c x k + syrCVal c (syrCIter c k x) := by
  simpa [syrCValSum] using syrCValSum_add_24c c x k 1

private theorem syrCIter_odd_24c {c x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    syrCIter c k x % 2 = 1 := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (syrC_spec_24c (c := c) (x := x)).2

private theorem syrCIter_pos_24c {c x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    0 < syrCIter c k x := by
  have := syrCIter_odd_24c (c := c) hx k
  omega

private theorem syrCValSum_ge_K_24c {c x : ℕ} (hc : c % 2 = 1) (hx : x % 2 = 1) (K : ℕ) :
    K ≤ syrCValSum c x K := by
  induction K generalizing x with
  | zero => simp [syrCValSum]
  | succ k ih =>
    have hv := syrCVal_pos_24c hc hx
    have hodd := (syrC_spec_24c (c := c) (x := x)).2
    have hk := ih hodd
    change k + 1 ≤ syrCVal c x + syrCValSum c (syrC c x) k
    omega

private theorem syrValSum_mono_24c (x₀ : ℕ) {a b : ℕ} (hab : a ≤ b) :
    syrValSum x₀ a ≤ syrValSum x₀ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  change syrCValSum 3 x₀ a ≤ syrCValSum 3 x₀ (a + d)
  rw [syrCValSum_add_24c]
  omega

private theorem syr_step_interm_le_24c {x : ℕ} (hx : x % 2 = 1) {t : ℕ}
    (ht : t ≤ syrVal x + 1) :
    Collatz.iter t x ≤ 3 * x + 1 := by
  cases t with
  | zero => simp [Collatz.iter]; omega
  | succ t' =>
    have hstep0 : Collatz.step x = 3 * x + 1 := by
      unfold Collatz.step; simp [hx]
    have h1 : Collatz.iter (t' + 1) x = Collatz.iter t' (3 * x + 1) := by
      change Collatz.iter t' (Collatz.step x) = Collatz.iter t' (3 * x + 1)
      rw [hstep0]
    rw [h1]
    have hspec : 2 ^ syrVal x * syr x = 3 * x + 1 := (syrC_spec_24c (c := 3) (x := x)).1
    have ht'_le : t' ≤ syrVal x := by omega
    have hfac : 3 * x + 1 = 2 ^ t' * (2 ^ (syrVal x - t') * syr x) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' ht'_le, hspec]
    rw [hfac, iter_halve_24c]
    have h2 : 1 ≤ 2 ^ t' := Nat.one_le_two_pow
    nlinarith

/-- Elementary telescoping majorant for `1 / (j + 1)^2` without requiring `PSeries`. -/
private theorem inv_sq_sum_range_le_two (K : ℕ) :
    ∑ j ∈ Finset.range K, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
  have hle : ∀ j : ℕ, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤
      2 * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) - (1 : ℝ) / ((j + 2 : ℕ) : ℝ)) := by
    intro j
    have h1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
    have hsub : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) - (1 : ℝ) / ((j + 2 : ℕ) : ℝ) =
        1 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) := by
      field_simp [h1.ne', h2.ne']
      push_cast; ring
    rw [hsub]
    have hcmp : ((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have htel : ∀ n : ℕ,
      ∑ j ∈ Finset.range n,
        ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) - (1 : ℝ) / ((j + 2 : ℕ) : ℝ)) =
      1 - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring
  calc ∑ j ∈ Finset.range K, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2
      ≤ ∑ j ∈ Finset.range K,
          2 * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) - (1 : ℝ) / ((j + 2 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun j _ => hle j
    _ = 2 * ∑ j ∈ Finset.range K,
          ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) - (1 : ℝ) / ((j + 2 : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]
    _ = 2 * (1 - (1 : ℝ) / ((K + 1 : ℕ) : ℝ)) := by rw [htel]
    _ ≤ 2 := by
        have hpos : (0 : ℝ) ≤ (1 : ℝ) / ((K + 1 : ℕ) : ℝ) := by positivity
        linarith

private theorem summable_inv_sq_24c :
    Summable (fun j : ℕ => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) :=
  summable_of_sum_range_le (fun _ => by positivity) inv_sq_sum_range_le_two

end SharedHelpers

/-! ## Section 1: Pillar 1 — Exact Syracuse Product-Sum Identity, `c_∞ < ∞ ↔ ∑ 1 / x_j < ∞`, & `3n - 1` Sign-Asymmetry Reversal -/

section Pillar1ProductSumAndMonotonicity

/-- Odd Syracuse iterate `x_k` anchored directly to frozen `Collatz.iter`. -/
abbrev syrOdd (x₀ k : ℕ) : ℕ := syrIter k x₀

/-- Scaled Syracuse sequence `c_K(x₀) = (2^{S_K} / 3^K) · x_K`. -/
noncomputable def syrScaled (x₀ K : ℕ) : ℝ :=
  (2 : ℝ) ^ (syrValSum x₀ K) / (3 : ℝ) ^ K * (syrOdd x₀ K : ℝ)

/-- `j`-th additive increment `2^{S_j} / 3^{j + 1}` in `syrScaled`. -/
noncomputable def syrTerm (x₀ j : ℕ) : ℝ :=
  (2 : ℝ) ^ (syrValSum x₀ j) / (3 : ℝ) ^ (j + 1)

/-- Rational partial sum `P_K(x₀) = ∑_{j < K} 2^{S_j} / 3^{j + 1}`. -/
noncomputable def syrPartialSum (x₀ K : ℕ) : ℝ :=
  ∑ j ∈ Finset.range K, syrTerm x₀ j

/-- Archimedean limit `c_∞(x₀) = x₀ + ∑' j, 2^{S_j} / 3^{j + 1}`. -/
noncomputable def syrCInfty (x₀ : ℕ) : ℝ :=
  (x₀ : ℝ) + ∑' j : ℕ, syrTerm x₀ j

/-- `3n - 1` Syracuse 2-adic valuation `v_2(3y - 1)`. -/
def syrMinusVal (y : ℕ) : ℕ := twoVal (3 * y - 1)

/-- One `3n - 1` Syracuse step `(3y - 1) / 2^{v_2(3y - 1)}`. -/
def syrMinus (y : ℕ) : ℕ := (3 * y - 1) / 2 ^ syrMinusVal y

/-- `k`-fold iteration of the `3n - 1` Syracuse map. -/
def syrMinusIter : ℕ → ℕ → ℕ
  | 0, y => y
  | k + 1, y => syrMinusIter k (syrMinus y)

/-- Cumulative `2`-adic valuation sum for `3n - 1`. -/
def syrMinusValSum (y : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => syrMinusVal y + syrMinusValSum (syrMinus y) k

/-- Scaled `3n - 1` Syracuse sequence `c_K^{(-)}(y₀) = (2^{S_K^{(-)}} / 3^K) · y_K`. -/
noncomputable def syrMinusScaled (y₀ K : ℕ) : ℝ :=
  (2 : ℝ) ^ (syrMinusValSum y₀ K) / (3 : ℝ) ^ K * (syrMinusIter K y₀ : ℝ)

private theorem syrMinus_spec {y : ℕ} (hy : y % 2 = 1) :
    2 ^ syrMinusVal y * syrMinus y = 3 * y - 1 ∧ syrMinus y % 2 = 1 ∧ 1 ≤ syrMinusVal y := by
  have hy_pos : 1 ≤ y := by omega
  have h3_pos : 0 < 3 * y - 1 := by omega
  have hsp := twoVal_spec_24c h3_pos
  have hev : (3 * y - 1) % 2 = 0 := by omega
  obtain ⟨m, hm⟩ : ∃ m, 3 * y - 1 = 2 * m := ⟨(3 * y - 1) / 2, by omega⟩
  have hm_pos : 0 < m := by omega
  have hvp : 1 ≤ syrMinusVal y := by
    unfold syrMinusVal
    rw [hm, twoVal_two_mul_24c hm_pos]
    omega
  exact ⟨hsp.1, hsp.2, hvp⟩

private theorem syrMinusIter_odd {y : ℕ} (hy : y % 2 = 1) (k : ℕ) :
    syrMinusIter k y % 2 = 1 := by
  induction k generalizing y with
  | zero => exact hy
  | succ k ih => exact ih (syrMinus_spec hy).2.1

private theorem syrMinusIter_add (a b y : ℕ) :
    syrMinusIter (a + b) y = syrMinusIter b (syrMinusIter a y) := by
  induction a generalizing y with
  | zero => simp [syrMinusIter]
  | succ a ih => rw [Nat.succ_add]; exact ih (syrMinus y)

private theorem syrMinusValSum_add (y a b : ℕ) :
    syrMinusValSum y (a + b) = syrMinusValSum y a + syrMinusValSum (syrMinusIter a y) b := by
  induction a generalizing y with
  | zero => simp [syrMinusValSum, syrMinusIter]
  | succ a ih =>
    rw [Nat.succ_add]
    change syrMinusVal y + syrMinusValSum (syrMinus y) (a + b) =
      (syrMinusVal y + syrMinusValSum (syrMinus y) a) +
        syrMinusValSum (syrMinusIter a (syrMinus y)) b
    rw [ih (syrMinus y)]
    omega

/-- **Pillar 1.1 Flagship — Exact Dual Product-Sum Identity & Frozen `Collatz.iter` Anchor:**
For EVERY odd `x₀` (`x₀ % 2 = 1`) and EVERY `K : ℕ`:
1. `syrOdd x₀ K = Collatz.iter (syrValSum x₀ K + K) x₀`,
2. `syrScaled x₀ K = x₀ * ∏ j ∈ Finset.range K, (1 + 1 / (3 * syrOdd x₀ j))`,
3. `syrScaled x₀ K = x₀ + ∑ j ∈ Finset.range K, 2^{S_j} / 3^{j + 1}`,
4. `syrScaled x₀ K = x₀ + syrCarry x₀ K / 3^K`,
5. Strict monotonicity: `syrScaled x₀ K < syrScaled x₀ (K + 1)` and `(x₀ : ℝ) ≤ syrScaled x₀ K`. -/
theorem syr_scaled_product_eq_sum {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) (K : ℕ) :
    syrOdd x₀ K = Collatz.iter (syrValSum x₀ K + K) x₀ ∧
    syrScaled x₀ K =
      (x₀ : ℝ) * ∏ j ∈ Finset.range K, (1 + 1 / (3 * (syrOdd x₀ j : ℝ))) ∧
    syrScaled x₀ K = (x₀ : ℝ) + syrPartialSum x₀ K ∧
    syrScaled x₀ K = (x₀ : ℝ) + (syrCarry x₀ K : ℝ) / (3 : ℝ) ^ K ∧
    syrScaled x₀ K < syrScaled x₀ (K + 1) ∧
    (x₀ : ℝ) ≤ syrScaled x₀ K := by
  have haff_all := syracuse_affine_identity hx₀ K
  have hstep_scaled : ∀ k : ℕ,
      syrScaled x₀ (k + 1) = syrScaled x₀ k * (1 + 1 / (3 * (syrOdd x₀ k : ℝ))) ∧
      syrScaled x₀ (k + 1) = syrScaled x₀ k + syrTerm x₀ k := by
    intro k
    have hsum_succ : syrValSum x₀ (k + 1) = syrValSum x₀ k + syrVal (syrOdd x₀ k) :=
      syrCValSum_succ_24c 3 x₀ k
    have hodd_succ : syrOdd x₀ (k + 1) = syr (syrOdd x₀ k) :=
      syrCIter_succ_24c 3 k x₀
    have hspec : (2 : ℝ) ^ (syrVal (syrOdd x₀ k)) * (syr (syrOdd x₀ k) : ℝ) =
        3 * (syrOdd x₀ k : ℝ) + 1 := by
      exact_mod_cast (syrC_spec_24c (c := 3) (x := syrOdd x₀ k)).1
    have hxk_pos : (0 : ℝ) < (syrOdd x₀ k : ℝ) := by
      exact_mod_cast syrCIter_pos_24c (c := 3) hx₀ k
    have h3k_ne : (3 : ℝ) ^ k ≠ 0 := by positivity
    have hadd_eq : syrScaled x₀ (k + 1) = syrScaled x₀ k + syrTerm x₀ k := by
      unfold syrScaled syrTerm
      rw [hsum_succ, hodd_succ, pow_add, pow_succ]
      have hmul : (2 : ℝ) ^ syrValSum x₀ k * (2 : ℝ) ^ syrVal (syrOdd x₀ k) /
          ((3 : ℝ) ^ k * 3) * (syr (syrOdd x₀ k) : ℝ) =
          (2 : ℝ) ^ syrValSum x₀ k / ((3 : ℝ) ^ k * 3) *
            ((2 : ℝ) ^ syrVal (syrOdd x₀ k) * (syr (syrOdd x₀ k) : ℝ)) := by ring
      rw [hmul, hspec]
      field_simp [h3k_ne]
    have hprod_eq : syrScaled x₀ (k + 1) =
        syrScaled x₀ k * (1 + 1 / (3 * (syrOdd x₀ k : ℝ))) := by
      rw [hadd_eq]
      unfold syrScaled syrTerm
      rw [pow_succ]
      field_simp [h3k_ne, hxk_pos.ne']
    exact ⟨hprod_eq, hadd_eq⟩
  have hprod : ∀ k : ℕ, syrScaled x₀ k =
      (x₀ : ℝ) * ∏ j ∈ Finset.range k, (1 + 1 / (3 * (syrOdd x₀ j : ℝ))) := by
    intro k
    induction k with
    | zero => simp [syrScaled, syrValSum, syrCValSum, syrOdd, syrIter, syrCIter]
    | succ k ih =>
      rw [(hstep_scaled k).1, ih, Finset.prod_range_succ, mul_assoc]
  have hsum : ∀ k : ℕ, syrScaled x₀ k = (x₀ : ℝ) + syrPartialSum x₀ k := by
    intro k
    induction k with
    | zero => simp [syrScaled, syrPartialSum, syrValSum, syrCValSum, syrOdd, syrIter, syrCIter]
    | succ k ih =>
      rw [(hstep_scaled k).2, ih]
      unfold syrPartialSum
      rw [Finset.sum_range_succ]
      ring
  have hcarry : syrScaled x₀ K = (x₀ : ℝ) + (syrCarry x₀ K : ℝ) / (3 : ℝ) ^ K := by
    unfold syrScaled
    have haffR : (2 : ℝ) ^ syrValSum x₀ K * (syrOdd x₀ K : ℝ) =
        (3 : ℝ) ^ K * (x₀ : ℝ) + (syrCarry x₀ K : ℝ) := by
      exact_mod_cast haff_all.1
    have h3ne : (3 : ℝ) ^ K ≠ 0 := by positivity
    calc (2 : ℝ) ^ syrValSum x₀ K / (3 : ℝ) ^ K * (syrOdd x₀ K : ℝ)
        = ((2 : ℝ) ^ syrValSum x₀ K * (syrOdd x₀ K : ℝ)) / (3 : ℝ) ^ K := by ring
      _ = ((3 : ℝ) ^ K * (x₀ : ℝ) + (syrCarry x₀ K : ℝ)) / (3 : ℝ) ^ K := by rw [haffR]
      _ = (x₀ : ℝ) + (syrCarry x₀ K : ℝ) / (3 : ℝ) ^ K := by field_simp [h3ne]
  have hstrict : syrScaled x₀ K < syrScaled x₀ (K + 1) := by
    rw [(hstep_scaled K).2]
    have hpos : (0 : ℝ) < syrTerm x₀ K := by unfold syrTerm; positivity
    linarith
  have hge : (x₀ : ℝ) ≤ syrScaled x₀ K := by
    rw [hsum K]
    have hnn : (0 : ℝ) ≤ syrPartialSum x₀ K :=
      Finset.sum_nonneg fun _ _ => by unfold syrTerm; positivity
    linarith
  exact ⟨haff_all.2.2, hprod K, hsum K, hcarry, hstrict, hge⟩

private theorem syrScaled_strictMono {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) :
    StrictMono (syrScaled x₀) :=
  strictMono_nat_of_lt_succ fun k => (syr_scaled_product_eq_sum hx₀ k).2.2.2.2.1

/-- **Pillar 1.2 Flagship — Exact Convergence Equivalence `c_∞ < ∞ ↔ ∑ 1 / x_j < ∞`:**
For EVERY odd `x₀` (`x₀ % 2 = 1`), the following four conditions are pairwise equivalent:
1. `syrScaled x₀` converges to a finite real limit `L`,
2. `Set.range (syrScaled x₀)` is bounded above,
3. `Summable (syrTerm x₀)` (`∑ 2^{S_j} / 3^{j + 1} < ∞`),
4. `Summable (fun j => (1 : ℝ) / (syrOdd x₀ j : ℝ))` (`∑ 1 / x_j < ∞`).
Moreover, whenever `Summable (syrTerm x₀)` holds, `syrScaled x₀` converges to `syrCInfty x₀`,
`(x₀ : ℝ) < syrCInfty x₀`, and `syrScaled x₀ K < syrCInfty x₀` for every `K`. -/
theorem divergent_c_infty_exists_iff {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) :
    ((∃ L : ℝ, Tendsto (syrScaled x₀) atTop (nhds L)) ↔ BddAbove (Set.range (syrScaled x₀))) ∧
    (BddAbove (Set.range (syrScaled x₀)) ↔ Summable (syrTerm x₀)) ∧
    (Summable (syrTerm x₀) ↔ Summable (fun j : ℕ => (1 : ℝ) / (syrOdd x₀ j : ℝ))) ∧
    (Summable (syrTerm x₀) →
      Tendsto (syrScaled x₀) atTop (nhds (syrCInfty x₀)) ∧
      (x₀ : ℝ) < syrCInfty x₀ ∧
      ∀ K : ℕ, syrScaled x₀ K < syrCInfty x₀) := by
  have hmono : Monotone (syrScaled x₀) := (syrScaled_strictMono hx₀).monotone
  have hterm_nn : ∀ j : ℕ, 0 ≤ syrTerm x₀ j := fun _ => by unfold syrTerm; positivity
  have hsum_eq : ∀ K : ℕ, syrScaled x₀ K = (x₀ : ℝ) + ∑ j ∈ Finset.range K, syrTerm x₀ j :=
    fun K => (syr_scaled_product_eq_sum hx₀ K).2.2.1
  have h12 : (∃ L : ℝ, Tendsto (syrScaled x₀) atTop (nhds L)) ↔
      BddAbove (Set.range (syrScaled x₀)) := by
    constructor
    · rintro ⟨L, hL⟩
      exact hL.bddAbove_range
    · intro hbdd
      exact ⟨⨆ K, syrScaled x₀ K, tendsto_atTop_ciSup hmono hbdd⟩
  have h23 : BddAbove (Set.range (syrScaled x₀)) ↔ Summable (syrTerm x₀) := by
    constructor
    · rintro ⟨M, hM⟩
      refine summable_of_sum_range_le (c := M - (x₀ : ℝ)) hterm_nn fun K => ?_
      have hK : syrScaled x₀ K ≤ M := hM ⟨K, rfl⟩
      rw [hsum_eq K] at hK
      linarith
    · intro hsum
      refine ⟨(x₀ : ℝ) + ∑' j, syrTerm x₀ j, ?_⟩
      rintro _ ⟨K, rfl⟩
      rw [hsum_eq K]
      have hle := hsum.sum_le_tsum (Finset.range K) (fun j _ => hterm_nn j)
      linarith
  have h34 : Summable (syrTerm x₀) ↔ Summable (fun j : ℕ => (1 : ℝ) / (syrOdd x₀ j : ℝ)) := by
    constructor
    · intro hsum
      have hx0_pos : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast (by omega : 0 < x₀)
      refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (hsum.mul_left (3 / (x₀ : ℝ)))
      intro j
      have hge : (x₀ : ℝ) ≤ syrScaled x₀ j := (syr_scaled_product_eq_sum hx₀ j).2.2.2.2.2
      have hxj_pos : (0 : ℝ) < (syrOdd x₀ j : ℝ) := by
        exact_mod_cast syrCIter_pos_24c (c := 3) hx₀ j
      have hid : syrTerm x₀ j = syrScaled x₀ j / (3 * (syrOdd x₀ j : ℝ)) := by
        unfold syrTerm syrScaled
        rw [pow_succ]
        field_simp [hxj_pos.ne']
      rw [hid]
      have h1 : (x₀ : ℝ) / (3 * (syrOdd x₀ j : ℝ)) ≤
          syrScaled x₀ j / (3 * (syrOdd x₀ j : ℝ)) :=
        div_le_div_of_nonneg_right hge (by positivity)
      have h2 : (1 : ℝ) / (syrOdd x₀ j : ℝ) =
          (3 / (x₀ : ℝ)) * ((x₀ : ℝ) / (3 * (syrOdd x₀ j : ℝ))) := by
        field_simp [hx0_pos.ne', hxj_pos.ne']
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    · intro hinv
      rw [← h23]
      refine ⟨(x₀ : ℝ) * Real.exp ((1 / 3 : ℝ) * ∑' j, (1 : ℝ) / (syrOdd x₀ j : ℝ)), ?_⟩
      rintro _ ⟨K, rfl⟩
      rw [(syr_scaled_product_eq_sum hx₀ K).2.1]
      have hx0_nn : (0 : ℝ) ≤ (x₀ : ℝ) := Nat.cast_nonneg x₀
      have hprod_le :
          ∏ j ∈ Finset.range K, (1 + 1 / (3 * (syrOdd x₀ j : ℝ))) ≤
          ∏ j ∈ Finset.range K, Real.exp (1 / (3 * (syrOdd x₀ j : ℝ))) := by
        gcongr with j _
        have := Real.add_one_le_exp (1 / (3 * (syrOdd x₀ j : ℝ)))
        linarith
      rw [← Real.exp_sum] at hprod_le
      have hsum_le : ∑ j ∈ Finset.range K, (1 : ℝ) / (3 * (syrOdd x₀ j : ℝ)) ≤
          (1 / 3 : ℝ) * ∑' j, (1 : ℝ) / (syrOdd x₀ j : ℝ) := by
        have hrew : ∑ j ∈ Finset.range K, (1 : ℝ) / (3 * (syrOdd x₀ j : ℝ)) =
            (1 / 3 : ℝ) * ∑ j ∈ Finset.range K, (1 : ℝ) / (syrOdd x₀ j : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left
          (hinv.sum_le_tsum (Finset.range K) (fun _ _ => by positivity)) (by positivity)
      exact mul_le_mul_of_nonneg_left (hprod_le.trans (Real.exp_le_exp.mpr hsum_le)) hx0_nn
  have hlim : Summable (syrTerm x₀) →
      Tendsto (syrScaled x₀) atTop (nhds (syrCInfty x₀)) ∧
      (x₀ : ℝ) < syrCInfty x₀ ∧
      ∀ K : ℕ, syrScaled x₀ K < syrCInfty x₀ := by
    intro hsum
    have htend_ps : Tendsto (fun K => ∑ j ∈ Finset.range K, syrTerm x₀ j) atTop
        (nhds (∑' j, syrTerm x₀ j)) :=
      hsum.hasSum.tendsto_sum_nat
    have htend : Tendsto (syrScaled x₀) atTop (nhds (syrCInfty x₀)) := by
      have hfun : syrScaled x₀ = fun K => (x₀ : ℝ) + ∑ j ∈ Finset.range K, syrTerm x₀ j :=
        funext hsum_eq
      rw [hfun]
      exact (tendsto_const_nhds.add htend_ps)
    have hlt_K : ∀ K : ℕ, syrScaled x₀ K < syrCInfty x₀ := by
      intro K
      have hstep : syrScaled x₀ K < syrScaled x₀ (K + 1) :=
        (syr_scaled_product_eq_sum hx₀ K).2.2.2.2.1
      have hle_lim : syrScaled x₀ (K + 1) ≤ syrCInfty x₀ := by
        rw [hsum_eq (K + 1)]
        unfold syrCInfty
        have := hsum.sum_le_tsum (Finset.range (K + 1)) (fun j _ => hterm_nn j)
        linarith
      exact lt_of_lt_of_le hstep hle_lim
    have hgt_x0 : (x₀ : ℝ) < syrCInfty x₀ := by
      have h0 : syrScaled x₀ 0 = (x₀ : ℝ) := by
        simp [syrScaled, syrValSum, syrCValSum, syrOdd, syrIter, syrCIter]
      rw [← h0]
      exact hlt_K 0
    exact ⟨htend, hgt_x0, hlt_K⟩
  exact ⟨h12, h23, h34, hlim⟩

/-- **Pillar 1.3 Flagship — Automatic Finite `c_∞` for Polynomial & Exponential Divergent Orbits:**
1. **Quadratic/Polynomial growth:** If `∃ C > 0, ∀ j, C * (j + 1)^2 ≤ syrOdd x₀ j`, then
   `Summable (fun j => 1 / syrOdd x₀ j)`, `Summable (syrTerm x₀)`, and
   `syrScaled x₀ → syrCInfty x₀ ∈ (x₀, ∞)`.
2. **Exponential sub-`log₂ 3` drift:** If `∃ p q, 0 < q ∧ 2^p < 3^q ∧ ∃ K₀, ∀ j ≥ K₀, q * S_j ≤ p * j`,
   then `Summable (syrTerm x₀)`, `Summable (fun j => 1 / syrOdd x₀ j)`, and
   `syrScaled x₀ → syrCInfty x₀ ∈ (x₀, ∞)`! -/
theorem divergent_poly_growth_has_finite_c_infty {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) :
    ((∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, C * ((j + 1 : ℕ) : ℝ) ^ 2 ≤ (syrOdd x₀ j : ℝ)) →
      Summable (fun j : ℕ => (1 : ℝ) / (syrOdd x₀ j : ℝ)) ∧
      Summable (syrTerm x₀) ∧
      Tendsto (syrScaled x₀) atTop (nhds (syrCInfty x₀)) ∧
      (x₀ : ℝ) < syrCInfty x₀) ∧
    ((∃ p q K₀ : ℕ, 0 < q ∧ 2 ^ p < 3 ^ q ∧ ∀ j : ℕ, K₀ ≤ j → q * syrValSum x₀ j ≤ p * j) →
      Summable (syrTerm x₀) ∧
      Summable (fun j : ℕ => (1 : ℝ) / (syrOdd x₀ j : ℝ)) ∧
      Tendsto (syrScaled x₀) atTop (nhds (syrCInfty x₀)) ∧
      (x₀ : ℝ) < syrCInfty x₀) := by
  have heq := divergent_c_infty_exists_iff hx₀
  constructor
  · rintro ⟨C, hC, hgrow⟩
    have hinv : Summable (fun j : ℕ => (1 : ℝ) / (syrOdd x₀ j : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
        (summable_inv_sq_24c.mul_left (1 / C))
      intro j
      have hxj_pos : (0 : ℝ) < (syrOdd x₀ j : ℝ) := by
        exact_mod_cast syrCIter_pos_24c (c := 3) hx₀ j
      have hden_pos : (0 : ℝ) < C * ((j + 1 : ℕ) : ℝ) ^ 2 := by positivity
      calc (1 : ℝ) / (syrOdd x₀ j : ℝ)
          ≤ 1 / (C * ((j + 1 : ℕ) : ℝ) ^ 2) :=
            one_div_le_one_div_of_le hden_pos (hgrow j)
        _ = (1 / C) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) := by ring
    have hsum : Summable (syrTerm x₀) := heq.2.2.1.mpr hinv
    have hlim := heq.2.2.2 hsum
    exact ⟨hinv, hsum, hlim.1, hlim.2.1⟩
  · rintro ⟨p, q, K₀, hq, h23, hdrift⟩
    set r : ℝ := ((2 : ℝ) ^ p / (3 : ℝ) ^ q) ^ ((1 : ℝ) / (q : ℝ))
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hbase_pos : (0 : ℝ) < (2 : ℝ) ^ p / (3 : ℝ) ^ q := by positivity
    have hbase_lt1 : (2 : ℝ) ^ p / (3 : ℝ) ^ q < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast h23
    have hr_nn : 0 ≤ r := Real.rpow_nonneg hbase_pos.le _
    have hr_lt1 : r < 1 := Real.rpow_lt_one hbase_pos.le hbase_lt1 (by positivity)
    have hr_pow_q : r ^ q = (2 : ℝ) ^ p / (3 : ℝ) ^ q := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
      have hmul : (1 : ℝ) / (q : ℝ) * (q : ℝ) = 1 := by field_simp [hqR.ne']
      rw [hmul, Real.rpow_one]
    have htail_sum : Summable (fun k : ℕ => syrTerm x₀ (k + K₀)) := by
      refine Summable.of_nonneg_of_le (fun _ => by unfold syrTerm; positivity) ?_
        ((summable_geometric_of_lt_one hr_nn hr_lt1).mul_left (r ^ K₀ / 3))
      intro k
      set j := k + K₀
      have hj : K₀ ≤ j := by omega
      have hqS : q * syrValSum x₀ j ≤ p * j := hdrift j hj
      have hpow_le : ((2 : ℝ) ^ syrValSum x₀ j / (3 : ℝ) ^ j) ^ q ≤ (r ^ j) ^ q := by
        have hrhs : (r ^ j) ^ q = (2 : ℝ) ^ (p * j) / (3 : ℝ) ^ (q * j) := by
          rw [← pow_mul, mul_comm j q, pow_mul, hr_pow_q, div_pow, ← pow_mul, ← pow_mul]
        have hlhs : ((2 : ℝ) ^ syrValSum x₀ j / (3 : ℝ) ^ j) ^ q =
            (2 : ℝ) ^ (q * syrValSum x₀ j) / (3 : ℝ) ^ (q * j) := by
          rw [div_pow, ← pow_mul, ← pow_mul, mul_comm (syrValSum x₀ j) q, mul_comm j q]
        rw [hlhs, hrhs]
        exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hqS) (by positivity)
      have hratio : (2 : ℝ) ^ syrValSum x₀ j / (3 : ℝ) ^ j ≤ r ^ j := by
        by_contra hlt
        push Not at hlt
        have hltq := pow_lt_pow_left₀ hlt (by positivity) (by omega : q ≠ 0)
        linarith
      unfold syrTerm
      rw [pow_succ]
      calc (2 : ℝ) ^ syrValSum x₀ j / ((3 : ℝ) ^ j * 3)
          = ((2 : ℝ) ^ syrValSum x₀ j / (3 : ℝ) ^ j) / 3 := by ring
        _ ≤ r ^ j / 3 := div_le_div_of_nonneg_right hratio (by norm_num)
        _ = r ^ K₀ / 3 * r ^ k := by
            have hj_eq : j = K₀ + k := by omega
            rw [hj_eq, pow_add]; ring
    have hsum : Summable (syrTerm x₀) := (summable_nat_add_iff K₀).mp htail_sum
    have hinv : Summable (fun j : ℕ => (1 : ℝ) / (syrOdd x₀ j : ℝ)) := heq.2.2.1.mp hsum
    have hlim := heq.2.2.2 hsum
    exact ⟨hsum, hinv, hlim.1, hlim.2.1⟩

/-- **Pillar 1.4 Flagship — Exact Sign-Asymmetry Reversal on `3n - 1`:**
For EVERY odd `y₀` (`y₀ % 2 = 1`):
1. `syrMinusScaled y₀ K = y₀ * ∏ j ∈ Finset.range K, (1 - 1 / (3 * syrMinusIter j y₀))`,
2. `syrMinusScaled y₀ K = y₀ - ∑ j ∈ Finset.range K, 2^{S_j^{(-)}} / 3^{j + 1}`,
3. Strict ANTI-monotonicity: `0 < syrMinusScaled y₀ (K + 1) < syrMinusScaled y₀ K`,
4. Universal convergence to a limit strictly below `y₀`:
   `∃ L : ℝ, 0 ≤ L ∧ L < (y₀ : ℝ) ∧ Tendsto (syrMinusScaled y₀) atTop (nhds L)`. -/
theorem c_infty_monotonicity_reverses_on_3n_minus_1 {y₀ : ℕ} (hy₀ : y₀ % 2 = 1) :
    (∀ K : ℕ,
      syrMinusScaled y₀ K =
        (y₀ : ℝ) * ∏ j ∈ Finset.range K, (1 - 1 / (3 * (syrMinusIter j y₀ : ℝ))) ∧
      syrMinusScaled y₀ K =
        (y₀ : ℝ) - ∑ j ∈ Finset.range K,
          (2 : ℝ) ^ (syrMinusValSum y₀ j) / (3 : ℝ) ^ (j + 1) ∧
      0 < syrMinusScaled y₀ (K + 1) ∧
      syrMinusScaled y₀ (K + 1) < syrMinusScaled y₀ K) ∧
    (∃ L : ℝ, 0 ≤ L ∧ L < (y₀ : ℝ) ∧ Tendsto (syrMinusScaled y₀) atTop (nhds L)) := by
  have hstep : ∀ k : ℕ,
      syrMinusScaled y₀ (k + 1) =
        syrMinusScaled y₀ k * (1 - 1 / (3 * (syrMinusIter k y₀ : ℝ))) ∧
      syrMinusScaled y₀ (k + 1) =
        syrMinusScaled y₀ k - (2 : ℝ) ^ (syrMinusValSum y₀ k) / (3 : ℝ) ^ (k + 1) := by
    intro k
    have hsum_succ : syrMinusValSum y₀ (k + 1) =
        syrMinusValSum y₀ k + syrMinusVal (syrMinusIter k y₀) := by
      simpa [syrMinusValSum, syrMinusIter] using syrMinusValSum_add y₀ k 1
    have hiter_succ : syrMinusIter (k + 1) y₀ = syrMinus (syrMinusIter k y₀) := by
      simpa [syrMinusIter] using syrMinusIter_add k 1 y₀
    have hyk_odd : syrMinusIter k y₀ % 2 = 1 := syrMinusIter_odd hy₀ k
    have hyk_pos : (0 : ℝ) < (syrMinusIter k y₀ : ℝ) := by exact_mod_cast (by omega : 0 < syrMinusIter k y₀)
    have hspecN : 2 ^ syrMinusVal (syrMinusIter k y₀) * syrMinus (syrMinusIter k y₀) =
        3 * syrMinusIter k y₀ - 1 := (syrMinus_spec hyk_odd).1
    have hspecR : (2 : ℝ) ^ syrMinusVal (syrMinusIter k y₀) * (syrMinus (syrMinusIter k y₀) : ℝ) =
        3 * (syrMinusIter k y₀ : ℝ) - 1 := by
      have h1 : 1 ≤ 3 * syrMinusIter k y₀ := by omega
      have hcast : ((3 * syrMinusIter k y₀ - 1 : ℕ) : ℝ) = 3 * (syrMinusIter k y₀ : ℝ) - 1 := by
        rw [Nat.cast_sub h1]; push_cast; ring
      rw [← hcast]
      exact_mod_cast hspecN
    have h3k_ne : (3 : ℝ) ^ k ≠ 0 := by positivity
    have hsub_eq : syrMinusScaled y₀ (k + 1) =
        syrMinusScaled y₀ k - (2 : ℝ) ^ (syrMinusValSum y₀ k) / (3 : ℝ) ^ (k + 1) := by
      unfold syrMinusScaled
      rw [hsum_succ, hiter_succ, pow_add, pow_succ]
      have hmul : (2 : ℝ) ^ syrMinusValSum y₀ k * (2 : ℝ) ^ syrMinusVal (syrMinusIter k y₀) /
          ((3 : ℝ) ^ k * 3) * (syrMinus (syrMinusIter k y₀) : ℝ) =
          (2 : ℝ) ^ syrMinusValSum y₀ k / ((3 : ℝ) ^ k * 3) *
            ((2 : ℝ) ^ syrMinusVal (syrMinusIter k y₀) * (syrMinus (syrMinusIter k y₀) : ℝ)) := by ring
      rw [hmul, hspecR]
      field_simp [h3k_ne]
    have hprod_eq : syrMinusScaled y₀ (k + 1) =
        syrMinusScaled y₀ k * (1 - 1 / (3 * (syrMinusIter k y₀ : ℝ))) := by
      rw [hsub_eq]
      unfold syrMinusScaled
      rw [pow_succ]
      field_simp [h3k_ne, hyk_pos.ne']
    exact ⟨hprod_eq, hsub_eq⟩
  have hprod : ∀ K : ℕ, syrMinusScaled y₀ K =
      (y₀ : ℝ) * ∏ j ∈ Finset.range K, (1 - 1 / (3 * (syrMinusIter j y₀ : ℝ))) := by
    intro K
    induction K with
    | zero => simp [syrMinusScaled, syrMinusValSum, syrMinusIter]
    | succ K ih => rw [(hstep K).1, ih, Finset.prod_range_succ, mul_assoc]
  have hsum : ∀ K : ℕ, syrMinusScaled y₀ K =
      (y₀ : ℝ) - ∑ j ∈ Finset.range K,
        (2 : ℝ) ^ (syrMinusValSum y₀ j) / (3 : ℝ) ^ (j + 1) := by
    intro K
    induction K with
    | zero => simp [syrMinusScaled, syrMinusValSum, syrMinusIter]
    | succ K ih => rw [(hstep K).2, ih, Finset.sum_range_succ]; ring
  have hpos : ∀ K : ℕ, 0 < syrMinusScaled y₀ K := by
    intro K
    unfold syrMinusScaled
    have hy_odd := syrMinusIter_odd hy₀ K
    have hy_pos : (0 : ℝ) < (syrMinusIter K y₀ : ℝ) := by exact_mod_cast (by omega : 0 < syrMinusIter K y₀)
    positivity
  have hanti : ∀ K : ℕ, syrMinusScaled y₀ (K + 1) < syrMinusScaled y₀ K := by
    intro K
    rw [(hstep K).2]
    have ht_pos : (0 : ℝ) < (2 : ℝ) ^ (syrMinusValSum y₀ K) / (3 : ℝ) ^ (K + 1) := by positivity
    linarith
  have hantitone : Antitone (syrMinusScaled y₀) :=
    (strictAnti_nat_of_succ_lt hanti).antitone
  have hbdd : BddBelow (Set.range (syrMinusScaled y₀)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨K, rfl⟩
    exact (hpos K).le
  refine ⟨fun K => ⟨hprod K, hsum K, hpos (K + 1), hanti K⟩, ?_⟩
  refine ⟨⨅ K, syrMinusScaled y₀ K, ?_, ?_, tendsto_atTop_ciInf hantitone hbdd⟩
  · exact le_ciInf fun K => (hpos K).le
  · have h0 : syrMinusScaled y₀ 0 = (y₀ : ℝ) := by
      simp [syrMinusScaled, syrMinusValSum, syrMinusIter]
    have h1_lt : syrMinusScaled y₀ 1 < (y₀ : ℝ) := by rw [← h0]; exact hanti 0
    exact lt_of_le_of_lt (ciInf_le hbdd 1) h1_lt

end Pillar1ProductSumAndMonotonicity

/-! ## Section 2: Pillar 2 — Exact Mahler-`3/2` Tail `T_K`, Exact `3n - 1` Shadow Recurrence, Strict `T_K > 1` Floor & Coupled `2`-Adic/Archimedean Obstructions -/

section Pillar2MahlerTailAndShadow

/-- Exact Archimedean Mahler-`3/2` tail `T_K(x₀) = (3^K / 2^{S_K}) · c_∞(x₀) - x_K`. -/
noncomputable def mahlerTail (x₀ K : ℕ) : ℝ :=
  (3 : ℝ) ^ K / (2 : ℝ) ^ (syrValSum x₀ K) * syrCInfty x₀ - (syrOdd x₀ K : ℝ)

/-- **Pillar 2.1 Flagship — Tail Series Identity & Exact `3n - 1` Shadow Recurrence:**
For EVERY odd `x₀` with `Summable (syrTerm x₀)` and EVERY `K : ℕ`:
1. The tail series `∑' r, 2^{S_{K + r} - S_K} / 3^{r + 1}` is summable and equals `mahlerTail x₀ K`.
2. **Exact `3n - 1` shadow recurrence:**
   `(2 : ℝ) ^ (syrVal (syrOdd x₀ K)) * mahlerTail x₀ (K + 1) = 3 * mahlerTail x₀ K - 1` AND
   `mahlerTail x₀ (K + 1) = (3 * mahlerTail x₀ K - 1) / (2 : ℝ) ^ (syrVal (syrOdd x₀ K))`.
3. **Pure homogeneous dual sum:**
   `(syrOdd x₀ K : ℝ) + mahlerTail x₀ K = (3 : ℝ) ^ K / (2 : ℝ) ^ (syrValSum x₀ K) * syrCInfty x₀`. -/
theorem mahler_tail_series_and_three_n_minus_one_recurrence {x₀ : ℕ} (hx₀ : x₀ % 2 = 1)
    (hsum : Summable (syrTerm x₀)) (K : ℕ) :
    Summable (fun r : ℕ =>
      (2 : ℝ) ^ (syrValSum x₀ (K + r) - syrValSum x₀ K) / (3 : ℝ) ^ (r + 1)) ∧
    mahlerTail x₀ K =
      ∑' r : ℕ, (2 : ℝ) ^ (syrValSum x₀ (K + r) - syrValSum x₀ K) / (3 : ℝ) ^ (r + 1) ∧
    (2 : ℝ) ^ (syrVal (syrOdd x₀ K)) * mahlerTail x₀ (K + 1) = 3 * mahlerTail x₀ K - 1 ∧
    mahlerTail x₀ (K + 1) =
      (3 * mahlerTail x₀ K - 1) / (2 : ℝ) ^ (syrVal (syrOdd x₀ K)) ∧
    (syrOdd x₀ K : ℝ) + mahlerTail x₀ K =
      (3 : ℝ) ^ K / (2 : ℝ) ^ (syrValSum x₀ K) * syrCInfty x₀ := by
  have hshift_sum : Summable (fun r : ℕ => syrTerm x₀ (r + K)) :=
    (summable_nat_add_iff K).mpr hsum
  have hscale_eq : ∀ r : ℕ,
      (3 : ℝ) ^ K / (2 : ℝ) ^ (syrValSum x₀ K) * syrTerm x₀ (r + K) =
      (2 : ℝ) ^ (syrValSum x₀ (K + r) - syrValSum x₀ K) / (3 : ℝ) ^ (r + 1) := by
    intro r
    unfold syrTerm
    have hcomm : r + K = K + r := by omega
    rw [hcomm]
    have hle : syrValSum x₀ K ≤ syrValSum x₀ (K + r) := syrValSum_mono_24c x₀ (by omega)
    have hpow2 : (2 : ℝ) ^ syrValSum x₀ (K + r) =
        (2 : ℝ) ^ syrValSum x₀ K * (2 : ℝ) ^ (syrValSum x₀ (K + r) - syrValSum x₀ K) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    have hpow3 : (3 : ℝ) ^ (K + r + 1) = (3 : ℝ) ^ K * (3 : ℝ) ^ (r + 1) := by
      rw [show K + r + 1 = K + (r + 1) by omega, pow_add]
    rw [hpow2, hpow3]
    have h2ne : (2 : ℝ) ^ syrValSum x₀ K ≠ 0 := by positivity
    have h3ne : (3 : ℝ) ^ K ≠ 0 := by positivity
    field_simp [h2ne, h3ne]
  have htail_summable : Summable (fun r : ℕ =>
      (2 : ℝ) ^ (syrValSum x₀ (K + r) - syrValSum x₀ K) / (3 : ℝ) ^ (r + 1)) := by
    have := hshift_sum.mul_left ((3 : ℝ) ^ K / (2 : ℝ) ^ (syrValSum x₀ K))
    exact this.congr hscale_eq
  have htail_eq : mahlerTail x₀ K =
      ∑' r : ℕ, (2 : ℝ) ^ (syrValSum x₀ (K + r) - syrValSum x₀ K) / (3 : ℝ) ^ (r + 1) := by
    have hsplit : ∑ j ∈ Finset.range K, syrTerm x₀ j + ∑' r : ℕ, syrTerm x₀ (r + K) =
        ∑' j : ℕ, syrTerm x₀ j :=
      hsum.sum_add_tsum_nat_add K
    have hdiff : syrCInfty x₀ - syrScaled x₀ K = ∑' r : ℕ, syrTerm x₀ (r + K) := by
      rw [(syr_scaled_product_eq_sum hx₀ K).2.2.1]
      unfold syrCInfty syrPartialSum
      linarith
    have hT_rew : mahlerTail x₀ K =
        (3 : ℝ) ^ K / (2 : ℝ) ^ (syrValSum x₀ K) * (syrCInfty x₀ - syrScaled x₀ K) := by
      unfold mahlerTail syrScaled
      have h2ne : (2 : ℝ) ^ syrValSum x₀ K ≠ 0 := by positivity
      have h3ne : (3 : ℝ) ^ K ≠ 0 := by positivity
      field_simp [h2ne, h3ne]
    rw [hT_rew, hdiff, ← tsum_mul_left]
    exact tsum_congr hscale_eq
  have hrec : (2 : ℝ) ^ (syrVal (syrOdd x₀ K)) * mahlerTail x₀ (K + 1) =
      3 * mahlerTail x₀ K - 1 := by
    unfold mahlerTail
    have hsum_succ : syrValSum x₀ (K + 1) = syrValSum x₀ K + syrVal (syrOdd x₀ K) :=
      syrCValSum_succ_24c 3 x₀ K
    have hodd_succ : syrOdd x₀ (K + 1) = syr (syrOdd x₀ K) :=
      syrCIter_succ_24c 3 K x₀
    have hspec : (2 : ℝ) ^ (syrVal (syrOdd x₀ K)) * (syr (syrOdd x₀ K) : ℝ) =
        3 * (syrOdd x₀ K : ℝ) + 1 := by
      exact_mod_cast (syrC_spec_24c (c := 3) (x := syrOdd x₀ K)).1
    rw [hsum_succ, hodd_succ, pow_add (2 : ℝ), pow_succ (3 : ℝ)]
    have h2ne1 : (2 : ℝ) ^ syrValSum x₀ K ≠ 0 := by positivity
    have h2ne2 : (2 : ℝ) ^ syrVal (syrOdd x₀ K) ≠ 0 := by positivity
    have hmul : (2 : ℝ) ^ syrVal (syrOdd x₀ K) *
        ((3 : ℝ) ^ K * 3 / ((2 : ℝ) ^ syrValSum x₀ K * (2 : ℝ) ^ syrVal (syrOdd x₀ K)) *
          syrCInfty x₀ - (syr (syrOdd x₀ K) : ℝ)) =
        3 * ((3 : ℝ) ^ K / (2 : ℝ) ^ syrValSum x₀ K * syrCInfty x₀) -
          (2 : ℝ) ^ syrVal (syrOdd x₀ K) * (syr (syrOdd x₀ K) : ℝ) := by
      field_simp [h2ne1, h2ne2]
    rw [hmul, hspec]
    ring
  have hrec_div : mahlerTail x₀ (K + 1) =
      (3 * mahlerTail x₀ K - 1) / (2 : ℝ) ^ (syrVal (syrOdd x₀ K)) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (syrVal (syrOdd x₀ K)) := by positivity
    rw [eq_div_iff h2pos.ne', mul_comm]
    exact hrec
  have hhom : (syrOdd x₀ K : ℝ) + mahlerTail x₀ K =
      (3 : ℝ) ^ K / (2 : ℝ) ^ (syrValSum x₀ K) * syrCInfty x₀ := by
    unfold mahlerTail; ring
  exact ⟨htail_summable, htail_eq, hrec, hrec_div, hhom⟩

/-- Exact `a = 1` run structure driven by `L = twoVal (x + 1)` on odd `x`:
`1 ≤ L`, `syrVal (syrIter j x) = 1` for `j < L - 1`, and `2 ≤ syrVal (syrIter (L - 1) x)`. -/
private theorem syr_one_run_exact {x : ℕ} (hx : x % 2 = 1) :
    let L := twoVal (x + 1)
    1 ≤ L ∧
    (∀ j : ℕ, j < L - 1 → syrVal (syrIter j x) = 1) ∧
    2 ≤ syrVal (syrIter (L - 1) x) := by
  have hrun : ∀ L : ℕ, 1 ≤ L → ∀ y : ℕ, y % 2 = 1 → twoVal (y + 1) = L →
      (∀ j : ℕ, j < L - 1 → syrVal (syrIter j y) = 1) ∧
      2 ≤ syrVal (syrIter (L - 1) y) := by
    intro L
    induction L with
    | zero => intro h; omega
    | succ L' ih =>
      intro _ y hy hval
      cases L' with
      | zero =>
        -- `twoVal (y + 1) = 1` ⇒ `y % 4 = 1` ⇒ `2 ≤ syrVal y`
        have hsp := twoVal_spec_24c (n := y + 1) (by omega)
        rw [hval] at hsp
        have hy4 : y % 4 = 1 := by omega
        refine ⟨fun j hj => by omega, ?_⟩
        simpa [syrIter, syrCIter] using (syracuse_val_mod_four_iff hy).2.2.2.2.1.mpr hy4
      | succ L'' =>
        -- `twoVal (y + 1) = L'' + 2 ≥ 2` ⇒ `y % 4 = 3` ⇒ `syrVal y = 1` and `twoVal (syr y + 1) = L'' + 1`
        have hsp := twoVal_spec_24c (n := y + 1) (by omega)
        rw [hval] at hsp
        have h4dvd : 4 ∣ y + 1 := by
          refine ⟨2 ^ L'' * ((y + 1) / 2 ^ (L'' + 2)), ?_⟩
          calc y + 1 = 2 ^ (L'' + 2) * ((y + 1) / 2 ^ (L'' + 2)) := hsp.1.symm
            _ = 4 * (2 ^ L'' * ((y + 1) / 2 ^ (L'' + 2))) := by rw [pow_add]; ring
        have hy4 : y % 4 = 3 := by omega
        have hv1 : syrVal y = 1 := (syracuse_val_mod_four_iff hy).2.2.2.1.mpr hy4
        have hsy_odd : syr y % 2 = 1 := (syracuse_val_mod_four_iff hy).2.2.1
        have h2sy : 2 * syr y = 3 * y + 1 := by
          simpa [hv1] using (syracuse_val_mod_four_iff hy).2.1
        have hsy_plus1 : 2 * (syr y + 1) = 3 * (y + 1) := by omega
        have hval_sy : twoVal (syr y + 1) = L'' + 1 := by
          have h3odd : (3 * ((y + 1) / 2 ^ (L'' + 2))) % 2 = 1 := by
            rw [Nat.mul_mod, hsp.2]
          have hfac : 2 ^ (L'' + 1) * (3 * ((y + 1) / 2 ^ (L'' + 2))) = syr y + 1 := by
            have h2eq : 2 * (2 ^ (L'' + 1) * (3 * ((y + 1) / 2 ^ (L'' + 2)))) =
                3 * (2 ^ (L'' + 2) * ((y + 1) / 2 ^ (L'' + 2))) := by
              rw [show L'' + 2 = (L'' + 1) + 1 by omega, pow_succ']; ring
            rw [hsp.1] at h2eq
            omega
          exact (twoVal_unique_24c h3odd hfac).1
        have hsub := ih (by omega) (syr y) hsy_odd hval_sy
        constructor
        · intro j hj
          cases j with
          | zero => simpa [syrIter, syrCIter] using hv1
          | succ j' =>
            have hj' : j' < (L'' + 1) - 1 := by omega
            simpa [syrIter, syrCIter] using hsub.1 j' hj'
        · simpa [syrIter, syrCIter] using hsub.2
  have hev : (x + 1) % 2 = 0 := by omega
  obtain ⟨m, hm⟩ : ∃ m, x + 1 = 2 * m := ⟨(x + 1) / 2, by omega⟩
  have hL_ge : 1 ≤ twoVal (x + 1) := by
    rw [hm, twoVal_two_mul_24c (by omega)]
    omega
  exact ⟨hL_ge, hrun (twoVal (x + 1)) hL_ge x hx rfl⟩

/-- **Pillar 2.2 Flagship — Exact Strict Mahler-`3/2` Floor (`1 < T_K`), Valuation-Run Floor & Upcoming-Valuation Floor:**
For EVERY odd `x₀` with `Summable (syrTerm x₀)` and EVERY `K : ℕ`:
1. `1 < mahlerTail x₀ K`,
2. `(syrOdd x₀ K : ℝ) + 1 < (3 : ℝ) ^ K / (2 : ℝ) ^ (syrValSum x₀ K) * syrCInfty x₀`,
3. Exact valuation-run floor: `1 + (2 / 3 : ℝ) ^ (twoVal (syrOdd x₀ K + 1)) < mahlerTail x₀ K`,
4. Upcoming-valuation floor: `((2 : ℝ) ^ (syrVal (syrOdd x₀ K)) + 1) / 3 < mahlerTail x₀ K`. -/
theorem divergent_mahler_tail_gt_one {x₀ : ℕ} (hx₀ : x₀ % 2 = 1)
    (hsum : Summable (syrTerm x₀)) (K : ℕ) :
    1 < mahlerTail x₀ K ∧
    (syrOdd x₀ K : ℝ) + 1 <
      (3 : ℝ) ^ K / (2 : ℝ) ^ (syrValSum x₀ K) * syrCInfty x₀ ∧
    1 + (2 / 3 : ℝ) ^ (twoVal (syrOdd x₀ K + 1)) < mahlerTail x₀ K ∧
    ((2 : ℝ) ^ (syrVal (syrOdd x₀ K)) + 1) / 3 < mahlerTail x₀ K := by
  -- Step 1: Prove `1 < mahlerTail x₀ M` for ALL `M : ℕ` directly from the tail series.
  have hgt1_all : ∀ M : ℕ, 1 < mahlerTail x₀ M := by
    intro M
    have hM := mahler_tail_series_and_three_n_minus_one_recurrence hx₀ hsum M
    have hxM_odd : syrOdd x₀ M % 2 = 1 := syrCIter_odd_24c (c := 3) hx₀ M
    have hrun := syr_one_run_exact hxM_odd
    set L := twoVal (syrOdd x₀ M + 1)
    have hL_ge : 1 ≤ L := hrun.1
    have hgeom_sum : Summable (fun r : ℕ => (2 : ℝ) ^ r / (3 : ℝ) ^ (r + 1)) := by
      have hrew : (fun r : ℕ => (2 : ℝ) ^ r / (3 : ℝ) ^ (r + 1)) =
          fun r : ℕ => (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ r := by
        ext r; rw [div_pow, pow_succ]; ring
      rw [hrew]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 3)
    have hgeom_val : (∑' r : ℕ, (2 : ℝ) ^ r / (3 : ℝ) ^ (r + 1)) = 1 := by
      have hrew : (fun r : ℕ => (2 : ℝ) ^ r / (3 : ℝ) ^ (r + 1)) =
          fun r : ℕ => (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ r := by
        ext r; rw [div_pow, pow_succ]; ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hterm_ge : ∀ r : ℕ,
        (2 : ℝ) ^ r / (3 : ℝ) ^ (r + 1) ≤
        (2 : ℝ) ^ (syrValSum x₀ (M + r) - syrValSum x₀ M) / (3 : ℝ) ^ (r + 1) := by
      intro r
      have hdiff_eq : syrValSum x₀ (M + r) - syrValSum x₀ M = syrValSum (syrOdd x₀ M) r := by
        change syrCValSum 3 x₀ (M + r) - syrCValSum 3 x₀ M = syrCValSum 3 (syrIter M x₀) r
        rw [syrCValSum_add_24c]
        exact Nat.add_sub_cancel_left _ _
      have hr_le : r ≤ syrValSum (syrOdd x₀ M) r :=
        syrCValSum_ge_K_24c (by decide) hxM_odd r
      rw [hdiff_eq]
      exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr_le) (by positivity)
    have hstrict_at_L :
        (2 : ℝ) ^ L / (3 : ℝ) ^ (L + 1) <
        (2 : ℝ) ^ (syrValSum x₀ (M + L) - syrValSum x₀ M) / (3 : ℝ) ^ (L + 1) := by
      have hdiff_eq : syrValSum x₀ (M + L) - syrValSum x₀ M = syrValSum (syrOdd x₀ M) L := by
        change syrCValSum 3 x₀ (M + L) - syrCValSum 3 x₀ M = syrCValSum 3 (syrIter M x₀) L
        rw [syrCValSum_add_24c]
        exact Nat.add_sub_cancel_left _ _
      rw [hdiff_eq]
      have hsplit : syrValSum (syrOdd x₀ M) L =
          syrValSum (syrOdd x₀ M) (L - 1) + syrVal (syrIter (L - 1) (syrOdd x₀ M)) := by
        have hL_eq : L = (L - 1) + 1 := by omega
        conv_lhs => rw [hL_eq]
        exact syrCValSum_succ_24c 3 (syrOdd x₀ M) (L - 1)
      have hpre : L - 1 ≤ syrValSum (syrOdd x₀ M) (L - 1) :=
        syrCValSum_ge_K_24c (by decide) hxM_odd (L - 1)
      have hv2 : 2 ≤ syrVal (syrIter (L - 1) (syrOdd x₀ M)) := hrun.2.2
      have hL_lt : L < syrValSum (syrOdd x₀ M) L := by omega
      exact div_lt_div_of_pos_right (pow_lt_pow_right₀ (by norm_num) hL_lt) (by positivity)
    rw [hM.2.1, ← hgeom_val]
    exact Summable.tsum_lt_tsum hterm_ge hstrict_at_L hgeom_sum hM.1
  -- Step 2: Deduce the sharp strict valuation-run floor `1 + (2/3)^L < T_K` via the `3n - 1` recurrence!
  have h1 : 1 < mahlerTail x₀ K := hgt1_all K
  have h2 : (syrOdd x₀ K : ℝ) + 1 <
      (3 : ℝ) ^ K / (2 : ℝ) ^ (syrValSum x₀ K) * syrCInfty x₀ := by
    have hhom := (mahler_tail_series_and_three_n_minus_one_recurrence hx₀ hsum K).2.2.2.2
    linarith
  have h4 : ((2 : ℝ) ^ (syrVal (syrOdd x₀ K)) + 1) / 3 < mahlerTail x₀ K := by
    have hrec := (mahler_tail_series_and_three_n_minus_one_recurrence hx₀ hsum K).2.2.1
    have hnext := hgt1_all (K + 1)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (syrVal (syrOdd x₀ K)) := by positivity
    nlinarith
  have h3 : 1 + (2 / 3 : ℝ) ^ (twoVal (syrOdd x₀ K + 1)) < mahlerTail x₀ K := by
    have hxK_odd : syrOdd x₀ K % 2 = 1 := syrCIter_odd_24c (c := 3) hx₀ K
    have hrun := syr_one_run_exact hxK_odd
    set L := twoVal (syrOdd x₀ K + 1)
    have hL_ge : 1 ≤ L := hrun.1
    -- Along the `L - 1` steps with `a = 1`, `T_{K + j} - 1 = (3 / 2)^j * (T_K - 1)`.
    have hclimb : ∀ j : ℕ, j ≤ L - 1 →
        mahlerTail x₀ (K + j) - 1 = (3 / 2 : ℝ) ^ j * (mahlerTail x₀ K - 1) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hj_lt : j < L - 1 := by omega
        have hv1 : syrVal (syrOdd x₀ (K + j)) = 1 := by
          have hiter : syrOdd x₀ (K + j) = syrIter j (syrOdd x₀ K) :=
            syrCIter_add_24c 3 K j x₀
          rw [hiter]
          exact hrun.2.1 j hj_lt
        have hrec := (mahler_tail_series_and_three_n_minus_one_recurrence hx₀ hsum (K + j)).2.2.1
        rw [hv1, pow_one] at hrec
        have hsub := ih (by omega)
        rw [show K + (j + 1) = (K + j) + 1 by omega, pow_succ]
        linarith
    have htop := hclimb (L - 1) le_rfl
    have hv_end : 2 ≤ syrVal (syrOdd x₀ (K + (L - 1))) := by
      have hiter : syrOdd x₀ (K + (L - 1)) = syrIter (L - 1) (syrOdd x₀ K) :=
        syrCIter_add_24c 3 K (L - 1) x₀
      rw [hiter]
      exact hrun.2.2
    have hrec_end :=
      (mahler_tail_series_and_three_n_minus_one_recurrence hx₀ hsum (K + (L - 1))).2.2.1
    have hnext_end := hgt1_all (K + (L - 1) + 1)
    have h2ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (syrVal (syrOdd x₀ (K + (L - 1)))) := by
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (syrVal (syrOdd x₀ (K + (L - 1)))) :=
        pow_le_pow_right₀ (by norm_num) hv_end
      linarith
    -- `3 * T_{K + L - 1} - 1 = 2^a * T_{K + L} > 2^a ≥ 4`, hence `T_{K + L - 1} - 1 > 2 / 3`!
    have htop_gt : (2 / 3 : ℝ) < mahlerTail x₀ (K + (L - 1)) - 1 := by nlinarith
    rw [htop] at htop_gt
    have hmul_pos : (0 : ℝ) < (2 / 3 : ℝ) ^ (L - 1) := by positivity
    have hinv : (2 / 3 : ℝ) ^ (L - 1) * (3 / 2 : ℝ) ^ (L - 1) = 1 := by
      rw [← mul_pow]; norm_num
    have hstep_mul := mul_lt_mul_of_pos_left htop_gt hmul_pos
    have hpow_L : (2 / 3 : ℝ) ^ (L - 1) * (2 / 3 : ℝ) = (2 / 3 : ℝ) ^ L := by
      rw [← pow_succ, Nat.sub_add_cancel hL_ge]
    rw [hpow_L, ← mul_assoc, hinv, one_mul] at hstep_mul
    linarith
  exact ⟨h1, h2, h3, h4⟩

/-- **Pillar 2.3 Flagship — Exact Simultaneous `2`-Adic & Archimedean Lock:**
For EVERY odd `x₀` with `Summable (syrTerm x₀)`:
1. Archimedean remainder identity & positivity:
   `0 < syrCInfty x₀ - x₀ - syrPartialSum x₀ K = (2^{S_K} / 3^K) · mahlerTail x₀ K`,
2. Archimedean convergence: `(2^{S_K} / 3^K) · mahlerTail x₀ K → 0` as `K → ∞`,
3. Exact `2`-adic integer divisibility: `2^{S_K} ∣ (3^K * x₀ + syrCarry x₀ K)` with exact quotient
   `syrOdd x₀ K`,
4. Exact rational partial-sum numerator: `syrPartialSum x₀ K = (syrCarry x₀ K : ℝ) / 3^K`. -/
theorem divergent_simultaneous_two_adic_archimedean_lock {x₀ : ℕ} (hx₀ : x₀ % 2 = 1)
    (hsum : Summable (syrTerm x₀)) :
    (∀ K : ℕ,
      0 < syrCInfty x₀ - (x₀ : ℝ) - syrPartialSum x₀ K ∧
      syrCInfty x₀ - (x₀ : ℝ) - syrPartialSum x₀ K =
        (2 : ℝ) ^ (syrValSum x₀ K) / (3 : ℝ) ^ K * mahlerTail x₀ K ∧
      2 ^ (syrValSum x₀ K) ∣ (3 ^ K * x₀ + syrCarry x₀ K) ∧
      2 ^ (syrValSum x₀ K) * syrOdd x₀ K = 3 ^ K * x₀ + syrCarry x₀ K ∧
      syrPartialSum x₀ K = (syrCarry x₀ K : ℝ) / (3 : ℝ) ^ K) ∧
    Tendsto (fun K : ℕ => (2 : ℝ) ^ (syrValSum x₀ K) / (3 : ℝ) ^ K * mahlerTail x₀ K)
      atTop (nhds 0) := by
  have hpoint : ∀ K : ℕ,
      0 < syrCInfty x₀ - (x₀ : ℝ) - syrPartialSum x₀ K ∧
      syrCInfty x₀ - (x₀ : ℝ) - syrPartialSum x₀ K =
        (2 : ℝ) ^ (syrValSum x₀ K) / (3 : ℝ) ^ K * mahlerTail x₀ K ∧
      2 ^ (syrValSum x₀ K) ∣ (3 ^ K * x₀ + syrCarry x₀ K) ∧
      2 ^ (syrValSum x₀ K) * syrOdd x₀ K = 3 ^ K * x₀ + syrCarry x₀ K ∧
      syrPartialSum x₀ K = (syrCarry x₀ K : ℝ) / (3 : ℝ) ^ K := by
    intro K
    have hps := syr_scaled_product_eq_sum hx₀ K
    have haff := (syracuse_affine_identity hx₀ K).1
    have hlt := ((divergent_c_infty_exists_iff hx₀).2.2.2 hsum).2.2 K
    have hpos : 0 < syrCInfty x₀ - (x₀ : ℝ) - syrPartialSum x₀ K := by
      rw [hps.2.2.1] at hlt; linarith
    have heq : syrCInfty x₀ - (x₀ : ℝ) - syrPartialSum x₀ K =
        (2 : ℝ) ^ (syrValSum x₀ K) / (3 : ℝ) ^ K * mahlerTail x₀ K := by
      have h1 : (x₀ : ℝ) + syrPartialSum x₀ K = syrScaled x₀ K := hps.2.2.1.symm
      have h2ne : (2 : ℝ) ^ syrValSum x₀ K ≠ 0 := by positivity
      have h3ne : (3 : ℝ) ^ K ≠ 0 := by positivity
      calc syrCInfty x₀ - (x₀ : ℝ) - syrPartialSum x₀ K
          = syrCInfty x₀ - ((x₀ : ℝ) + syrPartialSum x₀ K) := by ring
        _ = syrCInfty x₀ - syrScaled x₀ K := by rw [h1]
        _ = (2 : ℝ) ^ (syrValSum x₀ K) / (3 : ℝ) ^ K * mahlerTail x₀ K := by
            unfold syrScaled mahlerTail
            field_simp [h2ne, h3ne]
    have hdvd : 2 ^ (syrValSum x₀ K) ∣ (3 ^ K * x₀ + syrCarry x₀ K) :=
      ⟨syrOdd x₀ K, haff.symm⟩
    have hcar : syrPartialSum x₀ K = (syrCarry x₀ K : ℝ) / (3 : ℝ) ^ K := by
      linarith [hps.2.2.1, hps.2.2.2.1]
    exact ⟨hpos, heq, hdvd, haff, hcar⟩
  refine ⟨hpoint, ?_⟩
  have htend_scaled := ((divergent_c_infty_exists_iff hx₀).2.2.2 hsum).1
  have hfun : (fun K : ℕ => (2 : ℝ) ^ (syrValSum x₀ K) / (3 : ℝ) ^ K * mahlerTail x₀ K) =
      fun K : ℕ => syrCInfty x₀ - syrScaled x₀ K := by
    ext K
    rw [← (hpoint K).2.1, (syr_scaled_product_eq_sum hx₀ K).2.2.1]
    ring
  rw [hfun]
  simpa using (tendsto_const_nhds (x := syrCInfty x₀)).sub htend_scaled

/-- **Pillar 2.4 Flagship — Rational `c_∞` Forces Exponential `2`-Adic Denominator Explosion in the `3n - 1` Shadow:**
Suppose odd `x₀` has `Summable (syrTerm x₀)` and `syrCInfty x₀ = (p : ℝ) / (q : ℝ)` (`p q : ℕ`,
`0 < q`). Then:
1. For EVERY `K : ℕ`, `mahlerTail x₀ K` is an exact positive rational `r_K : ℚ` with
   `(r_K : ℝ) = mahlerTail x₀ K`,
2. **Exact `2`-adic denominator explosion:** for EVERY `K : ℕ` with `twoVal p < syrValSum x₀ K + twoVal q`
   (in particular for EVERY `K > twoVal p`!),
   `2 ^ (syrValSum x₀ K + twoVal q - twoVal p) ∣ r_K.den` AND `2 ^ (K - twoVal p) ≤ r_K.den`,
3. **No fixed denominator `D` past `twoVal p + twoVal D`:** for EVERY `D ≥ 1` and EVERY `K` with
   `twoVal p + twoVal D < syrValSum x₀ K`, there is NO integer `m : ℤ` with
   `(D : ℝ) * mahlerTail x₀ K = (m : ℝ)`. -/
theorem divergent_rational_c_infty_forces_unbounded_2adic_denom {x₀ p q : ℕ}
    (hx₀ : x₀ % 2 = 1) (hsum : Summable (syrTerm x₀)) (hq : 0 < q)
    (hrat : syrCInfty x₀ = (p : ℝ) / (q : ℝ)) :
    (∀ K : ℕ, ∃ r : ℚ,
      (r : ℝ) = mahlerTail x₀ K ∧
      (twoVal p < syrValSum x₀ K + twoVal q →
        2 ^ (syrValSum x₀ K + twoVal q - twoVal p) ∣ r.den ∧
        2 ^ (K - twoVal p) ≤ r.den)) ∧
    (∀ D K : ℕ, 0 < D → twoVal p + twoVal D < syrValSum x₀ K →
      ¬ ∃ m : ℤ, (D : ℝ) * mahlerTail x₀ K = (m : ℝ)) := by
  have hp_pos : 0 < p := by
    have hgt := ((divergent_c_infty_exists_iff hx₀).2.2.2 hsum).2.1
    rw [hrat] at hgt
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hx0_pos : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast (by omega : 0 < x₀)
    have hpR : (0 : ℝ) < (p : ℝ) := by
      have := (lt_div_iff₀ hqR).mp (lt_trans hx0_pos hgt)
      nlinarith
    exact_mod_cast hpR
  have hpart1 : ∀ K : ℕ, ∃ r : ℚ,
      (r : ℝ) = mahlerTail x₀ K ∧
      (twoVal p < syrValSum x₀ K + twoVal q →
        2 ^ (syrValSum x₀ K + twoVal q - twoVal p) ∣ r.den ∧
        2 ^ (K - twoVal p) ≤ r.den) := by
    intro K
    have hgt1 := (divergent_mahler_tail_gt_one hx₀ hsum K).1
    have hltN : q * 2 ^ syrValSum x₀ K * syrOdd x₀ K < p * 3 ^ K := by
      unfold mahlerTail at hgt1
      rw [hrat] at hgt1
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have h2R : (0 : ℝ) < (2 : ℝ) ^ syrValSum x₀ K := by positivity
      have hmul : (q : ℝ) * (2 : ℝ) ^ syrValSum x₀ K * (syrOdd x₀ K : ℝ) <
          (p : ℝ) * (3 : ℝ) ^ K := by
        have hpos : (0 : ℝ) < (q : ℝ) * (2 : ℝ) ^ syrValSum x₀ K := by positivity
        have hstep := mul_lt_mul_of_pos_left hgt1 hpos
        have hrhs : (q : ℝ) * (2 : ℝ) ^ syrValSum x₀ K *
            ((3 : ℝ) ^ K / (2 : ℝ) ^ syrValSum x₀ K * ((p : ℝ) / (q : ℝ)) -
              (syrOdd x₀ K : ℝ)) =
            (p : ℝ) * (3 : ℝ) ^ K - (q : ℝ) * (2 : ℝ) ^ syrValSum x₀ K * (syrOdd x₀ K : ℝ) := by
          field_simp [hqR.ne', h2R.ne']
        rw [hrhs] at hstep
        linarith
      exact_mod_cast hmul
    set NK : ℕ := p * 3 ^ K - q * 2 ^ syrValSum x₀ K * syrOdd x₀ K
    set DK : ℕ := q * 2 ^ syrValSum x₀ K
    have hNK_pos : 0 < NK := by
      have : DK * syrOdd x₀ K < p * 3 ^ K := hltN
      dsimp only [NK, DK] at this ⊢; omega
    have hDK_pos : 0 < DK := by positivity
    set r : ℚ := (NK : ℚ) / (DK : ℚ)
    have hr_cast : (r : ℝ) = mahlerTail x₀ K := by
      have hNK_R : (NK : ℝ) =
          (p : ℝ) * (3 : ℝ) ^ K - (q : ℝ) * (2 : ℝ) ^ syrValSum x₀ K * (syrOdd x₀ K : ℝ) := by
        dsimp only [NK]
        rw [Nat.cast_sub hltN.le]
        dsimp only [DK]
        push_cast; ring
      have hDK_R : (DK : ℝ) = (q : ℝ) * (2 : ℝ) ^ syrValSum x₀ K := by
        dsimp only [DK]; push_cast; ring
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have h2R : (0 : ℝ) < (2 : ℝ) ^ syrValSum x₀ K := by positivity
      calc (r : ℝ) = (NK : ℝ) / (DK : ℝ) := by dsimp only [r]; push_cast; rfl
        _ = ((p : ℝ) * (3 : ℝ) ^ K - (q : ℝ) * (2 : ℝ) ^ syrValSum x₀ K * (syrOdd x₀ K : ℝ)) /
              ((q : ℝ) * (2 : ℝ) ^ syrValSum x₀ K) := by rw [hNK_R, hDK_R]
        _ = mahlerTail x₀ K := by
            unfold mahlerTail; rw [hrat]; field_simp [hqR.ne', h2R.ne']
    refine ⟨r, hr_cast, ?_⟩
    intro hlt_v2
    -- Relate `r.num` and `r.den` to `NK` and `DK` in `ℕ`.
    have hr_pos : (0 : ℚ) < r := by dsimp only [r]; positivity
    have hnum_pos : (0 : ℤ) < r.num := Rat.num_pos.mpr hr_pos
    set u : ℕ := r.num.natAbs
    have hu_eq : (u : ℤ) = r.num := Int.natAbs_of_nonneg hnum_pos.le
    have hcrossQ : (u : ℚ) * (DK : ℚ) = (r.den : ℚ) * (NK : ℚ) := by
      have h1 : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
      have h2 : (r.num : ℚ) = (u : ℚ) := by exact_mod_cast hu_eq.symm
      rw [h2] at h1
      have hDKQ : (DK : ℚ) ≠ 0 := by exact_mod_cast hDK_pos.ne'
      have hdenQ : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
      have heq : (u : ℚ) / (r.den : ℚ) = (NK : ℚ) / (DK : ℚ) := h1
      field_simp [hdenQ, hDKQ] at heq
      linarith
    have hcross : u * DK = r.den * NK := by exact_mod_cast hcrossQ
    -- Exact `2`-adic valuation of `NK`: since `twoVal p < S_K + twoVal q`, `twoVal NK = twoVal p`!
    set vp := twoVal p
    set vq := twoVal q
    have hp_sp := twoVal_spec_24c hp_pos
    have hq_sp := twoVal_spec_24c hq
    have h2vp_dvd_p3 : 2 ^ vp ∣ p * 3 ^ K := by
      refine ⟨(p / 2 ^ vp) * 3 ^ K, ?_⟩
      calc p * 3 ^ K = (2 ^ vp * (p / 2 ^ vp)) * 3 ^ K := by rw [hp_sp.1]
        _ = 2 ^ vp * ((p / 2 ^ vp) * 3 ^ K) := by ring
    have h2S_dvd_DK : 2 ^ (syrValSum x₀ K + vq) ∣ DK := by
      refine ⟨q / 2 ^ vq, ?_⟩
      dsimp only [DK]
      calc q * 2 ^ syrValSum x₀ K = (2 ^ vq * (q / 2 ^ vq)) * 2 ^ syrValSum x₀ K := by rw [hq_sp.1]
        _ = 2 ^ (syrValSum x₀ K + vq) * (q / 2 ^ vq) := by rw [pow_add]; ring
    have h2vp1_dvd_sub : 2 ^ (vp + 1) ∣ q * 2 ^ syrValSum x₀ K * syrOdd x₀ K := by
      have h1 : 2 ^ (vp + 1) ∣ 2 ^ (syrValSum x₀ K + vq) := Nat.pow_dvd_pow 2 (by omega)
      exact dvd_mul_of_dvd_left (h1.trans h2S_dvd_DK) _
    have h2vp_dvd_sub : 2 ^ vp ∣ q * 2 ^ syrValSum x₀ K * syrOdd x₀ K :=
      (Nat.pow_dvd_pow 2 (by omega : vp ≤ vp + 1)).trans h2vp1_dvd_sub
    have h2vp_dvd_NK : 2 ^ vp ∣ NK := Nat.dvd_sub h2vp_dvd_p3 h2vp_dvd_sub
    obtain ⟨NK', hNK'⟩ := h2vp_dvd_NK
    have hNK'_odd : NK' % 2 = 1 := by
      by_contra hnot
      have h2dvd_NK' : 2 ∣ NK' := by omega
      obtain ⟨t, ht⟩ := h2dvd_NK'
      have h2vp1_NK : 2 ^ (vp + 1) ∣ NK := ⟨t, by rw [hNK', ht, pow_succ]; ring⟩
      have hadd : NK + q * 2 ^ syrValSum x₀ K * syrOdd x₀ K = p * 3 ^ K := by omega
      have h2vp1_p3 : 2 ^ (vp + 1) ∣ p * 3 ^ K := by
        rw [← hadd]; exact Nat.dvd_add h2vp1_NK h2vp1_dvd_sub
      obtain ⟨w, hw⟩ := h2vp1_p3
      have hrew : 2 ^ vp * (2 * w) = 2 ^ vp * ((p / 2 ^ vp) * 3 ^ K) := by
        calc 2 ^ vp * (2 * w) = 2 ^ (vp + 1) * w := by rw [pow_succ]; ring
          _ = p * 3 ^ K := hw.symm
          _ = (2 ^ vp * (p / 2 ^ vp)) * 3 ^ K := by rw [hp_sp.1]
          _ = 2 ^ vp * ((p / 2 ^ vp) * 3 ^ K) := by ring
      have heq_odd : 2 * w = (p / 2 ^ vp) * 3 ^ K :=
        Nat.eq_of_mul_eq_mul_left (by positivity) hrew
      have h3odd : (3 ^ K) % 2 = 1 := three_pow_odd_24c K
      have hprod_odd : ((p / 2 ^ vp) * 3 ^ K) % 2 = 1 := by
        rw [Nat.mul_mod, hp_sp.2, h3odd]
      omega
    -- Cancel `2^vp` from `2^(S_K + vq) ∣ r.den * NK = 2^vp * (r.den * NK')`.
    have h2S_dvd_rhs : 2 ^ (syrValSum x₀ K + vq) ∣ r.den * NK := by
      rw [← hcross]; exact dvd_mul_of_dvd_right h2S_dvd_DK u
    have h2diff_dvd_mul : 2 ^ (syrValSum x₀ K + vq - vp) ∣ r.den * NK' := by
      obtain ⟨m, hm⟩ := h2S_dvd_rhs
      refine ⟨m, ?_⟩
      have hpow_split : 2 ^ (syrValSum x₀ K + vq) = 2 ^ vp * 2 ^ (syrValSum x₀ K + vq - vp) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hNK', hpow_split] at hm
      have hrew : 2 ^ vp * (r.den * NK') = 2 ^ vp * (2 ^ (syrValSum x₀ K + vq - vp) * m) := by
        linarith
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hrew
    have hcop : Nat.Coprime (2 ^ (syrValSum x₀ K + vq - vp)) NK' :=
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hNK'_odd)).pow_left _
    have hdvd_den : 2 ^ (syrValSum x₀ K + vq - vp) ∣ r.den :=
      hcop.dvd_of_dvd_mul_right h2diff_dvd_mul
    have hle_den : 2 ^ (K - vp) ≤ r.den := by
      have hK_le : K ≤ syrValSum x₀ K := syrCValSum_ge_K_24c (by decide) hx₀ K
      have hpow_le : 2 ^ (K - vp) ≤ 2 ^ (syrValSum x₀ K + vq - vp) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact hpow_le.trans (Nat.le_of_dvd r.den_pos hdvd_den)
    exact ⟨hdvd_den, hle_den⟩
  refine ⟨hpart1, ?_⟩
  intro D K hD hS_gt
  rintro ⟨m, hm⟩
  obtain ⟨r, hr_cast, hr_dvd⟩ := hpart1 K
  have hlt_v2 : twoVal p < syrValSum x₀ K + twoVal q := by omega
  have hdvd_den : 2 ^ (syrValSum x₀ K + twoVal q - twoVal p) ∣ r.den := (hr_dvd hlt_v2).1
  -- `(D : ℚ) * r = m` implies `r.den ∣ D`!
  have hQ : (D : ℚ) * r = (m : ℚ) := by
    have hR : ((D : ℚ) * r : ℝ) = ((m : ℚ) : ℝ) := by
      push_cast; rw [hr_cast]; exact hm
    exact_mod_cast hR
  have hden_dvd_D : r.den ∣ D := by
    have h1 : (D : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) = (m : ℚ) := by rwa [Rat.num_div_den]
    have hdenQ : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    have hZ : (D : ℤ) * r.num = (m : ℤ) * (r.den : ℤ) := by
      have : (D : ℚ) * (r.num : ℚ) = (m : ℚ) * (r.den : ℚ) := by
        field_simp [hdenQ] at h1; linarith
      exact_mod_cast this
    have hdvdZ : (r.den : ℤ) ∣ (D : ℤ) * r.num := ⟨m, by linarith⟩
    have hnat_dvd : r.den ∣ D * r.num.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvdZ
      simpa [Int.natAbs_mul] using this
    exact r.reduced.symm.dvd_of_dvd_mul_right hnat_dvd
  have h2pow_dvd_D : 2 ^ (syrValSum x₀ K + twoVal q - twoVal p) ∣ D := hdvd_den.trans hden_dvd_D
  have hD_sp := twoVal_spec_24c hD
  have hpow_le_vD : twoVal D + 1 ≤ syrValSum x₀ K + twoVal q - twoVal p := by omega
  have h2vD1_dvd_D : 2 ^ (twoVal D + 1) ∣ D := (Nat.pow_dvd_pow 2 hpow_le_vD).trans h2pow_dvd_D
  obtain ⟨w, hw⟩ := h2vD1_dvd_D
  have hrew : 2 ^ twoVal D * (2 * w) = 2 ^ twoVal D * (D / 2 ^ twoVal D) := by
    calc 2 ^ twoVal D * (2 * w) = 2 ^ (twoVal D + 1) * w := by rw [pow_succ]; ring
      _ = D := hw.symm
      _ = 2 ^ twoVal D * (D / 2 ^ twoVal D) := hD_sp.1.symm
  have heq : 2 * w = D / 2 ^ twoVal D := Nat.eq_of_mul_eq_mul_left (by positivity) hrew
  omega

/-- **Pillar 2.5 Flagship — No Bounded-Denominator, Repeated-Value-Infinitely-Often, or Eventually Periodic Shadow:**
For EVERY odd `x₀` with `Summable (syrTerm x₀)` (WITHOUT assuming `c_∞ ∈ ℚ`!):
1. Any single repetition `mahlerTail x₀ K₁ = mahlerTail x₀ K₂` (`K₁ < K₂`) forces `c_∞ ∈ ℚ`.
2. For every fixed denominator `D ≥ 1`, `∃ K₀, ∀ K ≥ K₀, ¬ ∃ m : ℤ, D * mahlerTail x₀ K = m`
   (in particular `mahlerTail x₀ K` is an integer for at most finitely many `K`).
3. Every real value `t : ℝ` is attained by `mahlerTail x₀` at most finitely often
   (`∀ t : ℝ, ∃ K₀, ∀ K ≥ K₀, mahlerTail x₀ K ≠ t`).
4. `mahlerTail x₀` is NEVER eventually periodic.
5. `syrVal (syrOdd x₀ K)` is NEVER eventually periodic! -/
theorem divergent_no_bounded_denom_or_periodic_shadow {x₀ : ℕ} (hx₀ : x₀ % 2 = 1)
    (hsum : Summable (syrTerm x₀)) :
    (∀ K₁ K₂ : ℕ, K₁ < K₂ → mahlerTail x₀ K₁ = mahlerTail x₀ K₂ →
      ∃ p q : ℕ, 0 < q ∧ syrCInfty x₀ = (p : ℝ) / (q : ℝ)) ∧
    (∀ D : ℕ, 0 < D → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      ¬ ∃ m : ℤ, (D : ℝ) * mahlerTail x₀ K = (m : ℝ)) ∧
    (∀ t : ℝ, ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → mahlerTail x₀ K ≠ t) ∧
    (¬ ∃ P K₀ : ℕ, 0 < P ∧ ∀ K : ℕ, K₀ ≤ K → mahlerTail x₀ (K + P) = mahlerTail x₀ K) ∧
    (¬ ∃ P K₀ : ℕ, 0 < P ∧ ∀ K : ℕ, K₀ ≤ K →
      syrVal (syrOdd x₀ (K + P)) = syrVal (syrOdd x₀ K)) := by
  have hrep_rat : ∀ K₁ K₂ : ℕ, K₁ < K₂ → mahlerTail x₀ K₁ = mahlerTail x₀ K₂ →
      ∃ p q : ℕ, 0 < q ∧ syrCInfty x₀ = (p : ℝ) / (q : ℝ) := by
    intro K₁ K₂ hlt heq
    unfold mahlerTail at heq
    have hcoeff_ne :
        (3 : ℝ) ^ K₂ / (2 : ℝ) ^ syrValSum x₀ K₂ -
          (3 : ℝ) ^ K₁ / (2 : ℝ) ^ syrValSum x₀ K₁ ≠ 0 := by
      intro h0
      have h2ne1 : (2 : ℝ) ^ syrValSum x₀ K₁ ≠ 0 := by positivity
      have h2ne2 : (2 : ℝ) ^ syrValSum x₀ K₂ ≠ 0 := by positivity
      have hcrossR : (3 : ℝ) ^ K₂ * (2 : ℝ) ^ syrValSum x₀ K₁ =
          (3 : ℝ) ^ K₁ * (2 : ℝ) ^ syrValSum x₀ K₂ := by
        have h1 : (3 : ℝ) ^ K₂ / (2 : ℝ) ^ syrValSum x₀ K₂ =
            (3 : ℝ) ^ K₁ / (2 : ℝ) ^ syrValSum x₀ K₁ := sub_eq_zero.mp h0
        field_simp [h2ne1, h2ne2] at h1
        linarith
      have hcrossN : 3 ^ K₂ * 2 ^ syrValSum x₀ K₁ = 3 ^ K₁ * 2 ^ syrValSum x₀ K₂ := by
        exact_mod_cast hcrossR
      have hS_le : syrValSum x₀ K₁ ≤ syrValSum x₀ K₂ := syrValSum_mono_24c x₀ hlt.le
      have h3_split : 3 ^ K₂ = 3 ^ K₁ * 3 ^ (K₂ - K₁) := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      have h2_split : 2 ^ syrValSum x₀ K₂ =
          2 ^ syrValSum x₀ K₁ * 2 ^ (syrValSum x₀ K₂ - syrValSum x₀ K₁) := by
        rw [← pow_add, Nat.add_sub_cancel' hS_le]
      rw [h3_split, h2_split] at hcrossN
      have hcan : 3 ^ (K₂ - K₁) = 2 ^ (syrValSum x₀ K₂ - syrValSum x₀ K₁) := by
        have h1 : (3 ^ K₁ * 2 ^ syrValSum x₀ K₁) * 3 ^ (K₂ - K₁) =
            (3 ^ K₁ * 2 ^ syrValSum x₀ K₁) * 2 ^ (syrValSum x₀ K₂ - syrValSum x₀ K₁) := by
          linarith
        exact Nat.eq_of_mul_eq_mul_left (by positivity) h1
      have h3odd : (3 ^ (K₂ - K₁)) % 2 = 1 := by
        induction (K₂ - K₁) with
        | zero => rfl
        | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
      have hS_lt : syrValSum x₀ K₁ < syrValSum x₀ K₂ := by
        obtain ⟨d, hd⟩ : ∃ d, K₂ = K₁ + (d + 1) := ⟨K₂ - K₁ - 1, by omega⟩
        rw [hd]
        change syrCValSum 3 x₀ K₁ < syrCValSum 3 x₀ (K₁ + (d + 1))
        rw [syrCValSum_add_24c]
        have hge := syrCValSum_ge_K_24c (c := 3) (by decide) (syrCIter_odd_24c (c := 3) hx₀ K₁) (d + 1)
        omega
      have h2ev : (2 ^ (syrValSum x₀ K₂ - syrValSum x₀ K₁)) % 2 = 0 := by
        rw [show syrValSum x₀ K₂ - syrValSum x₀ K₁ =
          (syrValSum x₀ K₂ - syrValSum x₀ K₁ - 1) + 1 by omega, pow_succ]
        omega
      omega
    have hc_eq : syrCInfty x₀ =
        ((syrOdd x₀ K₂ : ℝ) - (syrOdd x₀ K₁ : ℝ)) /
          ((3 : ℝ) ^ K₂ / (2 : ℝ) ^ syrValSum x₀ K₂ -
            (3 : ℝ) ^ K₁ / (2 : ℝ) ^ syrValSum x₀ K₁) := by
      rw [eq_div_iff hcoeff_ne]
      linarith
    -- Express the RHS as a positive rational `p / q` (`p, q : ℕ`, `0 < q`).
    set rQ : ℚ :=
      ((syrOdd x₀ K₂ : ℚ) - (syrOdd x₀ K₁ : ℚ)) /
        ((3 : ℚ) ^ K₂ / (2 : ℚ) ^ syrValSum x₀ K₂ -
          (3 : ℚ) ^ K₁ / (2 : ℚ) ^ syrValSum x₀ K₁)
    have hrQ_cast : (rQ : ℝ) = syrCInfty x₀ := by
      rw [hc_eq]; dsimp only [rQ]; push_cast; rfl
    have hrQ_pos : (0 : ℚ) < rQ := by
      have hgt := ((divergent_c_infty_exists_iff hx₀).2.2.2 hsum).2.1
      have hposR : (0 : ℝ) < (rQ : ℝ) := by
        rw [hrQ_cast]
        have hx0_pos : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast (by omega : 0 < x₀)
        linarith
      exact_mod_cast hposR
    have hnum_pos : (0 : ℤ) < rQ.num := Rat.num_pos.mpr hrQ_pos
    refine ⟨rQ.num.natAbs, rQ.den, rQ.den_pos, ?_⟩
    rw [← hrQ_cast]
    have h1 : (rQ : ℝ) = (rQ.num : ℝ) / (rQ.den : ℝ) := by
      exact_mod_cast (Rat.num_div_den rQ).symm
    rw [h1]
    have h2 : (rQ.num.natAbs : ℝ) = (rQ.num : ℝ) := by
      have hZ : (rQ.num.natAbs : ℤ) = rQ.num := Int.natAbs_of_nonneg hnum_pos.le
      simpa using congrArg (Int.cast : ℤ → ℝ) hZ
    rw [h2]
  have hno_fixed_D : ∀ D : ℕ, 0 < D → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      ¬ ∃ m : ℤ, (D : ℝ) * mahlerTail x₀ K = (m : ℝ) := by
    intro D hD
    by_cases hex : ∃ K₁ : ℕ, ∃ m₁ : ℤ, (D : ℝ) * mahlerTail x₀ K₁ = (m₁ : ℝ)
    · rcases hex with ⟨K₁, m₁, hm₁⟩
      -- One hit at `K₁` forces `c_∞ ∈ ℚ`!
      have hm₁_pos : 0 < m₁ := by
        have hT := (divergent_mahler_tail_gt_one hx₀ hsum K₁).1
        have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
        have hmR : (0 : ℝ) < (m₁ : ℝ) := by nlinarith
        exact_mod_cast hmR
      set p : ℕ := 2 ^ syrValSum x₀ K₁ * (D * syrOdd x₀ K₁ + m₁.natAbs)
      set q : ℕ := D * 3 ^ K₁
      have hq_pos : 0 < q := by positivity
      have hrat : syrCInfty x₀ = (p : ℝ) / (q : ℝ) := by
        have hhom := (mahler_tail_series_and_three_n_minus_one_recurrence hx₀ hsum K₁).2.2.2.2
        have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
        have h2ne : (2 : ℝ) ^ syrValSum x₀ K₁ ≠ 0 := by positivity
        have h3ne : (3 : ℝ) ^ K₁ ≠ 0 := by positivity
        have hm1_cast : (m₁.natAbs : ℝ) = (m₁ : ℝ) := by
          have hZ : (m₁.natAbs : ℤ) = m₁ := Int.natAbs_of_nonneg hm₁_pos.le
          simpa using congrArg (Int.cast : ℤ → ℝ) hZ
        dsimp only [p, q]
        push_cast
        rw [hm1_cast, ← hm₁]
        field_simp [hDR, h2ne, h3ne]
        have hhom' : (2 : ℝ) ^ syrValSum x₀ K₁ * ((syrOdd x₀ K₁ : ℝ) + mahlerTail x₀ K₁) =
            (3 : ℝ) ^ K₁ * syrCInfty x₀ := by
          rw [hhom]; field_simp [h2ne]
        nlinarith
      refine ⟨twoVal p + twoVal D + 1, fun K hK => ?_⟩
      have hSK : K ≤ syrValSum x₀ K := syrCValSum_ge_K_24c (by decide) hx₀ K
      exact (divergent_rational_c_infty_forces_unbounded_2adic_denom hx₀ hsum hq_pos hrat).2
        D K hD (by omega)
    · push Not at hex
      exact ⟨0, fun K _ ⟨m, hm⟩ => hex K m hm⟩
  have hfinite_hit : ∀ t : ℝ, ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → mahlerTail x₀ K ≠ t := by
    intro t
    by_cases h1 : ∃ K₁ : ℕ, mahlerTail x₀ K₁ = t
    · rcases h1 with ⟨K₁, hK₁⟩
      by_cases h2 : ∃ K₂ : ℕ, K₁ < K₂ ∧ mahlerTail x₀ K₂ = t
      · rcases h2 with ⟨K₂, hlt, hK₂⟩
        obtain ⟨p, q, hq, hrat⟩ := hrep_rat K₁ K₂ hlt (hK₁.trans hK₂.symm)
        obtain ⟨r₁, hr₁_cast, _⟩ :=
          (divergent_rational_c_infty_forces_unbounded_2adic_denom hx₀ hsum hq hrat).1 K₁
        obtain ⟨K₀, hK₀⟩ := hno_fixed_D r₁.den r₁.den_pos
        refine ⟨K₀, fun K hK hKt => ?_⟩
        refine hK₀ K hK ⟨r₁.num, ?_⟩
        rw [hKt, ← hK₁, ← hr₁_cast]
        have h1Q : (r₁.den : ℚ) * r₁ = (r₁.num : ℚ) := by
          have hdenQ : (r₁.den : ℚ) ≠ 0 := by exact_mod_cast r₁.den_nz
          calc (r₁.den : ℚ) * r₁ = (r₁.den : ℚ) * ((r₁.num : ℚ) / (r₁.den : ℚ)) := by
                rw [Rat.num_div_den]
            _ = (r₁.num : ℚ) := by field_simp [hdenQ]
        exact_mod_cast h1Q
      · push Not at h2
        exact ⟨K₁ + 1, fun K hK => h2 K (by omega)⟩
    · push Not at h1
      exact ⟨0, fun K _ => h1 K⟩
  have hno_per_T : ¬ ∃ P K₀ : ℕ, 0 < P ∧ ∀ K : ℕ, K₀ ≤ K →
      mahlerTail x₀ (K + P) = mahlerTail x₀ K := by
    rintro ⟨P, K₀, hP, hper⟩
    have hiter_per : ∀ m : ℕ, mahlerTail x₀ (K₀ + m * P) = mahlerTail x₀ K₀ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show K₀ + (m + 1) * P = (K₀ + m * P) + P by ring, hper (K₀ + m * P) (by omega), ih]
    obtain ⟨K₁, hK₁⟩ := hfinite_hit (mahlerTail x₀ K₀)
    have hge : K₁ ≤ K₀ + K₁ * P := by nlinarith
    exact hK₁ (K₀ + K₁ * P) hge (hiter_per K₁)
  have hno_per_a : ¬ ∃ P K₀ : ℕ, 0 < P ∧ ∀ K : ℕ, K₀ ≤ K →
      syrVal (syrOdd x₀ (K + P)) = syrVal (syrOdd x₀ K) := by
    rintro ⟨P, K₀, hP, hper⟩
    refine hno_per_T ⟨P, K₀, hP, ?_⟩
    intro K hK
    have hdiff_eq : ∀ r : ℕ,
        syrValSum x₀ ((K + P) + r) - syrValSum x₀ (K + P) =
        syrValSum x₀ (K + r) - syrValSum x₀ K := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have h1 : syrValSum x₀ ((K + P) + (r + 1)) =
            syrValSum x₀ ((K + P) + r) + syrVal (syrOdd x₀ ((K + P) + r)) :=
          syrCValSum_succ_24c 3 x₀ ((K + P) + r)
        have h2 : syrValSum x₀ (K + (r + 1)) =
            syrValSum x₀ (K + r) + syrVal (syrOdd x₀ (K + r)) :=
          syrCValSum_succ_24c 3 x₀ (K + r)
        have ha : syrVal (syrOdd x₀ ((K + P) + r)) = syrVal (syrOdd x₀ (K + r)) := by
          rw [show (K + P) + r = (K + r) + P by omega]
          exact hper (K + r) (by omega)
        have hm1 : syrValSum x₀ (K + P) ≤ syrValSum x₀ ((K + P) + r) :=
          syrValSum_mono_24c x₀ (by omega)
        have hm2 : syrValSum x₀ K ≤ syrValSum x₀ (K + r) :=
          syrValSum_mono_24c x₀ (by omega)
        omega
    rw [(mahler_tail_series_and_three_n_minus_one_recurrence hx₀ hsum (K + P)).2.1,
        (mahler_tail_series_and_three_n_minus_one_recurrence hx₀ hsum K).2.1]
    exact tsum_congr fun r => by rw [hdiff_eq r]
  exact ⟨hrep_rat, hno_fixed_D, hfinite_hit, hno_per_T, hno_per_a⟩

/-- **Pillar 2.6 Flagship — Exact `a = 1` Run Law & Bounce-Back Obstruction (`T_K ↛ 1`):**
For EVERY odd `x₀` with `Summable (syrTerm x₀)`:
1. For every `K : ℕ`, letting `L := twoVal (syrOdd x₀ K + 1)`:
   - `1 ≤ L`,
   - `∀ j < L - 1, syrVal (syrOdd x₀ (K + j)) = 1`,
   - `2 ≤ syrVal (syrOdd x₀ (K + (L - 1)))`,
   - `mahlerTail x₀ (K + (L - 1)) - 1 = (3 / 2 : ℝ) ^ (L - 1) * (mahlerTail x₀ K - 1)`,
   - Uniform bounce-back: `(5 / 3 : ℝ) < mahlerTail x₀ (K + (L - 1))`.
2. Quantitative near-`1` dip obstruction: if `mahlerTail x₀ K < 1 + (2 / 3 : ℝ) ^ M`, then
   `M < twoVal (syrOdd x₀ K + 1)`, hence `2 ^ (M + 1) ∣ (syrOdd x₀ K + 1)` and `2 ^ (M + 1) ≤ syrOdd x₀ K + 1`.
3. Non-convergence to `1`: `¬ Tendsto (mahlerTail x₀) atTop (nhds 1)`! -/
theorem divergent_no_monotone_a1_dominance {x₀ : ℕ} (hx₀ : x₀ % 2 = 1)
    (hsum : Summable (syrTerm x₀)) :
    (∀ K : ℕ,
      let L := twoVal (syrOdd x₀ K + 1)
      1 ≤ L ∧
      (∀ j : ℕ, j < L - 1 → syrVal (syrOdd x₀ (K + j)) = 1) ∧
      2 ≤ syrVal (syrOdd x₀ (K + (L - 1))) ∧
      mahlerTail x₀ (K + (L - 1)) - 1 = (3 / 2 : ℝ) ^ (L - 1) * (mahlerTail x₀ K - 1) ∧
      (5 / 3 : ℝ) < mahlerTail x₀ (K + (L - 1))) ∧
    (∀ K M : ℕ, mahlerTail x₀ K < 1 + (2 / 3 : ℝ) ^ M →
      M < twoVal (syrOdd x₀ K + 1) ∧
      2 ^ (M + 1) ∣ (syrOdd x₀ K + 1) ∧
      2 ^ (M + 1) ≤ syrOdd x₀ K + 1) ∧
    (¬ Tendsto (mahlerTail x₀) atTop (nhds 1)) := by
  have hpart1 : ∀ K : ℕ,
      let L := twoVal (syrOdd x₀ K + 1)
      1 ≤ L ∧
      (∀ j : ℕ, j < L - 1 → syrVal (syrOdd x₀ (K + j)) = 1) ∧
      2 ≤ syrVal (syrOdd x₀ (K + (L - 1))) ∧
      mahlerTail x₀ (K + (L - 1)) - 1 = (3 / 2 : ℝ) ^ (L - 1) * (mahlerTail x₀ K - 1) ∧
      (5 / 3 : ℝ) < mahlerTail x₀ (K + (L - 1)) := by
    intro K
    have hxK_odd : syrOdd x₀ K % 2 = 1 := syrCIter_odd_24c (c := 3) hx₀ K
    have hrun := syr_one_run_exact hxK_odd
    set L := twoVal (syrOdd x₀ K + 1)
    have hall1 : ∀ j : ℕ, j < L - 1 → syrVal (syrOdd x₀ (K + j)) = 1 := by
      intro j hj
      have hiter : syrOdd x₀ (K + j) = syrIter j (syrOdd x₀ K) := syrCIter_add_24c 3 K j x₀
      rw [hiter]
      exact hrun.2.1 j hj
    have hv_end : 2 ≤ syrVal (syrOdd x₀ (K + (L - 1))) := by
      have hiter : syrOdd x₀ (K + (L - 1)) = syrIter (L - 1) (syrOdd x₀ K) :=
        syrCIter_add_24c 3 K (L - 1) x₀
      rw [hiter]
      exact hrun.2.2
    have hclimb : ∀ j : ℕ, j ≤ L - 1 →
        mahlerTail x₀ (K + j) - 1 = (3 / 2 : ℝ) ^ j * (mahlerTail x₀ K - 1) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hv1 := hall1 j (by omega)
        have hrec := (mahler_tail_series_and_three_n_minus_one_recurrence hx₀ hsum (K + j)).2.2.1
        rw [hv1, pow_one] at hrec
        have hsub := ih (by omega)
        rw [show K + (j + 1) = (K + j) + 1 by omega, pow_succ]
        linarith
    have hbounce : (5 / 3 : ℝ) < mahlerTail x₀ (K + (L - 1)) := by
      have h4 := (divergent_mahler_tail_gt_one hx₀ hsum (K + (L - 1))).2.2.2
      have h2ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (syrVal (syrOdd x₀ (K + (L - 1)))) := by
        have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (syrVal (syrOdd x₀ (K + (L - 1)))) :=
          pow_le_pow_right₀ (by norm_num) hv_end
        linarith
      linarith
    exact ⟨hrun.1, hall1, hv_end, hclimb (L - 1) le_rfl, hbounce⟩
  have hpart2 : ∀ K M : ℕ, mahlerTail x₀ K < 1 + (2 / 3 : ℝ) ^ M →
      M < twoVal (syrOdd x₀ K + 1) ∧
      2 ^ (M + 1) ∣ (syrOdd x₀ K + 1) ∧
      2 ^ (M + 1) ≤ syrOdd x₀ K + 1 := by
    intro K M hdip
    have hfloor := (divergent_mahler_tail_gt_one hx₀ hsum K).2.2.1
    have hpow_lt : (2 / 3 : ℝ) ^ (twoVal (syrOdd x₀ K + 1)) < (2 / 3 : ℝ) ^ M := by linarith
    have hM_lt : M < twoVal (syrOdd x₀ K + 1) := by
      by_contra hle
      push Not at hle
      have hge := pow_le_pow_of_le_one (a := (2 / 3 : ℝ)) (by norm_num) (by norm_num) hle
      linarith
    have hsp := twoVal_spec_24c (n := syrOdd x₀ K + 1) (by omega)
    have hdvd : 2 ^ (M + 1) ∣ (syrOdd x₀ K + 1) := by
      have h1 : 2 ^ (M + 1) ∣ 2 ^ twoVal (syrOdd x₀ K + 1) := Nat.pow_dvd_pow 2 (by omega)
      exact h1.trans ⟨(syrOdd x₀ K + 1) / 2 ^ twoVal (syrOdd x₀ K + 1), hsp.1.symm⟩
    exact ⟨hM_lt, hdvd, Nat.le_of_dvd (by omega) hdvd⟩
  have hpart3 : ¬ Tendsto (mahlerTail x₀) atTop (nhds 1) := by
    intro htend
    have hev := (Metric.tendsto_atTop.mp htend) (1 / 2 : ℝ) (by norm_num)
    rcases hev with ⟨K₀, hK₀⟩
    have hbounce := (hpart1 K₀).2.2.2.2
    have hdist := hK₀ (K₀ + (twoVal (syrOdd x₀ K₀ + 1) - 1)) (by omega)
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  exact ⟨hpart1, hpart2, hpart3⟩

end Pillar2MahlerTailAndShadow

/-! ## Section 3: Pillar 3 — Universal Divergent-Orbit Drift (`lim sup S_K / K ≤ log₂ 3`), `2`-Adic Box-Counting Dimension `≤ 21/22 < 1`, `3n + 1` vs `5n + 1` Separation, & Honest Mahler Wall -/

section Pillar3DivergenceDriftAndSeparation

/-- A positive orbit on frozen `Collatz.iter` is divergent iff it is unbounded. -/
def IsDivergentOrbit (n : ℕ) : Prop :=
  ∀ B : ℕ, ∃ k : ℕ, B < Collatz.iter k n

/-- Scaled `5n + 1` Syracuse sequence `(2^{S_K^{(5)}} / 5^K) · x_K^{(5)}`. -/
noncomputable def syr5Scaled (x₀ K : ℕ) : ℝ :=
  (2 : ℝ) ^ (syr5ValSum x₀ K) / (5 : ℝ) ^ K * (syr5Iter K x₀ : ℝ)

/-- `j`-th additive increment `2^{S_j^{(5)}} / 5^{j + 1}` in `syr5Scaled`. -/
noncomputable def syr5Term (x₀ j : ℕ) : ℝ :=
  (2 : ℝ) ^ (syr5ValSum x₀ j) / (5 : ℝ) ^ (j + 1)

/-- Concrete aperiodic sub-`log₂ 3` valuation sequence used in `wave24c_honest_wall`:
`aperSeq k = 2` when `k` is an even non-square, and `1` otherwise. -/
def aperSeq (k : ℕ) : ℕ :=
  if k % 2 = 0 ∧ Nat.sqrt k * Nat.sqrt k ≠ k then 2 else 1

/-- Partial sum of `aperSeq`. -/
def aperSum (K : ℕ) : ℕ :=
  ∑ j ∈ Finset.range K, aperSeq j

/-- Formal Mahler-`3/2` tail series of `aperSeq`. -/
noncomputable def aperTail (K : ℕ) : ℝ :=
  ∑' r : ℕ, (2 : ℝ) ^ (aperSum (K + r) - aperSum K) / (3 : ℝ) ^ (r + 1)

/-- Between `syrOdd x₀ K` and `syrOdd x₀ (K + 1)`, every intermediate `Collatz.iter` value is
bounded by `3 * syrOdd x₀ K + 1`. -/
private theorem collatz_iter_from_odd_bound {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) (k : ℕ) :
    ∃ K : ℕ, Collatz.iter k x₀ ≤ 3 * syrOdd x₀ K + 1 := by
  suffices h : ∀ n : ℕ, ∀ t : ℕ, t ≤ syrValSum x₀ n + n →
      ∃ K : ℕ, Collatz.iter t x₀ ≤ 3 * syrOdd x₀ K + 1 by
    exact h k k (by omega)
  intro n
  induction n with
  | zero =>
    intro t ht
    have ht0 : t = 0 := by simp [syrValSum, syrCValSum] at ht; omega
    refine ⟨0, ?_⟩
    simp [ht0, Collatz.iter, syrOdd, syrIter, syrCIter]; omega
  | succ n ih =>
    intro t ht
    by_cases hle : t ≤ syrValSum x₀ n + n
    · exact ih t hle
    · refine ⟨n, ?_⟩
      let t₀ := syrValSum x₀ n + n
      have ht_ge : t₀ ≤ t := by omega
      have hadd_sum : syrValSum x₀ (n + 1) = syrValSum x₀ n + syrVal (syrOdd x₀ n) :=
        syrCValSum_succ_24c 3 x₀ n
      have hdt_le : t - t₀ ≤ syrVal (syrOdd x₀ n) + 1 := by dsimp only [t₀]; omega
      have hiter_t : Collatz.iter t x₀ = Collatz.iter (t - t₀) (syrOdd x₀ n) := by
        have hanch := (syracuse_affine_identity hx₀ n).2.2
        conv_lhs => rw [show t = t₀ + (t - t₀) by omega]
        rw [iter_add_24c, ← hanch]
      rw [hiter_t]
      exact syr_step_interm_le_24c (syrCIter_odd_24c (c := 3) hx₀ n) hdt_le

/-- If `syrOdd x₀ K₁ = syrOdd x₀ K₂` with `K₁ < K₂`, then `syrOdd x₀` is bounded. -/
private theorem syrOdd_bdd_of_repeat {x₀ K₁ K₂ : ℕ} (hlt : K₁ < K₂)
    (hrep : syrOdd x₀ K₁ = syrOdd x₀ K₂) :
    ∃ M : ℕ, ∀ K : ℕ, syrOdd x₀ K ≤ M := by
  set P := K₂ - K₁
  have hP : 0 < P := by omega
  have hper : ∀ K : ℕ, K₁ ≤ K → syrOdd x₀ (K + P) = syrOdd x₀ K := by
    intro K hK
    have h1 : syrOdd x₀ (K + P) = syrIter (K - K₁) (syrOdd x₀ K₂) := by
      conv_lhs => rw [show K + P = K₂ + (K - K₁) by omega]
      exact syrCIter_add_24c 3 K₂ (K - K₁) x₀
    have h2 : syrOdd x₀ K = syrIter (K - K₁) (syrOdd x₀ K₁) := by
      conv_lhs => rw [show K = K₁ + (K - K₁) by omega]
      exact syrCIter_add_24c 3 K₁ (K - K₁) x₀
    rw [h1, ← hrep, ← h2]
  have hred : ∀ K : ℕ, ∃ j < K₂, syrOdd x₀ K = syrOdd x₀ j := by
    intro K
    induction K using Nat.strongRecOn with
    | ind K ih =>
      by_cases hlt2 : K < K₂
      · exact ⟨K, hlt2, rfl⟩
      · obtain ⟨j, hj, hjeq⟩ := ih (K - P) (by omega)
        refine ⟨j, hj, ?_⟩
        rw [← hjeq, ← hper (K - P) (by omega), Nat.sub_add_cancel (by omega)]
  set M := (Finset.range K₂).sup (fun j => syrOdd x₀ j)
  refine ⟨M, fun K => ?_⟩
  obtain ⟨j, hj, hjeq⟩ := hred K
  rw [hjeq]
  exact Finset.le_sup (f := fun j => syrOdd x₀ j) (Finset.mem_range.mpr hj)

/-- **Pillar 3.1 Flagship — Permanent Escape (`syrOdd → ∞`), Odd Reduction & Unconditional Aperiodicity on Frozen `Collatz.iter`:**
1. For any odd `x₀`: `IsDivergentOrbit x₀ ↔ ∀ B, ∃ K, B < syrOdd x₀ K`.
2. **Permanent escape (pigeonhole):** For any odd `x₀`, `IsDivergentOrbit x₀` implies
   `∀ B, ∃ K₀, ∀ K ≥ K₀, B < syrOdd x₀ K` (i.e. `Tendsto (syrOdd x₀) atTop atTop`).
3. **Reduction from arbitrary `n > 0`:** If `0 < n` and `IsDivergentOrbit n`, then its odd part
   `x₀ = n / 2 ^ twoVal n` is odd and satisfies `IsDivergentOrbit x₀`.
4. **Unconditional non-periodicity of valuations:** Every divergent odd orbit has non-eventually-
   periodic valuation sequence `syrVal (syrOdd x₀ K)` (without assuming `c_∞ < ∞`!). -/
theorem divergent_syrIter_tendsto_atTop :
    (∀ x₀ : ℕ, x₀ % 2 = 1 → (IsDivergentOrbit x₀ ↔ ∀ B : ℕ, ∃ K : ℕ, B < syrOdd x₀ K)) ∧
    (∀ x₀ : ℕ, x₀ % 2 = 1 → IsDivergentOrbit x₀ →
      (∀ B : ℕ, ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → B < syrOdd x₀ K) ∧
      Tendsto (syrOdd x₀) atTop atTop) ∧
    (∀ n : ℕ, 0 < n → IsDivergentOrbit n →
      (n / 2 ^ twoVal n) % 2 = 1 ∧ IsDivergentOrbit (n / 2 ^ twoVal n)) ∧
    (∀ x₀ : ℕ, x₀ % 2 = 1 → IsDivergentOrbit x₀ →
      ¬ ∃ P K₀ : ℕ, 0 < P ∧ ∀ K : ℕ, K₀ ≤ K →
        syrVal (syrOdd x₀ (K + P)) = syrVal (syrOdd x₀ K)) := by
  have hiff : ∀ x₀ : ℕ, x₀ % 2 = 1 → (IsDivergentOrbit x₀ ↔ ∀ B : ℕ, ∃ K : ℕ, B < syrOdd x₀ K) := by
    intro x₀ hx₀
    constructor
    · intro hdiv B
      obtain ⟨k, hk⟩ := hdiv (3 * B + 1)
      obtain ⟨K, hK⟩ := collatz_iter_from_odd_bound hx₀ k
      exact ⟨K, by omega⟩
    · intro hunb B
      obtain ⟨K, hK⟩ := hunb B
      refine ⟨syrValSum x₀ K + K, ?_⟩
      rw [← (syracuse_affine_identity hx₀ K).2.2]
      exact hK
  have hescape : ∀ x₀ : ℕ, x₀ % 2 = 1 → IsDivergentOrbit x₀ →
      (∀ B : ℕ, ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → B < syrOdd x₀ K) ∧
      Tendsto (syrOdd x₀) atTop atTop := by
    intro x₀ hx₀ hdiv
    have hperm : ∀ B : ℕ, ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → B < syrOdd x₀ K := by
      intro B
      by_contra hnot
      push Not at hnot
      -- Build strictly increasing sequence `f : ℕ → ℕ` with `syrOdd x₀ (f i) ≤ B`.
      choose next hnext_ge hnext_le using hnot
      let f : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
      have hf_strict : StrictMono f := strictMono_nat_of_lt_succ fun i => by
        have := hnext_ge (f i + 1)
        change f i < next (f i + 1)
        omega
      have hf_le : ∀ i : ℕ, syrOdd x₀ (f i) ≤ B := by
        intro i
        cases i with
        | zero => exact hnext_le 0
        | succ i => exact hnext_le (f i + 1)
      -- Pigeonhole on `Finset.range (B + 2)` mapping into `Finset.range (B + 1)`!
      have hmaps : Set.MapsTo (fun i => syrOdd x₀ (f i))
          (Finset.range (B + 2) : Set ℕ) (Finset.range (B + 1) : Set ℕ) := by
        intro i _
        simp only [Finset.mem_coe, Finset.mem_range]
        have := hf_le i; omega
      have hcard : (Finset.range (B + 1)).card < (Finset.range (B + 2)).card := by simp
      obtain ⟨i, _, j, _, hij_ne, heq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
      have hrep_bdd : ∃ M : ℕ, ∀ K : ℕ, syrOdd x₀ K ≤ M := by
        rcases lt_or_gt_of_ne hij_ne with hlt | hgt
        · exact syrOdd_bdd_of_repeat (hf_strict hlt) heq
        · exact syrOdd_bdd_of_repeat (hf_strict hgt) heq.symm
      obtain ⟨M, hM⟩ := hrep_bdd
      obtain ⟨K, hK⟩ := (hiff x₀ hx₀).mp hdiv M
      have := hM K
      omega
    have htend : Tendsto (syrOdd x₀) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨K₀, hK₀⟩ := hperm b
      exact ⟨K₀, fun K hK => (hK₀ K hK).le⟩
    exact ⟨hperm, htend⟩
  have hred : ∀ n : ℕ, 0 < n → IsDivergentOrbit n →
      (n / 2 ^ twoVal n) % 2 = 1 ∧ IsDivergentOrbit (n / 2 ^ twoVal n) := by
    intro n hn hdiv
    have hsp := twoVal_spec_24c hn
    refine ⟨hsp.2, ?_⟩
    intro B
    set a := twoVal n
    set x₀ := n / 2 ^ a
    set M := max B ((Finset.range (a + 1)).sup (fun k => Collatz.iter k n))
    obtain ⟨k, hk⟩ := hdiv M
    have hk_gt : a < k := by
      by_contra hle
      have hmem : k ∈ Finset.range (a + 1) := Finset.mem_range.mpr (by omega)
      have hsup := Finset.le_sup (f := fun k => Collatz.iter k n) hmem
      have : Collatz.iter k n ≤ M := le_trans hsup (le_max_right _ _)
      omega
    refine ⟨k - a, ?_⟩
    have hiter_a : Collatz.iter a n = x₀ := by
      have h1 := iter_halve_24c a x₀
      rwa [hsp.1] at h1
    have heq : Collatz.iter k n = Collatz.iter (k - a) x₀ := by
      conv_lhs => rw [show k = a + (k - a) by omega]
      rw [iter_add_24c, hiter_a]
    rw [← heq]
    exact lt_of_le_of_lt (le_max_left _ _) hk
  have hno_per : ∀ x₀ : ℕ, x₀ % 2 = 1 → IsDivergentOrbit x₀ →
      ¬ ∃ P K₀ : ℕ, 0 < P ∧ ∀ K : ℕ, K₀ ≤ K →
        syrVal (syrOdd x₀ (K + P)) = syrVal (syrOdd x₀ K) := by
    intro x₀ hx₀ hdiv
    rintro ⟨P, K₀, hP, hper⟩
    set y₀ := syrOdd x₀ K₀
    have hy₀_odd : y₀ % 2 = 1 := syrCIter_odd_24c (c := 3) hx₀ K₀
    set SP := syrValSum y₀ P
    -- Compute `syrValSum y₀ (m * P) = m * SP` and `syrCarry y₀ P` for the periodic tail.
    have hper_y : ∀ K : ℕ, syrVal (syrOdd y₀ (K + P)) = syrVal (syrOdd y₀ K) := by
      intro K
      have h1 : syrOdd y₀ (K + P) = syrOdd x₀ ((K₀ + K) + P) := by
        rw [show (K₀ + K) + P = K₀ + (K + P) by omega]
        exact (syrCIter_add_24c 3 K₀ (K + P) x₀).symm
      have h2 : syrOdd y₀ K = syrOdd x₀ (K₀ + K) := (syrCIter_add_24c 3 K₀ K x₀).symm
      rw [h1, h2]
      exact hper (K₀ + K) (by omega)
    have hS_shift : ∀ K : ℕ, syrValSum (syrOdd y₀ K) P = SP := by
      intro K
      induction K with
      | zero => rfl
      | succ K ih =>
        have h1 : syrValSum y₀ (K + (P + 1)) = syrValSum y₀ K + syrValSum (syrOdd y₀ K) (P + 1) :=
          syrCValSum_add_24c 3 y₀ K (P + 1)
        have h2 : syrValSum y₀ ((K + 1) + P) =
            syrValSum y₀ (K + 1) + syrValSum (syrOdd y₀ (K + 1)) P :=
          syrCValSum_add_24c 3 y₀ (K + 1) P
        have h3 : syrValSum y₀ (K + 1) = syrValSum y₀ K + syrVal (syrOdd y₀ K) :=
          syrCValSum_succ_24c 3 y₀ K
        have h4 : syrValSum (syrOdd y₀ K) (P + 1) =
            syrValSum (syrOdd y₀ K) P + syrVal (syrOdd y₀ (K + P)) := by
          have hadd := syrCValSum_succ_24c 3 (syrOdd y₀ K) P
          have hiter : syrCIter 3 P (syrOdd y₀ K) = syrOdd y₀ (K + P) :=
            (syrCIter_add_24c 3 K P y₀).symm
          simpa [syrValSum, syrVal, hiter] using hadd
        have hcomm : K + (P + 1) = (K + 1) + P := by omega
        rw [hcomm] at h1
        have ha := hper_y K
        omega
    have hS_mul : ∀ m : ℕ, syrValSum y₀ (m * P) = m * SP := by
      intro m
      induction m with
      | zero => simp [syrValSum, syrCValSum]
      | succ m ih =>
        rw [Nat.succ_mul, Nat.succ_mul]
        change syrCValSum 3 y₀ (m * P + P) = m * SP + SP
        rw [syrCValSum_add_24c]
        exact congrArg₂ (· + ·) ih (hS_shift (m * P))
    by_cases hlt : 2 ^ SP < 3 ^ P
    · -- Case 1: `2^SP < 3^P` ⇒ sub-`log₂ 3` exponential drift ⇒ `Summable (syrTerm y₀)` ⇒ contradicts Pillar 2.5!
      have hS_ub : ∀ j : ℕ, syrValSum y₀ j ≤ (j / P) * SP + SP := by
        intro j
        have hj : j = (j / P) * P + j % P := (Nat.div_add_mod' j P).symm
        have hrem_le : j % P ≤ P := (Nat.mod_lt j hP).le
        calc syrValSum y₀ j
            = syrValSum y₀ ((j / P) * P + j % P) := by rw [← hj]
          _ = syrValSum y₀ ((j / P) * P) + syrValSum (syrOdd y₀ ((j / P) * P)) (j % P) :=
              syrCValSum_add_24c 3 y₀ ((j / P) * P) (j % P)
          _ ≤ (j / P) * SP + syrValSum (syrOdd y₀ ((j / P) * P)) P := by
              rw [hS_mul]
              exact Nat.add_le_add_left (syrValSum_mono_24c _ hrem_le) _
          _ = (j / P) * SP + SP := by rw [hS_shift]
      set r : ℝ := ((2 : ℝ) ^ SP / (3 : ℝ) ^ P) ^ ((1 : ℝ) / (P : ℝ))
      have hPR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
      have hbase_pos : (0 : ℝ) < (2 : ℝ) ^ SP / (3 : ℝ) ^ P := by positivity
      have hbase_lt1 : (2 : ℝ) ^ SP / (3 : ℝ) ^ P < 1 := by
        rw [div_lt_one (by positivity)]; exact_mod_cast hlt
      have hr_nn : 0 ≤ r := Real.rpow_nonneg hbase_pos.le _
      have hr_lt1 : r < 1 := Real.rpow_lt_one hbase_pos.le hbase_lt1 (by positivity)
      have hr_pow_P : r ^ P = (2 : ℝ) ^ SP / (3 : ℝ) ^ P := by
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
        have : (1 : ℝ) / (P : ℝ) * (P : ℝ) = 1 := by field_simp [hPR.ne']
        rw [this, Real.rpow_one]
      have hsum_y : Summable (syrTerm y₀) := by
        refine Summable.of_nonneg_of_le (fun _ => by unfold syrTerm; positivity) ?_
          ((summable_geometric_of_lt_one hr_nn hr_lt1).mul_left ((2 : ℝ) ^ SP / 3))
        intro j
        have hqS : P * (syrValSum y₀ j - SP) ≤ SP * j := by
          have hsub : syrValSum y₀ j - SP ≤ (j / P) * SP := by
            have := hS_ub j; omega
          calc P * (syrValSum y₀ j - SP)
              ≤ P * ((j / P) * SP) := Nat.mul_le_mul_left P hsub
            _ = ((j / P) * P) * SP := by ring
            _ ≤ j * SP := Nat.mul_le_mul_right SP (Nat.div_mul_le_self j P)
            _ = SP * j := mul_comm j SP
        have h1 : (2 : ℝ) ^ syrValSum y₀ j ≤ (2 : ℝ) ^ SP * (2 : ℝ) ^ (syrValSum y₀ j - SP) := by
          by_cases hge : SP ≤ syrValSum y₀ j
          · rw [← pow_add, Nat.add_sub_cancel' hge]
          · have h0 : syrValSum y₀ j - SP = 0 := by omega
            rw [h0, pow_zero, mul_one]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hpow_le : ((2 : ℝ) ^ (syrValSum y₀ j - SP) / (3 : ℝ) ^ j) ^ P ≤ (r ^ j) ^ P := by
          have hrhs : (r ^ j) ^ P = (2 : ℝ) ^ (SP * j) / (3 : ℝ) ^ (P * j) := by
            rw [← pow_mul, mul_comm j P, pow_mul, hr_pow_P, div_pow, ← pow_mul, ← pow_mul]
          have hlhs : ((2 : ℝ) ^ (syrValSum y₀ j - SP) / (3 : ℝ) ^ j) ^ P =
              (2 : ℝ) ^ (P * (syrValSum y₀ j - SP)) / (3 : ℝ) ^ (P * j) := by
            rw [div_pow, ← pow_mul, ← pow_mul, mul_comm (syrValSum y₀ j - SP) P, mul_comm j P]
          rw [hlhs, hrhs]
          exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hqS) (by positivity)
        have hratio : (2 : ℝ) ^ (syrValSum y₀ j - SP) / (3 : ℝ) ^ j ≤ r ^ j := by
          by_contra hgt
          push Not at hgt
          have := pow_lt_pow_left₀ hgt (by positivity) (by omega : P ≠ 0)
          linarith
        unfold syrTerm
        rw [pow_succ]
        calc (2 : ℝ) ^ syrValSum y₀ j / ((3 : ℝ) ^ j * 3)
            ≤ ((2 : ℝ) ^ SP * (2 : ℝ) ^ (syrValSum y₀ j - SP)) / ((3 : ℝ) ^ j * 3) :=
              div_le_div_of_nonneg_right h1 (by positivity)
          _ = ((2 : ℝ) ^ SP / 3) * ((2 : ℝ) ^ (syrValSum y₀ j - SP) / (3 : ℝ) ^ j) := by ring
          _ ≤ ((2 : ℝ) ^ SP / 3) * r ^ j := mul_le_mul_of_nonneg_left hratio (by positivity)
      exact (divergent_no_bounded_denom_or_periodic_shadow hy₀_odd hsum_y).2.2.2.2
        ⟨P, 0, hP, fun K _ => hper_y K⟩
    · -- Case 2: `3^P < 2^SP` ⇒ `y_{m * P}` is uniformly bounded, contradicting `syrOdd x₀ → ∞`!
      have h3_lt_2 : 3 ^ P < 2 ^ SP := by
        have hne : 3 ^ P ≠ 2 ^ SP := by
          intro heq
          have h3odd : (3 ^ P) % 2 = 1 := three_pow_odd_24c P
          have hSP_pos : 1 ≤ SP := (syrCValSum_ge_K_24c (by decide) hy₀_odd P).trans' hP
          have h2ev : (2 ^ SP) % 2 = 0 := by
            rw [show SP = (SP - 1) + 1 by omega, pow_succ]; omega
          omega
        omega
      -- Every `P`-step block satisfies `2^SP * y_{(m+1)P} = 3^P * y_{mP} + syrCarry (y_{mP}) P`
      -- and `syrCarry (y_{mP}) P ≤ 2^(SP - P) * (3^P - 2^P) ≤ 2^SP * 3^P`.
      set B : ℕ := max y₀ (2 ^ SP * 3 ^ P)
      have hstep_bdd : ∀ m : ℕ, syrOdd y₀ (m * P) ≤ B := by
        intro m
        induction m with
        | zero => simp [syrOdd, syrIter, syrCIter, B]
        | succ m ih =>
          set z := syrOdd y₀ (m * P)
          have hz_odd : z % 2 = 1 := syrCIter_odd_24c (c := 3) hy₀_odd (m * P)
          have hnext : syrOdd y₀ ((m + 1) * P) = syrOdd z P := by
            rw [Nat.succ_mul]
            exact syrCIter_add_24c 3 (m * P) P y₀
          have haff := (syracuse_affine_identity hz_odd P).1
          have hcar := (syracuse_carry_upper_bound hz_odd P).1
          have hSz : syrValSum z P = SP := hS_shift (m * P)
          rw [hSz] at haff hcar
          have hcar_le : syrCarry z P ≤ 2 ^ SP * 3 ^ P := by
            have h1 : 2 ^ (SP - P) ≤ 2 ^ SP := Nat.pow_le_pow_right (by decide) (by omega)
            have h2 : 3 ^ P - 2 ^ P ≤ 3 ^ P := Nat.sub_le _ _
            exact hcar.trans (Nat.mul_le_mul h1 h2)
          have hmul_le : 2 ^ SP * syrOdd z P ≤ 2 ^ SP * B := by
            have h3B : 3 ^ P * z ≤ 3 ^ P * B := Nat.mul_le_mul_left _ ih
            have hgap : 2 ^ SP * 3 ^ P ≤ (2 ^ SP - 3 ^ P) * B := by
              have hB_ge : 2 ^ SP * 3 ^ P ≤ B := le_max_right _ _
              have hdiff_ge : 1 ≤ 2 ^ SP - 3 ^ P := by omega
              calc 2 ^ SP * 3 ^ P = 1 * (2 ^ SP * 3 ^ P) := by ring
                _ ≤ (2 ^ SP - 3 ^ P) * B := Nat.mul_le_mul hdiff_ge hB_ge
            have hsum_B : 3 ^ P * B + (2 ^ SP - 3 ^ P) * B = 2 ^ SP * B := by
              rw [← Nat.add_mul, Nat.add_sub_of_le h3_lt_2.le]
            calc 2 ^ SP * syrOdd z P
                = 3 ^ P * z + syrCarry z P := haff
              _ ≤ 3 ^ P * B + (2 ^ SP - 3 ^ P) * B := Nat.add_le_add h3B (hcar_le.trans hgap)
              _ = 2 ^ SP * B := hsum_B
          rw [hnext]
          exact Nat.le_of_mul_le_mul_left hmul_le (by positivity)
      obtain ⟨K₁, hK₁⟩ := (hescape x₀ hx₀ hdiv).1 B
      have hge : K₁ ≤ K₀ + K₁ * P := by nlinarith
      have hgt := hK₁ (K₀ + K₁ * P) hge
      have heq : syrOdd x₀ (K₀ + K₁ * P) = syrOdd y₀ (K₁ * P) :=
        syrCIter_add_24c 3 K₀ (K₁ * P) x₀
      rw [heq] at hgt
      have := hstep_bdd K₁
      omega
  exact ⟨hiff, hescape, hred, hno_per⟩

/-- **Pillar 3.2 Flagship — Unconditional `lim sup S_K / K ≤ log₂ 3` for EVERY Divergent Orbit on Frozen `Collatz.iter`:**
1. **Unconditional (NO `c_∞ < ∞` assumption!):** For EVERY odd `x₀` with `IsDivergentOrbit x₀` and
   EVERY rational slope `p / q > log₂ 3` (`0 < q` and `3 ^ q < 2 ^ p`), there exists `K₁ : ℕ` such
   that for ALL `K ≥ K₁`, `q * syrValSum x₀ K < p * K`.
2. Concrete slopes: eventually `5 * syrValSum x₀ K < 8 * K` AND `17 * syrValSum x₀ K < 27 * K`.
3. **Finite-`c_∞` sharp ceiling:** Whenever `Summable (syrTerm x₀)` also holds,
   `Tendsto (fun K => (2 : ℝ) ^ syrValSum x₀ K / (3 : ℝ) ^ K) atTop (nhds 0)` AND eventually
   `2 ^ syrValSum x₀ K < 3 ^ K` (strictly below `log₂ 3`!). -/
theorem divergent_syracuse_limsup_le_log2_3 {x₀ : ℕ} (hx₀ : x₀ % 2 = 1)
    (hdiv : IsDivergentOrbit x₀) :
    (∀ p q : ℕ, 0 < q → 3 ^ q < 2 ^ p →
      ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → q * syrValSum x₀ K < p * K) ∧
    (∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K →
      5 * syrValSum x₀ K < 8 * K ∧ 17 * syrValSum x₀ K < 27 * K) ∧
    (Summable (syrTerm x₀) →
      Tendsto (fun K : ℕ => (2 : ℝ) ^ (syrValSum x₀ K) / (3 : ℝ) ^ K) atTop (nhds 0) ∧
      ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → 2 ^ (syrValSum x₀ K) < 3 ^ K) := by
  have hescape := (divergent_syrIter_tendsto_atTop.2.1 x₀ hx₀ hdiv).1
  have hgen : ∀ p q : ℕ, 0 < q → 3 ^ q < 2 ^ p →
      ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → q * syrValSum x₀ K < p * K := by
    intro p q hq h32
    -- Choose `M ≥ 1` large enough that `(3 + 1 / M)^q < 2^p`.
    -- Using `(1 + 1 / (3M))^q ≤ exp(q / (3M))` or simply continuity of `x ↦ (3 + x)^q` at `0`!
    have hltR : ((3 : ℝ) ^ q) < (2 : ℝ) ^ p := by exact_mod_cast h32
    have hcont : Tendsto (fun M : ℕ => (3 + 1 / ((M + 1 : ℕ) : ℝ)) ^ q) atTop (nhds ((3 : ℝ) ^ q)) := by
      have h1 : Tendsto (fun M : ℕ => (1 : ℝ) / ((M + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 := (tendsto_const_nhds (x := (3 : ℝ))).add h1
      simpa using h2.pow q
    have hevM := (hcont.eventually (gt_mem_nhds hltR)).exists
    rcases hevM with ⟨M0, hM0⟩
    set M := M0 + 1
    have hM_pos : 0 < M := by omega
    have h3M_lt : (3 + 1 / (M : ℝ)) ^ q < (2 : ℝ) ^ p := hM0
    -- Permanent escape past `M`: find `K₀` so `∀ j, M ≤ syrOdd x₀ (K₀ + j)`.
    obtain ⟨K₀, hK₀⟩ := hescape M
    set y₀ := syrOdd x₀ K₀
    have hy₀_odd : y₀ % 2 = 1 := syrCIter_odd_24c (c := 3) hx₀ K₀
    have hy₀_pos : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast syrCIter_pos_24c (c := 3) hx₀ K₀
    -- Permanent escape past `y₀`: find `K₂` so `∀ k ≥ K₂, y₀ ≤ syrOdd y₀ k`.
    obtain ⟨K₂, hK₂⟩ := hescape y₀
    -- For every `k ≥ K₂`, `(2^{S_k(y₀)})^q ≤ ((3 + 1/M)^q)^k`.
    have hshift_bound : ∀ k : ℕ, K₂ ≤ k →
        (2 : ℝ) ^ (q * syrValSum y₀ k) ≤ ((3 + 1 / (M : ℝ)) ^ q) ^ k := by
      intro k hk
      have hyk_ge : y₀ ≤ syrOdd y₀ k := by
        have h1 : syrOdd y₀ k = syrOdd x₀ (K₀ + k) := (syrCIter_add_24c 3 K₀ k x₀).symm
        rw [h1]
        exact (hK₂ (K₀ + k) (by omega)).le
      have hprod := (syr_scaled_product_eq_sum hy₀_odd k).2.1
      have hprod_le : ∏ j ∈ Finset.range k, (1 + 1 / (3 * (syrOdd y₀ j : ℝ))) ≤
          (1 + 1 / (3 * (M : ℝ))) ^ k := by
        calc ∏ j ∈ Finset.range k, (1 + 1 / (3 * (syrOdd y₀ j : ℝ)))
            ≤ ∏ _j ∈ Finset.range k, (1 + 1 / (3 * (M : ℝ))) := by
              gcongr with j _
              have h1 : syrOdd y₀ j = syrOdd x₀ (K₀ + j) := (syrCIter_add_24c 3 K₀ j x₀).symm
              rw [h1]
              exact (hK₀ (K₀ + j) (by omega)).le
          _ = (1 + 1 / (3 * (M : ℝ))) ^ k := by simp
      have hscaled_ge : (2 : ℝ) ^ syrValSum y₀ k / (3 : ℝ) ^ k * (y₀ : ℝ) ≤ syrScaled y₀ k := by
        unfold syrScaled
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hyk_ge) (by positivity)
      have hscaled_le : syrScaled y₀ k ≤ (y₀ : ℝ) * (1 + 1 / (3 * (M : ℝ))) ^ k := by
        rw [hprod]
        exact mul_le_mul_of_nonneg_left hprod_le hy₀_pos.le
      have h2_le : (2 : ℝ) ^ syrValSum y₀ k / (3 : ℝ) ^ k ≤ (1 + 1 / (3 * (M : ℝ))) ^ k := by
        have hmul : (2 : ℝ) ^ syrValSum y₀ k / (3 : ℝ) ^ k * (y₀ : ℝ) ≤
            (1 + 1 / (3 * (M : ℝ))) ^ k * (y₀ : ℝ) := by linarith
        exact le_of_mul_le_mul_right hmul hy₀_pos
      have h2_le' : (2 : ℝ) ^ syrValSum y₀ k ≤ (3 + 1 / (M : ℝ)) ^ k := by
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
        have h1 := (div_le_iff₀ h3pos).mp h2_le
        have hfac : (1 + 1 / (3 * (M : ℝ))) ^ k * (3 : ℝ) ^ k = (3 + 1 / (M : ℝ)) ^ k := by
          rw [← mul_pow]
          congr 1; ring
        linarith
      calc (2 : ℝ) ^ (q * syrValSum y₀ k)
          = ((2 : ℝ) ^ syrValSum y₀ k) ^ q := by rw [mul_comm, pow_mul]
        _ ≤ ((3 + 1 / (M : ℝ)) ^ k) ^ q := pow_le_pow_left₀ (by positivity) h2_le' q
        _ = ((3 + 1 / (M : ℝ)) ^ q) ^ k := by rw [← pow_mul, mul_comm k q, pow_mul]
    -- Absorb the fixed prefix `2^{q * S_{K₀}(x₀)}` using `ρ := (3 + 1/M)^q / 2^p < 1`!
    set ρ : ℝ := (3 + 1 / (M : ℝ)) ^ q / (2 : ℝ) ^ p
    have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; positivity
    have hρ_lt1 : ρ < 1 := (div_lt_one (by positivity)).mpr h3M_lt
    have htend0 : Tendsto (fun k : ℕ => ρ ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1
    have htarget_pos : (0 : ℝ) < (2 : ℝ) ^ (p * K₀) / (2 : ℝ) ^ (q * syrValSum x₀ K₀) := by
      positivity
    obtain ⟨K₃, hK₃⟩ := (Metric.tendsto_atTop.mp htend0) _ htarget_pos
    refine ⟨K₀ + max K₂ K₃, fun K hK => ?_⟩
    set k := K - K₀
    have hk_eq : K = K₀ + k := by omega
    have hk2 : K₂ ≤ k := by omega
    have hk3 : K₃ ≤ k := by omega
    have hρ_small : ρ ^ k < (2 : ℝ) ^ (p * K₀) / (2 : ℝ) ^ (q * syrValSum x₀ K₀) := by
      have hd := hK₃ k hk3
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hρ_nn k)] at hd
      exact hd
    have hS_split : syrValSum x₀ K = syrValSum x₀ K₀ + syrValSum y₀ k := by
      rw [hk_eq]
      exact syrCValSum_add_24c 3 x₀ K₀ k
    have h2_strict : (2 : ℝ) ^ (q * syrValSum x₀ K) < (2 : ℝ) ^ (p * K) := by
      rw [hS_split, mul_add, pow_add, hk_eq, mul_add, pow_add]
      have hsh := hshift_bound k hk2
      have hmul_lt : (2 : ℝ) ^ (q * syrValSum x₀ K₀) * ((3 + 1 / (M : ℝ)) ^ q) ^ k <
          (2 : ℝ) ^ (p * K₀) * ((2 : ℝ) ^ p) ^ k := by
        have h1 : (2 : ℝ) ^ (q * syrValSum x₀ K₀) * ρ ^ k < (2 : ℝ) ^ (p * K₀) := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (q * syrValSum x₀ K₀))).mp hρ_small
          linarith
        have h2p_pos : (0 : ℝ) < ((2 : ℝ) ^ p) ^ k := by positivity
        have hmul := mul_lt_mul_of_pos_right h1 h2p_pos
        have hrew : (2 : ℝ) ^ (q * syrValSum x₀ K₀) * ρ ^ k * ((2 : ℝ) ^ p) ^ k =
            (2 : ℝ) ^ (q * syrValSum x₀ K₀) * ((3 + 1 / (M : ℝ)) ^ q) ^ k := by
          dsimp only [ρ]
          rw [div_pow]
          field_simp [h2p_pos.ne']
        linarith
      have h2pk : ((2 : ℝ) ^ p) ^ k = (2 : ℝ) ^ (p * k) := by rw [← pow_mul]
      rw [h2pk] at hmul_lt
      have hle_left : (2 : ℝ) ^ (q * syrValSum x₀ K₀) * (2 : ℝ) ^ (q * syrValSum y₀ k) ≤
          (2 : ℝ) ^ (q * syrValSum x₀ K₀) * ((3 + 1 / (M : ℝ)) ^ q) ^ k :=
        mul_le_mul_of_nonneg_left hsh (by positivity)
      exact lt_of_le_of_lt hle_left hmul_lt
    have h2N : 2 ^ (q * syrValSum x₀ K) < 2 ^ (p * K) := by exact_mod_cast h2_strict
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2N
  have hconc : ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K →
      5 * syrValSum x₀ K < 8 * K ∧ 17 * syrValSum x₀ K < 27 * K := by
    obtain ⟨Ka, hKa⟩ := hgen 8 5 (by decide) (by decide)
    obtain ⟨Kb, hKb⟩ := hgen 27 17 (by decide) (by decide)
    exact ⟨max Ka Kb, fun K hK => ⟨hKa K (le_trans (le_max_left _ _) hK),
      hKb K (le_trans (le_max_right _ _) hK)⟩⟩
  have hfin : Summable (syrTerm x₀) →
      Tendsto (fun K : ℕ => (2 : ℝ) ^ (syrValSum x₀ K) / (3 : ℝ) ^ K) atTop (nhds 0) ∧
      ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → 2 ^ (syrValSum x₀ K) < 3 ^ K := by
    intro hsum
    have hlim := (divergent_c_infty_exists_iff hx₀).2.2.2 hsum
    have hc_pos : 0 < syrCInfty x₀ := by
      have hx0_pos : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast (by omega : 0 < x₀)
      linarith [hlim.2.1]
    have hbound : ∀ K : ℕ, (2 : ℝ) ^ syrValSum x₀ K / (3 : ℝ) ^ K ≤
        syrCInfty x₀ / (syrOdd x₀ K : ℝ) := by
      intro K
      have hltK := hlim.2.2 K
      unfold syrScaled at hltK
      have hpos : (0 : ℝ) < (syrOdd x₀ K : ℝ) := by exact_mod_cast syrCIter_pos_24c (c := 3) hx₀ K
      exact (le_div_iff₀ hpos).mpr hltK.le
    have htend0 : Tendsto (fun K : ℕ => (2 : ℝ) ^ (syrValSum x₀ K) / (3 : ℝ) ^ K) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨B, hB⟩ := exists_nat_gt (syrCInfty x₀ / ε)
      obtain ⟨K₀, hK₀⟩ := hescape B
      refine ⟨K₀, fun K hK => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      have hB_lt : syrCInfty x₀ / ε < (syrOdd x₀ K : ℝ) := by
        have h1 : (B : ℝ) < (syrOdd x₀ K : ℝ) := by exact_mod_cast hK₀ K hK
        linarith
      have hxK_pos : (0 : ℝ) < (syrOdd x₀ K : ℝ) := by exact_mod_cast syrCIter_pos_24c (c := 3) hx₀ K
      have hdiv_lt : syrCInfty x₀ / (syrOdd x₀ K : ℝ) < ε := by
        rw [div_lt_iff₀ hxK_pos]
        have := (div_lt_iff₀ hε).mp hB_lt
        linarith
      exact lt_of_le_of_lt (hbound K) hdiv_lt
    have hev1 : ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → 2 ^ (syrValSum x₀ K) < 3 ^ K := by
      obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp htend0) 1 (by norm_num)
      refine ⟨K₁, fun K hK => ?_⟩
      have hd := hK₁ K hK
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      have hltR : (2 : ℝ) ^ syrValSum x₀ K < (3 : ℝ) ^ K :=
        (div_lt_one (by positivity)).mp hd
      exact_mod_cast hltR
    exact ⟨htend0, hev1⟩
  exact ⟨hgen, hconc, hfin⟩

/-- **Pillar 3.3 Flagship — Exact `2`-Adic Box-Counting Dimension (`≤ 21 / 22 < 1`) & `3n + 1` vs `5n + 1` Separation:**
1. **`3n + 1` Explicit `2`-Adic Box-Counting Dimension `≤ 21 / 22 < 1`:**
   For EVERY `K ≥ 1`, letting `M := (15849625008 * K) / 10000000000`:
   - `(syrShortCount 3 K M : ℝ) / 2^M ≤ (19 / 20)^K`,
   - `(syrShortCount 3 K M) ^ 22 ≤ (2 ^ M) ^ 21` (explicit box-counting exponent `≤ 21 / 22 < 1`!),
   - Every divergent odd orbit `x₀` eventually enters a tail `y₀ = syrOdd x₀ K₀` staying
     `≥ 6,174,023,680` such that for ALL sufficiently large `K ≥ 1`, `syrValSum y₀ K ≤ M` and
     `(y₀ % 2^(M + 1)) / 2` lies in the `≤ (2^M)^{21/22}`-cardinality residue filter!
2. **`5n + 1` Exact Product-Sum Identity, `> 1 / 2` Exponential-Growth Density & Finite `c_∞^{(5)}`:**
   - For EVERY odd `x₀` and `K : ℕ`, `syr5Scaled x₀ K = x₀ * ∏_{j < K} (1 + 1 / (5 * syr5Iter j x₀)) = x₀ + ∑_{j < K} syr5Term x₀ j` (strictly increasing!),
   - For EVERY `K ≥ 1`, strictly `> 1 / 2` of all `2^(2K)` odd residue classes mod `2^(2K + 1)`
     satisfy `syr5ValSum n K ≤ 2 * K` AND `(5 / 4 : ℝ)^K * n < syr5Iter K n`,
   - Every odd `5n + 1` orbit with eventually `syr5ValSum x₀ j ≤ 2 * j` has `Summable (syr5Term x₀)`
     and converges to a finite limit `c_∞^{(5)} > x₀`! -/
theorem divergent_two_adic_box_dim_and_5n1_separation :
    (∀ K : ℕ, 1 ≤ K →
      let M := (15849625008 * K) / 10000000000
      (syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M ≤ (19 / 20 : ℝ) ^ K ∧
      (syrShortCount 3 K M) ^ 22 ≤ (2 ^ M) ^ 21) ∧
    (∀ x₀ : ℕ, x₀ % 2 = 1 → IsDivergentOrbit x₀ →
      ∃ K₀ K₁ : ℕ,
        let y₀ := syrOdd x₀ K₀
        (∀ i : ℕ, 6174023680 ≤ syrOdd y₀ i) ∧
        (∀ K : ℕ, 1 ≤ K → K₁ ≤ K →
          let M := (15849625008 * K) / 10000000000
          syrValSum y₀ K ≤ M ∧
          ((y₀ % 2 ^ (M + 1)) / 2) ∈
            (Finset.range (2 ^ M)).filter (fun j => syrValSum (2 * j + 1) K ≤ M))) ∧
    (∀ x₀ : ℕ, x₀ % 2 = 1 → ∀ K : ℕ,
      syr5Scaled x₀ K =
        (x₀ : ℝ) * ∏ j ∈ Finset.range K, (1 + 1 / (5 * (syr5Iter j x₀ : ℝ))) ∧
      syr5Scaled x₀ K = (x₀ : ℝ) + ∑ j ∈ Finset.range K, syr5Term x₀ j ∧
      syr5Scaled x₀ K < syr5Scaled x₀ (K + 1)) ∧
    (∀ K : ℕ, 1 ≤ K →
      (1 / 2 : ℝ) < (syrShortCount 5 K (2 * K) : ℝ) / (2 : ℝ) ^ (2 * K) ∧
      ∀ n : ℕ, 1 ≤ n → syr5ValSum n K ≤ 2 * K →
        (5 / 4 : ℝ) ^ K * (n : ℝ) < (syr5Iter K n : ℝ)) ∧
    (∀ x₀ : ℕ, x₀ % 2 = 1 →
      (∃ K₀ : ℕ, ∀ j : ℕ, K₀ ≤ j → syr5ValSum x₀ j ≤ 2 * j) →
      Summable (syr5Term x₀) ∧
      ∃ L : ℝ, (x₀ : ℝ) < L ∧ Tendsto (syr5Scaled x₀) atTop (nhds L)) := by
  -- Part 1: Box-counting exponent `≤ 21 / 22 < 1` via `256 * 19^110 < 20^110`.
  have hpart1 : ∀ K : ℕ, 1 ≤ K →
      let M := (15849625008 * K) / 10000000000
      (syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M ≤ (19 / 20 : ℝ) ^ K ∧
      (syrShortCount 3 K M) ^ 22 ≤ (2 ^ M) ^ 21 := by
    intro K hK
    set M := (15849625008 * K) / 10000000000
    have hdec := (escaping_and_cycle_prefix_exp_decay K hK).1
    refine ⟨hdec, ?_⟩
    have h5M : 5 * M ≤ 8 * K := by dsimp only [M]; omega
    have hcnt : (syrShortCount 3 K M : ℝ) ≤ (2 : ℝ) ^ M * (19 / 20 : ℝ) ^ K := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
      have := (div_le_iff₀ h2pos).mp hdec
      linarith
    have hcert : (256 : ℝ) * (19 / 20 : ℝ) ^ 110 ≤ 1 := by norm_num
    have hpow5 : ((syrShortCount 3 K M : ℝ) ^ 22) ^ 5 ≤ (((2 : ℝ) ^ M) ^ 21) ^ 5 := by
      calc ((syrShortCount 3 K M : ℝ) ^ 22) ^ 5
          = (syrShortCount 3 K M : ℝ) ^ 110 := by ring
        _ ≤ ((2 : ℝ) ^ M * (19 / 20 : ℝ) ^ K) ^ 110 :=
            pow_le_pow_left₀ (by positivity) hcnt 110
        _ = (2 : ℝ) ^ (105 * M) * ((2 : ℝ) ^ (5 * M) * ((19 / 20 : ℝ) ^ 110) ^ K) := by
            have h1 : ((2 : ℝ) ^ M) ^ 110 = (2 : ℝ) ^ (105 * M) * (2 : ℝ) ^ (5 * M) := by
              rw [← pow_mul, ← pow_add]; congr 1; ring
            have h2 : ((19 / 20 : ℝ) ^ K) ^ 110 = ((19 / 20 : ℝ) ^ 110) ^ K := by
              rw [← pow_mul, ← pow_mul, mul_comm]
            rw [mul_pow, h1, h2, mul_assoc]
        _ ≤ (2 : ℝ) ^ (105 * M) * ((2 : ℝ) ^ (8 * K) * ((19 / 20 : ℝ) ^ 110) ^ K) := by
            have h2le : (2 : ℝ) ^ (5 * M) ≤ (2 : ℝ) ^ (8 * K) := pow_le_pow_right₀ (by norm_num) h5M
            gcongr
        _ = (2 : ℝ) ^ (105 * M) * ((256 : ℝ) * (19 / 20 : ℝ) ^ 110) ^ K := by
            rw [show (2 : ℝ) ^ (8 * K) = (256 : ℝ) ^ K by rw [pow_mul]; norm_num, ← mul_pow]
        _ ≤ (2 : ℝ) ^ (105 * M) * 1 ^ K := by
            gcongr
        _ = (((2 : ℝ) ^ M) ^ 21) ^ 5 := by
            rw [one_pow, mul_one, ← pow_mul, ← pow_mul]
            congr 1; ring
    have hR : (syrShortCount 3 K M : ℝ) ^ 22 ≤ ((2 : ℝ) ^ M) ^ 21 := by
      by_contra hgt
      push Not at hgt
      have hlt5 := pow_lt_pow_left₀ hgt (by positivity) (by decide : 5 ≠ 0)
      linarith
    exact_mod_cast hR
  -- Part 2: Every divergent `3n + 1` orbit eventually enters the `≤ (2^M)^{21/22}` cover!
  have hpart2 : ∀ x₀ : ℕ, x₀ % 2 = 1 → IsDivergentOrbit x₀ →
      ∃ K₀ K₁ : ℕ,
        let y₀ := syrOdd x₀ K₀
        (∀ i : ℕ, 6174023680 ≤ syrOdd y₀ i) ∧
        (∀ K : ℕ, 1 ≤ K → K₁ ≤ K →
          let M := (15849625008 * K) / 10000000000
          syrValSum y₀ K ≤ M ∧
          ((y₀ % 2 ^ (M + 1)) / 2) ∈
            (Finset.range (2 ^ M)).filter (fun j => syrValSum (2 * j + 1) K ≤ M)) := by
    intro x₀ hx₀ hdiv
    have hescape := (divergent_syrIter_tendsto_atTop.2.1 x₀ hx₀ hdiv).1
    obtain ⟨K₀, hK₀⟩ := hescape 6174023680
    set y₀ := syrOdd x₀ K₀
    have hy₀_odd : y₀ % 2 = 1 := syrCIter_odd_24c (c := 3) hx₀ K₀
    obtain ⟨K₁, hK₁⟩ := hescape y₀
    refine ⟨K₀, K₁, ?_, ?_⟩
    · intro i
      have hi : syrOdd y₀ i = syrOdd x₀ (K₀ + i) := (syrCIter_add_24c 3 K₀ i x₀).symm
      rw [hi]
      exact (hK₀ (K₀ + i) (by omega)).le
    · intro K hK hKK₁
      have hfloor : ∀ i, i < K → 6174023680 ≤ syrIter i y₀ := fun i _ => by
        have hi : syrIter i y₀ = syrOdd x₀ (K₀ + i) := (syrCIter_add_24c 3 K₀ i x₀).symm
        rw [hi]; exact (hK₀ (K₀ + i) (by omega)).le
      have hnondec : y₀ ≤ syrIter K y₀ := by
        have hi : syrIter K y₀ = syrOdd x₀ (K₀ + K) := (syrCIter_add_24c 3 K₀ K x₀).symm
        rw [hi]; exact (hK₁ (K₀ + K) (by omega)).le
      exact (escaping_and_cycle_prefix_exp_decay K hK).2 y₀ hy₀_odd hfloor hnondec
  -- Part 3: Exact `5n + 1` product-sum identity and strict monotonicity.
  have hpart3 : ∀ x₀ : ℕ, x₀ % 2 = 1 → ∀ K : ℕ,
      syr5Scaled x₀ K =
        (x₀ : ℝ) * ∏ j ∈ Finset.range K, (1 + 1 / (5 * (syr5Iter j x₀ : ℝ))) ∧
      syr5Scaled x₀ K = (x₀ : ℝ) + ∑ j ∈ Finset.range K, syr5Term x₀ j ∧
      syr5Scaled x₀ K < syr5Scaled x₀ (K + 1) := by
    intro x₀ hx₀ K
    have hstep5 : ∀ k : ℕ,
        syr5Scaled x₀ (k + 1) = syr5Scaled x₀ k * (1 + 1 / (5 * (syr5Iter k x₀ : ℝ))) ∧
        syr5Scaled x₀ (k + 1) = syr5Scaled x₀ k + syr5Term x₀ k := by
      intro k
      have hsum_succ : syr5ValSum x₀ (k + 1) = syr5ValSum x₀ k + syr5Val (syr5Iter k x₀) :=
        syrCValSum_succ_24c 5 x₀ k
      have hiter_succ : syr5Iter (k + 1) x₀ = syr5 (syr5Iter k x₀) :=
        syrCIter_succ_24c 5 k x₀
      have hspec : (2 : ℝ) ^ syr5Val (syr5Iter k x₀) * (syr5 (syr5Iter k x₀) : ℝ) =
          5 * (syr5Iter k x₀ : ℝ) + 1 := by
        exact_mod_cast (syrC_spec_24c (c := 5) (x := syr5Iter k x₀)).1
      have hxk_pos : (0 : ℝ) < (syr5Iter k x₀ : ℝ) := by
        exact_mod_cast syrCIter_pos_24c (c := 5) hx₀ k
      have h5k_ne : (5 : ℝ) ^ k ≠ 0 := by positivity
      have hadd_eq : syr5Scaled x₀ (k + 1) = syr5Scaled x₀ k + syr5Term x₀ k := by
        unfold syr5Scaled syr5Term
        rw [hsum_succ, hiter_succ, pow_add, pow_succ]
        have hmul : (2 : ℝ) ^ syr5ValSum x₀ k * (2 : ℝ) ^ syr5Val (syr5Iter k x₀) /
            ((5 : ℝ) ^ k * 5) * (syr5 (syr5Iter k x₀) : ℝ) =
            (2 : ℝ) ^ syr5ValSum x₀ k / ((5 : ℝ) ^ k * 5) *
              ((2 : ℝ) ^ syr5Val (syr5Iter k x₀) * (syr5 (syr5Iter k x₀) : ℝ)) := by ring
        rw [hmul, hspec]
        field_simp [h5k_ne]
      have hprod_eq : syr5Scaled x₀ (k + 1) =
          syr5Scaled x₀ k * (1 + 1 / (5 * (syr5Iter k x₀ : ℝ))) := by
        rw [hadd_eq]
        unfold syr5Scaled syr5Term
        rw [pow_succ]
        field_simp [h5k_ne, hxk_pos.ne']
      exact ⟨hprod_eq, hadd_eq⟩
    have hprod5 : ∀ k : ℕ, syr5Scaled x₀ k =
        (x₀ : ℝ) * ∏ j ∈ Finset.range k, (1 + 1 / (5 * (syr5Iter j x₀ : ℝ))) := by
      intro k
      induction k with
      | zero => simp [syr5Scaled, syr5ValSum, syrCValSum, syr5Iter, syrCIter]
      | succ k ih => rw [(hstep5 k).1, ih, Finset.prod_range_succ, mul_assoc]
    have hsum5 : ∀ k : ℕ, syr5Scaled x₀ k = (x₀ : ℝ) + ∑ j ∈ Finset.range k, syr5Term x₀ j := by
      intro k
      induction k with
      | zero => simp [syr5Scaled, syr5ValSum, syrCValSum, syr5Iter, syrCIter]
      | succ k ih => rw [(hstep5 k).2, ih, Finset.sum_range_succ]; ring
    have hstrict5 : syr5Scaled x₀ K < syr5Scaled x₀ (K + 1) := by
      rw [(hstep5 K).2]
      have : (0 : ℝ) < syr5Term x₀ K := by unfold syr5Term; positivity
      linarith
    exact ⟨hprod5 K, hsum5 K, hstrict5⟩
  -- Part 4: `5n + 1` density `> 1 / 2` and `(5 / 4)^K * n < syr5Iter K n`.
  have hpart4 : ∀ K : ℕ, 1 ≤ K →
      (1 / 2 : ℝ) < (syrShortCount 5 K (2 * K) : ℝ) / (2 : ℝ) ^ (2 * K) ∧
      ∀ n : ℕ, 1 ≤ n → syr5ValSum n K ≤ 2 * K →
        (5 / 4 : ℝ) ^ K * (n : ℝ) < (syr5Iter K n : ℝ) := by
    intro K hK
    refine ⟨(five_n_plus_one_no_chernoff_decay.1 K hK).2, ?_⟩
    intro n hn hle
    have hnat := (five_n_plus_one_no_chernoff_decay.2.1 K n hK hn hle).1
    have hR : (5 : ℝ) ^ K * (n : ℝ) < (4 : ℝ) ^ K * (syr5Iter K n : ℝ) := by exact_mod_cast hnat
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ K := by positivity
    rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ h4pos]
    linarith
  -- Part 5: `5n + 1` orbits with eventually `S_j^{(5)} ≤ 2 * j` have finite `c_∞^{(5)} > x₀`!
  have hpart5 : ∀ x₀ : ℕ, x₀ % 2 = 1 →
      (∃ K₀ : ℕ, ∀ j : ℕ, K₀ ≤ j → syr5ValSum x₀ j ≤ 2 * j) →
      Summable (syr5Term x₀) ∧
      ∃ L : ℝ, (x₀ : ℝ) < L ∧ Tendsto (syr5Scaled x₀) atTop (nhds L) := by
    intro x₀ hx₀ ⟨K₀, hK₀⟩
    have htail : Summable (fun k : ℕ => syr5Term x₀ (k + K₀)) := by
      refine Summable.of_nonneg_of_le (fun _ => by unfold syr5Term; positivity) ?_
        ((summable_geometric_of_lt_one (r := (4 / 5 : ℝ)) (by norm_num) (by norm_num)).mul_left
          ((4 / 5 : ℝ) ^ K₀ / 5))
      intro k
      unfold syr5Term
      have h2le : (2 : ℝ) ^ syr5ValSum x₀ (k + K₀) ≤ (4 : ℝ) ^ (k + K₀) := by
        calc (2 : ℝ) ^ syr5ValSum x₀ (k + K₀)
            ≤ (2 : ℝ) ^ (2 * (k + K₀)) :=
              pow_le_pow_right₀ (by norm_num) (hK₀ (k + K₀) (by omega))
          _ = (4 : ℝ) ^ (k + K₀) := by rw [pow_mul]; norm_num
      rw [pow_succ]
      calc (2 : ℝ) ^ syr5ValSum x₀ (k + K₀) / ((5 : ℝ) ^ (k + K₀) * 5)
          ≤ (4 : ℝ) ^ (k + K₀) / ((5 : ℝ) ^ (k + K₀) * 5) :=
            div_le_div_of_nonneg_right h2le (by positivity)
        _ = (4 / 5 : ℝ) ^ K₀ / 5 * (4 / 5 : ℝ) ^ k := by
            rw [div_pow, div_pow, pow_add, pow_add]; ring
    have hsum5 : Summable (syr5Term x₀) := (summable_nat_add_iff K₀).mp htail
    refine ⟨hsum5, (x₀ : ℝ) + ∑' j, syr5Term x₀ j, ?_, ?_⟩
    · have h0_pos : (0 : ℝ) < syr5Term x₀ 0 := by unfold syr5Term; positivity
      have htsum_ge : syr5Term x₀ 0 ≤ ∑' j, syr5Term x₀ j :=
        hsum5.le_tsum 0 (fun _ _ => by unfold syr5Term; positivity)
      linarith
    · have hfun : syr5Scaled x₀ = fun K => (x₀ : ℝ) + ∑ j ∈ Finset.range K, syr5Term x₀ j :=
        funext fun K => (hpart3 x₀ hx₀ K).2.1
      rw [hfun]
      exact tendsto_const_nhds.add hsum5.hasSum.tendsto_sum_nat
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5⟩

/-- **Pillar 3.4 Flagship — Honest Red-Team Mahler-`3/2` Wall (`wave24c_honest_wall`):**
Explicitly proves that local `2`-adic realizability + sub-`log₂ 3` drift + strict `T_K > 1` +
exact `3n - 1` shadow recurrence + aperiodicity do NOT by themselves yield a contradiction:
for the concrete aperiodic valuation sequence `aperSeq`,
1. `∀ k, aperSeq k = 1 ∨ aperSeq k = 2` (so `1 ≤ aperSeq k`),
2. `aperSeq` is strictly non-eventually-periodic (`¬ ∃ P K₀, 0 < P ∧ ∀ k ≥ K₀, aperSeq (k + P) = aperSeq k`),
3. Uniform sub-`log₂ 3` drift: `∀ K r, 2 * (aperSum (K + r) - aperSum K) ≤ 3 * r + 1`,
4. Convergent bounded formal Mahler-`3/2` tail: for EVERY `K : ℕ`, `1 < aperTail K ≤ 20`,
5. Exact `3n - 1` shadow recurrence: `(2 : ℝ) ^ (aperSeq K) * aperTail (K + 1) = 3 * aperTail K - 1`,
6. **Every finite `2`-adic horizon `K` is realized by a unique odd residue class**
   `r < 2 ^ (aperSum K + 1)` whose `K`-step `3n + 1` Syracuse valuation vector equals
   `List.ofFn (fun i : Fin K => aperSeq i.1)`! -/
theorem wave24c_honest_wall :
    (∀ k : ℕ, aperSeq k = 1 ∨ aperSeq k = 2) ∧
    (¬ ∃ P K₀ : ℕ, 0 < P ∧ ∀ k : ℕ, K₀ ≤ k → aperSeq (k + P) = aperSeq k) ∧
    (∀ K r : ℕ, 2 * (aperSum (K + r) - aperSum K) ≤ 3 * r + 1) ∧
    (∀ K : ℕ,
      1 < aperTail K ∧ aperTail K ≤ 20 ∧
      (2 : ℝ) ^ (aperSeq K) * aperTail (K + 1) = 3 * aperTail K - 1) ∧
    (∀ K : ℕ,
      let pat : List ℕ := List.ofFn (fun i : Fin K => aperSeq i.1)
      ∃! r : ℕ, r < 2 ^ (pat.sum + 1) ∧ r % 2 = 1 ∧
        ∀ n : ℕ, n % 2 = 1 → (syrValVec n K = pat ↔ n % 2 ^ (pat.sum + 1) = r)) := by
  have hvals : ∀ k : ℕ, aperSeq k = 1 ∨ aperSeq k = 2 := by
    intro k; unfold aperSeq; split_ifs <;> simp
  have haper : ¬ ∃ P K₀ : ℕ, 0 < P ∧ ∀ k : ℕ, K₀ ≤ k → aperSeq (k + P) = aperSeq k := by
    rintro ⟨P, K₀, hP, hper⟩
    by_cases hPodd : P % 2 = 1
    · -- Pick `k = 4 * m^2 + 2` (even non-square since `4m^2 < 4m^2 + 2 < (2m + 1)^2` for `m ≥ 1`)
      let m := K₀ + 1
      let k := 4 * m * m + 2
      have hk_ge : K₀ ≤ k := by dsimp only [k, m]; nlinarith
      have hsq_ne : Nat.sqrt k * Nat.sqrt k ≠ k := by
        intro hsq
        let s := Nat.sqrt k
        have hsq' : s * s = 4 * m * m + 2 := hsq
        have hlo : 2 * m < s := by
          by_contra hle; push Not at hle; nlinarith
        have hhi : s < 2 * m + 1 := by
          by_contra hle; push Not at hle; dsimp only [m] at *; nlinarith
        omega
      have hk_ev : k % 2 = 0 := by
        change (4 * m * m + 2) % 2 = 0
        rw [show 4 * m * m + 2 = 2 * (2 * m * m + 1) by ring]
        exact Nat.mul_mod_right 2 _
      have hk2 : aperSeq k = 2 := by
        unfold aperSeq
        simp [hk_ev, hsq_ne]
      have hkp1 : aperSeq (k + P) = 1 := by
        unfold aperSeq
        have hodd : (k + P) % 2 ≠ 0 := by rw [Nat.add_mod, hk_ev]; omega
        simp [hodd]
      have := hper k hk_ge
      omega
    · -- `P` is even (`P ≥ 2`): pick `m = P + K₀ + 1`, `k = (2*m)^2` (even square ⇒ `1`),
      -- while `k + P` is even and strictly between `(2m)^2` and `(2m + 2)^2` (non-square ⇒ `2`)!
      let m := P + K₀ + 1
      let k := (2 * m) * (2 * m)
      have hk_ge : K₀ ≤ k := by dsimp only [k, m]; nlinarith
      have hk1 : aperSeq k = 1 := by
        unfold aperSeq
        have hsq : Nat.sqrt k = 2 * m := Nat.sqrt_eq (2 * m)
        simp [hsq]
        intro _; rfl
      have hk_ev : k % 2 = 0 := by
        change ((2 * m) * (2 * m)) % 2 = 0
        rw [show (2 * m) * (2 * m) = 2 * (2 * m * m) by ring]
        exact Nat.mul_mod_right 2 _
      have hkp_ev : (k + P) % 2 = 0 := by
        rw [Nat.add_mod, hk_ev]; omega
      have hkp_sq_ne : Nat.sqrt (k + P) * Nat.sqrt (k + P) ≠ k + P := by
        intro hsq
        let s := Nat.sqrt (k + P)
        have hsq' : s * s = (2 * m) * (2 * m) + P := hsq
        have hlo : 2 * m < s := by
          by_contra hle; push Not at hle; nlinarith
        have hhi : s < 2 * m + 2 := by
          by_contra hle; push Not at hle; dsimp only [m] at *; nlinarith
        have hs_eq : s = 2 * m + 1 := by omega
        rw [hs_eq] at hsq'
        have hodd_sq : ((2 * m + 1) * (2 * m + 1)) % 2 = 1 := by
          rw [Nat.mul_mod, show (2 * m + 1) % 2 = 1 by omega]
        have hkp_ev' : ((2 * m) * (2 * m) + P) % 2 = 0 := hkp_ev
        omega
      have hkp2 : aperSeq (k + P) = 2 := by
        unfold aperSeq
        simp [hkp_ev, hkp_sq_ne]
      have := hper k hk_ge
      omega
  have hsum_add : ∀ K r : ℕ, aperSum (K + r) = aperSum K + ∑ j ∈ Finset.range r, aperSeq (K + j) := by
    intro K r
    induction r with
    | zero => simp [aperSum]
    | succ r ih =>
      unfold aperSum at ih ⊢
      rw [show K + (r + 1) = (K + r) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  have hdiff_eq : ∀ K r : ℕ, aperSum (K + r) - aperSum K = ∑ j ∈ Finset.range r, aperSeq (K + j) := by
    intro K r; rw [hsum_add K r]; omega
  have hpair_le : ∀ n : ℕ, aperSeq n + aperSeq (n + 1) ≤ 3 := by
    intro n
    have h1 := hvals n
    have h2 := hvals (n + 1)
    by_cases hev : n % 2 = 0
    · have hodd : (n + 1) % 2 ≠ 0 := by omega
      have ha : aperSeq (n + 1) = 1 := by unfold aperSeq; simp [hodd]
      omega
    · have ha : aperSeq n = 1 := by unfold aperSeq; simp [hev]
      omega
  have hdrift : ∀ K r : ℕ, 2 * (aperSum (K + r) - aperSum K) ≤ 3 * r + 1 := by
    intro K r
    rw [hdiff_eq K r]
    induction r using Nat.strongRecOn with
    | ind r ih =>
      cases r with
      | zero => simp
      | succ r' =>
        cases r' with
        | zero =>
          simp
          have := hvals K; omega
        | succ r'' =>
          have hsub := ih r'' (by omega)
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hp := hpair_le (K + r'')
          rw [show K + r'' + 1 = K + (r'' + 1) by omega] at hp
          omega
  -- Prove summability, `1 < aperTail K ≤ 20`, and exact `3n - 1` recurrence!
  have hterm_majorant : ∀ K r : ℕ,
      (2 : ℝ) ^ (aperSum (K + r) - aperSum K) / (3 : ℝ) ^ (r + 1) ≤
      (2 / 3 : ℝ) * (29 / 30 : ℝ) ^ r := by
    intro K r
    have hd := hdrift K r
    have hsq : ((2 : ℝ) ^ (aperSum (K + r) - aperSum K)) ^ 2 ≤
        (2 * (29 / 10 : ℝ) ^ r) ^ 2 := by
      have h1 : ((2 : ℝ) ^ (aperSum (K + r) - aperSum K)) ^ 2 =
          (2 : ℝ) ^ (2 * (aperSum (K + r) - aperSum K)) := by rw [← pow_mul, mul_comm]
      have h2 : (2 : ℝ) ^ (2 * (aperSum (K + r) - aperSum K)) ≤ (2 : ℝ) ^ (3 * r + 1) :=
        pow_le_pow_right₀ (by norm_num) hd
      have h3 : (2 : ℝ) ^ (3 * r + 1) = 2 * (8 : ℝ) ^ r := by
        rw [pow_succ, pow_mul]; norm_num; ring
      have h4 : (2 * (29 / 10 : ℝ) ^ r) ^ 2 = 4 * (841 / 100 : ℝ) ^ r := by
        rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
      have h5 : (8 : ℝ) ^ r ≤ (841 / 100 : ℝ) ^ r :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) r
      rw [h1, h4]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 841 / 100) r]
    have hpow2 : (2 : ℝ) ^ (aperSum (K + r) - aperSum K) ≤ 2 * (29 / 10 : ℝ) ^ r := by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (aperSum (K + r) - aperSum K),
        pow_nonneg (by norm_num : (0 : ℝ) ≤ 29 / 10) r]
    rw [pow_succ]
    calc (2 : ℝ) ^ (aperSum (K + r) - aperSum K) / ((3 : ℝ) ^ r * 3)
        ≤ (2 * (29 / 10 : ℝ) ^ r) / ((3 : ℝ) ^ r * 3) :=
          div_le_div_of_nonneg_right hpow2 (by positivity)
      _ = (2 / 3 : ℝ) * ((29 / 10 : ℝ) ^ r / (3 : ℝ) ^ r) := by ring
      _ = (2 / 3 : ℝ) * (29 / 30 : ℝ) ^ r := by rw [← div_pow]; norm_num
  have htail_summable : ∀ K : ℕ,
      Summable (fun r : ℕ => (2 : ℝ) ^ (aperSum (K + r) - aperSum K) / (3 : ℝ) ^ (r + 1)) := by
    intro K
    exact Summable.of_nonneg_of_le (fun _ => by positivity) (hterm_majorant K)
      ((summable_geometric_of_lt_one (r := (29 / 30 : ℝ)) (by norm_num) (by norm_num)).mul_left (2 / 3))
  have htail_props : ∀ K : ℕ,
      1 < aperTail K ∧ aperTail K ≤ 20 ∧
      (2 : ℝ) ^ (aperSeq K) * aperTail (K + 1) = 3 * aperTail K - 1 := by
    intro K
    -- Upper bound `≤ 20` from geometric majorant `(2/3) * ∑ (29/30)^r = 20`.
    have hub : aperTail K ≤ 20 := by
      have hm := (summable_geometric_of_lt_one (r := (29 / 30 : ℝ)) (by norm_num) (by norm_num)).mul_left (2 / 3)
      have hle := Summable.tsum_le_tsum (hterm_majorant K) (htail_summable K) hm
      have hval : (∑' r : ℕ, (2 / 3 : ℝ) * (29 / 30 : ℝ) ^ r) = 20 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      unfold aperTail
      linarith
    -- Strict lower bound `1 < aperTail K`: `aperSum (K + r) - aperSum K ≥ r`, and strictly `>` once we hit an even non-square!
    have hlb : 1 < aperTail K := by
      have hgeom_sum : Summable (fun r : ℕ => (2 : ℝ) ^ r / (3 : ℝ) ^ (r + 1)) := by
        have hrew : (fun r : ℕ => (2 : ℝ) ^ r / (3 : ℝ) ^ (r + 1)) =
            fun r : ℕ => (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ r := by
          ext r; rw [div_pow, pow_succ]; ring
        rw [hrew]
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 3)
      have hgeom_val : (∑' r : ℕ, (2 : ℝ) ^ r / (3 : ℝ) ^ (r + 1)) = 1 := by
        have hrew : (fun r : ℕ => (2 : ℝ) ^ r / (3 : ℝ) ^ (r + 1)) =
            fun r : ℕ => (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ r := by
          ext r; rw [div_pow, pow_succ]; ring
        rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      have hge_r : ∀ r : ℕ, r ≤ aperSum (K + r) - aperSum K := by
        intro r
        rw [hdiff_eq K r]
        calc r = ∑ _j ∈ Finset.range r, 1 := by simp
          _ ≤ ∑ j ∈ Finset.range r, aperSeq (K + j) :=
              Finset.sum_le_sum fun j _ => by have := hvals (K + j); omega
      -- Find `j0` with `aperSeq (K + j0) = 2` (namely `4 * (K + 1)^2 + 2 = K + j0`).
      let m := K + 1
      let target := 4 * m * m + 2
      let j0 := target - K
      have hK_le_target : K ≤ target := by dsimp only [target, m]; nlinarith
      have hj0_eq : K + j0 = target := Nat.add_sub_cancel' hK_le_target
      have ha2 : aperSeq (K + j0) = 2 := by
        rw [hj0_eq]
        unfold aperSeq
        have hev : target % 2 = 0 := by
          change (4 * m * m + 2) % 2 = 0
          rw [show 4 * m * m + 2 = 2 * (2 * m * m + 1) by ring]
          exact Nat.mul_mod_right 2 _
        have hsq_ne : Nat.sqrt target * Nat.sqrt target ≠ target := by
          intro hsq
          let s := Nat.sqrt target
          have hsq' : s * s = 4 * m * m + 2 := hsq
          have hlo : 2 * m < s := by by_contra hle; push Not at hle; nlinarith
          have hhi : s < 2 * m + 1 := by by_contra hle; push Not at hle; dsimp only [m] at *; nlinarith
          omega
        simp [hev, hsq_ne]
      have hgt_at : j0 + 1 < aperSum (K + (j0 + 1)) - aperSum K := by
        rw [hdiff_eq K (j0 + 1), Finset.sum_range_succ, ha2]
        have hpre := hge_r j0
        rw [hdiff_eq K j0] at hpre
        omega
      unfold aperTail
      rw [← hgeom_val]
      refine Summable.tsum_lt_tsum (i := j0 + 1) ?_ ?_ hgeom_sum (htail_summable K)
      · intro r
        exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hge_r r)) (by positivity)
      · exact div_lt_div_of_pos_right (pow_lt_pow_right₀ (by norm_num) hgt_at) (by positivity)
    -- Exact `3n - 1` shadow recurrence `2^{aperSeq K} * aperTail (K + 1) = 3 * aperTail K - 1`!
    have hrec : (2 : ℝ) ^ (aperSeq K) * aperTail (K + 1) = 3 * aperTail K - 1 := by
      unfold aperTail
      have hsplit := (htail_summable K).tsum_eq_zero_add
      have h0 : (2 : ℝ) ^ (aperSum (K + 0) - aperSum K) / (3 : ℝ) ^ (0 + 1) = 1 / 3 := by
        simp
      rw [hsplit, h0]
      have hterm_shift : ∀ r : ℕ,
          (2 : ℝ) ^ (aperSum (K + (r + 1)) - aperSum K) / (3 : ℝ) ^ (r + 1 + 1) =
          ((2 : ℝ) ^ aperSeq K / 3) *
            ((2 : ℝ) ^ (aperSum ((K + 1) + r) - aperSum (K + 1)) / (3 : ℝ) ^ (r + 1)) := by
        intro r
        have hdiff_split : aperSum (K + (r + 1)) - aperSum K =
            aperSeq K + (aperSum ((K + 1) + r) - aperSum (K + 1)) := by
          rw [hdiff_eq K (r + 1), hdiff_eq (K + 1) r, Finset.sum_range_succ']
          simp only [add_zero]
          have hcongr : ∑ j ∈ Finset.range r, aperSeq (K + (j + 1)) =
              ∑ j ∈ Finset.range r, aperSeq (K + 1 + j) :=
            Finset.sum_congr rfl fun j _ => by congr 1; omega
          rw [hcongr]
          ring
        rw [hdiff_split, pow_add, pow_succ (3 : ℝ) (r + 1)]
        ring
      rw [tsum_congr hterm_shift, tsum_mul_left]
      ring
    exact ⟨hlb, hub, hrec⟩
  -- Finite-horizon `2`-adic realizability directly from Wave 18D's `syracuse_prefix_residue_count`!
  have hrealize : ∀ K : ℕ,
      let pat : List ℕ := List.ofFn (fun i : Fin K => aperSeq i.1)
      ∃! r : ℕ, r < 2 ^ (pat.sum + 1) ∧ r % 2 = 1 ∧
        ∀ n : ℕ, n % 2 = 1 → (syrValVec n K = pat ↔ n % 2 ^ (pat.sum + 1) = r) := by
    intro K
    set pat : List ℕ := List.ofFn (fun i : Fin K => aperSeq i.1)
    have hpos : ∀ a ∈ pat, 1 ≤ a := by
      intro a ha
      rw [List.mem_ofFn] at ha
      rcases ha with ⟨i, rfl⟩
      have := hvals i.1; omega
    have hlen : pat.length = K := List.length_ofFn
    simpa [hlen] using (syracuse_prefix_residue_count (c := 3) (by decide) pat hpos).1
  exact ⟨hvals, haper, hdrift, htail_props, hrealize⟩

end Pillar3DivergenceDriftAndSeparation

end Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler

/-! ## Public Theorem Axiom Audit (Every Public Theorem) -/

#print axioms Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler.syr_scaled_product_eq_sum
#print axioms Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler.divergent_c_infty_exists_iff
#print axioms Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler.divergent_poly_growth_has_finite_c_infty
#print axioms Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler.c_infty_monotonicity_reverses_on_3n_minus_1
#print axioms Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler.mahler_tail_series_and_three_n_minus_one_recurrence
#print axioms Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler.divergent_mahler_tail_gt_one
#print axioms Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler.divergent_simultaneous_two_adic_archimedean_lock
#print axioms Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler.divergent_rational_c_infty_forces_unbounded_2adic_denom
#print axioms Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler.divergent_no_bounded_denom_or_periodic_shadow
#print axioms Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler.divergent_no_monotone_a1_dominance
#print axioms Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler.divergent_syrIter_tendsto_atTop
#print axioms Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler.divergent_syracuse_limsup_le_log2_3
#print axioms Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler.divergent_two_adic_box_dim_and_5n1_separation
#print axioms Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler.wave24c_honest_wall
