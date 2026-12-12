import Collatz.Statement
import Collatz.Theory.SyracuseAndCircuits
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wave 33A — Global Potential & Mod-9 Test-Function Equivalences and Positive-Entropy `{12, 21}^ℕ` Kill

This module formally verifies three non-incremental global theorems anchored directly to frozen
`Collatz.iter` (`Collatz/Statement.lean`), with zero `sorry`, zero `admit`, zero `native_decide`,
and zero custom axioms:

1. **Pillar 1 — Nonlinear Ternary Transfer Potential `p_{k,m}(y)` & Global `Collatz.Conjecture` Reduction:**
   - Purely rational finite-depth, finite-exponent recurrence `potentialNum k m y : ℚ` and
     `potential k m y = potentialNum k m y / y`, with `potential_nonneg`, `potential_mono_depth`,
     `potential_mono_exponent`, exact periodicity mod `3^{k+1}` (`potentialNum_periodic`), and
     `potentialNum_le_two_pow` (`≤ 2^k`).
   - Exact sibling propagation inequality (`sibling_potential_propagation`): for every odd `x`,
     `V(syrStep x) - 5/21 ≥ (3x / (3x + 1)) * (V(x) - 5/21)`.
   - Universal cycle forcing (`cycle_forces_potential_ge_5_21`): EVERY odd point `x` on EVERY
     positive cycle of frozen `Collatz.iter` satisfies `PotentialAtLeast x (5/21)`, independent
     of cycle length, minimum, or logarithmic defect.
   - Universal divergence forcing (`divergent_forces_dyadic_potential_peak`): EVERY unbounded orbit
     forces a uniform positive lower bound `c > 0` on `max_{Y ≤ x < 2Y, x odd} V(x)` across all
     sufficiently large dyadic shells.
   - Global reduction (`conjecture_of_potential_criterion`):
     `PotentialCoreVerified → DyadicPotentialDecay → Collatz.Conjecture`.

2. **Pillar 2 — Exact Mod-9 Signed Test-Function Equivalence `L ↔ Collatz.Conjecture` & Control Violations:**
   - `finite_ramp` and `conjecture_of_test_caps` for finitely supported descending-ramp test functions
     `Test H f`.
   - Unconditional mod-9 arithmetic transfer estimate (`mod9_test_weight_ineq`):
     `M(f) ≤ 300 * modNineConstA + 90 * (6 * B(f) - M(f))`, isolating all excessive incoming weight
     to the two residue classes `m ≡ 2, 8 (mod 9)`.
   - Exact bi-implication (`mod9_signed_sublinear_iff_conjecture`):
     `(∀ ε > 0, ∃ H₀, ∀ H ≥ H₀, ∀ f, Test H f → 6 * B(f) - M(f) ≤ ε * H) ↔ Collatz.Conjecture`.
   - Exact control-map discrimination (`mod9_control_map_violations`): `3n - 1` (`17`-cycle),
     `5n + 1` (`17`-cycle), and `3n + 5` (`23`-cycle) all violate `L` linearly in `H`.

3. **Pillar 3 — Exact `9/8` Centered-Window Equivalence & Unconditional Positive-Entropy `{12, 21}^ℕ` Kill:**
   - Exact 5-step Collatz pairing (`paired_five_steps`):
     `3 ≤ u → b ≤ 1 → 8 * v = 9 * u + b → Collatz.iter 5 (2 * u - 5) = 2 * v - 5`.
   - Exact centered-window equivalence (`nine_eighths_orbit_iff_centered_window`):
     existence of an integer `8 u_{n+1} = 9 u_n + b_n` orbit (`b_n ∈ {0, 1}`, `u_n ≥ 3`) is
     equivalent to existence of `η > 0` with `|η (9/8)^n - round (η (9/8)^n)| ≤ 1/9` for all `n`.
   - Unconditional positive-entropy exclusion (`balanced_18_column_excludes_nine_eighths`):
     every binary word with balanced 18-row columns at arbitrarily large widths `L` excludes all
     `9/8` orbits (via `9^17 < 8^18` and `8^L ∣ V_0 + 9`), with exact branching count
     `C(17, 8) = 24310`, `24310^{1000} > 2^{14569}` (rate `> 0.857` bits/symbol), all 18
     Hausdorff-dimension cylinder inequalities (`balanced_18_branching_and_entropy_certificate`),
     and the `0 ↦ 01, 1 ↦ 10` substitution preserving balanced columns with every run `≤ 2`
     (`> 0.4285` bits/symbol, `thueDouble_preserves_balanced_18_and_bounded_runs`).
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace Collatz.Wave33.GlobalPotentialAndModNineEquivalences

open Collatz
open Collatz.Theory

/-! ## Section 0: Shared Elementary Helpers on Frozen `Collatz.iter` -/

section SharedHelpers

private theorem iter_add_33a (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => simpa [Nat.succ_add, Collatz.iter] using ih (Collatz.step n)

private theorem iter_halve_33a (a u : ℕ) :
    Collatz.iter a (2 ^ a * u) = u := by
  induction a with
  | zero => simp [Collatz.iter]
  | succ a ih =>
    have hstep : Collatz.step (2 ^ (a + 1) * u) = 2 ^ a * u := by
      unfold Collatz.step
      have hev : (2 ^ (a + 1) * u) % 2 = 0 := by
        rw [pow_succ', mul_assoc]
        exact Nat.mul_mod_right 2 _
      simp only [hev, ↓reduceIte]
      rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]
    show Collatz.iter a (Collatz.step (2 ^ (a + 1) * u)) = u
    rw [hstep]
    exact ih

private theorem step_pos_33a {n : ℕ} (hn : 0 < n) : 0 < Collatz.step n := by
  unfold Collatz.step
  split <;> omega

private theorem iter_pos_33a (k : ℕ) {n : ℕ} (hn : 0 < n) : 0 < Collatz.iter k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih => exact ih (step_pos_33a hn)

private theorem exists_odd_on_iter (n : ℕ) (hn : 0 < n) :
    ∃ a u : ℕ, 2 ^ a * u = n ∧ u % 2 = 1 ∧ Collatz.iter a n = u := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hev : n % 2 = 0
    · have hhalf : 0 < n / 2 := by omega
      obtain ⟨a, u, hmul, hodd, hiter⟩ := ih (n / 2) (by omega) hhalf
      refine ⟨a + 1, u, ?_, hodd, ?_⟩
      · rw [pow_succ', mul_assoc, hmul]; omega
      · rw [show a + 1 = 1 + a by omega, iter_add_33a]
        have h1 : Collatz.iter 1 n = n / 2 := by simp [Collatz.iter, Collatz.step, hev]
        rw [h1, hiter]
    · refine ⟨0, n, by simp, by omega, rfl⟩

private theorem syrStep_not_dvd_three (x : ℕ) : syrStep x % 3 ≠ 0 := by
  have hf := syrStep_factor x
  intro h3
  have : (2 ^ syrExp x * syrStep x) % 3 = 0 := by
    rw [Nat.mul_mod, h3, mul_zero, Nat.zero_mod]
  omega

private theorem syrIter_pos (k x : ℕ) (hx : x % 2 = 1) : 0 < syrIter k x := by
  have ho := syrIter_odd k x hx
  omega

private theorem syrIter_add (a b x : ℕ) :
    syrIter (a + b) x = syrIter b (syrIter a x) := by
  induction a generalizing x with
  | zero => simp [syrIter]
  | succ a ih => simpa [Nat.succ_add, syrIter] using ih (syrStep x)

private theorem syrIter_succ_right (k x : ℕ) :
    syrIter (k + 1) x = syrStep (syrIter k x) := by
  rw [syrIter_add]
  rfl

private theorem iter_between_syr_even {x : ℕ} (hx : x % 2 = 1) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r < syrExp x + 1) :
    Collatz.iter r x % 2 = 0 := by
  have hodd_step : Collatz.step x = 2 ^ syrExp x * syrStep x := by
    unfold Collatz.step
    rw [ite_eq_right (by omega), syrStep_factor]
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  have hsplit : 2 ^ syrExp x * syrStep x = 2 ^ j * (2 ^ (syrExp x - j) * syrStep x) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
  have hiter : Collatz.iter (j + 1) x = 2 ^ (syrExp x - j) * syrStep x := by
    rw [show j + 1 = 1 + j by omega, iter_add_33a]
    change Collatz.iter j (Collatz.step x) = _
    rw [hodd_step, hsplit, iter_halve_33a]
  rw [hiter]
  obtain ⟨t, ht⟩ : ∃ t, syrExp x - j = t + 1 := ⟨syrExp x - j - 1, by omega⟩
  rw [ht, pow_succ', mul_assoc]
  exact Nat.mul_mod_right 2 _

private def syrTime (k x : ℕ) : ℕ :=
  k + (syrPath k x).sum

private theorem syrTime_zero (x : ℕ) : syrTime 0 x = 0 := rfl

private theorem syrTime_succ (k x : ℕ) :
    syrTime (k + 1) x = syrTime k x + (syrExp (syrIter k x) + 1) := by
  induction k generalizing x with
  | zero => simp [syrTime, syrPath, syrIter]; omega
  | succ k ih =>
    have h1 : syrTime (k + 1 + 1) x = (syrExp x + 1) + syrTime (k + 1) (syrStep x) := by
      simp [syrTime, syrPath]; omega
    have h2 : syrTime (k + 1) x = (syrExp x + 1) + syrTime k (syrStep x) := by
      simp [syrTime, syrPath]; omega
    rw [h1, ih (syrStep x), h2]
    simp [syrIter]
    omega

private theorem syrTime_ge (k x : ℕ) : k ≤ syrTime k x := by
  unfold syrTime
  omega

private theorem iter_eq_syrIter_of_odd {x L : ℕ} (hx : x % 2 = 1) (hL : 0 < L)
    (hodd : Collatz.iter L x % 2 = 1) :
    ∃ K : ℕ, 0 < K ∧ syrTime K x = L ∧ syrIter K x = Collatz.iter L x := by
  have hex : ∃ k : ℕ, L < syrTime k x := ⟨L + 1, by have := syrTime_ge (L + 1) x; omega⟩
  let k₁ := Nat.find hex
  have hk₁_gt : L < syrTime k₁ x := Nat.find_spec hex
  have hk₁_pos : 0 < k₁ := by
    by_contra h0
    have hk0 : k₁ = 0 := by omega
    rw [hk0, syrTime_zero] at hk₁_gt
    omega
  let K := k₁ - 1
  have hK_le : syrTime K x ≤ L := by
    by_contra hlt
    exact Nat.find_min hex (show K < k₁ by omega) (by omega)
  have hK_lt : L < syrTime (K + 1) x := by
    have : K + 1 = k₁ := by omega
    rw [this]
    exact hk₁_gt
  have hEq : syrTime K x = L := by
    by_contra hne
    let r := L - syrTime K x
    have hr1 : 1 ≤ r := by omega
    have hr2 : r < syrExp (syrIter K x) + 1 := by
      rw [syrTime_succ] at hK_lt
      omega
    have hL_eq : L = syrTime K x + r := by omega
    have hiter_eq : Collatz.iter L x = Collatz.iter r (syrIter K x) := by
      rw [hL_eq, iter_add_33a, syrIter_eq_iter K x hx]
      rfl
    have hev := iter_between_syr_even (syrIter_odd K x hx) hr1 hr2
    rw [← hiter_eq] at hev
    omega
  have hK_pos : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    rw [hK0, syrTime_zero] at hEq
    omega
  refine ⟨K, hK_pos, hEq, ?_⟩
  rw [syrIter_eq_iter K x hx]
  exact congrArg (fun t => Collatz.iter t x) hEq

private theorem iter_le_three_mul_add_one_between {x : ℕ} (hx : x % 2 = 1) {r : ℕ}
    (hr : r < syrExp x + 1) :
    Collatz.iter r x ≤ 3 * x + 1 := by
  cases r with
  | zero => simp [Collatz.iter]; omega
  | succ j =>
    have hodd_step : Collatz.step x = 2 ^ syrExp x * syrStep x := by
      unfold Collatz.step
      rw [ite_eq_right (by omega), syrStep_factor]
    have hsplit : 2 ^ syrExp x * syrStep x = 2 ^ j * (2 ^ (syrExp x - j) * syrStep x) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
    have hiter : Collatz.iter (j + 1) x = 2 ^ (syrExp x - j) * syrStep x := by
      rw [show j + 1 = 1 + j by omega, iter_add_33a]
      change Collatz.iter j (Collatz.step x) = _
      rw [hodd_step, hsplit, iter_halve_33a]
    rw [hiter]
    have hpow : 2 ^ (syrExp x - j) ≤ 2 ^ syrExp x := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul := Nat.mul_le_mul_right (syrStep x) hpow
    rw [syrStep_factor] at hmul
    exact hmul

private theorem iter_bounded_of_syrIter_bounded {x M : ℕ} (hx : x % 2 = 1)
    (hM : ∀ k : ℕ, syrIter k x ≤ M) :
    ∀ t : ℕ, Collatz.iter t x ≤ 3 * M + 1 := by
  intro t
  have hex : ∃ k : ℕ, t < syrTime k x := ⟨t + 1, by have := syrTime_ge (t + 1) x; omega⟩
  let k₁ := Nat.find hex
  have hk₁_gt : t < syrTime k₁ x := Nat.find_spec hex
  have hk₁_pos : 0 < k₁ := by
    by_contra h0
    have hk0 : k₁ = 0 := by omega
    rw [hk0, syrTime_zero] at hk₁_gt
    omega
  let K := k₁ - 1
  have hK_le : syrTime K x ≤ t := by
    by_contra hlt
    exact Nat.find_min hex (show K < k₁ by omega) (by omega)
  have hK_lt : t < syrTime (K + 1) x := by
    have : K + 1 = k₁ := by omega
    rw [this]
    exact hk₁_gt
  let r := t - syrTime K x
  have hr : r < syrExp (syrIter K x) + 1 := by
    rw [syrTime_succ] at hK_lt
    omega
  have ht_eq : t = syrTime K x + r := by omega
  have hiter_eq : Collatz.iter t x = Collatz.iter r (syrIter K x) := by
    rw [ht_eq, iter_add_33a, syrIter_eq_iter K x hx]
    rfl
  rw [hiter_eq]
  have h1 := iter_le_three_mul_add_one_between (syrIter_odd K x hx) hr
  have h2 := hM K
  omega

private theorem nat_pow_ge_linear (d n : ℕ) (hd : 2 ≤ d) : n + 1 ≤ d ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : d ^ (n + 1) = d * d ^ n := by rw [pow_succ']
    nlinarith

private theorem rat_pow_lt_of_lt_one {r ε : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hε : 0 < ε) :
    ∃ n : ℕ, r ^ n < ε := by
  by_cases hrz : r = 0
  · refine ⟨1, ?_⟩
    simpa [hrz] using hε
  · have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
    have hinv_gt : 1 < r⁻¹ := one_lt_inv₀ hrp |>.mpr hr1
    have hd_pos : 0 < r⁻¹ - 1 := sub_pos.mpr hinv_gt
    -- Choose n so that 1 + n * (r⁻¹ - 1) > ε⁻¹
    obtain ⟨n, hn⟩ := exists_nat_gt ((ε⁻¹ : ℚ) / (r⁻¹ - 1))
    refine ⟨n, ?_⟩
    have hbern : ∀ k : ℕ, (1 : ℚ) + (k : ℚ) * (r⁻¹ - 1) ≤ (r⁻¹) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Nat.cast_add, Nat.cast_one]
        have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg k
        have hsq : (0 : ℚ) ≤ (k : ℚ) * (r⁻¹ - 1) ^ 2 := mul_nonneg hk0 (sq_nonneg _)
        nlinarith
    have hge : ε⁻¹ < (r⁻¹) ^ n := by
      have h1 : ε⁻¹ < (n : ℚ) * (r⁻¹ - 1) := (div_lt_iff₀ hd_pos).mp hn
      have h2 := hbern n
      linarith
    have hpow_pos : 0 < r ^ n := pow_pos hrp n
    have hinv_eq : (r⁻¹) ^ n = (r ^ n)⁻¹ := inv_pow r n
    rw [hinv_eq] at hge
    have hmul : r ^ n * ε⁻¹ < r ^ n * (r ^ n)⁻¹ := mul_lt_mul_of_pos_left hge hpow_pos
    rw [mul_inv_cancel₀ (ne_of_gt hpow_pos)] at hmul
    have hmul2 : r ^ n * ε⁻¹ * ε < 1 * ε := mul_lt_mul_of_pos_right hmul hε
    rwa [mul_assoc, inv_mul_cancel₀ (ne_of_gt hε), mul_one, one_mul] at hmul2

private theorem exists_nat_mul_ge_rat (c ε : ℚ) (hε : 0 < ε) :
    ∃ N : ℕ, c ≤ (N : ℚ) * ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (c / ε)
  refine ⟨N, ?_⟩
  exact le_of_lt ((div_lt_iff₀ hε).mp hN)

end SharedHelpers

/-! ## Section 1: Pillar 1 — Nonlinear Ternary Transfer Potential `p_{k,m}(y)` & Global Reduction -/

section Pillar1Potential

/-- Finite-depth (`k`), finite-exponent (`m`) rational numerator `p_{k,m}(y)` of the discounted
nonlinear ternary transfer potential. -/
def potentialNum : ℕ → ℕ → ℕ → ℚ
  | 0, _, y => if y % 3 = 0 then 0 else 1
  | k + 1, m, y =>
      max (if y % 3 = 0 then 0 else 1)
        (∑ a ∈ Finset.Icc 1 m,
          if (2 ^ a * y) % 3 = 1 then
            (3 : ℚ) / (2 : ℚ) ^ a * potentialNum k m ((2 ^ a * y - 1) / 3)
          else 0)

/-- The discounted inverse-tree potential `V_{k,m}(y) = p_{k,m}(y) / y`. -/
def potential (k m y : ℕ) : ℚ :=
  potentialNum k m y / (y : ℚ)

/-- Upper-envelope predicate: `V_{k,m}(x) ≤ q` for every finite depth `k` and exponent cutoff `m`. -/
def PotentialAtMost (x : ℕ) (q : ℚ) : Prop :=
  ∀ k m : ℕ, potential k m x ≤ q

/-- Lower-envelope predicate: `sup_{k,m} V_{k,m}(x) ≥ q`, expressed purely in `ℚ`. -/
def PotentialAtLeast (x : ℕ) (q : ℚ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ k m : ℕ, q - ε < potential k m x

/-- Hypothesis A: every odd integer reaching the universal cycle threshold `5/21` reaches `1`. -/
def PotentialCoreVerified : Prop :=
  ∀ x : ℕ, x % 2 = 1 → PotentialAtLeast x (5 / 21) → ∃ k : ℕ, Collatz.iter k x = 1

/-- Hypothesis B: `liminf_{j → ∞} max_{2^j ≤ x < 2^{j+1}, x odd} V(x) = 0`. -/
def DyadicPotentialDecay : Prop :=
  ∀ ε : ℚ, 0 < ε → ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧
    ∀ x : ℕ, 2 ^ j ≤ x → x < 2 ^ (j + 1) → x % 2 = 1 → PotentialAtMost x ε

theorem potentialNum_nonneg (k m y : ℕ) : 0 ≤ potentialNum k m y := by
  induction k generalizing y with
  | zero =>
    unfold potentialNum
    split <;> norm_num
  | succ k _ =>
    unfold potentialNum
    apply le_max_of_le_left
    split <;> norm_num

theorem potential_nonneg (k m y : ℕ) : 0 ≤ potential k m y := by
  unfold potential
  exact div_nonneg (potentialNum_nonneg k m y) (Nat.cast_nonneg y)

private theorem potentialNum_mono_depth_step (k m y : ℕ) :
    potentialNum k m y ≤ potentialNum (k + 1) m y := by
  induction k generalizing y with
  | zero =>
    unfold potentialNum
    exact le_max_left _ _
  | succ k ih =>
    unfold potentialNum
    apply max_le_max_left
    apply Finset.sum_le_sum
    intro a _
    split
    · exact mul_le_mul_of_nonneg_left (ih _) (by positivity)
    · exact le_rfl

theorem potentialNum_mono_depth {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (m y : ℕ) :
    potentialNum k₁ m y ≤ potentialNum k₂ m y := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (potentialNum_mono_depth_step _ m y)

theorem potential_mono_depth {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (m y : ℕ) :
    potential k₁ m y ≤ potential k₂ m y := by
  unfold potential
  exact div_le_div_of_nonneg_right (potentialNum_mono_depth hk m y) (Nat.cast_nonneg y)

private theorem potentialNum_mono_exponent_step (k m y : ℕ) :
    potentialNum k m y ≤ potentialNum k (m + 1) y := by
  induction k generalizing y with
  | zero => exact le_rfl
  | succ k ih =>
    unfold potentialNum
    apply max_le_max_left
    have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 (m + 1) := by
      intro a ha
      simp only [Finset.mem_Icc] at ha ⊢
      omega
    calc
      ∑ a ∈ Finset.Icc 1 m,
          (if (2 ^ a * y) % 3 = 1 then
            (3 : ℚ) / (2 : ℚ) ^ a * potentialNum k m ((2 ^ a * y - 1) / 3)
          else 0)
        ≤ ∑ a ∈ Finset.Icc 1 m,
            (if (2 ^ a * y) % 3 = 1 then
              (3 : ℚ) / (2 : ℚ) ^ a * potentialNum k (m + 1) ((2 ^ a * y - 1) / 3)
            else 0) := by
          apply Finset.sum_le_sum
          intro a _
          split
          · exact mul_le_mul_of_nonneg_left (ih _) (by positivity)
          · exact le_rfl
      _ ≤ ∑ a ∈ Finset.Icc 1 (m + 1),
            (if (2 ^ a * y) % 3 = 1 then
              (3 : ℚ) / (2 : ℚ) ^ a * potentialNum k (m + 1) ((2 ^ a * y - 1) / 3)
            else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro a _ _
          split
          · exact mul_nonneg (by positivity) (potentialNum_nonneg _ _ _)
          · exact le_rfl

theorem potentialNum_mono_exponent (k : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (y : ℕ) :
    potentialNum k m₁ y ≤ potentialNum k m₂ y := by
  induction hm with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (potentialNum_mono_exponent_step k _ y)

theorem potential_mono_exponent (k : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (y : ℕ) :
    potential k m₁ y ≤ potential k m₂ y := by
  unfold potential
  exact div_le_div_of_nonneg_right (potentialNum_mono_exponent k hm y) (Nat.cast_nonneg y)

/-- Exact periodicity modulo `3^{k+1}` of `potentialNum k m y`. -/
theorem potentialNum_periodic (k m y₁ y₂ : ℕ)
    (hmod : y₁ % 3 ^ (k + 1) = y₂ % 3 ^ (k + 1)) :
    potentialNum k m y₁ = potentialNum k m y₂ := by
  induction k generalizing y₁ y₂ with
  | zero =>
    simp only [zero_add, pow_one] at hmod
    unfold potentialNum
    simp [hmod]
  | succ k ih =>
    have hmod3 : y₁ % 3 = y₂ % 3 := by
      have hdvd : 3 ∣ 3 ^ (k + 2) := dvd_pow_self 3 (by omega)
      have h1 := Nat.mod_mod_of_dvd y₁ hdvd
      have h2 := Nat.mod_mod_of_dvd y₂ hdvd
      rw [← h1, ← h2, hmod]
    unfold potentialNum
    congr 1
    · simp [hmod3]
    · apply Finset.sum_congr rfl
      intro a _
      have hcond : (2 ^ a * y₁) % 3 = (2 ^ a * y₂) % 3 := by
        rw [Nat.mul_mod (2 ^ a) y₁, Nat.mul_mod (2 ^ a) y₂, hmod3]
      by_cases h1 : (2 ^ a * y₁) % 3 = 1
      · have h2 : (2 ^ a * y₂) % 3 = 1 := hcond ▸ h1
        rw [ite_eq_left h1, ite_eq_left h2]
        congr 1
        apply ih
        have hmul_mod : (2 ^ a * y₁) % 3 ^ (k + 2) = (2 ^ a * y₂) % 3 ^ (k + 2) := by
          rw [Nat.mul_mod (2 ^ a) y₁, Nat.mul_mod (2 ^ a) y₂, hmod]
        have h1mod : 0 < (2 ^ a * y₁) % 3 ^ (k + 2) := by
          by_contra hle
          have hz : (2 ^ a * y₁) % 3 ^ (k + 2) = 0 := by omega
          have hdvd3 : 3 ∣ 3 ^ (k + 2) := dvd_pow_self 3 (by omega)
          have h3 := Nat.mod_mod_of_dvd (2 ^ a * y₁) hdvd3
          rw [hz, Nat.zero_mod] at h3
          omega
        have h2mod : 0 < (2 ^ a * y₂) % 3 ^ (k + 2) := by omega
        have hsub_mod : (2 ^ a * y₁ - 1) % 3 ^ (k + 2) = (2 ^ a * y₂ - 1) % 3 ^ (k + 2) := by
          have hq1 := Nat.div_add_mod (2 ^ a * y₁) (3 ^ (k + 2))
          have hq2 := Nat.div_add_mod (2 ^ a * y₂) (3 ^ (k + 2))
          have hrem1 : 2 ^ a * y₁ - 1 = 3 ^ (k + 2) * (2 ^ a * y₁ / 3 ^ (k + 2)) +
              ((2 ^ a * y₁) % 3 ^ (k + 2) - 1) := by omega
          have hrem2 : 2 ^ a * y₂ - 1 = 3 ^ (k + 2) * (2 ^ a * y₂ / 3 ^ (k + 2)) +
              ((2 ^ a * y₂) % 3 ^ (k + 2) - 1) := by omega
          have hlt1 : (2 ^ a * y₁) % 3 ^ (k + 2) - 1 < 3 ^ (k + 2) := by
            have := Nat.mod_lt (2 ^ a * y₁) (show 0 < 3 ^ (k + 2) by positivity)
            omega
          have hlt2 : (2 ^ a * y₂) % 3 ^ (k + 2) - 1 < 3 ^ (k + 2) := by
            have := Nat.mod_lt (2 ^ a * y₂) (show 0 < 3 ^ (k + 2) by positivity)
            omega
          rw [hrem1, hrem2, Nat.mul_add_mod, Nat.mul_add_mod,
            Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, hmul_mod]
        have hpow : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by ring
        rw [hpow] at hsub_mod
        have hd1 : 2 ^ a * y₁ - 1 = 3 * ((2 ^ a * y₁ - 1) / 3) := by omega
        have hd2 : 2 ^ a * y₂ - 1 = 3 * ((2 ^ a * y₂ - 1) / 3) := by omega
        rw [hd1, hd2, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hsub_mod
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hsub_mod
      · have h2 : (2 ^ a * y₂) % 3 ≠ 1 := by omega
        rw [ite_eq_right h1, ite_eq_right h2]

private theorem sum_Icc_succ (m : ℕ) (f : ℕ → ℚ) :
    (∑ a ∈ Finset.Icc 1 (m + 1), f a) = (∑ a ∈ Finset.Icc 1 m, f a) + f (m + 1) := by
  have hdisj : m + 1 ∉ Finset.Icc 1 m := by simp
  have heq : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [heq, Finset.sum_insert hdisj, add_comm]

private theorem sum_even_weights_eq (m : ℕ) :
    (∑ a ∈ Finset.Icc 1 m, if a % 2 = 0 then (3 : ℚ) / (2 : ℚ) ^ a else 0) =
      1 - ((1 : ℚ) / 4) ^ (m / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ, ih]
    by_cases hev : (m + 1) % 2 = 0
    · rw [ite_eq_left hev]
      obtain ⟨k, hk⟩ : ∃ k, m + 1 = 2 * (k + 1) := ⟨(m + 1) / 2 - 1, by omega⟩
      have hm_div : m / 2 = k := by omega
      have hmp1_div : (m + 1) / 2 = k + 1 := by omega
      rw [hm_div, hmp1_div, hk]
      have hpow : ((2 : ℚ) ^ (2 * (k + 1))) = 4 * (4 : ℚ) ^ k := by
        rw [mul_add, mul_one, pow_add, pow_mul]
        norm_num
        ring
      rw [hpow, pow_succ]
      have h4 : ((1 : ℚ) / 4) ^ k = ((4 : ℚ) ^ k)⁻¹ := by
        rw [one_div, inv_pow]
      rw [h4]
      field_simp
      ring
    · rw [ite_eq_right hev]
      have hdiv : (m + 1) / 2 = m / 2 := by omega
      rw [hdiv, add_zero]

private theorem sum_odd_weights_eq (m : ℕ) :
    (∑ a ∈ Finset.Icc 1 m, if a % 2 = 1 then (3 : ℚ) / (2 : ℚ) ^ a else 0) =
      2 * (1 - ((1 : ℚ) / 4) ^ ((m + 1) / 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ, ih]
    by_cases hodd : (m + 1) % 2 = 1
    · rw [ite_eq_left hodd]
      obtain ⟨k, hk⟩ : ∃ k, m + 1 = 2 * k + 1 := ⟨m / 2, by omega⟩
      have hm_div : (m + 1) / 2 = k := by omega
      have hmp1_div : (m + 1 + 1) / 2 = k + 1 := by omega
      rw [hm_div, hmp1_div, hk]
      have hpow : ((2 : ℚ) ^ (2 * k + 1)) = 2 * (4 : ℚ) ^ k := by
        rw [pow_add, pow_mul]
        norm_num
        ring
      rw [hpow, pow_succ]
      have h4 : ((1 : ℚ) / 4) ^ k = ((4 : ℚ) ^ k)⁻¹ := by
        rw [one_div, inv_pow]
      rw [h4]
      field_simp
      ring
    · rw [ite_eq_right hodd]
      have hdiv : (m + 1 + 1) / 2 = (m + 1) / 2 := by omega
      rw [hdiv, add_zero]

private theorem two_pow_mod_three (a : ℕ) : 2 ^ a % 3 = if a % 2 = 0 then 1 else 2 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

private theorem sum_eligible_weights_le_two (m y : ℕ) :
    (∑ a ∈ Finset.Icc 1 m, if (2 ^ a * y) % 3 = 1 then (3 : ℚ) / (2 : ℚ) ^ a else 0) ≤ 2 := by
  have hy3 : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases hy3 with h0 | h1 | h2
  · have hzero : ∀ a ∈ Finset.Icc 1 m,
        (if (2 ^ a * y) % 3 = 1 then (3 : ℚ) / (2 : ℚ) ^ a else 0) = 0 := by
      intro a _
      have : (2 ^ a * y) % 3 = 0 := by rw [Nat.mul_mod, h0]; simp
      rw [ite_eq_right (by omega)]
    rw [Finset.sum_eq_zero hzero]
    norm_num
  · have hcongr : ∀ a ∈ Finset.Icc 1 m,
        (if (2 ^ a * y) % 3 = 1 then (3 : ℚ) / (2 : ℚ) ^ a else 0) =
        (if a % 2 = 0 then (3 : ℚ) / (2 : ℚ) ^ a else 0) := by
      intro a _
      by_cases ha : a % 2 = 0
      · have hm : (2 ^ a * y) % 3 = 1 := by
          rw [Nat.mul_mod, two_pow_mod_three, ite_eq_left ha, h1]
        rw [ite_eq_left hm, ite_eq_left ha]
      · have hm : (2 ^ a * y) % 3 = 2 := by
          rw [Nat.mul_mod, two_pow_mod_three, ite_eq_right ha, h1]
        rw [ite_eq_right (by omega), ite_eq_right ha]
    rw [Finset.sum_congr rfl hcongr, sum_even_weights_eq]
    have hnn : (0 : ℚ) ≤ ((1 : ℚ) / 4) ^ (m / 2) := by positivity
    linarith
  · have hcongr : ∀ a ∈ Finset.Icc 1 m,
        (if (2 ^ a * y) % 3 = 1 then (3 : ℚ) / (2 : ℚ) ^ a else 0) =
        (if a % 2 = 1 then (3 : ℚ) / (2 : ℚ) ^ a else 0) := by
      intro a _
      by_cases ha : a % 2 = 0
      · have hm : (2 ^ a * y) % 3 = 2 := by
          rw [Nat.mul_mod, two_pow_mod_three, ite_eq_left ha, h2]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · have hm : (2 ^ a * y) % 3 = 1 := by
          rw [Nat.mul_mod, two_pow_mod_three, ite_eq_right ha, h2]
        rw [ite_eq_left hm, ite_eq_left (by omega)]
    rw [Finset.sum_congr rfl hcongr, sum_odd_weights_eq]
    have hnn : (0 : ℚ) ≤ ((1 : ℚ) / 4) ^ ((m + 1) / 2) := by positivity
    linarith

/-- Uniform depth upper bound `p_{k,m}(y) ≤ 2^k`. -/
theorem potentialNum_le_two_pow (k m y : ℕ) :
    potentialNum k m y ≤ (2 : ℚ) ^ k := by
  induction k generalizing y with
  | zero =>
    unfold potentialNum
    split <;> norm_num
  | succ k ih =>
    unfold potentialNum
    apply max_le
    · have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ (k + 1) := by
        have : (1 : ℚ) ≤ 2 := by norm_num
        exact one_le_pow₀ this
      split <;> linarith
    · calc
        ∑ a ∈ Finset.Icc 1 m,
            (if (2 ^ a * y) % 3 = 1 then
              (3 : ℚ) / (2 : ℚ) ^ a * potentialNum k m ((2 ^ a * y - 1) / 3)
            else 0)
          ≤ ∑ a ∈ Finset.Icc 1 m,
              ((if (2 ^ a * y) % 3 = 1 then (3 : ℚ) / (2 : ℚ) ^ a else 0) * (2 : ℚ) ^ k) := by
            apply Finset.sum_le_sum
            intro a _
            split
            · exact mul_le_mul_of_nonneg_left (ih _) (by positivity)
            · simp
        _ = (∑ a ∈ Finset.Icc 1 m,
              if (2 ^ a * y) % 3 = 1 then (3 : ℚ) / (2 : ℚ) ^ a else 0) * (2 : ℚ) ^ k := by
            rw [← Finset.sum_mul]
        _ ≤ 2 * (2 : ℚ) ^ k := by
            exact mul_le_mul_of_nonneg_right (sum_eligible_weights_le_two m y) (by positivity)
        _ = (2 : ℚ) ^ (k + 1) := by rw [pow_succ']

private theorem four_pow_sub_one_mod_nine (j : ℕ) :
    (4 ^ j - 1) % 9 = (3 * j) % 9 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hge : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by decide)
    have heq : 4 ^ (j + 1) - 1 = 4 * (4 ^ j - 1) + 3 := by
      rw [pow_succ']
      omega
    rw [heq, Nat.add_mod, Nat.mul_mod, ih, ← Nat.mul_mod, ← Nat.add_mod]
    have h12 : 4 * (3 * j) + 3 = 9 * j + 3 * (j + 1) := by ring
    rw [h12, Nat.mul_add_mod]

private theorem sibling_residue (x j : ℕ) :
    ((4 ^ j * (3 * x + 1) - 1) / 3) % 3 = (x + j) % 3 := by
  have hge : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by decide)
  have h4mod : (4 ^ j - 1) % 3 = 0 := by
    have h9 := four_pow_sub_one_mod_nine j
    have hdvd : 3 ∣ 9 := by decide
    have := Nat.mod_mod_of_dvd (4 ^ j - 1) hdvd
    rw [h9] at this
    have h3 : (3 * j) % 9 % 3 = 0 := by
      rw [Nat.mod_mod_of_dvd (3 * j) hdvd]
      exact Nat.mul_mod_right 3 j
    omega
  have hmul : 4 ^ j * (3 * x + 1) = 3 * (4 ^ j * x) + 4 ^ j := by ring
  have hdecomp : 4 ^ j * (3 * x + 1) - 1 = 3 * (4 ^ j * x + (4 ^ j - 1) / 3) := by omega
  have hdiv : (4 ^ j * (3 * x + 1) - 1) / 3 = 4 ^ j * x + (4 ^ j - 1) / 3 := by
    rw [hdecomp, Nat.mul_div_right _ (by decide)]
  rw [hdiv]
  have h4j_mod3 : 4 ^ j % 3 = 1 := by omega
  have hq_mod3 : ((4 ^ j - 1) / 3) % 3 = j % 3 := by
    have h9 := four_pow_sub_one_mod_nine j
    have hd : 4 ^ j - 1 = 3 * ((4 ^ j - 1) / 3) := by omega
    rw [hd, show (9 : ℕ) = 3 * 3 by decide, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h9
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h9
  rw [Nat.add_mod, Nat.mul_mod, h4j_mod3, hq_mod3, one_mul, Nat.mod_mod]
  rw [← Nat.add_mod]

private theorem geom_sum_inv_sixtyfour (B : ℕ) :
    (∑ t ∈ Finset.range B, (5 : ℚ) / 64 * ((1 : ℚ) / 64) ^ t) =
      (5 : ℚ) / 63 * (1 - ((1 : ℚ) / 64) ^ B) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Finite-table sibling propagation inequality with explicit geometric remainder `64^{-B}`. -/
theorem finite_sibling_potential_bound {x : ℕ} (hx : x % 2 = 1) (k m_x B : ℕ) :
    (3 * (x : ℚ) / (3 * (x : ℚ) + 1)) * potential k m_x x +
      (5 : ℚ) / (21 * (3 * (x : ℚ) + 1)) * (1 - ((1 : ℚ) / 64) ^ B) ≤
      potential (k + 1) (max m_x (syrExp x + 6 * B)) (syrStep x) := by
  set a₀ := syrExp x
  set y := syrStep x
  set m := max m_x (a₀ + 6 * B)
  have ha₀_pos : 1 ≤ a₀ := syrExp_pos hx
  have hx_pos : (0 : ℚ) < x := Nat.cast_pos.mpr (by omega)
  have hy_pos : (0 : ℚ) < y := by
    have := syrStep_odd x
    exact Nat.cast_pos.mpr (by omega)
  have hfac : (2 : ℚ) ^ a₀ * (y : ℚ) = 3 * (x : ℚ) + 1 := by
    exact_mod_cast syrStep_factor x
  let term : ℕ → ℚ := fun a =>
    if (2 ^ a * y) % 3 = 1 then
      (3 : ℚ) / (2 : ℚ) ^ a * potentialNum k m ((2 ^ a * y - 1) / 3)
    else 0
  have hterm_nonneg : ∀ a, 0 ≤ term a := by
    intro a
    dsimp only [term]
    split
    · exact mul_nonneg (by positivity) (potentialNum_nonneg _ _ _)
    · exact le_rfl
  -- Subset of exponents inside Icc 1 m: {a₀} ∪ {a₀ + 2*j | j ∈ Icc 1 (3*B)}
  let sibSet : Finset ℕ := (Finset.Icc 1 (3 * B)).image (fun j => a₀ + 2 * j)
  let S : Finset ℕ := insert a₀ sibSet
  have ha₀_not_mem : a₀ ∉ sibSet := by
    simp only [sibSet, Finset.mem_image, Finset.mem_Icc]
    rintro ⟨j, ⟨hj1, _⟩, heq⟩
    omega
  have hS_sub : S ⊆ Finset.Icc 1 m := by
    intro a ha
    simp only [S, sibSet, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at ha ⊢
    rcases ha with rfl | ⟨j, ⟨hj1, hj2⟩, rfl⟩
    · exact ⟨ha₀_pos, le_trans (by omega) (le_max_right m_x _)⟩
    · exact ⟨by omega, le_trans (by omega) (le_max_right m_x _)⟩
  have hpot_ge : (∑ a ∈ S, term a) / (y : ℚ) ≤ potential (k + 1) m y := by
    unfold potential potentialNum
    apply div_le_div_of_nonneg_right _ (le_of_lt hy_pos)
    apply le_max_of_le_right
    exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun a _ _ => hterm_nonneg a)
  -- Evaluate term at a₀
  have hterm_a₀ : term a₀ = (3 : ℚ) / (2 : ℚ) ^ a₀ * potentialNum k m x := by
    dsimp only [term]
    have h2y : 2 ^ a₀ * y = 3 * x + 1 := syrStep_factor x
    have hmod : (2 ^ a₀ * y) % 3 = 1 := by omega
    have hdiv : (2 ^ a₀ * y - 1) / 3 = x := by omega
    rw [ite_eq_left hmod, hdiv]
  have hmain_ge :
      (3 * (x : ℚ) / (3 * (x : ℚ) + 1)) * potential k m_x x ≤ term a₀ / (y : ℚ) := by
    rw [hterm_a₀]
    have hmono : potentialNum k m_x x ≤ potentialNum k m x :=
      potentialNum_mono_exponent k (le_max_left m_x _) x
    have hmul : (3 : ℚ) / (2 : ℚ) ^ a₀ * potentialNum k m_x x / (y : ℚ) ≤
        (3 : ℚ) / (2 : ℚ) ^ a₀ * potentialNum k m x / (y : ℚ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hy_pos)
      exact mul_le_mul_of_nonneg_left hmono (by positivity)
    refine le_trans ?_ hmul
    unfold potential
    have h3x1 : (3 * (x : ℚ) + 1) ≠ 0 := by positivity
    have h2a : (2 : ℚ) ^ a₀ ≠ 0 := by positivity
    have hy0 : (y : ℚ) ≠ 0 := ne_of_gt hy_pos
    have hx0 : (x : ℚ) ≠ 0 := ne_of_gt hx_pos
    rw [← hfac]
    field_simp
    exact le_rfl
  -- Evaluate sum over sibSet using blocks of 3
  have hinj : Set.InjOn (fun j => a₀ + 2 * j) (Finset.Icc 1 (3 * B) : Set ℕ) := by
    intro j₁ _ j₂ _ heq
    dsimp only at heq
    omega
  have hsib_eq :
      (∑ a ∈ sibSet, term a) = ∑ j ∈ Finset.Icc 1 (3 * B), term (a₀ + 2 * j) := by
    exact Finset.sum_image (fun j₁ hj₁ j₂ hj₂ h => hinj hj₁ hj₂ h)
  -- Lower bound term (a₀ + 2 * j)
  have hterm_sib : ∀ j : ℕ, 1 ≤ j →
      (if (x + j) % 3 = 0 then (0 : ℚ) else (3 : ℚ) / ((2 : ℚ) ^ a₀ * (4 : ℚ) ^ j)) ≤
        term (a₀ + 2 * j) := by
    intro j hj
    dsimp only [term]
    have h2pow : 2 ^ (a₀ + 2 * j) * y = 4 ^ j * (3 * x + 1) := by
      rw [pow_add, mul_right_comm, syrStep_factor x, pow_mul]
      ring
    have h4j : 4 ^ j % 3 = 1 := by
      have := two_pow_mod_three (2 * j)
      rw [pow_mul] at this
      simpa using this
    have hmod1 : (2 ^ (a₀ + 2 * j) * y) % 3 = 1 := by
      rw [h2pow, Nat.mul_mod, h4j]
      omega
    rw [ite_eq_left hmod1]
    have hres : ((2 ^ (a₀ + 2 * j) * y - 1) / 3) % 3 = (x + j) % 3 := by
      rw [h2pow]
      exact sibling_residue x j
    split_ifs with h0
    · exact mul_nonneg (by positivity) (potentialNum_nonneg _ _ _)
    · have hge1 : (1 : ℚ) ≤ potentialNum k m ((2 ^ (a₀ + 2 * j) * y - 1) / 3) := by
        have h0le := potentialNum_mono_depth (Nat.zero_le k) m ((2 ^ (a₀ + 2 * j) * y - 1) / 3)
        have h0eq : potentialNum 0 m ((2 ^ (a₀ + 2 * j) * y - 1) / 3) = 1 := by
          unfold potentialNum
          rw [hres, ite_eq_right h0]
        linarith
      have hpow_q : (2 : ℚ) ^ (a₀ + 2 * j) = (2 : ℚ) ^ a₀ * (4 : ℚ) ^ j := by
        rw [pow_add, pow_mul]
        norm_num
      rw [hpow_q]
      calc
        (3 : ℚ) / ((2 : ℚ) ^ a₀ * (4 : ℚ) ^ j)
          = (3 : ℚ) / ((2 : ℚ) ^ a₀ * (4 : ℚ) ^ j) * 1 := by ring
        _ ≤ (3 : ℚ) / ((2 : ℚ) ^ a₀ * (4 : ℚ) ^ j) *
            potentialNum k m ((2 ^ (a₀ + 2 * j) * y - 1) / 3) :=
          mul_le_mul_of_nonneg_left hge1 (by positivity)
  -- Block sum over t ∈ range B
  let g : ℕ → ℚ := fun j =>
    if (x + j) % 3 = 0 then 0 else (3 : ℚ) / ((2 : ℚ) ^ a₀ * (4 : ℚ) ^ j)
  have htriple : ∀ t : ℕ,
      (3 : ℚ) / (2 : ℚ) ^ a₀ * ((5 : ℚ) / 64 * ((1 : ℚ) / 64) ^ t) ≤
        g (3 * t + 1) + g (3 * t + 2) + g (3 * t + 3) := by
    intro t
    dsimp only [g]
    have h4_1 : (4 : ℚ) ^ (3 * t + 1) = 4 * (64 : ℚ) ^ t := by
      rw [pow_add, pow_mul]; norm_num; ring
    have h4_2 : (4 : ℚ) ^ (3 * t + 2) = 16 * (64 : ℚ) ^ t := by
      rw [pow_add, pow_mul]; norm_num; ring
    have h4_3 : (4 : ℚ) ^ (3 * t + 3) = 64 * (64 : ℚ) ^ t := by
      rw [pow_add, pow_mul]; norm_num; ring
    have h64 : ((1 : ℚ) / 64) ^ t = ((64 : ℚ) ^ t)⁻¹ := by rw [one_div, inv_pow]
    have hpos : (0 : ℚ) < (2 : ℚ) ^ a₀ * (64 : ℚ) ^ t := by positivity
    have hxmod : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hxmod with h0 | h1 | h2
    · have c1 : (x + (3 * t + 1)) % 3 ≠ 0 := by omega
      have c2 : (x + (3 * t + 2)) % 3 ≠ 0 := by omega
      have c3 : (x + (3 * t + 3)) % 3 = 0 := by omega
      rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3, h4_1, h4_2, h64]
      have hle : (3 : ℚ) / (2 : ℚ) ^ a₀ * (5 / 64 * ((64 : ℚ) ^ t)⁻¹) ≤
          (3 : ℚ) / ((2 : ℚ) ^ a₀ * (4 * (64 : ℚ) ^ t)) +
          (3 : ℚ) / ((2 : ℚ) ^ a₀ * (16 * (64 : ℚ) ^ t)) + 0 := by
        have hdiff : (3 : ℚ) / ((2 : ℚ) ^ a₀ * (4 * (64 : ℚ) ^ t)) +
            (3 : ℚ) / ((2 : ℚ) ^ a₀ * (16 * (64 : ℚ) ^ t)) -
            (3 : ℚ) / (2 : ℚ) ^ a₀ * (5 / 64 * ((64 : ℚ) ^ t)⁻¹) =
            (45 : ℚ) / (64 * ((2 : ℚ) ^ a₀ * (64 : ℚ) ^ t)) := by
          field_simp; ring
        have hnn : (0 : ℚ) ≤ (45 : ℚ) / (64 * ((2 : ℚ) ^ a₀ * (64 : ℚ) ^ t)) := by positivity
        linarith
      exact hle
    · have c1 : (x + (3 * t + 1)) % 3 ≠ 0 := by omega
      have c2 : (x + (3 * t + 2)) % 3 = 0 := by omega
      have c3 : (x + (3 * t + 3)) % 3 ≠ 0 := by omega
      rw [ite_eq_right c1, ite_eq_left c2, ite_eq_right c3, h4_1, h4_3, h64]
      have hdiff : (3 : ℚ) / ((2 : ℚ) ^ a₀ * (4 * (64 : ℚ) ^ t)) + 0 +
          (3 : ℚ) / ((2 : ℚ) ^ a₀ * (64 * (64 : ℚ) ^ t)) -
          (3 : ℚ) / (2 : ℚ) ^ a₀ * (5 / 64 * ((64 : ℚ) ^ t)⁻¹) =
          (36 : ℚ) / (64 * ((2 : ℚ) ^ a₀ * (64 : ℚ) ^ t)) := by
        field_simp; ring
      have hnn : (0 : ℚ) ≤ (36 : ℚ) / (64 * ((2 : ℚ) ^ a₀ * (64 : ℚ) ^ t)) := by positivity
      linarith
    · have c1 : (x + (3 * t + 1)) % 3 = 0 := by omega
      have c2 : (x + (3 * t + 2)) % 3 ≠ 0 := by omega
      have c3 : (x + (3 * t + 3)) % 3 ≠ 0 := by omega
      rw [ite_eq_left c1, ite_eq_right c2, ite_eq_right c3, h4_2, h4_3, h64]
      have heq : 0 + (3 : ℚ) / ((2 : ℚ) ^ a₀ * (16 * (64 : ℚ) ^ t)) +
          (3 : ℚ) / ((2 : ℚ) ^ a₀ * (64 * (64 : ℚ) ^ t)) =
          (3 : ℚ) / (2 : ℚ) ^ a₀ * (5 / 64 * ((64 : ℚ) ^ t)⁻¹) := by
        field_simp; ring
      linarith
  have hblock_sum : ∀ n : ℕ,
      (∑ t ∈ Finset.range n, (g (3 * t + 1) + g (3 * t + 2) + g (3 * t + 3))) =
        ∑ j ∈ Finset.Icc 1 (3 * n), g j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : 3 * (n + 1) = 3 * n + 3 := by omega
      rw [h1, sum_Icc_succ, sum_Icc_succ, sum_Icc_succ]
      ring
  have hsib_ge :
      (5 : ℚ) / (21 * (3 * (x : ℚ) + 1)) * (1 - ((1 : ℚ) / 64) ^ B) ≤
        (∑ a ∈ sibSet, term a) / (y : ℚ) := by
    have hsum_le :
        (3 : ℚ) / (2 : ℚ) ^ a₀ * ((5 : ℚ) / 63 * (1 - ((1 : ℚ) / 64) ^ B)) ≤
          ∑ a ∈ sibSet, term a := by
      rw [hsib_eq, ← geom_sum_inv_sixtyfour B, Finset.mul_sum]
      calc
        ∑ t ∈ Finset.range B, (3 : ℚ) / (2 : ℚ) ^ a₀ * ((5 : ℚ) / 64 * ((1 : ℚ) / 64) ^ t)
          ≤ ∑ t ∈ Finset.range B, (g (3 * t + 1) + g (3 * t + 2) + g (3 * t + 3)) :=
            Finset.sum_le_sum (fun t _ => htriple t)
        _ = ∑ j ∈ Finset.Icc 1 (3 * B), g j := hblock_sum B
        _ ≤ ∑ j ∈ Finset.Icc 1 (3 * B), term (a₀ + 2 * j) :=
            Finset.sum_le_sum (fun j hj => hterm_sib j (Finset.mem_Icc.mp hj).1)
    have hdiv := div_le_div_of_nonneg_right hsum_le (le_of_lt hy_pos)
    have hqeq :
        (5 : ℚ) / (21 * (3 * (x : ℚ) + 1)) * (1 - ((1 : ℚ) / 64) ^ B) =
          (3 : ℚ) / (2 : ℚ) ^ a₀ * ((5 : ℚ) / 63 * (1 - ((1 : ℚ) / 64) ^ B)) / (y : ℚ) := by
      rw [← hfac]
      field_simp
      ring
    rw [hqeq]
    exact hdiv
  calc
    (3 * (x : ℚ) / (3 * (x : ℚ) + 1)) * potential k m_x x +
        (5 : ℚ) / (21 * (3 * (x : ℚ) + 1)) * (1 - ((1 : ℚ) / 64) ^ B)
      ≤ term a₀ / (y : ℚ) + (∑ a ∈ sibSet, term a) / (y : ℚ) := add_le_add hmain_ge hsib_ge
    _ = (term a₀ + ∑ a ∈ sibSet, term a) / (y : ℚ) := (add_div _ _ _).symm
    _ = (∑ a ∈ S, term a) / (y : ℚ) := by rw [Finset.sum_insert ha₀_not_mem]
    _ ≤ potential (k + 1) m y := hpot_ge

/-- The 5-line sibling inequality in envelope form:
`V(syrStep x) - 5/21 ≥ (3x / (3x + 1)) * (V(x) - 5/21)`. -/
theorem sibling_potential_propagation {x : ℕ} (hx : x % 2 = 1) {q : ℚ}
    (hq : PotentialAtLeast x q) :
    PotentialAtLeast (syrStep x)
      (5 / 21 + (3 * (x : ℚ) / (3 * (x : ℚ) + 1)) * (q - 5 / 21)) := by
  intro ε hε
  have hx_pos : (0 : ℚ) < x := Nat.cast_pos.mpr (by omega)
  set r : ℚ := 3 * (x : ℚ) / (3 * (x : ℚ) + 1)
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨k, m_x, hkm⟩ := hq (ε / 2) (by linarith)
  have hcoeff_pos : (0 : ℚ) < (5 : ℚ) / (21 * (3 * (x : ℚ) + 1)) := by positivity
  obtain ⟨B, hB⟩ := rat_pow_lt_of_lt_one (r := (1 : ℚ) / 64) (by norm_num) (by norm_num)
    (show (0 : ℚ) < (ε / 2) / ((5 : ℚ) / (21 * (3 * (x : ℚ) + 1))) by positivity)
  have hrem : (5 : ℚ) / (21 * (3 * (x : ℚ) + 1)) * ((1 : ℚ) / 64) ^ B < ε / 2 := by
    have := (lt_div_iff₀ hcoeff_pos).mp hB
    linarith
  refine ⟨k + 1, max m_x (syrExp x + 6 * B), ?_⟩
  have hfin := finite_sibling_potential_bound hx k m_x B
  have hident :
      5 / 21 + r * (q - 5 / 21) =
        r * q + (5 : ℚ) / (21 * (3 * (x : ℚ) + 1)) := by
    dsimp only [r]
    field_simp
    ring
  have hstep1 : r * (q - ε / 2) < r * potential k m_x x := mul_lt_mul_of_pos_left hkm hr_pos
  have hstep2 : r * (ε / 2) < ε / 2 := by nlinarith
  linarith

private def syrContractionProd (x : ℕ) : ℕ → ℚ
  | 0 => 1
  | j + 1 => (3 * (syrIter j x : ℚ) / (3 * (syrIter j x : ℚ) + 1)) * syrContractionProd x j

private theorem syrContractionProd_succ (x j : ℕ) :
    syrContractionProd x (j + 1) =
      (3 * (syrIter j x : ℚ) / (3 * (syrIter j x : ℚ) + 1)) * syrContractionProd x j := rfl

private theorem syrContractionProd_pos {x : ℕ} (hx : x % 2 = 1) (j : ℕ) :
    0 < syrContractionProd x j := by
  induction j with
  | zero => simp [syrContractionProd]
  | succ j ih =>
    rw [syrContractionProd_succ]
    have hpos : (0 : ℚ) < syrIter j x := Nat.cast_pos.mpr (syrIter_pos j x hx)
    positivity

private theorem syrContractionProd_lt_one {x : ℕ} (hx : x % 2 = 1) {j : ℕ} (hj : 0 < j) :
    syrContractionProd x j < 1 := by
  cases j with
  | zero => omega
  | succ j =>
    induction j with
    | zero =>
      rw [syrContractionProd_succ]
      simp only [syrContractionProd, syrIter, mul_one]
      have hx_pos : (0 : ℚ) < x := Nat.cast_pos.mpr (by omega)
      rw [div_lt_one (by positivity)]
      linarith
    | succ j ih =>
      rw [syrContractionProd_succ]
      have hpos : (0 : ℚ) < syrIter (j + 1) x := Nat.cast_pos.mpr (syrIter_pos (j + 1) x hx)
      have hlt : 3 * (syrIter (j + 1) x : ℚ) / (3 * (syrIter (j + 1) x : ℚ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      have hih := ih (by omega)
      have hp := syrContractionProd_pos hx (j + 1)
      nlinarith

private theorem sibling_potential_propagation_iter {x : ℕ} (hx : x % 2 = 1) (j : ℕ) {q : ℚ}
    (hq : PotentialAtLeast x q) :
    PotentialAtLeast (syrIter j x) (5 / 21 + syrContractionProd x j * (q - 5 / 21)) := by
  induction j with
  | zero =>
    simpa [syrIter, syrContractionProd] using hq
  | succ j ih =>
    rw [syrIter_succ_right]
    have hstep := sibling_potential_propagation (syrIter_odd j x hx) ih
    have halg :
        5 / 21 + (3 * (syrIter j x : ℚ) / (3 * (syrIter j x : ℚ) + 1)) *
            (5 / 21 + syrContractionProd x j * (q - 5 / 21) - 5 / 21) =
          5 / 21 + syrContractionProd x (j + 1) * (q - 5 / 21) := by
      rw [syrContractionProd_succ]
      ring
    rwa [halg] at hstep

/-- Exact product identity along a Syracuse orbit:
`∏_{j < K} (3 x_j / (3 x_j + 1)) = (3^K / 2^S) * (x_0 / x_K)` (so `3^K / 2^S` on a cycle). -/
theorem syrContractionProd_eq_ratio {x : ℕ} (hx : x % 2 = 1) (K : ℕ) :
    syrContractionProd x K * (syrIter K x : ℚ) =
      ((3 : ℚ) ^ K / (2 : ℚ) ^ (syrPath K x).sum) * (x : ℚ) := by
  induction K with
  | zero => simp [syrContractionProd, syrIter, syrPath]
  | succ K ih =>
    have hpath : (syrPath (K + 1) x).sum = (syrPath K x).sum + syrExp (syrIter K x) := by
      have hs := syrTime_succ K x
      unfold syrTime at hs
      omega
    have hfac : (2 : ℚ) ^ syrExp (syrIter K x) * (syrIter (K + 1) x : ℚ) =
        3 * (syrIter K x : ℚ) + 1 := by
      rw [syrIter_succ_right]
      exact_mod_cast syrStep_factor (syrIter K x)
    rw [syrContractionProd_succ, hpath, pow_succ (3 : ℚ), pow_add (2 : ℚ)]
    have hpos1 : (3 * (syrIter K x : ℚ) + 1) ≠ 0 := by positivity
    have hpos2 : (2 : ℚ) ^ (syrPath K x).sum ≠ 0 := by positivity
    have hpos3 : (2 : ℚ) ^ syrExp (syrIter K x) ≠ 0 := by positivity
    have hpos4 : (syrIter (K + 1) x : ℚ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (syrIter_pos (K + 1) x hx))
    calc
      (3 * (syrIter K x : ℚ) / (3 * (syrIter K x : ℚ) + 1)) * syrContractionProd x K *
          (syrIter (K + 1) x : ℚ)
        = (3 / (3 * (syrIter K x : ℚ) + 1)) * (syrIter (K + 1) x : ℚ) *
            (syrContractionProd x K * (syrIter K x : ℚ)) := by ring
      _ = (3 / (3 * (syrIter K x : ℚ) + 1)) * (syrIter (K + 1) x : ℚ) *
            (((3 : ℚ) ^ K / (2 : ℚ) ^ (syrPath K x).sum) * (x : ℚ)) := by rw [ih]
      _ = ((3 : ℚ) ^ K * 3 / ((2 : ℚ) ^ (syrPath K x).sum * (2 : ℚ) ^ syrExp (syrIter K x))) *
            (x : ℚ) := by
          rw [← hfac]
          field_simp

/-- All-`K`, all-`m` universal cycle forcing: EVERY odd point `x` on EVERY positive cycle of frozen
`Collatz.iter` satisfies `PotentialAtLeast x (5/21)`, independent of `K`, `x_min`, or `Λ`. -/
theorem cycle_forces_potential_ge_5_21 {x L : ℕ} (hx : x % 2 = 1) (hL : 0 < L)
    (hcyc : Collatz.iter L x = x) :
    PotentialAtLeast x (5 / 21) := by
  have hodd : Collatz.iter L x % 2 = 1 := by rw [hcyc]; exact hx
  obtain ⟨K, hK, _, hKcyc⟩ := iter_eq_syrIter_of_odd hx hL hodd
  rw [hcyc] at hKcyc
  set r : ℚ := syrContractionProd x K
  have hr_pos : 0 < r := syrContractionProd_pos hx K
  have hr_lt1 : r < 1 := syrContractionProd_lt_one hx hK
  have hstep : ∀ q : ℚ, PotentialAtLeast x q → PotentialAtLeast x (5 / 21 + r * (q - 5 / 21)) := by
    intro q hq
    have := sibling_potential_propagation_iter hx K hq
    rwa [hKcyc] at this
  have hzero : PotentialAtLeast x 0 := by
    intro ε hε
    refine ⟨0, 0, ?_⟩
    have hnn := potential_nonneg 0 0 x
    linarith
  have hlap : ∀ n : ℕ, PotentialAtLeast x ((5 / 21 : ℚ) * (1 - r ^ n)) := by
    intro n
    induction n with
    | zero => simpa using hzero
    | succ n ih =>
      have hs := hstep _ ih
      have halg :
          5 / 21 + r * ((5 / 21 : ℚ) * (1 - r ^ n) - 5 / 21) =
            (5 / 21 : ℚ) * (1 - r ^ (n + 1)) := by
        rw [pow_succ']
        ring
      rwa [halg] at hs
  intro ε hε
  obtain ⟨n, hn⟩ := rat_pow_lt_of_lt_one (le_of_lt hr_pos) hr_lt1
    (show (0 : ℚ) < (ε / 2) / (5 / 21) by positivity)
  have hsmall : (5 / 21 : ℚ) * r ^ n < ε / 2 := by
    have := (lt_div_iff₀ (show (0 : ℚ) < 5 / 21 by norm_num)).mp hn
    linarith
  obtain ⟨k, m, hkm⟩ := hlap n (ε / 2) (by linarith)
  refine ⟨k, m, ?_⟩
  linarith

private theorem potential_at_least_preserved {x : ℕ} (hx : x % 2 = 1) {c : ℚ}
    (hc : c ≤ 5 / 21) (hq : PotentialAtLeast x c) :
    PotentialAtLeast (syrStep x) c := by
  have hprop := sibling_potential_propagation hx hq
  have hx_pos : (0 : ℚ) < x := Nat.cast_pos.mpr (by omega)
  have hr_le : 3 * (x : ℚ) / (3 * (x : ℚ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hge : c ≤ 5 / 21 + (3 * (x : ℚ) / (3 * (x : ℚ) + 1)) * (c - 5 / 21) := by
    nlinarith
  intro ε hε
  obtain ⟨k, m, hkm⟩ := hprop ε hε
  exact ⟨k, m, lt_of_le_of_lt (by linarith) hkm⟩

/-- All-growth-rate divergence forcing: EVERY unbounded orbit of frozen `Collatz.iter` forces a
uniform positive lower bound `c > 0` on `max_{Y ≤ x < 2Y, x odd} V(x)` for all `Y ≥ Y₀`. -/
theorem divergent_forces_dyadic_potential_peak {n : ℕ} (hn : 0 < n)
    (hunb : ∀ M : ℕ, ∃ t : ℕ, M < Collatz.iter t n) :
    ∃ c : ℚ, 0 < c ∧ ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y →
      ∃ x : ℕ, Y ≤ x ∧ x < 2 * Y ∧ x % 2 = 1 ∧ PotentialAtLeast x c := by
  obtain ⟨a, u, _, hu_odd, hu_iter⟩ := exists_odd_on_iter n hn
  -- Take one Syracuse step from u so that u₀ is odd AND 3 ∤ u₀
  let u₀ := syrStep u
  let t₀ := a + (syrExp u + 1)
  have hu₀_odd : u₀ % 2 = 1 := syrStep_odd u
  have hu₀_n3 : u₀ % 3 ≠ 0 := syrStep_not_dvd_three u
  have hu₀_iter : Collatz.iter t₀ n = u₀ := by
    rw [show t₀ = a + (syrExp u + 1) from rfl, iter_add_33a, hu_iter, ← syrStep_eq_iter hu_odd]
  have hu₀_unb : ∀ M : ℕ, ∃ k : ℕ, M < syrIter k u₀ := by
    intro M
    by_contra hbdd
    push Not at hbdd
    have htail : ∀ t : ℕ, Collatz.iter t u₀ ≤ 3 * M + 1 :=
      iter_bounded_of_syrIter_bounded hu₀_odd hbdd
    -- Prefix bound on t < t₀
    let P := (Finset.range (t₀ + 1)).sup (fun t => Collatz.iter t n)
    obtain ⟨t, ht⟩ := hunb (max P (3 * M + 1))
    by_cases hlt : t ≤ t₀
    · have hle : Collatz.iter t n ≤ P :=
        Finset.le_sup (f := fun j => Collatz.iter j n) (Finset.mem_range.mpr (by omega))
      omega
    · have ht_eq : Collatz.iter t n = Collatz.iter (t - t₀) u₀ := by
        rw [← hu₀_iter, ← iter_add_33a, Nat.add_sub_of_le (by omega)]
      have hle := htail (t - t₀)
      omega
  have hu₀_pos : (0 : ℚ) < u₀ := by
    have : 0 < u₀ := by omega
    positivity
  let c : ℚ := min (1 / (u₀ : ℚ)) (5 / 21)
  have hc_pos : 0 < c := lt_min (by positivity) (by norm_num)
  have hc_le : c ≤ 5 / 21 := min_le_right _ _
  have hu₀_pot : PotentialAtLeast u₀ c := by
    intro ε hε
    refine ⟨0, 0, ?_⟩
    have h0 : potential 0 0 u₀ = 1 / (u₀ : ℚ) := by
      unfold potential potentialNum
      rw [ite_eq_right hu₀_n3]
    have hcle : c ≤ 1 / (u₀ : ℚ) := min_le_left _ _
    linarith
  have hall_pot : ∀ k : ℕ, PotentialAtLeast (syrIter k u₀) c := by
    intro k
    induction k with
    | zero => exact hu₀_pot
    | succ k ih =>
      rw [syrIter_succ_right]
      exact potential_at_least_preserved (syrIter_odd k u₀ hu₀_odd) hc_le ih
  refine ⟨c, hc_pos, u₀ + 1, ?_⟩
  intro Y hY
  have hex : ∃ k : ℕ, Y ≤ syrIter k u₀ := by
    obtain ⟨k, hk⟩ := hu₀_unb Y
    exact ⟨k, le_of_lt hk⟩
  let k := Nat.find hex
  have hk_ge : Y ≤ syrIter k u₀ := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hk_ge
    simp [syrIter] at hk_ge
    omega
  have hprev_lt : syrIter (k - 1) u₀ < Y := by
    by_contra hge
    exact Nat.find_min hex (show k - 1 < k by omega) (by omega)
  have hcur_eq : syrIter k u₀ = syrStep (syrIter (k - 1) u₀) := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this]
    exact syrIter_succ_right (k - 1) u₀
  have hlt2Y : syrIter k u₀ < 2 * Y := by
    rw [hcur_eq]
    have hfac := syrStep_factor (syrIter (k - 1) u₀)
    have hexp : 1 ≤ syrExp (syrIter (k - 1) u₀) := syrExp_pos (syrIter_odd (k - 1) u₀ hu₀_odd)
    have h2le : 2 ≤ 2 ^ syrExp (syrIter (k - 1) u₀) := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
      simpa using this
    have hmul : 2 * syrStep (syrIter (k - 1) u₀) ≤
        2 ^ syrExp (syrIter (k - 1) u₀) * syrStep (syrIter (k - 1) u₀) :=
      Nat.mul_le_mul_right _ h2le
    omega
  exact ⟨syrIter k u₀, hk_ge, hlt2Y, syrIter_odd k u₀ hu₀_odd, hall_pot k⟩

/-- Global reduction directly to frozen `Collatz.Conjecture`:
`PotentialCoreVerified ∧ DyadicPotentialDecay → Collatz.Conjecture`. -/
theorem conjecture_of_potential_criterion
    (hcore : PotentialCoreVerified)
    (hdecay : DyadicPotentialDecay) :
    Collatz.Conjecture := by
  intro n hn
  by_cases hbdd : ∃ M : ℕ, ∀ t : ℕ, Collatz.iter t n ≤ M
  · -- Bounded orbit enters a cycle -> reaches an odd cycle point -> PotentialAtLeast (5/21) -> reaches 1
    obtain ⟨M, hM⟩ := hbdd
    have hcard : (Finset.range (M + 1)).card < (Finset.range (M + 2)).card := by simp
    have hmaps : ∀ t ∈ Finset.range (M + 2), Collatz.iter t n ∈ Finset.range (M + 1) := by
      intro t _
      simp only [Finset.mem_range]
      have := hM t
      omega
    obtain ⟨t₁, _, t₂, _, hne, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
    have hlt_or : t₁ < t₂ ∨ t₂ < t₁ := lt_or_gt_of_ne hne
    obtain ⟨s, L, hL_pos, hcyc⟩ : ∃ s L : ℕ, 0 < L ∧ Collatz.iter L (Collatz.iter s n) = Collatz.iter s n := by
      rcases hlt_or with hlt | hlt
      · refine ⟨t₁, t₂ - t₁, by omega, ?_⟩
        rw [← iter_add_33a, Nat.add_sub_of_le (le_of_lt hlt), heq]
      · refine ⟨t₂, t₁ - t₂, by omega, ?_⟩
        rw [← iter_add_33a, Nat.add_sub_of_le (le_of_lt hlt), heq]
    let y := Collatz.iter s n
    have hy_pos : 0 < y := iter_pos_33a s hn
    obtain ⟨a, x, _, hx_odd, hx_iter⟩ := exists_odd_on_iter y hy_pos
    have hx_cyc : Collatz.iter L x = x := by
      rw [← hx_iter, ← iter_add_33a, add_comm, iter_add_33a, hcyc]
    have hpot := cycle_forces_potential_ge_5_21 hx_odd hL_pos hx_cyc
    obtain ⟨k, hk⟩ := hcore x hx_odd hpot
    refine ⟨s + a + k, ?_⟩
    rw [iter_add_33a, iter_add_33a]
    change Collatz.iter k (Collatz.iter a y) = 1
    rw [hx_iter, hk]
  · -- Unbounded orbit contradicts DyadicPotentialDecay
    exfalso
    have hunb : ∀ M : ℕ, ∃ t : ℕ, M < Collatz.iter t n := by
      intro M
      by_contra h
      push Not at h
      exact hbdd ⟨M, h⟩
    obtain ⟨c, hc_pos, Y₀, hpeak⟩ := divergent_forces_dyadic_potential_peak hn hunb
    obtain ⟨j, hj, hsmall⟩ := hdecay (c / 2) (by linarith) Y₀
    have h2j_ge : Y₀ ≤ 2 ^ j := by
      have := nat_pow_ge_linear 2 j (by decide)
      omega
    obtain ⟨x, hx1, hx2, hx_odd, hx_pot⟩ := hpeak (2 ^ j) h2j_ge
    have hx_lt : x < 2 ^ (j + 1) := by rw [pow_succ']; omega
    have hmost := hsmall x hx1 hx_lt hx_odd
    obtain ⟨k, m, hkm⟩ := hx_pot (c / 2) (by linarith)
    have hle := hmost k m
    linarith

end Pillar1Potential

/-! ## Section 2: Pillar 2 — Exact Mod-9 Signed Test-Function Equivalence & Control Violations -/

section Pillar2ModNine

/-- Generalized descending-ramp test function predicate for any map `T : ℕ → ℕ`. -/
def TestFor (T : ℕ → ℕ) (H : ℕ) (f : ℕ → ℕ) : Prop :=
  f 1 = 0 ∧
  (∃ B : ℕ, ∀ x : ℕ, B < x → f x = 0) ∧
  (∀ x : ℕ, f x ≤ H) ∧
  ∀ x : ℕ, f x ≤ f (T x) + 1

/-- Standard Collatz test function predicate `Test H f`. -/
def Test (H : ℕ) (f : ℕ → ℕ) : Prop :=
  TestFor Collatz.step H f

/-- Odd integers `m > 1` not divisible by `3`: `U = {m > 1 : odd, 3 ∤ m}`. -/
def isModThreeUnit (m : ℕ) : Prop :=
  1 < m ∧ m % 2 = 1 ∧ m % 3 ≠ 0

/-- The two mod-9 bad classes: `B = {m ∈ U : m % 9 = 2 ∨ m % 9 = 8}`. -/
def isModNineBad (m : ℕ) : Prop :=
  isModThreeUnit m ∧ (m % 9 = 2 ∨ m % 9 = 8)

instance : DecidablePred isModThreeUnit := fun m => by unfold isModThreeUnit; infer_instance
instance : DecidablePred isModNineBad := fun m => by unfold isModNineBad; infer_instance

/-- Finite-support weighted sum `∑_{m : P m} f(m) / (m + 1)^2` as an exact rational number. -/
noncomputable def weightedSumOn (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ) : ℚ :=
  @dite ℚ (∃ B : ℕ, ∀ x : ℕ, B < x → f x = 0) (Classical.propDecidable _)
    (fun h =>
      ∑ m ∈ (Finset.range (@Nat.find _ (fun _ => Classical.propDecidable _) h + 1)).filter P,
        (f m : ℚ) / ((m + 1 : ℚ) ^ 2))
    (fun _ => 0)

/-- `M(f) = ∑_{m ∈ U} f(m) / (m + 1)^2`. -/
noncomputable def modThreeM (f : ℕ → ℕ) : ℚ :=
  weightedSumOn isModThreeUnit f

/-- `B(f) = ∑_{m ∈ B} f(m) / (m + 1)^2`. -/
noncomputable def modNineB (f : ℕ → ℕ) : ℚ :=
  weightedSumOn isModNineBad f

/-- Explicit rational upper bound `A_const = 7` on `∑_{m ∈ U} (1 + v_2(3m+1)) / (m + 1)^2`. -/
def modNineConstA : ℚ := 7

private theorem weightedSumOn_eq_range (P : ℕ → Prop) [DecidablePred P] {f : ℕ → ℕ} {B N : ℕ}
    (hB : ∀ x : ℕ, B < x → f x = 0) (hN : B ≤ N) :
    weightedSumOn P f =
      ∑ m ∈ (Finset.range (N + 1)).filter P, (f m : ℚ) / ((m + 1 : ℚ) ^ 2) := by
  have hex : ∃ B₀ : ℕ, ∀ x : ℕ, B₀ < x → f x = 0 := ⟨B, hB⟩
  unfold weightedSumOn
  rw [dite_eq_left hex]
  set K := @Nat.find _ (fun _ => Classical.propDecidable _) hex
  have hK : ∀ x : ℕ, K < x → f x = 0 := @Nat.find_spec _ (fun _ => Classical.propDecidable _) hex
  have hboth : ∀ M : ℕ, max K N ≤ M →
      (∑ m ∈ (Finset.range (K + 1)).filter P, (f m : ℚ) / ((m + 1 : ℚ) ^ 2)) =
      (∑ m ∈ (Finset.range (M + 1)).filter P, (f m : ℚ) / ((m + 1 : ℚ) ^ 2)) ∧
      (∑ m ∈ (Finset.range (N + 1)).filter P, (f m : ℚ) / ((m + 1 : ℚ) ^ 2)) =
      (∑ m ∈ (Finset.range (M + 1)).filter P, (f m : ℚ) / ((m + 1 : ℚ) ^ 2)) := by
    intro M hM
    constructor
    · apply Finset.sum_subset
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
        exact ⟨by omega, hm.2⟩
      · intro m hm hnot
        simp only [Finset.mem_filter, Finset.mem_range] at hm hnot
        have hgt : K < m := by
          by_contra hle
          exact hnot ⟨by omega, hm.2⟩
        simp [hK m hgt]
    · apply Finset.sum_subset
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
        exact ⟨by omega, hm.2⟩
      · intro m hm hnot
        simp only [Finset.mem_filter, Finset.mem_range] at hm hnot
        have hgt : B < m := by
          by_contra hle
          exact hnot ⟨by omega, hm.2⟩
        simp [hB m hgt]
  obtain ⟨h1, h2⟩ := hboth (max K N) le_rfl
  rw [h1, ← h2]

/-- Descending finite ramp construction for any `n` avoiding `1` for `H` steps. -/
theorem finite_ramp (n H : ℕ)
    (h : ∀ j : ℕ, j < H → Collatz.iter j n ≠ 1) :
    ∃ f : ℕ → ℕ, Test H f ∧ f n = H := by
  induction H generalizing n with
  | zero =>
    refine ⟨fun _ => 0, ?_, rfl⟩
    exact ⟨rfl, ⟨0, fun _ _ => rfl⟩, fun _ => Nat.le_refl _, fun _ => Nat.zero_le _⟩
  | succ H ih =>
    have hn : n ≠ 1 := h 0 (by omega)
    obtain ⟨f, ⟨hf, ⟨B, hB⟩, hb, hs⟩, hk⟩ :=
      ih (Collatz.step n) (fun j hj => h (j + 1) (by omega))
    let g : ℕ → ℕ := fun x => if x = n then H + 1 else f x
    have inc : ∀ x : ℕ, f x ≤ g x := by
      intro x
      have hx := hb x
      dsimp [g]
      split <;> omega
    refine ⟨g, ⟨?_, ⟨B + n, ?_⟩, ?_, ?_⟩, ?_⟩
    · simp [g, Ne.symm hn, hf]
    · intro x hx
      have hne : x ≠ n := by omega
      have hzero := hB x (by omega)
      simp [g, hne, hzero]
    · intro x
      have hx := hb x
      dsimp [g]
      split <;> omega
    · intro x
      have hi := inc (Collatz.step x)
      by_cases he : x = n
      · subst x
        have hx : g n = H + 1 := by simp [g]
        omega
      · have hx : g x = f x := by simp [g, he]
        have ht := hs x
        omega
    · simp [g]

/-- Test-function cap criterion directly implying frozen `Collatz.Conjecture`. -/
theorem conjecture_of_test_caps
    (h : ∀ n : ℕ, 0 < n → ∃ H : ℕ, ∀ f : ℕ → ℕ, Test H f → f n < H) :
    Collatz.Conjecture := by
  intro n hn
  obtain ⟨H, hH⟩ := h n hn
  apply Classical.byContradiction
  intro hbad
  have hmiss : ∀ j : ℕ, j < H → Collatz.iter j n ≠ 1 := by
    intro j _ hj
    exact hbad ⟨j, hj⟩
  obtain ⟨f, hf, he⟩ := finite_ramp n H hmiss
  have hlt := hH f hf
  omega

private theorem test_le_iter_add {H : ℕ} {f : ℕ → ℕ} (hf : Test H f) (k x : ℕ) :
    f x ≤ f (Collatz.iter k x) + k := by
  induction k generalizing x with
  | zero => simp [Collatz.iter]
  | succ k ih =>
    have h1 := hf.2.2.2 x
    have h2 := ih (Collatz.step x)
    change f x ≤ f (Collatz.iter k (Collatz.step x)) + (k + 1)
    omega

private theorem test_syrStep_bound {H : ℕ} {f : ℕ → ℕ} (hf : Test H f) {m : ℕ} (hm : m % 2 = 1) :
    f m ≤ 1 + syrExp m + f (syrStep m) := by
  have h := test_le_iter_add hf (syrExp m + 1) m
  rw [← syrStep_eq_iter hm] at h
  omega

private theorem sum_inv_sq_tail_le (N₀ N : ℕ) :
    (∑ m ∈ Finset.Icc (N₀ + 1) N, (1 : ℚ) / ((m + 1 : ℚ) ^ 2)) ≤ 1 / ((N₀ + 1 : ℚ)) := by
  have htele : ∀ n : ℕ,
      (∑ m ∈ Finset.Icc (N₀ + 1) (N₀ + n),
        ((1 : ℚ) / (m : ℚ) - (1 : ℚ) / ((m + 1 : ℚ)))) =
        (1 : ℚ) / ((N₀ + 1 : ℚ)) - (1 : ℚ) / ((N₀ + n + 1 : ℚ)) := by
    intro n
    induction n with
    | zero =>
      have : Finset.Icc (N₀ + 1) (N₀ + 0) = ∅ := by
        ext x; simp
      rw [this, Finset.sum_empty]
      ring
    | succ n ih =>
      have heq : Finset.Icc (N₀ + 1) (N₀ + (n + 1)) =
          insert (N₀ + (n + 1)) (Finset.Icc (N₀ + 1) (N₀ + n)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N₀ + (n + 1) ∉ Finset.Icc (N₀ + 1) (N₀ + n) := by simp
      rw [heq, Finset.sum_insert hnot, ih]
      push_cast
      ring
  by_cases hle : N ≤ N₀
  · have hemp : Finset.Icc (N₀ + 1) N = ∅ := by ext x; simp; omega
    rw [hemp, Finset.sum_empty]
    positivity
  · obtain ⟨n, rfl⟩ : ∃ n, N = N₀ + n := ⟨N - N₀, by omega⟩
    calc
      ∑ m ∈ Finset.Icc (N₀ + 1) (N₀ + n), (1 : ℚ) / ((m + 1 : ℚ) ^ 2)
        ≤ ∑ m ∈ Finset.Icc (N₀ + 1) (N₀ + n), ((1 : ℚ) / (m : ℚ) - (1 : ℚ) / ((m + 1 : ℚ))) := by
          apply Finset.sum_le_sum
          intro m hm
          have hm1 : (1 : ℚ) ≤ (m : ℚ) := by
            have := (Finset.mem_Icc.mp hm).1
            exact_mod_cast (show 1 ≤ m by omega)
          have hpos1 : (0 : ℚ) < m := by linarith
          have hpos2 : (0 : ℚ) < (m : ℚ) + 1 := by linarith
          have hdiff : (1 : ℚ) / (m : ℚ) - (1 : ℚ) / ((m + 1 : ℚ)) -
              (1 : ℚ) / ((m + 1 : ℚ) ^ 2) =
              1 / ((m : ℚ) * ((m : ℚ) + 1) ^ 2) := by
            field_simp; ring
          have hnn : (0 : ℚ) ≤ 1 / ((m : ℚ) * ((m : ℚ) + 1) ^ 2) := by positivity
          linarith
      _ = (1 : ℚ) / ((N₀ + 1 : ℚ)) - (1 : ℚ) / ((N₀ + n + 1 : ℚ)) := htele n
      _ ≤ 1 / ((N₀ + 1 : ℚ)) := by
          have : (0 : ℚ) ≤ (1 : ℚ) / ((N₀ + n + 1 : ℚ)) := by positivity
          linarith

private theorem sum_inv_sq_from_one_le_two (Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, (1 : ℚ) / ((q : ℚ) ^ 2)) ≤ 2 := by
  cases Q with
  | zero => simp
  | succ Q =>
    have hsplit : Finset.Icc 1 (Q + 1) = insert 1 (Finset.Icc 2 (Q + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 (Q + 1) := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hshift :
        (∑ q ∈ Finset.Icc 2 (Q + 1), (1 : ℚ) / ((q : ℚ) ^ 2)) =
          ∑ m ∈ Finset.Icc 1 Q, (1 : ℚ) / (((m + 1 : ℕ) : ℚ) ^ 2) := by
      refine Finset.sum_bij (fun q _ => q - 1) ?_ ?_ ?_ ?_
      · intro q hq; simp only [Finset.mem_Icc] at hq ⊢; omega
      · intro q₁ hq₁ q₂ hq₂ heq
        simp only [Finset.mem_Icc] at hq₁ hq₂; omega
      · intro m hm
        refine ⟨m + 1, ?_, by omega⟩
        simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro q hq
        simp only [Finset.mem_Icc] at hq
        have : q - 1 + 1 = q := by omega
        rw [this]
    rw [hshift]
    have htail := sum_inv_sq_tail_le 0 Q
    simp only [zero_add, Nat.cast_zero, div_one] at htail
    have hcast : ∀ m ∈ Finset.Icc 1 Q,
        (1 : ℚ) / (((m + 1 : ℕ) : ℚ) ^ 2) = (1 : ℚ) / ((m + 1 : ℚ) ^ 2) := by
      intro m _; push_cast; rfl
    rw [Finset.sum_congr rfl hcast]
    norm_num at htail ⊢
    linarith

private theorem sum_inv_four_pow_le (J : ℕ) :
    (∑ j ∈ Finset.Icc 1 J, (1 : ℚ) / (4 : ℚ) ^ j) ≤ 1 / 3 := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hclosed : ∀ n : ℕ,
        (∑ j ∈ Finset.Icc 1 n, (1 : ℚ) / (4 : ℚ) ^ j) = (1 : ℚ) / 3 * (1 - ((1 : ℚ) / 4) ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [sum_Icc_succ, ihn]
        simp only [one_div, inv_pow, pow_succ]
        field_simp
        ring
    rw [hclosed]
    have : (0 : ℚ) ≤ ((1 : ℚ) / 4) ^ (J + 1) := by positivity
    linarith

/-- Explicit uniform upper bound `∑_{m ∈ U, m ≤ N} (1 + syrExp m) / (m + 1)^2 ≤ 7`. -/
theorem modNineConstA_bound (N : ℕ) :
    (∑ m ∈ (Finset.range (N + 1)).filter isModThreeUnit,
      ((1 + syrExp m : ℕ) : ℚ) / ((m + 1 : ℚ) ^ 2)) ≤ modNineConstA := by
  set U_N := (Finset.range (N + 1)).filter isModThreeUnit
  have hsplit :
      (∑ m ∈ U_N, ((1 + syrExp m : ℕ) : ℚ) / ((m + 1 : ℚ) ^ 2)) =
        (∑ m ∈ U_N, (1 : ℚ) / ((m + 1 : ℚ) ^ 2)) +
        (∑ m ∈ U_N, (syrExp m : ℚ) / ((m + 1 : ℚ) ^ 2)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    push_cast
    ring
  rw [hsplit]
  -- Bound 1: ∑_{m ∈ U_N} 1 / (m + 1)^2 ≤ 1
  have hpart1 : (∑ m ∈ U_N, (1 : ℚ) / ((m + 1 : ℚ) ^ 2)) ≤ 1 := by
    have hsub : U_N ⊆ Finset.Icc 1 N := by
      intro m hm
      simp only [U_N, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, isModThreeUnit] at hm ⊢
      omega
    calc
      ∑ m ∈ U_N, (1 : ℚ) / ((m + 1 : ℚ) ^ 2)
        ≤ ∑ m ∈ Finset.Icc 1 N, (1 : ℚ) / ((m + 1 : ℚ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 1 := by
          have := sum_inv_sq_tail_le 0 N
          simpa using this
  -- Bound 2: ∑_{m ∈ U_N} syrExp m / (m + 1)^2 ≤ 6
  set J := 3 * N + 1
  have hexp_le : ∀ m ∈ U_N, syrExp m ≤ J := by
    intro m hm
    simp only [U_N, Finset.mem_filter, Finset.mem_range] at hm
    have hpow := nat_pow_ge_linear 2 (syrExp m) (by decide)
    have hfac := syrStep_factor m
    have hpos : 1 ≤ syrStep m := by have := syrStep_odd m; omega
    have hle : 2 ^ syrExp m ≤ 3 * m + 1 := by
      calc 2 ^ syrExp m = 2 ^ syrExp m * 1 := (mul_one _).symm
      _ ≤ 2 ^ syrExp m * syrStep m := Nat.mul_le_mul_left _ hpos
      _ = 3 * m + 1 := hfac
    omega
  have hpart2 : (∑ m ∈ U_N, (syrExp m : ℚ) / ((m + 1 : ℚ) ^ 2)) ≤ 6 := by
    have hrewrite :
        (∑ m ∈ U_N, (syrExp m : ℚ) / ((m + 1 : ℚ) ^ 2)) =
          ∑ j ∈ Finset.Icc 1 J,
            ∑ m ∈ U_N.filter (fun m => j ≤ syrExp m), (1 : ℚ) / ((m + 1 : ℚ) ^ 2) := by
      have hinner : ∀ m ∈ U_N,
          (syrExp m : ℚ) / ((m + 1 : ℚ) ^ 2) =
            ∑ j ∈ Finset.Icc 1 J, if j ≤ syrExp m then (1 : ℚ) / ((m + 1 : ℚ) ^ 2) else 0 := by
        intro m hm
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfilt : (Finset.Icc 1 J).filter (fun j => j ≤ syrExp m) = Finset.Icc 1 (syrExp m) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_Icc]
          have := hexp_le m hm
          omega
        rw [hfilt, Nat.card_Icc]
        have : syrExp m + 1 - 1 = syrExp m := by omega
        rw [this]
        ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
    rw [hrewrite]
    -- For each j ∈ [1, J], bound inner sum by 18 / 4^j
    have hslice : ∀ j ∈ Finset.Icc 1 J,
        (∑ m ∈ U_N.filter (fun m => j ≤ syrExp m), (1 : ℚ) / ((m + 1 : ℚ) ^ 2)) ≤
          18 * ((1 : ℚ) / (4 : ℚ) ^ j) := by
      intro j hj
      set S_j := U_N.filter (fun m => j ≤ syrExp m)
      have hterm : ∀ m ∈ S_j,
          (1 : ℚ) / ((m + 1 : ℚ) ^ 2) ≤
            (9 : ℚ) / (4 : ℚ) ^ j * ((1 : ℚ) / ((((3 * m + 1) / 2 ^ j : ℕ) : ℚ) ^ 2)) := by
        intro m hm
        simp only [S_j, Finset.mem_filter] at hm
        have hdvd : 2 ^ j ∣ 3 * m + 1 := by
          have h1 : 2 ^ j ∣ 2 ^ syrExp m := Nat.pow_dvd_pow 2 hm.2
          have h2 : 2 ^ syrExp m ∣ 3 * m + 1 := (syrExp_exact m).1
          exact dvd_trans h1 h2
        set q := (3 * m + 1) / 2 ^ j
        have hmul : 2 ^ j * q = 3 * m + 1 := Nat.mul_div_cancel' hdvd
        have hq_pos : 0 < q := by
          by_contra h0
          have hqz : q = 0 := Nat.eq_zero_of_not_pos h0
          rw [hqz, mul_zero] at hmul
          omega
        have hlt : (2 : ℚ) ^ j * (q : ℚ) ≤ 3 * ((m : ℚ) + 1) := by
          have hnat : 2 ^ j * q ≤ 3 * (m + 1) := by rw [hmul]; omega
          exact_mod_cast hnat
        have hsq : (4 : ℚ) ^ j * ((q : ℚ) ^ 2) ≤ 9 * ((m : ℚ) + 1) ^ 2 := by
          have h24 : ((2 : ℚ) ^ j * (q : ℚ)) ^ 2 = (4 : ℚ) ^ j * ((q : ℚ) ^ 2) := by
            rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
            norm_num
          have h39 : (3 * ((m : ℚ) + 1)) ^ 2 = 9 * ((m : ℚ) + 1) ^ 2 := by ring
          rw [← h24, ← h39]
          exact pow_le_pow_left₀ (by positivity) hlt 2
        have hpos_m : (0 : ℚ) < ((m : ℚ) + 1) ^ 2 := by positivity
        have hpos_q : (0 : ℚ) < (4 : ℚ) ^ j * ((q : ℚ) ^ 2) := by positivity
        have hdiv : (1 : ℚ) / ((m + 1 : ℚ) ^ 2) ≤ 9 / ((4 : ℚ) ^ j * ((q : ℚ) ^ 2)) := by
          rw [div_le_div_iff₀ hpos_m hpos_q]
          linarith
        refine le_trans hdiv ?_
        ring_nf
        exact le_rfl
      -- Injectivity of m ↦ (3*m + 1) / 2^j on S_j
      let qFn : ℕ → ℕ := fun m => (3 * m + 1) / 2 ^ j
      have hinj : Set.InjOn qFn (S_j : Set ℕ) := by
        intro m₁ hm₁ m₂ hm₂ heq
        simp only [S_j, Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
        have hd1 : 2 ^ j ∣ 3 * m₁ + 1 := dvd_trans (Nat.pow_dvd_pow 2 hm₁.2) (syrExp_exact m₁).1
        have hd2 : 2 ^ j ∣ 3 * m₂ + 1 := dvd_trans (Nat.pow_dvd_pow 2 hm₂.2) (syrExp_exact m₂).1
        have h1 : 2 ^ j * qFn m₁ = 3 * m₁ + 1 := Nat.mul_div_cancel' hd1
        have h2 : 2 ^ j * qFn m₂ = 3 * m₂ + 1 := Nat.mul_div_cancel' hd2
        rw [heq] at h1
        omega
      have himg_sub : S_j.image qFn ⊆ Finset.Icc 1 (3 * N + 1) := by
        intro q hq
        simp only [Finset.mem_image, S_j, U_N, Finset.mem_filter, Finset.mem_range] at hq
        obtain ⟨m, ⟨⟨hm_lt, _⟩, hm_j⟩, rfl⟩ := hq
        have hd : 2 ^ j ∣ 3 * m + 1 := dvd_trans (Nat.pow_dvd_pow 2 hm_j) (syrExp_exact m).1
        have hmul : 2 ^ j * qFn m = 3 * m + 1 := Nat.mul_div_cancel' hd
        have hq1 : 1 ≤ qFn m := by
          by_contra h0
          have : qFn m = 0 := by omega
          rw [this, mul_zero] at hmul
          omega
        have hq2 : qFn m ≤ 3 * m + 1 := Nat.div_le_self _ _
        simp only [Finset.mem_Icc]
        omega
      calc
        ∑ m ∈ S_j, (1 : ℚ) / ((m + 1 : ℚ) ^ 2)
          ≤ ∑ m ∈ S_j, (9 : ℚ) / (4 : ℚ) ^ j * ((1 : ℚ) / ((qFn m : ℚ) ^ 2)) :=
            Finset.sum_le_sum hterm
        _ = (9 : ℚ) / (4 : ℚ) ^ j * ∑ m ∈ S_j, (1 : ℚ) / ((qFn m : ℚ) ^ 2) := by
            rw [← Finset.mul_sum]
        _ = (9 : ℚ) / (4 : ℚ) ^ j * ∑ q ∈ S_j.image qFn, (1 : ℚ) / ((q : ℚ) ^ 2) := by
            rw [Finset.sum_image (fun m₁ hm₁ m₂ hm₂ h => hinj hm₁ hm₂ h)]
        _ ≤ (9 : ℚ) / (4 : ℚ) ^ j * ∑ q ∈ Finset.Icc 1 (3 * N + 1), (1 : ℚ) / ((q : ℚ) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity)
        _ ≤ (9 : ℚ) / (4 : ℚ) ^ j * 2 := by
            exact mul_le_mul_of_nonneg_left (sum_inv_sq_from_one_le_two _) (by positivity)
        _ = 18 * ((1 : ℚ) / (4 : ℚ) ^ j) := by ring
    calc
      ∑ j ∈ Finset.Icc 1 J,
          ∑ m ∈ U_N.filter (fun m => j ≤ syrExp m), (1 : ℚ) / ((m + 1 : ℚ) ^ 2)
        ≤ ∑ j ∈ Finset.Icc 1 J, 18 * ((1 : ℚ) / (4 : ℚ) ^ j) := Finset.sum_le_sum hslice
      _ = 18 * ∑ j ∈ Finset.Icc 1 J, (1 : ℚ) / (4 : ℚ) ^ j := by rw [← Finset.mul_sum]
      _ ≤ 18 * (1 / 3) := mul_le_mul_of_nonneg_left (sum_inv_four_pow_le J) (by norm_num)
      _ = 6 := by norm_num
  unfold modNineConstA
  linarith

private theorem sum_inv_sixteen_pow_le (J : ℕ) :
    (∑ j ∈ Finset.Icc 1 J, (1 : ℚ) / (16 : ℚ) ^ j) ≤ 1 / 15 := by
  have hclosed : ∀ n : ℕ,
      (∑ j ∈ Finset.Icc 1 n, (1 : ℚ) / (16 : ℚ) ^ j) =
        (1 : ℚ) / 15 * (1 - ((1 : ℚ) / 16) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ, ih]
      simp only [one_div, inv_pow, pow_succ]
      field_simp
      ring
  rw [hclosed]
  have : (0 : ℚ) ≤ ((1 : ℚ) / 16) ^ J := by positivity
  linarith

private theorem sum_inv_sixteen_pow_from_two_le (J : ℕ) :
    (∑ j ∈ Finset.Icc 2 J, (1 : ℚ) / (16 : ℚ) ^ j) ≤ 1 / 240 := by
  by_cases hJ : J < 2
  · have : Finset.Icc 2 J = ∅ := by ext x; simp; omega
    rw [this, Finset.sum_empty]
    norm_num
  · have hsplit : Finset.Icc 1 J = insert 1 (Finset.Icc 2 J) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 J := by simp
    have htot := sum_inv_sixteen_pow_le J
    rw [hsplit, Finset.sum_insert hnot] at htot
    simp only [pow_one] at htot
    linarith

private theorem inverse_coeff_bound {h : ℕ} (hh : isModThreeUnit h) (S : Finset ℕ)
    (hS : ∀ m ∈ S, isModThreeUnit m ∧ syrStep m = h) :
    (∑ m ∈ S, (9 : ℚ) * ((h + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ syrExp m * (h : ℚ) + 2) ^ 2) ≤
      (209 : ℚ) / 300 + (if isModNineBad h then (9 : ℚ) / 5 else 0) := by
  have hh_gt1 : 1 < h := hh.1
  have hh_odd : h % 2 = 1 := hh.2.1
  have hh_n3 : h % 3 ≠ 0 := hh.2.2
  have hh_pos : (0 : ℚ) < h := by positivity
  -- Injectivity of m ↦ syrExp m on S
  have hinj : Set.InjOn syrExp (S : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 := syrStep_factor m₁
    have h2 := syrStep_factor m₂
    rw [(hS m₁ hm₁).2, heq] at h1
    rw [(hS m₂ hm₂).2] at h2
    omega
  set E := S.image syrExp
  have hrew :
      (∑ m ∈ S, (9 : ℚ) * ((h + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ syrExp m * (h : ℚ) + 2) ^ 2) =
        ∑ k ∈ E, (9 : ℚ) * ((h + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ k * (h : ℚ) + 2) ^ 2 := by
    rw [Finset.sum_image (fun m₁ hm₁ m₂ hm₂ heq => hinj hm₁ hm₂ heq)]
  rw [hrew]
  -- Every k ∈ E satisfies 1 ≤ k and (2^k * h) % 3 = 1
  have hE_prop : ∀ k ∈ E, 1 ≤ k ∧ (2 ^ k * h) % 3 = 1 ∧
      (k = 1 → isModNineBad h) := by
    intro k hk
    simp only [E, Finset.mem_image] at hk
    obtain ⟨m, hmS, rfl⟩ := hk
    have hmU := (hS m hmS).1
    have hfac := syrStep_factor m
    rw [(hS m hmS).2] at hfac
    refine ⟨syrExp_pos hmU.2.1, by omega, ?_⟩
    intro hk1
    rw [hk1, pow_one] at hfac
    have hm_n3 : m % 3 ≠ 0 := hmU.2.2
    have hh9 : h % 9 = 2 ∨ h % 9 = 8 := by omega
    exact ⟨hh, hh9⟩
  set Kmax := E.sup id
  have hmod3 : h % 3 = 1 ∨ h % 3 = 2 := by omega
  rcases hmod3 with h1 | h2
  · -- Case 1: h % 3 = 1 -> h ∉ B, only even k = 2*j (j ≥ 1) occur
    have hnotB : ¬ isModNineBad h := by
      intro hB; rcases hB.2 with h9 | h9 <;> omega
    rw [ite_eq_right hnotB, add_zero]
    have hE_even : ∀ k ∈ E, 2 ≤ k ∧ k % 2 = 0 := by
      intro k hk
      obtain ⟨hk1, hkmod, _⟩ := hE_prop k hk
      have h2m := two_pow_mod_three k
      have : (2 ^ k * h) % 3 = if k % 2 = 0 then 1 else 2 := by
        rw [Nat.mul_mod, h2m, h1]; split_ifs <;> decide
      have hev : k % 2 = 0 := by
        by_contra hne
        rw [ite_eq_right hne] at this
        omega
      exact ⟨by omega, hev⟩
    -- Map E into Icc 1 Kmax via k ↦ k / 2
    have hE_sub : E ⊆ (Finset.Icc 1 Kmax).image (fun j => 2 * j) := by
      intro k hk
      obtain ⟨hk2, hev⟩ := hE_even k hk
      have hk_le : k ≤ Kmax := Finset.le_sup (f := id) hk
      simp only [Finset.mem_image, Finset.mem_Icc]
      exact ⟨k / 2, ⟨by omega, by omega⟩, by omega⟩
    have hle_img :
        (∑ k ∈ E, (9 : ℚ) * ((h + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ k * (h : ℚ) + 2) ^ 2) ≤
          ∑ j ∈ Finset.Icc 1 Kmax,
            (9 : ℚ) * ((h + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ (2 * j) * (h : ℚ) + 2) ^ 2 := by
      have hinj2 : ∀ j₁ ∈ Finset.Icc 1 Kmax, ∀ j₂ ∈ Finset.Icc 1 Kmax, 2 * j₁ = 2 * j₂ → j₁ = j₂ := by
        intro j₁ _ j₂ _ heq; omega
      calc
        ∑ k ∈ E, (9 : ℚ) * ((h + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ k * (h : ℚ) + 2) ^ 2
          ≤ ∑ k ∈ (Finset.Icc 1 Kmax).image (fun j => 2 * j),
              (9 : ℚ) * ((h + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ k * (h : ℚ) + 2) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hE_sub (fun _ _ _ => by positivity)
        _ = ∑ j ∈ Finset.Icc 1 Kmax,
              (9 : ℚ) * ((h + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ (2 * j) * (h : ℚ) + 2) ^ 2 :=
            Finset.sum_image hinj2
    have hterm_le : ∀ j : ℕ,
        (9 : ℚ) * ((h + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ (2 * j) * (h : ℚ) + 2) ^ 2 ≤
          9 * (((h + 1 : ℚ) / (h : ℚ)) ^ 2) * ((1 : ℚ) / (16 : ℚ) ^ j) := by
      intro j
      have hden : ((2 : ℚ) ^ (2 * j) * (h : ℚ)) ^ 2 ≤ ((2 : ℚ) ^ (2 * j) * (h : ℚ) + 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hpow16 : ((2 : ℚ) ^ (2 * j)) ^ 2 = (16 : ℚ) ^ j := by
        rw [← pow_mul, show 2 * j * 2 = 4 * j by ring, pow_mul]; norm_num
      calc
        (9 : ℚ) * ((h + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ (2 * j) * (h : ℚ) + 2) ^ 2
          ≤ (9 : ℚ) * ((h + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ (2 * j) * (h : ℚ)) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = 9 * (((h + 1 : ℚ) / (h : ℚ)) ^ 2) * ((1 : ℚ) / (16 : ℚ) ^ j) := by
            rw [mul_pow, hpow16]; field_simp
    -- Split h = 7 vs h ≥ 13
    have h7_or_13 : h = 7 ∨ 13 ≤ h := by omega
    rcases h7_or_13 with rfl | h13
    · -- h = 7
      by_cases hK0 : Kmax = 0
      · have hemp : Finset.Icc 1 Kmax = ∅ := by rw [hK0]; simp
        rw [hemp, Finset.sum_empty] at hle_img
        linarith
      · have hsplit : Finset.Icc 1 Kmax = insert 1 (Finset.Icc 2 Kmax) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 Kmax := by simp
        rw [hsplit, Finset.sum_insert hnot1] at hle_img
        have hj1 : (9 : ℚ) * ((7 + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ (2 * 1) * (7 : ℚ) + 2) ^ 2 = 16 / 25 := by
          norm_num
        have htail :
            (∑ j ∈ Finset.Icc 2 Kmax,
              (9 : ℚ) * ((7 + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ (2 * j) * (7 : ℚ) + 2) ^ 2) ≤
              9 * (((7 + 1 : ℚ) / 7) ^ 2) * (1 / 240) := by
          calc
            _ ≤ ∑ j ∈ Finset.Icc 2 Kmax,
                  9 * (((7 + 1 : ℚ) / 7) ^ 2) * ((1 : ℚ) / (16 : ℚ) ^ j) :=
                Finset.sum_le_sum (fun j _ => hterm_le j)
            _ = 9 * (((7 + 1 : ℚ) / 7) ^ 2) * ∑ j ∈ Finset.Icc 2 Kmax, (1 : ℚ) / (16 : ℚ) ^ j := by
                rw [← Finset.mul_sum]
            _ ≤ 9 * (((7 + 1 : ℚ) / 7) ^ 2) * (1 / 240) :=
                mul_le_mul_of_nonneg_left (sum_inv_sixteen_pow_from_two_le Kmax) (by positivity)
        have hnum : (16 : ℚ) / 25 + 9 * (((7 + 1 : ℚ) / 7) ^ 2) * (1 / 240) ≤ 209 / 300 := by
          norm_num
        linarith
    · -- h ≥ 13
      have hrat : (h + 1 : ℚ) / (h : ℚ) ≤ 14 / 13 := by
        rw [div_le_div_iff₀ hh_pos (by norm_num)]
        have : (13 : ℚ) ≤ h := by exact_mod_cast h13
        linarith
      have hrat2 : ((h + 1 : ℚ) / (h : ℚ)) ^ 2 ≤ (14 / 13 : ℚ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hrat 2
      calc
        ∑ k ∈ E, (9 : ℚ) * ((h + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ k * (h : ℚ) + 2) ^ 2
          ≤ ∑ j ∈ Finset.Icc 1 Kmax,
              9 * (((h + 1 : ℚ) / (h : ℚ)) ^ 2) * ((1 : ℚ) / (16 : ℚ) ^ j) :=
            le_trans hle_img (Finset.sum_le_sum (fun j _ => hterm_le j))
        _ = 9 * (((h + 1 : ℚ) / (h : ℚ)) ^ 2) * ∑ j ∈ Finset.Icc 1 Kmax, (1 : ℚ) / (16 : ℚ) ^ j := by
            rw [← Finset.mul_sum]
        _ ≤ 9 * ((14 / 13 : ℚ) ^ 2) * (1 / 15) := by
            have h1 := sum_inv_sixteen_pow_le Kmax
            have hnn : (0 : ℚ) ≤ ∑ j ∈ Finset.Icc 1 Kmax, (1 : ℚ) / (16 : ℚ) ^ j :=
              Finset.sum_nonneg (fun _ _ => by positivity)
            nlinarith
        _ ≤ 209 / 300 := by norm_num
  · -- Case 2: h % 3 = 2 -> h ≥ 5, only odd k = 2*j + 1 occur; k = 1 only when h ∈ B!
    have hh5 : 5 ≤ h := by omega
    have hE_odd : ∀ k ∈ E, k % 2 = 1 := by
      intro k hk
      obtain ⟨_, hkmod, _⟩ := hE_prop k hk
      have h2m := two_pow_mod_three k
      have : (2 ^ k * h) % 3 = if k % 2 = 0 then 2 else 1 := by
        rw [Nat.mul_mod, h2m, h2]; split_ifs <;> decide
      by_contra hne
      have hev : k % 2 = 0 := by omega
      rw [ite_eq_left hev] at this
      omega
    -- Separate k = 1 from E \ {1}
    set E_hi := E.erase 1
    have hsplit_E :
        (∑ k ∈ E, (9 : ℚ) * ((h + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ k * (h : ℚ) + 2) ^ 2) ≤
          (if isModNineBad h then (9 : ℚ) / 4 else 0) +
          ∑ k ∈ E_hi, (9 : ℚ) * ((h + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ k * (h : ℚ) + 2) ^ 2 := by
      by_cases h1mem : 1 ∈ E
      · have hB : isModNineBad h := (hE_prop 1 h1mem).2.2 rfl
        rw [ite_eq_left hB, ← Finset.add_sum_erase _ _ h1mem]
        have hk1 : (9 : ℚ) * ((h + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ 1 * (h : ℚ) + 2) ^ 2 = 9 / 4 := by
          have : (h + 1 : ℚ) ≠ 0 := by positivity
          field_simp
          ring
        rw [hk1]
      · have heq : E_hi = E := Finset.erase_eq_of_notMem h1mem
        rw [heq]
        have : (0 : ℚ) ≤ if isModNineBad h then (9 : ℚ) / 4 else 0 := by split <;> norm_num
        linarith
    -- Bound E_hi: every k ∈ E_hi is odd and ≥ 3, so k = 2*j + 1 with 1 ≤ j ≤ Kmax
    have hEhi_sub : E_hi ⊆ (Finset.Icc 1 Kmax).image (fun j => 2 * j + 1) := by
      intro k hk
      have hkE : k ∈ E := Finset.mem_of_mem_erase hk
      have hkne : k ≠ 1 := Finset.ne_of_mem_erase hk
      have hodd := hE_odd k hkE
      have hk_le : k ≤ Kmax := Finset.le_sup (f := id) hkE
      simp only [Finset.mem_image, Finset.mem_Icc]
      exact ⟨(k - 1) / 2, ⟨by omega, by omega⟩, by omega⟩
    have hhi_le :
        (∑ k ∈ E_hi, (9 : ℚ) * ((h + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ k * (h : ℚ) + 2) ^ 2) ≤
          27 / 125 := by
      have hinj2 : ∀ j₁ ∈ Finset.Icc 1 Kmax, ∀ j₂ ∈ Finset.Icc 1 Kmax,
          2 * j₁ + 1 = 2 * j₂ + 1 → j₁ = j₂ := by
        intro j₁ _ j₂ _ heq; omega
      have hrat : (h + 1 : ℚ) / (h : ℚ) ≤ 6 / 5 := by
        rw [div_le_div_iff₀ hh_pos (by norm_num)]
        have : (5 : ℚ) ≤ h := by exact_mod_cast hh5
        linarith
      have hrat2 : ((h + 1 : ℚ) / (h : ℚ)) ^ 2 ≤ (6 / 5 : ℚ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hrat 2
      have hterm_odd : ∀ j : ℕ,
          (9 : ℚ) * ((h + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ (2 * j + 1) * (h : ℚ) + 2) ^ 2 ≤
            (9 / 4 : ℚ) * ((6 / 5 : ℚ) ^ 2) * ((1 : ℚ) / (16 : ℚ) ^ j) := by
        intro j
        have hden : ((2 : ℚ) ^ (2 * j + 1) * (h : ℚ)) ^ 2 ≤
            ((2 : ℚ) ^ (2 * j + 1) * (h : ℚ) + 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have hpow16 : ((2 : ℚ) ^ (2 * j + 1)) ^ 2 = 4 * (16 : ℚ) ^ j := by
          rw [pow_add, mul_pow, ← pow_mul, show 2 * j * 2 = 4 * j by ring, pow_mul]
          norm_num; ring
        have h1 : (9 : ℚ) * ((h + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ (2 * j + 1) * (h : ℚ) + 2) ^ 2 ≤
            (9 / 4 : ℚ) * (((h + 1 : ℚ) / (h : ℚ)) ^ 2) * ((1 : ℚ) / (16 : ℚ) ^ j) := by
          calc
            _ ≤ (9 : ℚ) * ((h + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ (2 * j + 1) * (h : ℚ)) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
            _ = (9 / 4 : ℚ) * (((h + 1 : ℚ) / (h : ℚ)) ^ 2) * ((1 : ℚ) / (16 : ℚ) ^ j) := by
              rw [mul_pow, hpow16]; field_simp
        have hnn : (0 : ℚ) ≤ (1 : ℚ) / (16 : ℚ) ^ j := by positivity
        nlinarith
      calc
        ∑ k ∈ E_hi, (9 : ℚ) * ((h + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ k * (h : ℚ) + 2) ^ 2
          ≤ ∑ k ∈ (Finset.Icc 1 Kmax).image (fun j => 2 * j + 1),
              (9 : ℚ) * ((h + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ k * (h : ℚ) + 2) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hEhi_sub (fun _ _ _ => by positivity)
        _ = ∑ j ∈ Finset.Icc 1 Kmax,
              (9 : ℚ) * ((h + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ (2 * j + 1) * (h : ℚ) + 2) ^ 2 :=
            Finset.sum_image hinj2
        _ ≤ ∑ j ∈ Finset.Icc 1 Kmax,
              (9 / 4 : ℚ) * ((6 / 5 : ℚ) ^ 2) * ((1 : ℚ) / (16 : ℚ) ^ j) :=
            Finset.sum_le_sum (fun j _ => hterm_odd j)
        _ = (9 / 4 : ℚ) * ((6 / 5 : ℚ) ^ 2) *
              ∑ j ∈ Finset.Icc 1 Kmax, (1 : ℚ) / (16 : ℚ) ^ j := by
            rw [← Finset.mul_sum]
        _ ≤ (9 / 4 : ℚ) * ((6 / 5 : ℚ) ^ 2) * (1 / 15) :=
            mul_le_mul_of_nonneg_left (sum_inv_sixteen_pow_le Kmax) (by positivity)
        _ = 27 / 125 := by norm_num
    by_cases hB : isModNineBad h
    · rw [ite_eq_left hB] at hsplit_E ⊢
      linarith
    · rw [ite_eq_right hB] at hsplit_E ⊢
      linarith

/-- Unconditional mod-9 arithmetic transfer estimate:
`M(f) ≤ 300 * modNineConstA + 90 * (6 * B(f) - M(f))` for EVERY `Test H f`. -/
theorem mod9_test_weight_ineq {H : ℕ} {f : ℕ → ℕ} (hf : Test H f) :
    modThreeM f ≤ 300 * modNineConstA + 90 * (6 * modNineB f - modThreeM f) := by
  have hf1 : f 1 = 0 := hf.1
  obtain ⟨B, hB⟩ := hf.2.1
  set U_B := (Finset.range (B + 1)).filter isModThreeUnit
  set B_B := (Finset.range (B + 1)).filter isModNineBad
  have hM : modThreeM f = ∑ m ∈ U_B, (f m : ℚ) / ((m + 1 : ℚ) ^ 2) := by
    unfold modThreeM
    exact weightedSumOn_eq_range isModThreeUnit hB le_rfl
  have hBval : modNineB f = ∑ m ∈ B_B, (f m : ℚ) / ((m + 1 : ℚ) ^ 2) := by
    unfold modNineB
    exact weightedSumOn_eq_range isModNineBad hB le_rfl
  -- Step 1: apply f(m) ≤ 1 + syrExp m + f(syrStep m)
  have hstep1 :
      modThreeM f ≤
        modNineConstA + ∑ m ∈ U_B, (f (syrStep m) : ℚ) / ((m + 1 : ℚ) ^ 2) := by
    have hA : (∑ m ∈ U_B, ((1 + syrExp m : ℕ) : ℚ) / ((m + 1 : ℚ) ^ 2)) ≤ modNineConstA :=
      modNineConstA_bound B
    rw [hM]
    calc
      ∑ m ∈ U_B, (f m : ℚ) / ((m + 1 : ℚ) ^ 2)
        ≤ ∑ m ∈ U_B, (((1 + syrExp m : ℕ) : ℚ) / ((m + 1 : ℚ) ^ 2) +
            (f (syrStep m) : ℚ) / ((m + 1 : ℚ) ^ 2)) := by
          apply Finset.sum_le_sum
          intro m hm
          have hmU := (Finset.mem_filter.mp hm).2
          have hle : f m ≤ (1 + syrExp m) + f (syrStep m) := test_syrStep_bound hf hmU.2.1
          have hq : (f m : ℚ) ≤ ((1 + syrExp m : ℕ) : ℚ) + (f (syrStep m) : ℚ) := by
            exact_mod_cast hle
          rw [← add_div]
          exact div_le_div_of_nonneg_right hq (by positivity)
      _ = (∑ m ∈ U_B, ((1 + syrExp m : ℕ) : ℚ) / ((m + 1 : ℚ) ^ 2)) +
          ∑ m ∈ U_B, (f (syrStep m) : ℚ) / ((m + 1 : ℚ) ^ 2) := Finset.sum_add_distrib
      _ ≤ modNineConstA + ∑ m ∈ U_B, (f (syrStep m) : ℚ) / ((m + 1 : ℚ) ^ 2) :=
          add_le_add hA le_rfl
  -- Step 2: group ∑_{m ∈ U_B} f(syrStep m) / (m + 1)^2 by h = syrStep m ∈ U_B
  -- Terms with syrStep m ∉ U_B have f(syrStep m) = 0 (either syrStep m = 1 or syrStep m > B)
  have hzero_outside : ∀ m ∈ U_B, syrStep m ∉ U_B → (f (syrStep m) : ℚ) / ((m + 1 : ℚ) ^ 2) = 0 := by
    intro m _ hnot
    have hodd := syrStep_odd m
    have hn3 := syrStep_not_dvd_three m
    have hpos : 0 < syrStep m := by omega
    by_cases h1 : syrStep m = 1
    · simp [h1, hf1]
    · have hgt1 : 1 < syrStep m := by omega
      have hU : isModThreeUnit (syrStep m) := ⟨hgt1, hodd, hn3⟩
      have hgtB : B < syrStep m := by
        by_contra hle
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hU⟩)
      simp [hB (syrStep m) hgtB]
  have hgroup :
      (∑ m ∈ U_B, (f (syrStep m) : ℚ) / ((m + 1 : ℚ) ^ 2)) =
        ∑ h ∈ U_B,
          (f h : ℚ) / ((h + 1 : ℚ) ^ 2) *
            ∑ m ∈ U_B.filter (fun m => syrStep m = h),
              (9 : ℚ) * ((h + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ syrExp m * (h : ℚ) + 2) ^ 2 := by
    have hfilt :
        (∑ m ∈ U_B, (f (syrStep m) : ℚ) / ((m + 1 : ℚ) ^ 2)) =
          ∑ m ∈ U_B.filter (fun m => syrStep m ∈ U_B), (f (syrStep m) : ℚ) / ((m + 1 : ℚ) ^ 2) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro m hm hnot
      simp only [Finset.mem_filter] at hnot
      exact hzero_outside m hm (fun hmem => hnot ⟨hm, hmem⟩)
    rw [hfilt, ← Finset.sum_fiberwise_of_maps_to (g := syrStep) (t := U_B)
      (fun m hm => (Finset.mem_filter.mp hm).2)]
    apply Finset.sum_congr rfl
    intro h hh
    have hfib : (U_B.filter (fun m => syrStep m ∈ U_B)).filter (fun m => syrStep m = h) =
        U_B.filter (fun m => syrStep m = h) := by
      ext m
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hm, _⟩, rfl⟩; exact ⟨hm, rfl⟩
      · rintro ⟨hm, rfl⟩; exact ⟨⟨hm, hh⟩, rfl⟩
    rw [hfib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hmh : syrStep m = h := (Finset.mem_filter.mp hm).2
    rw [hmh]
    have hfac : (2 : ℚ) ^ syrExp m * (h : ℚ) + 2 = 3 * ((m : ℚ) + 1) := by
      have hn := syrStep_factor m
      rw [hmh] at hn
      have : 2 ^ syrExp m * h + 2 = 3 * (m + 1) := by omega
      exact_mod_cast this
    rw [hfac]
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have hh1 : (h : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  -- Step 3: apply inverse_coeff_bound to each h ∈ U_B
  have hstep2 :
      (∑ m ∈ U_B, (f (syrStep m) : ℚ) / ((m + 1 : ℚ) ^ 2)) ≤
        (209 : ℚ) / 300 * modThreeM f + (9 : ℚ) / 5 * modNineB f := by
    rw [hgroup]
    calc
      ∑ h ∈ U_B,
          (f h : ℚ) / ((h + 1 : ℚ) ^ 2) *
            ∑ m ∈ U_B.filter (fun m => syrStep m = h),
              (9 : ℚ) * ((h + 1 : ℚ) ^ 2) / ((2 : ℚ) ^ syrExp m * (h : ℚ) + 2) ^ 2
        ≤ ∑ h ∈ U_B,
            (f h : ℚ) / ((h + 1 : ℚ) ^ 2) *
              ((209 : ℚ) / 300 + if isModNineBad h then (9 : ℚ) / 5 else 0) := by
          apply Finset.sum_le_sum
          intro h hh
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply inverse_coeff_bound (Finset.mem_filter.mp hh).2
          intro m hm
          simp only [Finset.mem_filter] at hm
          exact ⟨(Finset.mem_filter.mp hm.1).2, hm.2⟩
      _ = (209 : ℚ) / 300 * (∑ h ∈ U_B, (f h : ℚ) / ((h + 1 : ℚ) ^ 2)) +
          (9 : ℚ) / 5 * (∑ h ∈ U_B, if isModNineBad h then (f h : ℚ) / ((h + 1 : ℚ) ^ 2) else 0) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro h _
          split <;> ring
      _ = (209 : ℚ) / 300 * modThreeM f + (9 : ℚ) / 5 * modNineB f := by
          rw [← hM, hBval]
          congr 2
          rw [← Finset.sum_filter]
          congr 1
          ext h
          dsimp only [U_B, B_B]
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
          unfold isModNineBad
          tauto
  linarith

private theorem modThreeM_ge_term {H : ℕ} {f : ℕ → ℕ} (hf : Test H f)
    {m : ℕ} (hm : isModThreeUnit m) :
    (f m : ℚ) / ((m + 1 : ℚ) ^ 2) ≤ modThreeM f := by
  obtain ⟨_, ⟨B, hB⟩, _, _⟩ := hf
  unfold modThreeM
  rw [weightedSumOn_eq_range isModThreeUnit hB (le_max_left B m)]
  have hmem : m ∈ (Finset.range (max B m + 1)).filter isModThreeUnit := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hm⟩
  exact Finset.single_le_sum (f := fun x => (f x : ℚ) / ((x + 1 : ℚ) ^ 2))
    (fun x _ => by positivity) hmem

private theorem modNineB_le_modThreeM {H : ℕ} {f : ℕ → ℕ} (hf : Test H f) :
    modNineB f ≤ modThreeM f := by
  obtain ⟨_, ⟨B, hB⟩, _, _⟩ := hf
  unfold modNineB modThreeM
  rw [weightedSumOn_eq_range isModNineBad hB le_rfl,
      weightedSumOn_eq_range isModThreeUnit hB le_rfl]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m hm
    simp only [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, hm.2.1⟩
  · intro _ _ _; positivity

/-- Exact bi-implication `L ↔ Collatz.Conjecture` directly on frozen `Collatz/Statement.lean`:
sublinearity of `6 B(f) - M(f)` over finitely supported test functions is equivalent to `Collatz.Conjecture`. -/
theorem mod9_signed_sublinear_iff_conjecture :
    (∀ ε : ℚ, 0 < ε → ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∀ f : ℕ → ℕ, Test H f →
        6 * modNineB f - modThreeM f ≤ ε * (H : ℚ)) ↔
      Collatz.Conjecture := by
  constructor
  · -- Forward: L → Collatz.Conjecture
    intro hL
    have hU_term : ∀ m : ℕ, isModThreeUnit m → ∃ k : ℕ, Collatz.iter k m = 1 := by
      intro m hm
      let ε : ℚ := 1 / (180 * ((m + 1 : ℚ) ^ 2))
      have hε : 0 < ε := by positivity
      obtain ⟨H₀, hH₀⟩ := hL ε hε
      let H : ℕ := max H₀ (4200 * (m + 1) ^ 2 + 2)
      have hcap : ∀ f : ℕ → ℕ, Test H f → f m < H := by
        intro f hf
        have h1 := hH₀ H (le_max_left _ _) f hf
        have h2 := mod9_test_weight_ineq hf
        have h3 := modThreeM_ge_term hf hm
        have hM_le : (f m : ℚ) / ((m + 1 : ℚ) ^ 2) ≤
            300 * modNineConstA + 90 * (ε * (H : ℚ)) := by linarith
        have hpos : (0 : ℚ) < (m + 1 : ℚ) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_right hM_le (le_of_lt hpos)
        rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul
        have hsimp : 90 * (ε * (H : ℚ)) * ((m + 1 : ℚ) ^ 2) = (H : ℚ) / 2 := by
          dsimp only [ε]
          field_simp
          ring
        have hlt_q : (f m : ℚ) < (H : ℚ) := by
          have hH_ge : (4200 * ((m + 1 : ℚ) ^ 2) + 2) ≤ (H : ℚ) := by
            have : 4200 * (m + 1) ^ 2 + 2 ≤ H := le_max_right _ _
            exact_mod_cast this
          unfold modNineConstA at hmul
          linarith
        exact_mod_cast hlt_q
      apply Classical.byContradiction
      intro hbad
      have hmiss : ∀ j : ℕ, j < H → Collatz.iter j m ≠ 1 := fun j _ hj => hbad ⟨j, hj⟩
      obtain ⟨f, hf, hfm⟩ := finite_ramp m H hmiss
      have := hcap f hf
      omega
    -- Reduce arbitrary n > 0 to U
    intro n hn
    obtain ⟨a, u, _, hu_odd, hu_iter⟩ := exists_odd_on_iter n hn
    by_cases hu1 : u = 1
    · exact ⟨a, by rw [hu_iter, hu1]⟩
    · let u' := syrStep u
      have hu'_odd : u' % 2 = 1 := syrStep_odd u
      have hu'_n3 : u' % 3 ≠ 0 := syrStep_not_dvd_three u
      have hu'_iter : Collatz.iter (a + (syrExp u + 1)) n = u' := by
        rw [iter_add_33a, hu_iter, ← syrStep_eq_iter hu_odd]
      by_cases hu'1 : u' = 1
      · exact ⟨a + (syrExp u + 1), by rw [hu'_iter, hu'1]⟩
      · have hu'U : isModThreeUnit u' := ⟨by omega, hu'_odd, hu'_n3⟩
        obtain ⟨k, hk⟩ := hU_term u' hu'U
        exact ⟨a + (syrExp u + 1) + k, by rw [iter_add_33a, hu'_iter, hk]⟩
  · -- Reverse: Collatz.Conjecture → L
    intro hC ε hε
    -- Choose N₀ so that 6 / (N₀ + 1) ≤ ε / 2
    obtain ⟨N₀, hN₀⟩ := exists_nat_mul_ge_rat 12 ε hε
    have htail_eps : (6 : ℚ) / ((N₀ + 1 : ℚ)) ≤ ε / 2 := by
      have hpos : (0 : ℚ) < (N₀ + 1 : ℚ) := by positivity
      rw [div_le_iff₀ hpos]
      have : (N₀ : ℚ) * ε ≤ ((N₀ + 1 : ℚ)) * ε := by nlinarith
      linarith
    -- Define stopping-time bound for every m ≤ N₀
    let stopTime : ℕ → ℕ := fun m =>
      if hm : 0 < m then Nat.find (hC m hm) else 0
    have hstop_spec : ∀ m : ℕ, 0 < m → Collatz.iter (stopTime m) m = 1 := by
      intro m hm
      dsimp only [stopTime]
      rw [dite_eq_left hm]
      exact Nat.find_spec (hC m hm)
    let C₀ : ℚ := ∑ m ∈ (Finset.range (N₀ + 1)).filter isModThreeUnit,
      (stopTime m : ℚ) / ((m + 1 : ℚ) ^ 2)
    obtain ⟨H₀, hH₀⟩ := exists_nat_mul_ge_rat (6 * C₀) (ε / 2) (by linarith)
    refine ⟨H₀, ?_⟩
    intro H hH f hf
    have hf1 : f 1 = 0 := hf.1
    obtain ⟨B, hB⟩ := hf.2.1
    have hbound : ∀ x, f x ≤ H := hf.2.2.1
    have hB_le_M : modNineB f ≤ modThreeM f := modNineB_le_modThreeM hf
    have hM_nn : 0 ≤ modThreeM f := by
      unfold modThreeM
      rw [weightedSumOn_eq_range isModThreeUnit hB le_rfl]
      exact Finset.sum_nonneg (fun _ _ => by positivity)
    set N := max B N₀
    have hM_eq : modThreeM f =
        ∑ m ∈ (Finset.range (N + 1)).filter isModThreeUnit, (f m : ℚ) / ((m + 1 : ℚ) ^ 2) := by
      unfold modThreeM
      exact weightedSumOn_eq_range isModThreeUnit hB (le_max_left B N₀)
    have hsplit_range :
        (Finset.range (N + 1)).filter isModThreeUnit =
          ((Finset.range (N₀ + 1)).filter isModThreeUnit) ∪
          ((Finset.Icc (N₀ + 1) N).filter isModThreeUnit) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      constructor
      · rintro ⟨hm, hU⟩
        by_cases h : m < N₀ + 1
        · left; exact ⟨h, hU⟩
        · right; exact ⟨⟨by omega, by omega⟩, hU⟩
      · rintro (⟨h, hU⟩ | ⟨⟨h1, h2⟩, hU⟩) <;> exact ⟨by omega, hU⟩
    have hdisj : Disjoint
        ((Finset.range (N₀ + 1)).filter isModThreeUnit)
        ((Finset.Icc (N₀ + 1) N).filter isModThreeUnit) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hm1 hm2
      omega
    have hhead :
        (∑ m ∈ (Finset.range (N₀ + 1)).filter isModThreeUnit,
          (f m : ℚ) / ((m + 1 : ℚ) ^ 2)) ≤ C₀ := by
      apply Finset.sum_le_sum
      intro m hm
      have hmpos : 0 < m := by
        have := (Finset.mem_filter.mp hm).2.1
        omega
      have hfm : f m ≤ stopTime m := by
        have h1 := test_le_iter_add hf (stopTime m) m
        rw [hstop_spec m hmpos, hf1, zero_add] at h1
        exact h1
      exact div_le_div_of_nonneg_right (by exact_mod_cast hfm) (by positivity)
    have htail :
        (∑ m ∈ (Finset.Icc (N₀ + 1) N).filter isModThreeUnit,
          (f m : ℚ) / ((m + 1 : ℚ) ^ 2)) ≤ (H : ℚ) * (1 / ((N₀ + 1 : ℚ))) := by
      calc
        ∑ m ∈ (Finset.Icc (N₀ + 1) N).filter isModThreeUnit, (f m : ℚ) / ((m + 1 : ℚ) ^ 2)
          ≤ ∑ m ∈ (Finset.Icc (N₀ + 1) N).filter isModThreeUnit,
              (H : ℚ) * ((1 : ℚ) / ((m + 1 : ℚ) ^ 2)) := by
            apply Finset.sum_le_sum
            intro m _
            have hle : (f m : ℚ) ≤ (H : ℚ) := by exact_mod_cast hbound m
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right hle (by positivity)
        _ = (H : ℚ) * ∑ m ∈ (Finset.Icc (N₀ + 1) N).filter isModThreeUnit,
              (1 : ℚ) / ((m + 1 : ℚ) ^ 2) := by rw [← Finset.mul_sum]
        _ ≤ (H : ℚ) * ∑ m ∈ Finset.Icc (N₀ + 1) N, (1 : ℚ) / ((m + 1 : ℚ) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg H)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
        _ ≤ (H : ℚ) * (1 / ((N₀ + 1 : ℚ))) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le N₀ N) (Nat.cast_nonneg H)
    have hM_bound : modThreeM f ≤ C₀ + (H : ℚ) * (1 / ((N₀ + 1 : ℚ))) := by
      rw [hM_eq, hsplit_range, Finset.sum_union hdisj]
      exact add_le_add hhead htail
    have hH_le : (H₀ : ℚ) ≤ (H : ℚ) := by exact_mod_cast hH
    have h6C : 6 * C₀ ≤ (H : ℚ) * (ε / 2) := by nlinarith
    have h6t : 6 * ((H : ℚ) * (1 / ((N₀ + 1 : ℚ)))) ≤ (H : ℚ) * (ε / 2) := by
      have hHnn : (0 : ℚ) ≤ H := Nat.cast_nonneg H
      have : 6 * (1 / ((N₀ + 1 : ℚ))) ≤ ε / 2 := by rw [mul_one_div]; exact htail_eps
      nlinarith
    linarith

/-- Control map `3n - 1` (standard unaccelerated form). -/
def step3nMinus1 (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n - 1

/-- Control map `5n + 1` (standard unaccelerated form). -/
def step5nPlus1 (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 5 * n + 1

/-- Control map `3n + 5` (standard unaccelerated form). -/
def step3nPlus5 (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 5

private theorem cycle_indicator_testFor {T : ℕ → ℕ} (C : Finset ℕ)
    (h1 : 1 ∉ C) (hclosed : ∀ x ∈ C, T x ∈ C) (H : ℕ) :
    TestFor T H (fun x => if x ∈ C then H else 0) := by
  refine ⟨?_, ⟨C.sup id, ?_⟩, ?_, ?_⟩
  · simp [h1]
  · intro x hx
    have hnot : x ∉ C := by
      intro hmem
      have := Finset.le_sup (f := id) hmem
      simp only [id] at this
      omega
    simp [hnot]
  · intro x; dsimp only; split <;> omega
  · intro x
    by_cases hx : x ∈ C
    · have hTx := hclosed x hx
      simp [hx, hTx]
    · simp [hx]

private theorem cycle_indicator_weightedSum (P : ℕ → Prop) [DecidablePred P]
    (C : Finset ℕ) (H : ℕ) :
    weightedSumOn P (fun x => if x ∈ C then H else 0) =
      (H : ℚ) * ∑ m ∈ C.filter P, (1 : ℚ) / ((m + 1 : ℚ) ^ 2) := by
  set B := C.sup id
  have hB : ∀ x : ℕ, B < x → (if x ∈ C then H else 0) = 0 := by
    intro x hx
    have hnot : x ∉ C := by
      intro hmem
      have := Finset.le_sup (f := id) hmem
      simp only [id] at this
      omega
    simp [hnot]
  rw [weightedSumOn_eq_range P hB le_rfl, Finset.mul_sum]
  have hsub : C.filter P ⊆ (Finset.range (B + 1)).filter P := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
    have := Finset.le_sup (f := id) hm.1
    simp only [id] at this
    exact ⟨by omega, hm.2⟩
  symm
  calc
    ∑ m ∈ C.filter P, (H : ℚ) * ((1 : ℚ) / ((m + 1 : ℚ) ^ 2))
      = ∑ m ∈ C.filter P, ((if m ∈ C then H else 0 : ℕ) : ℚ) / ((m + 1 : ℚ) ^ 2) := by
        apply Finset.sum_congr rfl
        intro m hm
        have hmC : m ∈ C := (Finset.mem_filter.mp hm).1
        simp only [hmC, ↓reduceIte]
        ring
    _ = ∑ m ∈ (Finset.range (B + 1)).filter P,
          ((if m ∈ C then H else 0 : ℕ) : ℚ) / ((m + 1 : ℚ) ^ 2) := by
        apply Finset.sum_subset hsub
        intro m hm hnot
        simp only [Finset.mem_filter] at hm hnot
        have hmC : m ∉ C := fun h => hnot ⟨h, hm.2⟩
        simp [hmC]

/-- Exact control-map discrimination: `3n - 1` (`17`-cycle), `5n + 1` (`17`-cycle), and
`3n + 5` (`23`-cycle) all violate `L` linearly in `H` with explicit positive slopes. -/
theorem mod9_control_map_violations :
    (∃ c₁ : ℚ, 0 < c₁ ∧ ∀ H : ℕ, ∃ f : ℕ → ℕ,
        TestFor step3nMinus1 H f ∧ c₁ * (H : ℚ) ≤ 6 * modNineB f - modThreeM f) ∧
    (∃ c₂ : ℚ, 0 < c₂ ∧ ∀ H : ℕ, ∃ f : ℕ → ℕ,
        TestFor step5nPlus1 H f ∧ c₂ * (H : ℚ) ≤ 6 * modNineB f - modThreeM f) ∧
    (∃ c₃ : ℚ, 0 < c₃ ∧ ∀ H : ℕ, ∃ f : ℕ → ℕ,
        TestFor step3nPlus5 H f ∧ c₃ * (H : ℚ) ≤ 6 * modNineB f - modThreeM f) := by
  refine ⟨?_, ?_, ?_⟩
  · -- 3n - 1: 17-cycle (18 states)
    let C₁ : Finset ℕ := {17, 50, 25, 74, 37, 110, 55, 164, 82, 41, 122, 61, 182, 91, 272, 136, 68, 34}
    have h1 : 1 ∉ C₁ := by simp [C₁]
    have hcl : ∀ x ∈ C₁, step3nMinus1 x ∈ C₁ := by
      intro x hx
      simp only [C₁, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [step3nMinus1]
    refine ⟨1 / 100, by norm_num, ?_⟩
    intro H
    refine ⟨fun x => if x ∈ C₁ then H else 0, cycle_indicator_testFor C₁ h1 hcl H, ?_⟩
    unfold modNineB modThreeM
    rw [cycle_indicator_weightedSum, cycle_indicator_weightedSum]
    have hcharge :
        (1 : ℚ) / 100 ≤
          6 * (∑ m ∈ C₁.filter isModNineBad, (1 : ℚ) / ((m + 1 : ℚ) ^ 2)) -
          ∑ m ∈ C₁.filter isModThreeUnit, (1 : ℚ) / ((m + 1 : ℚ) ^ 2) := by
      have hB_eq : C₁.filter isModNineBad = {17} := by
        ext x
        simp only [C₁, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hP⟩
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | rfl | exact absurd hP (by decide)
        · rintro rfl; exact ⟨by simp, by decide⟩
      have hU_eq : C₁.filter isModThreeUnit = {17, 25, 37, 55, 41, 61, 91} := by
        ext x
        simp only [C₁, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hP⟩
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | (simp; done) | exact absurd hP (by decide)
        · intro hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨by simp, by decide⟩
      rw [hB_eq, hU_eq]
      norm_num
    have hHnn : (0 : ℚ) ≤ H := Nat.cast_nonneg H
    nlinarith
  · -- 5n + 1: 17-cycle (10 states, 27 omitted since 3 ∣ 27)
    let C₂ : Finset ℕ := {17, 86, 43, 216, 108, 54, 27, 136, 68, 34}
    have h1 : 1 ∉ C₂ := by simp [C₂]
    have hcl : ∀ x ∈ C₂, step5nPlus1 x ∈ C₂ := by
      intro x hx
      simp only [C₂, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [step5nPlus1]
    refine ⟨1 / 100, by norm_num, ?_⟩
    intro H
    refine ⟨fun x => if x ∈ C₂ then H else 0, cycle_indicator_testFor C₂ h1 hcl H, ?_⟩
    unfold modNineB modThreeM
    rw [cycle_indicator_weightedSum, cycle_indicator_weightedSum]
    have hcharge :
        (1 : ℚ) / 100 ≤
          6 * (∑ m ∈ C₂.filter isModNineBad, (1 : ℚ) / ((m + 1 : ℚ) ^ 2)) -
          ∑ m ∈ C₂.filter isModThreeUnit, (1 : ℚ) / ((m + 1 : ℚ) ^ 2) := by
      have hB_eq : C₂.filter isModNineBad = {17} := by
        ext x
        simp only [C₂, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hP⟩
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | rfl | exact absurd hP (by decide)
        · rintro rfl; exact ⟨by simp, by decide⟩
      have hU_eq : C₂.filter isModThreeUnit = {17, 43} := by
        ext x
        simp only [C₂, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hP⟩
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | (simp; done) | exact absurd hP (by decide)
        · intro hx
          rcases hx with rfl | rfl <;> exact ⟨by simp, by decide⟩
      rw [hB_eq, hU_eq]
      norm_num
    have hHnn : (0 : ℚ) ≤ H := Nat.cast_nonneg H
    nlinarith
  · -- 3n + 5: 23-cycle (8 states, 29 ≡ 2 mod 9 ∈ B)
    let C₃ : Finset ℕ := {23, 74, 37, 116, 58, 29, 92, 46}
    have h1 : 1 ∉ C₃ := by simp [C₃]
    have hcl : ∀ x ∈ C₃, step3nPlus5 x ∈ C₃ := by
      intro x hx
      simp only [C₃, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [step3nPlus5]
    refine ⟨1 / 500, by norm_num, ?_⟩
    intro H
    refine ⟨fun x => if x ∈ C₃ then H else 0, cycle_indicator_testFor C₃ h1 hcl H, ?_⟩
    unfold modNineB modThreeM
    rw [cycle_indicator_weightedSum, cycle_indicator_weightedSum]
    have hcharge :
        (1 : ℚ) / 500 ≤
          6 * (∑ m ∈ C₃.filter isModNineBad, (1 : ℚ) / ((m + 1 : ℚ) ^ 2)) -
          ∑ m ∈ C₃.filter isModThreeUnit, (1 : ℚ) / ((m + 1 : ℚ) ^ 2) := by
      have hB_eq : C₃.filter isModNineBad = {29} := by
        ext x
        simp only [C₃, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hP⟩
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | rfl | exact absurd hP (by decide)
        · rintro rfl; exact ⟨by simp, by decide⟩
      have hU_eq : C₃.filter isModThreeUnit = {23, 37, 29} := by
        ext x
        simp only [C₃, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hP⟩
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | (simp; done) | exact absurd hP (by decide)
        · intro hx
          rcases hx with rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩
      rw [hB_eq, hU_eq]
      norm_num
    have hHnn : (0 : ℚ) ≤ H := Nat.cast_nonneg H
    nlinarith

end Pillar2ModNine

/-! ## Section 3: Pillar 3 — Exact `9/8` Centered-Window Equivalence & Positive-Entropy `{12, 21}^ℕ` Kill -/

section Pillar3NineEighths

/-- Exact 5-step Collatz pairing realizing `{12, 21}` via `8 v = 9 u + b` (`b ∈ {0, 1}`). -/
theorem paired_five_steps {u v b : ℕ} (hu : 3 ≤ u) (hb : b ≤ 1) (heq : 8 * v = 9 * u + b) :
    Collatz.iter 5 (2 * u - 5) = 2 * v - 5 := by
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases hb01 with rfl | rfl
  · -- b = 0: u = 8k, v = 9k, valuation word [1, 2]
    obtain ⟨k, hk⟩ : ∃ k, u = 8 * k := ⟨u / 8, by omega⟩
    have hv : v = 9 * k := by omega
    have hk1 : 1 ≤ k := by omega
    subst hk; subst hv
    have s1 : Collatz.step (2 * (8 * k) - 5) = 48 * k - 14 := by
      unfold Collatz.step
      have hodd : (2 * (8 * k) - 5) % 2 ≠ 0 := by omega
      rw [ite_eq_right hodd]; omega
    have s2 : Collatz.step (48 * k - 14) = 24 * k - 7 := by
      unfold Collatz.step
      have hev : (48 * k - 14) % 2 = 0 := by omega
      rw [ite_eq_left hev]; omega
    have s3 : Collatz.step (24 * k - 7) = 72 * k - 20 := by
      unfold Collatz.step
      have hodd : (24 * k - 7) % 2 ≠ 0 := by omega
      rw [ite_eq_right hodd]; omega
    have s4 : Collatz.step (72 * k - 20) = 36 * k - 10 := by
      unfold Collatz.step
      have hev : (72 * k - 20) % 2 = 0 := by omega
      rw [ite_eq_left hev]; omega
    have s5 : Collatz.step (36 * k - 10) = 2 * (9 * k) - 5 := by
      unfold Collatz.step
      have hev : (36 * k - 10) % 2 = 0 := by omega
      rw [ite_eq_left hev]; omega
    simp only [Collatz.iter, s1, s2, s3, s4, s5]
  · -- b = 1: u = 8k + 7, v = 9k + 8, valuation word [2, 1]
    obtain ⟨k, hk⟩ : ∃ k, u = 8 * k + 7 := ⟨u / 8, by omega⟩
    have hv : v = 9 * k + 8 := by omega
    subst hk; subst hv
    have s1 : Collatz.step (2 * (8 * k + 7) - 5) = 48 * k + 28 := by
      unfold Collatz.step
      have hodd : (2 * (8 * k + 7) - 5) % 2 ≠ 0 := by omega
      rw [ite_eq_right hodd]; omega
    have s2 : Collatz.step (48 * k + 28) = 24 * k + 14 := by
      unfold Collatz.step
      have hev : (48 * k + 28) % 2 = 0 := by omega
      rw [ite_eq_left hev]; omega
    have s3 : Collatz.step (24 * k + 14) = 12 * k + 7 := by
      unfold Collatz.step
      have hev : (24 * k + 14) % 2 = 0 := by omega
      rw [ite_eq_left hev]; omega
    have s4 : Collatz.step (12 * k + 7) = 36 * k + 22 := by
      unfold Collatz.step
      have hodd : (12 * k + 7) % 2 ≠ 0 := by omega
      rw [ite_eq_right hodd]; omega
    have s5 : Collatz.step (36 * k + 22) = 2 * (9 * k + 8) - 5 := by
      unfold Collatz.step
      have hev : (36 * k + 22) % 2 = 0 := by omega
      rw [ite_eq_left hev]; omega
    simp only [Collatz.iter, s1, s2, s3, s4, s5]

private theorem round_eq_of_abs_sub_lt_half {x : ℝ} {v : ℤ} (h : |x - (v : ℝ)| < 1 / 2) :
    round x = v := by
  have habs := abs_lt.mp h
  rw [round_eq]
  have hle : (v : ℝ) ≤ x + 1 / 2 := by linarith
  have hlt : x + 1 / 2 < (v : ℝ) + 1 := by linarith
  exact Int.floor_eq_iff.mpr ⟨hle, hlt⟩

private theorem int_pow_eight_dvd_contradiction {v : ℤ} (hv : 0 < v)
    (hdvd : ∀ k : ℕ, (8 : ℤ) ^ k ∣ v) : False := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = v := ⟨v.toNat, Int.toNat_of_nonneg (le_of_lt hv)⟩
  have hm_pos : 0 < m := by omega
  have h8 : (8 : ℤ) ^ m ∣ (m : ℤ) := hm ▸ hdvd m
  have hle : (8 : ℤ) ^ m ≤ (m : ℤ) := Int.le_of_dvd (by omega) h8
  have hgt : m + 1 ≤ 8 ^ m := nat_pow_ge_linear 8 m (by decide)
  have hgt_z : ((m + 1 : ℕ) : ℤ) ≤ (8 : ℤ) ^ m := by exact_mod_cast hgt
  omega

/-- Exact centered-window equivalence for the unrestricted `9/8` problem (Theorem 1):
existence of an integer orbit `8 u_{n+1} = 9 u_n + b_n` (`b_n ∈ {0, 1}`, `u_n ≥ 3`) is equivalent
to existence of `η > 0` whose `(9/8)^n` multiples stay within `1/9` of an integer for all `n`. -/
theorem nine_eighths_orbit_iff_centered_window :
    (∃ u : ℕ → ℕ, ∃ b : ℕ → ℕ,
        (∀ n, b n ≤ 1) ∧ (∀ n, 3 ≤ u n) ∧ (∀ n, 8 * u (n + 1) = 9 * u n + b n)) ↔
      (∃ η : ℝ, 0 < η ∧
        ∀ n : ℕ, |η * (9 / 8 : ℝ) ^ n - (round (η * (9 / 8 : ℝ) ^ n) : ℝ)| ≤ 1 / 9) := by
  constructor
  · -- Forward implication
    rintro ⟨u, b, hb, hu, hrec⟩
    have hgeom : Summable (fun j : ℕ => (8 / 9 : ℝ) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hgeom_sum : (∑' j : ℕ, (8 / 9 : ℝ) ^ j) = 9 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hsum_b : ∀ n : ℕ, Summable (fun j : ℕ => (b (n + j) : ℝ) * (8 / 9 : ℝ) ^ j) := by
      intro n
      refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hgeom
      have hble : (b (n + j) : ℝ) ≤ 1 := by exact_mod_cast hb (n + j)
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 8 / 9 by norm_num) j]
    let θ : ℕ → ℝ := fun n => (1 / 9 : ℝ) * ∑' j : ℕ, (b (n + j) : ℝ) * (8 / 9 : ℝ) ^ j
    have hθ_nonneg : ∀ n : ℕ, 0 ≤ θ n := by
      intro n
      dsimp only [θ]
      exact mul_nonneg (by norm_num) (tsum_nonneg (fun j => by positivity))
    have hθ_le_one : ∀ n : ℕ, θ n ≤ 1 := by
      intro n
      dsimp only [θ]
      have hle : (∑' j : ℕ, (b (n + j) : ℝ) * (8 / 9 : ℝ) ^ j) ≤ ∑' j : ℕ, (8 / 9 : ℝ) ^ j := by
        apply Summable.tsum_le_tsum _ (hsum_b n) hgeom
        intro j
        have hble : (b (n + j) : ℝ) ≤ 1 := by exact_mod_cast hb (n + j)
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 8 / 9 by norm_num) j]
      rw [hgeom_sum] at hle
      linarith
    have hθ_rec : ∀ n : ℕ, 9 * θ n = (b n : ℝ) + 8 * θ (n + 1) := by
      intro n
      dsimp only [θ]
      have hshift := (hsum_b n).tsum_eq_zero_add
      have htail :
          (∑' j : ℕ, (b (n + (j + 1)) : ℝ) * (8 / 9 : ℝ) ^ (j + 1)) =
            (8 / 9 : ℝ) * ∑' j : ℕ, (b (n + 1 + j) : ℝ) * (8 / 9 : ℝ) ^ j := by
        rw [← tsum_mul_left]
        congr 1
        ext j
        rw [show n + (j + 1) = n + 1 + j by omega, pow_succ']
        ring
      rw [hshift, htail]
      simp only [add_zero, pow_zero, mul_one]
      ring
    let ξ : ℝ := (u 0 : ℝ) + θ 0
    have hξ_pow : ∀ n : ℕ, ξ * (9 / 8 : ℝ) ^ n = (u n : ℝ) + θ n := by
      intro n
      induction n with
      | zero => simp [ξ]
      | succ n ih =>
        rw [pow_succ, ← mul_assoc, ih]
        have hrec_r : (8 : ℝ) * (u (n + 1) : ℝ) = 9 * (u n : ℝ) + (b n : ℝ) := by
          exact_mod_cast hrec n
        have htr := hθ_rec n
        linarith
    let η : ℝ := ξ / 8
    have hη_pos : 0 < η := by
      have hu0 : (3 : ℝ) ≤ (u 0 : ℝ) := by exact_mod_cast hu 0
      have h0 := hθ_nonneg 0
      dsimp only [η, ξ]
      linarith
    refine ⟨η, hη_pos, ?_⟩
    intro n
    have hdvd8 : 8 ∣ u n + b n := by
      have hr := hrec n
      exact ⟨u (n + 1) - u n, by omega⟩
    let v : ℤ := (((u n + b n) / 8 : ℕ) : ℤ)
    have hv_eq : (8 : ℝ) * (v : ℝ) = (u n : ℝ) + (b n : ℝ) := by
      have hnat : 8 * ((u n + b n) / 8) = u n + b n := Nat.mul_div_cancel' hdvd8
      have hcast : ((8 * ((u n + b n) / 8) : ℕ) : ℝ) = ((u n + b n : ℕ) : ℝ) := by
        exact_mod_cast hnat
      dsimp only [v]
      rw [Int.cast_natCast]
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hcast
    have hdiff : η * (9 / 8 : ℝ) ^ n - (v : ℝ) = (θ (n + 1) - (b n : ℝ)) / 9 := by
      have h1 : η * (9 / 8 : ℝ) ^ n = ((u n : ℝ) + θ n) / 8 := by
        dsimp only [η]
        rw [div_mul_eq_mul_div, hξ_pow n]
      have htr := hθ_rec n
      linarith
    have habs : |η * (9 / 8 : ℝ) ^ n - (v : ℝ)| ≤ 1 / 9 := by
      rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
      have h1 := hθ_nonneg (n + 1)
      have h2 := hθ_le_one (n + 1)
      have hb0 : (0 : ℝ) ≤ (b n : ℝ) := Nat.cast_nonneg _
      have hb1 : (b n : ℝ) ≤ 1 := by exact_mod_cast hb n
      have hbound : |θ (n + 1) - (b n : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hround : round (η * (9 / 8 : ℝ) ^ n) = v :=
      round_eq_of_abs_sub_lt_half (lt_of_le_of_lt habs (by norm_num))
    rw [hround]
    exact habs
  · -- Reverse implication
    rintro ⟨η, hη, hwin⟩
    let v : ℕ → ℤ := fun n => round (η * (9 / 8 : ℝ) ^ n)
    let e : ℕ → ℝ := fun n => η * (9 / 8 : ℝ) ^ n - (v n : ℝ)
    have he_le : ∀ n : ℕ, |e n| ≤ 1 / 9 := fun n => hwin n
    -- Helper: if e m = 0 then contradiction by infinite divisibility by 8
    have hno_zero : ∀ m : ℕ, e m ≠ 0 := by
      intro m hm0
      have hstep_zero : ∀ k : ℕ, e (m + k) = 0 ∧ (8 : ℤ) ^ k * v (m + k) = (9 : ℤ) ^ k * v m := by
        intro k
        induction k with
        | zero => simp [hm0]
        | succ k ih =>
          obtain ⟨hek, hmulk⟩ := ih
          have hval : η * (9 / 8 : ℝ) ^ (m + k) = (v (m + k) : ℝ) := by
            dsimp only [e] at hek
            linarith
          have hnext : 8 * (η * (9 / 8 : ℝ) ^ (m + (k + 1))) = 9 * (v (m + k) : ℝ) := by
            rw [show m + (k + 1) = (m + k) + 1 by omega, pow_succ]
            calc
              8 * (η * ((9 / 8 : ℝ) ^ (m + k) * (9 / 8)))
                = 9 * (η * (9 / 8 : ℝ) ^ (m + k)) := by ring
              _ = 9 * (v (m + k) : ℝ) := by rw [hval]
          have hdiff : |(9 * (v (m + k) : ℝ) - 8 * (v (m + (k + 1)) : ℝ))| ≤ 8 / 9 := by
            have he1 := he_le (m + (k + 1))
            have h8e : 8 * e (m + (k + 1)) = 9 * (v (m + k) : ℝ) - 8 * (v (m + (k + 1)) : ℝ) := by
              dsimp only [e]; linarith
            rw [← h8e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
            linarith
          have hint_eq : 9 * v (m + k) = 8 * v (m + (k + 1)) := by
            have habs_lt : |(9 * v (m + k) - 8 * v (m + (k + 1)) : ℤ)| < 1 := by
              have hcast : (((9 * v (m + k) - 8 * v (m + (k + 1)) : ℤ) : ℝ)) =
                  9 * (v (m + k) : ℝ) - 8 * (v (m + (k + 1)) : ℝ) := by push_cast; ring
              have hlt : |(((9 * v (m + k) - 8 * v (m + (k + 1)) : ℤ) : ℝ))| < (1 : ℤ) := by
                rw [hcast]; norm_num; linarith
              exact_mod_cast hlt
            have hbounds := abs_lt.mp habs_lt
            omega
          have he_next : e (m + (k + 1)) = 0 := by
            have hcast : (9 : ℝ) * (v (m + k) : ℝ) = 8 * (v (m + (k + 1)) : ℝ) := by
              exact_mod_cast hint_eq
            dsimp only [e]
            linarith
          refine ⟨he_next, ?_⟩
          calc
            (8 : ℤ) ^ (k + 1) * v (m + (k + 1))
              = (8 : ℤ) ^ k * (8 * v (m + (k + 1))) := by rw [pow_succ]; ring
            _ = (8 : ℤ) ^ k * (9 * v (m + k)) := by rw [← hint_eq]
            _ = 9 * ((8 : ℤ) ^ k * v (m + k)) := by ring
            _ = 9 * ((9 : ℤ) ^ k * v m) := by rw [hmulk]
            _ = (9 : ℤ) ^ (k + 1) * v m := by rw [pow_succ']; ring
      have hvm_pos : 0 < v m := by
        have hpos_r : (0 : ℝ) < η * (9 / 8 : ℝ) ^ m := by positivity
        have heq : (v m : ℝ) = η * (9 / 8 : ℝ) ^ m := by dsimp only [e] at hm0; linarith
        have : (0 : ℝ) < (v m : ℝ) := by linarith
        exact_mod_cast this
      have hdvd : ∀ k : ℕ, (8 : ℤ) ^ k ∣ v m := by
        intro k
        have hcop : Nat.Coprime (8 ^ k) (9 ^ k) :=
          (show Nat.Coprime 8 9 by decide).pow k k
        have hmk_pos : 0 < v (m + k) := by
          have hpos_r : (0 : ℝ) < η * (9 / 8 : ℝ) ^ (m + k) := by positivity
          have heq : (v (m + k) : ℝ) = η * (9 / 8 : ℝ) ^ (m + k) := by
            have := (hstep_zero k).1
            dsimp only [e] at this
            linarith
          have : (0 : ℝ) < (v (m + k) : ℝ) := by linarith
          exact_mod_cast this
        obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = v m := ⟨(v m).toNat, Int.toNat_of_nonneg (le_of_lt hvm_pos)⟩
        obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = v (m + k) := ⟨(v (m + k)).toNat, Int.toNat_of_nonneg (le_of_lt hmk_pos)⟩
        have hnat_eq : 8 ^ k * c = 9 ^ k * a := by
          have hzeq := (hstep_zero k).2
          rw [← ha, ← hc] at hzeq
          exact_mod_cast hzeq
        have hd_nat : 8 ^ k ∣ a := hcop.dvd_of_dvd_mul_left ⟨c, hnat_eq.symm⟩
        rw [← ha]
        exact_mod_cast hd_nat
      exact int_pow_eight_dvd_contradiction hvm_pos hdvd
    -- Strict inequality |e n| < 1/9 for all n
    have he_lt : ∀ n : ℕ, |e n| < 1 / 9 := by
      intro n
      refine lt_of_le_of_ne (he_le n) ?_
      intro heq
      have h9e : 9 * e n = 1 ∨ 9 * e n = -1 := by
        rcases eq_or_eq_neg_of_abs_eq heq with h1 | h2
        · left; linarith
        · right; linarith
      obtain ⟨s, hs⟩ : ∃ s : ℤ, 9 * e n = (s : ℝ) := by
        rcases h9e with h1 | h2
        · exact ⟨1, by norm_num; exact h1⟩
        · exact ⟨-1, by norm_num; exact h2⟩
      let M : ℤ := 9 * v n + s
      have hnext : 8 * (η * (9 / 8 : ℝ) ^ (n + 1)) = (M : ℝ) := by
        rw [pow_succ, ← mul_assoc]
        dsimp only [M, e] at hs ⊢
        push_cast
        linarith
      have hdiff : |(M : ℝ) - 8 * (v (n + 1) : ℝ)| ≤ 8 / 9 := by
        have h8e : 8 * e (n + 1) = (M : ℝ) - 8 * (v (n + 1) : ℝ) := by
          dsimp only [e]; linarith
        rw [← h8e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        linarith [he_le (n + 1)]
      have hint_eq : M = 8 * v (n + 1) := by
        have habs_lt : |(M - 8 * v (n + 1) : ℤ)| < 1 := by
          have hcast : (((M - 8 * v (n + 1) : ℤ) : ℝ)) = (M : ℝ) - 8 * (v (n + 1) : ℝ) := by
            push_cast; ring
          have hlt : |(((M - 8 * v (n + 1) : ℤ) : ℝ))| < (1 : ℤ) := by
            rw [hcast]; norm_num; linarith
          exact_mod_cast hlt
        have hbounds := abs_lt.mp habs_lt
        omega
      have he_next_zero : e (n + 1) = 0 := by
        have hcast : (M : ℝ) = 8 * (v (n + 1) : ℝ) := by exact_mod_cast hint_eq
        dsimp only [e]; linarith
      exact hno_zero (n + 1) he_next_zero
    -- Define integer recurrence u_raw n = ⌊8 η (9/8)^n⌋ and b_raw n = 1_{e n < 0}
    let b_raw : ℕ → ℕ := fun n => if e n < 0 then 1 else 0
    let u_raw : ℕ → ℤ := fun n => ⌊8 * η * (9 / 8 : ℝ) ^ n⌋
    have hu_eq : ∀ n : ℕ, u_raw n = 8 * v n - (b_raw n : ℤ) := by
      intro n
      have hlt := abs_lt.mp (he_lt n)
      have h8 : 8 * η * (9 / 8 : ℝ) ^ n = 8 * (v n : ℝ) + 8 * e n := by
        dsimp only [e]; ring
      dsimp only [u_raw, b_raw]
      rw [h8, Int.floor_eq_iff]
      split_ifs with hneg
      · push_cast; constructor <;> linarith
      · push_cast; constructor <;> linarith
    have hu_succ_eq : ∀ n : ℕ, u_raw (n + 1) = 9 * v n - (b_raw n : ℤ) := by
      intro n
      have hlt := abs_lt.mp (he_lt n)
      have h9 : 8 * η * (9 / 8 : ℝ) ^ (n + 1) = 9 * (v n : ℝ) + 9 * e n := by
        rw [pow_succ]
        dsimp only [e]; ring
      dsimp only [u_raw, b_raw]
      rw [h9, Int.floor_eq_iff]
      split_ifs with hneg
      · push_cast; constructor <;> linarith
      · push_cast; constructor <;> linarith
    have hrec_raw : ∀ n : ℕ, 8 * u_raw (n + 1) = 9 * u_raw n + (b_raw n : ℤ) := by
      intro n
      rw [hu_eq n, hu_succ_eq n]
      ring
    -- Find N with 3 ≤ u_raw (N + n) for all n
    obtain ⟨N, hN⟩ := exists_nat_gt ((3 / (8 * η) : ℝ) * 8)
    have hbern_r : ∀ k : ℕ, (1 : ℝ) + (k : ℝ) / 8 ≤ (9 / 8 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Nat.cast_add, Nat.cast_one]
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
    have hge3 : ∀ n : ℕ, (3 : ℤ) ≤ u_raw (N + n) := by
      intro n
      dsimp only [u_raw]
      rw [Int.le_floor]
      have hmono : (9 / 8 : ℝ) ^ N ≤ (9 / 8 : ℝ) ^ (N + n) := by
        rw [pow_add]
        have h1 : (1 : ℝ) ≤ (9 / 8 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 9 / 8 by norm_num) N]
      have hN1 : (3 : ℝ) ≤ 8 * η * (9 / 8 : ℝ) ^ N := by
        have h1 : (3 / (8 * η) : ℝ) < (N : ℝ) / 8 := by linarith
        have h2 : (3 / (8 * η) : ℝ) < (9 / 8 : ℝ) ^ N := by linarith [hbern_r N]
        have h3 := mul_lt_mul_of_pos_left h2 (show (0 : ℝ) < 8 * η by positivity)
        rw [mul_div_cancel₀ _ (by positivity)] at h3
        linarith
      push_cast
      nlinarith
    refine ⟨fun n => (u_raw (N + n)).toNat, fun n => b_raw (N + n), ?_, ?_, ?_⟩
    · intro n; dsimp only [b_raw]; split <;> omega
    · intro n
      dsimp only
      have h1 := hge3 n
      have hcast : ((u_raw (N + n)).toNat : ℤ) = u_raw (N + n) := Int.toNat_of_nonneg (by omega)
      omega
    · intro n
      dsimp only
      have h1 := hge3 n
      have h2 := hge3 (n + 1)
      have hc1 : ((u_raw (N + n)).toNat : ℤ) = u_raw (N + n) := Int.toNat_of_nonneg (by omega)
      have hc2 : ((u_raw (N + (n + 1))).toNat : ℤ) = u_raw (N + (n + 1)) := Int.toNat_of_nonneg (by omega)
      have hr := hrec_raw (N + n)
      rw [show N + n + 1 = N + (n + 1) by omega] at hr
      omega

/-- Predicate for a binary sequence having balanced 18-row columns at arbitrarily large widths `L`. -/
def HasBalanced18Columns (b : ℕ → ℕ) : Prop :=
  ∀ L₀ : ℕ, ∃ L : ℕ, L₀ ≤ L ∧ 0 < L ∧
    ∀ j : ℕ, j < L → (∑ i ∈ Finset.range 18, b (i * L + j)) = 9

private theorem pow_add_ge_linear (A d L : ℕ) (hL : 1 ≤ L) :
    A ^ L * (A + L * d) ≤ (A + d) ^ L * A := by
  induction L with
  | zero => omega
  | succ L ih =>
    cases L with
    | zero =>
      simp
      ring_nf
      exact le_rfl
    | succ L =>
      have hih := ih (by omega)
      calc
        A ^ (L + 2) * (A + (L + 2) * d)
          ≤ (A + d) * (A ^ (L + 1) * (A + (L + 1) * d)) := by
            have heq : (A + d) * (A ^ (L + 1) * (A + (L + 1) * d)) =
                A ^ (L + 2) * (A + (L + 2) * d) + (L + 1) * d ^ 2 * A ^ (L + 1) := by ring
            rw [heq]
            exact Nat.le_add_right _ _
        _ ≤ (A + d) * ((A + d) ^ (L + 1) * A) := Nat.mul_le_mul_left _ hih
        _ = (A + d) ^ (L + 2) * A := by rw [pow_succ']; ring

/-- Exact threshold sharpness `9^17 < 8^18` and `8^19 < 9^18`, plus unconditional exclusion of all
`9/8` trajectories for every binary word with balanced 18-row columns at arbitrarily large widths. -/
theorem balanced_18_column_excludes_nine_eighths {b : ℕ → ℕ}
    (hb : ∀ n, b n ≤ 1) (hbal : HasBalanced18Columns b) :
    (9 ^ 17 < 8 ^ 18 ∧ 8 ^ 19 < 9 ^ 18) ∧
      ¬ ∃ u : ℕ → ℕ, (∀ n, 3 ≤ u n) ∧ (∀ n, 8 * u (n + 1) = 9 * u n + b n) := by
  have hthresh : 9 ^ 17 < 8 ^ 18 ∧ 8 ^ 19 < 9 ^ 18 := by norm_num
  refine ⟨hthresh, ?_⟩
  rintro ⟨u, hu, hrec⟩
  -- Growth bound: 8^n * (u n + 1) ≤ 9^n * (u 0 + 1)
  have hgrow : ∀ n : ℕ, 8 ^ n * (u n + 1) ≤ 9 ^ n * (u 0 + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : 8 * (u (n + 1) + 1) ≤ 9 * (u n + 1) := by
        have := hrec n
        have := hb n
        omega
      calc
        8 ^ (n + 1) * (u (n + 1) + 1)
          = 8 ^ n * (8 * (u (n + 1) + 1)) := by rw [pow_succ]; ring
        _ ≤ 8 ^ n * (9 * (u n + 1)) := Nat.mul_le_mul_left _ hstep
        _ = 9 * (8 ^ n * (u n + 1)) := by ring
        _ ≤ 9 * (9 ^ n * (u 0 + 1)) := Nat.mul_le_mul_left _ ih
        _ = 9 ^ (n + 1) * (u 0 + 1) := by rw [pow_succ']; ring
  let A : ℕ := 9 ^ 17
  let B : ℕ := 8 ^ 18
  have hAB : A < B := hthresh.1
  let d : ℕ := B - A
  have hd_pos : 1 ≤ d := by omega
  have hB_eq : B = A + d := by omega
  let C : ℕ := 18 * (u 0 + 1) + 9
  obtain ⟨L, hL_ge, hL_pos, hcols⟩ := hbal (C * A + 1)
  let V : ℕ → ℕ := fun j => ∑ i ∈ Finset.range 18, u (i * L + j)
  have hV_step : ∀ j < L, 8 * (V (j + 1) + 9) = 9 * (V j + 9) := by
    intro j hj
    have hsum :
        8 * V (j + 1) = 9 * V j + ∑ i ∈ Finset.range 18, b (i * L + j) := by
      dsimp only [V]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have := hrec (i * L + j)
      simpa [add_assoc] using this
    rw [hcols j hj] at hsum
    omega
  have hV_iter : ∀ j ≤ L, 8 ^ j * (V j + 9) = 9 ^ j * (V 0 + 9) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := ih (by omega)
      have h2 := hV_step j (by omega)
      calc
        8 ^ (j + 1) * (V (j + 1) + 9)
          = 8 ^ j * (8 * (V (j + 1) + 9)) := by rw [pow_succ]; ring
        _ = 8 ^ j * (9 * (V j + 9)) := by rw [h2]
        _ = 9 * (8 ^ j * (V j + 9)) := by ring
        _ = 9 * (9 ^ j * (V 0 + 9)) := by rw [h1]
        _ = 9 ^ (j + 1) * (V 0 + 9) := by rw [pow_succ']; ring
  have hV_L := hV_iter L le_rfl
  have hcop : Nat.Coprime (8 ^ L) (9 ^ L) :=
    (show Nat.Coprime 8 9 by decide).pow L L
  have hdvd : 8 ^ L ∣ V 0 + 9 := hcop.dvd_of_dvd_mul_left ⟨V L + 9, hV_L.symm⟩
  have h8L_le : 8 ^ L ≤ V 0 + 9 := Nat.le_of_dvd (by omega) hdvd
  -- Upper bound 8^{17 L} * V 0 ≤ 18 * (u 0 + 1) * 9^{17 L}
  have hV0_bound : 8 ^ (17 * L) * V 0 ≤ 18 * (u 0 + 1) * 9 ^ (17 * L) := by
    dsimp only [V]
    rw [Finset.mul_sum]
    calc
      ∑ i ∈ Finset.range 18, 8 ^ (17 * L) * u (i * L + 0)
        ≤ ∑ _i ∈ Finset.range 18, 9 ^ (17 * L) * (u 0 + 1) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi_le : i ≤ 17 := by simp only [Finset.mem_range] at hi; omega
          have h17 : 17 * L = (17 - i) * L + i * L := by
            rw [← add_mul, Nat.sub_add_cancel hi_le]
          conv_lhs => rw [add_zero, h17, pow_add, mul_assoc]
          have h1 : 8 ^ (i * L) * u (i * L) ≤ 9 ^ (i * L) * (u 0 + 1) :=
            le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) (hgrow (i * L))
          have h2 : 8 ^ ((17 - i) * L) ≤ 9 ^ ((17 - i) * L) :=
            Nat.pow_le_pow_left (by decide) _
          calc
            8 ^ ((17 - i) * L) * (8 ^ (i * L) * u (i * L))
              ≤ 9 ^ ((17 - i) * L) * (9 ^ (i * L) * (u 0 + 1)) := Nat.mul_le_mul h2 h1
            _ = (9 ^ ((17 - i) * L) * 9 ^ (i * L)) * (u 0 + 1) := by ring
            _ = 9 ^ (17 * L) * (u 0 + 1) := by rw [← pow_add, ← h17]
      _ = 18 * (u 0 + 1) * 9 ^ (17 * L) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          ring
  -- Combine into B^L ≤ C * A^L
  have hBL_le : B ^ L ≤ C * A ^ L := by
    have hB_pow : B ^ L = 8 ^ (17 * L) * 8 ^ L := by
      dsimp only [B]
      rw [← pow_mul, ← pow_add, show 17 * L + L = 18 * L by omega]
    have hA_pow : A ^ L = 9 ^ (17 * L) := by
      dsimp only [A]; rw [← pow_mul]
    have h817_le : 8 ^ (17 * L) ≤ 9 ^ (17 * L) := Nat.pow_le_pow_left (by decide) _
    calc
      B ^ L = 8 ^ (17 * L) * 8 ^ L := hB_pow
      _ ≤ 8 ^ (17 * L) * (V 0 + 9) := Nat.mul_le_mul_left _ h8L_le
      _ = 8 ^ (17 * L) * V 0 + 9 * 8 ^ (17 * L) := by ring
      _ ≤ 18 * (u 0 + 1) * 9 ^ (17 * L) + 9 * 9 ^ (17 * L) :=
          Nat.add_le_add hV0_bound (Nat.mul_le_mul_left 9 h817_le)
      _ = C * A ^ L := by dsimp only [C]; rw [hA_pow]; ring
  -- Contradict via B^L * A ≥ A^L * (A + L * d) > A^L * (C * A)
  have hgrow_B := pow_add_ge_linear A d L hL_pos
  rw [← hB_eq] at hgrow_B
  have h1 : A ^ L * (A + L * d) ≤ C * A ^ L * A :=
    le_trans hgrow_B (Nat.mul_le_mul_right A hBL_le)
  have hA_pos : 0 < A ^ L := by positivity
  have h2 : A + L * d ≤ C * A := by
    have h1' : A ^ L * (A + L * d) ≤ A ^ L * (C * A) := by linarith
    exact Nat.le_of_mul_le_mul_left h1' hA_pos
  have hLd : C * A + 1 ≤ L * d := by
    calc C * A + 1 ≤ L := hL_ge
    _ = L * 1 := (mul_one L).symm
    _ ≤ L * d := Nat.mul_le_mul_left L hd_pos
  omega

private theorem choose_eq_of_fac {n k c : ℕ} (hk : k ≤ n)
    (heq : c * Nat.factorial k * Nat.factorial (n - k) = Nat.factorial n) :
    Nat.choose n k = c := by
  have h := Nat.choose_mul_factorial_mul_factorial hk
  have hpos : 0 < Nat.factorial k * Nat.factorial (n - k) :=
    Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k))
  rw [mul_assoc] at h heq
  exact Nat.eq_of_mul_eq_mul_right hpos (h.trans heq.symm)

/-- Exact branching count `D = C(17, 8) = C(17, 9) = 24310`, information-rate certificate
`24310^{1000} > 2^{14569}` (`log₂(D)/17 > 0.857`, `log₂(D)/34 > 0.4285`), and all 18
Hausdorff-dimension cylinder inequalities `C(s, ⌊s/2⌋)^{17} ≤ 24310^s` (`0 ≤ s ≤ 17`). -/
theorem balanced_18_branching_and_entropy_certificate :
    Nat.choose 17 8 = 24310 ∧
    Nat.choose 17 9 = 24310 ∧
    2 ^ 14569 < 24310 ^ 1000 ∧
    (14569 : ℚ) / 17000 = 857 / 1000 ∧
    (14569 : ℚ) / 34000 = 4285 / 10000 ∧
    ∀ s : ℕ, s ≤ 17 → (Nat.choose s (s / 2)) ^ 17 ≤ 24310 ^ s := by
  have hc17_8 : Nat.choose 17 8 = 24310 :=
    choose_eq_of_fac (by decide) (by decide)
  have hc17_9 : Nat.choose 17 9 = 24310 :=
    choose_eq_of_fac (by decide) (by decide)
  have hpow : 2 ^ 14569 < 24310 ^ 1000 := by
    have h1 : 202 * 2 ^ 145 < 125 * 24310 ^ 10 := by norm_num
    have h2 : 34 * 125 ^ 4 < 5 * 202 ^ 4 := by norm_num
    have h3 : 14539 * 5 ^ 5 < 34 ^ 5 := by norm_num
    have h4 : 2 ^ 69 < 14539 ^ 5 := by norm_num
    -- Chain purely in ℕ using cleared denominators 5^25 and 125^100
    have h4a : 2 ^ 69 * 5 ^ 25 < 34 ^ 25 := by
      calc
        2 ^ 69 * 5 ^ 25
          < 14539 ^ 5 * 5 ^ 25 := Nat.mul_lt_mul_of_pos_right h4 (by positivity)
        _ = 14539 ^ 5 * (5 ^ 5) ^ 5 := by rw [← pow_mul]
        _ = (14539 * 5 ^ 5) ^ 5 := (mul_pow _ _ _).symm
        _ < (34 ^ 5) ^ 5 := Nat.pow_lt_pow_left h3 (by decide)
        _ = 34 ^ 25 := by rw [← pow_mul]
    have h4b : 34 ^ 25 * 125 ^ 100 < 5 ^ 25 * 202 ^ 100 := by
      calc
        34 ^ 25 * 125 ^ 100
          = 34 ^ 25 * (125 ^ 4) ^ 25 := by rw [← pow_mul]
        _ = (34 * 125 ^ 4) ^ 25 := (mul_pow _ _ _).symm
        _ < (5 * 202 ^ 4) ^ 25 := Nat.pow_lt_pow_left h2 (by decide)
        _ = 5 ^ 25 * (202 ^ 4) ^ 25 := mul_pow _ _ _
        _ = 5 ^ 25 * 202 ^ 100 := by rw [← pow_mul]
    have h4c : 2 ^ 69 * 125 ^ 100 < 202 ^ 100 := by
      have hmul : 5 ^ 25 * (2 ^ 69 * 125 ^ 100) < 5 ^ 25 * 202 ^ 100 := by
        calc
          5 ^ 25 * (2 ^ 69 * 125 ^ 100)
            = (2 ^ 69 * 5 ^ 25) * 125 ^ 100 := by ring
          _ < 34 ^ 25 * 125 ^ 100 := Nat.mul_lt_mul_of_pos_right h4a (by positivity)
          _ < 5 ^ 25 * 202 ^ 100 := h4b
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hfinal : 125 ^ 100 * 2 ^ 14569 < 125 ^ 100 * 24310 ^ 1000 := by
      have h14569 : 14569 = 69 + 145 * 100 := by decide
      have h1000 : 1000 = 10 * 100 := by decide
      calc
        125 ^ 100 * 2 ^ 14569
          = (2 ^ 69 * 125 ^ 100) * (2 ^ 145) ^ 100 := by
            rw [h14569, pow_add, pow_mul]; ring
        _ < 202 ^ 100 * (2 ^ 145) ^ 100 := Nat.mul_lt_mul_of_pos_right h4c (by positivity)
        _ = (202 * 2 ^ 145) ^ 100 := (mul_pow _ _ _).symm
        _ < (125 * 24310 ^ 10) ^ 100 := Nat.pow_lt_pow_left h1 (by decide)
        _ = 125 ^ 100 * (24310 ^ 10) ^ 100 := mul_pow _ _ _
        _ = 125 ^ 100 * 24310 ^ 1000 := by rw [← pow_mul, ← h1000]
    exact Nat.lt_of_mul_lt_mul_left hfinal
  refine ⟨hc17_8, hc17_9, hpow, by norm_num, by norm_num, ?_⟩
  intro s hs
  have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨
      s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 := by omega
  rcases hs_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [choose_eq_of_fac (c := 1) (by decide) (by decide)]; decide
  · rw [choose_eq_of_fac (c := 1) (by decide) (by decide)]; decide
  · rw [choose_eq_of_fac (c := 2) (by decide) (by decide)]; decide
  · rw [choose_eq_of_fac (c := 3) (by decide) (by decide)]; decide
  · rw [choose_eq_of_fac (c := 6) (by decide) (by decide)]; decide
  · rw [choose_eq_of_fac (c := 10) (by decide) (by decide)]; decide
  · rw [choose_eq_of_fac (c := 20) (by decide) (by decide)]; decide
  · rw [choose_eq_of_fac (c := 35) (by decide) (by decide)]; decide
  · rw [choose_eq_of_fac (c := 70) (by decide) (by decide)]; decide
  · rw [choose_eq_of_fac (c := 126) (by decide) (by decide)]; decide
  · rw [choose_eq_of_fac (c := 252) (by decide) (by decide)]; decide
  · rw [choose_eq_of_fac (c := 462) (by decide) (by decide)]; decide
  · rw [choose_eq_of_fac (c := 924) (by decide) (by decide)]; decide
  · rw [choose_eq_of_fac (c := 1716) (by decide) (by decide)]; decide
  · rw [choose_eq_of_fac (c := 3432) (by decide) (by decide)]; decide
  · rw [choose_eq_of_fac (c := 6435) (by decide) (by decide)]; decide
  · rw [choose_eq_of_fac (c := 12870) (by decide) (by decide)]; decide
  · rw [hc17_8]

/-- Constant-length substitution `0 ↦ 01, 1 ↦ 10` on binary sequences. -/
def thueDouble (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n % 2 = 0 then b (n / 2) else 1 - b (n / 2)

/-- The `0 ↦ 01, 1 ↦ 10` substitution preserves balanced 18-row columns (at doubled block lengths),
forces every run to have length `≤ 2`, forces every aligned pair to sum to `1`, and excludes all
`9/8` trajectories (rate `> 0.4285` bits/symbol). -/
theorem thueDouble_preserves_balanced_18_and_bounded_runs {b : ℕ → ℕ}
    (hb : ∀ n, b n ≤ 1) (hbal : HasBalanced18Columns b) :
    (∀ n, thueDouble b n ≤ 1) ∧
    HasBalanced18Columns (thueDouble b) ∧
    (∀ n, ¬ (thueDouble b n = thueDouble b (n + 1) ∧
             thueDouble b (n + 1) = thueDouble b (n + 2))) ∧
    (∀ k, thueDouble b (2 * k) + thueDouble b (2 * k + 1) = 1) ∧
    ¬ ∃ u : ℕ → ℕ, (∀ n, 3 ≤ u n) ∧ (∀ n, 8 * u (n + 1) = 9 * u n + thueDouble b n) := by
  have hbit : ∀ n, thueDouble b n ≤ 1 := by
    intro n
    unfold thueDouble
    have := hb (n / 2)
    split <;> omega
  have hbal2 : HasBalanced18Columns (thueDouble b) := by
    intro L₀
    obtain ⟨L, hL_ge, hL_pos, hcols⟩ := hbal L₀
    refine ⟨2 * L, by omega, by omega, ?_⟩
    intro j hj
    by_cases hev : j % 2 = 0
    · have hcongr : ∀ i ∈ Finset.range 18,
          thueDouble b (i * (2 * L) + j) = b (i * L + j / 2) := by
        intro i _
        unfold thueDouble
        have hrew : i * (2 * L) + j = 2 * (i * L) + j := by ring
        rw [hrew]
        have hev' : (2 * (i * L) + j) % 2 = 0 := by omega
        rw [ite_eq_left hev']
        congr 1
        omega
      rw [Finset.sum_congr rfl hcongr]
      exact hcols (j / 2) (by omega)
    · have hcongr : ∀ i ∈ Finset.range 18,
          thueDouble b (i * (2 * L) + j) = 1 - b (i * L + j / 2) := by
        intro i _
        unfold thueDouble
        have hrew : i * (2 * L) + j = 2 * (i * L) + j := by ring
        rw [hrew]
        have hodd' : (2 * (i * L) + j) % 2 ≠ 0 := by omega
        rw [ite_eq_right hodd']
        congr 2
        omega
      rw [Finset.sum_congr rfl hcongr]
      have hadd :
          (∑ i ∈ Finset.range 18, (1 - b (i * L + j / 2))) +
            (∑ i ∈ Finset.range 18, b (i * L + j / 2)) = 18 := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ i ∈ Finset.range 18, (1 - b (i * L + j / 2)) + b (i * L + j / 2) = 1 := by
          intro i _
          have := hb (i * L + j / 2)
          omega
        rw [Finset.sum_congr rfl h1]
        simp
      have h9 := hcols (j / 2) (by omega)
      omega
  have hpair : ∀ k, thueDouble b (2 * k) + thueDouble b (2 * k + 1) = 1 := by
    intro k
    unfold thueDouble
    have h0 : (2 * k) % 2 = 0 := by omega
    have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
    have hd0 : (2 * k) / 2 = k := by omega
    have hd1 : (2 * k + 1) / 2 = k := by omega
    rw [ite_eq_left h0, ite_eq_right h1, hd0, hd1]
    have := hb k
    omega
  have hruns : ∀ n, ¬ (thueDouble b n = thueDouble b (n + 1) ∧
      thueDouble b (n + 1) = thueDouble b (n + 2)) := by
    intro n ⟨h1, h2⟩
    by_cases hev : n % 2 = 0
    · have hp := hpair (n / 2)
      have hn : 2 * (n / 2) = n := by omega
      rw [hn] at hp
      omega
    · have hp := hpair ((n + 1) / 2)
      have hn1 : 2 * ((n + 1) / 2) = n + 1 := by omega
      rw [hn1, show n + 1 + 1 = n + 2 by omega] at hp
      omega
  have hexcl := (balanced_18_column_excludes_nine_eighths hbit hbal2).2
  exact ⟨hbit, hbal2, hruns, hpair, hexcl⟩

end Pillar3NineEighths

/-! ## Section 4: Wave 33A Master Capstone & Axiom Audit -/

/-- Wave 33A master capstone packaging all three non-incremental global reductions and exclusions. -/
theorem wave33a_master :
    (PotentialCoreVerified → DyadicPotentialDecay → Collatz.Conjecture) ∧
    ((∀ ε : ℚ, 0 < ε → ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∀ f : ℕ → ℕ, Test H f →
        6 * modNineB f - modThreeM f ≤ ε * (H : ℚ)) ↔ Collatz.Conjecture) ∧
    ((∃ u : ℕ → ℕ, ∃ b : ℕ → ℕ,
        (∀ n, b n ≤ 1) ∧ (∀ n, 3 ≤ u n) ∧ (∀ n, 8 * u (n + 1) = 9 * u n + b n)) ↔
      (∃ η : ℝ, 0 < η ∧
        ∀ n : ℕ, |η * (9 / 8 : ℝ) ^ n - (round (η * (9 / 8 : ℝ) ^ n) : ℝ)| ≤ 1 / 9)) ∧
    (Nat.choose 17 8 = 24310 ∧ 2 ^ 14569 < 24310 ^ 1000) := by
  refine ⟨conjecture_of_potential_criterion,
    mod9_signed_sublinear_iff_conjecture,
    nine_eighths_orbit_iff_centered_window,
    ⟨balanced_18_branching_and_entropy_certificate.1,
     balanced_18_branching_and_entropy_certificate.2.2.1⟩⟩

end Collatz.Wave33.GlobalPotentialAndModNineEquivalences

/-! ### EOF Axiom Audit (every public theorem strictly `⊆ [propext, Classical.choice, Quot.sound]`) -/

#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.potentialNum_nonneg
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.potential_nonneg
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.potentialNum_mono_depth
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.potential_mono_depth
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.potentialNum_mono_exponent
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.potential_mono_exponent
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.potentialNum_periodic
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.potentialNum_le_two_pow
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.finite_sibling_potential_bound
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.sibling_potential_propagation
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.syrContractionProd_eq_ratio
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.cycle_forces_potential_ge_5_21
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.divergent_forces_dyadic_potential_peak
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.conjecture_of_potential_criterion
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.finite_ramp
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.conjecture_of_test_caps
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.modNineConstA_bound
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.mod9_test_weight_ineq
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.mod9_signed_sublinear_iff_conjecture
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.mod9_control_map_violations
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.paired_five_steps
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.nine_eighths_orbit_iff_centered_window
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.balanced_18_column_excludes_nine_eighths
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.balanced_18_branching_and_entropy_certificate
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.thueDouble_preserves_balanced_18_and_bounded_runs
#print axioms Collatz.Wave33.GlobalPotentialAndModNineEquivalences.wave33a_master
