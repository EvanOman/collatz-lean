import Collatz.Wave31.DivergentSummabilityAndAffineDefects
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# Wave 35B — Stopping-time-free arithmetic operators, electrical-network Poincaré
equivalence, `{0,1}`-polynomial cycle rigidity, and weighted / entropy barriers

`Collatz.Conjecture` remains **open**. Nothing in this module proves or disproves it. Every
equivalence below is an exact *reformulation* (so it carries no new leverage by itself), and
every unconditional statement is either a negative barrier or holds verbatim for the control
maps `3n - 1`, `3n + 5`, `5n + 1`, which have nontrivial cycles.

Throughout, `T` is the shortcut map `T(n) = n / 2` (even) / `(3 n + 1) / 2` (odd), and
`a(n) = 1/2` (even) / `3/2` (odd).

## Pillar 1 — stopping-time-free arithmetic operators

* `divergent_zero_mode_spec`: an explicit canonical `ℓ²` zero mode of the divergence operator
  `(B f)(n) = f(n) - a(n) f(T n)`, strictly positive exactly on unbounded orbits.
* `div_operator_injective_iff_all_orbits_bounded`: the residue-form kernel equations
  `2 f(2r) = f(r)`, `2 f(2r - 1) = 3 f(3r - 1)` have only the zero `ℓ²` solution **iff** every
  Collatz orbit is bounded.
* `conserved_current_injective_iff_no_nontrivial_cycles`: the grounded `ℓ¹` conserved-current
  equation `j(m) = j(2m) + [m ≡ 2 mod 3] j((2m - 1) / 3)` has only the zero solution **iff**
  there is no nontrivial cycle.
* `conjecture_iff_bounded_and_no_nontrivial_cycles`,
  `combined_arithmetic_operators_iff_conjecture`: both kernels are trivial **iff**
  `Collatz.Conjecture`.
* `div_operator_no_uniform_spectral_gap`: unconditionally `inf ‖B f‖² / ‖f‖² = 0`
  (first-hit ancestor-tree functions of Mersenne targets `2^(k+1) - 1`).

## Pillar 2 — electrical-network Poincaré inequality

* `simple_shortcut_path_reciprocal_sum_le`, `shell_constant_lt_134`: along any finite simple
  shortcut path, `∑ 1 / y ≤ 4 + 4 ρ / (1 - ρ) < 134` with `ρ = (1 + √3) / (2 √2)`.
* `electrical_poincare_forward_134`: `Collatz.Conjecture` implies `f(n)² ≤ 134 E(f)` for every
  grounded `f` of finite energy `E(f) = ∑_{n > 1} n (f(n) - f(T n))²`.
* `electrical_poincare_iff_conjecture`: existence of *any* such constant on bounded grounded
  functions is equivalent to `Collatz.Conjecture`.
* `hardy_trap_of_halving`, `finitely_supported_hardy_trap_unconditional`: on finitely
  supported functions `f(n)² ≤ E(f) / n` holds unconditionally, for `3n + 1`, `3n - 1`,
  `5n + 1`, and `3n + 5` alike (doubling ray), so the finitely supported class is blind.
* `counterexample_indicator_zero_energy`: the bounded, infinitely supported zero-energy
  witness attached to a hypothetical counterexample.

## Pillar 3 — `{0,1}`-polynomial cycle rigidity

* `gen_cycle_divided_poly_eq`, `shortcut_cycle_divided_poly_eq`: the divided cycle equation
  `E(X²) - E(X) = X^s O(X^a) - X O(X²)` over any commutative ring, for every invariant set of
  a generalized shortcut map; controls `control_3n_minus_1_cycle_poly_eq`,
  `control_3n_plus_5_cycle187_poly_eq`, `control_5n_plus_1_cycles_poly_eq`.
* `finite_poly_solution_is_cycle_combination`: conversely, over **any** commutative ring a
  polynomial solution is supported on a finite `T`-invariant set on which `T` is injective,
  with coefficients constant along `T` (a combination of cycle indicators).
* `mod_two_solution_lifts_to_binary`: over `ZMod 2` the solutions are exactly the genuine
  `{0,1}` cycle polynomials, valid over every ring — passing to `𝔽₂` loses nothing.
* `false_frobenius_f2_no_nonconstant_poly`, `frobenius_cube_fails_f2`: the *false*
  Frobenius-style replacement `O(X³) ↦ O(X)³` has only constant solutions, but
  `O(X³) ≠ O(X)³` in `(ZMod 2)[X]`, so this says nothing about the true equation.
* `spurious_binary_cyclotomic_witness_14`: a 14-element non-cycle support whose shortcut
  residual is divisible by `(X³ - 1)³` in `ℤ[X]` (explicit quotient certificate): finitely
  many root conditions at cube roots of unity do not force cycle rigidity.

## Pillar 3.5 — weighted and entropy barriers

* `subcritical_weighted_l2_no_gap`: for every real `α ≤ 1` the divergence operator has no
  spectral gap on `ℓ²(n^α)`.
* `entropy_deficit_cesaro_floor`, `quintic_entropy_floor_constant`,
  `quintic_syracuse_entropy_floor_of_entropy_inequalities`: the abstract real-analysis core of
  the `5n + 1` entropy floor `τ ≥ 8 log(5/4) / (5 log 5)`. This is **conditional**: the
  entropy inequalities are hypotheses, and the quintic Syracuse random walk itself is *not*
  formalized here.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly

open Collatz
open Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler
open Collatz.Wave31.DivergentSummabilityAndAffineDefects
open Filter Topology
open scoped BigOperators Classical

open private shortcut_pos shortcutIter_pos shortcutIter_add shortcutIter_succ_right
  shortcut_eq_collatz_iter shortcutIter_eq_collatz_iter shortcutOddCount_le
  shortcutIter_lt_two_mul_three_pow card_range_shortcutOddCount_eq shortcutRho_bounds
  geom_sum_le_inv_one_sub from
  Collatz.Wave31.DivergentSummabilityAndAffineDefects

/-! ## Section 0: shared definitions -/

section Shared

/-- Shortcut Collatz map `T(n) = n / 2` (even) or `(3 n + 1) / 2` (odd). -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `T` is definitionally Wave 31B's `shortcut`. -/
theorem T_eq_shortcut : T = shortcut := rfl

/-- Generalized shortcut map: `n ↦ n / 2` (even), `n ↦ a * (n / 2) + s` (odd). For odd
`n = 2j + 1` and odd `q`, `(q n + d) / 2 = q j + (q + d) / 2`, so `(a, s) = (q, (q + d) / 2)`. -/
def genT (a s n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else a * (n / 2) + s

/-- `3n - 1` shortcut control map. -/
def Tminus (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n - 1) / 2

/-- `5n + 1` shortcut control map. -/
def Tquint (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (5 * n + 1) / 2

/-- `3n + 5` shortcut control map. -/
def Tplus5 (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 5) / 2

theorem T_eq_genT : T = genT 3 2 := by
  funext n; unfold T genT; split_ifs <;> omega

theorem Tminus_eq_genT : Tminus = genT 3 1 := by
  funext n; unfold Tminus genT; split_ifs <;> omega

theorem Tquint_eq_genT : Tquint = genT 5 3 := by
  funext n; unfold Tquint genT; split_ifs <;> omega

theorem Tplus5_eq_genT : Tplus5 = genT 3 4 := by
  funext n; unfold Tplus5 genT; split_ifs <;> omega

/-- Affine multiplier `a(n) = 1/2` (even) or `3/2` (odd). -/
noncomputable def mult (n : ℕ) : ℝ := if n % 2 = 0 then (1 / 2 : ℝ) else 3 / 2

/-- Unweighted arithmetic divergence operator `(B f)(n) = f(n) - a(n) f(T n)`. -/
noncomputable def divOp (f : ℕ → ℝ) (n : ℕ) : ℝ := f n - mult n * f (T n)

private theorem mult_nonneg (n : ℕ) : 0 ≤ mult n := by
  unfold mult; split_ifs <;> norm_num

private theorem iter_add (a b m : ℕ) :
    Collatz.iter (a + b) m = Collatz.iter b (Collatz.iter a m) := by
  induction a generalizing m with
  | zero => simp [Collatz.iter]
  | succ a ih => rw [Nat.succ_add]; exact ih (Collatz.step m)

private theorem step_pos {n : ℕ} (hn : 0 < n) : 0 < Collatz.step n := by
  unfold Collatz.step; split_ifs <;> omega

private theorem iter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < Collatz.iter k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih => exact ih (step_pos hn)

private theorem iter_trivial (t : ℕ) : ∀ y : ℕ, (y = 1 ∨ y = 2 ∨ y = 4) →
    (Collatz.iter t y = 1 ∨ Collatz.iter t y = 2 ∨ Collatz.iter t y = 4) := by
  induction t with
  | zero => intro y hy; exact hy
  | succ t ih =>
    intro y hy
    apply ih
    rcases hy with rfl | rfl | rfl <;> decide

private theorem iter_mul_period {x k : ℕ} (hcyc : Collatz.iter k x = x) (N : ℕ) :
    Collatz.iter (k * N) x = x := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Nat.mul_succ, iter_add, ih, hcyc]

private theorem cycle_reaching_one {x k i : ℕ} (hk : 0 < k) (hcyc : Collatz.iter k x = x)
    (hi : Collatz.iter i x = 1) : x = 1 ∨ x = 2 ∨ x = 4 := by
  have hle : i ≤ k * i := Nat.le_mul_of_pos_left i hk
  have h1 : Collatz.iter (k * i) x = Collatz.iter (k * i - i) (Collatz.iter i x) := by
    rw [← iter_add]; congr 1; omega
  rw [iter_mul_period hcyc i, hi] at h1
  have := iter_trivial (k * i - i) 1 (Or.inl rfl)
  rw [← h1] at this; exact this

private theorem bounded_seq_repeats (g : ℕ → ℕ) (B : ℕ) (h : ∀ k, g k ≤ B) :
    ∃ a b : ℕ, a < b ∧ g a = g b := by
  have hcard : (Finset.range (B + 1)).card < (Finset.range (B + 2)).card := by simp
  obtain ⟨a, -, b, -, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := g)
      (fun k _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (h k))))
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact ⟨a, b, h, heq⟩
  · exact ⟨b, a, h, heq.symm⟩

private theorem bdd_shortcut_iff (m : ℕ) :
    BddAbove (Set.range (fun k => Collatz.iter k (shortcut m))) ↔
      BddAbove (Set.range (fun k => Collatz.iter k m)) := by
  obtain ⟨t, ht1, ht2, hts⟩ := shortcut_eq_collatz_iter m
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B + m + Collatz.step m, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    by_cases hk : t ≤ k
    · have hkk : Collatz.iter k m = Collatz.iter (k - t) (shortcut m) := by
        rw [hts, ← iter_add]; congr 1; omega
      have h2 : Collatz.iter (k - t) (shortcut m) ≤ B := hB (Set.mem_range_self (k - t))
      omega
    · have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · show m ≤ _; omega
      · show Collatz.step m ≤ _; omega
  · rintro ⟨B, hB⟩
    refine ⟨B, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [hts, ← iter_add]
    exact hB (Set.mem_range_self (t + k))

private theorem shortcut_orbit_repeats {n : ℕ}
    (hb : BddAbove (Set.range (fun k => Collatz.iter k n))) :
    ∃ a b : ℕ, a < b ∧ shortcutIter a n = shortcutIter b n := by
  obtain ⟨B, hB⟩ := hb
  refine bounded_seq_repeats (fun k => shortcutIter k n) B (fun k => ?_)
  obtain ⟨t, -, -, ht⟩ := shortcutIter_eq_collatz_iter k n
  rw [ht]; exact hB (Set.mem_range_self t)

private theorem shortcut_two_mul (m : ℕ) : shortcut (2 * m) = m := by
  unfold shortcut; simp

private theorem shortcut_two_mul_sub_one {r : ℕ} (hr : 1 ≤ r) :
    shortcut (2 * r - 1) = 3 * r - 1 := by
  unfold shortcut
  have h : ¬ (2 * r - 1) % 2 = 0 := by omega
  simp only [h, ↓reduceIte]; omega

private theorem shortcut_odd_pre {m : ℕ} (h : m % 3 = 2) : shortcut ((2 * m - 1) / 3) = m := by
  unfold shortcut
  have h1 : ¬ ((2 * m - 1) / 3) % 2 = 0 := by omega
  simp only [h1, ↓reduceIte]; omega

private theorem shortcut_eq_cases {n m : ℕ} (h : shortcut n = m) :
    n = 2 * m ∨ (m % 3 = 2 ∧ n = (2 * m - 1) / 3) := by
  unfold shortcut at h
  split_ifs at h <;> omega

private theorem shortcut_cast_even {y : ℕ} (h : y % 2 = 0) :
    (shortcut y : ℝ) = (y : ℝ) / 2 := by
  have h2 : 2 * shortcut y = y := by unfold shortcut; simp only [h, ↓reduceIte]; omega
  have hc : (2 : ℝ) * (shortcut y : ℝ) = y := by exact_mod_cast h2
  linarith

private theorem shortcut_cast_odd {y : ℕ} (h : ¬ y % 2 = 0) :
    (shortcut y : ℝ) = (3 * (y : ℝ) + 1) / 2 := by
  have h2 : 2 * shortcut y = 3 * y + 1 := by unfold shortcut; simp only [h, ↓reduceIte]; omega
  have hc : (2 : ℝ) * (shortcut y : ℝ) = 3 * y + 1 := by exact_mod_cast h2
  linarith

/-- `a(y) / T(y) ≤ 1 / y`: the affine multiplier never beats the height ratio. -/
private theorem mult_div_le {y : ℕ} (hy : 0 < y) :
    mult y * (1 / (shortcut y : ℝ)) ≤ 1 / (y : ℝ) := by
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  by_cases hpar : y % 2 = 0
  · have hval : mult y * (1 / (shortcut y : ℝ)) = 1 / (y : ℝ) := by
      rw [shortcut_cast_even hpar]; unfold mult; rw [ite_eq_left hpar]; field_simp
    rw [hval]
  · have hval : mult y * (1 / (shortcut y : ℝ)) = 3 / (3 * (y : ℝ) + 1) := by
      rw [shortcut_cast_odd hpar]; unfold mult; rw [ite_eq_right hpar]; field_simp
    rw [hval, div_le_div_iff₀ (by positivity) hyR]; linarith

end Shared

/-! ## Section 1: Pillar 1 -/

section Pillar1

/-! ### 1.1 The divergence operator -/

private theorem unbdd_isDivergent {m : ℕ}
    (h : ¬ BddAbove (Set.range (fun k => Collatz.iter k m))) : IsDivergentOrbit m := by
  intro B
  by_contra hcon
  push Not at hcon
  exact h ⟨B, by rintro _ ⟨k, rfl⟩; exact hcon k⟩

private theorem div_summable : ∀ m : ℕ, 0 < m →
    ¬ BddAbove (Set.range (fun k => Collatz.iter k m)) →
    Summable (fun k : ℕ => (1 : ℝ) / (shortcutIter k m : ℝ)) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm hd
    by_cases hodd : m % 2 = 1
    · exact (divergent_shortcut_reciprocal_tail_bound hodd (unbdd_isDivergent hd)).2.1
    · have hs : shortcut m = m / 2 := by
        unfold shortcut; simp [show m % 2 = 0 by omega]
      have hd' : ¬ BddAbove (Set.range (fun k => Collatz.iter k (shortcut m))) :=
        fun h => hd ((bdd_shortcut_iff m).mp h)
      have hrec := ih (shortcut m) (by omega) (by omega) hd'
      exact (summable_nat_add_iff (f := fun k : ℕ => (1 : ℝ) / (shortcutIter k m : ℝ)) 1).mp hrec

/-- Logarithmic attenuation `log (3y / (3y + 1))` at odd `y`, `0` at even `y`. -/
private noncomputable def logAtt (y : ℕ) : ℝ :=
  if y % 2 = 1 then Real.log (3 * (y : ℝ) / (3 * (y : ℝ) + 1)) else 0

private theorem logAtt_nonpos (y : ℕ) : logAtt y ≤ 0 := by
  unfold logAtt; split_ifs
  · apply Real.log_nonpos
    · positivity
    · rw [div_le_one (by positivity)]; linarith
  · exact le_refl 0

private theorem logAtt_abs_le {y : ℕ} (hy : 0 < y) : |logAtt y| ≤ 1 / (y : ℝ) := by
  have hyR : (1 : ℝ) ≤ y := by exact_mod_cast hy
  rw [abs_of_nonpos (logAtt_nonpos y)]
  unfold logAtt; split_ifs
  · have h1 : -Real.log (3 * (y : ℝ) / (3 * y + 1)) = Real.log ((3 * (y : ℝ) + 1) / (3 * y)) := by
      rw [← Real.log_inv, inv_div]
    rw [h1]
    have h2 := Real.log_le_sub_one_of_pos (show 0 < (3 * (y : ℝ) + 1) / (3 * y) by positivity)
    have h3 : (3 * (y : ℝ) + 1) / (3 * y) - 1 = 1 / (3 * y) := by field_simp; ring
    have h4 : 1 / (3 * (y : ℝ)) ≤ 1 / y :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  · rw [neg_zero]; positivity

private theorem logAtt_summable {m : ℕ} (hm : 0 < m)
    (hd : ¬ BddAbove (Set.range (fun k => Collatz.iter k m))) :
    Summable (fun k : ℕ => logAtt (shortcutIter k m)) := by
  refine Summable.of_norm_bounded (div_summable m hm hd) (fun k => ?_)
  rw [Real.norm_eq_abs]
  exact logAtt_abs_le (shortcutIter_pos hm k)

/-- **Canonical positive `ℓ²` zero mode** `F_D(n) = (1/n) ∏_{T^j n odd} 3 T^j n / (3 T^j n + 1)`
on the union of all divergent components (and `0` elsewhere). -/
noncomputable def zeroMode (m : ℕ) : ℝ :=
  if 0 < m ∧ ¬ BddAbove (Set.range (fun k => Collatz.iter k m)) then
    (1 / (m : ℝ)) * Real.exp (∑' k : ℕ, logAtt (shortcutIter k m)) else 0

private theorem zeroMode_step {m : ℕ} (hm : 0 < m) :
    zeroMode m = mult m * zeroMode (shortcut m) := by
  have hpos' : 0 < shortcut m := shortcut_pos hm
  by_cases hd : BddAbove (Set.range (fun k => Collatz.iter k m))
  · have hd' := (bdd_shortcut_iff m).mpr hd
    simp [zeroMode, hd, hd']
  · have hd' : ¬ BddAbove (Set.range (fun k => Collatz.iter k (shortcut m))) :=
      fun h => hd ((bdd_shortcut_iff m).mp h)
    have hsum := logAtt_summable hm hd
    have hsplit : ∑' k : ℕ, logAtt (shortcutIter k m) =
        logAtt m + ∑' k : ℕ, logAtt (shortcutIter k (shortcut m)) := hsum.tsum_eq_zero_add
    unfold zeroMode
    rw [ite_eq_left ⟨hm, hd⟩, ite_eq_left ⟨hpos', hd'⟩, hsplit, Real.exp_add]
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    by_cases hpar : m % 2 = 0
    · have hl : logAtt m = 0 := by
        unfold logAtt; rw [ite_eq_right (by omega)]
      rw [hl, Real.exp_zero, shortcut_cast_even hpar]
      unfold mult; rw [ite_eq_left hpar]
      field_simp
    · have hl : Real.exp (logAtt m) = 3 * (m : ℝ) / (3 * m + 1) := by
        unfold logAtt; rw [ite_eq_left (by omega), Real.exp_log (by positivity)]
      rw [hl, shortcut_cast_odd hpar]
      unfold mult; rw [ite_eq_right hpar]
      field_simp

private theorem zeroMode_nonneg (m : ℕ) : 0 ≤ zeroMode m := by
  unfold zeroMode; split_ifs
  · positivity
  · exact le_refl 0

private theorem zeroMode_le (m : ℕ) : zeroMode m ≤ 1 / (m : ℝ) := by
  unfold zeroMode; split_ifs with h
  · have hexp : Real.exp (∑' k : ℕ, logAtt (shortcutIter k m)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact tsum_nonpos (fun k => logAtt_nonpos _)
    have hm : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
    calc 1 / (m : ℝ) * Real.exp (∑' k : ℕ, logAtt (shortcutIter k m))
        ≤ 1 / (m : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp hm
      _ = 1 / (m : ℝ) := mul_one _
  · positivity

private theorem zeroMode_pos {m : ℕ} (hm : 0 < m)
    (hd : ¬ BddAbove (Set.range (fun k => Collatz.iter k m))) : 0 < zeroMode m := by
  unfold zeroMode; rw [ite_eq_left ⟨hm, hd⟩]
  have : (0 : ℝ) < m := by exact_mod_cast hm
  positivity

private theorem sq_summable_of_le_inv (f : ℕ → ℝ) (h0 : ∀ m, 0 ≤ f m)
    (h1 : ∀ m, f m ≤ 1 / (m : ℝ)) : Summable (fun m => (f m) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun m => sq_nonneg _) (fun m => ?_)
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  rw [← one_div_pow]
  exact pow_le_pow_left₀ (h0 m) (h1 m) 2

/-- **Existence of the canonical zero mode on every divergent component.** -/
theorem divergent_zero_mode_spec :
    Summable (fun n => (zeroMode n) ^ 2) ∧
    (∀ m : ℕ, 0 ≤ zeroMode m ∧ zeroMode m ≤ 1 / (m : ℝ)) ∧
    (∀ r ≥ 1, 2 * zeroMode (2 * r) = zeroMode r) ∧
    (∀ r ≥ 1, 2 * zeroMode (2 * r - 1) = 3 * zeroMode (3 * r - 1)) ∧
    (∀ n > 0, ¬ BddAbove (Set.range (fun k => Collatz.iter k n)) → 0 < zeroMode n) := by
  refine ⟨sq_summable_of_le_inv zeroMode zeroMode_nonneg zeroMode_le,
    fun m => ⟨zeroMode_nonneg m, zeroMode_le m⟩, ?_, ?_, fun n hn hd => zeroMode_pos hn hd⟩
  · intro r hr
    have h := zeroMode_step (m := 2 * r) (by omega)
    have hmult : mult (2 * r) = 1 / 2 := by unfold mult; simp
    rw [shortcut_two_mul, hmult] at h; linarith
  · intro r hr
    have h := zeroMode_step (m := 2 * r - 1) (by omega)
    have hmult : mult (2 * r - 1) = 3 / 2 := by
      unfold mult; rw [ite_eq_right (by omega)]
    rw [shortcut_two_mul_sub_one hr, hmult] at h; linarith

private theorem mult_prod_eq (k m : ℕ) :
    ∃ K : ℕ, ∏ i ∈ Finset.range k, mult (shortcutIter i m) = (3 : ℝ) ^ K / (2 : ℝ) ^ k := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨K, hK⟩ := ih
    rw [Finset.prod_range_succ, hK]
    by_cases h : shortcutIter k m % 2 = 0
    · refine ⟨K, ?_⟩
      unfold mult; rw [ite_eq_left h, pow_succ]; field_simp
    · refine ⟨K + 1, ?_⟩
      unfold mult; rw [ite_eq_right h, pow_succ, pow_succ]; field_simp

private theorem step_relation (f : ℕ → ℝ) (hev : ∀ r ≥ 1, 2 * f (2 * r) = f r)
    (hodd : ∀ r ≥ 1, 2 * f (2 * r - 1) = 3 * f (3 * r - 1)) {m : ℕ} (hm : 0 < m) :
    f m = mult m * f (shortcut m) := by
  by_cases hpar : m % 2 = 0
  · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
    have h := hev r (by omega)
    unfold mult; rw [ite_eq_left hpar, shortcut_two_mul]; linarith
  · obtain ⟨r, hr1, rfl⟩ : ∃ r, 1 ≤ r ∧ m = 2 * r - 1 := ⟨(m + 1) / 2, by omega, by omega⟩
    have h := hodd r hr1
    unfold mult; rw [ite_eq_right hpar, shortcut_two_mul_sub_one hr1]; linarith

private theorem iterate_relation (f : ℕ → ℝ)
    (hstep : ∀ m, 0 < m → f m = mult m * f (shortcut m)) :
    ∀ k m : ℕ, 0 < m →
      f m = (∏ i ∈ Finset.range k, mult (shortcutIter i m)) * f (shortcutIter k m) := by
  intro k
  induction k with
  | zero => intro m _; simp [shortcutIter]
  | succ k ih =>
    intro m hm
    have h1 := hstep m hm
    have h2 := ih (shortcut m) (shortcut_pos hm)
    rw [Finset.prod_range_succ']
    simp only [shortcutIter]
    rw [h1, h2]; ring

private theorem three_pow_ne_two_pow {K P : ℕ} (hP : 0 < P) : 3 ^ K ≠ 2 ^ P := by
  have h3 : ∀ K : ℕ, (3 ^ K) % 2 = 1 := by
    intro K
    induction K with
    | zero => rfl
    | succ K ih => rw [pow_succ]; omega
  have h2 : (2 ^ P) % 2 = 0 := by
    obtain ⟨d, rfl⟩ : ∃ d, P = d + 1 := ⟨P - 1, by omega⟩
    rw [pow_succ]; omega
  intro h
  have := h3 K
  omega

private theorem kernel_zero_of_bdd (f : ℕ → ℝ) (hev : ∀ r ≥ 1, 2 * f (2 * r) = f r)
    (hodd : ∀ r ≥ 1, 2 * f (2 * r - 1) = 3 * f (3 * r - 1)) (n : ℕ) (hn : 1 ≤ n)
    (hb : BddAbove (Set.range (fun k => Collatz.iter k n))) : f n = 0 := by
  have hstep : ∀ m, 0 < m → f m = mult m * f (shortcut m) :=
    fun m hm => step_relation f hev hodd hm
  obtain ⟨a, b, hab, heq⟩ := shortcut_orbit_repeats hb
  have hppos : 0 < shortcutIter a n := shortcutIter_pos hn a
  have hper : shortcutIter (b - a) (shortcutIter a n) = shortcutIter a n := by
    rw [← shortcutIter_add, show a + (b - a) = b by omega, ← heq]
  have h1 := iterate_relation f hstep (b - a) (shortcutIter a n) hppos
  rw [hper] at h1
  obtain ⟨K, hK⟩ := mult_prod_eq (b - a) (shortcutIter a n)
  rw [hK] at h1
  have hne : (3 : ℝ) ^ K / (2 : ℝ) ^ (b - a) ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq (by positivity)] at h
    have hnat : 3 ^ K = 2 ^ (b - a) := by exact_mod_cast h
    exact three_pow_ne_two_pow (by omega) hnat
  have hfp : f (shortcutIter a n) = 0 := by
    have hz : (1 - (3 : ℝ) ^ K / (2 : ℝ) ^ (b - a)) * f (shortcutIter a n) = 0 := by linarith
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd (by linarith) hne
    · exact h
  have h2 := iterate_relation f hstep a n hn
  rw [hfp, mul_zero] at h2
  exact h2

/-- **Pillar 1.1 — `ker B = {0}` iff no divergent orbit.** -/
theorem div_operator_injective_iff_all_orbits_bounded :
    (∀ f : ℕ → ℝ, Summable (fun n => (f n) ^ 2) →
      (∀ r ≥ 1, 2 * f (2 * r) = f r) →
      (∀ r ≥ 1, 2 * f (2 * r - 1) = 3 * f (3 * r - 1)) → ∀ n ≥ 1, f n = 0) ↔
    ∀ n > 0, BddAbove (Set.range (fun k => Collatz.iter k n)) := by
  constructor
  · intro hker n hn
    by_contra hd
    obtain ⟨hsum, -, hev, hodd, hpos⟩ := divergent_zero_mode_spec
    have h0 := hker zeroMode hsum hev hodd n hn
    exact absurd h0 (hpos n hn hd).ne'
  · intro hbdd f _ hev hodd n hn
    exact kernel_zero_of_bdd f hev hodd n hn (hbdd n hn)

/-! ### 1.2 The conserved-current operator -/

private theorem current_abs_invariant (j : ℕ → ℝ) (hsum : Summable (fun n => |j n|))
    (hcons : ∀ m ≥ 1, j m = j (2 * m) + if m % 3 = 2 then j ((2 * m - 1) / 3) else 0) :
    ∀ m : ℕ, |j m| = |j (2 * m)| + if m % 3 = 2 then |j ((2 * m - 1) / 3)| else 0 := by
  have hd_nonneg : ∀ m : ℕ, 0 ≤
      |j (2 * m)| + (if m % 3 = 2 then |j ((2 * m - 1) / 3)| else 0) - |j m| := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hc := hcons m hm
      by_cases h3 : m % 3 = 2
      · rw [ite_eq_left h3] at hc ⊢
        have habs := abs_add_le (j (2 * m)) (j ((2 * m - 1) / 3))
        rw [← hc] at habs; linarith
      · rw [ite_eq_right h3] at hc ⊢
        rw [hc]; simp
  have he : Summable (fun m : ℕ => |j (2 * m)|) :=
    hsum.comp_injective (i := fun m : ℕ => 2 * m) (fun a b h => by simpa using h)
  have ho : Summable (fun t : ℕ => |j (2 * t + 1)|) :=
    hsum.comp_injective (i := fun t : ℕ => 2 * t + 1) (fun a b h => by simpa using h)
  have hinj3 : Function.Injective (fun t : ℕ => 3 * t + 2) := fun a b h => by simpa using h
  have hgo : HasSum (fun m : ℕ => if m % 3 = 2 then |j ((2 * m - 1) / 3)| else 0)
      (∑' t : ℕ, |j (2 * t + 1)|) := by
    have hcomp : ((fun m : ℕ => if m % 3 = 2 then |j ((2 * m - 1) / 3)| else 0) ∘
        fun t : ℕ => 3 * t + 2) = fun t : ℕ => |j (2 * t + 1)| := by
      funext t
      have h3 : (3 * t + 2) % 3 = 2 := by omega
      have h4 : (2 * (3 * t + 2) - 1) / 3 = 2 * t + 1 := by omega
      simp only [Function.comp, h3, ↓reduceIte, h4]
    have h1 : HasSum ((fun m : ℕ => if m % 3 = 2 then |j ((2 * m - 1) / 3)| else 0) ∘
        fun t : ℕ => 3 * t + 2) (∑' t : ℕ, |j (2 * t + 1)|) := by
      rw [hcomp]; exact ho.hasSum
    refine (hinj3.hasSum_iff ?_).mp h1
    intro m hm
    have h3 : ¬ m % 3 = 2 := by
      intro h3
      exact hm ⟨m / 3, by simp only; omega⟩
    simp only [h3, ↓reduceIte]
  have htot : HasSum (fun m : ℕ =>
      |j (2 * m)| + (if m % 3 = 2 then |j ((2 * m - 1) / 3)| else 0) - |j m|) 0 := by
    have h := (he.hasSum.add hgo).sub hsum.hasSum
    have hz : (∑' m : ℕ, |j (2 * m)|) + (∑' t : ℕ, |j (2 * t + 1)|) - ∑' n : ℕ, |j n| = 0 := by
      rw [tsum_even_add_odd (f := fun n : ℕ => |j n|) he ho]; ring
    rw [hz] at h; exact h
  have hzero := (hasSum_zero_iff_of_nonneg hd_nonneg).mp htot
  intro m
  have hm := congrFun hzero m
  simp only [Pi.zero_apply] at hm
  linarith

private theorem current_zero_of_no_cycles
    (hnc : ∀ x > 0, (∃ k > 0, Collatz.iter k x = x) → x = 1 ∨ x = 2 ∨ x = 4)
    (j : ℕ → ℝ) (hsum : Summable (fun n => |j n|)) (h1 : j 1 = 0)
    (hcons : ∀ m ≥ 1, j m = j (2 * m) + if m % 3 = 2 then j ((2 * m - 1) / 3) else 0) :
    ∀ m ≥ 1, j m = 0 := by
  have hinv := current_abs_invariant j hsum hcons
  have hmono : ∀ n : ℕ, |j n| ≤ |j (shortcut n)| := by
    intro n
    have h := hinv (shortcut n)
    rcases shortcut_eq_cases (rfl : shortcut n = shortcut n) with hc | ⟨h3, hc⟩
    · have e : j (2 * shortcut n) = j n := by rw [← hc]
      rw [e] at h
      have hnn : 0 ≤ (if shortcut n % 3 = 2 then |j ((2 * shortcut n - 1) / 3)| else 0) := by
        split_ifs
        · exact abs_nonneg _
        · exact le_refl 0
      linarith
    · have e : j ((2 * shortcut n - 1) / 3) = j n := by rw [← hc]
      rw [ite_eq_left h3, e] at h
      linarith [abs_nonneg (j (2 * shortcut n))]
  have hmonoK : ∀ k n : ℕ, |j n| ≤ |j (shortcutIter k n)| := by
    intro k
    induction k with
    | zero => intro n; exact le_refl _
    | succ k ih => intro n; exact (hmono n).trans (ih (shortcut n))
  have h2 : j 2 = 0 := by
    have h := hcons 1 (le_refl 1)
    norm_num at h; linarith
  have h4 : j 4 = 0 := by
    have h := hcons 2 (by norm_num)
    norm_num at h; linarith
  intro m hm
  by_cases hinj : Function.Injective (fun k => shortcutIter k m)
  · have hs : Summable (fun k => |j (shortcutIter k m)|) :=
      hsum.comp_injective (i := fun k => shortcutIter k m) hinj
    have ht := hs.tendsto_atTop_zero
    have hle : |j m| ≤ 0 := ge_of_tendsto' ht (fun k => hmonoK k m)
    exact abs_nonpos_iff.mp hle
  · rw [Function.Injective] at hinj
    push Not at hinj
    obtain ⟨a₀, b₀, heq₀, hne₀⟩ := hinj
    obtain ⟨a, b, hab, heq⟩ : ∃ a b : ℕ, a < b ∧ shortcutIter a m = shortcutIter b m := by
      rcases Nat.lt_or_gt_of_ne hne₀ with h | h
      · exact ⟨a₀, b₀, h, heq₀⟩
      · exact ⟨b₀, a₀, h, heq₀.symm⟩
    have hppos : 0 < shortcutIter a m := shortcutIter_pos hm a
    have hper : shortcutIter (b - a) (shortcutIter a m) = shortcutIter a m := by
      rw [← shortcutIter_add, show a + (b - a) = b by omega, ← heq]
    obtain ⟨t, ht1, -, ht⟩ := shortcutIter_eq_collatz_iter (b - a) (shortcutIter a m)
    have hp124 := hnc (shortcutIter a m) hppos ⟨t, by omega, by rw [← ht, hper]⟩
    have hjp : j (shortcutIter a m) = 0 := by
      rcases hp124 with h | h | h <;> rw [h] <;> assumption
    have hle := hmonoK a m
    rw [hjp, abs_zero] at hle
    exact abs_nonpos_iff.mp hle

private theorem nontrivial_cycle_current {x k : ℕ} (hx : 0 < x) (hk : 0 < k)
    (hcyc : Collatz.iter k x = x) (hne : ¬ (x = 1 ∨ x = 2 ∨ x = 4)) :
    ∃ j : ℕ → ℝ, Summable (fun n => |j n|) ∧ j 0 = 0 ∧ j 1 = 0 ∧
      (∀ m ≥ 1, j m = j (2 * m) + if m % 3 = 2 then j ((2 * m - 1) / 3) else 0) ∧
      ∃ m ≥ 1, j m ≠ 0 := by
  have hno1 : ∀ i : ℕ, Collatz.iter i x ≠ 1 := fun i hi => hne (cycle_reaching_one hk hcyc hi)
  -- the frozen orbit of `x` is bounded
  have hbdd : BddAbove (Set.range (fun i => Collatz.iter i x)) := by
    refine ⟨(Finset.range k).sup (fun i => Collatz.iter i x), ?_⟩
    rintro _ ⟨i, rfl⟩
    dsimp only
    have hi : Collatz.iter i x = Collatz.iter (i % k) x := by
      conv_lhs => rw [← Nat.div_add_mod i k]
      rw [iter_add, iter_mul_period hcyc]
    rw [hi]
    exact Finset.le_sup (f := fun i => Collatz.iter i x) (Finset.mem_range.mpr (Nat.mod_lt i hk))
  obtain ⟨a, b, hab, heq⟩ := shortcut_orbit_repeats hbdd
  obtain ⟨p, hp⟩ : ∃ p, p = shortcutIter a x := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = b - a := ⟨_, rfl⟩
  have hPpos : 0 < P := by omega
  have hper : shortcutIter P p = p := by
    rw [hp, hP, ← shortcutIter_add, show a + (b - a) = b by omega, ← heq]
  have hmem_ne1 : ∀ i : ℕ, 0 < shortcutIter i p ∧ shortcutIter i p ≠ 1 := by
    intro i
    have hpos : 0 < shortcutIter i p := by
      rw [hp, ← shortcutIter_add]; exact shortcutIter_pos hx _
    refine ⟨hpos, ?_⟩
    rw [hp, ← shortcutIter_add]
    obtain ⟨t, -, -, ht⟩ := shortcutIter_eq_collatz_iter (a + i) x
    rw [ht]; exact hno1 t
  set C : Finset ℕ := (Finset.range P).image (fun i => shortcutIter i p) with hC
  have hCclosed : ∀ m ∈ C, shortcut m ∈ C := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_range] at hi
    rw [← shortcutIter_succ_right]
    by_cases hlast : i + 1 < P
    · exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr hlast, rfl⟩
    · have : i + 1 = P := by omega
      rw [this, hper]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hPpos, rfl⟩
  have hCpre : ∀ m ∈ C, ∃ n ∈ C, shortcut n = m := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_range] at hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · refine ⟨shortcutIter (P - 1) p,
        Finset.mem_image.mpr ⟨P - 1, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
      rw [← shortcutIter_succ_right, show P - 1 + 1 = P by omega, hper]; rfl
    · refine ⟨shortcutIter (i - 1) p,
        Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
      rw [← shortcutIter_succ_right, show i - 1 + 1 = i by omega]
  have himg : C.image shortcut = C := by
    ext m
    rw [Finset.mem_image]
    constructor
    · rintro ⟨n, hn, rfl⟩; exact hCclosed n hn
    · intro hm; exact hCpre m hm
  have hinj : Set.InjOn shortcut (C : Set ℕ) := Finset.card_image_iff.mp (by rw [himg])
  have hpC : p ∈ C := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hPpos, rfl⟩
  have h0C : (0 : ℕ) ∉ C := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    have := (hmem_ne1 i).1
    omega
  have h1C : (1 : ℕ) ∉ C := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    exact (hmem_ne1 i).2 hi
  refine ⟨fun m => if m ∈ C then 1 else 0, ?_, ?_, ?_, ?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := C) (fun m hm => ?_)
    simp only [hm, ↓reduceIte, abs_zero]
  · simp only [h0C, ↓reduceIte]
  · simp only [h1C, ↓reduceIte]
  · intro m hm
    by_cases hmC : m ∈ C
    · obtain ⟨n, hnC, hnm⟩ := hCpre m hmC
      rcases shortcut_eq_cases hnm with hc | ⟨h3, hc⟩
      · -- the even preimage `2m` lies in `C`
        have h2m : 2 * m ∈ C := hc ▸ hnC
        have hodd_not : ¬ (m % 3 = 2 ∧ (2 * m - 1) / 3 ∈ C) := by
          rintro ⟨h3, hmem⟩
          have := hinj (Finset.mem_coe.mpr hmem) (Finset.mem_coe.mpr h2m)
            (by rw [shortcut_odd_pre h3, shortcut_two_mul])
          omega
        by_cases h3 : m % 3 = 2
        · have hnot : (2 * m - 1) / 3 ∉ C := fun h => hodd_not ⟨h3, h⟩
          simp only [hmC, h2m, h3, hnot, ↓reduceIte]; norm_num
        · simp only [hmC, h2m, h3, ↓reduceIte]; norm_num
      · have hoddC : (2 * m - 1) / 3 ∈ C := hc ▸ hnC
        have h2m : 2 * m ∉ C := by
          intro hmem
          have := hinj (Finset.mem_coe.mpr hoddC) (Finset.mem_coe.mpr hmem)
            (by rw [shortcut_odd_pre h3, shortcut_two_mul])
          omega
        simp only [hmC, h2m, h3, hoddC, ↓reduceIte]; norm_num
    · have h2m : 2 * m ∉ C := by
        intro hmem
        have := hCclosed _ hmem
        rw [shortcut_two_mul] at this; exact hmC this
      by_cases h3 : m % 3 = 2
      · have hnot : (2 * m - 1) / 3 ∉ C := by
          intro hmem
          have := hCclosed _ hmem
          rw [shortcut_odd_pre h3] at this; exact hmC this
        simp only [hmC, h2m, h3, hnot, ↓reduceIte]; norm_num
      · simp only [hmC, h2m, h3, ↓reduceIte]; norm_num
  · refine ⟨p, ?_, ?_⟩
    · have := (hmem_ne1 0).1
      exact this
    · simp only [hpC, ↓reduceIte]; norm_num

/-- **Pillar 1.2 — `ker J = {0}` iff no nontrivial cycle.** -/
theorem conserved_current_injective_iff_no_nontrivial_cycles :
    (∀ j : ℕ → ℝ, Summable (fun n => |j n|) → j 0 = 0 → j 1 = 0 →
      (∀ m ≥ 1, j m = j (2 * m) + if m % 3 = 2 then j ((2 * m - 1) / 3) else 0) →
      ∀ m ≥ 1, j m = 0) ↔
    (∀ x > 0, (∃ k > 0, Collatz.iter k x = x) → x = 1 ∨ x = 2 ∨ x = 4) := by
  constructor
  · intro hker x hx ⟨k, hk, hcyc⟩
    by_contra hne
    obtain ⟨j, hsum, h0, h1, hcons, m, hm, hjm⟩ := nontrivial_cycle_current hx hk hcyc hne
    exact hjm (hker j hsum h0 h1 hcons m hm)
  · intro hnc j hsum _ h1 hcons
    exact current_zero_of_no_cycles hnc j hsum h1 hcons

/-! ### 1.3 Combined equivalence -/

/-- `Collatz.Conjecture` splits as "all orbits bounded" ∧ "no nontrivial cycles". -/
theorem conjecture_iff_bounded_and_no_nontrivial_cycles :
    Collatz.Conjecture ↔
      ((∀ n > 0, BddAbove (Set.range (fun k => Collatz.iter k n))) ∧
       (∀ x > 0, (∃ k > 0, Collatz.iter k x = x) → x = 1 ∨ x = 2 ∨ x = 4)) := by
  constructor
  · intro hconj
    refine ⟨fun n hn => ?_, fun x hx ⟨k, hk, hcyc⟩ => ?_⟩
    · obtain ⟨k, hk⟩ := hconj n hn
      refine ⟨(Finset.range (k + 1)).sup (fun i => Collatz.iter i n) + 4, ?_⟩
      rintro _ ⟨i, rfl⟩
      dsimp only
      by_cases hik : i ≤ k
      · have := Finset.le_sup (f := fun i => Collatz.iter i n)
          (Finset.mem_range.mpr (show i < k + 1 by omega))
        omega
      · have hi : Collatz.iter i n = Collatz.iter (i - k) 1 := by
          rw [← hk, ← iter_add]; congr 1; omega
        have := iter_trivial (i - k) 1 (Or.inl rfl)
        omega
    · obtain ⟨i, hi⟩ := hconj x hx
      exact cycle_reaching_one hk hcyc hi
  · rintro ⟨hbdd, hnc⟩ n hn
    obtain ⟨B, hB⟩ := hbdd n hn
    obtain ⟨a, b, hab, heq⟩ := bounded_seq_repeats (fun k => Collatz.iter k n) B
      (fun k => hB (Set.mem_range_self k))
    have hper : Collatz.iter (b - a) (Collatz.iter a n) = Collatz.iter a n := by
      rw [← iter_add, show a + (b - a) = b by omega, ← heq]
    rcases hnc (Collatz.iter a n) (iter_pos hn a) ⟨b - a, by omega, hper⟩ with h | h | h
    · exact ⟨a, h⟩
    · exact ⟨a + 1, by rw [iter_add, h]; rfl⟩
    · exact ⟨a + 2, by rw [iter_add, h]; rfl⟩

/-- **Pillar 1.3 — stopping-time-free equivalence with the frozen conjecture.** -/
theorem combined_arithmetic_operators_iff_conjecture :
    Collatz.Conjecture ↔
      ((∀ f : ℕ → ℝ, Summable (fun n => (f n) ^ 2) →
          (∀ r ≥ 1, 2 * f (2 * r) = f r) →
          (∀ r ≥ 1, 2 * f (2 * r - 1) = 3 * f (3 * r - 1)) → ∀ n ≥ 1, f n = 0) ∧
       (∀ j : ℕ → ℝ, Summable (fun n => |j n|) → j 0 = 0 → j 1 = 0 →
          (∀ m ≥ 1, j m = j (2 * m) + if m % 3 = 2 then j ((2 * m - 1) / 3) else 0) →
          ∀ m ≥ 1, j m = 0)) := by
  rw [div_operator_injective_iff_all_orbits_bounded,
    conserved_current_injective_iff_no_nontrivial_cycles]
  exact conjecture_iff_bounded_and_no_nontrivial_cycles

/-! ### 1.4 No uniform spectral gap -/

/-- First-hit ancestor-tree function of a target `z`:
`g_z(y) = (1/z) ∏_{j < τ_z(y)} a(T^j y)` if `y` reaches `z`, else `0`. -/
noncomputable def treeFn (z y : ℕ) : ℝ :=
  if h : ∃ t, shortcutIter t y = z then
    (1 / (z : ℝ)) * ∏ i ∈ Finset.range (Nat.find h), mult (shortcutIter i y)
  else 0

private theorem treeFn_self (z : ℕ) : treeFn z z = 1 / (z : ℝ) := by
  have h : ∃ t, shortcutIter t z = z := ⟨0, rfl⟩
  have hf : Nat.find h = 0 := (Nat.find_eq_zero h).mpr rfl
  unfold treeFn; rw [dite_eq_left h, hf]; simp

private theorem treeFn_step {z y : ℕ} (hne : y ≠ z) :
    treeFn z y = mult y * treeFn z (shortcut y) := by
  by_cases h : ∃ t, shortcutIter t y = z
  · have h0 : ¬ shortcutIter 0 y = z := hne
    have h' : ∃ t, shortcutIter (t + 1) y = z := by
      obtain ⟨t, ht⟩ := h
      cases t with
      | zero => exact absurd ht h0
      | succ t => exact ⟨t, ht⟩
    have h'' : ∃ t, shortcutIter t (shortcut y) = z := h'
    have hfind : Nat.find h = Nat.find h'' + 1 := Nat.find_comp_succ h h' h0
    unfold treeFn
    rw [dite_eq_left h, dite_eq_left h'', hfind, Finset.prod_range_succ']
    simp only [shortcutIter]; ring
  · have h'' : ¬ ∃ t, shortcutIter t (shortcut y) = z := by
      rintro ⟨t, ht⟩; exact h ⟨t + 1, ht⟩
    unfold treeFn; rw [dite_eq_right h, dite_eq_right h'', mul_zero]

private theorem treeFn_nonneg (z y : ℕ) : 0 ≤ treeFn z y := by
  unfold treeFn; split_ifs
  · exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => mult_nonneg _))
  · exact le_refl 0

private theorem treeFn_le_aux (z : ℕ) : ∀ t y : ℕ, 0 < y → shortcutIter t y = z →
    treeFn z y ≤ 1 / (y : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro y _ h
    have hyz : y = z := h
    rw [hyz, treeFn_self]
  | succ t ih =>
    intro y hy h
    by_cases hyz : y = z
    · rw [hyz, treeFn_self]
    · rw [treeFn_step hyz]
      have h1 := ih (shortcut y) (shortcut_pos hy) h
      exact (mul_le_mul_of_nonneg_left h1 (mult_nonneg y)).trans (mult_div_le hy)

private theorem shortcutIter_zero (t : ℕ) : shortcutIter t 0 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

private theorem treeFn_le {z : ℕ} (hz : 0 < z) (y : ℕ) : treeFn z y ≤ 1 / (y : ℝ) := by
  by_cases h : ∃ t, shortcutIter t y = z
  · obtain ⟨t, ht⟩ := h
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · rw [shortcutIter_zero] at ht; omega
    · exact treeFn_le_aux z t y hy ht
  · unfold treeFn; rw [dite_eq_right h]; positivity

private theorem divOp_treeFn_off {z y : ℕ} (hne : y ≠ z) : divOp (treeFn z) y = 0 := by
  unfold divOp; rw [T_eq_shortcut, treeFn_step hne]; ring

private theorem divOp_treeFn_self {z : ℕ} (hz : 0 < z) :
    0 ≤ divOp (treeFn z) z ∧ divOp (treeFn z) z ≤ 1 / (z : ℝ) := by
  unfold divOp
  rw [T_eq_shortcut, treeFn_self]
  have h1 : 0 ≤ mult z * treeFn z (shortcut z) :=
    mul_nonneg (mult_nonneg z) (treeFn_nonneg _ _)
  have h2 : mult z * treeFn z (shortcut z) ≤ 1 / (z : ℝ) :=
    (mul_le_mul_of_nonneg_left (treeFn_le hz _) (mult_nonneg z)).trans (mult_div_le hz)
  constructor <;> linarith

private theorem shortcutIter_mersenne_chain : ∀ i a j : ℕ,
    shortcutIter i (3 ^ a * 2 ^ (i + j) - 1) = 3 ^ (a + i) * 2 ^ j - 1 := by
  intro i
  induction i with
  | zero => intro a j; simp [shortcutIter]
  | succ i ih =>
    intro a j
    have hstep : shortcut (3 ^ a * 2 ^ (i + 1 + j) - 1) = 3 ^ (a + 1) * 2 ^ (i + j) - 1 := by
      have hpos : 0 < 3 ^ a * 2 ^ (i + j) := by positivity
      have he : 3 ^ a * 2 ^ (i + 1 + j) = 2 * (3 ^ a * 2 ^ (i + j)) := by
        rw [show i + 1 + j = (i + j) + 1 by omega, pow_succ]; ring
      have h3 : 3 ^ (a + 1) * 2 ^ (i + j) = 3 * (3 ^ a * 2 ^ (i + j)) := by
        rw [pow_succ]; ring
      rw [he, h3]
      generalize 3 ^ a * 2 ^ (i + j) = w at hpos
      unfold shortcut
      have hodd : ¬ (2 * w - 1) % 2 = 0 := by omega
      simp only [hodd, ↓reduceIte]; omega
    show shortcutIter i (shortcut (3 ^ a * 2 ^ (i + 1 + j) - 1)) = _
    rw [hstep, ih (a + 1) j, show a + 1 + i = a + (i + 1) by omega]

/-- Along the rising stretch from `2^(k+1) - 1`: `T^i (2^(k+1) - 1) = 3^i 2^(k+1-i) - 1`. -/
private theorem mersenne_iter {k i : ℕ} (hi : i ≤ k + 1) :
    shortcutIter i (2 ^ (k + 1) - 1) = 3 ^ i * 2 ^ (k + 1 - i) - 1 := by
  have h := shortcutIter_mersenne_chain i 0 (k + 1 - i)
  rw [show i + (k + 1 - i) = k + 1 by omega] at h
  simpa using h

private theorem treeFn_mersenne (k : ℕ) :
    treeFn (3 ^ k * 2 - 1) (2 ^ (k + 1) - 1) =
      (1 / ((3 ^ k * 2 - 1 : ℕ) : ℝ)) * (3 / 2 : ℝ) ^ k := by
  have hk : shortcutIter k (2 ^ (k + 1) - 1) = 3 ^ k * 2 - 1 := by
    rw [mersenne_iter (by omega), show k + 1 - k = 1 by omega, pow_one]
  have h : ∃ t, shortcutIter t (2 ^ (k + 1) - 1) = 3 ^ k * 2 - 1 := ⟨k, hk⟩
  have hfind : Nat.find h = k := by
    rw [Nat.find_eq_iff]
    refine ⟨hk, fun i hi heq => ?_⟩
    rw [mersenne_iter (by omega)] at heq
    obtain ⟨d, rfl⟩ : ∃ d, k = i + (d + 1) := ⟨k - i - 1, by omega⟩
    have h2 : i + (d + 1) + 1 - i = (d + 1) + 1 := by omega
    rw [h2] at heq
    have hlt : 2 ^ (d + 1) < 3 ^ (d + 1) := Nat.pow_lt_pow_left (by norm_num) (by omega)
    have hpos3 : 0 < 3 ^ i := by positivity
    have e1 : 3 ^ i * 2 ^ (d + 1 + 1) = 2 * (3 ^ i * 2 ^ (d + 1)) := by rw [pow_succ]; ring
    have e2 : 3 ^ (i + (d + 1)) * 2 = 2 * (3 ^ i * 3 ^ (d + 1)) := by rw [pow_add]; ring
    have hmul : 3 ^ i * 2 ^ (d + 1) < 3 ^ i * 3 ^ (d + 1) :=
      Nat.mul_lt_mul_of_pos_left hlt hpos3
    have hp1 : 0 < 3 ^ i * 2 ^ (d + 1) := by positivity
    rw [e1, e2] at heq
    omega
  have hprod : ∏ i ∈ Finset.range k, mult (shortcutIter i (2 ^ (k + 1) - 1)) =
      (3 / 2 : ℝ) ^ k := by
    rw [Finset.prod_congr rfl (g := fun _ => (3 / 2 : ℝ))]
    · rw [Finset.prod_const, Finset.card_range]
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [mersenne_iter (by omega)]
      obtain ⟨d, hd⟩ : ∃ d, k + 1 - i = d + 1 := ⟨k - i, by omega⟩
      have hpos : 0 < 3 ^ i * 2 ^ d := by positivity
      have e1 : 3 ^ i * 2 ^ (k + 1 - i) = 2 * (3 ^ i * 2 ^ d) := by rw [hd, pow_succ]; ring
      have hodd : ¬ (3 ^ i * 2 ^ (k + 1 - i) - 1) % 2 = 0 := by rw [e1]; omega
      unfold mult; rw [ite_eq_right hodd]
  unfold treeFn
  rw [dite_eq_left h, hfind, hprod]

/-- **Pillar 1.4 — no uniform spectral gap for the divergence operator.** -/
theorem div_operator_no_uniform_spectral_gap :
    ∀ ε > 0, ∃ f : ℕ → ℝ, Summable (fun n => (f n) ^ 2) ∧ (∑' n, (f n) ^ 2) > 0 ∧
      (∑' n, (divOp f n) ^ 2) ≤ ε * (∑' n, (f n) ^ 2) := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show (4 / 9 : ℝ) < 1 by norm_num)
  obtain ⟨z, hzdef⟩ : ∃ z : ℕ, z = 3 ^ k * 2 - 1 := ⟨_, rfl⟩
  have hzpos : 0 < z := by
    have : 0 < 3 ^ k := by positivity
    omega
  have hzR : (0 : ℝ) < z := by exact_mod_cast hzpos
  have hsq : Summable (fun n => (treeFn z n) ^ 2) :=
    sq_summable_of_le_inv (treeFn z) (treeFn_nonneg z) (treeFn_le hzpos)
  have hfm : treeFn z (2 ^ (k + 1) - 1) = (1 / (z : ℝ)) * (3 / 2 : ℝ) ^ k := by
    rw [hzdef]; exact treeFn_mersenne k
  have hlow : (treeFn z (2 ^ (k + 1) - 1)) ^ 2 ≤ ∑' n, (treeFn z n) ^ 2 :=
    hsq.le_tsum (2 ^ (k + 1) - 1) (fun j _ => sq_nonneg _)
  have hBsum : ∑' n, (divOp (treeFn z) n) ^ 2 = (divOp (treeFn z) z) ^ 2 :=
    tsum_eq_single z (fun y hy => by rw [divOp_treeFn_off hy]; simp)
  obtain ⟨hB0, hB1⟩ := divOp_treeFn_self hzpos
  have hBsq : (divOp (treeFn z) z) ^ 2 ≤ (1 / (z : ℝ)) ^ 2 := pow_le_pow_left₀ hB0 hB1 2
  have hpowid : (4 / 9 : ℝ) ^ k * ((3 / 2 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
  have hfm_sq : (1 / (z : ℝ)) ^ 2 = (4 / 9 : ℝ) ^ k * (treeFn z (2 ^ (k + 1) - 1)) ^ 2 := by
    rw [hfm, mul_pow]
    calc (1 / (z : ℝ)) ^ 2 = (1 / (z : ℝ)) ^ 2 * ((4 / 9 : ℝ) ^ k * ((3 / 2 : ℝ) ^ k) ^ 2) := by
          rw [hpowid, mul_one]
      _ = (4 / 9 : ℝ) ^ k * ((1 / (z : ℝ)) ^ 2 * ((3 / 2 : ℝ) ^ k) ^ 2) := by ring
  have hfm_pos : 0 < (treeFn z (2 ^ (k + 1) - 1)) ^ 2 := by
    rw [hfm]; positivity
  refine ⟨treeFn z, hsq, lt_of_lt_of_le hfm_pos hlow, ?_⟩
  rw [hBsum]
  calc (divOp (treeFn z) z) ^ 2 ≤ (1 / (z : ℝ)) ^ 2 := hBsq
    _ = (4 / 9 : ℝ) ^ k * (treeFn z (2 ^ (k + 1) - 1)) ^ 2 := hfm_sq
    _ ≤ ε * (treeFn z (2 ^ (k + 1) - 1)) ^ 2 :=
        mul_le_mul_of_nonneg_right hk.le (sq_nonneg _)
    _ ≤ ε * ∑' n, (treeFn z n) ^ 2 := mul_le_mul_of_nonneg_left hlow hε.le

end Pillar1

/-! ## Section 2: Pillar 2 -/

section Pillar2

/-- Grounded Dirichlet energy `E_V(f) = ∑_{n > 1} n (f(n) - f(V n))²` along a map `V`. -/
noncomputable def dirichletEnergy (V : ℕ → ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑' n : ℕ, if n > 1 then (n : ℝ) * (f n - f (V n)) ^ 2 else 0

private theorem energy_term_nonneg (V : ℕ → ℕ) (f : ℕ → ℝ) (m : ℕ) :
    0 ≤ (if m > 1 then (m : ℝ) * (f m - f (V m)) ^ 2 else 0) := by
  split_ifs
  · positivity
  · exact le_refl 0

private theorem dirichletEnergy_nonneg (V : ℕ → ℕ) (f : ℕ → ℝ) : 0 ≤ dirichletEnergy V f :=
  tsum_nonneg (energy_term_nonneg V f)

/-- Weighted Cauchy–Schwarz along an injective path of vertices `> 1`. -/
private theorem energy_path_bound (V : ℕ → ℕ) (f : ℕ → ℝ)
    (hsum : Summable (fun m : ℕ => if m > 1 then (m : ℝ) * (f m - f (V m)) ^ 2 else 0))
    (w : ℕ → ℕ) (L : ℕ) (hw1 : ∀ i < L, 1 < w i)
    (hinj : ∀ a < L, ∀ b < L, w a = w b → a = b) :
    (∑ i ∈ Finset.range L, (f (w i) - f (V (w i)))) ^ 2 ≤
      (∑ i ∈ Finset.range L, (1 : ℝ) / (w i : ℝ)) * dirichletEnergy V f := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range L)
    (r := fun i => f (w i) - f (V (w i))) (f := fun i => (1 : ℝ) / (w i : ℝ))
    (g := fun i => (w i : ℝ) * (f (w i) - f (V (w i))) ^ 2)
    (fun i _ => by positivity) (fun i _ => by positivity)
    (fun i hi => by
      have hpos : (0 : ℝ) < w i := by
        have := hw1 i (Finset.mem_range.mp hi)
        exact_mod_cast (by omega : 0 < w i)
      have hid : (1 : ℝ) / (w i) * ((w i : ℝ) * (f (w i) - f (V (w i))) ^ 2) =
          (f (w i) - f (V (w i))) ^ 2 := by field_simp
      rw [hid])
  have hE : ∑ i ∈ Finset.range L, (w i : ℝ) * (f (w i) - f (V (w i))) ^ 2 ≤
      dirichletEnergy V f := by
    have himg : ∑ i ∈ Finset.range L, (w i : ℝ) * (f (w i) - f (V (w i))) ^ 2 =
        ∑ m ∈ (Finset.range L).image w,
          (if m > 1 then (m : ℝ) * (f m - f (V m)) ^ 2 else 0) := by
      rw [Finset.sum_image (fun a ha b hb h =>
        hinj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) h)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ite_eq_left (hw1 i (Finset.mem_range.mp hi))]
    rw [himg]
    exact hsum.sum_le_tsum _ (fun m _ => energy_term_nonneg V f m)
  have hnn : 0 ≤ ∑ i ∈ Finset.range L, (1 : ℝ) / (w i : ℝ) :=
    Finset.sum_nonneg (fun i _ => by positivity)
  exact hcs.trans (mul_le_mul_of_nonneg_left hE hnn)

/-! ### 2.1 Shell counting along finite simple shortcut paths -/

/-- Parity-window count: `#{x < 2^b : 2^b < 4 · 3^{oddCount_b(x)}} ≤ 2 ((1 + √3) / √2)^b`. -/
private theorem parity_window_card_le (b : ℕ) :
    (((Finset.range (2 ^ b)).filter
        (fun x => 2 ^ b < 4 * 3 ^ shortcutOddCount b x)).card : ℝ) ≤
      2 * ((1 + Real.sqrt 3) / Real.sqrt 2) ^ b := by
  set W := (Finset.range (2 ^ b)).filter (fun x => 2 ^ b < 4 * 3 ^ shortcutOddCount b x)
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := W) (t := Finset.range (b + 1)) (f := shortcutOddCount b)
    (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (shortcutOddCount_le b x)))
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_nn : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hterm : ∀ j ∈ Finset.range (b + 1),
      ((W.filter (fun x => shortcutOddCount b x = j)).card : ℝ) ≤
        (Nat.choose b j : ℝ) * (2 * (Real.sqrt 3) ^ j / (Real.sqrt 2) ^ b) := by
    intro j hj
    have hj_le : j ≤ b := by simp only [Finset.mem_range] at hj; omega
    by_cases hcond : 2 ^ b < 4 * 3 ^ j
    · have hsub_f : W.filter (fun x => shortcutOddCount b x = j) ⊆
          (Finset.range (2 ^ b)).filter (fun x => shortcutOddCount b x = j) := by
        intro x hx
        simp only [W, Finset.mem_filter] at hx ⊢
        exact ⟨hx.1.1, hx.2⟩
      have hcard_le : (W.filter (fun x => shortcutOddCount b x = j)).card ≤ Nat.choose b j := by
        rw [← card_range_shortcutOddCount_eq b j hj_le]
        exact Finset.card_le_card hsub_f
      have hratio : (1 : ℝ) ≤ 2 * (Real.sqrt 3) ^ j / (Real.sqrt 2) ^ b := by
        rw [le_div_iff₀ (by positivity), one_mul]
        have hcondR : (2 : ℝ) ^ b ≤ 4 * (3 : ℝ) ^ j := by exact_mod_cast hcond.le
        have hsqL : ((Real.sqrt 2) ^ b) ^ 2 = (2 : ℝ) ^ b := by
          rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
        have hsqR : (2 * (Real.sqrt 3) ^ j) ^ 2 = 4 * (3 : ℝ) ^ j := by
          rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [show (0 : ℝ) ≤ (Real.sqrt 2) ^ b by positivity,
                   show (0 : ℝ) ≤ 2 * (Real.sqrt 3) ^ j by positivity]
      have hcardR : ((W.filter (fun x => shortcutOddCount b x = j)).card : ℝ) ≤
          (Nat.choose b j : ℝ) := by exact_mod_cast hcard_le
      nlinarith [show (0 : ℝ) ≤ (Nat.choose b j : ℝ) by positivity]
    · have hemp : W.filter (fun x => shortcutOddCount b x = j) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx hxj
        simp only [W, Finset.mem_filter] at hx
        rw [hxj] at hx
        exact hcond hx.2
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
  have hbin : ∑ j ∈ Finset.range (b + 1), (Nat.choose b j : ℝ) * (Real.sqrt 3) ^ j =
      (1 + Real.sqrt 3) ^ b := by
    have h := add_pow (Real.sqrt 3) (1 : ℝ) b
    rw [add_comm] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, mul_comm]
  calc (W.card : ℝ)
      = ∑ j ∈ Finset.range (b + 1),
          ((W.filter (fun x => shortcutOddCount b x = j)).card : ℝ) := by
          exact_mod_cast hpart
    _ ≤ ∑ j ∈ Finset.range (b + 1),
          (Nat.choose b j : ℝ) * (2 * (Real.sqrt 3) ^ j / (Real.sqrt 2) ^ b) :=
        Finset.sum_le_sum hterm
    _ = (2 / (Real.sqrt 2) ^ b) *
          ∑ j ∈ Finset.range (b + 1), (Nat.choose b j : ℝ) * (Real.sqrt 3) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = (2 / (Real.sqrt 2) ^ b) * (1 + Real.sqrt 3) ^ b := by rw [hbin]
    _ = 2 * ((1 + Real.sqrt 3) / Real.sqrt 2) ^ b := by rw [div_pow]; ring

/-- Shell cardinality along a finite simple shortcut path: at most
`(i + 1) + 2 ((1 + √3) / √2)^(i + 1)` path vertices lie in `[2^i, 2^(i+1))`. -/
private theorem simple_path_shell_card (x₀ r : ℕ)
    (hinj : ∀ a < r, ∀ b < r, shortcutIter a x₀ = shortcutIter b x₀ → a = b) (i : ℕ) :
    ((((Finset.range r).filter (fun k => shortcutIter k x₀ < 2 ^ (i + 1))) \
        ((Finset.range r).filter (fun k => shortcutIter k x₀ < 2 ^ i))).card : ℝ) ≤
      ((i : ℝ) + 1) + 2 * ((1 + Real.sqrt 3) / Real.sqrt 2) ^ (i + 1) := by
  set Ob := (Finset.range r).filter (fun k => shortcutIter k x₀ < 2 ^ (i + 1)) with hOb
  set Oi := (Finset.range r).filter (fun k => shortcutIter k x₀ < 2 ^ i) with hOi
  have hmemb : ∀ k, k ∈ Ob ↔ k < r ∧ shortcutIter k x₀ < 2 ^ (i + 1) := by
    intro k; simp only [hOb, Finset.mem_filter, Finset.mem_range]
  have hmemi : ∀ k, k ∈ Oi ↔ k < r ∧ shortcutIter k x₀ < 2 ^ i := by
    intro k; simp only [hOi, Finset.mem_filter, Finset.mem_range]
  have hsub : Oi ⊆ Ob := by
    intro k hk
    rw [hmemi] at hk
    rw [hmemb]
    exact ⟨hk.1, lt_of_lt_of_le hk.2 (Nat.pow_le_pow_right (by decide) (by omega))⟩
  set U := Ob.filter (fun k => k + (i + 1) ∈ Oi) with hU
  set V₁ := Ob.filter (fun k => k + (i + 1) ∉ Oi ∧ r ≤ k + (i + 1)) with hV₁
  set V₂ := Ob.filter (fun k => k + (i + 1) ∉ Oi ∧ k + (i + 1) < r) with hV₂
  have hU_le : U.card ≤ Oi.card := by
    refine Finset.card_le_card_of_injOn (fun k => k + (i + 1)) ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, hU, Finset.mem_filter] at hk
      exact hk.2
    · intro k₁ _ k₂ _ heq; dsimp only at heq; omega
  have hV₁_le : V₁.card ≤ i + 1 := by
    have hsubIco : V₁ ⊆ Finset.Ico (r - (i + 1)) r := by
      intro k hk
      simp only [hV₁, Finset.mem_filter] at hk
      have hkr := ((hmemb k).mp hk.1).1
      rw [Finset.mem_Ico]; omega
    have hcard := Finset.card_le_card hsubIco
    rw [Nat.card_Ico] at hcard
    omega
  have hcover : Ob.card ≤ U.card + V₁.card + V₂.card := by
    have hunion : Ob ⊆ U ∪ V₁ ∪ V₂ := by
      intro k hk
      simp only [hU, hV₁, hV₂, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : k + (i + 1) ∈ Oi
      · left; left; exact ⟨hk, h1⟩
      · by_cases h2 : r ≤ k + (i + 1)
        · left; right; exact ⟨hk, h1, h2⟩
        · right; exact ⟨hk, h1, by omega⟩
    have h1 := Finset.card_le_card hunion
    have h2 := Finset.card_union_le (U ∪ V₁) V₂
    have h3 := Finset.card_union_le U V₁
    omega
  have hsdiff : (Ob \ Oi).card ≤ V₁.card + V₂.card := by
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  have hV₂_le_W : V₂.card ≤ ((Finset.range (2 ^ (i + 1))).filter
      (fun x => 2 ^ (i + 1) < 4 * 3 ^ shortcutOddCount (i + 1) x)).card := by
    refine Finset.card_le_card_of_injOn (fun k => shortcutIter k x₀) ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, hV₂, Finset.mem_filter, Finset.mem_range] at hk ⊢
      obtain ⟨hkO, hnot, hlt⟩ := hk
      have hlt_b : shortcutIter k x₀ < 2 ^ (i + 1) := ((hmemb k).mp hkO).2
      have hge : 2 ^ i ≤ shortcutIter (k + (i + 1)) x₀ := by
        by_contra hcon
        exact hnot ((hmemi (k + (i + 1))).mpr ⟨hlt, by omega⟩)
      rw [shortcutIter_add] at hge
      have hlt_3 := shortcutIter_lt_two_mul_three_pow hlt_b
      have h2pow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ']
      exact ⟨hlt_b, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe, hV₂, Finset.mem_filter] at hk₁ hk₂
      exact hinj k₁ ((hmemb k₁).mp hk₁.1).1 k₂ ((hmemb k₂).mp hk₂.1).1 heq
  have hW := parity_window_card_le (i + 1)
  have hA : ((Ob \ Oi).card : ℝ) ≤ (V₁.card : ℝ) + (V₂.card : ℝ) := by exact_mod_cast hsdiff
  have hB : (V₁.card : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast hV₁_le
  have hC : (V₂.card : ℝ) ≤ (((Finset.range (2 ^ (i + 1))).filter
      (fun x => 2 ^ (i + 1) < 4 * 3 ^ shortcutOddCount (i + 1) x)).card : ℝ) := by
    exact_mod_cast hV₂_le_W
  linarith

private theorem sum_succ_div_two_pow_le (N : ℕ) :
    ∑ i ∈ Finset.range N, ((i : ℝ) + 1) / 2 ^ i ≤ 4 := by
  have h : ∀ N : ℕ, ∑ i ∈ Finset.range N, ((i : ℝ) + 1) / 2 ^ i =
      4 - (2 * (N : ℝ) + 4) / 2 ^ N := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      field_simp
      ring
  rw [h]
  have hnn : 0 ≤ (2 * (N : ℝ) + 4) / 2 ^ N := by positivity
  linarith

/-- **Finite-path shell-counting reciprocal bound.** Along ANY finite simple shortcut path
`y_0, …, y_{r-1}` (pairwise distinct `y_k = T^k x₀`), `∑_k 1 / y_k ≤ 4 + 4 ρ / (1 - ρ)`. -/
theorem simple_shortcut_path_reciprocal_sum_le (x₀ r : ℕ) (hx₀ : 0 < x₀)
    (hinj : ∀ a < r, ∀ b < r, shortcutIter a x₀ = shortcutIter b x₀ → a = b) :
    ∑ k ∈ Finset.range r, (1 : ℝ) / (shortcutIter k x₀ : ℝ) ≤
      4 + 4 * shortcutRho / (1 - shortcutRho) := by
  have hrho := shortcutRho_bounds
  obtain ⟨O, hOdef⟩ : ∃ O : ℕ → Finset ℕ,
      O = fun b => (Finset.range r).filter (fun k => shortcutIter k x₀ < 2 ^ b) := ⟨_, rfl⟩
  have hO : ∀ b k, k ∈ O b ↔ k < r ∧ shortcutIter k x₀ < 2 ^ b := by
    intro b k; simp only [hOdef, Finset.mem_filter, Finset.mem_range]
  have hshell_card : ∀ i : ℕ, ((O (i + 1) \ O i).card : ℝ) ≤
      ((i : ℝ) + 1) + 2 * ((1 + Real.sqrt 3) / Real.sqrt 2) ^ (i + 1) := by
    intro i
    have h := simple_path_shell_card x₀ r hinj i
    simpa only [hOdef] using h
  have hshell_sum : ∀ i : ℕ, ∑ k ∈ O (i + 1) \ O i, (1 : ℝ) / (shortcutIter k x₀ : ℝ) ≤
      ((i : ℝ) + 1) / 2 ^ i + 4 * shortcutRho ^ (i + 1) := by
    intro i
    have hterm : ∀ k ∈ O (i + 1) \ O i,
        (1 : ℝ) / (shortcutIter k x₀ : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ i := by
      intro k hk
      rw [Finset.mem_sdiff] at hk
      have hkr := ((hO (i + 1) k).mp hk.1).1
      have hge : 2 ^ i ≤ shortcutIter k x₀ := by
        by_contra hcon
        exact hk.2 ((hO i k).mpr ⟨hkr, by omega⟩)
      have hgeR : (2 : ℝ) ^ i ≤ (shortcutIter k x₀ : ℝ) := by exact_mod_cast hge
      exact one_div_le_one_div_of_le (by positivity) hgeR
    have hsum1 : ∑ k ∈ O (i + 1) \ O i, (1 : ℝ) / (shortcutIter k x₀ : ℝ) ≤
        ((O (i + 1) \ O i).card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ i) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
    have hrho_pow : ((1 + Real.sqrt 3) / Real.sqrt 2) ^ (i + 1) / (2 : ℝ) ^ (i + 1) =
        shortcutRho ^ (i + 1) := by
      unfold shortcutRho
      rw [← div_pow]
      congr 1; ring
    calc ∑ k ∈ O (i + 1) \ O i, (1 : ℝ) / (shortcutIter k x₀ : ℝ)
        ≤ ((O (i + 1) \ O i).card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ i) := hsum1
      _ ≤ (((i : ℝ) + 1) + 2 * ((1 + Real.sqrt 3) / Real.sqrt 2) ^ (i + 1)) *
            ((1 : ℝ) / (2 : ℝ) ^ i) :=
          mul_le_mul_of_nonneg_right (hshell_card i) (by positivity)
      _ = ((i : ℝ) + 1) / 2 ^ i +
            4 * (((1 + Real.sqrt 3) / Real.sqrt 2) ^ (i + 1) / (2 : ℝ) ^ (i + 1)) := by
          rw [pow_succ (2 : ℝ) i]; field_simp; ring
      _ = ((i : ℝ) + 1) / 2 ^ i + 4 * shortcutRho ^ (i + 1) := by rw [hrho_pow]
  -- cover the path by dyadic shells
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ,
      N = (Finset.range r).sup (fun k => shortcutIter k x₀) + 1 := ⟨_, rfl⟩
  have hcover : Finset.range r ⊆ (Finset.range N).biUnion (fun i => O (i + 1) \ O i) := by
    intro k hk
    have hkr : k < r := Finset.mem_range.mp hk
    have hpos : 0 < shortcutIter k x₀ := shortcutIter_pos hx₀ k
    have hle : shortcutIter k x₀ ≤ (Finset.range r).sup (fun k => shortcutIter k x₀) :=
      Finset.le_sup (f := fun k => shortcutIter k x₀) hk
    have hlog := Nat.log_le_self 2 (shortcutIter k x₀)
    have hlo : 2 ^ Nat.log 2 (shortcutIter k x₀) ≤ shortcutIter k x₀ :=
      Nat.pow_log_le_self 2 (by omega)
    have hhi : shortcutIter k x₀ < 2 ^ (Nat.log 2 (shortcutIter k x₀) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) _
    rw [Finset.mem_biUnion]
    refine ⟨Nat.log 2 (shortcutIter k x₀), Finset.mem_range.mpr (by omega),
      Finset.mem_sdiff.mpr ⟨(hO _ k).mpr ⟨hkr, hhi⟩, ?_⟩⟩
    intro hmem
    have := ((hO _ k).mp hmem).2
    omega
  have h1 : ∑ k ∈ Finset.range r, (1 : ℝ) / (shortcutIter k x₀ : ℝ) ≤
      ∑ k ∈ (Finset.range N).biUnion (fun i => O (i + 1) \ O i),
        (1 : ℝ) / (shortcutIter k x₀ : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
  have h2 : ∑ k ∈ (Finset.range N).biUnion (fun i => O (i + 1) \ O i),
        (1 : ℝ) / (shortcutIter k x₀ : ℝ) ≤
      ∑ i ∈ Finset.range N, ∑ k ∈ O (i + 1) \ O i, (1 : ℝ) / (shortcutIter k x₀ : ℝ) := by
    have hbi : ∀ s : Finset ℕ,
        ∑ k ∈ s.biUnion (fun i => O (i + 1) \ O i), (1 : ℝ) / (shortcutIter k x₀ : ℝ) ≤
          ∑ i ∈ s, ∑ k ∈ O (i + 1) \ O i, (1 : ℝ) / (shortcutIter k x₀ : ℝ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu := Finset.sum_union_inter (s₁ := O (a + 1) \ O a)
          (s₂ := s.biUnion (fun i => O (i + 1) \ O i))
          (f := fun k => (1 : ℝ) / (shortcutIter k x₀ : ℝ))
        have hinter : 0 ≤ ∑ k ∈ (O (a + 1) \ O a) ∩ s.biUnion (fun i => O (i + 1) \ O i),
            (1 : ℝ) / (shortcutIter k x₀ : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
        linarith
    exact hbi (Finset.range N)
  have h3 : ∑ i ∈ Finset.range N, ∑ k ∈ O (i + 1) \ O i, (1 : ℝ) / (shortcutIter k x₀ : ℝ) ≤
      ∑ i ∈ Finset.range N, (((i : ℝ) + 1) / 2 ^ i + 4 * shortcutRho ^ (i + 1)) :=
    Finset.sum_le_sum fun i _ => hshell_sum i
  have h4 : ∑ i ∈ Finset.range N, (((i : ℝ) + 1) / 2 ^ i + 4 * shortcutRho ^ (i + 1)) ≤
      4 + 4 * shortcutRho / (1 - shortcutRho) := by
    rw [Finset.sum_add_distrib]
    have hA := sum_succ_div_two_pow_le N
    have hB : ∑ i ∈ Finset.range N, 4 * shortcutRho ^ (i + 1) ≤
        4 * shortcutRho / (1 - shortcutRho) := by
      have hg := geom_sum_le_inv_one_sub hrho.1.le hrho.2.2 N
      have hfac : ∑ i ∈ Finset.range N, 4 * shortcutRho ^ (i + 1) =
          4 * shortcutRho * ∑ i ∈ Finset.range N, shortcutRho ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
      rw [hfac]
      calc 4 * shortcutRho * ∑ i ∈ Finset.range N, shortcutRho ^ i
          ≤ 4 * shortcutRho * (1 / (1 - shortcutRho)) :=
            mul_le_mul_of_nonneg_left hg (by linarith [hrho.1])
        _ = 4 * shortcutRho / (1 - shortcutRho) := by ring
    linarith
  exact h1.trans (h2.trans (h3.trans h4))

/-- The explicit shell-counting constant is below `134`. -/
theorem shell_constant_lt_134 : 4 + 4 * shortcutRho / (1 - shortcutRho) < 134 := by
  obtain ⟨h0, h97, h1⟩ := shortcutRho_bounds
  have hlt : 4 * shortcutRho / (1 - shortcutRho) < 130 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  linarith

/-! ### 2.1–2.2 The electrical Poincaré inequality -/

private theorem iter_reach_shortcut {m k : ℕ} (hm : 1 < m) (hk : Collatz.iter k m = 1) :
    ∃ k' : ℕ, k' < k ∧ Collatz.iter k' (shortcut m) = 1 := by
  by_cases hpar : m % 2 = 0
  · cases k with
    | zero =>
      have h1 : m = 1 := hk
      omega
    | succ k =>
      have hstep : Collatz.step m = shortcut m := by
        unfold Collatz.step shortcut; simp only [hpar, ↓reduceIte]
      exact ⟨k, by omega, by rw [← hstep]; exact hk⟩
  · have h3 : Collatz.step m = 3 * m + 1 := by
      unfold Collatz.step; simp only [hpar, ↓reduceIte]
    cases k with
    | zero =>
      have h1 : m = 1 := hk
      omega
    | succ k =>
      cases k with
      | zero =>
        have h1 : Collatz.step m = 1 := hk
        omega
      | succ k =>
        have hstep : Collatz.step (Collatz.step m) = shortcut m := by
          rw [h3]; unfold Collatz.step shortcut
          have hev : (3 * m + 1) % 2 = 0 := by omega
          simp only [hev, hpar, ↓reduceIte]
        exact ⟨k, by omega, by rw [← hstep]; exact hk⟩

private theorem reaches_one_shortcut : ∀ k n : ℕ, 0 < n → Collatz.iter k n = 1 →
    ∃ r, shortcutIter r n = 1 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro n hn hk
    by_cases h1 : n = 1
    · exact ⟨0, h1⟩
    · obtain ⟨k', hk', hreach⟩ := iter_reach_shortcut (by omega : 1 < n) hk
      obtain ⟨r, hr⟩ := ih k' hk' (shortcut n) (shortcut_pos hn) hreach
      exact ⟨r + 1, hr⟩

/-- **Pillar 2.1 — electrical Poincaré inequality with the absolute constant `134`.** -/
theorem electrical_poincare_forward_134 :
    Collatz.Conjecture → ∀ f : ℕ → ℝ, f 1 = 0 →
      Summable (fun n : ℕ => if n > 1 then (n : ℝ) * (f n - f (T n)) ^ 2 else 0) →
      ∀ n ≥ 1, (f n) ^ 2 ≤ 134 * dirichletEnergy T f := by
  intro hconj f hf1 hsum n hn
  rw [T_eq_shortcut] at hsum ⊢
  obtain ⟨k, hk⟩ := hconj n hn
  have hreach := reaches_one_shortcut k n hn hk
  obtain ⟨r, hrdef⟩ : ∃ r, r = Nat.find hreach := ⟨_, rfl⟩
  have hr1 : shortcutIter r n = 1 := by rw [hrdef]; exact Nat.find_spec hreach
  have hmin : ∀ i < r, shortcutIter i n ≠ 1 := by
    intro i hi; rw [hrdef] at hi; exact Nat.find_min hreach hi
  have hgt : ∀ i < r, 1 < shortcutIter i n := by
    intro i hi
    have h1 := shortcutIter_pos hn i
    have h2 := hmin i hi
    omega
  have hinj : ∀ a < r, ∀ b < r, shortcutIter a n = shortcutIter b n → a = b := by
    have key : ∀ a b : ℕ, a < b → b < r → shortcutIter a n ≠ shortcutIter b n := by
      intro a b hab hb heq
      have h1 : shortcutIter (a + (r - b)) n = 1 := by
        rw [shortcutIter_add, heq, ← shortcutIter_add, show b + (r - b) = r by omega, hr1]
      exact hmin (a + (r - b)) (by omega) h1
    intro a ha b hb heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hab | hab
    · exact key a b hab hb heq
    · exact key b a hab ha heq.symm
  have hpath := energy_path_bound shortcut f hsum (fun i => shortcutIter i n) r hgt hinj
  have htel : ∑ i ∈ Finset.range r,
      (f (shortcutIter i n) - f (shortcut (shortcutIter i n))) = f n := by
    have hsucc : ∀ i : ℕ, f (shortcut (shortcutIter i n)) = f (shortcutIter (i + 1) n) :=
      fun i => by rw [shortcutIter_succ_right]
    simp only [hsucc]
    rw [Finset.sum_range_sub' (fun i => f (shortcutIter i n)), hr1, hf1, sub_zero]
    rfl
  rw [htel] at hpath
  have hrec := simple_shortcut_path_reciprocal_sum_le n r hn hinj
  have hE := dirichletEnergy_nonneg shortcut f
  calc (f n) ^ 2 ≤ (∑ i ∈ Finset.range r, (1 : ℝ) / (shortcutIter i n : ℝ)) *
        dirichletEnergy shortcut f := hpath
    _ ≤ 134 * dirichletEnergy shortcut f :=
        mul_le_mul_of_nonneg_right (hrec.trans shell_constant_lt_134.le) hE

private theorem reach_T_iff {m : ℕ} (hm : 1 < m) :
    (∃ k, Collatz.iter k (T m) = 1) ↔ (∃ k, Collatz.iter k m = 1) := by
  rw [T_eq_shortcut]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨t, -, -, hts⟩ := shortcut_eq_collatz_iter m
    exact ⟨t + k, by rw [iter_add, ← hts]; exact hk⟩
  · rintro ⟨k, hk⟩
    obtain ⟨k', -, hk'⟩ := iter_reach_shortcut hm hk
    exact ⟨k', hk'⟩

/-- **Pillar 2.2 — exact electrical-network Poincaré equivalence.** -/
theorem electrical_poincare_iff_conjecture :
    Collatz.Conjecture ↔ ∃ C : ℝ, ∀ f : ℕ → ℝ, f 1 = 0 →
      BddAbove (Set.range (fun n => |f n|)) →
      Summable (fun n : ℕ => if n > 1 then (n : ℝ) * (f n - f (T n)) ^ 2 else 0) →
      ∀ n ≥ 1, (f n) ^ 2 ≤ C * dirichletEnergy T f := by
  constructor
  · intro hconj
    exact ⟨134, fun f hf1 _ hsum n hn => electrical_poincare_forward_134 hconj f hf1 hsum n hn⟩
  · rintro ⟨C, hC⟩ n₀ hn₀
    by_contra hnot
    obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ,
        f = fun m => if (∃ k, Collatz.iter k m = 1) then (0 : ℝ) else 1 := ⟨_, rfl⟩
    have hterm : ∀ m : ℕ, (if m > 1 then (m : ℝ) * (f m - f (T m)) ^ 2 else 0) = 0 := by
      intro m
      by_cases hm : m > 1
      · have hiff := reach_T_iff hm
        have hfm : f m = f (T m) := by simp only [hf, hiff]
        rw [ite_eq_left hm, hfm]; ring
      · rw [ite_eq_right hm]
    have hsum : Summable (fun m : ℕ => if m > 1 then (m : ℝ) * (f m - f (T m)) ^ 2 else 0) := by
      simp only [hterm]; exact summable_zero
    have hE : dirichletEnergy T f = 0 := by
      unfold dirichletEnergy; simp only [hterm]; exact tsum_zero
    have hf1 : f 1 = 0 := by
      rw [hf]; exact ite_eq_left ⟨0, rfl⟩
    have hbdd : BddAbove (Set.range (fun n => |f n|)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨m, rfl⟩
      simp only [hf]
      split_ifs <;> simp
    have h := hC f hf1 hbdd hsum n₀ hn₀
    have hfn : f n₀ = 1 := by
      rw [hf]; exact ite_eq_right hnot
    rw [hfn, hE] at h
    norm_num at h

/-! ### 2.3 The finitely-supported boundary trap -/

/-- **Generic Hardy trap.** For ANY map `V` that halves even numbers and satisfies
`n ≤ 2 V(n)`, every finitely supported `f` has summable energy and satisfies
`f(n)² ≤ E_V(f) / n`, via the doubling ray `n, 2n, 4n, …`. -/
theorem hardy_trap_of_halving (V : ℕ → ℕ) (hV2 : ∀ m, V (2 * m) = m)
    (hVlb : ∀ n, n ≤ 2 * V n) (f : ℕ → ℝ) (hf : (Function.support f).Finite) :
    Summable (fun m : ℕ => if m > 1 then (m : ℝ) * (f m - f (V m)) ^ 2 else 0) ∧
    ∀ n ≥ 1, (f n) ^ 2 ≤ dirichletEnergy V f / n := by
  obtain ⟨M, hM⟩ := hf.bddAbove
  have hzero : ∀ m : ℕ, M < m → f m = 0 := by
    intro m hm
    by_contra hne
    have := hM (Function.mem_support.mpr hne)
    omega
  have hsum : Summable (fun m : ℕ => if m > 1 then (m : ℝ) * (f m - f (V m)) ^ 2 else 0) := by
    refine summable_of_ne_finset_zero (s := Finset.range (2 * M + 1)) (fun m hm => ?_)
    rw [Finset.mem_range] at hm
    have h1 : f m = 0 := hzero m (by omega)
    have h2 : f (V m) = 0 := hzero (V m) (by have := hVlb m; omega)
    rw [h1, h2]; simp
  refine ⟨hsum, fun n hn => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = M + 1 := ⟨_, rfl⟩
  have hw1 : ∀ i < K, 1 < 2 ^ (i + 1) * n := by
    intro i _
    have h2 : 2 ≤ 2 ^ (i + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have hinj : ∀ a < K, ∀ b < K, 2 ^ (a + 1) * n = 2 ^ (b + 1) * n → a = b := by
    intro a _ b _ heq
    have h1 : 2 ^ (a + 1) = 2 ^ (b + 1) := Nat.eq_of_mul_eq_mul_right hn heq
    have h2 := Nat.pow_right_injective (le_refl 2) h1
    omega
  have hpath := energy_path_bound V f hsum (fun i => 2 ^ (i + 1) * n) K hw1 hinj
  have hVw : ∀ i : ℕ, V (2 ^ (i + 1) * n) = 2 ^ i * n := by
    intro i
    rw [show 2 ^ (i + 1) * n = 2 * (2 ^ i * n) by rw [pow_succ]; ring]
    exact hV2 _
  have hfK : f (2 ^ K * n) = 0 := by
    apply hzero
    have h1 : K < 2 ^ K := Nat.lt_two_pow_self
    nlinarith
  have htel : ∑ i ∈ Finset.range K, (f (2 ^ (i + 1) * n) - f (V (2 ^ (i + 1) * n))) = -f n := by
    simp only [hVw]
    rw [Finset.sum_range_sub (fun i => f (2 ^ i * n)), hfK]
    simp
  have hgeo : ∀ L : ℕ, ∑ i ∈ Finset.range L, (1 : ℝ) / ((2 ^ (i + 1) * n : ℕ) : ℝ) =
      (1 - 1 / 2 ^ L) / n := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  have hrec : ∑ i ∈ Finset.range K, (1 : ℝ) / ((2 ^ (i + 1) * n : ℕ) : ℝ) ≤ 1 / n := by
    rw [hgeo K]
    have hpos : (0 : ℝ) < 1 / 2 ^ K := by positivity
    exact div_le_div_of_nonneg_right (by linarith) hnR.le
  rw [htel] at hpath
  have hE := dirichletEnergy_nonneg V f
  calc (f n) ^ 2 = (-f n) ^ 2 := by ring
    _ ≤ (∑ i ∈ Finset.range K, (1 : ℝ) / ((2 ^ (i + 1) * n : ℕ) : ℝ)) * dirichletEnergy V f :=
        hpath
    _ ≤ (1 / n) * dirichletEnergy V f := mul_le_mul_of_nonneg_right hrec hE
    _ = dirichletEnergy V f / n := by ring

/-- **Pillar 2.3 — finitely-supported Hardy trap on all four maps.** For EVERY finitely
supported `f`, on `3n + 1`, `3n - 1`, `5n + 1` AND `3n + 5`, the grounded energy is summable
and `f(n)² ≤ E(f) / n` holds unconditionally. -/
theorem finitely_supported_hardy_trap_unconditional (f : ℕ → ℝ)
    (hf : (Function.support f).Finite) :
    (Summable (fun m : ℕ => if m > 1 then (m : ℝ) * (f m - f (T m)) ^ 2 else 0) ∧
      ∀ n ≥ 1, (f n) ^ 2 ≤ dirichletEnergy T f / n) ∧
    (Summable (fun m : ℕ => if m > 1 then (m : ℝ) * (f m - f (Tminus m)) ^ 2 else 0) ∧
      ∀ n ≥ 1, (f n) ^ 2 ≤ dirichletEnergy Tminus f / n) ∧
    (Summable (fun m : ℕ => if m > 1 then (m : ℝ) * (f m - f (Tquint m)) ^ 2 else 0) ∧
      ∀ n ≥ 1, (f n) ^ 2 ≤ dirichletEnergy Tquint f / n) ∧
    (Summable (fun m : ℕ => if m > 1 then (m : ℝ) * (f m - f (Tplus5 m)) ^ 2 else 0) ∧
      ∀ n ≥ 1, (f n) ^ 2 ≤ dirichletEnergy Tplus5 f / n) := by
  refine ⟨hardy_trap_of_halving T ?_ ?_ f hf, hardy_trap_of_halving Tminus ?_ ?_ f hf,
    hardy_trap_of_halving Tquint ?_ ?_ f hf, hardy_trap_of_halving Tplus5 ?_ ?_ f hf⟩
  · intro m; unfold T; simp
  · intro n; unfold T; split_ifs <;> omega
  · intro m; unfold Tminus; simp
  · intro n; unfold Tminus; split_ifs <;> omega
  · intro m; unfold Tquint; simp
  · intro n; unfold Tquint; split_ifs <;> omega
  · intro m; unfold Tplus5; simp
  · intro n; unfold Tplus5; split_ifs <;> omega

/-- The grounded component indicator: a bounded grounded function with zero energy that is
NOT finitely supported whenever a counterexample exists (the boundary condition at infinity
that finite-support approximation silently imposes). -/
theorem counterexample_indicator_zero_energy (n₀ : ℕ) (hn₀ : 0 < n₀)
    (hnot : ¬ ∃ k, Collatz.iter k n₀ = 1) :
    ∃ f : ℕ → ℝ, f 1 = 0 ∧ f n₀ = 1 ∧ (∀ m, f m = 0 ∨ f m = 1) ∧
      dirichletEnergy T f = 0 ∧ ¬ (Function.support f).Finite := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ,
      f = fun m => if (∃ k, Collatz.iter k m = 1) then (0 : ℝ) else 1 := ⟨_, rfl⟩
  have hterm : ∀ m : ℕ, (if m > 1 then (m : ℝ) * (f m - f (T m)) ^ 2 else 0) = 0 := by
    intro m
    by_cases hm : m > 1
    · have hiff := reach_T_iff hm
      have hfm : f m = f (T m) := by simp only [hf, hiff]
      rw [ite_eq_left hm, hfm]; ring
    · rw [ite_eq_right hm]
  have hE : dirichletEnergy T f = 0 := by
    unfold dirichletEnergy; simp only [hterm]; exact tsum_zero
  have hf1 : f 1 = 0 := by rw [hf]; exact ite_eq_left ⟨0, rfl⟩
  have hfn : f n₀ = 1 := by rw [hf]; exact ite_eq_right hnot
  refine ⟨f, hf1, hfn, ?_, hE, ?_⟩
  · intro m
    rw [hf]
    by_cases h : ∃ k, Collatz.iter k m = 1
    · left; exact ite_eq_left h
    · right; exact ite_eq_right h
  · intro hfin
    have htrap := (hardy_trap_of_halving T (fun m => by unfold T; simp)
      (fun n => by unfold T; split_ifs <;> omega) f hfin).2 n₀ hn₀
    rw [hfn, hE] at htrap
    norm_num at htrap

end Pillar2

/-! ## Section 3: Pillar 3 -/

section Pillar3

open Polynomial

variable (R : Type*) [CommRing R]

/-- Even-index half of the indicator polynomial of `C`. -/
noncomputable def cycE (C : Finset ℕ) : R[X] :=
  ∑ n ∈ C.filter (fun n => n % 2 = 0), X ^ (n / 2)

/-- Odd-index half of the indicator polynomial of `C`. -/
noncomputable def cycO (C : Finset ℕ) : R[X] :=
  ∑ n ∈ C.filter (fun n => n % 2 = 1), X ^ (n / 2)

theorem gen_cycle_divided_poly_eq (a s : ℕ) (C : Finset ℕ) (hC : C.image (genT a s) = C) :
    (cycE R C).comp (X ^ 2) - cycE R C =
      X ^ s * (cycO R C).comp (X ^ a) - X * (cycO R C).comp (X ^ 2) := by
  have hinj : Set.InjOn (genT a s) (C : Set ℕ) :=
    Finset.card_image_iff.mp (by rw [hC])
  have hsum : ∑ n ∈ C, (X : R[X]) ^ (genT a s n) = ∑ n ∈ C, (X : R[X]) ^ n := by
    conv_rhs => rw [← hC]
    rw [Finset.sum_image hinj]
  have hfilt : C.filter (fun n => ¬ n % 2 = 0) = C.filter (fun n => n % 2 = 1) := by
    refine Finset.filter_congr fun n _ => ?_
    omega
  have hL : ∑ n ∈ C, (X : R[X]) ^ (genT a s n) =
      cycE R C + X ^ s * (cycO R C).comp (X ^ a) := by
    rw [← Finset.sum_filter_add_sum_filter_not C (fun n => n % 2 = 0), hfilt]
    congr 1
    · unfold cycE
      refine Finset.sum_congr rfl fun n hn => ?_
      have h0 : n % 2 = 0 := (Finset.mem_filter.mp hn).2
      simp [genT, h0]
    · unfold cycO
      rw [Polynomial.sum_comp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have h1 : n % 2 = 1 := (Finset.mem_filter.mp hn).2
      have hne : ¬ n % 2 = 0 := by omega
      simp only [genT, hne, ↓reduceIte, X_pow_comp]
      rw [← pow_mul, ← pow_add, add_comm]
  have hR : ∑ n ∈ C, (X : R[X]) ^ n =
      (cycE R C).comp (X ^ 2) + X * (cycO R C).comp (X ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not C (fun n => n % 2 = 0), hfilt]
    congr 1
    · unfold cycE
      rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun n hn => ?_
      have h0 : n % 2 = 0 := (Finset.mem_filter.mp hn).2
      rw [X_pow_comp, ← pow_mul]
      congr 1; omega
    · unfold cycO
      rw [Polynomial.sum_comp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have h1 : n % 2 = 1 := (Finset.mem_filter.mp hn).2
      rw [X_pow_comp, ← pow_mul, ← pow_succ']
      congr 1; omega
  rw [hL, hR] at hsum
  linear_combination -hsum

theorem shortcut_cycle_divided_poly_eq (C : Finset ℕ) (_hpos : ∀ n ∈ C, n > 0)
    (hC : C.image T = C) :
    (cycE R C).comp (X ^ 2) - cycE R C =
      X ^ 2 * (cycO R C).comp (X ^ 3) - X * (cycO R C).comp (X ^ 2) := by
  rw [T_eq_genT] at hC
  exact gen_cycle_divided_poly_eq R 3 2 C hC

/-- **Control — `3n - 1`.** Both nontrivial `3n - 1` shortcut cycles, `{5, 7, 10}` and the
`11`-element cycle through `17`, satisfy the shifted identity with right side
`X · O(X³) - X · O(X²)`. -/
theorem control_3n_minus_1_cycle_poly_eq :
    (({5, 7, 10} : Finset ℕ).image (genT 3 1) = {5, 7, 10}) ∧
    (({17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34} : Finset ℕ).image (genT 3 1) =
        {17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34}) ∧
    (cycE R {5, 7, 10}).comp (X ^ 2) - cycE R {5, 7, 10} =
      X ^ 1 * (cycO R {5, 7, 10}).comp (X ^ 3) - X * (cycO R {5, 7, 10}).comp (X ^ 2) ∧
    (cycE R {17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34}).comp (X ^ 2) -
        cycE R {17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34} =
      X ^ 1 * (cycO R {17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34}).comp (X ^ 3) -
        X * (cycO R {17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34}).comp (X ^ 2) := by
  have h5 : (({5, 7, 10} : Finset ℕ).image (genT 3 1) = {5, 7, 10}) := by decide
  have h17 : (({17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34} : Finset ℕ).image (genT 3 1) =
      {17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34}) := by decide
  exact ⟨h5, h17, gen_cycle_divided_poly_eq R 3 1 _ h5, gen_cycle_divided_poly_eq R 3 1 _ h17⟩

/-- The `27`-element `3n + 5` shortcut cycle through `187`. -/
def cycle187 : Finset ℕ :=
  {187, 283, 427, 643, 967, 1453, 2182, 1091, 1639, 2461, 3694, 1847, 2773, 4162, 2081, 3124,
   1562, 781, 1174, 587, 883, 1327, 1993, 2992, 1496, 748, 374}

theorem control_3n_plus_5_cycle187_poly_eq :
    cycle187.card = 27 ∧ (cycle187.image (genT 3 4) = cycle187) ∧
    (cycE R cycle187).comp (X ^ 2) - cycE R cycle187 =
      X ^ 4 * (cycO R cycle187).comp (X ^ 3) - X * (cycO R cycle187).comp (X ^ 2) := by
  have h : cycle187.image (genT 3 4) = cycle187 := by decide
  exact ⟨by decide, h, gen_cycle_divided_poly_eq R 3 4 _ h⟩

/-- `5n + 1` shortcut cycles through `13` and `17`. -/
theorem control_5n_plus_1_cycles_poly_eq :
    (({13, 33, 83, 208, 104, 52, 26} : Finset ℕ).image (genT 5 3) =
        {13, 33, 83, 208, 104, 52, 26}) ∧
    (({17, 43, 108, 54, 27, 68, 34} : Finset ℕ).image (genT 5 3) =
        {17, 43, 108, 54, 27, 68, 34}) ∧
    (cycE R {13, 33, 83, 208, 104, 52, 26}).comp (X ^ 2) - cycE R {13, 33, 83, 208, 104, 52, 26} =
      X ^ 3 * (cycO R {13, 33, 83, 208, 104, 52, 26}).comp (X ^ 5) -
        X * (cycO R {13, 33, 83, 208, 104, 52, 26}).comp (X ^ 2) ∧
    (cycE R {17, 43, 108, 54, 27, 68, 34}).comp (X ^ 2) - cycE R {17, 43, 108, 54, 27, 68, 34} =
      X ^ 3 * (cycO R {17, 43, 108, 54, 27, 68, 34}).comp (X ^ 5) -
        X * (cycO R {17, 43, 108, 54, 27, 68, 34}).comp (X ^ 2) := by
  have h13 : (({13, 33, 83, 208, 104, 52, 26} : Finset ℕ).image (genT 5 3) =
        {13, 33, 83, 208, 104, 52, 26}) := by decide
  have h17 : (({17, 43, 108, 54, 27, 68, 34} : Finset ℕ).image (genT 5 3) =
        {17, 43, 108, 54, 27, 68, 34}) := by decide
  exact ⟨h13, h17, gen_cycle_divided_poly_eq R 5 3 _ h13, gen_cycle_divided_poly_eq R 5 3 _ h17⟩

variable {R}

private theorem coeff_X_mul_ite (p : R[X]) (n : ℕ) :
    (X * p).coeff n = if 1 ≤ n then p.coeff (n - 1) else 0 := by
  have h := coeff_X_pow_mul' p 1 n
  rwa [pow_one] at h

private theorem coeff_G_even (E O : R[X]) (m : ℕ) :
    (E.comp (X ^ 2) + X * O.comp (X ^ 2)).coeff (2 * m) = E.coeff m := by
  rw [← expand_eq_comp_X_pow, ← expand_eq_comp_X_pow, coeff_add, coeff_X_mul_ite,
    coeff_expand (by norm_num), coeff_expand (by norm_num)]
  have h1 : (2 : ℕ) ∣ 2 * m := dvd_mul_right 2 m
  have h2 : ¬ (2 : ℕ) ∣ 2 * m - 1 ∨ ¬ 1 ≤ 2 * m := by omega
  have h3 : 2 * m / 2 = m := by omega
  rcases h2 with h2 | h2 <;> simp [h1, h2, h3]

private theorem coeff_G_odd (E O : R[X]) (m : ℕ) :
    (E.comp (X ^ 2) + X * O.comp (X ^ 2)).coeff (2 * m + 1) = O.coeff m := by
  rw [← expand_eq_comp_X_pow, ← expand_eq_comp_X_pow, coeff_add, coeff_X_mul_ite,
    coeff_expand (by norm_num), coeff_expand (by norm_num)]
  have h1 : ¬ (2 : ℕ) ∣ 2 * m + 1 := by omega
  have h2 : (2 : ℕ) ∣ 2 * m + 1 - 1 := by simp
  simp [h1]

/-- Conserved-current recursion on the coefficients of `G = E(X²) + X·O(X²)`. -/
private theorem coeff_G_recursion (E O : R[X])
    (heq : E.comp (X ^ 2) - E = X ^ 2 * O.comp (X ^ 3) - X * O.comp (X ^ 2)) (k : ℕ) :
    (E.comp (X ^ 2) + X * O.comp (X ^ 2)).coeff k =
      (E.comp (X ^ 2) + X * O.comp (X ^ 2)).coeff (2 * k) +
        (if k % 3 = 2 then (E.comp (X ^ 2) + X * O.comp (X ^ 2)).coeff ((2 * k - 1) / 3) else 0) := by
  have hG : E.comp (X ^ 2) + X * O.comp (X ^ 2) = E + X ^ 2 * O.comp (X ^ 3) := by
    linear_combination heq
  rw [coeff_G_even]
  conv_lhs => rw [hG]
  rw [coeff_add, coeff_X_pow_mul', ← expand_eq_comp_X_pow, coeff_expand (by norm_num)]
  congr 1
  by_cases hk : k % 3 = 2
  · obtain ⟨j, rfl⟩ : ∃ j, k = 3 * j + 2 := ⟨k / 3, by omega⟩
    have h1 : (2 * (3 * j + 2) - 1) / 3 = 2 * j + 1 := by omega
    have h2 : (3 : ℕ) ∣ 3 * j + 2 - 2 := by simp
    rw [h1, coeff_G_odd]
    simp
  · have h2 : ¬ (2 ≤ k ∧ (3 : ℕ) ∣ k - 2) := by omega
    rw [ite_eq_right hk]
    by_cases h2k : 2 ≤ k
    · have : ¬ (3 : ℕ) ∣ k - 2 := fun h => h2 ⟨h2k, h⟩
      simp [h2k, this]
    · simp [h2k]

/-- **All-ring finite-support rigidity.** -/
theorem finite_poly_solution_is_cycle_combination (E O : R[X]) (hE0 : E.coeff 0 = 0)
    (heq : E.comp (X ^ 2) - E = X ^ 2 * O.comp (X ^ 3) - X * O.comp (X ^ 2)) :
    (∀ n ∈ (E.comp (X ^ 2) + X * O.comp (X ^ 2)).support, 0 < n) ∧
    (E.comp (X ^ 2) + X * O.comp (X ^ 2)).support.image T =
      (E.comp (X ^ 2) + X * O.comp (X ^ 2)).support ∧
    Set.InjOn T ((E.comp (X ^ 2) + X * O.comp (X ^ 2)).support : Set ℕ) ∧
    (∀ n ∈ (E.comp (X ^ 2) + X * O.comp (X ^ 2)).support,
      (E.comp (X ^ 2) + X * O.comp (X ^ 2)).coeff (T n) =
        (E.comp (X ^ 2) + X * O.comp (X ^ 2)).coeff n) := by
  set G := E.comp (X ^ 2) + X * O.comp (X ^ 2) with hGdef
  have hrec := coeff_G_recursion E O heq
  rw [← hGdef] at hrec
  have hT2 : ∀ k : ℕ, T (2 * k) = k := by
    intro k; unfold T; simp
  have hTodd : ∀ j : ℕ, T (2 * j + 1) = 3 * j + 2 := by
    intro j; unfold T
    have : ¬ (2 * j + 1) % 2 = 0 := by omega
    simp only [this, ↓reduceIte]; omega
  have hsub : G.support ⊆ G.support.image T := by
    intro k hk
    rw [mem_support_iff] at hk
    rw [Finset.mem_image]
    by_cases h2 : G.coeff (2 * k) = 0
    · have hk3 : k % 3 = 2 := by
        by_contra hne
        rw [hrec k, h2, ite_eq_right hne, add_zero] at hk
        exact hk rfl
      have hne : G.coeff ((2 * k - 1) / 3) ≠ 0 := by
        intro h0
        rw [hrec k, h2, ite_eq_left hk3, h0, add_zero] at hk
        exact hk rfl
      obtain ⟨j, rfl⟩ : ∃ j, k = 3 * j + 2 := ⟨k / 3, by omega⟩
      have h1 : (2 * (3 * j + 2) - 1) / 3 = 2 * j + 1 := by omega
      rw [h1] at hne
      exact ⟨2 * j + 1, mem_support_iff.mpr hne, hTodd j⟩
    · exact ⟨2 * k, mem_support_iff.mpr h2, hT2 k⟩
  have himg : G.support.image T = G.support :=
    (Finset.eq_of_subset_of_card_le hsub Finset.card_image_le).symm
  have hinj : Set.InjOn T (G.support : Set ℕ) :=
    Finset.card_image_iff.mp (by rw [himg])
  refine ⟨?_, himg, hinj, ?_⟩
  · intro n hn
    rw [mem_support_iff] at hn
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exfalso; apply hn
      rw [h0, hGdef]
      have := coeff_G_even E O 0
      rw [mul_zero] at this
      rw [this, hE0]
    · exact h0
  · intro n hn
    by_cases hpar : n % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      rw [hT2 k, hrec k]
      by_cases hk3 : k % 3 = 2
      · rw [ite_eq_left hk3]
        obtain ⟨j, rfl⟩ : ∃ j, k = 3 * j + 2 := ⟨k / 3, by omega⟩
        have h1 : (2 * (3 * j + 2) - 1) / 3 = 2 * j + 1 := by omega
        rw [h1]
        have hz : G.coeff (2 * j + 1) = 0 := by
          by_contra hne
          have hmem : 2 * j + 1 ∈ G.support := mem_support_iff.mpr hne
          have := hinj (Finset.mem_coe.mpr hmem) (Finset.mem_coe.mpr hn)
            (by rw [hTodd j, hT2])
          omega
        rw [hz, add_zero]
      · rw [ite_eq_right hk3, add_zero]
    · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := ⟨n / 2, by omega⟩
      rw [hTodd j, hrec (3 * j + 2)]
      have hk3 : (3 * j + 2) % 3 = 2 := by omega
      have h1 : (2 * (3 * j + 2) - 1) / 3 = 2 * j + 1 := by omega
      rw [ite_eq_left hk3, h1]
      have hz : G.coeff (2 * (3 * j + 2)) = 0 := by
        by_contra hne
        have hmem : 2 * (3 * j + 2) ∈ G.support := mem_support_iff.mpr hne
        have := hinj (Finset.mem_coe.mpr hmem) (Finset.mem_coe.mpr hn)
          (by rw [hTodd j, hT2])
        omega
      rw [hz, zero_add]

private theorem coeff_cycE (R : Type*) [CommRing R] (S : Finset ℕ) (m : ℕ) :
    (cycE R S).coeff m = if 2 * m ∈ S then 1 else 0 := by
  unfold cycE
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  by_cases h : 2 * m ∈ S
  · rw [ite_eq_left h,
      Finset.sum_eq_single_of_mem (2 * m) (Finset.mem_filter.mpr ⟨h, by omega⟩)]
    · have hm : m = 2 * m / 2 := by omega
      rw [ite_eq_left hm]
    · intro n hn hne
      have h0 : n % 2 = 0 := (Finset.mem_filter.mp hn).2
      rw [ite_eq_right (by omega)]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun n hn => ?_
    obtain ⟨hnS, h0⟩ := Finset.mem_filter.mp hn
    have hm : ¬ m = n / 2 := by
      intro hm
      apply h
      have hn2 : n = 2 * m := by omega
      rw [← hn2]; exact hnS
    rw [ite_eq_right hm]

private theorem coeff_cycO (R : Type*) [CommRing R] (S : Finset ℕ) (m : ℕ) :
    (cycO R S).coeff m = if 2 * m + 1 ∈ S then 1 else 0 := by
  unfold cycO
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  by_cases h : 2 * m + 1 ∈ S
  · rw [ite_eq_left h,
      Finset.sum_eq_single_of_mem (2 * m + 1) (Finset.mem_filter.mpr ⟨h, by omega⟩)]
    · have hm : m = (2 * m + 1) / 2 := by omega
      rw [ite_eq_left hm]
    · intro n hn hne
      have h0 : n % 2 = 1 := (Finset.mem_filter.mp hn).2
      rw [ite_eq_right (by omega)]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun n hn => ?_
    obtain ⟨hnS, h0⟩ := Finset.mem_filter.mp hn
    have hm : ¬ m = n / 2 := by
      intro hm
      apply h
      have hn2 : n = 2 * m + 1 := by omega
      rw [← hn2]; exact hnS
    rw [ite_eq_right hm]

/-- **Mod-`2` solutions lift coefficientwise to `{0,1}` solutions over every commutative ring.** -/
theorem mod_two_solution_lifts_to_binary (E O : (ZMod 2)[X]) (hE0 : E.coeff 0 = 0)
    (heq : E.comp (X ^ 2) - E = X ^ 2 * O.comp (X ^ 3) - X * O.comp (X ^ 2)) :
    ∃ S : Finset ℕ, (∀ n ∈ S, 0 < n) ∧ S.image T = S ∧
      E = cycE (ZMod 2) S ∧ O = cycO (ZMod 2) S ∧
      ∀ (A : Type) [CommRing A],
        (cycE A S).comp (X ^ 2) - cycE A S =
          X ^ 2 * (cycO A S).comp (X ^ 3) - X * (cycO A S).comp (X ^ 2) := by
  obtain ⟨hpos, himg, -, -⟩ := finite_poly_solution_is_cycle_combination E O hE0 heq
  set G := E.comp (X ^ 2) + X * O.comp (X ^ 2) with hGdef
  have hbit : ∀ c : ZMod 2, c = if c ≠ 0 then 1 else 0 := by decide
  refine ⟨G.support, hpos, himg, ?_, ?_, fun A _ =>
    shortcut_cycle_divided_poly_eq A G.support hpos himg⟩
  · ext m
    rw [coeff_cycE, ← coeff_G_even E O m, ← hGdef]
    simp only [mem_support_iff]
    exact hbit _
  · ext m
    rw [coeff_cycO, ← coeff_G_odd E O m, ← hGdef]
    simp only [mem_support_iff]
    exact hbit _

/-- **False-Frobenius refutation.** -/
theorem false_frobenius_f2_no_nonconstant_poly (u O : (ZMod 2)[X])
    (h : u ^ 2 + u = X ^ 2 * O ^ 3 + X * O ^ 2) : O.natDegree = 0 := by
  by_contra hd
  have hdpos : 0 < O.natDegree := Nat.pos_of_ne_zero hd
  have hO0 : O ≠ 0 := by
    rintro rfl; simp at hd
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  -- derivative identity
  have hder : derivative u = O ^ 2 * (1 + X ^ 2 * derivative O) := by
    have hd := congrArg derivative h
    simp only [derivative_add, derivative_mul, derivative_pow, derivative_X] at hd
    have h2C : (C ((2 : ℕ) : ZMod 2) : (ZMod 2)[X]) = 0 := by
      rw [show ((2 : ℕ) : ZMod 2) = 0 from by decide, C_0]
    have h3C : (C ((3 : ℕ) : ZMod 2) : (ZMod 2)[X]) = 1 := by
      rw [show ((3 : ℕ) : ZMod 2) = 1 from by decide, C_1]
    simp only [h2C, h3C] at hd
    linear_combination hd
  have hfac : (1 + X ^ 2 * derivative O : (ZMod 2)[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff 0) h0
    simp at this
  have hdeg_der : 2 * O.natDegree ≤ (derivative u).natDegree := by
    rw [hder, natDegree_mul (pow_ne_zero 2 hO0) hfac, natDegree_pow]
    omega
  have hu_deg : 2 * u.natDegree ≤ 3 * O.natDegree + 2 := by
    by_cases hu : u.natDegree = 0
    · omega
    · have hlt : u.natDegree < (u ^ 2).natDegree := by
        rw [natDegree_pow]; omega
      have hL : (u ^ 2 + u).natDegree = 2 * u.natDegree := by
        rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_pow]
      have hR : (X ^ 2 * O ^ 3 + X * O ^ 2 : (ZMod 2)[X]).natDegree ≤ 3 * O.natDegree + 2 := by
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine natDegree_mul_le.trans ?_
          have := natDegree_pow_le (p := O) (n := 3)
          have hx : (X ^ 2 : (ZMod 2)[X]).natDegree ≤ 2 := natDegree_X_pow_le 2
          omega
        · refine natDegree_mul_le.trans ?_
          have := natDegree_pow_le (p := O) (n := 2)
          have hx : (X : (ZMod 2)[X]).natDegree ≤ 1 := natDegree_X_le
          omega
      rw [h] at hL
      omega
  have hle := natDegree_derivative_le u
  omega

/-- **The Frobenius step that fails.** In `(ZMod 2)[X]`, `O(X³) ≠ O(X)³` already for
`O = X² + X³`: the deleted mixed cubic terms `X⁷ + X⁸` are nonzero. -/
theorem frobenius_cube_fails_f2 :
    ((X ^ 2 + X ^ 3 : (ZMod 2)[X]).comp (X ^ 3)) ≠ (X ^ 2 + X ^ 3 : (ZMod 2)[X]) ^ 3 := by
  intro h
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  have hL : ((X ^ 2 + X ^ 3 : (ZMod 2)[X]).comp (X ^ 3)) = X ^ 6 + X ^ 9 := by
    simp only [add_comp, X_pow_comp]; ring
  have hR : (X ^ 2 + X ^ 3 : (ZMod 2)[X]) ^ 3 = X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 := by
    linear_combination (X ^ 7 + X ^ 8 : (ZMod 2)[X]) * h2
  rw [hL, hR] at h
  have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff 7) h
  simp [coeff_X_pow] at hc

/-- The `14`-element spurious binary support. -/
def spuriousS : Finset ℕ := {4, 5, 11, 20, 29, 41, 46, 53, 65, 68, 70, 71, 77, 152}

/-- Explicit integer quotient of the spurious residual by `(X³ - 1)³`. -/
private noncomputable def spuriousQ : ℤ[X] :=
  X^2 - X^4 + 2*X^5 - 3*X^7 + 4*X^8 - 5*X^10 + 6*X^11 - 7*X^13 + 8*X^14 - 9*X^16 + 11*X^17
  - 11*X^19 + 14*X^20 - 13*X^22 + 18*X^23 - 15*X^25 + 23*X^26 - 17*X^28 + 28*X^29 - 19*X^31
  + 33*X^32 - 20*X^34 + 39*X^35 - 20*X^37 + 46*X^38 - 19*X^40 + 53*X^41 - 17*X^43 + 61*X^44
  - 15*X^46 + 70*X^47 - 13*X^49 + 80*X^50 - 11*X^52 + 90*X^53 - 9*X^55 + 100*X^56 - 7*X^58
  + 110*X^59 - 5*X^61 + 121*X^62 - 3*X^64 + 132*X^65 - X^67 + 142*X^68 + 150*X^71 + 156*X^74
  + 159*X^77 + 160*X^80 + 159*X^83 + 156*X^86 + 151*X^89 + 144*X^92 + 135*X^95 + 125*X^98
  + 114*X^101 + 102*X^104 + 90*X^107 + 78*X^110 + 66*X^113 + 55*X^116 + 45*X^119 + 36*X^122
  + 28*X^125 + 21*X^128 + 15*X^131 + 10*X^134 + 6*X^137 + 3*X^140 + X^143

theorem spurious_binary_cyclotomic_witness_14 :
    spuriousS.card = 14 ∧ Set.InjOn T (spuriousS : Set ℕ) ∧
    Disjoint spuriousS (spuriousS.image T) ∧
    (∀ n ∈ spuriousS, 3 < n) ∧
    ((X ^ 3 - 1) ^ 3 : ℤ[X]) ∣ (∑ n ∈ spuriousS, X ^ n - ∑ n ∈ spuriousS, X ^ (T n)) := by
  refine ⟨by decide, ?_, by decide, by decide, ?_⟩
  · have : (spuriousS.image T).card = spuriousS.card := by decide
    exact Finset.card_image_iff.mp this
  · refine ⟨spuriousQ, ?_⟩
    have hS : (∑ n ∈ spuriousS, (X : ℤ[X]) ^ n - ∑ n ∈ spuriousS, (X : ℤ[X]) ^ (T n)) =
        (X^4 + X^5 + X^11 + X^20 + X^29 + X^41 + X^46 + X^53 + X^65 + X^68 + X^70 + X^71 + X^77
          + X^152) -
        (X^2 + X^8 + X^17 + X^10 + X^44 + X^62 + X^23 + X^80 + X^98 + X^34 + X^35 + X^107
          + X^116 + X^76) := by
      simp [spuriousS, T]
      ring
    rw [hS]
    unfold spuriousQ
    ring

end Pillar3

/-! ## Section 4: Pillar 3.5 — weighted `ℓ²(n^α)` barrier and the entropy Cesàro core -/

section Pillar3Barriers

/-- Subcritical case `α < 1`: the first-hit ancestor-tree function is an approximate fixed
vector of `P` in `ℓ²(n^α)`. -/
private theorem weighted_no_gap_of_lt (α : ℝ) (hα : α < 1) :
    ∀ ε > 0, ∃ g : ℕ → ℝ,
      Summable (fun n : ℕ => (n : ℝ) ^ α * (g n) ^ 2) ∧
      0 < ∑' n : ℕ, (n : ℝ) ^ α * (g n) ^ 2 ∧
      ∑' n : ℕ, (n : ℝ) ^ α * (divOp g n) ^ 2 ≤ ε * ∑' n : ℕ, (n : ℝ) ^ α * (g n) ^ 2 := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity)
    (show (2 / 3 : ℝ) < 1 by norm_num)
  obtain ⟨z, hzdef⟩ : ∃ z : ℕ, z = 3 ^ k * 2 - 1 := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = 2 ^ (k + 1) - 1 := ⟨_, rfl⟩
  have h3k : 0 < 3 ^ k := by positivity
  have h2k : 0 < 2 ^ k := by positivity
  have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have hm2 : m = 2 * 2 ^ k - 1 := by rw [hmdef, pow_succ]; ring_nf
  have hzpos : 0 < z := by omega
  have hmpos : 0 < m := by omega
  have hzR : (0 : ℝ) < z := by exact_mod_cast hzpos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hwnn : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ α := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) α
  have hsumW : Summable (fun n : ℕ => (n : ℝ) ^ α * (treeFn z n) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hwnn n) (sq_nonneg _)) (fun n => ?_)
      (Real.summable_nat_rpow.mpr (show α - 2 < -1 by linarith))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : treeFn z 0 = 0 :=
        le_antisymm (by simpa using treeFn_le hzpos 0) (treeFn_nonneg z 0)
      have h1 : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) ^ (α - 2) := Real.rpow_nonneg (by simp) _
      calc ((0 : ℕ) : ℝ) ^ α * (treeFn z 0) ^ 2 = 0 := by rw [h0]; ring
        _ ≤ ((0 : ℕ) : ℝ) ^ (α - 2) := h1
    · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have hsq : (treeFn z n) ^ 2 ≤ (1 / (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (treeFn_nonneg z n) (treeFn_le hzpos n) 2
      have hid : (n : ℝ) ^ (α - 2) = (n : ℝ) ^ α * (1 / (n : ℝ)) ^ 2 := by
        rw [Real.rpow_sub hnR, Real.rpow_two]; field_simp
      rw [hid]
      exact mul_le_mul_of_nonneg_left hsq (hwnn n)
  have hBsum : ∑' n : ℕ, (n : ℝ) ^ α * (divOp (treeFn z) n) ^ 2 =
      (z : ℝ) ^ α * (divOp (treeFn z) z) ^ 2 :=
    tsum_eq_single z (fun y hy => by rw [divOp_treeFn_off hy]; ring)
  have hlow : (m : ℝ) ^ α * (treeFn z m) ^ 2 ≤ ∑' n : ℕ, (n : ℝ) ^ α * (treeFn z n) ^ 2 :=
    hsumW.le_tsum m (fun j _ => mul_nonneg (hwnn j) (sq_nonneg _))
  have hfm : treeFn z m = (1 / (z : ℝ)) * (3 / 2 : ℝ) ^ k := by
    rw [hzdef, hmdef]; exact treeFn_mersenne k
  obtain ⟨hB0, hB1⟩ := divOp_treeFn_self hzpos
  have hBsq : (divOp (treeFn z) z) ^ 2 ≤ (1 / (z : ℝ)) ^ 2 := pow_le_pow_left₀ hB0 hB1 2
  have hzm : (z : ℝ) ^ α ≤ 2 * (3 / 2 : ℝ) ^ k * (m : ℝ) ^ α := by
    have hratio1 : (1 : ℝ) ≤ (z : ℝ) / m := by
      rw [le_div_iff₀ hmR, one_mul]
      exact_mod_cast (by omega : m ≤ z)
    have hratio2 : (z : ℝ) / m ≤ 2 * (3 / 2 : ℝ) ^ k := by
      rw [div_le_iff₀ hmR]
      have hz_le : (z : ℝ) ≤ 2 * (3 : ℝ) ^ k := by exact_mod_cast (by omega : z ≤ 2 * 3 ^ k)
      have hm_ge : (2 : ℝ) ^ k ≤ m := by exact_mod_cast (by omega : 2 ^ k ≤ m)
      have h32 : (3 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = (3 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      have hpos32 : (0 : ℝ) < (3 / 2 : ℝ) ^ k := by positivity
      nlinarith
    calc (z : ℝ) ^ α = ((z : ℝ) / m) ^ α * (m : ℝ) ^ α := by
          rw [Real.div_rpow hzR.le hmR.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hmR α).ne']
      _ ≤ ((z : ℝ) / m) ^ (1 : ℝ) * (m : ℝ) ^ α :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hratio1 hα.le) (hwnn m)
      _ = ((z : ℝ) / m) * (m : ℝ) ^ α := by rw [Real.rpow_one]
      _ ≤ 2 * (3 / 2 : ℝ) ^ k * (m : ℝ) ^ α := mul_le_mul_of_nonneg_right hratio2 (hwnn m)
  have h1 : (2 / 3 : ℝ) ^ k * (3 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hfm_pos : 0 < (m : ℝ) ^ α * (treeFn z m) ^ 2 := by
    rw [hfm]
    have := Real.rpow_pos_of_pos hmR α
    positivity
  refine ⟨treeFn z, hsumW, lt_of_lt_of_le hfm_pos hlow, ?_⟩
  rw [hBsum]
  calc (z : ℝ) ^ α * (divOp (treeFn z) z) ^ 2
      ≤ (z : ℝ) ^ α * (1 / (z : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hBsq (hwnn z)
    _ ≤ 2 * (3 / 2 : ℝ) ^ k * (m : ℝ) ^ α * (1 / (z : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hzm (sq_nonneg _)
    _ = 2 * (2 / 3 : ℝ) ^ k * ((m : ℝ) ^ α * (treeFn z m) ^ 2) := by
        rw [hfm]
        have hre : 2 * (2 / 3 : ℝ) ^ k * ((m : ℝ) ^ α * (1 / (z : ℝ) * (3 / 2 : ℝ) ^ k) ^ 2) =
            2 * ((2 / 3 : ℝ) ^ k * (3 / 2 : ℝ) ^ k) *
              ((3 / 2 : ℝ) ^ k * (m : ℝ) ^ α * (1 / (z : ℝ)) ^ 2) := by ring
        rw [hre, h1]; ring
    _ ≤ ε * ((m : ℝ) ^ α * (treeFn z m) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) hfm_pos.le
    _ ≤ ε * ∑' n : ℕ, (n : ℝ) ^ α * (treeFn z n) ^ 2 := mul_le_mul_of_nonneg_left hlow hε.le

/-- Truncated harmonic profile `h_N(n) = 1/n` for `1 ≤ n ≤ N`, else `0`. -/
noncomputable def harmFn (N n : ℕ) : ℝ := if 1 ≤ n ∧ n ≤ N then 1 / (n : ℝ) else 0

private theorem harmFn_in {N n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ N) : harmFn N n = 1 / (n : ℝ) := by
  unfold harmFn; rw [ite_eq_left ⟨h1, h2⟩]

private theorem harmFn_out {N n : ℕ} (h : ¬ (1 ≤ n ∧ n ≤ N)) : harmFn N n = 0 := by
  unfold harmFn; rw [ite_eq_right h]

private theorem harm_defect_low (N i : ℕ) (hi : i < N) :
    ((i + 1 : ℕ) : ℝ) * (divOp (harmFn N) (i + 1)) ^ 2 ≤
      1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) + 3 / (2 * (N : ℝ)) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hiR : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
  have hA : (0 : ℝ) ≤ 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by positivity
  have hB : (0 : ℝ) ≤ 3 / (2 * (N : ℝ)) := by positivity
  unfold divOp
  rw [T_eq_shortcut, harmFn_in (by omega) (by omega), hcast]
  by_cases hpar : (i + 1) % 2 = 0
  · have hs : shortcut (i + 1) = (i + 1) / 2 := by unfold shortcut; simp only [hpar, ↓reduceIte]
    have hsc := shortcut_cast_even hpar
    rw [hcast] at hsc
    rw [harmFn_in (by omega) (by omega), hsc]
    unfold mult; rw [ite_eq_left hpar]
    have hz : (1 / ((i : ℝ) + 1) - 1 / 2 * (1 / (((i : ℝ) + 1) / 2))) = 0 := by
      field_simp; ring
    rw [hz]; nlinarith
  · have hsc := shortcut_cast_odd hpar
    rw [hcast] at hsc
    have hs2 : 2 * shortcut (i + 1) = 3 * (i + 1) + 1 := by
      unfold shortcut; simp only [hpar, ↓reduceIte]; omega
    unfold mult; rw [ite_eq_right hpar]
    by_cases hT : shortcut (i + 1) ≤ N
    · rw [harmFn_in (by omega) hT, hsc]
      have hz : (1 / ((i : ℝ) + 1) - 3 / 2 * (1 / ((3 * ((i : ℝ) + 1) + 1) / 2))) =
          1 / (((i : ℝ) + 1) * (3 * ((i : ℝ) + 1) + 1)) := by
        field_simp; ring
      rw [hz]
      have hval : ((i : ℝ) + 1) * (1 / (((i : ℝ) + 1) * (3 * ((i : ℝ) + 1) + 1))) ^ 2 =
          1 / (((i : ℝ) + 1) * (3 * ((i : ℝ) + 1) + 1) ^ 2) := by
        field_simp
      rw [hval]
      have hle : 1 / (((i : ℝ) + 1) * (3 * ((i : ℝ) + 1) + 1) ^ 2) ≤
          1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
        apply one_div_le_one_div_of_le (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
      linarith
    · rw [harmFn_out (by omega), mul_zero, sub_zero]
      have hval : ((i : ℝ) + 1) * (1 / ((i : ℝ) + 1)) ^ 2 = 1 / ((i : ℝ) + 1) := by
        field_simp
      rw [hval]
      have h3 : 2 * (N : ℝ) ≤ 3 * ((i : ℝ) + 1) := by
        have : 2 * N ≤ 3 * (i + 1) := by omega
        exact_mod_cast this
      have hle : 1 / ((i : ℝ) + 1) ≤ 3 / (2 * (N : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith

private theorem harm_defect_high (N i : ℕ) (hi : i < N) :
    ((N + 1 + i : ℕ) : ℝ) * (divOp (harmFn N) (N + 1 + i)) ^ 2 ≤ 1 / (N : ℝ) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hnR : (N : ℝ) < ((N + 1 + i : ℕ) : ℝ) := by exact_mod_cast (by omega : N < N + 1 + i)
  unfold divOp
  rw [T_eq_shortcut, harmFn_out (by omega), zero_sub]
  by_cases hpar : (N + 1 + i) % 2 = 0
  · have hs : shortcut (N + 1 + i) = (N + 1 + i) / 2 := by
      unfold shortcut; simp only [hpar, ↓reduceIte]
    rw [harmFn_in (by omega) (by omega), shortcut_cast_even hpar]
    unfold mult; rw [ite_eq_left hpar]
    generalize ((N + 1 + i : ℕ) : ℝ) = y at hnR
    have hy : 0 < y := by linarith
    have hz : (-(1 / 2 * (1 / (y / 2)))) = -(1 / y) := by field_simp
    rw [hz]
    have hval : y * (-(1 / y)) ^ 2 = 1 / y := by field_simp
    rw [hval]
    exact one_div_le_one_div_of_le hNR hnR.le
  · have hs2 : 2 * shortcut (N + 1 + i) = 3 * (N + 1 + i) + 1 := by
      unfold shortcut; simp only [hpar, ↓reduceIte]; omega
    rw [harmFn_out (by omega), mul_zero, neg_zero]
    have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    nlinarith

private theorem harm_defect_far (N n : ℕ) (hn : 2 * N < n) : divOp (harmFn N) n = 0 := by
  unfold divOp
  rw [T_eq_shortcut, harmFn_out (by omega)]
  have hT : N < shortcut n := by unfold shortcut; split_ifs <;> omega
  rw [harmFn_out (by omega)]; ring

private theorem harm_defect_sum_le (N : ℕ) (hN : 0 < N) :
    ∑' n : ℕ, (n : ℝ) * (divOp (harmFn N) n) ^ 2 ≤ 4 := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [tsum_eq_sum (s := Finset.range ((N + 1) + N)) (fun n hn => by
    have h2 : 2 * N < n := by
      rw [Finset.mem_range] at hn; omega
    rw [harm_defect_far N n h2]; ring)]
  rw [Finset.sum_range_add, Finset.sum_range_succ']
  have h0 : ((0 : ℕ) : ℝ) * (divOp (harmFn N) 0) ^ 2 = 0 := by simp
  have hlow : ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ) * (divOp (harmFn N) (i + 1)) ^ 2 ≤
      ∑ i ∈ Finset.range N, (1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) + 3 / (2 * (N : ℝ))) :=
    Finset.sum_le_sum (fun i hi => harm_defect_low N i (Finset.mem_range.mp hi))
  have hhigh : ∑ i ∈ Finset.range N,
      ((N + 1 + i : ℕ) : ℝ) * (divOp (harmFn N) (N + 1 + i)) ^ 2 ≤
      ∑ _i ∈ Finset.range N, 1 / (N : ℝ) :=
    Finset.sum_le_sum (fun i hi => harm_defect_high N i (Finset.mem_range.mp hi))
  have htel : ∀ L : ℕ, ∑ i ∈ Finset.range L, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) =
      1 - 1 / ((L : ℝ) + 1) := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  have hc1 : ∑ _i ∈ Finset.range N, 3 / (2 * (N : ℝ)) = 3 / 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have hc2 : ∑ _i ∈ Finset.range N, 1 / (N : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  rw [Finset.sum_add_distrib, htel N, hc1] at hlow
  rw [hc2] at hhigh
  have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  linarith

private theorem harm_norm_eq (N : ℕ) :
    Summable (fun n : ℕ => (n : ℝ) * (harmFn N n) ^ 2) ∧
    ∑' n : ℕ, (n : ℝ) * (harmFn N n) ^ 2 = ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1)) := by
  have hzero : ∀ n ∉ Finset.range (N + 1), (n : ℝ) * (harmFn N n) ^ 2 = 0 := by
    intro n hn
    rw [Finset.mem_range] at hn
    rw [harmFn_out (by omega)]; ring
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero, Finset.sum_range_succ']
  have h0 : ((0 : ℕ) : ℝ) * (harmFn N 0) ^ 2 = 0 := by simp
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [harmFn_in (by omega) (by omega)]
  push_cast
  field_simp

/-- Critical case `α = 1`: truncated harmonic profiles have logarithmically divergent
`ℓ²(n)` norm and uniformly bounded defect. -/
private theorem weighted_no_gap_critical :
    ∀ ε > 0, ∃ g : ℕ → ℝ,
      Summable (fun n : ℕ => (n : ℝ) * (g n) ^ 2) ∧
      0 < ∑' n : ℕ, (n : ℝ) * (g n) ^ 2 ∧
      ∑' n : ℕ, (n : ℝ) * (divOp g n) ^ 2 ≤ ε * ∑' n : ℕ, (n : ℝ) * (g n) ^ 2 := by
  intro ε hε
  obtain ⟨N, hNbig, hN1⟩ :=
    ((tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop (4 / ε)).and
      (eventually_ge_atTop 1)).exists
  obtain ⟨hsum, hnorm⟩ := harm_norm_eq N
  have hdef := harm_defect_sum_le N hN1
  have h4 : 0 < 4 / ε := by positivity
  refine ⟨harmFn N, hsum, ?_, ?_⟩
  · rw [hnorm]; linarith
  · rw [hnorm]
    have : 4 ≤ ε * ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1)) := by
      have := mul_le_mul_of_nonneg_left hNbig hε.le
      rwa [mul_div_cancel₀ _ hε.ne'] at this
    linarith

/-- **Pillar 3.5 — subcritical (and critical) weighted-`ℓ²(n^α)` spectral-gap barrier.**
For EVERY real `α ≤ 1` and every `ε > 0` there is `g ∈ ℓ²(n^α)`, `g ≠ 0`, with
`‖(I - P) g‖²_{n^α} ≤ ε ‖g‖²_{n^α}`: the operator `I - P = B` has NO lower bound on any
power-weighted space that could contain the canonical divergent witness. -/
theorem subcritical_weighted_l2_no_gap :
    ∀ α : ℝ, α ≤ 1 → ∀ ε > 0, ∃ g : ℕ → ℝ,
      Summable (fun n : ℕ => (n : ℝ) ^ α * (g n) ^ 2) ∧
      0 < ∑' n : ℕ, (n : ℝ) ^ α * (g n) ^ 2 ∧
      ∑' n : ℕ, (n : ℝ) ^ α * (divOp g n) ^ 2 ≤ ε * ∑' n : ℕ, (n : ℝ) ^ α * (g n) ^ 2 := by
  intro α hα ε hε
  rcases hα.lt_or_eq with h | h
  · exact weighted_no_gap_of_lt α h ε hε
  · subst h
    simp only [Real.rpow_one]
    exact weighted_no_gap_critical ε hε

/-- **Abstract Cesàro core of the quintic entropy floor.** If block entropies satisfy
`H n ≤ n ℓ`, the next-digit entropy deficit satisfies `L - (H (n+1) - H n) ≤ c τ n`, and `τ`
is nonincreasing, then `τ n ≥ (L - ℓ) / c` for EVERY `n`. (Pure real analysis; the entropy
inequalities for the actual `5x + 1` Syracuse offsets are hypotheses here.) -/
theorem entropy_deficit_cesaro_floor (H τ : ℕ → ℝ) (c L ℓ : ℝ) (hc : 0 < c)
    (hup : ∀ n : ℕ, H n ≤ n * ℓ)
    (hstep : ∀ n : ℕ, L - (H (n + 1) - H n) ≤ c * τ n)
    (hanti : ∀ n m : ℕ, n ≤ m → τ m ≤ τ n) :
    ∀ n : ℕ, (L - ℓ) / c ≤ τ n := by
  intro N
  by_contra hlt
  rw [not_le, lt_div_iff₀ hc] at hlt
  have hδ : 0 < (L - ℓ) - τ N * c := by linarith
  have hgrow : ∀ j : ℕ, H N + j * (ℓ + ((L - ℓ) - τ N * c)) ≤ H (N + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := hstep (N + j)
      have h2 := hanti N (N + j) (by omega)
      have h3 : c * τ (N + j) ≤ c * τ N := mul_le_mul_of_nonneg_left h2 hc.le
      have h4 : H (N + (j + 1)) = H (N + j + 1) := by rw [Nat.add_assoc]
      rw [h4]
      push_cast
      linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (((N : ℝ) * ℓ - H N) / ((L - ℓ) - τ N * c))
  rw [div_lt_iff₀ hδ] at hj
  have h5 := hgrow j
  have h6 := hup (N + j)
  push_cast at h6
  nlinarith

/-- The quintic entropy-floor constant `8 log(5/4) / (5 log 5)` is strictly positive, and it
is exactly the Cesàro floor `(L - ℓ) / c` at `L = log 5`, `ℓ = log 4`, `c = 5 log 5 / 8`. -/
theorem quintic_entropy_floor_constant :
    0 < 8 * Real.log (5 / 4) / (5 * Real.log 5) ∧
    (Real.log 5 - Real.log 4) / (5 * Real.log 5 / 8) = 8 * Real.log (5 / 4) / (5 * Real.log 5) := by
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have h54 : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  refine ⟨by positivity, ?_⟩
  rw [Real.log_div (by norm_num) (by norm_num)]
  field_simp

/-- **Conditional quintic entropy floor.** Any pair `(H, τ)` obeying the three entropy
inequalities of the `5x + 1` Syracuse offset chain has `τ n ≥ 8 log(5/4) / (5 log 5) > 0`
for every `n`. -/
theorem quintic_syracuse_entropy_floor_of_entropy_inequalities (H τ : ℕ → ℝ)
    (hup : ∀ n : ℕ, H n ≤ n * Real.log 4)
    (hstep : ∀ n : ℕ, Real.log 5 - (H (n + 1) - H n) ≤ (5 * Real.log 5 / 8) * τ n)
    (hanti : ∀ n m : ℕ, n ≤ m → τ m ≤ τ n) :
    ∀ n : ℕ, 8 * Real.log (5 / 4) / (5 * Real.log 5) ≤ τ n := by
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have h := entropy_deficit_cesaro_floor H τ (5 * Real.log 5 / 8) (Real.log 5) (Real.log 4)
    (by positivity) hup hstep hanti
  intro n
  rw [← quintic_entropy_floor_constant.2]
  exact h n

end Pillar3Barriers

end Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly

/-! ## Axiom audit -/

#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.T_eq_shortcut
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.T_eq_genT
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.Tminus_eq_genT
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.Tquint_eq_genT
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.Tplus5_eq_genT
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.divergent_zero_mode_spec
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.div_operator_injective_iff_all_orbits_bounded
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.conserved_current_injective_iff_no_nontrivial_cycles
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.conjecture_iff_bounded_and_no_nontrivial_cycles
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.combined_arithmetic_operators_iff_conjecture
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.div_operator_no_uniform_spectral_gap
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.simple_shortcut_path_reciprocal_sum_le
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.shell_constant_lt_134
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.electrical_poincare_forward_134
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.electrical_poincare_iff_conjecture
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.hardy_trap_of_halving
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.finitely_supported_hardy_trap_unconditional
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.counterexample_indicator_zero_energy
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.gen_cycle_divided_poly_eq
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.shortcut_cycle_divided_poly_eq
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.control_3n_minus_1_cycle_poly_eq
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.control_3n_plus_5_cycle187_poly_eq
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.control_5n_plus_1_cycles_poly_eq
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.finite_poly_solution_is_cycle_combination
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.mod_two_solution_lifts_to_binary
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.false_frobenius_f2_no_nonconstant_poly
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.frobenius_cube_fails_f2
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.spurious_binary_cyclotomic_witness_14
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.subcritical_weighted_l2_no_gap
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.entropy_deficit_cesaro_floor
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.quintic_entropy_floor_constant
#print axioms Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.quintic_syracuse_entropy_floor_of_entropy_inequalities
