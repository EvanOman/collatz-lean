import Collatz.Statement
import Collatz.Theory.EffectiveLinearFormsAndPade
import Collatz.Wave19.TwoAdicConjugacyAndBohmSontacchi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Logic.Relation
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option maxRecDepth 65536
set_option maxHeartbeats 800000


/-!
# Wave 36B — Cycle-Finiteness Barriers, Absolute-Fourier & Switch-Carry Obstructions, Bernstein `Basin(1)`, De Mol's `2`-Tag Simulation, & Modulus-`2` Negative-Drift Classification

This module establishes three kernel-verified pillars spanning cycle-denominator barriers for
generalized `q x + d` Collatz maps, sharp analytical obstructions to pure local/Fourier cycle
proofs, and exact computability/conjugacy boundaries anchored to frozen `Collatz.Statement`:

## Pillar 1 — Reduced Rational-Cycle Denominators, Simultaneous Fixed-`d` Finiteness, & Raney Counterexamples
- **`general_cycle_rotation_identity` & `reduced_denom_dvd_iff_integer_cycle`:** For every odd
  `q > 0`, odd `d`, and positive valuation word `a`, `a` realizes a positive odd `q x + d` cycle iff
  `b(a) = |2^S - q^K| / gcd(|2^S - q^K|, Q_q(a))` divides `|d|` and `d * (2^S - q^K) > 0`.
- **`min_reduced_denom_tendsto_iff_all_fixed_d_finitely_many`:** `min_{a ∈ primCorridor K} b(a) → ∞`
  as `K → ∞` if and only if for EVERY positive odd `d`, `3 x + d` has only finitely many primitive
  ceiling-corridor cycles.
- **`valid_raney_upper_bound`, `raney48_strict_counterexample`, `two_three_subgroup_mod_65_not_cyclic`,
  & `valid_raney_upper_bound_and_counterexamples`:** Sharp valid Raney bound `Q < 2K · 3^{K-1}`,
  exact `(48, 77)` strict Raney counterexample `Q > 48 · 3^47` refuting `Q ≤ K · 3^{K-1}`, and
  exact `(20, 32)` counterexample `65 ∣ 2^32 - 3^20` with non-cyclic `⟨2, 3⟩ ⊂ (ℤ/65ℤ)ˣ`.

## Pillar 2 — Absolute-Fourier Energy Barrier & Switch-Carry Block Equidistribution
- **`bernoulli_four_fold_carry_bound`, `four_fold_collision_count_bound`, `additive_energy_bound`,
  `l1_l2_l4_interpolation`, `absolute_fourier_explicit_barrier`, &
  `absolute_fourier_exponential_barrier`:** Four-fold `2`-adic carry contraction gives an exact
  additive-energy bound on `Q_3` over the `(K, S)` corridor; combined with Parseval and `L¹–L²–L⁴`
  interpolation, any pure absolute-Fourier bound `∑_{t ≠ 0} |S(t)| ≤ M · |I|` fails exponentially
  for `K`-corridor cycles (`M ≥ 2^{S/50}` asymptotically, explicit exponent `≈ 0.021638`).
- **`switch_carry_equation`, `switch_carry_nonzero_seventh`, `carry_vector_injective`,
  `block_phase_moment_bound`, `switch_subset_sums_cover`, `switch_pair_linearity`,
  `switch_carry_block_equidistribution`, & `switch_carry_equidistribution_instance`:** Using the
  `10/01` switch family in the primitive strict-Raney ceiling corridor and carry-digit injectivity
  for `g = 4/3 ∈ (ℤ/mℤ)ˣ`, `Q_3(a) mod m` attains EVERY residue class for growing CRT moduli
  coprime to `6` (explicitly every `m ≤ 4^10` coprime to `6` once `K ≥ 6165`).

## Pillar 3 — Bernstein `Basin(1)`, De Mol's `2`-Tag Simulation, & Modulus-`2` Negative-Drift Classification
- **`reaches_one_collatz_iff_shortcut` & `bernstein_basin_one_characterization`:** Five-way exact
  equivalence for every `n ≥ 1`: reaching `1` under frozen `Collatz.iter`, reaching `1` under
  shortcut `T_iter`, eventually alternating parity tail `1, 0, 1, 0, ...`, Bernstein `2`-adic
  integrality `3 Φ(n) ∈ ℤ`, and exact finite-prefix equation `3^{onesCount r n} * n + compressedCarry r n = 2^r`.
- **`de_mol_tag_system_simulates_shortcut_collatz` & `collatz_conjecture_iff_de_mol_tag_halting`:**
  Exact step-count unary simulation (`α^{2m} ⇝^{2m} α^m`, `α^{2m+1} ⇝^{2m+2} α^{3m+2}`) of shortcut
  Collatz by De Mol's 3-symbol deletion-`2` tag system, yielding exact equivalence with frozen
  `Collatz.Conjecture`.
- **`control_cycle_witnesses_mod2`, `eight_control_cycles_realized`, &
  `modulus_two_negative_drift_classification`:** Complete classification of all positive-slope,
  positive-integer-preserving, negative-drift modulus-`2` affine maps `F(2k) = ak + b`,
  `F(2k+1) = ck + d` (`a, c ≥ 1`, `ac < 4`, `1 - a ≤ b`, `1 ≤ d`): exactly `(1, 0, 1, 1)`,
  `(1, 0, 2, 2)`, `(2, -1, 1, 1)` are unconditionally total, `(1, 0, 3, 2)` is equivalent to frozen
  `Collatz.Conjecture`, and every other admissible tuple is unconditionally non-total, certified
  together with all 8 control cycles across `3n + 1`, `3n - 1`, `3n + 5`, and `5n + 1`.
-/

namespace Collatz.Wave36.CycleFinitenessBarriersAndConwayBoundary

open Collatz
open Collatz.Wave19.TwoAdicConjugacyAndBohmSontacchi
open Filter
open scoped BigOperators

/-! ## Pillar 1 — reduced rational-cycle denominators -/

/-- `Q_q(a) = ∑_{j < K} q^{K-1-j} 2^{S_j}` for a valuation word `a = (a_0, …, a_{K-1})`,
`S_j = a_0 + ⋯ + a_{j-1}`, in cons-recursive form. -/
def cycQ (q : ℤ) : List ℕ → ℤ
  | [] => 0
  | a :: t => q ^ t.length + 2 ^ a * cycQ q t

/-- Signed cycle denominator `D = 2^S - q^K`. -/
def cycD (q : ℤ) (a : List ℕ) : ℤ := 2 ^ a.sum - q ^ a.length

/-- Reduced denominator `b(a) = |D| / gcd(|D|, Q_q(a))` of the rational cycle of `a`. -/
def redDenom (q : ℤ) (a : List ℕ) : ℕ :=
  (cycD q a).natAbs / Nat.gcd (cycD q a).natAbs (cycQ q a).natAbs

/-- `a` is the exact valuation word of a positive odd integer cycle of the accelerated
`x ↦ (q x + d) / 2^{v_2(q x + d)}` map: `q x_i + d = 2^{a_i} x_{i+1}` with every `x_i` positive and
odd (so `a_i` is the exact `2`-adic valuation of `q x_i + d`) and `x_K = x_0`. -/
def RealizesCycle (q d : ℤ) (a : List ℕ) : Prop :=
  ∃ x : ℕ → ℤ, x a.length = x 0 ∧
    ∀ i (hi : i < a.length), 0 < x i ∧ Odd (x i) ∧ q * x i + d = 2 ^ a[i] * x (i + 1)

/-- The `i`-th rational cycle vertex `d Q_q(σ^i a) / D`. -/
def cycVertex (q d : ℤ) (a : List ℕ) (i : ℕ) : ℤ := d * cycQ q (a.rotate i) / cycD q a

theorem cycQ_append_singleton (q : ℤ) (t : List ℕ) (b : ℕ) :
    cycQ q (t ++ [b]) = q * cycQ q t + 2 ^ t.sum := by
  induction t with
  | nil => simp [cycQ]
  | cons a t ih =>
    simp only [List.cons_append, cycQ, ih, List.length_append, List.length_singleton,
      List.sum_cons]
    ring

/-- The recursive `cycQ` is the mission's closed form `∑_{j<K} q^{K-1-j} 2^{S_j}`. -/
theorem cycQ_eq_sum (q : ℤ) (a : List ℕ) :
    cycQ q a = ∑ j ∈ Finset.range a.length, q ^ (a.length - 1 - j) * 2 ^ (a.take j).sum := by
  induction a using List.reverseRecOn with
  | nil => simp [cycQ]
  | append_singleton t b ih =>
    rw [cycQ_append_singleton, ih, List.length_append, List.length_singleton,
      Finset.sum_range_succ, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [List.take_append_of_le_length hj'.le,
        show t.length + 1 - 1 - j = (t.length - 1 - j) + 1 by omega, pow_succ]
      ring
    · simp

theorem cycQ_nonneg {q : ℤ} (hq : 0 ≤ q) (a : List ℕ) : 0 ≤ cycQ q a := by
  induction a with
  | nil => simp [cycQ]
  | cons a t ih => simp only [cycQ]; positivity

theorem cycQ_pos {q : ℤ} (hq : 0 < q) {a : List ℕ} (ha : a ≠ []) : 0 < cycQ q a := by
  cases a with
  | nil => exact absurd rfl ha
  | cons a t =>
    simp only [cycQ]
    have := cycQ_nonneg hq.le t
    positivity

/-- **Rotation identity (cons form):** `2^{a_0} Q_q(σ a) = q Q_q(a) + D`. -/
theorem cycQ_rotation_cons (q : ℤ) (h : ℕ) (t : List ℕ) :
    2 ^ h * cycQ q (t ++ [h]) = q * cycQ q (h :: t) + cycD q (h :: t) := by
  rw [cycQ_append_singleton]
  simp only [cycQ, cycD, List.sum_cons, List.length_cons]
  ring

theorem cycD_rotate (q : ℤ) (a : List ℕ) (i : ℕ) : cycD q (a.rotate i) = cycD q a := by
  simp [cycD, List.length_rotate, (List.rotate_perm a i).sum_eq]

private lemma rotate_succ_decomp (a : List ℕ) (ha : a ≠ []) (i : ℕ) :
    ∃ h t, a.rotate i = h :: t ∧ a.rotate (i + 1) = t ++ [h] ∧ h ∈ a ∧
      (∀ hi : i < a.length, h = a[i]) := by
  cases hr : a.rotate i with
  | nil =>
    have := congrArg List.length hr
    simp only [List.length_rotate, List.length_nil] at this
    exact absurd (List.length_eq_zero_iff.mp this) ha
  | cons h t =>
    refine ⟨h, t, rfl, ?_, ?_, ?_⟩
    · rw [← List.rotate_rotate, hr, List.rotate_cons_succ, List.rotate_zero]
    · have : h ∈ a.rotate i := by rw [hr]; exact List.mem_cons_self
      exact List.mem_rotate.mp this
    · intro hi
      have h1 := List.head?_rotate (l := a) hi
      rw [hr, List.head?_cons, List.getElem?_eq_getElem hi] at h1
      exact Option.some.inj h1

/-- Rotation identity along every rotation index. -/
theorem cycQ_rotation_step (q : ℤ) (a : List ℕ) (ha : a ≠ []) (i : ℕ) :
    ∃ h, h ∈ a ∧ (∀ hi : i < a.length, h = a[i]) ∧
      2 ^ h * cycQ q (a.rotate (i + 1)) = q * cycQ q (a.rotate i) + cycD q a := by
  obtain ⟨h, t, h1, h2, h3, h4⟩ := rotate_succ_decomp a ha i
  refine ⟨h, h3, h4, ?_⟩
  rw [h2, h1, cycQ_rotation_cons, ← h1, cycD_rotate]

theorem cycD_odd {q : ℤ} (hq : Odd q) {a : List ℕ} (ha : a ≠ []) (hpos : ∀ v ∈ a, 1 ≤ v) :
    Odd (cycD q a) := by
  have hS : 1 ≤ a.sum := by
    cases a with
    | nil => exact absurd rfl ha
    | cons v t =>
      have := hpos v List.mem_cons_self
      simp only [List.sum_cons]; omega
  unfold cycD
  apply Even.sub_odd
  · exact (even_two.pow_of_ne_zero (by omega))
  · exact hq.pow

private lemma odd_isCoprime_two_pow {D : ℤ} (hD : Odd D) (h : ℕ) : IsCoprime D (2 ^ h) := by
  apply IsCoprime.pow_right
  obtain ⟨k, hk⟩ := hD
  exact ⟨1, -k, by rw [hk]; ring⟩

/-- **`general_cycle_rotation_identity` (Moonshot #17, §1).**  The rotation identity
`2^{a_0} Q_q(σ a) = q Q_q(a) + D`, and its consequence: when `d D > 0`, the SINGLE divisibility
`D ∣ d Q_q(a)` already makes every rotated vertex `x_i = d Q_q(σ^i a) / D` a positive odd integer
with `q x_i + d = 2^{a_i} x_{i+1}` (exact valuations `a_i`, since `x_{i+1}` is odd) and
`x_K = x_0`.  No further rotation divisibilities are hidden. -/
theorem general_cycle_rotation_identity (q d : ℤ) (a : List ℕ) (ha : a ≠ [])
    (hpos : ∀ v ∈ a, 1 ≤ v) (hq : Odd q) (hq0 : 0 < q) (hd : Odd d)
    (hsign : 0 < d * cycD q a) (hdvd : cycD q a ∣ d * cycQ q a) :
    (∀ h t, a = h :: t → 2 ^ h * cycQ q (a.rotate 1) = q * cycQ q a + cycD q a) ∧
    (∀ i, cycD q a ∣ d * cycQ q (a.rotate i)) ∧
    (∀ i, 0 < cycVertex q d a i ∧ Odd (cycVertex q d a i)) ∧
    (∀ i (hi : i < a.length),
      q * cycVertex q d a i + d = 2 ^ a[i] * cycVertex q d a (i + 1)) ∧
    cycVertex q d a a.length = cycVertex q d a 0 := by
  have hDodd : Odd (cycD q a) := cycD_odd hq ha hpos
  have hD0 : cycD q a ≠ 0 := by
    intro h0; rw [h0] at hsign; simp at hsign
  have hd0 : d ≠ 0 := by
    intro h0; rw [h0] at hsign; simp at hsign
  have hall : ∀ i, cycD q a ∣ d * cycQ q (a.rotate i) := by
    intro i
    induction i with
    | zero => simpa using hdvd
    | succ i ih =>
      obtain ⟨h, -, -, hrot⟩ := cycQ_rotation_step q a ha i
      have h1 : cycD q a ∣ 2 ^ h * (d * cycQ q (a.rotate (i + 1))) := by
        have : 2 ^ h * (d * cycQ q (a.rotate (i + 1)))
            = q * (d * cycQ q (a.rotate i)) + d * cycD q a := by
          rw [← mul_left_comm, hrot]; ring
        rw [this]
        exact dvd_add (Dvd.dvd.mul_left ih q) (Dvd.intro_left d rfl)
      exact (odd_isCoprime_two_pow hDodd h).dvd_of_dvd_mul_left h1
  have hx : ∀ i, cycD q a * cycVertex q d a i = d * cycQ q (a.rotate i) := fun i =>
    Int.mul_ediv_cancel' (hall i)
  have hne : ∀ i, a.rotate i ≠ [] := by
    intro i h
    have := congrArg List.length h
    simp only [List.length_rotate, List.length_nil] at this
    exact ha (List.length_eq_zero_iff.mp this)
  have hxpos : ∀ i, 0 < cycVertex q d a i := by
    intro i
    have hQ : 0 < cycQ q (a.rotate i) := cycQ_pos hq0 (hne i)
    have h1 : (d * cycD q a) * cycVertex q d a i = d * d * cycQ q (a.rotate i) := by
      rw [mul_assoc, hx]; ring
    have h2 : 0 < d * d * cycQ q (a.rotate i) :=
      mul_pos (mul_self_pos.mpr hd0) hQ
    rw [← h1] at h2
    exact (pos_iff_pos_of_mul_pos h2).mp hsign
  have hrel : ∀ i, ∃ h, h ∈ a ∧ (∀ hi : i < a.length, h = a[i]) ∧
      q * cycVertex q d a i + d = 2 ^ h * cycVertex q d a (i + 1) := by
    intro i
    obtain ⟨h, hm, hi, hrot⟩ := cycQ_rotation_step q a ha i
    refine ⟨h, hm, hi, ?_⟩
    apply mul_left_cancel₀ hD0
    calc cycD q a * (q * cycVertex q d a i + d)
        = q * (cycD q a * cycVertex q d a i) + d * cycD q a := by ring
      _ = d * (q * cycQ q (a.rotate i) + cycD q a) := by rw [hx]; ring
      _ = d * (2 ^ h * cycQ q (a.rotate (i + 1))) := by rw [hrot]
      _ = 2 ^ h * (cycD q a * cycVertex q d a (i + 1)) := by rw [hx]; ring
      _ = cycD q a * (2 ^ h * cycVertex q d a (i + 1)) := by ring
  refine ⟨?_, hall, ?_, ?_, ?_⟩
  · intro h t hat
    subst hat
    rw [List.rotate_cons_succ, List.rotate_zero, cycQ_rotation_cons]
  · intro i
    refine ⟨hxpos i, ?_⟩
    obtain ⟨h, hm, -, hr⟩ := hrel i
    have hh : 1 ≤ h := hpos h hm
    by_contra hodd
    have hev : Even (cycVertex q d a i) := Int.not_odd_iff_even.mp hodd
    have h1 : Odd (q * cycVertex q d a i + d) := (hev.mul_left q).add_odd hd
    have h2 : Even (2 ^ h * cycVertex q d a (i + 1)) :=
      (even_two.pow_of_ne_zero (by omega)).mul_right _
    rw [hr] at h1
    exact (Int.not_odd_iff_even.mpr h2) h1
  · intro i hi
    obtain ⟨h, -, hi', hr⟩ := hrel i
    rw [← hi' hi]; exact hr
  · unfold cycVertex
    rw [List.rotate_length, List.rotate_zero]

/-- Composition of the cycle relations along a prefix. -/
private lemma realizes_prefix (q d : ℤ) (a : List ℕ) (x : ℕ → ℤ)
    (hx : ∀ i (hi : i < a.length), q * x i + d = 2 ^ a[i] * x (i + 1)) :
    ∀ i, i ≤ a.length →
      2 ^ (a.take i).sum * x i = q ^ i * x 0 + d * cycQ q (a.take i) := by
  intro i
  induction i with
  | zero => intro _; simp [cycQ]
  | succ i ih =>
    intro hi
    have hi' : i < a.length := hi
    have ih' := ih hi'.le
    rw [List.take_succ_eq_append_getElem hi', cycQ_append_singleton, List.sum_append,
      List.sum_singleton, pow_add, mul_assoc, ← hx i hi']
    calc 2 ^ (a.take i).sum * (q * x i + d)
        = q * (2 ^ (a.take i).sum * x i) + d * 2 ^ (a.take i).sum := by ring
      _ = q ^ (i + 1) * x 0 + d * (q * cycQ q (a.take i) + 2 ^ (a.take i).sum) := by
          rw [ih']; ring

/-- A realised integer cycle satisfies the classical cycle equation `D x_0 = d Q_q(a)`. -/
theorem realizes_cycle_equation (q d : ℤ) (a : List ℕ) (x : ℕ → ℤ)
    (hper : x a.length = x 0)
    (hx : ∀ i (hi : i < a.length), q * x i + d = 2 ^ a[i] * x (i + 1)) :
    cycD q a * x 0 = d * cycQ q a := by
  have h := realizes_prefix q d a x hx a.length le_rfl
  rw [List.take_length, hper] at h
  unfold cycD
  linear_combination h

private lemma nat_div_gcd_dvd_iff {n m k : ℕ} (hn : n ≠ 0) :
    n / Nat.gcd n m ∣ k ↔ n ∣ k * m := by
  have hg : 0 < Nat.gcd n m := Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero hn)
  obtain ⟨n', m', hcop, hn', hm'⟩ := Nat.exists_coprime n m
  have hdiv : n / Nat.gcd n m = n' := Nat.div_eq_of_eq_mul_left hg hn'
  rw [hdiv]
  generalize Nat.gcd n m = g at hg hn' hm'
  subst hn' hm'
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c * m', by ring⟩
  · intro h
    have h2 : g * n' ∣ g * (k * m') := by
      have : k * (m' * g) = g * (k * m') := by ring
      rw [← this, mul_comm g n']; exact h
    exact hcop.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left hg).mp h2)

theorem redDenom_dvd_iff {q : ℤ} {a : List ℕ} (hD : cycD q a ≠ 0) (d : ℤ) :
    redDenom q a ∣ d.natAbs ↔ cycD q a ∣ d * cycQ q a := by
  unfold redDenom
  rw [nat_div_gcd_dvd_iff (Int.natAbs_ne_zero.mpr hD), ← Int.natAbs_mul,
    Int.natAbs_dvd_natAbs]

/-- **`reduced_denom_dvd_iff_integer_cycle` (Moonshot #17, §2).**  A positive valuation word `a`
is the exact valuation word of a positive odd integer `q x + d` cycle iff the reduced denominator
`b(a) = |D| / gcd(|D|, Q_q(a))` divides `|d|` and `d D > 0`. -/
theorem reduced_denom_dvd_iff_integer_cycle (q d : ℤ) (a : List ℕ) (ha : a ≠ [])
    (hpos : ∀ v ∈ a, 1 ≤ v) (hq : Odd q) (hq0 : 0 < q) (hd : Odd d) :
    RealizesCycle q d a ↔ redDenom q a ∣ d.natAbs ∧ 0 < d * cycD q a := by
  have hd0 : d ≠ 0 := by
    rintro rfl; exact absurd hd (by decide)
  constructor
  · rintro ⟨x, hper, hx⟩
    have heq := realizes_cycle_equation q d a x hper (fun i hi => (hx i hi).2.2)
    have hlen : 0 < a.length := List.length_pos_iff.mpr ha
    have hx0 : 0 < x 0 := (hx 0 hlen).1
    have hQ : 0 < cycQ q a := cycQ_pos hq0 ha
    have hsign : 0 < d * cycD q a := by
      have h1 : (d * cycD q a) * x 0 = d * d * cycQ q a := by rw [mul_assoc, heq]; ring
      have h2 : 0 < (d * cycD q a) * x 0 := by
        rw [h1]; exact mul_pos (mul_self_pos.mpr hd0) hQ
      exact (pos_iff_pos_of_mul_pos h2).mpr hx0
    have hD0 : cycD q a ≠ 0 := by
      intro h0; rw [h0] at hsign; simp at hsign
    exact ⟨(redDenom_dvd_iff hD0 d).mpr ⟨x 0, heq.symm⟩, hsign⟩
  · rintro ⟨hb, hsign⟩
    have hD0 : cycD q a ≠ 0 := by
      intro h0; rw [h0] at hsign; simp at hsign
    have hdvd := (redDenom_dvd_iff hD0 d).mp hb
    obtain ⟨-, -, h3, h4, h5⟩ := general_cycle_rotation_identity q d a ha hpos hq hq0 hd hsign hdvd
    exact ⟨cycVertex q d a, h5, fun i hi => ⟨(h3 i).1, (h3 i).2, h4 i hi⟩⟩

/-! ### Ceiling corridor, primitive words and the simultaneous fixed-`d` equivalence -/

/-- `S(K) = ⌈K log₂ 3⌉`, as the least `S` with `3^K ≤ 2^S`. -/
def ceilS (K : ℕ) : ℕ := Nat.clog 2 (3 ^ K)

theorem ceilS_spec {K : ℕ} (hK : 1 ≤ K) : 3 ^ K < 2 ^ ceilS K ∧ 2 ^ ceilS K < 2 * 3 ^ K := by
  have h3 : 1 < 3 ^ K := Nat.one_lt_pow (by omega) (by norm_num)
  have hle : 3 ^ K ≤ 2 ^ ceilS K := Nat.le_pow_clog (by norm_num) _
  have hS : 0 < ceilS K := Nat.clog_pos (by norm_num) h3
  have hlt : 2 ^ (ceilS K - 1) < 3 ^ K := Nat.pow_pred_clog_lt_self 2 h3
  constructor
  · rcases hle.eq_or_lt with h | h
    · exfalso
      have hodd : Odd (3 ^ K) := (by decide : Odd 3).pow
      have hev : Even (2 ^ ceilS K) := even_two.pow_of_ne_zero (by omega)
      rw [← h] at hev
      exact (Nat.not_even_iff_odd.mpr hodd) hev
    · exact h
  · have : 2 ^ ceilS K = 2 * 2 ^ (ceilS K - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

/-- `ceilS K` is the unique `S` with `3^K < 2^S < 2·3^K`. -/
theorem ceilS_unique {K S : ℕ} (hK : 1 ≤ K) (h1 : 3 ^ K < 2 ^ S) (h2 : 2 ^ S < 2 * 3 ^ K) :
    ceilS K = S := by
  obtain ⟨g1, g2⟩ := ceilS_spec hK
  have a1 : 2 ^ S < 2 ^ (ceilS K + 1) := by rw [pow_succ]; omega
  have a2 : 2 ^ ceilS K < 2 ^ (S + 1) := by rw [pow_succ]; omega
  have b1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp a1
  have b2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp a2
  omega

theorem ceilS_gt {K : ℕ} (hK : 1 ≤ K) : K < ceilS K := by
  have h1 : 2 ^ K < 3 ^ K := Nat.pow_lt_pow_left (by norm_num) (by omega)
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (h1.trans (ceilS_spec hK).1)

/-- Positive valuation words of length `K` in the ceiling corridor `S = ⌈K log₂ 3⌉`. -/
def IsCorridorWord (K : ℕ) (a : List ℕ) : Prop :=
  a.length = K ∧ (∀ v ∈ a, 1 ≤ v) ∧ a.sum = ceilS K

/-- Primitive (aperiodic) words: no nontrivial rotation fixes the word. -/
def IsPrimitiveWord (a : List ℕ) : Prop := ∀ i, 0 < i → i < a.length → a.rotate i ≠ a

/-- Primitive ceiling-corridor words of length `K`. -/
def primCorridor (K : ℕ) : Set (List ℕ) := {a | IsCorridorWord K a ∧ IsPrimitiveWord a}

/-- `min_a b(a)` over primitive ceiling-corridor words of length `K`. -/
noncomputable def minRedDenom (K : ℕ) : ℕ := sInf (redDenom 3 '' primCorridor K)

private lemma boundedLists_finite (K B : ℕ) :
    {l : List ℕ | l.length = K ∧ ∀ v ∈ l, v ≤ B}.Finite := by
  induction K with
  | zero =>
    apply Set.Finite.subset (Set.finite_singleton ([] : List ℕ))
    rintro l ⟨hl, -⟩
    exact List.length_eq_zero_iff.mp hl
  | succ K ih =>
    apply Set.Finite.subset (Set.Finite.image2 List.cons (Set.finite_Iic B) ih)
    rintro l ⟨hl, hb⟩
    cases l with
    | nil => simp at hl
    | cons v t =>
      exact ⟨v, hb v List.mem_cons_self, t,
        ⟨by simpa using hl, fun w hw => hb w (List.mem_cons_of_mem _ hw)⟩, rfl⟩

theorem primCorridor_finite (K : ℕ) : (primCorridor K).Finite := by
  apply Set.Finite.subset (boundedLists_finite K (ceilS K))
  rintro a ⟨⟨hl, -, hs⟩, -⟩
  exact ⟨hl, fun v hv => hs ▸ List.le_sum_of_mem hv⟩

theorem primCorridor_nonempty {K : ℕ} (hK : 1 ≤ K) : (primCorridor K).Nonempty := by
  have hgt := ceilS_gt hK
  refine ⟨(ceilS K - K + 1) :: List.replicate (K - 1) 1, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp; omega
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · omega
    · rw [List.eq_of_mem_replicate hv]
  · simp; omega
  · intro i hi0 hiK hrot
    have h1 := List.head?_rotate (l := (ceilS K - K + 1) :: List.replicate (K - 1) 1) hiK
    rw [hrot] at h1
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [List.head?_cons, List.getElem?_cons_succ, List.getElem?_replicate] at h1
    split_ifs at h1 with hj
    have := Option.some.inj h1; omega

/-- **`min_reduced_denom_tendsto_iff_all_fixed_d_finitely_many` (Moonshot #17, §2).**  Over
primitive ceiling-corridor words (`S = ⌈K log₂ 3⌉`), the minimal reduced denominator tends to
infinity iff EVERY fixed positive odd `d` has only finitely many `(3x+d)`-cycle words. -/
theorem min_reduced_denom_tendsto_iff_all_fixed_d_finitely_many :
    Tendsto minRedDenom atTop atTop ↔
      ∀ d : ℤ, 0 < d → Odd d →
        {a : List ℕ | ∃ K, 1 ≤ K ∧ a ∈ primCorridor K ∧ RealizesCycle 3 d a}.Finite := by
  constructor
  · intro hT d hd0 hdodd
    obtain ⟨K0, hK0⟩ := (tendsto_atTop_atTop.mp hT) (d.natAbs + 1)
    apply Set.Finite.subset
      (Set.Finite.biUnion (Set.finite_lt_nat K0) (fun K _ => primCorridor_finite K))
    rintro a ⟨K, hK, haK, hreal⟩
    simp only [Set.mem_iUnion]
    refine ⟨K, ?_, haK⟩
    by_contra hlt
    have hKK : K0 ≤ K := by simpa using hlt
    have h1 := hK0 K hKK
    have hne : a ≠ [] := by
      intro h; have := haK.1.1; rw [h] at this; simp at this; omega
    have hb := ((reduced_denom_dvd_iff_integer_cycle 3 d a hne haK.1.2.1 (by decide)
      (by norm_num) hdodd).mp hreal).1
    have h2 : redDenom 3 a ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hd0.ne') hb
    have h3 : minRedDenom K ≤ redDenom 3 a := Nat.sInf_le ⟨a, haK, rfl⟩
    omega
  · intro hfin
    rw [tendsto_atTop_atTop]
    intro B
    by_contra hcon
    push Not at hcon
    set d : ℤ := ∏ i ∈ Finset.range B, (2 * (i : ℤ) + 1) with hd
    have hdpos : 0 < d := Finset.prod_pos (fun i _ => by positivity)
    have hdodd : Odd d := by
      apply Finset.prod_induction _ (fun x => Odd x) (fun a b ha hb => ha.mul hb) odd_one
      intro i _
      exact ⟨i, rfl⟩
    have hF := hfin d hdpos hdodd
    obtain ⟨M, hM⟩ := (hF.image List.length).bddAbove
    obtain ⟨K, hKge, hKlt⟩ := hcon (M + 1)
    have hK1 : 1 ≤ K := by omega
    obtain ⟨a, haK, hab⟩ : minRedDenom K ∈ redDenom 3 '' primCorridor K :=
      Nat.sInf_mem ((primCorridor_nonempty hK1).image _)
    have hne : a ≠ [] := by
      intro h; have := haK.1.1; rw [h] at this; simp at this; omega
    have hDpos : 0 < cycD 3 a := by
      unfold cycD
      rw [haK.1.1, haK.1.2.2]
      have h : (3 : ℤ) ^ K < 2 ^ ceilS K := by exact_mod_cast (ceilS_spec hK1).1
      linarith
    have hDodd := cycD_odd (q := 3) (by decide) hne haK.1.2.1
    have hbdvd : redDenom 3 a ∣ (cycD 3 a).natAbs := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    have hbodd : Odd (redDenom 3 a) := (Int.natAbs_odd.mpr hDodd).of_dvd_nat hbdvd
    obtain ⟨i, hi⟩ := hbodd
    have hilt : i < B := by omega
    have hbd : redDenom 3 a ∣ d.natAbs := by
      have h1 : (2 * (i : ℤ) + 1) ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hilt)
      have h2 : ((redDenom 3 a : ℕ) : ℤ) ∣ d := by rw [hi]; push_cast; exact h1
      exact Int.natCast_dvd.mp h2
    have hreal := (reduced_denom_dvd_iff_integer_cycle 3 d a hne haK.1.2.1 (by decide)
      (by norm_num) hdodd).mpr ⟨hbd, mul_pos hdpos hDpos⟩
    have : a.length ≤ M := hM ⟨a, ⟨K, hK1, haK, hreal⟩, rfl⟩
    rw [haK.1.1] at this
    omega

/-! ### Valid Raney bound and the two sharp counterexamples -/

/-- Raney (chord-dominated) words: `S_j ≤ j S / K` for every prefix. -/
def IsRaney (a : List ℕ) : Prop := ∀ j, j ≤ a.length → a.length * (a.take j).sum ≤ j * a.sum

/-- Strict Raney words: `S_j < j S / K` for every proper nonempty prefix. -/
def IsStrictRaney (a : List ℕ) : Prop :=
  ∀ j, 0 < j → j < a.length → a.length * (a.take j).sum < j * a.sum

private lemma raney_prefix_pow {K S s j : ℕ} (hK : 1 ≤ K) (hj : j ≤ K) (hR : K * s ≤ j * S)
    (hS : 2 ^ S < 2 * 3 ^ K) : 2 ^ s < 2 * 3 ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have hs : s = 0 := by
      rcases Nat.eq_zero_or_pos s with h | h
      · exact h
      · have : 0 < K * s := Nat.mul_pos hK h
        omega
    subst hs; norm_num
  · by_contra hcon
    push Not at hcon
    have h1 : (2 * 3 ^ j) ^ K ≤ (2 ^ s) ^ K := Nat.pow_le_pow_left hcon K
    have h2 : (2 ^ s) ^ K = 2 ^ (K * s) := by rw [← pow_mul, mul_comm]
    have h3 : 2 ^ (K * s) ≤ 2 ^ (j * S) := Nat.pow_le_pow_right (by norm_num) hR
    have h4 : 2 ^ (j * S) = (2 ^ S) ^ j := by rw [← pow_mul, mul_comm]
    have h5 : (2 ^ S) ^ j < (2 * 3 ^ K) ^ j := Nat.pow_lt_pow_left hS (by omega)
    have h6 : (2 * 3 ^ j) ^ K = 2 ^ K * 3 ^ (j * K) := by rw [mul_pow, ← pow_mul]
    have h7 : (2 * 3 ^ K) ^ j = 2 ^ j * 3 ^ (j * K) := by rw [mul_pow, ← pow_mul, mul_comm K j]
    have h8 : 2 ^ K * 3 ^ (j * K) < 2 ^ j * 3 ^ (j * K) := by
      rw [← h6, ← h7]
      calc (2 * 3 ^ j) ^ K ≤ (2 ^ s) ^ K := h1
        _ = 2 ^ (K * s) := h2
        _ ≤ 2 ^ (j * S) := h3
        _ = (2 ^ S) ^ j := h4
        _ < _ := h5
    have h9 : 2 ^ K < 2 ^ j := Nat.lt_of_mul_lt_mul_right h8
    have h10 : 2 ^ j ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hj
    omega

/-- **Valid Raney upper bound (Moonshot #17, §1):** every Raney word in the ceiling corridor
(`2^S < 2·3^K`) has `Q(a) < 2 K 3^{K-1}`. -/
theorem valid_raney_upper_bound (a : List ℕ) (ha : a ≠ []) (hR : IsRaney a)
    (hS : 2 ^ a.sum < 2 * 3 ^ a.length) :
    cycQ 3 a < 2 * a.length * 3 ^ (a.length - 1) := by
  rw [cycQ_eq_sum]
  have hK : 1 ≤ a.length := List.length_pos_iff.mpr ha
  have hterm : ∀ j ∈ Finset.range a.length,
      (3 : ℤ) ^ (a.length - 1 - j) * 2 ^ (a.take j).sum < 2 * 3 ^ (a.length - 1) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have h1 := raney_prefix_pow hK hj'.le (hR j hj'.le) hS
    have h2 : (2 : ℤ) ^ (a.take j).sum < 2 * 3 ^ j := by exact_mod_cast h1
    calc (3 : ℤ) ^ (a.length - 1 - j) * 2 ^ (a.take j).sum
        < 3 ^ (a.length - 1 - j) * (2 * 3 ^ j) := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = 2 * 3 ^ (a.length - 1 - j + j) := by rw [pow_add]; ring
      _ = 2 * 3 ^ (a.length - 1) := by congr 2; omega
  calc ∑ j ∈ Finset.range a.length, (3 : ℤ) ^ (a.length - 1 - j) * 2 ^ (a.take j).sum
      < ∑ _j ∈ Finset.range a.length, (2 * 3 ^ (a.length - 1) : ℤ) :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hterm
    _ = 2 * a.length * 3 ^ (a.length - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- The strict Raney word `S_j = ⌊77 j / 48⌋` at `(K, S) = (48, 77)`. -/
def raney48 : List ℕ := (List.range 48).map fun j => 77 * (j + 1) / 48 - 77 * j / 48

/-- The `(20, 32)` and `(48, 77)` corridor data, and the exact strict Raney counterexample to the
naive bound `Q ≤ K 3^{K-1}`: `Q(raney48) = 1280018057985534422926661 > 48·3^47`. -/
theorem raney48_strict_counterexample :
    ceilS 48 = 77 ∧ raney48.length = 48 ∧ raney48.sum = 77 ∧ (∀ v ∈ raney48, 1 ≤ v) ∧
    (∀ j, j ≤ 48 → (raney48.take j).sum = 77 * j / 48) ∧
    IsStrictRaney raney48 ∧ IsRaney raney48 ∧ IsPrimitiveWord raney48 ∧
    cycQ 3 raney48 = 1280018057985534422926661 ∧
    (48 : ℤ) * 3 ^ 47 < cycQ 3 raney48 ∧ cycQ 3 raney48 < 2 * 48 * 3 ^ 47 := by
  have hlen : raney48.length = 48 := by decide +kernel
  have hsum : raney48.sum = 77 := by decide +kernel
  have hpre : ∀ j, j ≤ 48 → (raney48.take j).sum = 77 * j / 48 := by decide +kernel
  have hQ : cycQ 3 raney48 = 1280018057985534422926661 := by decide +kernel
  have hstrict : IsStrictRaney raney48 := by
    intro j h0 hj
    rw [hlen] at hj ⊢
    rw [hsum, hpre j hj.le]
    have : 77 * j % 48 ≠ 0 := by
      interval_cases j <;> omega
    omega
  refine ⟨ceilS_unique (by norm_num) (by norm_num) (by norm_num), hlen, hsum,
    by decide +kernel, hpre, hstrict, ?_, ?_, hQ, by rw [hQ]; norm_num, by rw [hQ]; norm_num⟩
  · intro j hj
    rw [hlen] at hj ⊢
    rw [hsum, hpre j hj]
    omega
  · intro i hi0 hiK hrot
    rw [hlen] at hiK
    have h1 := hstrict i hi0 (by rw [hlen]; exact hiK)
    have h2 := hstrict (48 - i) (by omega) (by rw [hlen]; omega)
    rw [hlen, hsum] at h1 h2
    have h3 : (raney48.take (48 - i)).sum + (raney48.take i).sum = 77 := by
      have e1 : raney48.rotate i = raney48.drop i ++ raney48.take i :=
        List.rotate_eq_drop_append_take (by rw [hlen]; omega)
      have e2 : (raney48.rotate i).take (48 - i) = raney48.drop i := by
        rw [e1, List.take_left' (by rw [List.length_drop, hlen])]
      rw [hrot] at e2
      rw [e2]
      have := List.sum_take_add_sum_drop raney48 i
      omega
    omega

/-- **`(K, S) = (20, 32)`:** `65 ∣ 2^32 - 3^20`, and `⟨2, 3⟩ ⊂ (ℤ/65)ˣ` is NOT cyclic: `2^6 ≡ 64`
and `3^6 ≡ 14 (mod 65)` are two distinct involutions. -/
theorem two_three_subgroup_mod_65_not_cyclic :
    ceilS 20 = 32 ∧ (65 : ℤ) ∣ 2 ^ 32 - 3 ^ 20 ∧
    (2 : ZMod 65) ^ 6 = 64 ∧ (3 : ZMod 65) ^ 6 = 14 ∧
    (64 : ZMod 65) ^ 2 = 1 ∧ (14 : ZMod 65) ^ 2 = 1 ∧ (64 : ZMod 65) ≠ 14 ∧
    ∀ u2 u3 : (ZMod 65)ˣ, (u2 : ZMod 65) = 2 → (u3 : ZMod 65) = 3 →
      ¬ IsCyclic (Subgroup.closure ({u2, u3} : Set (ZMod 65)ˣ)) := by
  refine ⟨ceilS_unique (by norm_num) (by norm_num) (by norm_num), by norm_num, by decide,
    by decide, by decide, by decide, by decide, ?_⟩
  intro u2 u3 h2 h3 hcyc
  classical
  have : Fintype (Subgroup.closure ({u2, u3} : Set (ZMod 65)ˣ)) := Fintype.ofFinite _
  have m2 : u2 ∈ Subgroup.closure ({u2, u3} : Set (ZMod 65)ˣ) :=
    Subgroup.subset_closure (by simp)
  have m3 : u3 ∈ Subgroup.closure ({u2, u3} : Set (ZMod 65)ˣ) :=
    Subgroup.subset_closure (by simp)
  set x : Subgroup.closure ({u2, u3} : Set (ZMod 65)ˣ) := ⟨u2 ^ 6, Subgroup.pow_mem _ m2 6⟩
  set y : Subgroup.closure ({u2, u3} : Set (ZMod 65)ˣ) := ⟨u3 ^ 6, Subgroup.pow_mem _ m3 6⟩
  have hx2 : x ^ 2 = 1 := by
    apply Subtype.ext; apply Units.ext
    simp only [x, Subgroup.coe_pow, Units.val_pow_eq_pow_val, h2, Subgroup.coe_one, Units.val_one]
    decide
  have hy2 : y ^ 2 = 1 := by
    apply Subtype.ext; apply Units.ext
    simp only [y, Subgroup.coe_pow, Units.val_pow_eq_pow_val, h3, Subgroup.coe_one, Units.val_one]
    decide
  have hx1 : (1 : Subgroup.closure ({u2, u3} : Set (ZMod 65)ˣ)) ≠ x := by
    intro h
    have := congrArg (fun z : Subgroup.closure ({u2, u3} : Set (ZMod 65)ˣ) =>
      ((z : (ZMod 65)ˣ) : ZMod 65)) h
    simp only [x, Subgroup.coe_one, Units.val_one, Units.val_pow_eq_pow_val, h2] at this
    revert this; decide
  have hy1 : (1 : Subgroup.closure ({u2, u3} : Set (ZMod 65)ˣ)) ≠ y := by
    intro h
    have := congrArg (fun z : Subgroup.closure ({u2, u3} : Set (ZMod 65)ˣ) =>
      ((z : (ZMod 65)ˣ) : ZMod 65)) h
    simp only [y, Subgroup.coe_one, Units.val_one, Units.val_pow_eq_pow_val, h3] at this
    revert this; decide
  have hxy : x ≠ y := by
    intro h
    have := congrArg (fun z : Subgroup.closure ({u2, u3} : Set (ZMod 65)ˣ) =>
      ((z : (ZMod 65)ˣ) : ZMod 65)) h
    simp only [x, y, Units.val_pow_eq_pow_val, h2, h3] at this
    revert this; decide
  have hle := IsCyclic.card_pow_eq_one_le
    (α := Subgroup.closure ({u2, u3} : Set (ZMod 65)ˣ)) (n := 2) (by norm_num)
  have hgt : 2 < (Finset.univ.filter
      (fun a : Subgroup.closure ({u2, u3} : Set (ZMod 65)ˣ) => a ^ 2 = 1)).card := by
    rw [Finset.two_lt_card]
    exact ⟨1, by simp, x, by simp [hx2], y, by simp [hy2], hx1, hy1, hxy⟩
  omega

/-! ## Pillar 2 — absolute-Fourier obstruction and switch-carry equidistribution -/

/-! ### 2.1 The `2`-adic four-fold carry contraction -/

/-- Bernoulli(`p`) expectation over `S` independent bits (bitstrings, least significant first). -/
def bernE (p : ℝ) : ℕ → (List Bool → ℝ) → ℝ
  | 0, F => F []
  | S + 1, F =>
    p * bernE p S (fun t => F (true :: t)) + (1 - p) * bernE p S (fun t => F (false :: t))

/-- Bernoulli weight of one bit. -/
def bitWeight (p : ℝ) (β : Bool) : ℝ := if β then p else 1 - p

/-- A bit as an integer. -/
def bitZ (β : Bool) : ℤ := if β then 1 else 0

/-- Expectation over four independent Bernoulli(`p`) bitstrings of length `S`. -/
def bernE4 (p : ℝ) (S : ℕ) (G : List Bool → List Bool → List Bool → List Bool → ℝ) : ℝ :=
  bernE p S fun b1 => bernE p S fun b2 => bernE p S fun b3 => bernE p S fun b4 => G b1 b2 b3 b4

/-- The four-fold carry contraction factor `τ = (1 + (1 - 2p)^4) / 2`. -/
noncomputable def carryTau (p : ℝ) : ℝ := (1 + (1 - 2 * p) ^ 4) / 2

private lemma bernE_succ_sum (p : ℝ) (S : ℕ) (F : List Bool → ℝ) :
    bernE p (S + 1) F = ∑ β : Bool, bitWeight p β * bernE p S (fun t => F (β :: t)) := by
  simp [bernE, bitWeight]

private lemma bernE_add (p : ℝ) (S : ℕ) (F G : List Bool → ℝ) :
    bernE p S (fun t => F t + G t) = bernE p S F + bernE p S G := by
  induction S generalizing F G with
  | zero => rfl
  | succ S ih => simp only [bernE, ih]; ring

private lemma bernE_const_mul (p : ℝ) (S : ℕ) (c : ℝ) (F : List Bool → ℝ) :
    bernE p S (fun t => c * F t) = c * bernE p S F := by
  induction S generalizing F with
  | zero => rfl
  | succ S ih => simp only [bernE, ih]; ring

private lemma bernE_sum_bool (p : ℝ) (S : ℕ) (H : Bool → List Bool → ℝ) :
    bernE p S (fun t => ∑ β : Bool, H β t) = ∑ β : Bool, bernE p S (H β) := by
  simp only [Fintype.sum_bool, bernE_add]

private lemma bernE_const (p : ℝ) (S : ℕ) (c : ℝ) : bernE p S (fun _ => c) = c := by
  induction S with
  | zero => rfl
  | succ S ih => simp only [bernE, ih]; ring

private lemma bernE4_succ (p : ℝ) (S : ℕ)
    (G : List Bool → List Bool → List Bool → List Bool → ℝ) :
    bernE4 p (S + 1) G = ∑ β1 : Bool, ∑ β2 : Bool, ∑ β3 : Bool, ∑ β4 : Bool,
      bitWeight p β1 * (bitWeight p β2 * (bitWeight p β3 * (bitWeight p β4 *
        bernE4 p S (fun t1 t2 t3 t4 => G (β1 :: t1) (β2 :: t2) (β3 :: t3) (β4 :: t4))))) := by
  unfold bernE4
  simp only [bernE_succ_sum, bernE_sum_bool, bernE_const_mul, Finset.mul_sum]

/-- Odd-triangular maps on bitstrings of length `S`: the `i`-th binary digit of `f b` is the
`i`-th bit of `b` plus a carry determined by the earlier bits. -/
def OddTri : ℕ → (List Bool → ℤ) → Prop
  | 0, _ => True
  | S + 1, f => ∃ (c : ℤ) (g : Bool → List Bool → ℤ), (∀ β, OddTri S (g β)) ∧
      ∀ β t, f (β :: t) = c + bitZ β + 2 * g β t

private lemma four_bit_parity_bound (p : ℝ) (C : ℤ) (T : ℝ) (hT : 0 ≤ T) :
    ∑ β1 : Bool, ∑ β2 : Bool, ∑ β3 : Bool, ∑ β4 : Bool,
      bitWeight p β1 * (bitWeight p β2 * (bitWeight p β3 * (bitWeight p β4 *
        (if (C + (bitZ β1 + bitZ β2 - bitZ β3 - bitZ β4)) % 2 = 0 then T else 0))))
      ≤ carryTau p * T := by
  have hsq : 0 ≤ (1 - 2 * p) ^ 4 * T := mul_nonneg (by positivity) hT
  rcases Int.emod_two_eq_zero_or_one C with hC | hC
  · have key : ∀ e : ℤ, ((C + e) % 2 = 0) = (e % 2 = 0) := by
      intro e; apply propext; omega
    simp only [key, Fintype.sum_bool, bitWeight, bitZ]
    norm_num
    unfold carryTau
    nlinarith [hsq]
  · have key : ∀ e : ℤ, ((C + e) % 2 = 0) = (e % 2 = 1) := by
      intro e; apply propext; omega
    simp only [key, Fintype.sum_bool, bitWeight, bitZ]
    norm_num
    unfold carryTau
    nlinarith [hsq]

/-- **`bernoulli_four_fold_carry_bound` (Moonshot #17, §4).**  For four independent Bernoulli(`p`)
bitstrings of length `S` and odd-triangular maps `f_1, …, f_4`, every prescribed residue of
`f_1 + f_2 - f_3 - f_4` modulo `2^S` has probability at most `τ^S`, `τ = (1 + (1 - 2p)^4) / 2`. -/
theorem bernoulli_four_fold_carry_bound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (S : ℕ) (f1 f2 f3 f4 : List Bool → ℤ), OddTri S f1 → OddTri S f2 → OddTri S f3 →
      OddTri S f4 → ∀ r : ℤ,
      bernE4 p S (fun b1 b2 b3 b4 =>
        if (2 : ℤ) ^ S ∣ f1 b1 + f2 b2 - f3 b3 - f4 b4 - r then (1 : ℝ) else 0)
        ≤ carryTau p ^ S := by
  intro S
  induction S with
  | zero =>
    intro f1 f2 f3 f4 _ _ _ _ r
    simp [bernE4, bernE]
  | succ S ih =>
    intro f1 f2 f3 f4 h1 h2 h3 h4 r
    obtain ⟨c1, g1, hg1, e1⟩ := h1
    obtain ⟨c2, g2, hg2, e2⟩ := h2
    obtain ⟨c3, g3, hg3, e3⟩ := h3
    obtain ⟨c4, g4, hg4, e4⟩ := h4
    rw [bernE4_succ]
    have hτ : 0 ≤ carryTau p ^ S := by unfold carryTau; positivity
    have hw : ∀ β, 0 ≤ bitWeight p β := by
      intro β; unfold bitWeight; split_ifs <;> linarith
    have hI : ∀ β1 β2 β3 β4 : Bool,
        bernE4 p S (fun t1 t2 t3 t4 =>
          if (2 : ℤ) ^ (S + 1) ∣
              f1 (β1 :: t1) + f2 (β2 :: t2) - f3 (β3 :: t3) - f4 (β4 :: t4) - r
            then (1 : ℝ) else 0)
          ≤ if ((c1 + c2 - c3 - c4 - r) + (bitZ β1 + bitZ β2 - bitZ β3 - bitZ β4)) % 2 = 0
              then carryTau p ^ S else 0 := by
      intro β1 β2 β3 β4
      set C := (c1 + c2 - c3 - c4 - r) + (bitZ β1 + bitZ β2 - bitZ β3 - bitZ β4) with hC
      have hrew : ∀ t1 t2 t3 t4,
          f1 (β1 :: t1) + f2 (β2 :: t2) - f3 (β3 :: t3) - f4 (β4 :: t4) - r
            = C + 2 * (g1 β1 t1 + g2 β2 t2 - g3 β3 t3 - g4 β4 t4) := by
        intro t1 t2 t3 t4
        rw [e1, e2, e3, e4, hC]; ring
      split_ifs with hpar
      · obtain ⟨r', hr'⟩ : ∃ r', C = 2 * r' := ⟨C / 2, by omega⟩
        have hfun : (fun t1 t2 t3 t4 =>
            if (2 : ℤ) ^ (S + 1) ∣
                f1 (β1 :: t1) + f2 (β2 :: t2) - f3 (β3 :: t3) - f4 (β4 :: t4) - r
              then (1 : ℝ) else 0)
            = fun t1 t2 t3 t4 =>
              if (2 : ℤ) ^ S ∣ g1 β1 t1 + g2 β2 t2 - g3 β3 t3 - g4 β4 t4 - (-r')
                then (1 : ℝ) else 0 := by
          funext t1 t2 t3 t4
          rw [hrew, hr']
          have hiff : ((2 : ℤ) ^ (S + 1) ∣
              2 * r' + 2 * (g1 β1 t1 + g2 β2 t2 - g3 β3 t3 - g4 β4 t4)) ↔
              (2 : ℤ) ^ S ∣ g1 β1 t1 + g2 β2 t2 - g3 β3 t3 - g4 β4 t4 - (-r') := by
            rw [pow_succ', ← mul_add, mul_dvd_mul_iff_left (two_ne_zero),
              show r' + (g1 β1 t1 + g2 β2 t2 - g3 β3 t3 - g4 β4 t4)
                = g1 β1 t1 + g2 β2 t2 - g3 β3 t3 - g4 β4 t4 - (-r') by ring]
          simp only [hiff]
        rw [hfun]
        exact ih _ _ _ _ (hg1 β1) (hg2 β2) (hg3 β3) (hg4 β4) (-r')
      · have hfun : (fun t1 t2 t3 t4 =>
            if (2 : ℤ) ^ (S + 1) ∣
                f1 (β1 :: t1) + f2 (β2 :: t2) - f3 (β3 :: t3) - f4 (β4 :: t4) - r
              then (1 : ℝ) else 0) = fun _ _ _ _ => (0 : ℝ) := by
          funext t1 t2 t3 t4
          rw [hrew]
          apply ite_eq_right
          intro hdvd
          apply hpar
          obtain ⟨k, hk⟩ := dvd_trans (dvd_pow_self (2 : ℤ) (Nat.succ_ne_zero S)) hdvd
          omega
        rw [hfun]
        simp [bernE4, bernE_const]
    calc _ ≤ ∑ β1 : Bool, ∑ β2 : Bool, ∑ β3 : Bool, ∑ β4 : Bool,
          bitWeight p β1 * (bitWeight p β2 * (bitWeight p β3 * (bitWeight p β4 *
            (if ((c1 + c2 - c3 - c4 - r) + (bitZ β1 + bitZ β2 - bitZ β3 - bitZ β4)) % 2 = 0
              then carryTau p ^ S else 0)))) := by
          refine Finset.sum_le_sum fun β1 _ => Finset.sum_le_sum fun β2 _ =>
            Finset.sum_le_sum fun β3 _ => Finset.sum_le_sum fun β4 _ => ?_
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hI β1 β2 β3 β4) (hw β4)) (hw β3)) (hw β2)) (hw β1)
      _ ≤ carryTau p * carryTau p ^ S := four_bit_parity_bound p _ _ hτ
      _ = carryTau p ^ (S + 1) := by ring

/-- The `2`-adic carry statistic `X_u(e; b) = ∑_{i : b_i = 1} 2^i u^{e + #{j ≤ i : b_j = 1}}`
(with `u ≡ q^{-1} (mod 2^S)`, `q^K X_u(0; b) ≡ Q` on words with `K` ones). -/
def carryX (u : ℤ) : ℕ → List Bool → ℤ
  | _, [] => 0
  | e, true :: t => u ^ (e + 1) + 2 * carryX u (e + 1) t
  | e, false :: t => 2 * carryX u e t

private lemma oddTri_const_add : ∀ (S : ℕ) (f : List Bool → ℤ) (k : ℤ),
    OddTri S f → OddTri S (fun t => k + f t)
  | 0, _, _, _ => trivial
  | _ + 1, _, k, ⟨c, g, hg, e⟩ => ⟨k + c, g, hg, fun β t => by simp only [e]; ring⟩

/-- For odd `u`, the carry statistic is odd-triangular: only oddness of the multiplier is used. -/
theorem carryX_oddTri (u : ℤ) (hu : Odd u) : ∀ S e, OddTri S (carryX u e) := by
  intro S
  induction S with
  | zero => intro e; trivial
  | succ S ih =>
    intro e
    obtain ⟨m, hm⟩ := (hu.pow : Odd (u ^ (e + 1)))
    refine ⟨0, fun β t => if β then m + carryX u (e + 1) t else carryX u e t, ?_, ?_⟩
    · intro β
      cases β
      · simpa using ih e
      · simpa using oddTri_const_add S _ m (ih (e + 1))
    · intro β t
      cases β
      · simp [carryX, bitZ]
      · simp only [carryX, bitZ, hm, ite_true]; ring

/-- Bit-level `Q`: `bitQ q b = ∑_{i : b_i = 1} 2^i q^{#{j > i : b_j = 1}}`. -/
def bitQ (q : ℤ) : List Bool → ℤ
  | [] => 0
  | true :: t => q ^ (t.count true) + 2 * bitQ q t
  | false :: t => 2 * bitQ q t

/-- `q^{e + K} X_u(e; b) ≡ bitQ q b (mod 2^S)` when `q u ≡ 1 (mod 2^S)` and `b` has `K` ones. -/
theorem carryX_bitQ (q u : ℤ) (S : ℕ) (hqu : (2 : ℤ) ^ S ∣ q * u - 1) :
    ∀ (b : List Bool) (e : ℕ),
      (2 : ℤ) ^ S ∣ q ^ (e + b.count true) * carryX u e b - bitQ q b := by
  intro b
  induction b with
  | nil => intro e; simp [carryX, bitQ]
  | cons β t ih =>
    intro e
    cases β
    · have h := ih e
      have : q ^ (e + (false :: t).count true) * carryX u e (false :: t) - bitQ q (false :: t)
          = 2 * (q ^ (e + t.count true) * carryX u e t - bitQ q t) := by
        simp [carryX, bitQ]; ring
      rw [this]
      exact Dvd.dvd.mul_left h 2
    · have h := ih (e + 1)
      have h1 : (2 : ℤ) ^ S ∣ (q * u) ^ (e + 1) - 1 := by
        have := sub_dvd_pow_sub_pow (q * u) 1 (e + 1)
        rw [one_pow] at this
        exact dvd_trans hqu this
      have : q ^ (e + (true :: t).count true) * carryX u e (true :: t) - bitQ q (true :: t)
          = q ^ (t.count true) * ((q * u) ^ (e + 1) - 1)
            + 2 * (q ^ (e + 1 + t.count true) * carryX u (e + 1) t - bitQ q t) := by
        simp only [carryX, bitQ, List.count_cons_self]
        ring
      rw [this]
      exact dvd_add (Dvd.dvd.mul_left h1 _) (Dvd.dvd.mul_left h 2)

/-- Bitstring of a positive valuation word: a `1` followed by `a_i - 1` zeros for each entry. -/
def encWord : List ℕ → List Bool
  | [] => []
  | a :: t => true :: (List.replicate (a - 1) false ++ encWord t)

private lemma bitQ_replicate_false (q : ℤ) (n : ℕ) (l : List Bool) :
    bitQ q (List.replicate n false ++ l) = 2 ^ n * bitQ q l := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.cons_append, bitQ, ih, pow_succ]; ring

private lemma count_true_replicate_false (n : ℕ) :
    (List.replicate n false).count true = 0 :=
  List.count_eq_zero.mpr (by simp [List.mem_replicate])

theorem count_encWord (a : List ℕ) : (encWord a).count true = a.length := by
  induction a with
  | nil => rfl
  | cons v t ih => simp [encWord, ih, count_true_replicate_false]

theorem length_encWord (a : List ℕ) (hpos : ∀ v ∈ a, 1 ≤ v) : (encWord a).length = a.sum := by
  induction a with
  | nil => rfl
  | cons v t ih =>
    have h1 := hpos v List.mem_cons_self
    have h2 := ih (fun w hw => hpos w (List.mem_cons_of_mem _ hw))
    simp only [encWord, List.length_cons, List.length_append, List.length_replicate, h2,
      List.sum_cons]
    omega

/-- The bit-level and word-level `Q` agree on encodings of positive words. -/
theorem bitQ_encWord (q : ℤ) (a : List ℕ) (hpos : ∀ v ∈ a, 1 ≤ v) :
    bitQ q (encWord a) = cycQ q a := by
  induction a with
  | nil => rfl
  | cons v t ih =>
    have h1 := hpos v List.mem_cons_self
    have h2 := ih (fun w hw => hpos w (List.mem_cons_of_mem _ hw))
    have hc : (List.replicate (v - 1) false ++ encWord t).count true = t.length := by
      simp [count_encWord, count_true_replicate_false]
    simp only [encWord, bitQ, hc, bitQ_replicate_false, h2, cycQ]
    rw [← mul_assoc, ← pow_succ', show v - 1 + 1 = v by omega]

private lemma replicate_false_append_inj :
    ∀ (n n' : ℕ) (l l' : List Bool), l.head? ≠ some false → l'.head? ≠ some false →
      List.replicate n false ++ l = List.replicate n' false ++ l' → n = n' ∧ l = l'
  | 0, 0, _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | 0, n' + 1, l, _, hl, _, h => by
    exfalso; apply hl; rw [show l = _ from h]; simp [List.replicate_succ]
  | n + 1, 0, _, l', _, hl', h => by
    exfalso; apply hl'; rw [show l' = _ from h.symm]; simp [List.replicate_succ]
  | n + 1, n' + 1, l, l', hl, hl', h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := replicate_false_append_inj n n' l l' hl hl' h
    exact ⟨by omega, h2⟩

private lemma encWord_head (a : List ℕ) : (encWord a).head? ≠ some false := by
  cases a <;> simp [encWord]

theorem encWord_injective : ∀ (a a' : List ℕ), (∀ v ∈ a, 1 ≤ v) → (∀ v ∈ a', 1 ≤ v) →
    encWord a = encWord a' → a = a'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [encWord] at h
  | _ :: _, [], _, _, h => by simp [encWord] at h
  | v :: t, v' :: t', hp, hp', h => by
    simp only [encWord, List.cons.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := replicate_false_append_inj _ _ _ _ (encWord_head t) (encWord_head t') h
    have hv := hp v List.mem_cons_self
    have hv' := hp' v' List.mem_cons_self
    have ht := encWord_injective t t' (fun w hw => hp w (List.mem_cons_of_mem _ hw))
      (fun w hw => hp' w (List.mem_cons_of_mem _ hw)) h2
    rw [ht, show v = v' by omega]

/-! ### 2.1b Finite form of the Bernoulli model and the additive-energy bound -/

/-- Bernoulli(`p`) weight of a bitstring. -/
def bernW (p : ℝ) (b : List Bool) : ℝ := p ^ (b.count true) * (1 - p) ^ (b.count false)

/-- All bitstrings of length `S`. -/
def bitCube : ℕ → Finset (List Bool)
  | 0 => {[]}
  | S + 1 => (bitCube S).image (List.cons true) ∪ (bitCube S).image (List.cons false)

theorem mem_bitCube {S : ℕ} {b : List Bool} : b ∈ bitCube S ↔ b.length = S := by
  induction S generalizing b with
  | zero => simp [bitCube]
  | succ S ih =>
    simp only [bitCube, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> simp [ht]
    · intro h
      cases b with
      | nil => simp at h
      | cons β t =>
        cases β
        · right; exact ⟨t, by simpa using h, rfl⟩
        · left; exact ⟨t, by simpa using h, rfl⟩

/-- `bernE` is the expectation for the product Bernoulli measure on bitstrings. -/
theorem bernE_eq_sum (p : ℝ) (S : ℕ) (F : List Bool → ℝ) :
    bernE p S F = ∑ b ∈ bitCube S, bernW p b * F b := by
  induction S generalizing F with
  | zero => simp [bernE, bitCube, bernW]
  | succ S ih =>
    have hdisj : Disjoint ((bitCube S).image (List.cons true))
        ((bitCube S).image (List.cons false)) := by
      rw [Finset.disjoint_left]
      intro b hb hb'
      simp only [Finset.mem_image] at hb hb'
      obtain ⟨t, -, rfl⟩ := hb
      obtain ⟨t', -, h⟩ := hb'
      simp at h
    simp only [bernE, bitCube]
    rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => List.cons_injective h),
      Finset.sum_image (fun _ _ _ _ h => List.cons_injective h), ih, ih, Finset.mul_sum,
      Finset.mul_sum]
    congr 1 <;>
    · apply Finset.sum_congr rfl
      intro t _
      simp only [bernW, List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false),
        List.count_cons_of_ne (by decide : false ≠ true), pow_succ]
      ring

private lemma bernW_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : List Bool) : 0 ≤ bernW p b :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

private lemma bernE_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : ℕ) (F : List Bool → ℝ)
    (hF : ∀ b, 0 ≤ F b) : 0 ≤ bernE p S F := by
  rw [bernE_eq_sum]
  exact Finset.sum_nonneg fun b _ => mul_nonneg (bernW_nonneg hp0 hp1 b) (hF b)

private lemma sum_enc_le_bernE {ι : Type*} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : ℕ)
    (A : Finset ι) (enc : ι → List Bool)
    (hinj : ∀ x ∈ A, ∀ y ∈ A, enc x = enc y → x = y) (hlen : ∀ a ∈ A, (enc a).length = S)
    (f : ι → ℝ) (g : List Bool → ℝ) (hfg : ∀ a ∈ A, f a ≤ g (enc a)) (hg : ∀ b, 0 ≤ g b) :
    ∑ a ∈ A, bernW p (enc a) * f a ≤ bernE p S g := by
  classical
  rw [bernE_eq_sum]
  calc ∑ a ∈ A, bernW p (enc a) * f a
      ≤ ∑ a ∈ A, bernW p (enc a) * g (enc a) :=
        Finset.sum_le_sum fun a ha =>
          mul_le_mul_of_nonneg_left (hfg a ha) (bernW_nonneg hp0 hp1 _)
    _ = ∑ b ∈ A.image enc, bernW p b * g b := (Finset.sum_image (f := fun b => bernW p b * g b) hinj).symm
    _ ≤ ∑ b ∈ bitCube S, bernW p b * g b := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro b hb
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
          exact mem_bitCube.mpr (hlen a ha)
        · intro b _ _
          exact mul_nonneg (bernW_nonneg hp0 hp1 b) (hg b)

private lemma sum4_enc_le_bernE4 {ι : Type*} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : ℕ)
    (A : Finset ι) (enc : ι → List Bool)
    (hinj : ∀ x ∈ A, ∀ y ∈ A, enc x = enc y → x = y) (hlen : ∀ a ∈ A, (enc a).length = S)
    (F : ι → ι → ι → ι → ℝ) (G : List Bool → List Bool → List Bool → List Bool → ℝ)
    (hFG : ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ a3 ∈ A, ∀ a4 ∈ A,
      F a1 a2 a3 a4 ≤ G (enc a1) (enc a2) (enc a3) (enc a4))
    (hG : ∀ b1 b2 b3 b4, 0 ≤ G b1 b2 b3 b4) :
    ∑ a1 ∈ A, bernW p (enc a1) * ∑ a2 ∈ A, bernW p (enc a2) * ∑ a3 ∈ A, bernW p (enc a3) *
      ∑ a4 ∈ A, bernW p (enc a4) * F a1 a2 a3 a4 ≤ bernE4 p S G := by
  unfold bernE4
  refine sum_enc_le_bernE hp0 hp1 S A enc hinj hlen _ _ (fun a1 h1 => ?_)
    (fun b1 => bernE_nonneg hp0 hp1 S _ fun b2 => bernE_nonneg hp0 hp1 S _ fun b3 =>
      bernE_nonneg hp0 hp1 S _ fun b4 => hG b1 b2 b3 b4)
  refine sum_enc_le_bernE hp0 hp1 S A enc hinj hlen _ _ (fun a2 h2 => ?_)
    (fun b2 => bernE_nonneg hp0 hp1 S _ fun b3 =>
      bernE_nonneg hp0 hp1 S _ fun b4 => hG _ b2 b3 b4)
  refine sum_enc_le_bernE hp0 hp1 S A enc hinj hlen _ _ (fun a3 h3 => ?_)
    (fun b3 => bernE_nonneg hp0 hp1 S _ fun b4 => hG _ _ b3 b4)
  exact sum_enc_le_bernE hp0 hp1 S A enc hinj hlen _ _ (fun a4 h4 => hFG a1 h1 a2 h2 a3 h3 a4 h4)
    (fun b4 => hG _ _ _ b4)

private lemma exists_odd_inverse_three (S : ℕ) (hS : 1 ≤ S) :
    ∃ u : ℤ, Odd u ∧ (2 : ℤ) ^ S ∣ 3 * u - 1 := by
  have hc : IsCoprime (3 : ℤ) (2 ^ S) := IsCoprime.pow_right ⟨1, -1, by norm_num⟩
  obtain ⟨x, y, hxy⟩ := hc
  refine ⟨x, ?_, ⟨-y, by linear_combination hxy⟩⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (2 : ℤ) ^ S = 2 * m := ⟨2 ^ (S - 1), by
    rw [← pow_succ']; congr 1; omega⟩
  rw [hm] at hxy
  rw [Int.odd_iff]
  have : y * (2 * m) = 2 * (y * m) := by ring
  omega

/-- **Collision count for a prescribed integer target.**  For positive words of length `K` and
weight `S`, the number of quadruples with `Q_1 + Q_2 - Q_3 - Q_4 = c`, weighted by the fourth
power of the Bernoulli word weight `p^K (1-p)^{S-K}`, is at most `τ^S`. -/
theorem four_fold_collision_count_bound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K S : ℕ)
    (hS : 1 ≤ S) (A : Finset (List ℕ))
    (hA : ∀ a ∈ A, (∀ v ∈ a, 1 ≤ v) ∧ a.length = K ∧ a.sum = S) (c : ℤ) :
    ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun x =>
        cycQ 3 x.1.1 + cycQ 3 x.1.2 - cycQ 3 x.2.1 - cycQ 3 x.2.2 = c)).card : ℝ)
      * (p ^ K * (1 - p) ^ (S - K)) ^ 4 ≤ carryTau p ^ S := by
  classical
  obtain ⟨u, hu, hu3⟩ := exists_odd_inverse_three S hS
  set W : ℝ := p ^ K * (1 - p) ^ (S - K) with hWdef
  have hW : ∀ a ∈ A, bernW p (encWord a) = W := by
    intro a ha
    obtain ⟨hpos, hlen, hsum⟩ := hA a ha
    have h1 : (encWord a).count true = K := by rw [count_encWord, hlen]
    have h2 : (encWord a).count false = S - K := by
      have := List.count_true_add_count_false (encWord a)
      rw [length_encWord a hpos, hsum] at this
      omega
    simp only [bernW, h1, h2, hWdef]
  have hXQ : ∀ a ∈ A, (2 : ℤ) ^ S ∣ 3 ^ K * carryX u 0 (encWord a) - cycQ 3 a := by
    intro a ha
    obtain ⟨hpos, hlen, hsum⟩ := hA a ha
    have := carryX_bitQ 3 u S hu3 (encWord a) 0
    rwa [count_encWord, hlen, zero_add, bitQ_encWord 3 a hpos] at this
  have h3u : (2 : ℤ) ^ S ∣ 1 - (3 * u) ^ K := by
    have := sub_dvd_pow_sub_pow (3 * u) 1 K
    rw [one_pow] at this
    exact (dvd_sub_comm).mp (dvd_trans hu3 this)
  have hcard : ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun x =>
        cycQ 3 x.1.1 + cycQ 3 x.1.2 - cycQ 3 x.2.1 - cycQ 3 x.2.2 = c)).card : ℝ) * W ^ 4
      = ∑ a1 ∈ A, bernW p (encWord a1) * ∑ a2 ∈ A, bernW p (encWord a2) *
          ∑ a3 ∈ A, bernW p (encWord a3) * ∑ a4 ∈ A, bernW p (encWord a4) *
            (if cycQ 3 a1 + cycQ 3 a2 - cycQ 3 a3 - cycQ 3 a4 = c then (1 : ℝ) else 0) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    simp only [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a1 h1 => Finset.sum_congr rfl fun a2 h2 =>
      Finset.sum_congr rfl fun a3 h3 => Finset.sum_congr rfl fun a4 h4 => ?_
    rw [hW a1 h1, hW a2 h2, hW a3 h3, hW a4 h4]
    push_cast
    ring
  rw [hcard]
  refine le_trans (sum4_enc_le_bernE4 hp0 hp1 S A encWord
    (fun x hx y hy h => encWord_injective x y (hA x hx).1 (hA y hy).1 h)
    (fun a ha => by rw [length_encWord a (hA a ha).1, (hA a ha).2.2])
    _ (fun b1 b2 b3 b4 => if (2 : ℤ) ^ S ∣
        carryX u 0 b1 + carryX u 0 b2 - carryX u 0 b3 - carryX u 0 b4 - u ^ K * c
        then (1 : ℝ) else 0) ?_ ?_) ?_
  · intro a1 h1 a2 h2 a3 h3 a4 h4
    split_ifs with hc hd hd
    · exact le_rfl
    · exfalso
      apply hd
      have e : carryX u 0 (encWord a1) + carryX u 0 (encWord a2) - carryX u 0 (encWord a3)
            - carryX u 0 (encWord a4) - u ^ K * c
          = (carryX u 0 (encWord a1) + carryX u 0 (encWord a2) - carryX u 0 (encWord a3)
              - carryX u 0 (encWord a4)) * (1 - (3 * u) ^ K)
            + u ^ K * ((3 ^ K * carryX u 0 (encWord a1) - cycQ 3 a1)
              + (3 ^ K * carryX u 0 (encWord a2) - cycQ 3 a2)
              - (3 ^ K * carryX u 0 (encWord a3) - cycQ 3 a3)
              - (3 ^ K * carryX u 0 (encWord a4) - cycQ 3 a4)) := by
        rw [← hc, mul_pow]; ring
      rw [e]
      exact dvd_add (Dvd.dvd.mul_left h3u _)
        (Dvd.dvd.mul_left (dvd_sub (dvd_sub (dvd_add (hXQ a1 h1) (hXQ a2 h2)) (hXQ a3 h3))
          (hXQ a4 h4)) _)
    · exact zero_le_one
    · exact le_rfl
  · intro b1 b2 b3 b4
    split_ifs <;> norm_num
  · exact bernoulli_four_fold_carry_bound p hp0 hp1 S _ _ _ _ (carryX_oddTri u hu S 0)
      (carryX_oddTri u hu S 0) (carryX_oddTri u hu S 0) (carryX_oddTri u hu S 0) (u ^ K * c)

/-- **Additive energy modulo `D`.**  If every `Q(a)`, `a ∈ A`, lies in `(0, B)` and
`2 B ≤ Λ D`, the number of quadruples with `D ∣ Q_1 + Q_2 - Q_3 - Q_4` is at most
`2 Λ τ^S / (p^K (1-p)^{S-K})^4`: only `< 2Λ` multiples `ℓ D` can occur. -/
theorem additive_energy_bound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K S : ℕ) (hS : 1 ≤ S)
    (A : Finset (List ℕ)) (hA : ∀ a ∈ A, (∀ v ∈ a, 1 ≤ v) ∧ a.length = K ∧ a.sum = S)
    (D B : ℤ) (hD : 0 < D) (Λ : ℕ) (hQ : ∀ a ∈ A, 0 < cycQ 3 a ∧ cycQ 3 a < B)
    (hΛ : 2 * B ≤ Λ * D) :
    ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun x =>
        D ∣ cycQ 3 x.1.1 + cycQ 3 x.1.2 - cycQ 3 x.2.1 - cycQ 3 x.2.2)).card : ℝ)
      * (p ^ K * (1 - p) ^ (S - K)) ^ 4 ≤ 2 * Λ * carryTau p ^ S := by
  classical
  set W : ℝ := p ^ K * (1 - p) ^ (S - K) with hWdef
  have hW4 : 0 ≤ W ^ 4 := by positivity
  have hτ : 0 ≤ carryTau p ^ S := by unfold carryTau; positivity
  have hsub : ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun x =>
        D ∣ cycQ 3 x.1.1 + cycQ 3 x.1.2 - cycQ 3 x.2.1 - cycQ 3 x.2.2)
      ⊆ (Finset.Ioo (-(Λ : ℤ)) Λ).biUnion (fun ℓ => ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun x =>
        cycQ 3 x.1.1 + cycQ 3 x.1.2 - cycQ 3 x.2.1 - cycQ 3 x.2.2 = D * ℓ)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxm, ℓ, hℓ⟩ := hx
    simp only [Finset.mem_product] at hxm
    have q1 := hQ _ hxm.1.1
    have q2 := hQ _ hxm.1.2
    have q3 := hQ _ hxm.2.1
    have q4 := hQ _ hxm.2.2
    rw [Finset.mem_biUnion]
    refine ⟨ℓ, ?_, Finset.mem_filter.mpr ⟨by simp only [Finset.mem_product]; exact hxm, hℓ⟩⟩
    rw [Finset.mem_Ioo]
    have hlt : D * ℓ < (Λ : ℤ) * D := by rw [← hℓ]; linarith
    have hgt : -((Λ : ℤ) * D) < D * ℓ := by rw [← hℓ]; linarith
    constructor
    · by_contra hcon
      have : ℓ ≤ -(Λ : ℤ) := not_lt.mp hcon
      nlinarith
    · by_contra hcon
      have : (Λ : ℤ) ≤ ℓ := not_lt.mp hcon
      nlinarith
  have hcardle := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hIoo : (Finset.Ioo (-(Λ : ℤ)) Λ).card ≤ 2 * Λ := by
    rw [Int.card_Ioo]; omega
  calc ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun x =>
        D ∣ cycQ 3 x.1.1 + cycQ 3 x.1.2 - cycQ 3 x.2.1 - cycQ 3 x.2.2)).card : ℝ) * W ^ 4
      ≤ (∑ ℓ ∈ Finset.Ioo (-(Λ : ℤ)) Λ, ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun x =>
          cycQ 3 x.1.1 + cycQ 3 x.1.2 - cycQ 3 x.2.1 - cycQ 3 x.2.2 = D * ℓ)).card : ℝ))
          * W ^ 4 := by
        apply mul_le_mul_of_nonneg_right _ hW4
        exact_mod_cast hcardle
    _ = ∑ ℓ ∈ Finset.Ioo (-(Λ : ℤ)) Λ, ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun x =>
          cycQ 3 x.1.1 + cycQ 3 x.1.2 - cycQ 3 x.2.1 - cycQ 3 x.2.2 = D * ℓ)).card : ℝ)
          * W ^ 4 := Finset.sum_mul _ _ _
    _ ≤ ∑ _ℓ ∈ Finset.Ioo (-(Λ : ℤ)) Λ, carryTau p ^ S :=
        Finset.sum_le_sum fun ℓ _ => four_fold_collision_count_bound p hp0 hp1 K S hS A hA _
    _ = (Finset.Ioo (-(Λ : ℤ)) Λ).card * carryTau p ^ S := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * Λ * carryTau p ^ S := by
        apply mul_le_mul_of_nonneg_right _ hτ
        exact_mod_cast hIoo

/-! ### 2.1c Parseval on `ℤ/D` and the `L¹`–`L²`–`L⁴` interpolation -/

/-- The exponential sum `F(t) = ∑_{i ∈ I} e(t g_i / D)` on `ℤ/D`. -/
noncomputable def expSum {ι : Type*} (D : ℕ) [NeZero D] (I : Finset ι) (g : ι → ZMod D)
    (t : ZMod D) : ℂ :=
  ∑ i ∈ I, ZMod.stdAddChar (t * g i)

/-- **Parseval on `ℤ/D`:** `∑_t |F(t)|² = D · #{(i, j) : g_i = g_j}`. -/
theorem expSum_second_moment {ι : Type*} [DecidableEq ι] (D : ℕ) [NeZero D] (I : Finset ι)
    (g : ι → ZMod D) :
    ∑ t : ZMod D, ‖expSum D I g t‖ ^ 2
      = D * (((I ×ˢ I).filter (fun x => g x.1 = g x.2)).card : ℝ) := by
  have h : ∀ t : ZMod D, ((‖expSum D I g t‖ ^ 2 : ℝ) : ℂ)
      = ∑ i ∈ I, ∑ j ∈ I, ZMod.stdAddChar (t * (g i - g j)) := by
    intro t
    push_cast
    rw [← Complex.mul_conj']
    unfold expSum
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1; ring
  have hC : ((∑ t : ZMod D, ‖expSum D I g t‖ ^ 2 : ℝ) : ℂ)
      = ((D * (((I ×ˢ I).filter (fun x => g x.1 = g x.2)).card : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [h]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (ZMod D)))]
    simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar D), ZMod.card, sub_eq_zero]
    rw [← Finset.sum_product']
    push_cast
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  exact_mod_cast hC

/-- **`L¹`–`L²`–`L⁴` interpolation** (Cauchy–Schwarz twice): `(∑ f²)³ ≤ (∑ f)² ∑ f⁴` for `f ≥ 0`,
i.e. `‖f‖₁ ≥ ‖f‖₂³ / ‖f‖₄²`. -/
theorem l1_l2_l4_interpolation {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i ^ 2) ^ 3 ≤ (∑ i ∈ s, f i) ^ 2 * ∑ i ∈ s, f i ^ 4 := by
  set A := ∑ i ∈ s, f i with hA
  set B := ∑ i ∈ s, f i ^ 2 with hB
  set C := ∑ i ∈ s, f i ^ 3 with hC
  set E := ∑ i ∈ s, f i ^ 4 with hE
  have hA0 : 0 ≤ A := Finset.sum_nonneg hf
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => by positivity
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i hi => pow_nonneg (hf i hi) 3
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun i _ => by positivity
  have h1 : B ^ 2 ≤ A * C := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (f i))
      (fun i => Real.sqrt (f i) * f i)
    have e1 : ∑ i ∈ s, Real.sqrt (f i) * (Real.sqrt (f i) * f i) = B := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← mul_assoc, Real.mul_self_sqrt (hf i hi)]; ring
    have e2 : ∑ i ∈ s, Real.sqrt (f i) ^ 2 = A := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Real.sq_sqrt (hf i hi)]
    have e3 : ∑ i ∈ s, (Real.sqrt (f i) * f i) ^ 2 = C := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_pow, Real.sq_sqrt (hf i hi)]; ring
    rwa [e1, e2, e3] at this
  have h2 : C ^ 2 ≤ B * E := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s f (fun i => f i ^ 2)
    have e1 : ∑ i ∈ s, f i * f i ^ 2 = C := by
      apply Finset.sum_congr rfl; intro i _; ring
    have e3 : ∑ i ∈ s, (f i ^ 2) ^ 2 = E := by
      apply Finset.sum_congr rfl; intro i _; ring
    rwa [e1, e3] at this
  rcases hB0.eq_or_lt with hz | hpos
  · rw [← hz]; simp; positivity
  · have h3 : B * B ^ 3 ≤ B * (A ^ 2 * E) := by
      calc B * B ^ 3 = (B ^ 2) ^ 2 := by ring
        _ ≤ (A * C) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = A ^ 2 * C ^ 2 := by ring
        _ ≤ A ^ 2 * (B * E) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = B * (A ^ 2 * E) := by ring
    exact le_of_mul_le_mul_left h3 hpos

/-- **Absolute-Fourier energy barrier (Parseval + interpolation).**  With `N = |I|` and additive
energy `E = #{(i₁,i₂,i₃,i₄) : g₁ + g₂ = g₃ + g₄}`:
`(D N)³ ≤ (∑_t |F(t)|)² · D · E`, i.e. `((1/D) ∑_t |F(t)|)² ≥ N³ / E`. -/
theorem absolute_fourier_energy_barrier {ι : Type*} [DecidableEq ι] (D : ℕ) [NeZero D]
    (I : Finset ι) (g : ι → ZMod D) :
    ((D : ℝ) * I.card) ^ 3 ≤ (∑ t : ZMod D, ‖expSum D I g t‖) ^ 2 *
      ((D : ℝ) * ((((I ×ˢ I) ×ˢ (I ×ˢ I)).filter
        (fun x => g x.1.1 + g x.1.2 = g x.2.1 + g x.2.2)).card : ℝ)) := by
  have h2 := expSum_second_moment D I g
  have h4 : ∑ t : ZMod D, ‖expSum D I g t‖ ^ 4
      = D * ((((I ×ˢ I) ×ˢ (I ×ˢ I)).filter
        (fun x => g x.1.1 + g x.1.2 = g x.2.1 + g x.2.2)).card : ℝ) := by
    rw [← expSum_second_moment D (I ×ˢ I) (fun x => g x.1 + g x.2)]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hsq : expSum D (I ×ˢ I) (fun x => g x.1 + g x.2) t = expSum D I g t ^ 2 := by
      unfold expSum
      rw [sq, Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_add, AddChar.map_add_eq_mul]
    rw [hsq, norm_pow]; ring
  have hN : (I.card : ℝ) ≤ (((I ×ˢ I).filter (fun x => g x.1 = g x.2)).card : ℝ) := by
    have : I.card ≤ ((I ×ˢ I).filter (fun x => g x.1 = g x.2)).card := by
      apply Finset.card_le_card_of_injOn (fun i => (i, i))
      · intro i hi
        have hi' : i ∈ I := hi
        simp [hi']
      · intro i _ j _ h
        exact (Prod.mk.inj h).1
    exact_mod_cast this
  have hint := l1_l2_l4_interpolation Finset.univ (fun t : ZMod D => ‖expSum D I g t‖)
    (fun t _ => norm_nonneg _)
  rw [h2, h4] at hint
  refine le_trans ?_ hint
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul_of_nonneg_left hN (by positivity)

/-! ### 2.1d The explicit and the exponential absolute-Fourier barrier for `q = 3` -/

/-- T13 (`two_log_power_bound_nine_of_two_le`) lower bound for the corridor denominator:
`3^K ≤ K^9 (2^S - 3^K)` whenever `3^K < 2^S`, `K ≥ 2`. -/
theorem corridor_denominator_lower {K S : ℕ} (hK : 2 ≤ K) (h32 : 3 ^ K < 2 ^ S) :
    3 ^ K ≤ K ^ 9 * (2 ^ S - 3 ^ K) := by
  have h2log :=
    Collatz.Theory.EffectiveLinearFormsAndPade.two_log_power_bound_nine_of_two_le S K hK
  have h32R : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by exact_mod_cast h32
  have hpos_log : 0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
    have hl := Real.log_lt_log (by positivity) h32R
    rw [Real.log_pow, Real.log_pow] at hl
    linarith
  rw [abs_of_pos hpos_log] at h2log
  have hratio_eq : Real.exp ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3)
      = (2 : ℝ) ^ S / (3 : ℝ) ^ K := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Real.exp_log (by norm_num)]
  have hexp : 1 + 1 / (K : ℝ) ^ 9 ≤ (2 : ℝ) ^ S / (3 : ℝ) ^ K := by
    calc 1 + 1 / (K : ℝ) ^ 9
        ≤ 1 + ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) := by linarith
      _ ≤ Real.exp ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) := by
          linarith [Real.add_one_le_exp ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3)]
      _ = (2 : ℝ) ^ S / (3 : ℝ) ^ K := hratio_eq
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
  have hK9 : (0 : ℝ) < (K : ℝ) ^ 9 := by positivity
  rw [le_div_iff₀ h3pos] at hexp
  have hR : (3 : ℝ) ^ K ≤ (K : ℝ) ^ 9 * ((2 : ℝ) ^ S - (3 : ℝ) ^ K) := by
    have hmul : (1 + 1 / (K : ℝ) ^ 9) * (3 : ℝ) ^ K
        = (3 : ℝ) ^ K + (3 : ℝ) ^ K / (K : ℝ) ^ 9 := by ring
    have h1 : (3 : ℝ) ^ K / (K : ℝ) ^ 9 ≤ (2 : ℝ) ^ S - (3 : ℝ) ^ K := by linarith
    rw [div_le_iff₀ hK9] at h1
    linarith
  have hcast : ((3 ^ K : ℕ) : ℝ) ≤ ((K ^ 9 * (2 ^ S - 3 ^ K) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub h32.le]
    push_cast
    exact hR
  exact_mod_cast hcast

/-- **Explicit absolute-Fourier barrier (`q = 3`).**  For ANY family `A` of Raney words of length
`K ≥ 2` in the ceiling corridor, any Bernoulli parameter `p ∈ [0, 1]`, `D = 2^S - 3^K`,
`F(t) = ∑_{a ∈ A} e(t Q(a) / D)`:
`|A|³ (p^K (1-p)^{S-K})⁴ ≤ ((1/D) ∑_t |F(t)|)² · 4 K^{10} τ(p)^S`.
The polynomial factor `4 K^{10}` counts the multiples `ℓ D` in `Q_1 + Q_2 - Q_3 - Q_4 = ℓ D`
via the valid Raney bound and T13's `two_log_power_bound_nine_of_two_le`. -/
theorem absolute_fourier_explicit_barrier (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K S : ℕ)
    (hK : 2 ≤ K) (h1 : 3 ^ K < 2 ^ S) (h2 : 2 ^ S < 2 * 3 ^ K) (D : ℕ) [NeZero D]
    (hD : D = 2 ^ S - 3 ^ K) (A : Finset (List ℕ))
    (hA : ∀ a ∈ A, (∀ v ∈ a, 1 ≤ v) ∧ a.length = K ∧ a.sum = S ∧ IsRaney a) :
    (A.card : ℝ) ^ 3 * (p ^ K * (1 - p) ^ (S - K)) ^ 4
      ≤ ((1 / (D : ℝ)) * ∑ t : ZMod D, ‖expSum D A (fun a => ((cycQ 3 a : ℤ) : ZMod D)) t‖) ^ 2
        * (4 * (K : ℝ) ^ 10 * carryTau p ^ S) := by
  classical
  have hDpos : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hDR : (0 : ℝ) < D := by exact_mod_cast hDpos
  have hS : 1 ≤ S := by
    rcases Nat.eq_zero_or_pos S with h | h
    · subst h
      have : 1 < 3 ^ K := Nat.one_lt_pow (by omega) (by norm_num)
      rw [pow_zero] at h1; omega
    · exact h
  have hbar := absolute_fourier_energy_barrier D A (fun a => ((cycQ 3 a : ℤ) : ZMod D))
  have hfilt : ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun x =>
        ((cycQ 3 x.1.1 : ℤ) : ZMod D) + ((cycQ 3 x.1.2 : ℤ) : ZMod D)
          = ((cycQ 3 x.2.1 : ℤ) : ZMod D) + ((cycQ 3 x.2.2 : ℤ) : ZMod D))
      = ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun x =>
        (D : ℤ) ∣ cycQ 3 x.1.1 + cycQ 3 x.1.2 - cycQ 3 x.2.1 - cycQ 3 x.2.2) := by
    apply Finset.filter_congr
    intro x _
    rw [← sub_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    constructor <;> intro h <;> linear_combination h
  rw [hfilt] at hbar
  have hQ : ∀ a ∈ A, 0 < cycQ 3 a ∧ cycQ 3 a < 2 * (K : ℤ) * 3 ^ (K - 1) := by
    intro a ha
    obtain ⟨hpos, hlen, hsum, hR⟩ := hA a ha
    have hne : a ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen; omega
    refine ⟨cycQ_pos (by norm_num) hne, ?_⟩
    have := valid_raney_upper_bound a hne hR (by rw [hsum, hlen]; exact h2)
    rwa [hlen] at this
  have hΛ : 2 * (2 * (K : ℤ) * 3 ^ (K - 1)) ≤ ((2 * K ^ 10 : ℕ) : ℤ) * (D : ℤ) := by
    have hlow := corridor_denominator_lower hK h1
    rw [← hD] at hlow
    have e : 3 ^ K = 3 * 3 ^ (K - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hnat : 2 * (2 * K * 3 ^ (K - 1)) ≤ 2 * K ^ 10 * D := by
      calc 2 * (2 * K * 3 ^ (K - 1)) ≤ 2 * K * (3 * 3 ^ (K - 1)) := by nlinarith [Nat.zero_le (K * 3 ^ (K - 1))]
        _ = 2 * K * 3 ^ K := by rw [e]
        _ ≤ 2 * K * (K ^ 9 * D) := Nat.mul_le_mul_left _ hlow
        _ = 2 * K ^ 10 * D := by ring
    exact_mod_cast hnat
  have henergy := additive_energy_bound p hp0 hp1 K S hS A
    (fun a ha => ⟨(hA a ha).1, (hA a ha).2.1, (hA a ha).2.2.1⟩) (D : ℤ) _ (by exact_mod_cast hDpos)
    (2 * K ^ 10) hQ hΛ
  set M1 : ℝ := ∑ t : ZMod D, ‖expSum D A (fun a => ((cycQ 3 a : ℤ) : ZMod D)) t‖ with hM1
  set E : ℝ := ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun x =>
        (D : ℤ) ∣ cycQ 3 x.1.1 + cycQ 3 x.1.2 - cycQ 3 x.2.1 - cycQ 3 x.2.2)).card : ℝ) with hE
  set W4 : ℝ := (p ^ K * (1 - p) ^ (S - K)) ^ 4 with hW4
  have hW40 : 0 ≤ W4 := by positivity
  have h3 : (A.card : ℝ) ^ 3 ≤ ((1 / (D : ℝ)) * M1) ^ 2 * E := by
    have hD3 : (0 : ℝ) < (D : ℝ) ^ 3 := by positivity
    have : (D : ℝ) ^ 3 * (A.card : ℝ) ^ 3 ≤ (D : ℝ) ^ 3 * (((1 / (D : ℝ)) * M1) ^ 2 * E) := by
      calc (D : ℝ) ^ 3 * (A.card : ℝ) ^ 3 = ((D : ℝ) * A.card) ^ 3 := by ring
        _ ≤ M1 ^ 2 * ((D : ℝ) * E) := hbar
        _ = (D : ℝ) ^ 3 * (((1 / (D : ℝ)) * M1) ^ 2 * E) := by field_simp
    exact le_of_mul_le_mul_left this hD3
  calc (A.card : ℝ) ^ 3 * W4 ≤ (((1 / (D : ℝ)) * M1) ^ 2 * E) * W4 :=
        mul_le_mul_of_nonneg_right h3 hW40
    _ = ((1 / (D : ℝ)) * M1) ^ 2 * (E * W4) := by ring
    _ ≤ ((1 / (D : ℝ)) * M1) ^ 2 * (4 * (K : ℝ) ^ 10 * carryTau p ^ S) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine le_trans henergy (le_of_eq ?_)
        push_cast; ring

/-! #### Binomial mode bound and the corridor numerics -/

private lemma binom_term_step_up {S K k : ℕ} (hk : k < K) (hKS : K ≤ S) :
    S.choose k * K ^ k * (S - K) ^ (S - k)
      ≤ S.choose (k + 1) * K ^ (k + 1) * (S - K) ^ (S - (k + 1)) := by
  have hc : S.choose (k + 1) * (k + 1) = S.choose k * (S - k) := Nat.choose_succ_right_eq S k
  obtain ⟨m, hm⟩ : ∃ m, S - (k + 1) = m := ⟨_, rfl⟩
  have e : S - k = m + 1 := by omega
  have key : (S - K) * (k + 1) ≤ (S - k) * K :=
    (Nat.mul_le_mul_left _ hk).trans (Nat.mul_le_mul_right _ (by omega))
  refine Nat.le_of_mul_le_mul_right (c := k + 1) ?_ (by omega)
  rw [e] at hc key ⊢
  rw [hm]
  calc S.choose k * K ^ k * (S - K) ^ (m + 1) * (k + 1)
      = S.choose k * K ^ k * (S - K) ^ m * ((S - K) * (k + 1)) := by ring
    _ ≤ S.choose k * K ^ k * (S - K) ^ m * ((m + 1) * K) := Nat.mul_le_mul_left _ key
    _ = (S.choose k * (m + 1)) * K ^ (k + 1) * (S - K) ^ m := by ring
    _ = S.choose (k + 1) * K ^ (k + 1) * (S - K) ^ m * (k + 1) := by rw [← hc]; ring

private lemma binom_term_step_down {S K k : ℕ} (hk : K ≤ k) (hkS : k < S) :
    S.choose (k + 1) * K ^ (k + 1) * (S - K) ^ (S - (k + 1))
      ≤ S.choose k * K ^ k * (S - K) ^ (S - k) := by
  have hc : S.choose (k + 1) * (k + 1) = S.choose k * (S - k) := Nat.choose_succ_right_eq S k
  obtain ⟨m, hm⟩ : ∃ m, S - (k + 1) = m := ⟨_, rfl⟩
  have e : S - k = m + 1 := by omega
  have key : (S - k) * K ≤ (S - K) * (k + 1) :=
    (Nat.mul_le_mul_right _ (by omega : S - k ≤ S - K)).trans (Nat.mul_le_mul_left _ (by omega))
  refine Nat.le_of_mul_le_mul_right (c := k + 1) ?_ (by omega)
  rw [e] at hc key ⊢
  rw [hm]
  calc S.choose (k + 1) * K ^ (k + 1) * (S - K) ^ m * (k + 1)
      = (S.choose k * (m + 1)) * K ^ (k + 1) * (S - K) ^ m := by rw [← hc]; ring
    _ = S.choose k * K ^ k * (S - K) ^ m * ((m + 1) * K) := by ring
    _ ≤ S.choose k * K ^ k * (S - K) ^ m * ((S - K) * (k + 1)) := Nat.mul_le_mul_left _ key
    _ = S.choose k * K ^ k * (S - K) ^ (m + 1) * (k + 1) := by ring

/-- **Binomial mode bound:** `S^S ≤ (S + 1) · C(S, K) K^K (S - K)^{S-K}`. -/
theorem binomial_mode_bound {S K : ℕ} (hKS : K ≤ S) :
    S ^ S ≤ (S + 1) * (S.choose K * K ^ K * (S - K) ^ (S - K)) := by
  have hup : ∀ d, d ≤ K → S.choose (K - d) * K ^ (K - d) * (S - K) ^ (S - (K - d))
      ≤ S.choose K * K ^ K * (S - K) ^ (S - K) := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd
      have h := binom_term_step_up (S := S) (K := K) (k := K - (d + 1)) (by omega) hKS
      rw [show K - (d + 1) + 1 = K - d by omega] at h
      exact h.trans (ih (by omega))
  have hdown : ∀ d, K + d ≤ S → S.choose (K + d) * K ^ (K + d) * (S - K) ^ (S - (K + d))
      ≤ S.choose K * K ^ K * (S - K) ^ (S - K) := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd
      have h := binom_term_step_down (S := S) (K := K) (k := K + d) (by omega) (by omega)
      exact h.trans (ih (by omega))
  have hall : ∀ k ∈ Finset.range (S + 1), S.choose k * K ^ k * (S - K) ^ (S - k)
      ≤ S.choose K * K ^ K * (S - K) ^ (S - K) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rcases le_total k K with h | h
    · have := hup (K - k) (by omega)
      rwa [show K - (K - k) = k by omega] at this
    · have := hdown (k - K) (by omega)
      rwa [show K + (k - K) = k by omega] at this
  have hsum : S ^ S = ∑ k ∈ Finset.range (S + 1), S.choose k * K ^ k * (S - K) ^ (S - k) := by
    conv_lhs => rw [show S = K + (S - K) by omega]
    rw [add_pow]
    rw [show K + (S - K) = S by omega]
    apply Finset.sum_congr rfl
    intro k _; rw [Nat.cast_id]; ring
  calc S ^ S = ∑ k ∈ Finset.range (S + 1), S.choose k * K ^ k * (S - K) ^ (S - k) := hsum
    _ ≤ ∑ _k ∈ Finset.range (S + 1), S.choose K * K ^ K * (S - K) ^ (S - K) :=
        Finset.sum_le_sum hall
    _ = (S + 1) * (S.choose K * K ^ K * (S - K) ^ (S - K)) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- A single binomial term is at most the total mass. -/
private lemma binom_single_le_one {S K : ℕ} (hKS : K ≤ S) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (S.choose K : ℝ) * (a ^ K * (1 - a) ^ (S - K)) ≤ 1 := by
  have h := add_pow a (1 - a) S
  rw [show a + (1 - a) = 1 by ring, one_pow] at h
  have hnn : ∀ k ∈ Finset.range (S + 1), 0 ≤ a ^ k * (1 - a) ^ (S - k) * (S.choose k : ℝ) := by
    intro k _
    have : 0 ≤ 1 - a := by linarith
    positivity
  have := Finset.single_le_sum hnn (Finset.mem_range.mpr (by omega : K < S + 1))
  calc (S.choose K : ℝ) * (a ^ K * (1 - a) ^ (S - K))
      = a ^ K * (1 - a) ^ (S - K) * (S.choose K : ℝ) := by ring
    _ ≤ _ := this
    _ = 1 := h.symm

set_option exponentiation.threshold 2000 in
private lemma corridor_ratio_upper {K S : ℕ} (h : 3 ^ K < 2 ^ S) : 1000 * K ≤ 631 * S := by
  by_contra hcon
  push Not at hcon
  have h1 := Nat.pow_lt_pow_left h (n := 1000) (by decide)
  rw [← pow_mul, ← pow_mul] at h1
  have h2 : (2 : ℕ) ^ 1000 < 3 ^ 631 := by decide +kernel
  have h3 : (2 ^ 1000) ^ S ≤ (3 ^ 631) ^ S := Nat.pow_le_pow_left h2.le S
  rw [← pow_mul, ← pow_mul] at h3
  have h4 : 3 ^ (631 * S) ≤ 3 ^ (K * 1000) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 2 ^ (1000 * S) = 2 ^ (S * 1000) := by rw [mul_comm]
  omega

private lemma corridor_ratio_lower {K S : ℕ} (h : 2 ^ S < 2 * 3 ^ K) : 63 * S ≤ 100 * K + 63 := by
  by_contra hcon
  push Not at hcon
  have h1 : (2 ^ S) ^ 100 < (2 * 3 ^ K) ^ 100 := Nat.pow_lt_pow_left h (by norm_num)
  rw [mul_pow, ← pow_mul, ← pow_mul] at h1
  have h2 : (3 : ℕ) ^ 63 < 2 ^ 100 := by decide +kernel
  have h3 : (3 ^ 63) ^ S ≤ (2 ^ 100) ^ S := Nat.pow_le_pow_left h2.le S
  rw [← pow_mul, ← pow_mul] at h3
  have h4 : 3 ^ (K * 100 + 64) ≤ 3 ^ (63 * S) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : (2 : ℕ) ^ 100 < 3 ^ 64 := by decide +kernel
  have h6 : 3 ^ (K * 100 + 64) = 3 ^ (K * 100) * 3 ^ 64 := pow_add _ _ _
  have h7 : 2 ^ (100 * S) = 2 ^ (S * 100) := by rw [mul_comm]
  have h8 : 2 ^ 100 * 3 ^ (K * 100) < 3 ^ (K * 100) * 3 ^ 64 := by
    rw [mul_comm]
    exact Nat.mul_lt_mul_of_pos_left h5 (by positivity)
  omega

private lemma poly_le_exp_eventually (c : ℕ) :
    ∃ S0 : ℕ, ∀ S : ℕ, S0 ≤ S →
      (4 * (S : ℝ) ^ 10 * (S : ℝ) ^ (3 * c) * ((S : ℝ) + 1) ^ 4) ^ 100
        ≤ (37 / 63 : ℝ) ^ 63 * (17 / 16 : ℝ) ^ S := by
  have htend := tendsto_pow_const_div_const_pow_of_one_lt (100 * (14 + 3 * c))
    (r := (17 / 16 : ℝ)) (by norm_num)
  have hε : (0 : ℝ) < (37 / 63) ^ 63 / 64 ^ 100 := by positivity
  obtain ⟨S1, hS1⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 htend).2 _ hε)
  refine ⟨max S1 1, fun S hS => ?_⟩
  have h1 := hS1 S (le_of_max_le_left hS)
  have hSpos : (1 : ℝ) ≤ S := by exact_mod_cast le_of_max_le_right hS
  have hpoly : (4 * (S : ℝ) ^ 10 * (S : ℝ) ^ (3 * c) * ((S : ℝ) + 1) ^ 4) ^ 100
      ≤ 64 ^ 100 * (S : ℝ) ^ (100 * (14 + 3 * c)) := by
    have h2 : ((S : ℝ) + 1) ^ 4 ≤ (2 * S) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    have h3 : 4 * (S : ℝ) ^ 10 * (S : ℝ) ^ (3 * c) * ((S : ℝ) + 1) ^ 4
        ≤ 64 * (S : ℝ) ^ (14 + 3 * c) := by
      calc 4 * (S : ℝ) ^ 10 * (S : ℝ) ^ (3 * c) * ((S : ℝ) + 1) ^ 4
          ≤ 4 * (S : ℝ) ^ 10 * (S : ℝ) ^ (3 * c) * (2 * S) ^ 4 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 64 * (S : ℝ) ^ (14 + 3 * c) := by rw [pow_add]; ring
    calc (4 * (S : ℝ) ^ 10 * (S : ℝ) ^ (3 * c) * ((S : ℝ) + 1) ^ 4) ^ 100
        ≤ (64 * (S : ℝ) ^ (14 + 3 * c)) ^ 100 := pow_le_pow_left₀ (by positivity) h3 100
      _ = 64 ^ 100 * (S : ℝ) ^ (100 * (14 + 3 * c)) := by
          rw [mul_pow, ← pow_mul, mul_comm (14 + 3 * c) 100]
  have h4 : (S : ℝ) ^ (100 * (14 + 3 * c)) < (37 / 63) ^ 63 / 64 ^ 100 * (17 / 16) ^ S := by
    rwa [div_lt_iff₀ (by positivity)] at h1
  calc (4 * (S : ℝ) ^ 10 * (S : ℝ) ^ (3 * c) * ((S : ℝ) + 1) ^ 4) ^ 100
      ≤ 64 ^ 100 * (S : ℝ) ^ (100 * (14 + 3 * c)) := hpoly
    _ ≤ 64 ^ 100 * ((37 / 63) ^ 63 / 64 ^ 100 * (17 / 16) ^ S) :=
        mul_le_mul_of_nonneg_left h4.le (by positivity)
    _ = (37 / 63 : ℝ) ^ 63 * (17 / 16 : ℝ) ^ S := by field_simp

/-- The certified entropy margin at the corridor slope: with `a = 63/100` and
`τ₂ = (1 + (131/500)^4)/2`, `a^63 (1-a)^37 ≥ 17 τ₂^100 = 2^4 · (17/16) · τ₂^100`, i.e. the
exponent `(1 - H₂(p) - log₂(1 + (1-2p)^4))/2 = 0.021638…` exceeds `1/50`. -/
private lemma corridor_entropy_numeric :
    (17 : ℝ) * ((1 + (131 / 500 : ℝ) ^ 4) / 2) ^ 100 ≤ (63 / 100 : ℝ) ^ 63 * (37 / 100 : ℝ) ^ 37 := by
  norm_num

/-- **`absolute_fourier_exponential_barrier` (Moonshot #17, §4).**  For `q = 3`, exponent
`α = 1/50 < 0.021638…`: for every polynomial-loss exponent `c` there is `S₀` such that for all
`K ≥ 2` with `S = ⌈K log₂ 3⌉ ≥ S₀`, and EVERY family `A` of Raney ceiling-corridor words with
`C(S, K) ≤ S^c |A|`, the mean absolute Fourier mass of `F(t) = ∑_{a ∈ A} e(t Q(a)/D)` on `ℤ/D`,
`D = 2^S - 3^K`, satisfies `((1/D) ∑_t |F(t)|)^50 ≥ 2^S`, i.e. `(1/D) ∑_t |F(t)| ≥ 2^{S/50}`. -/
theorem absolute_fourier_exponential_barrier (c : ℕ) :
    ∃ S0 : ℕ, ∀ K S : ℕ, 2 ≤ K → 3 ^ K < 2 ^ S → 2 ^ S < 2 * 3 ^ K → S0 ≤ S →
      ∀ (D : ℕ) [NeZero D], D = 2 ^ S - 3 ^ K →
      ∀ A : Finset (List ℕ),
        (∀ a ∈ A, (∀ v ∈ a, 1 ≤ v) ∧ a.length = K ∧ a.sum = S ∧ IsRaney a) →
        S.choose K ≤ S ^ c * A.card →
        (2 : ℝ) ^ S ≤ ((1 / (D : ℝ)) *
          ∑ t : ZMod D, ‖expSum D A (fun a => ((cycQ 3 a : ℤ) : ZMod D)) t‖) ^ 50 := by
  obtain ⟨S0, hS0⟩ := poly_le_exp_eventually c
  refine ⟨S0, ?_⟩
  intro K S hK h1 h2 hS D _ hD A hA hN
  have hKS : K < S := by
    have h : 2 ^ K < 3 ^ K := Nat.pow_lt_pow_left (by norm_num) (by omega)
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (h.trans h1)
  have hS4 : 4 ≤ S := by
    have h9 : 3 ^ 2 ≤ 3 ^ K := Nat.pow_le_pow_right (by norm_num) hK
    have h8 : 2 ^ 3 < 2 ^ S := by omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h8
    omega
  have hSR : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have hKR : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hKSR : (K : ℝ) < S := by exact_mod_cast hKS
  set p : ℝ := (K : ℝ) / S with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hSR]; exact hKSR.le
  have hbar := absolute_fourier_explicit_barrier p hp0 hp1 K S hK h1 h2 D hD A hA
  set M : ℝ := (1 / (D : ℝ)) *
    ∑ t : ZMod D, ‖expSum D A (fun a => ((cycQ 3 a : ℤ) : ZMod D)) t‖ with hM
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => norm_nonneg _)
  set Wp : ℝ := p ^ K * (1 - p) ^ (S - K) with hWp
  have hWp0 : 0 ≤ Wp := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  -- `Wp = K^K (S-K)^{S-K} / S^S`
  have hWpeq : Wp * (S : ℝ) ^ S = (K : ℝ) ^ K * ((S - K : ℕ) : ℝ) ^ (S - K) := by
    have e1 : 1 - p = ((S - K : ℕ) : ℝ) / S := by
      rw [hp, Nat.cast_sub hKS.le]; field_simp
    rw [hWp, e1, hp, div_pow, div_pow]
    have e2 : (S : ℝ) ^ S = (S : ℝ) ^ K * (S : ℝ) ^ (S - K) := by
      rw [← pow_add]; congr 1; omega
    rw [e2]
    field_simp
  have hC0 : (0 : ℝ) < (S.choose K : ℝ) := by exact_mod_cast Nat.choose_pos hKS.le
  have hmode : 1 ≤ ((S : ℝ) + 1) * ((S.choose K : ℝ) * Wp) := by
    have hm := binomial_mode_bound hKS.le
    have hmR : (S : ℝ) ^ S ≤ ((S : ℝ) + 1) * ((S.choose K : ℝ) * (K : ℝ) ^ K
        * ((S - K : ℕ) : ℝ) ^ (S - K)) := by exact_mod_cast hm
    have hSS : (0 : ℝ) < (S : ℝ) ^ S := by positivity
    have : (1 : ℝ) * (S : ℝ) ^ S ≤ (((S : ℝ) + 1) * ((S.choose K : ℝ) * Wp)) * (S : ℝ) ^ S := by
      calc (1 : ℝ) * (S : ℝ) ^ S = (S : ℝ) ^ S := one_mul _
        _ ≤ ((S : ℝ) + 1) * ((S.choose K : ℝ) * (K : ℝ) ^ K
            * ((S - K : ℕ) : ℝ) ^ (S - K)) := hmR
        _ = (((S : ℝ) + 1) * ((S.choose K : ℝ) * Wp)) * (S : ℝ) ^ S := by
            rw [mul_assoc (S.choose K : ℝ), ← hWpeq]; ring
    exact le_of_mul_le_mul_right this hSS
  set Wa : ℝ := (63 / 100 : ℝ) ^ K * (1 - 63 / 100 : ℝ) ^ (S - K) with hWa
  have hWa0 : 0 ≤ Wa := by rw [hWa]; positivity
  have hsingle : (S.choose K : ℝ) * Wa ≤ 1 :=
    binom_single_le_one hKS.le (by norm_num) (by norm_num)
  have hWaWp : Wa ≤ ((S : ℝ) + 1) * Wp := by
    have : (S.choose K : ℝ) * Wa ≤ (S.choose K : ℝ) * (((S : ℝ) + 1) * Wp) := by
      calc (S.choose K : ℝ) * Wa ≤ 1 := hsingle
        _ ≤ ((S : ℝ) + 1) * ((S.choose K : ℝ) * Wp) := hmode
        _ = (S.choose K : ℝ) * (((S : ℝ) + 1) * Wp) := by ring
    exact le_of_mul_le_mul_left this hC0
  have hNR : (S.choose K : ℝ) ≤ (S : ℝ) ^ c * (A.card : ℝ) := by exact_mod_cast hN
  set Y : ℝ := ((S : ℝ) + 1) * (S : ℝ) ^ c with hY
  have hY0 : 0 ≤ Y := by positivity
  have hYX : 1 ≤ Y * ((A.card : ℝ) * Wp) := by
    calc (1 : ℝ) ≤ ((S : ℝ) + 1) * ((S.choose K : ℝ) * Wp) := hmode
      _ ≤ ((S : ℝ) + 1) * (((S : ℝ) ^ c * (A.card : ℝ)) * Wp) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hNR hWp0
      _ = Y * ((A.card : ℝ) * Wp) := by rw [hY]; ring
  have hYX3 : 1 ≤ (Y * ((A.card : ℝ) * Wp)) ^ 3 := one_le_pow₀ hYX
  -- τ(p) ≤ τ₂
  have hupper := corridor_ratio_upper h1
  have hlower := corridor_ratio_lower h2
  have hp_hi : p ≤ 631 / 1000 := by
    rw [hp, div_le_iff₀ hSR]
    have : (1000 : ℝ) * K ≤ 631 * S := by exact_mod_cast hupper
    linarith
  have hp_lo : 369 / 1000 ≤ p := by
    rw [hp, le_div_iff₀ hSR]
    have h63 : (63 : ℝ) * S ≤ 100 * K + 63 := by exact_mod_cast hlower
    have hS4R : (4 : ℝ) ≤ S := by exact_mod_cast hS4
    linarith
  set τ2 : ℝ := (1 + (131 / 500 : ℝ) ^ 4) / 2 with hτ2
  have hτ20 : 0 < τ2 := by rw [hτ2]; positivity
  have hτ : carryTau p ≤ τ2 := by
    unfold carryTau
    have habs : |1 - 2 * p| ≤ 131 / 500 := by rw [abs_le]; constructor <;> linarith
    have h4 : (1 - 2 * p) ^ 4 ≤ (131 / 500 : ℝ) ^ 4 := by
      have : (1 - 2 * p) ^ 4 = |1 - 2 * p| ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      rw [this]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 4
    rw [hτ2]; linarith
  have hτp0 : 0 ≤ carryTau p := by unfold carryTau; positivity
  have hτS : carryTau p ^ S ≤ τ2 ^ S := pow_le_pow_left₀ hτp0 hτ S
  -- `Wa ≤ P₁ τ₂^S M²`
  set P1 : ℝ := 4 * (S : ℝ) ^ 10 * (S : ℝ) ^ (3 * c) * ((S : ℝ) + 1) ^ 4 with hP1
  have hKle : (K : ℝ) ^ 10 ≤ (S : ℝ) ^ 10 := pow_le_pow_left₀ hKR.le hKSR.le 10
  have hmain : Wa ≤ P1 * τ2 ^ S * M ^ 2 := by
    calc Wa ≤ ((S : ℝ) + 1) * Wp := hWaWp
      _ ≤ ((S : ℝ) + 1) * (Wp * (Y * ((A.card : ℝ) * Wp)) ^ 3) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_mul_of_one_le_right hWp0 hYX3
      _ = ((S : ℝ) + 1) * Y ^ 3 * ((A.card : ℝ) ^ 3 * Wp ^ 4) := by ring
      _ ≤ ((S : ℝ) + 1) * Y ^ 3 * (M ^ 2 * (4 * (K : ℝ) ^ 10 * carryTau p ^ S)) :=
          mul_le_mul_of_nonneg_left hbar (by positivity)
      _ ≤ ((S : ℝ) + 1) * Y ^ 3 * (M ^ 2 * (4 * (S : ℝ) ^ 10 * τ2 ^ S)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hKle (by norm_num)) hτS
            (pow_nonneg hτp0 S) (by positivity)
      _ = P1 * τ2 ^ S * M ^ 2 := by rw [hP1, hY, mul_pow, ← pow_mul, mul_comm c 3]; ring
  -- `Wa^100 ≥ (17 τ₂^100)^S (37/63)^63`
  have hWa100 : (17 * τ2 ^ 100) ^ S * (37 / 63 : ℝ) ^ 63 ≤ Wa ^ 100 := by
    have hnum : (17 * τ2 ^ 100) ^ S ≤ ((63 / 100 : ℝ) ^ 63 * (37 / 100 : ℝ) ^ 37) ^ S :=
      pow_le_pow_left₀ (by positivity) corridor_entropy_numeric S
    have hWaeq : Wa ^ 100 = (63 / 37 : ℝ) ^ (K * 100) * (37 / 100 : ℝ) ^ (S * 100) := by
      rw [hWa, show (1 - 63 / 100 : ℝ) = 37 / 100 by norm_num,
        show (63 / 100 : ℝ) = 63 / 37 * (37 / 100) by norm_num, mul_pow, mul_pow, mul_pow,
        ← pow_mul, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add,
        show K * 100 + (S - K) * 100 = S * 100 by omega]
    have hrhs : ((63 / 100 : ℝ) ^ 63 * (37 / 100 : ℝ) ^ 37) ^ S
        = (63 / 37 : ℝ) ^ (63 * S) * (37 / 100 : ℝ) ^ (S * 100) := by
      have e : (63 / 100 : ℝ) ^ 63 * (37 / 100 : ℝ) ^ 37
          = (63 / 37 : ℝ) ^ 63 * (37 / 100 : ℝ) ^ 100 := by
        rw [show (63 / 100 : ℝ) = 63 / 37 * (37 / 100) by norm_num, mul_pow, mul_assoc, ← pow_add]
      rw [e, mul_pow, ← pow_mul, ← pow_mul, mul_comm 100 S]
    have hρ : (63 / 37 : ℝ) ^ (63 * S) ≤ (63 / 37 : ℝ) ^ (K * 100 + 63) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hc0 : (37 / 63 : ℝ) ^ 63 * (63 / 37 : ℝ) ^ 63 = 1 := by
      rw [← mul_pow]; norm_num
    calc (17 * τ2 ^ 100) ^ S * (37 / 63 : ℝ) ^ 63
        ≤ ((63 / 100 : ℝ) ^ 63 * (37 / 100 : ℝ) ^ 37) ^ S * (37 / 63 : ℝ) ^ 63 :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = (63 / 37 : ℝ) ^ (63 * S) * (37 / 100 : ℝ) ^ (S * 100) * (37 / 63 : ℝ) ^ 63 := by
          rw [hrhs]
      _ ≤ (63 / 37 : ℝ) ^ (K * 100 + 63) * (37 / 100 : ℝ) ^ (S * 100) * (37 / 63 : ℝ) ^ 63 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hρ (by positivity)
      _ = Wa ^ 100 * ((37 / 63 : ℝ) ^ 63 * (63 / 37 : ℝ) ^ 63) := by rw [hWaeq, pow_add]; ring
      _ = Wa ^ 100 := by rw [hc0, mul_one]
  have hpow : Wa ^ 100 ≤ (P1 * τ2 ^ S * M ^ 2) ^ 100 := pow_le_pow_left₀ hWa0 hmain 100
  have hP1 := hS0 S hS
  have hτ100 : (0 : ℝ) < τ2 ^ (S * 100) := by positivity
  have gen1 : ∀ a t m : ℝ, (a * t ^ S * m ^ 2) ^ 100 = (a ^ 100 * m ^ 200) * t ^ (S * 100) := by
    intro a t m
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
  have gen2 : ∀ t c0 : ℝ, ((17 : ℝ) ^ S * c0) * t ^ (S * 100) = (17 * t ^ 100) ^ S * c0 := by
    intro t c0
    rw [mul_pow, ← pow_mul, mul_comm 100 S]; ring
  have h17 : (17 : ℝ) ^ S * (37 / 63 : ℝ) ^ 63 ≤ P1 ^ 100 * M ^ 200 := by
    have : ((17 : ℝ) ^ S * (37 / 63 : ℝ) ^ 63) * τ2 ^ (S * 100)
        ≤ (P1 ^ 100 * M ^ 200) * τ2 ^ (S * 100) := by
      calc ((17 : ℝ) ^ S * (37 / 63 : ℝ) ^ 63) * τ2 ^ (S * 100)
          = (17 * τ2 ^ 100) ^ S * (37 / 63 : ℝ) ^ 63 := gen2 _ _
        _ ≤ Wa ^ 100 := hWa100
        _ ≤ (P1 * τ2 ^ S * M ^ 2) ^ 100 := hpow
        _ = (P1 ^ 100 * M ^ 200) * τ2 ^ (S * 100) := gen1 _ _ _
    exact le_of_mul_le_mul_right this hτ100
  have h16 : (16 : ℝ) ^ S ≤ M ^ 200 := by
    have hc0 : (0 : ℝ) < (37 / 63 : ℝ) ^ 63 * (17 / 16 : ℝ) ^ S := by positivity
    have : ((37 / 63 : ℝ) ^ 63 * (17 / 16 : ℝ) ^ S) * (16 : ℝ) ^ S
        ≤ ((37 / 63 : ℝ) ^ 63 * (17 / 16 : ℝ) ^ S) * M ^ 200 := by
      calc ((37 / 63 : ℝ) ^ 63 * (17 / 16 : ℝ) ^ S) * (16 : ℝ) ^ S
          = (17 : ℝ) ^ S * (37 / 63 : ℝ) ^ 63 := by
            rw [mul_assoc, ← mul_pow, show (17 / 16 : ℝ) * 16 = 17 by norm_num, mul_comm]
        _ ≤ P1 ^ 100 * M ^ 200 := h17
        _ ≤ ((37 / 63 : ℝ) ^ 63 * (17 / 16 : ℝ) ^ S) * M ^ 200 :=
            mul_le_mul_of_nonneg_right hP1 (by positivity)
    exact le_of_mul_le_mul_left this hc0
  have hfin : ((2 : ℝ) ^ S) ^ 4 ≤ (M ^ 50) ^ 4 := by
    calc ((2 : ℝ) ^ S) ^ 4 = (16 : ℝ) ^ S := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ M ^ 200 := h16
      _ = (M ^ 50) ^ 4 := by rw [← pow_mul]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hfin


/-! ## Pillar 2.2 — switch-carry block equidistribution (growing CRT moduli)

For a modulus `m` coprime to `6` put `g = 4/3 ∈ ℤ/m`.  A `10/01` switch at index `j` of a
valuation word changes `Q` by `u g^j` for a fixed unit `u`, so the residues of `Q` over a switch
family are the subset sums of the geometric orbit `g^j`.  The centered residues `x_j` of `t g^j`
obey the carry equation `3 x_{j+1} - 4 x_j = m c_j` with `c_j ∈ {-3, …, 3}`; a nonzero carry forces
`max(|x_j|, |x_{j+1}|) ≥ m/7` and hence a phase factor `≤ cos(π/7)`.  Carry vectors of length
`L ≥ log₄ m` determine the frequency `t`, which gives the block moment bound and the covering. -/

section SwitchCarry

variable {m : ℕ} [NeZero m]

/-- The normalised switch phase factor `|1 + e(y/m)| / 2 = |cos(π y / m)|` on `ℤ/m`. -/
noncomputable def switchPhase (y : ZMod m) : ℝ := ‖(1 : ℂ) + ZMod.stdAddChar y‖ / 2

private lemma switchPhase_nonneg (y : ZMod m) : 0 ≤ switchPhase y := by
  unfold switchPhase; positivity

private lemma switchPhase_le_one (y : ZMod m) : switchPhase y ≤ 1 := by
  unfold switchPhase
  have h : ‖(1 : ℂ) + ZMod.stdAddChar y‖ ≤ ‖(1 : ℂ)‖ + ‖(ZMod.stdAddChar y : ℂ)‖ :=
    norm_add_le _ _
  rw [norm_one, AddChar.norm_apply] at h
  linarith

private lemma switchPhase_sq (y : ZMod m) :
    switchPhase y ^ 2 = Real.cos (Real.pi * (y.valMinAbs : ℝ) / m) ^ 2 := by
  have hy : (ZMod.stdAddChar y : ℂ)
      = Complex.exp (((2 * (Real.pi * (y.valMinAbs : ℝ) / m) : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← ZMod.coe_valMinAbs y]
    rw [ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  unfold switchPhase
  rw [div_pow, Complex.sq_norm, hy, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_im, mul_zero,
    mul_one, sub_zero, add_zero, zero_add]
  rw [Real.cos_sq (Real.pi * (y.valMinAbs : ℝ) / m)]
  have h := Real.sin_sq_add_cos_sq (2 * (Real.pi * (y.valMinAbs : ℝ) / m))
  linear_combination (1 / 4 : ℝ) * h

/-- **Phase bound `ρ = cos(π/7)`.**  If the centered residue of `y` has `|y| ≥ m/7`, then
`|1 + e(y/m)|/2 ≤ cos(π/7)`. -/
theorem switch_carry_phase_bound (y : ZMod m) (hbig : (m : ℤ) ≤ 7 * |y.valMinAbs|) :
    switchPhase y ≤ Real.cos (Real.pi / 7) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hIoc := ZMod.valMinAbs_mem_Ioc y
  have h2 : 2 * |y.valMinAbs| ≤ (m : ℤ) := by
    rcases abs_cases y.valMinAbs with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [hIoc.2]
    · rw [h]; linarith [hIoc.1]
  have hXc : |(y.valMinAbs : ℝ)| = ((|y.valMinAbs| : ℤ) : ℝ) := by rw [Int.cast_abs]
  have hb1 : (m : ℝ) ≤ 7 * |(y.valMinAbs : ℝ)| := by rw [hXc]; exact_mod_cast hbig
  have hb2 : 2 * |(y.valMinAbs : ℝ)| ≤ m := by rw [hXc]; exact_mod_cast h2
  have hcos : Real.cos (Real.pi * (y.valMinAbs : ℝ) / m)
      = Real.cos (Real.pi * |(y.valMinAbs : ℝ)| / m) := by
    rw [← Real.cos_abs (Real.pi * (y.valMinAbs : ℝ) / m), abs_div, abs_mul,
      abs_of_pos Real.pi_pos, abs_of_pos hm]
  have ha1 : Real.pi / 7 ≤ Real.pi * |(y.valMinAbs : ℝ)| / m := by
    rw [div_le_div_iff₀ (by norm_num) hm]
    nlinarith [Real.pi_pos]
  have ha2 : Real.pi * |(y.valMinAbs : ℝ)| / m ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hm (by norm_num)]
    nlinarith [Real.pi_pos]
  have hc0 : 0 ≤ Real.cos (Real.pi * |(y.valMinAbs : ℝ)| / m) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by have := Real.pi_pos; have : 0 ≤ Real.pi * |(y.valMinAbs : ℝ)| / m := by positivity
          linarith) ha2
  have hsq := switchPhase_sq y
  rw [hcos] at hsq
  have heq : switchPhase y = Real.cos (Real.pi * |(y.valMinAbs : ℝ)| / m) :=
    (sq_eq_sq₀ (switchPhase_nonneg y) hc0).mp hsq
  rw [heq]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) ha1

/-- `cos(π/7)² ≤ cos(π/8)² = (2 + √2)/4 ≤ 6/7`. -/
theorem cos_pi_div_seven_sq_le : Real.cos (Real.pi / 7) ^ 2 ≤ 6 / 7 := by
  have h1 : Real.cos (Real.pi / 7) ≤ Real.cos (Real.pi / 8) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have h0 : 0 ≤ Real.cos (Real.pi / 7) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have h8 : Real.cos (Real.pi / 8) ^ 2 = (2 + √2) / 4 := by
    rw [Real.cos_pi_div_eight, div_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hs : √2 ≤ 10 / 7 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  calc Real.cos (Real.pi / 7) ^ 2 ≤ Real.cos (Real.pi / 8) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = (2 + √2) / 4 := h8
    _ ≤ 6 / 7 := by linarith

/-- Centered residue `x_j ∈ (-m/2, m/2]` of `t g^j`. -/
def carryRes (g t : ZMod m) (j : ℕ) : ℤ := (t * g ^ j).valMinAbs

/-- The carry digit `c_j = (3 x_{j+1} - 4 x_j)/m`. -/
def carryDigit (g t : ZMod m) (j : ℕ) : ℤ :=
  (3 * carryRes g t (j + 1) - 4 * carryRes g t j) / m

/-- **Carry equation.**  With `3 g = 4` in `ℤ/m`: `3 x_{j+1} - 4 x_j = m c_j`, `c_j ∈ {-3, …, 3}`. -/
theorem switch_carry_equation (g : ZMod m) (hg : 3 * g = 4) (t : ZMod m) (j : ℕ) :
    3 * carryRes g t (j + 1) - 4 * carryRes g t j = m * carryDigit g t j ∧
    -3 ≤ carryDigit g t j ∧ carryDigit g t j ≤ 3 := by
  have hdvd : (m : ℤ) ∣ 3 * carryRes g t (j + 1) - 4 * carryRes g t j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [carryRes, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, ZMod.coe_valMinAbs, pow_succ]
    linear_combination (t * g ^ j) * hg
  have heq : 3 * carryRes g t (j + 1) - 4 * carryRes g t j = m * carryDigit g t j :=
    (Int.mul_ediv_cancel' hdvd).symm
  have hm : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have b1 : -(m : ℤ) < carryRes g t (j + 1) * 2 ∧ carryRes g t (j + 1) * 2 ≤ m :=
    ZMod.valMinAbs_mem_Ioc _
  have b2 : -(m : ℤ) < carryRes g t j * 2 ∧ carryRes g t j * 2 ≤ m := ZMod.valMinAbs_mem_Ioc _
  refine ⟨heq, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have : (m : ℤ) * carryDigit g t j ≤ m * (-4) := mul_le_mul_of_nonneg_left (by omega) hm.le
    linarith [b1.1, b2.2]
  · by_contra hc
    push Not at hc
    have : (m : ℤ) * 4 ≤ m * carryDigit g t j := mul_le_mul_of_nonneg_left (by omega) hm.le
    linarith [b1.2, b2.1]

/-- **`|a_j| ≥ 1/7`.**  A nonzero carry forces `max(|x_j|, |x_{j+1}|) ≥ m/7`. -/
theorem switch_carry_nonzero_seventh (g : ZMod m) (hg : 3 * g = 4) (t : ZMod m) (j : ℕ)
    (hc : carryDigit g t j ≠ 0) :
    (m : ℤ) ≤ 7 * |carryRes g t j| ∨ (m : ℤ) ≤ 7 * |carryRes g t (j + 1)| := by
  have heq := (switch_carry_equation g hg t j).1
  have hm : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have a1 := le_abs_self (carryRes g t j)
  have a2 := neg_abs_le (carryRes g t j)
  have a3 := le_abs_self (carryRes g t (j + 1))
  have a4 := neg_abs_le (carryRes g t (j + 1))
  rcases lt_or_gt_of_ne hc with h | h
  · have : (m : ℤ) * carryDigit g t j ≤ m * (-1) := mul_le_mul_of_nonneg_left (by omega) hm.le
    linarith
  · have : (m : ℤ) * 1 ≤ m * carryDigit g t j := mul_le_mul_of_nonneg_left (by omega) hm.le
    linarith

omit [NeZero m] in
private lemma carryDigit_zero (g : ZMod m) (j : ℕ) : carryDigit g (0 : ZMod m) j = 0 := by
  simp [carryDigit, carryRes]

/-- **Carry vectors determine the frequency.**  If `m ≤ 4^L`, two frequencies with the same carry
digits `c_0, …, c_{L-1}` coincide. -/
theorem carry_vector_injective (g : ZMod m) (hg : 3 * g = 4) (L : ℕ) (hm : m ≤ 4 ^ L)
    (t₁ t₂ : ZMod m) (h : ∀ j < L, carryDigit g t₁ j = carryDigit g t₂ j) : t₁ = t₂ := by
  have hstep : ∀ j < L, 3 * (carryRes g t₁ (j + 1) - carryRes g t₂ (j + 1))
      = 4 * (carryRes g t₁ j - carryRes g t₂ j) := by
    intro j hj
    have e1 := (switch_carry_equation g hg t₁ j).1
    have e2 := (switch_carry_equation g hg t₂ j).1
    rw [h j hj] at e1
    linarith
  have hpow : ∀ j ≤ L, 3 ^ j * (carryRes g t₁ j - carryRes g t₂ j)
      = 4 ^ j * (carryRes g t₁ 0 - carryRes g t₂ 0) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := hstep j (by omega)
      have h2 := ih (by omega)
      rw [pow_succ, pow_succ]
      linear_combination (3 : ℤ) ^ j * h1 + 4 * h2
  have hL := hpow L le_rfl
  have b1 : -(m : ℤ) < carryRes g t₁ L * 2 ∧ carryRes g t₁ L * 2 ≤ m := ZMod.valMinAbs_mem_Ioc _
  have b2 : -(m : ℤ) < carryRes g t₂ L * 2 ∧ carryRes g t₂ L * 2 ≤ m := ZMod.valMinAbs_mem_Ioc _
  have hm4 : (m : ℤ) ≤ 4 ^ L := by exact_mod_cast hm
  have h4pos : (0 : ℤ) < 4 ^ L := by positivity
  have h3pos : (0 : ℤ) < 3 ^ L := by positivity
  have hzero : carryRes g t₁ 0 - carryRes g t₂ 0 = 0 := by
    by_contra hne
    have hcop : IsCoprime ((3 : ℤ) ^ L) ((4 : ℤ) ^ L) := IsCoprime.pow ⟨-1, 1, by norm_num⟩
    have hdvd : (3 : ℤ) ^ L ∣ carryRes g t₁ 0 - carryRes g t₂ 0 :=
      hcop.dvd_of_dvd_mul_left (Dvd.intro _ hL)
    obtain ⟨z, hz⟩ := hdvd
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hne (by rw [hz, mul_zero])
    have hyLz : carryRes g t₁ L - carryRes g t₂ L = 4 ^ L * z := by
      have : (3 : ℤ) ^ L * (carryRes g t₁ L - carryRes g t₂ L) = 3 ^ L * (4 ^ L * z) := by
        rw [hL, hz]; ring
      exact mul_left_cancel₀ h3pos.ne' this
    rcases lt_or_gt_of_ne hz0 with hlt | hgt
    · have : (4 : ℤ) ^ L * z ≤ 4 ^ L * (-1) := mul_le_mul_of_nonneg_left (by omega) h4pos.le
      linarith [b1.1, b2.2]
    · have : (4 : ℤ) ^ L * 1 ≤ 4 ^ L * z := mul_le_mul_of_nonneg_left (by omega) h4pos.le
      linarith [b1.2, b2.1]
  have h0 : carryRes g t₁ 0 = carryRes g t₂ 0 := by linarith
  have := congrArg (Int.cast : ℤ → ZMod m) h0
  simpa [carryRes] using this

/-- Block phase product over a window of `L + 1` consecutive orbit points. -/
noncomputable def blockPhase (g : ZMod m) (L : ℕ) (t : ZMod m) : ℝ :=
  ∏ i ∈ Finset.range (L + 1), switchPhase (t * g ^ i)

private lemma blockPhase_nonneg (g : ZMod m) (L : ℕ) (t : ZMod m) : 0 ≤ blockPhase g L t :=
  Finset.prod_nonneg fun _ _ => switchPhase_nonneg _

private noncomputable def carryWeight (k : ℕ) (c : ℤ) : ℝ := if c = 0 then 1 else (6 / 7) ^ k

private lemma carryWeight_nonneg (k : ℕ) (c : ℤ) : 0 ≤ carryWeight k c := by
  unfold carryWeight; split_ifs <;> positivity

private lemma pair_phase_bound (g : ZMod m) (hg : 3 * g = 4) (k : ℕ) (t : ZMod m) (j : ℕ) :
    (switchPhase (t * g ^ j) * switchPhase (t * g ^ (j + 1))) ^ (2 * k)
      ≤ carryWeight k (carryDigit g t j) := by
  have a0 := switchPhase_nonneg (t * g ^ j)
  have a1 := switchPhase_le_one (t * g ^ j)
  have b0 := switchPhase_nonneg (t * g ^ (j + 1))
  have b1 := switchPhase_le_one (t * g ^ (j + 1))
  have ha2 : switchPhase (t * g ^ j) ^ 2 ≤ 1 := pow_le_one₀ a0 a1
  have hb2 : switchPhase (t * g ^ (j + 1)) ^ 2 ≤ 1 := pow_le_one₀ b0 b1
  unfold carryWeight
  split_ifs with hc
  · exact pow_le_one₀ (mul_nonneg a0 b0) (by nlinarith)
  · rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_pow]
    rcases switch_carry_nonzero_seventh g hg t j hc with h | h
    · have hρ : switchPhase (t * g ^ j) ^ 2 ≤ 6 / 7 :=
        le_trans (pow_le_pow_left₀ a0 (switch_carry_phase_bound _ h) 2) cos_pi_div_seven_sq_le
      calc switchPhase (t * g ^ j) ^ 2 * switchPhase (t * g ^ (j + 1)) ^ 2
          ≤ 6 / 7 * 1 := mul_le_mul hρ hb2 (by positivity) (by norm_num)
        _ = 6 / 7 := mul_one _
    · have hρ : switchPhase (t * g ^ (j + 1)) ^ 2 ≤ 6 / 7 :=
        le_trans (pow_le_pow_left₀ b0 (switch_carry_phase_bound _ h) 2) cos_pi_div_seven_sq_le
      calc switchPhase (t * g ^ j) ^ 2 * switchPhase (t * g ^ (j + 1)) ^ 2
          ≤ 1 * (6 / 7) := mul_le_mul ha2 hρ (by positivity) (by norm_num)
        _ = 6 / 7 := one_mul _

private lemma blockPhase_sq_le (g : ZMod m) (L : ℕ) (t : ZMod m) :
    blockPhase g L t ^ 2
      ≤ ∏ j ∈ Finset.range L, (switchPhase (t * g ^ j) * switchPhase (t * g ^ (j + 1))) := by
  rw [Finset.prod_mul_distrib, sq]
  have hA : blockPhase g L t ≤ ∏ j ∈ Finset.range L, switchPhase (t * g ^ j) := by
    unfold blockPhase
    rw [Finset.prod_range_succ]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => switchPhase_nonneg _)
      (switchPhase_le_one _)
  have hB : blockPhase g L t ≤ ∏ j ∈ Finset.range L, switchPhase (t * g ^ (j + 1)) := by
    unfold blockPhase
    rw [Finset.prod_range_succ']
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => switchPhase_nonneg _)
      (switchPhase_le_one _)
  exact mul_le_mul hA hB (blockPhase_nonneg g L t)
    (Finset.prod_nonneg fun _ _ => switchPhase_nonneg _)

private lemma blockPhase_pow_le (g : ZMod m) (hg : 3 * g = 4) (L k : ℕ) (t : ZMod m) :
    blockPhase g L t ^ (4 * k) ≤ ∏ j : Fin L, carryWeight k (carryDigit g t j) := by
  rw [← Finset.prod_range (fun j => carryWeight k (carryDigit g t j))]
  calc blockPhase g L t ^ (4 * k) = (blockPhase g L t ^ 2) ^ (2 * k) := by
        rw [← pow_mul]; congr 1; omega
    _ ≤ (∏ j ∈ Finset.range L,
          (switchPhase (t * g ^ j) * switchPhase (t * g ^ (j + 1)))) ^ (2 * k) :=
        pow_le_pow_left₀ (by positivity) (blockPhase_sq_le g L t) _
    _ = ∏ j ∈ Finset.range L,
          (switchPhase (t * g ^ j) * switchPhase (t * g ^ (j + 1))) ^ (2 * k) :=
        (Finset.prod_pow (Finset.range L) (2 * k)
          (fun j => switchPhase (t * g ^ j) * switchPhase (t * g ^ (j + 1)))).symm
    _ ≤ ∏ j ∈ Finset.range L, carryWeight k (carryDigit g t j) :=
        Finset.prod_le_prod₀ (fun j _ => by
          have := switchPhase_nonneg (t * g ^ j)
          have := switchPhase_nonneg (t * g ^ (j + 1))
          positivity) (fun j _ => pair_phase_bound g hg k t j)

private lemma carryWeight_sum (k : ℕ) :
    ∑ c ∈ Finset.Icc (-3 : ℤ) 3, carryWeight k c = 1 + 6 * (6 / 7 : ℝ) ^ k := by
  have h : Finset.Icc (-3 : ℤ) 3 = {-3, -2, -1, 0, 1, 2, 3} := by decide
  rw [h]
  simp [carryWeight]
  ring

/-- **Block moment bound.**  With `m ≤ 4^L`, the `4k`-th moment of the block phase over nonzero
frequencies is at most `(1 + 6 (6/7)^k)^L - 1` (carry vectors are injective, and each nonzero
carry contributes a factor `cos(π/7)^{2k} ≤ (6/7)^k`). -/
theorem block_phase_moment_bound (g : ZMod m) (hg : 3 * g = 4) (L k : ℕ) (hm : m ≤ 4 ^ L) :
    ∑ t ∈ (Finset.univ : Finset (ZMod m)).erase 0, blockPhase g L t ^ (4 * k)
      ≤ (1 + 6 * (6 / 7 : ℝ) ^ k) ^ L - 1 := by
  classical
  have hinj : Function.Injective (fun (t : ZMod m) (j : Fin L) => carryDigit g t j) := by
    intro t₁ t₂ h
    apply carry_vector_injective g hg L hm
    intro j hj
    exact congrFun h ⟨j, hj⟩
  have hcv0 : (fun j : Fin L => carryDigit g (0 : ZMod m) j) = 0 := by
    funext j; simp [carryDigit_zero]
  set B : Finset (Fin L → ℤ) := Fintype.piFinset (fun _ : Fin L => Finset.Icc (-3 : ℤ) 3)
    with hB
  have h0B : (0 : Fin L → ℤ) ∈ B := by
    rw [hB, Fintype.mem_piFinset]; intro j; simp
  have hsub : ((Finset.univ : Finset (ZMod m)).erase 0).image
      (fun (t : ZMod m) (j : Fin L) => carryDigit g t j) ⊆ B.erase 0 := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_erase] at ht ⊢
    refine ⟨fun h0 => ht.1 (hinj (h0.trans hcv0.symm)), ?_⟩
    rw [hB, Fintype.mem_piFinset]
    intro j
    have := switch_carry_equation g hg t j
    exact Finset.mem_Icc.mpr ⟨this.2.1, this.2.2⟩
  have htotal : ∑ v ∈ B, ∏ j : Fin L, carryWeight k (v j) = (1 + 6 * (6 / 7 : ℝ) ^ k) ^ L := by
    rw [hB, ← Finset.prod_univ_sum (fun _ : Fin L => Finset.Icc (-3 : ℤ) 3)
      (fun _ c => carryWeight k c)]
    simp only [carryWeight_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ∑ t ∈ (Finset.univ : Finset (ZMod m)).erase 0, blockPhase g L t ^ (4 * k)
      ≤ ∑ t ∈ (Finset.univ : Finset (ZMod m)).erase 0,
          ∏ j : Fin L, carryWeight k (carryDigit g t j) :=
        Finset.sum_le_sum fun t _ => blockPhase_pow_le g hg L k t
    _ = ∑ v ∈ ((Finset.univ : Finset (ZMod m)).erase 0).image
          (fun (t : ZMod m) (j : Fin L) => carryDigit g t j),
          ∏ j : Fin L, carryWeight k (v j) :=
        (Finset.sum_image (f := fun v : Fin L → ℤ => ∏ j : Fin L, carryWeight k (v j))
          (fun a _ b _ h => hinj h)).symm
    _ ≤ ∑ v ∈ B.erase 0, ∏ j : Fin L, carryWeight k (v j) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ =>
          Finset.prod_nonneg fun j _ => carryWeight_nonneg k _
    _ = ∑ v ∈ B, ∏ j : Fin L, carryWeight k (v j)
          - ∏ j : Fin L, carryWeight k ((0 : Fin L → ℤ) j) := Finset.sum_erase_eq_sub h0B
    _ = (1 + 6 * (6 / 7 : ℝ) ^ k) ^ L - 1 := by
        rw [htotal]; simp [carryWeight]

private lemma prod_blocks (g : ZMod m) (L : ℕ) (t : ZMod m) : ∀ R : ℕ,
    ∏ j ∈ Finset.range (R * (L + 1)), switchPhase (t * g ^ j)
      = ∏ b ∈ Finset.range R, blockPhase g L (t * g ^ (b * (L + 1))) := by
  intro R
  induction R with
  | zero => simp
  | succ R ih =>
    have e : ∏ x ∈ Finset.range (L + 1), switchPhase (t * g ^ (R * (L + 1) + x))
        = blockPhase g L (t * g ^ (R * (L + 1))) := by
      unfold blockPhase
      exact Finset.prod_congr rfl fun i _ => by rw [pow_add, mul_assoc]
    rw [add_one_mul, Finset.prod_range_add, ih, e, Finset.prod_range_succ]

private lemma prod_le_sum_pow {R : ℕ} (x : ℕ → ℝ) (hx : ∀ b, 0 ≤ x b) (hR : 1 ≤ R) :
    ∏ b ∈ Finset.range R, x b ≤ ∑ b ∈ Finset.range R, x b ^ R := by
  obtain ⟨b0, hb0, hmax⟩ := Finset.exists_max_image (Finset.range R) x
    ⟨0, Finset.mem_range.mpr hR⟩
  calc ∏ b ∈ Finset.range R, x b ≤ ∏ _b ∈ Finset.range R, x b0 :=
        Finset.prod_le_prod₀ (fun b _ => hx b) (fun b hb => hmax b hb)
    _ = x b0 ^ R := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∑ b ∈ Finset.range R, x b ^ R :=
        Finset.single_le_sum (f := fun b => x b ^ R) (fun b _ => pow_nonneg (hx b) R) hb0

private lemma one_add_pow_le_one_add (x : ℝ) (hx : 0 ≤ x) (L : ℕ) (h : (L : ℝ) * x ≤ 1 / 2) :
    (1 + x) ^ L ≤ 1 + 2 * L * x := by
  have key : ∀ j : ℕ, j ≤ L → (1 + x) ^ j ≤ 1 + 2 * j * x := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have hjL : (j : ℝ) + 1 ≤ L := by exact_mod_cast hj
      have hjx : (j : ℝ) * x ≤ 1 / 2 := by
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ L - j) hx]
      rw [pow_succ]
      push_cast
      have h1 : (1 + x) ^ j * (1 + x) ≤ (1 + 2 * j * x) * (1 + x) :=
        mul_le_mul_of_nonneg_right ih' (by linarith)
      nlinarith [mul_nonneg hx (sub_nonneg.mpr hjx)]
  exact key L le_rfl

/-- **Exponential-sum decay over `4k` blocks.**  With `g = 4/3` a unit of `ℤ/m`, `m ≤ 4^L` and
`48 k L 6^k < 7^k`, the total normalised phase mass of the `n = 4k(L+1)` switch factors over
nonzero frequencies is `< 1`. -/
theorem switch_phase_sum_lt_one (g h : ZMod m) (hg : 3 * g = 4) (hgh : g * h = 1) (L k : ℕ)
    (hk : 1 ≤ k) (hm : m ≤ 4 ^ L) (hnum : 48 * k * L * 6 ^ k < 7 ^ k) :
    ∑ t ∈ (Finset.univ : Finset (ZMod m)).erase 0,
      ∏ j ∈ Finset.range (4 * k * (L + 1)), switchPhase (t * g ^ j) < 1 := by
  classical
  have hR1 : 1 ≤ 4 * k := by omega
  have hperm : ∀ b : ℕ, ∑ t ∈ (Finset.univ : Finset (ZMod m)).erase 0,
      blockPhase g L (t * g ^ (b * (L + 1))) ^ (4 * k)
      = ∑ t ∈ (Finset.univ : Finset (ZMod m)).erase 0, blockPhase g L t ^ (4 * k) := by
    intro b
    have e : ∑ t : ZMod m, blockPhase g L (t * g ^ (b * (L + 1))) ^ (4 * k)
        = ∑ t : ZMod m, blockPhase g L t ^ (4 * k) :=
      Equiv.sum_comp (Units.mulRight (⟨g ^ (b * (L + 1)), h ^ (b * (L + 1)),
        by rw [← mul_pow, hgh, one_pow], by rw [← mul_pow, mul_comm, hgh, one_pow]⟩ : (ZMod m)ˣ))
        (fun t : ZMod m => blockPhase g L t ^ (4 * k))
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_erase_eq_sub (Finset.mem_univ _),
      e, zero_mul]
  have hΦ := block_phase_moment_bound g hg L k hm
  have hmain : ∑ t ∈ (Finset.univ : Finset (ZMod m)).erase 0,
      ∏ j ∈ Finset.range (4 * k * (L + 1)), switchPhase (t * g ^ j)
      ≤ ((4 * k : ℕ) : ℝ) * ((1 + 6 * (6 / 7 : ℝ) ^ k) ^ L - 1) := by
    calc ∑ t ∈ (Finset.univ : Finset (ZMod m)).erase 0,
          ∏ j ∈ Finset.range (4 * k * (L + 1)), switchPhase (t * g ^ j)
        = ∑ t ∈ (Finset.univ : Finset (ZMod m)).erase 0,
            ∏ b ∈ Finset.range (4 * k), blockPhase g L (t * g ^ (b * (L + 1))) :=
          Finset.sum_congr rfl fun t _ => prod_blocks g L t (4 * k)
      _ ≤ ∑ t ∈ (Finset.univ : Finset (ZMod m)).erase 0,
            ∑ b ∈ Finset.range (4 * k), blockPhase g L (t * g ^ (b * (L + 1))) ^ (4 * k) :=
          Finset.sum_le_sum fun t _ =>
            prod_le_sum_pow (fun b => blockPhase g L (t * g ^ (b * (L + 1))))
              (fun b => blockPhase_nonneg _ _ _) hR1
      _ = ∑ b ∈ Finset.range (4 * k), ∑ t ∈ (Finset.univ : Finset (ZMod m)).erase 0,
            blockPhase g L (t * g ^ (b * (L + 1))) ^ (4 * k) := Finset.sum_comm
      _ = ∑ _b ∈ Finset.range (4 * k), ∑ t ∈ (Finset.univ : Finset (ZMod m)).erase 0,
            blockPhase g L t ^ (4 * k) := Finset.sum_congr rfl fun b _ => hperm b
      _ = ((4 * k : ℕ) : ℝ) * ∑ t ∈ (Finset.univ : Finset (ZMod m)).erase 0,
            blockPhase g L t ^ (4 * k) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((4 * k : ℕ) : ℝ) * ((1 + 6 * (6 / 7 : ℝ) ^ k) ^ L - 1) :=
          mul_le_mul_of_nonneg_left hΦ (by positivity)
  have hq0 : (0 : ℝ) ≤ (6 / 7 : ℝ) ^ k := by positivity
  have h7 : (0 : ℝ) < 7 ^ k := by positivity
  have hnumR : (48 : ℝ) * k * L * 6 ^ k < 7 ^ k := by exact_mod_cast hnum
  have hq : (48 : ℝ) * k * L * (6 / 7 : ℝ) ^ k < 1 := by
    rw [div_pow, ← mul_div_assoc, div_lt_one h7]; exact hnumR
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hLq : (0 : ℝ) ≤ L * (6 / 7 : ℝ) ^ k := by positivity
  have hLx : (L : ℝ) * (6 * (6 / 7 : ℝ) ^ k) ≤ 1 / 2 := by
    nlinarith [mul_nonneg hLq (by linarith : (0 : ℝ) ≤ k - 1)]
  have hpow := one_add_pow_le_one_add (6 * (6 / 7 : ℝ) ^ k) (by positivity) L hLx
  have hk0 : (0 : ℝ) ≤ ((4 * k : ℕ) : ℝ) := by positivity
  calc ∑ t ∈ (Finset.univ : Finset (ZMod m)).erase 0,
        ∏ j ∈ Finset.range (4 * k * (L + 1)), switchPhase (t * g ^ j)
      ≤ ((4 * k : ℕ) : ℝ) * ((1 + 6 * (6 / 7 : ℝ) ^ k) ^ L - 1) := hmain
    _ ≤ ((4 * k : ℕ) : ℝ) * (2 * L * (6 * (6 / 7 : ℝ) ^ k)) :=
        mul_le_mul_of_nonneg_left (by linarith) hk0
    _ = (48 : ℝ) * k * L * (6 / 7 : ℝ) ^ k := by push_cast; ring
    _ < 1 := hq

/-- **Subset sums of the `4/3`-orbit cover `ℤ/m`.**  Under the hypotheses of
`switch_phase_sum_lt_one`, every residue `r` is a subset sum `∑_{j ∈ T} g^j` with
`T ⊆ {0, …, 4k(L+1) - 1}` (Fourier inversion on `ℤ/m`). -/
theorem switch_subset_sums_cover (g h : ZMod m) (hg : 3 * g = 4) (hgh : g * h = 1) (L k : ℕ)
    (hk : 1 ≤ k) (hm : m ≤ 4 ^ L) (hnum : 48 * k * L * 6 ^ k < 7 ^ k) (r : ZMod m) :
    ∃ T ⊆ Finset.range (4 * k * (L + 1)), ∑ j ∈ T, g ^ j = r := by
  classical
  by_contra hcon
  push Not at hcon
  have hχ := ZMod.isPrimitive_stdAddChar m
  have hsum : ∀ (t : ZMod m) (T : Finset ℕ),
      (ZMod.stdAddChar (t * ∑ j ∈ T, g ^ j) : ℂ) = ∏ j ∈ T, (ZMod.stdAddChar (t * g ^ j) : ℂ) := by
    intro t T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, mul_add, AddChar.map_add_eq_mul, ih]
  have hG : ∀ t : ZMod m,
      (ZMod.stdAddChar (-(t * r)) : ℂ) * ∏ j ∈ Finset.range (4 * k * (L + 1)),
        ((1 : ℂ) + ZMod.stdAddChar (t * g ^ j))
      = ∑ T ∈ (Finset.range (4 * k * (L + 1))).powerset,
          (ZMod.stdAddChar (t * (∑ j ∈ T, g ^ j - r)) : ℂ) := by
    intro t
    rw [Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← hsum, ← AddChar.map_add_eq_mul]
    congr 1; ring
  have hzero : ∑ t : ZMod m, (ZMod.stdAddChar (-(t * r)) : ℂ) *
      ∏ j ∈ Finset.range (4 * k * (L + 1)), ((1 : ℂ) + ZMod.stdAddChar (t * g ^ j)) = 0 := by
    simp_rw [hG]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun T hT => ?_
    rw [AddChar.sum_mulShift _ hχ]
    have hne := hcon T (Finset.mem_powerset.mp hT)
    simp [sub_eq_zero, hne]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod m))
    (fun t : ZMod m => (ZMod.stdAddChar (-(t * r)) : ℂ) *
      ∏ j ∈ Finset.range (4 * k * (L + 1)), ((1 : ℂ) + ZMod.stdAddChar (t * g ^ j)))
    (Finset.mem_univ 0)
  rw [hzero] at hsplit
  have hG0 : (ZMod.stdAddChar (-((0 : ZMod m) * r)) : ℂ) *
      ∏ j ∈ Finset.range (4 * k * (L + 1)), ((1 : ℂ) + ZMod.stdAddChar ((0 : ZMod m) * g ^ j))
      = 2 ^ (4 * k * (L + 1)) := by
    simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul, Finset.prod_const,
      Finset.card_range]
    norm_num
  have hnorm : ∀ t : ZMod m, ‖(ZMod.stdAddChar (-(t * r)) : ℂ) *
      ∏ j ∈ Finset.range (4 * k * (L + 1)), ((1 : ℂ) + ZMod.stdAddChar (t * g ^ j))‖
      = 2 ^ (4 * k * (L + 1)) * ∏ j ∈ Finset.range (4 * k * (L + 1)), switchPhase (t * g ^ j) := by
    intro t
    rw [norm_mul, AddChar.norm_apply, one_mul, norm_prod]
    have : ∀ j, ‖(1 : ℂ) + ZMod.stdAddChar (t * g ^ j)‖ = 2 * switchPhase (t * g ^ j) := by
      intro j; unfold switchPhase; ring
    simp_rw [this]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hlt := switch_phase_sum_lt_one g h hg hgh L k hk hm hnum
  have h2pos : (0 : ℝ) < 2 ^ (4 * k * (L + 1)) := by positivity
  have hkey : (2 : ℝ) ^ (4 * k * (L + 1))
      ≤ 2 ^ (4 * k * (L + 1)) * ∑ t ∈ (Finset.univ : Finset (ZMod m)).erase 0,
          ∏ j ∈ Finset.range (4 * k * (L + 1)), switchPhase (t * g ^ j) := by
    have hE : ∑ t ∈ (Finset.univ : Finset (ZMod m)).erase 0,
        (ZMod.stdAddChar (-(t * r)) : ℂ) *
          ∏ j ∈ Finset.range (4 * k * (L + 1)), ((1 : ℂ) + ZMod.stdAddChar (t * g ^ j))
        = -(2 ^ (4 * k * (L + 1)) : ℂ) := by
      have := hsplit
      rw [hG0] at this
      linear_combination this
    calc (2 : ℝ) ^ (4 * k * (L + 1)) = ‖-(2 ^ (4 * k * (L + 1)) : ℂ)‖ := by
          rw [norm_neg, norm_pow, Complex.norm_ofNat]
      _ = ‖∑ t ∈ (Finset.univ : Finset (ZMod m)).erase 0,
            (ZMod.stdAddChar (-(t * r)) : ℂ) *
              ∏ j ∈ Finset.range (4 * k * (L + 1)), ((1 : ℂ) + ZMod.stdAddChar (t * g ^ j))‖ := by
          rw [hE]
      _ ≤ ∑ t ∈ (Finset.univ : Finset (ZMod m)).erase 0,
            ‖(ZMod.stdAddChar (-(t * r)) : ℂ) *
              ∏ j ∈ Finset.range (4 * k * (L + 1)), ((1 : ℂ) + ZMod.stdAddChar (t * g ^ j))‖ :=
          norm_sum_le _ _
      _ = 2 ^ (4 * k * (L + 1)) * ∑ t ∈ (Finset.univ : Finset (ZMod m)).erase 0,
            ∏ j ∈ Finset.range (4 * k * (L + 1)), switchPhase (t * g ^ j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => hnorm t
  nlinarith

end SwitchCarry



/-! ### Switch words in the primitive strict-Raney ceiling corridor -/

/-- A strict Raney word is primitive (no nontrivial rotation fixes it). -/
theorem strictRaney_isPrimitive (a : List ℕ) (h : IsStrictRaney a) : IsPrimitiveWord a := by
  intro i hi0 hiK hrot
  have h1 := h i hi0 hiK
  have h2 := h (a.length - i) (by omega) (by omega)
  have h3 : (a.take (a.length - i)).sum + (a.take i).sum = a.sum := by
    have e1 : a.rotate i = a.drop i ++ a.take i := List.rotate_eq_drop_append_take hiK.le
    have e2 : (a.rotate i).take (a.length - i) = a.drop i := by
      rw [e1, List.take_left' (by rw [List.length_drop])]
    rw [hrot] at e2
    rw [e2]
    have := List.sum_take_add_sum_drop a i
    omega
  have h4 : a.length * ((a.take (a.length - i)).sum + (a.take i).sum)
      < (a.length - i) * a.sum + i * a.sum := by rw [mul_add]; omega
  rw [h3, ← add_mul] at h4
  have e : a.length - i + i = a.length := by omega
  rw [e] at h4
  exact lt_irrefl _ h4

/-- The ceiling corridor has slope `> 3/2`: `3K < 2⌈K log₂ 3⌉`. -/
theorem three_mul_lt_two_mul_ceilS {K : ℕ} (hK : 1 ≤ K) : 3 * K < 2 * ceilS K := by
  have h1 := (ceilS_spec hK).1
  have h8 : 8 ^ K < 9 ^ K := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have h : 2 ^ (3 * K) < 2 ^ (2 * ceilS K) := by
    calc 2 ^ (3 * K) = 8 ^ K := by rw [pow_mul]; norm_num
      _ < 9 ^ K := h8
      _ = (3 ^ K) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ < (2 ^ ceilS K) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
      _ = 2 ^ (2 * ceilS K) := by rw [← pow_mul, mul_comm]
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h

/-- The word with prescribed prefix sums `pos 0, pos 1, …, pos K`. -/
def wordOfPos (K : ℕ) (pos : ℕ → ℕ) : List ℕ := (List.range K).map fun j => pos (j + 1) - pos j

private lemma length_wordOfPos (K : ℕ) (pos : ℕ → ℕ) : (wordOfPos K pos).length = K := by
  simp [wordOfPos]

private lemma wordOfPos_take_sum (K : ℕ) (pos : ℕ → ℕ) (h0 : pos 0 = 0)
    (hmono : ∀ j < K, pos j ≤ pos (j + 1)) :
    ∀ j ≤ K, ((wordOfPos K pos).take j).sum = pos j := by
  intro j
  induction j with
  | zero => intro _; simp [h0]
  | succ j ih =>
    intro hj
    have hlt : j < (wordOfPos K pos).length := by rw [length_wordOfPos]; omega
    rw [List.sum_take_succ _ j hlt, ih (by omega)]
    have e : (wordOfPos K pos)[j] = pos (j + 1) - pos j := by simp [wordOfPos]
    rw [e]
    have := hmono j (by omega)
    omega

private lemma cycQ_wordOfPos (K : ℕ) (pos : ℕ → ℕ) (h0 : pos 0 = 0)
    (hmono : ∀ j < K, pos j ≤ pos (j + 1)) :
    cycQ 3 (wordOfPos K pos) = ∑ j ∈ Finset.range K, (3 : ℤ) ^ (K - 1 - j) * 2 ^ pos j := by
  rw [cycQ_eq_sum, length_wordOfPos]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [wordOfPos_take_sum K pos h0 hmono j (Finset.mem_range.mp hj).le]

/-- Switch indicator: `1` iff `j = n + 1 + l` is the slot of a switch `l ∈ T`. -/
def switchInd (n : ℕ) (T : Finset ℕ) (j : ℕ) : ℕ := if n + 1 ≤ j ∧ j - (n + 1) ∈ T then 1 else 0

/-- Base prefix profile: `n + 1` unit steps, `n` double steps (the switch slots), unit steps up
to index `K - 1`, and a final jump to `S`. -/
def switchBase (K S n j : ℕ) : ℕ :=
  if j < n + 1 then j else if j < 2 * n + 1 then 2 * j - (n + 1) else if j < K then j + n else S

/-- Prefix profile of the switch word: switch `l ∈ T` moves prefix position `n + 1 + l` up by `1`
(the `10 → 01` switch of the corresponding bit pair). -/
def switchPos (K S n : ℕ) (T : Finset ℕ) (j : ℕ) : ℕ := switchBase K S n j + switchInd n T j

/-- The switch word with switch set `T ⊆ {0, …, n-1}`. -/
def switchWord (K S n : ℕ) (T : Finset ℕ) : List ℕ := wordOfPos K (switchPos K S n T)

private lemma switchInd_cases (n : ℕ) (T : Finset ℕ) (hT : T ⊆ Finset.range n) (j : ℕ) :
    switchInd n T j = 0 ∨ (switchInd n T j = 1 ∧ n + 1 ≤ j ∧ j < 2 * n + 1) := by
  unfold switchInd
  split_ifs with h
  · right
    have := Finset.mem_range.mp (hT h.2)
    exact ⟨rfl, h.1, by omega⟩
  · left; rfl

private lemma switchPos_props (K S n : ℕ) (T : Finset ℕ) (hT : T ⊆ Finset.range n)
    (hK : 2 * n + 5 ≤ K) (hS : 3 * K < 2 * S) :
    switchPos K S n T 0 = 0 ∧ (∀ j < K, switchPos K S n T j + 1 ≤ switchPos K S n T (j + 1)) ∧
    switchPos K S n T K = S ∧ (∀ j, 0 < j → j < K → 2 * switchPos K S n T j ≤ 3 * j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := switchInd_cases n T hT 0
    unfold switchPos switchBase
    split_ifs <;> omega
  · intro j hj
    have h1 := switchInd_cases n T hT j
    have h2 := switchInd_cases n T hT (j + 1)
    unfold switchPos switchBase
    split_ifs <;> omega
  · have := switchInd_cases n T hT K
    unfold switchPos switchBase
    split_ifs <;> omega
  · intro j h0 hj
    have := switchInd_cases n T hT j
    unfold switchPos switchBase
    split_ifs <;> omega

/-- Every switch word is a primitive, strict Raney word of the ceiling corridor. -/
theorem switchWord_mem_primCorridor (K n : ℕ) (T : Finset ℕ) (hT : T ⊆ Finset.range n)
    (hK : 2 * n + 5 ≤ K) :
    switchWord K (ceilS K) n T ∈ primCorridor K ∧ IsStrictRaney (switchWord K (ceilS K) n T) := by
  have hK1 : 1 ≤ K := by omega
  have hS := three_mul_lt_two_mul_ceilS hK1
  obtain ⟨p0, pstep, pK, praney⟩ := switchPos_props K (ceilS K) n T hT hK hS
  unfold switchWord
  set pos := switchPos K (ceilS K) n T with hpos
  have hlen : (wordOfPos K pos).length = K := length_wordOfPos _ _
  have htake := wordOfPos_take_sum K pos p0 (fun j hj => by have := pstep j hj; omega)
  have hsum : (wordOfPos K pos).sum = ceilS K := by
    have e : (wordOfPos K pos).take K = wordOfPos K pos :=
      List.take_of_length_le (by rw [hlen])
    calc (wordOfPos K pos).sum = ((wordOfPos K pos).take K).sum := by rw [e]
      _ = pos K := htake K le_rfl
      _ = ceilS K := pK
  have hparts : ∀ v ∈ wordOfPos K pos, 1 ≤ v := by
    intro v hv
    rw [wordOfPos, List.mem_map] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    have := pstep j (List.mem_range.mp hj)
    omega
  have hsr : IsStrictRaney (wordOfPos K pos) := by
    intro j h0 hj
    rw [hlen] at hj
    rw [hlen, hsum, htake j hj.le]
    have e1 : K * (2 * pos j) ≤ K * (3 * j) := Nat.mul_le_mul_left K (praney j h0 hj)
    have e2 : j * (3 * K) < j * (2 * ceilS K) := (Nat.mul_lt_mul_left h0).mpr hS
    nlinarith [e1, e2]
  exact ⟨⟨⟨hlen, hparts, hsum⟩, strictRaney_isPrimitive _ hsr⟩, hsr⟩

private lemma sum_range_shift_ite (K P : ℕ) (hP : P ≤ K) (T : Finset ℕ)
    (hT : ∀ l ∈ T, P + l < K) (F : ℕ → ℤ) :
    ∑ j ∈ Finset.range K, (if P ≤ j ∧ j - P ∈ T then F j else 0) = ∑ l ∈ T, F (P + l) := by
  classical
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hP
  rw [Finset.sum_range_add]
  have h1 : ∑ j ∈ Finset.range P, (if P ≤ j ∧ j - P ∈ T then F j else 0) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have := Finset.mem_range.mp hj
      split_ifs with h
      · omega
      · rfl
  have h2 : ∑ x ∈ Finset.range M, (if P ≤ P + x ∧ P + x - P ∈ T then F (P + x) else 0)
      = ∑ x ∈ Finset.range M, (if x ∈ T then F (P + x) else 0) :=
    Finset.sum_congr rfl fun x _ => by
      simp only [Nat.le_add_right, true_and, Nat.add_sub_cancel_left]
  have h3 : Finset.range M ∩ T = T :=
    Finset.inter_eq_right.mpr fun l hl => Finset.mem_range.mpr (by have := hT l hl; omega)
  rw [h1, h2, zero_add, Finset.sum_ite_mem, h3]

/-- **Switch linearity (`ΔQ_l = u (4/3)^l`).**  Activating the switch set `T` changes `Q` by
exactly `∑_{l ∈ T} 3^{K-2-n-l} 2^{n+1+2l}`: consecutive switch increments have ratio `4/3`. -/
theorem switch_pair_linearity (K S n : ℕ) (T : Finset ℕ) (hT : T ⊆ Finset.range n)
    (hK : 2 * n + 5 ≤ K) (hS : 3 * K < 2 * S) :
    cycQ 3 (switchWord K S n T) = cycQ 3 (switchWord K S n ∅)
      + ∑ l ∈ T, (3 : ℤ) ^ (K - 2 - n - l) * 2 ^ (n + 1 + 2 * l) := by
  classical
  obtain ⟨p0, pstep, -, -⟩ := switchPos_props K S n T hT hK hS
  obtain ⟨q0, qstep, -, -⟩ := switchPos_props K S n ∅ (Finset.empty_subset _) hK hS
  unfold switchWord
  rw [cycQ_wordOfPos K _ p0 (fun j hj => by have := pstep j hj; omega),
    cycQ_wordOfPos K _ q0 (fun j hj => by have := qstep j hj; omega)]
  have hterm : ∀ j, (3 : ℤ) ^ (K - 1 - j) * 2 ^ switchPos K S n T j
      = (3 : ℤ) ^ (K - 1 - j) * 2 ^ switchPos K S n ∅ j
        + (if n + 1 ≤ j ∧ j - (n + 1) ∈ T
            then (3 : ℤ) ^ (K - 1 - j) * 2 ^ switchBase K S n j else 0) := by
    intro j
    unfold switchPos switchInd
    simp only [Finset.notMem_empty, and_false, ite_false, add_zero]
    split_ifs with h
    · rw [pow_add]; ring
    · simp
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib,
    sum_range_shift_ite K (n + 1) (by omega) T
      (fun l hl => by have := Finset.mem_range.mp (hT hl); omega)]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.mp (hT hl)
  have e1 : K - 1 - (n + 1 + l) = K - 2 - n - l := by omega
  have e2 : switchBase K S n (n + 1 + l) = n + 1 + 2 * l := by
    unfold switchBase
    split_ifs <;> omega
  rw [e1, e2]

/-- **`switch_carry_block_equidistribution` (Moonshot #17, growing CRT moduli).**  Let `m` be
coprime to `6`, `m ≤ 4^L`, `48 k L 6^k < 7^k` (so `k = O(log L)`), and `K ≥ 8k(L+1) + 5`
(i.e. `K ≳ log m · log log m`).  Then EVERY residue class mod `m` is attained by `Q(a)` for a
primitive strict Raney word `a` of the ceiling corridor `S = ⌈K log₂ 3⌉`: no congruence
obstruction on `Q` modulo such `m` exists. -/
theorem switch_carry_block_equidistribution (m : ℕ) [NeZero m] (hm6 : Nat.Coprime m 6)
    (L k K : ℕ) (hk : 1 ≤ k) (hm : m ≤ 4 ^ L) (hnum : 48 * k * L * 6 ^ k < 7 ^ k)
    (hK : 2 * (4 * k * (L + 1)) + 5 ≤ K) (r : ZMod m) :
    ∃ a : List ℕ, a ∈ primCorridor K ∧ IsStrictRaney a ∧ ((cycQ 3 a : ℤ) : ZMod m) = r := by
  have h2 : Nat.Coprime 2 m := (Nat.Coprime.coprime_dvd_right (by norm_num : 2 ∣ 6) hm6).symm
  have h3 : Nat.Coprime 3 m := (Nat.Coprime.coprime_dvd_right (by norm_num : 3 ∣ 6) hm6).symm
  obtain ⟨i3, e3⟩ : ∃ i3 : ZMod m, 3 * i3 = 1 :=
    ⟨_, by simpa using ZMod.coe_mul_inv_eq_one 3 h3⟩
  obtain ⟨i2, e2⟩ : ∃ i2 : ZMod m, 2 * i2 = 1 :=
    ⟨_, by simpa using ZMod.coe_mul_inv_eq_one 2 h2⟩
  have hg : 3 * (4 * i3) = 4 := by linear_combination 4 * e3
  have hgh : (4 * i3) * (3 * (i2 * i2)) = 1 := by
    linear_combination (2 * i2) ^ 2 * e3 + (2 * i2 + 1) * e2
  have hK1 : 1 ≤ K := by omega
  have hS := three_mul_lt_two_mul_ceilS hK1
  have hUV : ((3 : ZMod m) ^ (K - 2 - 4 * k * (L + 1)) * 2 ^ (4 * k * (L + 1) + 1))
      * (i3 ^ (K - 2 - 4 * k * (L + 1)) * i2 ^ (4 * k * (L + 1) + 1)) = 1 := by
    calc ((3 : ZMod m) ^ (K - 2 - 4 * k * (L + 1)) * 2 ^ (4 * k * (L + 1) + 1))
          * (i3 ^ (K - 2 - 4 * k * (L + 1)) * i2 ^ (4 * k * (L + 1) + 1))
        = (3 * i3) ^ (K - 2 - 4 * k * (L + 1)) * (2 * i2) ^ (4 * k * (L + 1) + 1) := by
          rw [mul_pow, mul_pow]; ring
      _ = 1 := by rw [e3, e2, one_pow, one_pow, mul_one]
  obtain ⟨T, hT, hTsum⟩ := switch_subset_sums_cover (4 * i3) (3 * (i2 * i2)) hg hgh L k hk hm hnum
    ((i3 ^ (K - 2 - 4 * k * (L + 1)) * i2 ^ (4 * k * (L + 1) + 1))
      * (r - ((cycQ 3 (switchWord K (ceilS K) (4 * k * (L + 1)) ∅) : ℤ) : ZMod m)))
  obtain ⟨hmem, hsr⟩ := switchWord_mem_primCorridor K (4 * k * (L + 1)) T hT hK
  refine ⟨switchWord K (ceilS K) (4 * k * (L + 1)) T, hmem, hsr, ?_⟩
  rw [switch_pair_linearity K (ceilS K) (4 * k * (L + 1)) T hT hK hS]
  push_cast
  have hterm : ∀ l ∈ T, (3 : ZMod m) ^ (K - 2 - 4 * k * (L + 1) - l) * 2 ^ (4 * k * (L + 1) + 1 + 2 * l)
      = ((3 : ZMod m) ^ (K - 2 - 4 * k * (L + 1)) * 2 ^ (4 * k * (L + 1) + 1)) * (4 * i3) ^ l := by
    intro l hl
    have hl' := Finset.mem_range.mp (hT hl)
    obtain ⟨d, hd⟩ : ∃ d, K - 2 - 4 * k * (L + 1) = d + l := ⟨K - 2 - 4 * k * (L + 1) - l, by omega⟩
    have hd' : K - 2 - 4 * k * (L + 1) - l = d := by omega
    have h34 : (3 : ZMod m) ^ l * (4 * i3) ^ l = 4 ^ l := by rw [← mul_pow, hg]
    have h22 : (2 : ZMod m) ^ (2 * l) = 4 ^ l := by rw [pow_mul]; norm_num
    rw [hd', hd, pow_add, pow_add, h22]
    linear_combination (-((3 : ZMod m) ^ d * 2 ^ (4 * k * (L + 1) + 1))) * h34
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hTsum]
  linear_combination (r - ((cycQ 3 (switchWord K (ceilS K) (4 * k * (L + 1)) ∅) : ℤ) : ZMod m)) * hUV

/-- A concrete non-vacuous instance: for every modulus `m ≤ 4^10` coprime to `6` and every
`K ≥ 6165`, every residue mod `m` is attained by `Q` on primitive strict Raney corridor words. -/
theorem switch_carry_equidistribution_instance (m : ℕ) [NeZero m] (hm6 : Nat.Coprime m 6)
    (hm : m ≤ 4 ^ 10) (K : ℕ) (hK : 6165 ≤ K) (r : ZMod m) :
    ∃ a : List ℕ, a ∈ primCorridor K ∧ IsStrictRaney a ∧ ((cycQ 3 a : ℤ) : ZMod m) = r :=
  switch_carry_block_equidistribution m hm6 10 70 K (by norm_num) hm (by norm_num)
    (by omega) r

/-- **`valid_raney_upper_bound_and_counterexamples` (Moonshot #17, §1).**  The valid Raney bound
`Q < 2K·3^{K-1}`, the exact `(48, 77)` strict Raney counterexample to `Q ≤ K·3^{K-1}`, and the
`(20, 32)` non-cyclic `⟨2, 3⟩ ⊂ (ℤ/65)ˣ` example, bundled. -/
theorem valid_raney_upper_bound_and_counterexamples :
    (∀ a : List ℕ, a ≠ [] → IsRaney a → 2 ^ a.sum < 2 * 3 ^ a.length →
      cycQ 3 a < 2 * a.length * 3 ^ (a.length - 1)) ∧
    (ceilS 48 = 77 ∧ raney48.length = 48 ∧ raney48.sum = 77 ∧ IsStrictRaney raney48 ∧
      IsPrimitiveWord raney48 ∧ (48 : ℤ) * 3 ^ 47 < cycQ 3 raney48) ∧
    (ceilS 20 = 32 ∧ (65 : ℤ) ∣ 2 ^ 32 - 3 ^ 20 ∧
      ∀ u2 u3 : (ZMod 65)ˣ, (u2 : ZMod 65) = 2 → (u3 : ZMod 65) = 3 →
        ¬ IsCyclic (Subgroup.closure ({u2, u3} : Set (ZMod 65)ˣ))) := by
  obtain ⟨c1, c2, c3, -, -, c6, -, c8, -, c10, -⟩ := raney48_strict_counterexample
  obtain ⟨d1, d2, -, -, -, -, -, d8⟩ := two_three_subgroup_mod_65_not_cyclic
  exact ⟨valid_raney_upper_bound, ⟨c1, c2, c3, c6, c8, c10⟩, d1, d2, d8⟩



/-! ## Pillar 3 — Bernstein `Basin(1)` characterization, De Mol's `2`-tag simulation, and the modulus-`2` negative-drift classification -/

/-! ### 3.1 Exact `2`-adic & Bernstein characterization of `Basin(1)` -/

private lemma T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T
  split_ifs <;> omega

private lemma T_iter_pos (r : ℕ) {n : ℕ} (hn : 0 < n) : 0 < T_iter r n := by
  induction r generalizing n with
  | zero => exact hn
  | succ r ih => exact ih (T_pos hn)

private lemma T_iter_add' (a b n : ℕ) : T_iter (a + b) n = T_iter b (T_iter a n) := by
  induction a generalizing n with
  | zero => simp [T_iter]
  | succ a ih =>
    rw [Nat.succ_add, T_iter, T_iter, ih (T n)]

private lemma T_iter_succ_right' (k n : ℕ) : T_iter (k + 1) n = T (T_iter k n) := by
  rw [T_iter_add' k 1 n]; rfl

private lemma parityVec_succ' (K n : ℕ) :
    parityVec (K + 1) n = parityVec K n + (T_iter K n % 2) * 2 ^ K := by
  simp [parityVec, Finset.sum_range_succ]

private lemma parityVec_lt' (K n : ℕ) : parityVec K n < 2 ^ K := by
  induction K with
  | zero => simp [parityVec]
  | succ K ih =>
    rw [parityVec_succ']
    have hb : T_iter K n % 2 ≤ 1 := by omega
    have hmul : (T_iter K n % 2) * 2 ^ K ≤ 2 ^ K := by
      calc (T_iter K n % 2) * 2 ^ K ≤ 1 * 2 ^ K := Nat.mul_le_mul_right _ hb
        _ = 2 ^ K := Nat.one_mul _
    have hpow : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by ring
    omega

private lemma parityVec_mono {K r n : ℕ} (hKr : K ≤ r) :
    parityVec K n ≤ parityVec r n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hKr
  clear hKr
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show K + (d + 1) = (K + d) + 1 by omega, parityVec_succ']
    omega

private lemma parityVec_dvd_sub {K r n : ℕ} (hKr : K ≤ r) :
    2 ^ K ∣ parityVec r n - parityVec K n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hKr
  clear hKr
  induction d with
  | zero => simp
  | succ d ih =>
    have hle : parityVec K n ≤ parityVec (K + d) n := parityVec_mono (by omega)
    rw [show K + (d + 1) = (K + d) + 1 by omega, parityVec_succ']
    have hsub : parityVec (K + d) n + T_iter (K + d) n % 2 * 2 ^ (K + d) - parityVec K n =
        (parityVec (K + d) n - parityVec K n) + T_iter (K + d) n % 2 * 2 ^ (K + d) := by
      omega
    rw [hsub]
    refine dvd_add ih ?_
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) _

private lemma T_iter_one_even (j : ℕ) : T_iter (2 * j) 1 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, T_iter_add', ih]
    decide

private lemma T_iter_one_odd (j : ℕ) : T_iter (2 * j + 1) 1 = 2 := by
  rw [T_iter_succ_right', T_iter_one_even]
  decide

private lemma T_iter_one_mod_two (j : ℕ) : T_iter j 1 % 2 = (j + 1) % 2 := by
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega, T_iter_one_even]; omega
  · rw [T_iter_one_odd]; omega

private lemma T_iter_zero_eq (j : ℕ) : T_iter j 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [T_iter_succ_right', ih]; decide

/-- Exact reachability equivalence between frozen `Collatz.iter` and shortcut `T_iter`. -/
theorem reaches_one_collatz_iff_shortcut (n : ℕ) :
    (∃ k : ℕ, Collatz.iter k n = 1) ↔ (∃ r : ℕ, T_iter r n = 1) := by
  constructor
  · rintro ⟨k, hk⟩
    induction k using Nat.strong_induction_on generalizing n with
    | ind k ih =>
      cases k with
      | zero => exact ⟨0, hk⟩
      | succ k' =>
        simp only [Collatz.iter] at hk
        by_cases he : n % 2 = 0
        · have hstep : Collatz.step n = T n := by simp [Collatz.step, T, he]
          rw [hstep] at hk
          obtain ⟨r, hr⟩ := ih k' (by omega) (T n) hk
          exact ⟨r + 1, hr⟩
        · have hstep : Collatz.step n = 3 * n + 1 := by simp [Collatz.step, he]
          rw [hstep] at hk
          cases k' with
          | zero =>
            simp only [Collatz.iter] at hk
            omega
          | succ k'' =>
            simp only [Collatz.iter] at hk
            have he2 : (3 * n + 1) % 2 = 0 := by omega
            have hstep2 : Collatz.step (3 * n + 1) = T n := by
              simp [Collatz.step, T, he, he2]
            rw [hstep2] at hk
            obtain ⟨r, hr⟩ := ih k'' (by omega) (T n) hk
            exact ⟨r + 1, hr⟩
  · rintro ⟨r, hr⟩
    refine ⟨r + onesCount r n, ?_⟩
    rw [← (terras_compressed_bridge r n).1, hr]

private lemma eq_of_parityVec_all_eq {m n : ℕ}
    (h : ∀ i : ℕ, T_iter i m % 2 = T_iter i n % 2) : m = n := by
  set K := max m n + 1
  have hpv : parityVec K m = parityVec K n := by
    simp only [parityVec]
    exact Finset.sum_congr rfl fun i _ => by rw [h i]
  have hmod : m ≡ n [MOD 2 ^ K] := (lagarias_two_adic_isometry K m n).1.mp hpv
  have hm : m < 2 ^ K := lt_of_le_of_lt (le_max_left m n) (by
    have := Nat.lt_two_pow_self (n := K); omega)
  have hn : n < 2 ^ K := lt_of_le_of_lt (le_max_right m n) (by
    have := Nat.lt_two_pow_self (n := K); omega)
  change m % 2 ^ K = n % 2 ^ K at hmod
  rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at hmod
  exact hmod

private lemma not_all_odd_orbit (m : ℕ) : ¬ ∀ j : ℕ, T_iter j m % 2 = 1 := by
  intro hall
  have hmul : ∀ j : ℕ, 2 ^ j * (T_iter j m + 1) = 3 ^ j * (m + 1) := by
    intro j
    induction j with
    | zero => simp [T_iter]
    | succ j ih =>
      have hj : T_iter j m % 2 = 1 := hall j
      have hstep : 2 * (T (T_iter j m) + 1) = 3 * (T_iter j m + 1) := by
        unfold T; simp [hj]; omega
      calc 2 ^ (j + 1) * (T_iter (j + 1) m + 1)
          = 2 ^ j * (2 * (T (T_iter j m) + 1)) := by rw [T_iter_succ_right']; ring
        _ = 2 ^ j * (3 * (T_iter j m + 1)) := by rw [hstep]
        _ = 3 * (2 ^ j * (T_iter j m + 1)) := by ring
        _ = 3 * (3 ^ j * (m + 1)) := by rw [ih]
        _ = 3 ^ (j + 1) * (m + 1) := by ring
  set K := m + 2
  have hdvd : 2 ^ K ∣ 3 ^ K * (m + 1) := ⟨T_iter K m + 1, (hmul K).symm⟩
  have hcop : Nat.Coprime (2 ^ K) (3 ^ K) := (show Nat.Coprime 2 3 by decide).pow K K
  have hdvd' : 2 ^ K ∣ m + 1 := hcop.dvd_of_dvd_mul_left hdvd
  have hle : 2 ^ K ≤ m + 1 := Nat.le_of_dvd (by omega) hdvd'
  have hlt : K < 2 ^ K := Nat.lt_two_pow_self
  omega

private lemma three_mul_parityVec_alt_identity {r n : ℕ} (hr : T_iter r n = 1) (j : ℕ) :
    3 * (parityVec (r + j) n : ℤ) - (3 * (parityVec r n : ℤ) - (2 : ℤ) ^ r) =
      (if j % 2 = 0 then 1 else 2) * (2 : ℤ) ^ (r + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show r + (j + 1) = (r + j) + 1 by omega, parityVec_succ']
    have hbit : T_iter (r + j) n % 2 = (j + 1) % 2 := by
      rw [T_iter_add', hr, T_iter_one_mod_two]
    rw [hbit]
    by_cases he : j % 2 = 0
    · have h1 : (j + 1) % 2 = 1 := by omega
      rw [h1]
      simp only [he, ↓reduceIte, show ¬ ((1 : ℕ) = 0) by decide] at ih ⊢
      push_cast
      have hpow : (2 : ℤ) ^ (r + j + 1) = 2 * (2 : ℤ) ^ (r + j) := by ring
      linarith
    · have h0 : (j + 1) % 2 = 0 := by omega
      rw [h0]
      simp only [he, ↓reduceIte] at ih ⊢
      push_cast
      have hpow : (2 : ℤ) ^ (r + j + 1) = 2 * (2 : ℤ) ^ (r + j) := by ring
      linarith

/-- **`bernstein_basin_one_characterization`:**
For every positive integer `n`, reaching `1` under frozen `Collatz.iter`, reaching `1` under
shortcut `T_iter`, having an eventually alternating `2`-adic parity sequence `1, 0, 1, 0, ...`,
having Bernstein `2`-adic parity image `Φ(n) ∈ (1/3)ℤ` (i.e. `3 * Φ(n) ∈ ℤ` modulo every `2^K`),
and satisfying the exact finite-prefix Bernstein rational equation
`3^(onesCount r n) * n + compressedCarry r n = 2^r` are all mutually equivalent. -/
theorem bernstein_basin_one_characterization (n : ℕ) (hn : 0 < n) :
    ((∃ k : ℕ, Collatz.iter k n = 1) ↔ (∃ r : ℕ, T_iter r n = 1)) ∧
    ((∃ r : ℕ, T_iter r n = 1) ↔ (∃ r : ℕ, ∀ j : ℕ, T_iter (r + j) n % 2 = (j + 1) % 2)) ∧
    ((∃ r : ℕ, T_iter r n = 1) ↔
      (∃ z : ℤ, ∀ K : ℕ, (2 : ℤ) ^ K ∣ 3 * (parityVec K n : ℤ) - z)) ∧
    ((∃ r : ℕ, T_iter r n = 1) ↔
      (∃ r : ℕ, 3 ^ onesCount r n * n + compressedCarry r n = 2 ^ r)) := by
  have h1 := reaches_one_collatz_iff_shortcut n
  have h2 : (∃ r : ℕ, T_iter r n = 1) ↔
      (∃ r : ℕ, ∀ j : ℕ, T_iter (r + j) n % 2 = (j + 1) % 2) := by
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨r, fun j => by rw [T_iter_add', hr, T_iter_one_mod_two]⟩
    · rintro ⟨r, hr⟩
      refine ⟨r, eq_of_parityVec_all_eq fun j => ?_⟩
      rw [← T_iter_add', hr j, T_iter_one_mod_two]
  have h3 : (∃ r : ℕ, T_iter r n = 1) ↔
      (∃ z : ℤ, ∀ K : ℕ, (2 : ℤ) ^ K ∣ 3 * (parityVec K n : ℤ) - z) := by
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨3 * (parityVec r n : ℤ) - (2 : ℤ) ^ r, fun K => ?_⟩
      by_cases hKr : r ≤ K
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hKr
        rw [three_mul_parityVec_alt_identity hr j]
        exact dvd_mul_left _ _
      · have hle : K ≤ r := by omega
        have hd1 : (2 : ℤ) ^ K ∣ (parityVec r n : ℤ) - (parityVec K n : ℤ) := by
          have hsub := parityVec_dvd_sub (n := n) hle
          have hple : parityVec K n ≤ parityVec r n := parityVec_mono hle
          have hcast : (parityVec r n : ℤ) - (parityVec K n : ℤ) =
              ((parityVec r n - parityVec K n : ℕ) : ℤ) := by omega
          rw [hcast]
          exact_mod_cast hsub
        have hd2 : (2 : ℤ) ^ K ∣ (2 : ℤ) ^ r := pow_dvd_pow (2 : ℤ) hle
        have heq : 3 * (parityVec K n : ℤ) - (3 * (parityVec r n : ℤ) - (2 : ℤ) ^ r) =
            (2 : ℤ) ^ r - 3 * ((parityVec r n : ℤ) - (parityVec K n : ℤ)) := by ring
        rw [heq]
        exact dvd_sub hd2 (dvd_mul_of_dvd_right hd1 3)
    · rintro ⟨z, hz⟩
      set K₀ : ℕ := z.natAbs + 1
      have hpowK₀ : |z| < (2 : ℤ) ^ K₀ := by
        have hlt1 : z.natAbs < 2 ^ K₀ := by
          have := Nat.lt_two_pow_self (n := K₀); omega
        have habs : |z| = (z.natAbs : ℤ) := Int.abs_eq_natAbs z
        rw [habs]; exact_mod_cast hlt1
      let q : ℕ → ℤ := fun K => (3 * (parityVec K n : ℤ) - z) / (2 : ℤ) ^ K
      have hq_mul : ∀ K, (2 : ℤ) ^ K * q K = 3 * (parityVec K n : ℤ) - z := fun K =>
        Int.mul_ediv_cancel' (hz K)
      have hq_range : ∀ K, K₀ ≤ K → 0 ≤ q K ∧ q K ≤ 3 := by
        intro K hK
        have hp : (0 : ℤ) < (2 : ℤ) ^ K := by positivity
        have hlt : (parityVec K n : ℤ) < (2 : ℤ) ^ K := by exact_mod_cast parityVec_lt' K n
        have hpow_le : (2 : ℤ) ^ K₀ ≤ (2 : ℤ) ^ K :=
          pow_le_pow_right₀ (by norm_num) hK
        have hz1 : -((2 : ℤ) ^ K) < z := by linarith [neg_abs_le z]
        have hz2 : z < (2 : ℤ) ^ K := lt_of_le_of_lt (le_abs_self z) (lt_of_lt_of_le hpowK₀ hpow_le)
        have hlo : -((2 : ℤ) ^ K) < (2 : ℤ) ^ K * q K := by
          rw [hq_mul K]; linarith [Int.natCast_nonneg (parityVec K n)]
        have hhi : (2 : ℤ) ^ K * q K < 4 * (2 : ℤ) ^ K := by
          rw [hq_mul K]; linarith
        constructor <;> nlinarith
      have hq_step : ∀ K, 2 * q (K + 1) = q K + 3 * ((T_iter K n % 2 : ℕ) : ℤ) := by
        intro K
        have hp : (0 : ℤ) < (2 : ℤ) ^ K := by positivity
        have hm1 := hq_mul K
        have hm2 := hq_mul (K + 1)
        rw [parityVec_succ'] at hm2
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hm2
        have hpow : (2 : ℤ) ^ (K + 1) = (2 : ℤ) ^ K * 2 := by ring
        rw [hpow] at hm2
        nlinarith
      have hq_zero_stay : ∀ K, q K = 0 → ∀ j, T_iter (K + j) n % 2 = 0 ∧ q (K + j) = 0 := by
        intro K hqK j
        induction j with
        | zero =>
          have hs := hq_step K
          have hbm : T_iter K n % 2 < 2 := Nat.mod_lt _ (by omega)
          have hq0 : T_iter K n % 2 = 0 := by omega
          exact ⟨by simpa using hq0, by simpa using hqK⟩
        | succ j ih =>
          have hs := hq_step (K + j)
          have hqnext : q (K + (j + 1)) = 0 := by
            have := ih.1; have := ih.2
            rw [show K + (j + 1) = (K + j) + 1 by omega]; omega
          have hs2 := hq_step (K + (j + 1))
          have hbm2 : T_iter (K + (j + 1)) n % 2 < 2 := Nat.mod_lt _ (by omega)
          exact ⟨by omega, hqnext⟩
      have hq_three_stay : ∀ K, q K = 3 → ∀ j, T_iter (K + j) n % 2 = 1 ∧ q (K + j) = 3 := by
        intro K hqK j
        induction j with
        | zero =>
          have hs := hq_step K
          have hbm : T_iter K n % 2 < 2 := Nat.mod_lt _ (by omega)
          have hq1 : T_iter K n % 2 = 1 := by omega
          exact ⟨by simpa using hq1, by simpa using hqK⟩
        | succ j ih =>
          have hs := hq_step (K + j)
          have hqnext : q (K + (j + 1)) = 3 := by
            have := ih.1; have := ih.2
            rw [show K + (j + 1) = (K + j) + 1 by omega]; omega
          have hs2 := hq_step (K + (j + 1))
          have hbm2 : T_iter (K + (j + 1)) n % 2 < 2 := Nat.mod_lt _ (by omega)
          exact ⟨by omega, hqnext⟩
      have hq_one_alt : ∀ K, q K = 1 →
          ∀ j, T_iter (K + j) n % 2 = (j + 1) % 2 ∧ q (K + j) = if j % 2 = 0 then 1 else 2 := by
        intro K hqK j
        induction j with
        | zero =>
          have hs := hq_step K
          have hbm : T_iter K n % 2 < 2 := Nat.mod_lt _ (by omega)
          exact ⟨by simpa using (by omega : T_iter K n % 2 = 1), by simpa using hqK⟩
        | succ j ih =>
          have hs := hq_step (K + j)
          have hqnext : q (K + (j + 1)) = if (j + 1) % 2 = 0 then 1 else 2 := by
            rw [show K + (j + 1) = (K + j) + 1 by omega]
            by_cases he : j % 2 = 0
            · have h1' : (j + 1) % 2 = 1 := by omega
              have hb := ih.1; have hqv := ih.2
              simp only [he, ↓reduceIte, h1', show ¬ ((1 : ℕ) = 0) by decide] at hb hqv ⊢
              omega
            · have h0' : (j + 1) % 2 = 0 := by omega
              have hb := ih.1; have hqv := ih.2
              simp only [he, ↓reduceIte, h0'] at hb hqv ⊢
              omega
          have hs2 := hq_step (K + (j + 1))
          have hbm2 : T_iter (K + (j + 1)) n % 2 < 2 := Nat.mod_lt _ (by omega)
          refine ⟨?_, hqnext⟩
          by_cases he : (j + 1) % 2 = 0
          · simp only [he, ↓reduceIte] at hqnext; omega
          · simp only [he, ↓reduceIte] at hqnext; omega
      obtain ⟨hlo, hhi⟩ := hq_range K₀ le_rfl
      have hcases : q K₀ = 0 ∨ q K₀ = 1 ∨ q K₀ = 2 ∨ q K₀ = 3 := by omega
      rcases hcases with h0 | h1' | h2' | h3'
      · exfalso
        have hall0 := hq_zero_stay K₀ h0
        have hm0 : T_iter K₀ n = 0 := eq_of_parityVec_all_eq fun j => by
          rw [← T_iter_add', (hall0 j).1, T_iter_zero_eq]
        have hmpos := T_iter_pos K₀ hn
        omega
      · exact h2.mpr ⟨K₀, fun j => (hq_one_alt K₀ h1' j).1⟩
      · have hs := hq_step K₀
        have hbm : T_iter K₀ n % 2 < 2 := Nat.mod_lt _ (by omega)
        have hq1 : q (K₀ + 1) = 1 := by omega
        exact h2.mpr ⟨K₀ + 1, fun j => (hq_one_alt (K₀ + 1) hq1 j).1⟩
      · exfalso
        have hall1 := hq_three_stay K₀ h3'
        exact not_all_odd_orbit (T_iter K₀ n) fun j => by rw [← T_iter_add']; exact (hall1 j).1
  have h4 : (∃ r : ℕ, T_iter r n = 1) ↔
      (∃ r : ℕ, 3 ^ onesCount r n * n + compressedCarry r n = 2 ^ r) := by
    constructor <;> rintro ⟨r, hr⟩ <;> refine ⟨r, ?_⟩
    · have ha := (terras_compressed_bridge r n).2.1
      rw [hr, mul_one] at ha; exact ha.symm
    · have ha := (terras_compressed_bridge r n).2.1
      rw [hr] at ha
      have hpos : 0 < 2 ^ r := by positivity
      nlinarith
  exact ⟨h1, h2, h3, h4⟩

/-! ### 3.2 De Mol's 3-symbol, deletion-`2` tag system simulating shortcut Collatz -/

/-- The 3-symbol alphabet `{α, c, y}` of De Mol's (2008) Collatz `2`-tag system. -/
inductive DeMolSym : Type
  | α | c | y
  deriving DecidableEq, Repr

/-- Production rules of De Mol's `2`-tag system: `α ↦ cy`, `c ↦ α`, `y ↦ ααα`. -/
def deMolProd : DeMolSym → List DeMolSym
  | .α => [.c, .y]
  | .c => [.α]
  | .y => [.α, .α, .α]

/-- Single step of De Mol's deletion-`2` tag system: delete the first two symbols and append the
production of the first symbol. Words of length `< 2` halt. -/
inductive DeMolStep : List DeMolSym → List DeMolSym → Prop
  | step (s₁ s₂ : DeMolSym) (rest : List DeMolSym) :
      DeMolStep (s₁ :: s₂ :: rest) (rest ++ deMolProd s₁)

/-- Reflexive-transitive reachability under De Mol's `2`-tag system. -/
def DeMolReaches : List DeMolSym → List DeMolSym → Prop :=
  Relation.ReflTransGen DeMolStep

/-- Exact `k`-step reachability under De Mol's `2`-tag system. -/
inductive DeMolSteps : ℕ → List DeMolSym → List DeMolSym → Prop
  | zero (w : List DeMolSym) : DeMolSteps 0 w w
  | succ {k : ℕ} {w₁ w₂ w₃ : List DeMolSym} :
      DeMolStep w₁ w₂ → DeMolSteps k w₂ w₃ → DeMolSteps (k + 1) w₁ w₃

/-- A word is halting iff no `DeMolStep` applies to it (i.e. length `< 2`). -/
def DeMolHalting (w : List DeMolSym) : Prop :=
  ∀ w', ¬ DeMolStep w w'

private lemma deMolStep_det {w w₁ w₂ : List DeMolSym}
    (h1 : DeMolStep w w₁) (h2 : DeMolStep w w₂) : w₁ = w₂ := by
  cases h1; cases h2; rfl

private lemma deMolHalting_singleton (s : DeMolSym) : DeMolHalting [s] := by
  intro w h; cases h

private lemma deMolSteps_trans {k₁ k₂ : ℕ} {w₁ w₂ w₃ : List DeMolSym}
    (h1 : DeMolSteps k₁ w₁ w₂) (h2 : DeMolSteps k₂ w₂ w₃) : DeMolSteps (k₁ + k₂) w₁ w₃ := by
  induction h1 with
  | zero _ => simpa using h2
  | succ hs _ ih =>
    rw [Nat.succ_add]
    exact DeMolSteps.succ hs (ih h2)

private lemma deMolSteps_to_reaches {k : ℕ} {w₁ w₂ : List DeMolSym}
    (h : DeMolSteps k w₁ w₂) : DeMolReaches w₁ w₂ := by
  induction h with
  | zero _ => exact Relation.ReflTransGen.refl
  | succ hs _ ih => exact Relation.ReflTransGen.head hs ih

private lemma deMolReaches_to_steps {w₁ w₂ : List DeMolSym}
    (h : DeMolReaches w₁ w₂) : ∃ k : ℕ, DeMolSteps k w₁ w₂ := by
  induction h with
  | refl => exact ⟨0, DeMolSteps.zero _⟩
  | tail _ hs ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, deMolSteps_trans hk (DeMolSteps.succ hs (DeMolSteps.zero _))⟩

private lemma deMolSteps_split_of_halting {k d : ℕ} {w u t : List DeMolSym}
    (ht : DeMolHalting t) (hk : DeMolSteps k w t) (hd : DeMolSteps d w u) :
    d ≤ k ∧ DeMolSteps (k - d) u t := by
  induction hd generalizing k with
  | zero _ => exact ⟨Nat.zero_le k, by simpa using hk⟩
  | succ hs _ ih =>
    cases hk with
    | zero => exact False.elim (ht _ hs)
    | succ hs' hk' =>
      have heq := deMolStep_det hs hs'
      subst heq
      obtain ⟨hle, hrem⟩ := ih hk'
      exact ⟨Nat.succ_le_succ hle, by simpa using hrem⟩

/-- `m`-fold concatenation of a fixed block `u`. -/
def repBlock (u : List DeMolSym) (m : ℕ) : List DeMolSym :=
  (List.replicate m u).flatten

private lemma repBlock_zero (u : List DeMolSym) : repBlock u 0 = [] := rfl

private lemma repBlock_succ_left (u : List DeMolSym) (m : ℕ) :
    repBlock u (m + 1) = u ++ repBlock u m := rfl

private lemma repBlock_singleton (s : DeMolSym) (m : ℕ) :
    repBlock [s] m = List.replicate m s := by
  induction m with
  | zero => rfl
  | succ m ih => simp [repBlock_succ_left, List.replicate_succ, ih]

private lemma repBlock_pair_same (s : DeMolSym) (m : ℕ) :
    repBlock [s, s] m = List.replicate (2 * m) s := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [repBlock_succ_left, ih, show 2 * (m + 1) = (2 * m) + 1 + 1 by omega]
    simp [List.replicate_succ]

private lemma repBlock_triple_same (s : DeMolSym) (m : ℕ) :
    repBlock [s, s, s] m = List.replicate (3 * m) s := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [repBlock_succ_left, ih, show 3 * (m + 1) = (3 * m) + 1 + 1 + 1 by omega]
    simp [List.replicate_succ]

private lemma deMolSteps_pump (s₁ s₂ : DeMolSym) (k : ℕ) (mid acc : List DeMolSym) :
    DeMolSteps k (repBlock [s₁, s₂] k ++ mid ++ acc)
      (mid ++ acc ++ repBlock (deMolProd s₁) k) := by
  induction k generalizing acc with
  | zero => simp [repBlock_zero]; exact DeMolSteps.zero _
  | succ k ih =>
    have h1 : repBlock [s₁, s₂] (k + 1) ++ mid ++ acc =
        s₁ :: s₂ :: (repBlock [s₁, s₂] k ++ mid ++ acc) := by
      simp [repBlock_succ_left, List.append_assoc]
    have h2 : (repBlock [s₁, s₂] k ++ mid ++ acc) ++ deMolProd s₁ =
        repBlock [s₁, s₂] k ++ mid ++ (acc ++ deMolProd s₁) := by
      simp [List.append_assoc]
    have h3 : mid ++ (acc ++ deMolProd s₁) ++ repBlock (deMolProd s₁) k =
        mid ++ acc ++ repBlock (deMolProd s₁) (k + 1) := by
      simp [repBlock_succ_left, List.append_assoc]
    rw [h1]
    refine DeMolSteps.succ (DeMolStep.step s₁ s₂ _) ?_
    rw [h2, ← h3]
    exact ih (acc ++ deMolProd s₁)

private lemma deMol_shift_cy_to_yc (m : ℕ) :
    DeMolSym.y :: (repBlock [.c, .y] m ++ [.c, .y]) = repBlock [.y, .c] (m + 1) ++ [.y] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    calc DeMolSym.y :: (repBlock [.c, .y] (m + 1) ++ [.c, .y])
        = [.y, .c] ++ (DeMolSym.y :: (repBlock [.c, .y] m ++ [.c, .y])) := by
            simp [repBlock_succ_left]
      _ = [.y, .c] ++ (repBlock [.y, .c] (m + 1) ++ [.y]) := by rw [ih]
      _ = repBlock [.y, .c] (m + 2) ++ [.y] := by
            simp [repBlock_succ_left]

private lemma deMol_even_steps (m : ℕ) :
    DeMolSteps (2 * m) (List.replicate (2 * m) .α) (List.replicate m .α) := by
  have p1 : DeMolSteps m (List.replicate (2 * m) .α) (repBlock [.c, .y] m) := by
    have h := deMolSteps_pump .α .α m [] []
    simpa [repBlock_pair_same, deMolProd] using h
  have p2 : DeMolSteps m (repBlock [.c, .y] m) (List.replicate m .α) := by
    have h := deMolSteps_pump .c .y m [] []
    simpa [repBlock_singleton, deMolProd] using h
  have h12 : DeMolSteps (m + m) (List.replicate (2 * m) .α) (List.replicate m .α) :=
    deMolSteps_trans p1 p2
  rwa [show m + m = 2 * m by omega] at h12

private lemma deMol_odd_steps {m : ℕ} (hm : 1 ≤ m) :
    DeMolSteps (2 * m + 2) (List.replicate (2 * m + 1) .α) (List.replicate (3 * m + 2) .α) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hrep1 : List.replicate (2 * (m' + 1) + 1) DeMolSym.α =
      repBlock [.α, .α] (m' + 1) ++ [.α] ++ [] := by
    rw [repBlock_pair_same, List.append_nil, List.replicate_succ']
  have p1 : DeMolSteps (m' + 1) (List.replicate (2 * (m' + 1) + 1) .α)
      ([.α] ++ repBlock [.c, .y] (m' + 1)) := by
    rw [hrep1]
    simpa [deMolProd] using deMolSteps_pump .α .α (m' + 1) [.α] []
  have p2 : DeMolSteps 1 ([.α] ++ repBlock [.c, .y] (m' + 1))
      (repBlock [.y, .c] (m' + 1) ++ [.y]) := by
    have hhead : [.α] ++ repBlock [.c, .y] (m' + 1) =
        DeMolSym.α :: DeMolSym.c :: (DeMolSym.y :: repBlock [.c, .y] m') := by
      simp [repBlock_succ_left]
    rw [hhead]
    refine DeMolSteps.succ (DeMolStep.step .α .c _) ?_
    have htail : (DeMolSym.y :: repBlock [.c, .y] m') ++ deMolProd .α =
        repBlock [.y, .c] (m' + 1) ++ [.y] := by
      simpa [deMolProd] using deMol_shift_cy_to_yc m'
    rw [htail]
    exact DeMolSteps.zero _
  have p3 : DeMolSteps (m' + 1) (repBlock [.y, .c] (m' + 1) ++ [.y])
      ([.y] ++ List.replicate (3 * (m' + 1)) .α) := by
    have h := deMolSteps_pump .y .c (m' + 1) [.y] []
    simpa [deMolProd, repBlock_triple_same] using h
  have p4 : DeMolSteps 1 ([.y] ++ List.replicate (3 * (m' + 1)) .α)
      (List.replicate (3 * (m' + 1) + 2) .α) := by
    have hhead : [.y] ++ List.replicate (3 * (m' + 1)) DeMolSym.α =
        DeMolSym.y :: DeMolSym.α :: List.replicate (3 * m' + 2) .α := by
      rw [show 3 * (m' + 1) = (3 * m' + 2) + 1 by omega, List.replicate_succ]
      rfl
    have htail : List.replicate (3 * m' + 2) DeMolSym.α ++ deMolProd .y =
        List.replicate (3 * (m' + 1) + 2) .α := by
      change List.replicate (3 * m' + 2) DeMolSym.α ++ List.replicate 3 .α =
        List.replicate (3 * (m' + 1) + 2) .α
      rw [← List.replicate_add]
      congr 1
    rw [hhead]
    refine DeMolSteps.succ (DeMolStep.step .y .α _) ?_
    rw [htail]; exact DeMolSteps.zero _
  have htot : (m' + 1) + 1 + (m' + 1) + 1 = 2 * (m' + 1) + 2 := by omega
  rw [← htot]
  exact deMolSteps_trans (deMolSteps_trans (deMolSteps_trans p1 p2) p3) p4

/-- **`de_mol_tag_system_simulates_shortcut_collatz`:**
De Mol's 3-symbol, deletion-`2` tag system (`α ↦ cy`, `c ↦ α`, `y ↦ ααα`) performs exact
step-by-step unary simulation of shortcut Collatz `T`:
- `α^{2m} ⇝^{2m} α^m` for `m ≥ 1`,
- `α^{2m+1} ⇝^{2m+2} α^{3m+2}` for `m ≥ 1`,
- `[α]` (`n = 1`) is halting,
- `α^n` reaches `[α]` iff `α^n` halts at any word iff `n` reaches `1` under `T_iter`. -/
theorem de_mol_tag_system_simulates_shortcut_collatz :
    (∀ m : ℕ, 1 ≤ m → DeMolSteps (2 * m) (List.replicate (2 * m) .α) (List.replicate m .α)) ∧
    (∀ m : ℕ, 1 ≤ m →
      DeMolSteps (2 * m + 2) (List.replicate (2 * m + 1) .α) (List.replicate (3 * m + 2) .α)) ∧
    (∀ n : ℕ, 2 ≤ n → DeMolReaches (List.replicate n .α) (List.replicate (T n) .α)) ∧
    DeMolHalting [.α] ∧
    (∀ n : ℕ, 1 ≤ n →
      (DeMolReaches (List.replicate n .α) [.α] ↔ (∃ r : ℕ, T_iter r n = 1)) ∧
      ((∃ w : List DeMolSym, DeMolReaches (List.replicate n .α) w ∧ DeMolHalting w) ↔
        DeMolReaches (List.replicate n .α) [.α])) := by
  have hstep : ∀ n : ℕ, 2 ≤ n →
      ∃ d : ℕ, 1 ≤ d ∧ DeMolSteps d (List.replicate n .α) (List.replicate (T n) .α) := by
    intro n hn
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : 1 ≤ m := by omega
      have h2m : m + m = 2 * m := by omega
      have hT : T (2 * m) = m := by unfold T; split_ifs <;> omega
      rw [h2m, hT]
      exact ⟨2 * m, by omega, deMol_even_steps m⟩
    · have hm : 1 ≤ m := by omega
      have hT : T (2 * m + 1) = 3 * m + 2 := by unfold T; split_ifs <;> omega
      rw [hT]
      exact ⟨2 * m + 2, by omega, deMol_odd_steps hm⟩
  have hreach_of_T : ∀ n : ℕ, 1 ≤ n → (∃ r : ℕ, T_iter r n = 1) →
      DeMolReaches (List.replicate n .α) [.α] := by
    rintro n hn ⟨r, hr⟩
    induction r generalizing n with
    | zero =>
      simp only [T_iter] at hr
      subst hr
      exact Relation.ReflTransGen.refl
    | succ r ih =>
      by_cases hn1 : n = 1
      · subst hn1; exact Relation.ReflTransGen.refl
      · have hn2 : 2 ≤ n := by omega
        obtain ⟨d, _, hd⟩ := hstep n hn2
        have hTn : 1 ≤ T n := T_pos (by omega)
        exact Relation.ReflTransGen.trans (deMolSteps_to_reaches hd) (ih (T n) hTn hr)
  have hT_of_halt : ∀ n : ℕ, 1 ≤ n →
      (∃ w : List DeMolSym, DeMolReaches (List.replicate n .α) w ∧ DeMolHalting w) →
      ∃ r : ℕ, T_iter r n = 1 := by
    rintro n hn ⟨w, hrew, hhalt⟩
    obtain ⟨k, hk⟩ := deMolReaches_to_steps hrew
    clear hrew
    induction k using Nat.strong_induction_on generalizing n with
    | ind k ih =>
      by_cases hn1 : n = 1
      · exact ⟨0, hn1⟩
      · have hn2 : 2 ≤ n := by omega
        obtain ⟨d, hd1, hds⟩ := hstep n hn2
        obtain ⟨hle, hrem⟩ := deMolSteps_split_of_halting hhalt hk hds
        have hlt : k - d < k := by omega
        obtain ⟨r, hr⟩ := ih (k - d) hlt (T n) (T_pos (by omega)) hrem
        exact ⟨r + 1, hr⟩
  refine ⟨fun m _ => deMol_even_steps m, fun m hm => deMol_odd_steps hm,
    fun n hn => let ⟨_, _, hd⟩ := hstep n hn; deMolSteps_to_reaches hd,
    deMolHalting_singleton .α, ?_⟩
  intro n hn
  constructor
  · constructor
    · intro h; exact hT_of_halt n hn ⟨[.α], h, deMolHalting_singleton .α⟩
    · exact hreach_of_T n hn
  · constructor
    · intro h; exact hreach_of_T n hn (hT_of_halt n hn h)
    · intro h; exact ⟨[.α], h, deMolHalting_singleton .α⟩

/-- **`collatz_conjecture_iff_de_mol_tag_halting`:**
Frozen `Collatz.Conjecture` holds iff De Mol's 3-symbol `2`-tag system reduces every unary input
`α^n` (`n ≥ 1`) to `[α]` (equivalently, halts from every unary input `α^n`, `n ≥ 1`). -/
theorem collatz_conjecture_iff_de_mol_tag_halting :
    (Collatz.Conjecture ↔ ∀ n : ℕ, 1 ≤ n → DeMolReaches (List.replicate n .α) [.α]) ∧
    (Collatz.Conjecture ↔
      ∀ n : ℕ, 1 ≤ n → ∃ w : List DeMolSym, DeMolReaches (List.replicate n .α) w ∧ DeMolHalting w) := by
  have hsim := de_mol_tag_system_simulates_shortcut_collatz.2.2.2.2
  constructor
  · constructor
    · intro hc n hn
      exact (hsim n hn).1.mpr ((reaches_one_collatz_iff_shortcut n).mp (hc n hn))
    · intro hd n hn
      exact (reaches_one_collatz_iff_shortcut n).mpr ((hsim n hn).1.mp (hd n hn))
  · constructor
    · intro hc n hn
      exact (hsim n hn).2.mpr ((hsim n hn).1.mpr ((reaches_one_collatz_iff_shortcut n).mp (hc n hn)))
    · intro hd n hn
      exact (reaches_one_collatz_iff_shortcut n).mpr ((hsim n hn).1.mp ((hsim n hn).2.mp (hd n hn)))

/-! ### 3.3 Complete classification of positive-slope, modulus-`2`, negative-drift affine maps -/

/-- Positive-slope modulus-`2` affine map `F(2k) = a*k + b`, `F(2k + 1) = c*k + d` on `ℤ`. -/
def mod2Map (a b c d : ℤ) (n : ℤ) : ℤ :=
  if n % 2 = 0 then a * (n / 2) + b else c * (n / 2) + d

/-- `k`-fold iteration of `mod2Map a b c d`. -/
def mod2Iter (a b c d : ℤ) : ℕ → ℤ → ℤ
  | 0, n => n
  | k + 1, n => mod2Iter a b c d k (mod2Map a b c d n)

/-- Admissibility of `(a, b, c, d)` as a positive-integer-preserving, positive-slope,
negative-drift modulus-`2` affine map: `a, c ≥ 1`, `a * c < 4`, `1 - a ≤ b`, `1 ≤ d`. -/
def IsAdmissibleNegDriftMod2 (a b c d : ℤ) : Prop :=
  1 ≤ a ∧ 1 ≤ c ∧ a * c < 4 ∧ 1 - a ≤ b ∧ 1 ≤ d

/-- Totality (every positive integer reaches `1`) for `mod2Map a b c d`. -/
def IsTotalMod2 (a b c d : ℤ) : Prop :=
  ∀ n : ℤ, 1 ≤ n → ∃ k : ℕ, mod2Iter a b c d k n = 1

private lemma mod2Iter_add (a b c d : ℤ) (j k : ℕ) (n : ℤ) :
    mod2Iter a b c d (j + k) n = mod2Iter a b c d k (mod2Iter a b c d j n) := by
  induction j generalizing n with
  | zero => simp [mod2Iter]
  | succ j ih =>
    rw [Nat.succ_add, mod2Iter, mod2Iter, ih]

private lemma mod2Iter_fixed {a b c d x : ℤ} (hfix : mod2Map a b c d x = x) (k : ℕ) :
    mod2Iter a b c d k x = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mod2Iter, hfix, ih]

private lemma not_total_of_fixed {a b c d x : ℤ} (hx : 2 ≤ x) (hfix : mod2Map a b c d x = x) :
    ¬ IsTotalMod2 a b c d := by
  intro htot
  obtain ⟨k, hk⟩ := htot x (by omega)
  rw [mod2Iter_fixed hfix k] at hk
  omega

private lemma not_total_of_two_cycle {a b c d x y : ℤ}
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hxy : mod2Map a b c d x = y) (hyx : mod2Map a b c d y = x) :
    ¬ IsTotalMod2 a b c d := by
  have hmem : ∀ k : ℕ, mod2Iter a b c d k x = x ∨ mod2Iter a b c d k x = y := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [mod2Iter_add a b c d k 1 x]
      rcases ih with h | h
      · rw [h]; right; exact hxy
      · rw [h]; left; exact hyx
  intro htot
  obtain ⟨k, hk⟩ := htot x (by omega)
  rcases hmem k with h | h <;> omega

private lemma not_total_of_invariant {a b c d : ℤ} (P : ℤ → Prop) (x₀ : ℤ)
    (hx₀ : 1 ≤ x₀) (hP₀ : P x₀) (hstep : ∀ x, P x → P (mod2Map a b c d x)) (hno1 : ¬ P 1) :
    ¬ IsTotalMod2 a b c d := by
  have hinv : ∀ k : ℕ, P (mod2Iter a b c d k x₀) := by
    intro k
    induction k with
    | zero => exact hP₀
    | succ k ih =>
      rw [mod2Iter_add a b c d k 1 x₀]
      exact hstep _ ih
  intro htot
  obtain ⟨k, hk⟩ := htot x₀ hx₀
  have := hinv k
  rw [hk] at this
  exact hno1 this

private lemma not_total_of_periodic_list {a b c d : ℤ} (L : List ℤ) (hL : L ≠ [])
    (hge2 : ∀ x ∈ L, 2 ≤ x)
    (hclosed : ∀ x ∈ L, mod2Map a b c d x ∈ L) :
    ¬ IsTotalMod2 a b c d := by
  cases L with
  | nil => exact False.elim (hL rfl)
  | cons x₀ xs =>
    exact not_total_of_invariant (fun x => x ∈ x₀ :: xs) x₀
      (by have := hge2 x₀ (by simp); omega) (by simp) hclosed
      (fun h1 => by have := hge2 1 h1; omega)

private lemma mod2Map_1032_eq_T (n : ℕ) : mod2Map 1 0 3 2 (n : ℤ) = (T n : ℤ) := by
  unfold mod2Map T
  by_cases he : n % 2 = 0
  · have heZ : (n : ℤ) % 2 = 0 := by omega
    simp only [he, heZ, ↓reduceIte]; omega
  · have heZ : ¬ ((n : ℤ) % 2 = 0) := by omega
    simp only [he, heZ, ↓reduceIte]; omega

private lemma mod2Iter_1032_eq_T_iter (k n : ℕ) :
    mod2Iter 1 0 3 2 k (n : ℤ) = (T_iter k n : ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [mod2Iter, mod2Map_1032_eq_T, T_iter, ih]

private lemma total_1011 : IsTotalMod2 1 0 1 1 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ℤ) = n := ⟨n.toNat, by omega⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1; exact ⟨0, rfl⟩
    · have hlt : (mod2Map 1 0 1 1 (m : ℤ)).toNat < m := by
        unfold mod2Map; split_ifs <;> omega
      have hpos : 1 ≤ mod2Map 1 0 1 1 (m : ℤ) := by
        unfold mod2Map; split_ifs <;> omega
      have hcast : ((mod2Map 1 0 1 1 (m : ℤ)).toNat : ℤ) = mod2Map 1 0 1 1 (m : ℤ) := by omega
      obtain ⟨k, hk⟩ := ih _ hlt (by omega)
      rw [hcast] at hk
      exact ⟨k + 1, hk⟩

private lemma total_1022 : IsTotalMod2 1 0 2 2 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ℤ) = n := ⟨n.toNat, by omega⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1; exact ⟨0, rfl⟩
    · by_cases he : m % 2 = 0
      · have hstep : mod2Map 1 0 2 2 (m : ℤ) = ((m / 2 : ℕ) : ℤ) := by
          unfold mod2Map; split_ifs <;> omega
        obtain ⟨k, hk⟩ := ih (m / 2) (by omega) (by omega)
        exact ⟨k + 1, by rw [mod2Iter, hstep]; exact hk⟩
      · have hstep1 : mod2Map 1 0 2 2 (m : ℤ) = ((m + 1 : ℕ) : ℤ) := by
          unfold mod2Map; split_ifs <;> omega
        have hstep2 : mod2Map 1 0 2 2 ((m + 1 : ℕ) : ℤ) = (((m + 1) / 2 : ℕ) : ℤ) := by
          unfold mod2Map; split_ifs <;> omega
        obtain ⟨k, hk⟩ := ih ((m + 1) / 2) (by omega) (by omega)
        exact ⟨k + 2, by rw [mod2Iter, hstep1, mod2Iter, hstep2]; exact hk⟩

private lemma total_2m111 : IsTotalMod2 2 (-1) 1 1 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ℤ) = n := ⟨n.toNat, by omega⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1; exact ⟨0, rfl⟩
    · have hlt : (mod2Map 2 (-1) 1 1 (m : ℤ)).toNat < m := by
        unfold mod2Map; split_ifs <;> omega
      have hpos : 1 ≤ mod2Map 2 (-1) 1 1 (m : ℤ) := by
        unfold mod2Map; split_ifs <;> omega
      have hcast : ((mod2Map 2 (-1) 1 1 (m : ℤ)).toNat : ℤ) = mod2Map 2 (-1) 1 1 (m : ℤ) := by omega
      obtain ⟨k, hk⟩ := ih _ hlt (by omega)
      rw [hcast] at hk
      exact ⟨k + 1, hk⟩

/-- Certified control-cycle witnesses for `3n - 1` (`5`, `17`) and `3n + 5` (`5`, `19`, `23`, `187`). -/
theorem control_cycle_witnesses_mod2 :
    (mod2Iter 1 0 3 1 3 5 = 5 ∧ mod2Iter 1 0 3 1 11 17 = 17) ∧
    (mod2Iter 1 0 3 4 2 5 = 5 ∧ mod2Iter 1 0 3 4 5 19 = 19 ∧
      mod2Iter 1 0 3 4 5 23 = 23 ∧ mod2Iter 1 0 3 4 27 187 = 187) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> decide

/-- **`modulus_two_negative_drift_classification`:**
Complete classification of all positive-integer-preserving, positive-slope, negative-drift
modulus-`2` affine maps `F(2k) = a*k + b`, `F(2k+1) = c*k + d` (`a, c ≥ 1`, `a*c < 4`, `1-a ≤ b`,
`1 ≤ d`):
1. The three tuples `(1, 0, 1, 1)`, `(1, 0, 2, 2)`, and `(2, -1, 1, 1)` are unconditionally total.
2. `(1, 0, 3, 2)` is identically shortcut Collatz, so `IsTotalMod2 1 0 3 2 ↔ Collatz.Conjecture`.
3. Every other admissible negative-drift tuple is unconditionally non-total (`¬ IsTotalMod2`),
   including `3n - 1` (`(1, 0, 3, 1)`, obstructed by the certified `5`- and `17`-cycles) and
   `3n + 5` (`(1, 0, 3, 4)`, obstructed by the certified `5`-, `19`-, `23`-, and `187`-cycles).
Consequently, the negative-drift modulus-`2` totality problem reduces to a single Boolean bit:
`Collatz.Conjecture`. -/
theorem modulus_two_negative_drift_classification :
    IsTotalMod2 1 0 1 1 ∧
    IsTotalMod2 1 0 2 2 ∧
    IsTotalMod2 2 (-1) 1 1 ∧
    (IsTotalMod2 1 0 3 2 ↔ Collatz.Conjecture) ∧
    (∀ a b c d : ℤ, IsAdmissibleNegDriftMod2 a b c d →
      (a, b, c, d) ≠ (1, 0, 1, 1) →
      (a, b, c, d) ≠ (1, 0, 2, 2) →
      (a, b, c, d) ≠ (2, -1, 1, 1) →
      (a, b, c, d) ≠ (1, 0, 3, 2) →
      ¬ IsTotalMod2 a b c d) := by
  have hcol : IsTotalMod2 1 0 3 2 ↔ Collatz.Conjecture := by
    constructor
    · intro htot n hn
      obtain ⟨k, hk⟩ := htot (n : ℤ) (by omega)
      rw [mod2Iter_1032_eq_T_iter] at hk
      exact (reaches_one_collatz_iff_shortcut n).mpr ⟨k, by omega⟩
    · intro hc n hn
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ℤ) = n := ⟨n.toNat, by omega⟩
      obtain ⟨r, hr⟩ := (reaches_one_collatz_iff_shortcut m).mp (hc m (by omega))
      exact ⟨r, by rw [mod2Iter_1032_eq_T_iter, hr]; rfl⟩
  refine ⟨total_1011, total_1022, total_2m111, hcol, ?_⟩
  intro a b c d hadm h1 h2 h3 h4
  rcases hadm with ⟨ha, hc, hac, hb, hd⟩
  have hpair : (a = 1 ∧ c = 1) ∨ (a = 1 ∧ c = 2) ∨ (a = 2 ∧ c = 1) ∨
      (a = 3 ∧ c = 1) ∨ (a = 1 ∧ c = 3) := by
    have ha3 : a ≤ 3 := by nlinarith
    have hc3 : c ≤ 3 := by nlinarith
    interval_cases a <;> interval_cases c <;> omega
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- (a, c) = (1, 1), 0 ≤ b, 1 ≤ d
    by_cases hb0 : b = 0
    · subst hb0
      have hd2 : 2 ≤ d := by
        by_contra hlt; have hdeq : d = 1 := by omega
        subst hdeq; exact h1 rfl
      exact not_total_of_fixed (x := 2 * d - 1) (by omega) (by unfold mod2Map; split_ifs <;> omega)
    · have hb1 : 1 ≤ b := by omega
      exact not_total_of_fixed (x := 2 * b) (by omega) (by unfold mod2Map; split_ifs <;> omega)
  · -- (a, c) = (1, 2), 0 ≤ b, 1 ≤ d
    by_cases hb0 : b = 0
    · subst hb0
      by_cases hdo : d % 2 = 1
      · exact not_total_of_invariant (fun x => 3 ≤ x ∧ x % 2 = 1) 3 (by omega) (by omega)
          (fun x ⟨hx3, hxo⟩ => by unfold mod2Map; split_ifs <;> omega)
          (by omega)
      · have hd4 : 4 ≤ d := by
          by_contra hlt; have hdeq : d = 2 := by omega
          subst hdeq; exact h2 rfl
        exact not_total_of_two_cycle (x := d - 1) (y := 2 * d - 2) (by omega) (by omega)
          (by unfold mod2Map; split_ifs <;> omega)
          (by unfold mod2Map; split_ifs <;> omega)
    · have hb1 : 1 ≤ b := by omega
      exact not_total_of_fixed (x := 2 * b) (by omega) (by unfold mod2Map; split_ifs <;> omega)
  · -- (a, c) = (2, 1), -1 ≤ b, 1 ≤ d
    by_cases hd1 : d = 1
    · subst hd1
      by_cases hbe : b % 2 = 0
      · exact not_total_of_invariant (fun x => 2 ≤ x ∧ x % 2 = 0) 2 (by omega) (by omega)
          (fun x ⟨hx2, hxe⟩ => by unfold mod2Map; simp [hxe]; omega)
          (by omega)
      · have hb1 : 1 ≤ b := by
          by_contra hlt; have hbeq : b = -1 := by omega
          subst hbeq; exact h3 rfl
        exact not_total_of_two_cycle (x := b + 1) (y := 2 * b + 1) (by omega) (by omega)
          (by unfold mod2Map; split_ifs <;> omega)
          (by unfold mod2Map; split_ifs <;> omega)
    · have hd2 : 2 ≤ d := by omega
      exact not_total_of_fixed (x := 2 * d - 1) (by omega) (by unfold mod2Map; split_ifs <;> omega)
  · -- (a, c) = (3, 1), -2 ≤ b, 1 ≤ d
    by_cases hd1 : d = 1
    · subst hd1
      by_cases hbm2 : b = -2
      · subst hbm2
        exact not_total_of_fixed (x := 4) (by omega) (by decide)
      · have hbm1 : -1 ≤ b := by omega
        exact not_total_of_invariant (fun x => 2 ≤ x) 2 (by omega) (by omega)
          (fun x hx => by unfold mod2Map; split_ifs <;> omega)
          (by omega)
    · have hd2 : 2 ≤ d := by omega
      exact not_total_of_fixed (x := 2 * d - 1) (by omega) (by unfold mod2Map; split_ifs <;> omega)
  · -- (a, c) = (1, 3), 0 ≤ b, 1 ≤ d
    by_cases hb0 : b = 0
    · subst hb0
      by_cases hd1 : d = 1
      · subst hd1
        exact not_total_of_periodic_list [5, 7, 10] (by decide)
          (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> omega)
          (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> decide)
      · have hd3 : 3 ≤ d := by
          by_contra hlt; have hdeq : d = 2 := by omega
          subst hdeq; exact h4 rfl
        exact not_total_of_two_cycle (x := 2 * d - 3) (y := 4 * d - 6) (by omega) (by omega)
          (by unfold mod2Map; split_ifs <;> omega)
          (by unfold mod2Map; split_ifs <;> omega)
    · have hb1 : 1 ≤ b := by omega
      exact not_total_of_fixed (x := 2 * b) (by omega) (by unfold mod2Map; split_ifs <;> omega)


/-- Certification of all 8 classic control cycles across `3n + 1`, `3n - 1`, `3n + 5`, and `5n + 1`
via Pillar 1's `reduced_denom_dvd_iff_integer_cycle` (`RealizesCycle`, `redDenom`, and `cycVertex`). -/
theorem eight_control_cycles_realized :
    (RealizesCycle 3 1 [2] ∧ redDenom 3 [2] = 1 ∧ cycVertex 3 1 [2] 0 = 1) ∧
    (RealizesCycle 3 (-1) [1, 2] ∧ redDenom 3 [1, 2] = 1 ∧ cycVertex 3 (-1) [1, 2] 0 = 5) ∧
    (RealizesCycle 3 (-1) [1, 1, 1, 2, 1, 1, 4] ∧
      redDenom 3 [1, 1, 1, 2, 1, 1, 4] = 1 ∧
      cycVertex 3 (-1) [1, 1, 1, 2, 1, 1, 4] 0 = 17) ∧
    (RealizesCycle 3 5 [1, 1, 3] ∧ redDenom 3 [1, 1, 3] = 5 ∧ cycVertex 3 5 [1, 1, 3] 0 = 19) ∧
    (RealizesCycle 3 5 [1, 2, 2] ∧ redDenom 3 [1, 2, 2] = 5 ∧ cycVertex 3 5 [1, 2, 2] 0 = 23) ∧
    (RealizesCycle 3 5 [1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 2, 3, 2, 1, 1, 1, 5] ∧
      redDenom 3 [1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 2, 3, 2, 1, 1, 1, 5] = 5 ∧
      cycVertex 3 5 [1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 2, 3, 2, 1, 1, 1, 5] 0 = 187) ∧
    (RealizesCycle 5 1 [1, 1, 5] ∧ redDenom 5 [1, 1, 5] = 1 ∧ cycVertex 5 1 [1, 1, 5] 0 = 13) ∧
    (RealizesCycle 5 1 [1, 3, 3] ∧ redDenom 5 [1, 3, 3] = 1 ∧ cycVertex 5 1 [1, 3, 3] 0 = 17) := by
  have hcert : ∀ (q d : ℤ) (a : List ℕ), a ≠ [] → (∀ v ∈ a, 1 ≤ v) →
      Odd q → 0 < q → Odd d → redDenom q a ∣ d.natAbs → 0 < d * cycD q a →
      RealizesCycle q d a := fun q d a ha hpos hq hq0 hd hdiv hsign =>
    (reduced_denom_dvd_iff_integer_cycle q d a ha hpos hq hq0 hd).mpr ⟨hdiv, hsign⟩
  refine ⟨⟨?_, by decide, by decide⟩, ⟨?_, by decide, by decide⟩,
    ⟨?_, by decide, by decide⟩, ⟨?_, by decide, by decide⟩,
    ⟨?_, by decide, by decide⟩, ⟨?_, by decide, by decide⟩,
    ⟨?_, by decide, by decide⟩, ⟨?_, by decide, by decide⟩⟩
  · exact hcert 3 1 [2] (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact hcert 3 (-1) [1, 2] (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact hcert 3 (-1) [1, 1, 1, 2, 1, 1, 4] (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact hcert 3 5 [1, 1, 3] (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact hcert 3 5 [1, 2, 2] (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact hcert 3 5 [1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 2, 3, 2, 1, 1, 1, 5] (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact hcert 5 1 [1, 1, 5] (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact hcert 5 1 [1, 3, 3] (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)

/-! ## Axiom Hygiene Verification -/

#print axioms cycQ_append_singleton
#print axioms cycQ_eq_sum
#print axioms cycQ_nonneg
#print axioms cycQ_pos
#print axioms cycQ_rotation_cons
#print axioms cycD_rotate
#print axioms cycQ_rotation_step
#print axioms cycD_odd
#print axioms general_cycle_rotation_identity
#print axioms realizes_cycle_equation
#print axioms redDenom_dvd_iff
#print axioms reduced_denom_dvd_iff_integer_cycle
#print axioms ceilS_spec
#print axioms ceilS_unique
#print axioms ceilS_gt
#print axioms primCorridor_finite
#print axioms primCorridor_nonempty
#print axioms min_reduced_denom_tendsto_iff_all_fixed_d_finitely_many
#print axioms valid_raney_upper_bound
#print axioms raney48_strict_counterexample
#print axioms two_three_subgroup_mod_65_not_cyclic
#print axioms bernoulli_four_fold_carry_bound
#print axioms carryX_oddTri
#print axioms carryX_bitQ
#print axioms count_encWord
#print axioms length_encWord
#print axioms bitQ_encWord
#print axioms encWord_injective
#print axioms mem_bitCube
#print axioms bernE_eq_sum
#print axioms four_fold_collision_count_bound
#print axioms additive_energy_bound
#print axioms expSum_second_moment
#print axioms l1_l2_l4_interpolation
#print axioms absolute_fourier_energy_barrier
#print axioms corridor_denominator_lower
#print axioms absolute_fourier_explicit_barrier
#print axioms binomial_mode_bound
#print axioms absolute_fourier_exponential_barrier
#print axioms switch_carry_phase_bound
#print axioms cos_pi_div_seven_sq_le
#print axioms switch_carry_equation
#print axioms switch_carry_nonzero_seventh
#print axioms carry_vector_injective
#print axioms block_phase_moment_bound
#print axioms switch_phase_sum_lt_one
#print axioms switch_subset_sums_cover
#print axioms strictRaney_isPrimitive
#print axioms three_mul_lt_two_mul_ceilS
#print axioms switchWord_mem_primCorridor
#print axioms switch_pair_linearity
#print axioms switch_carry_block_equidistribution
#print axioms switch_carry_equidistribution_instance
#print axioms valid_raney_upper_bound_and_counterexamples
#print axioms reaches_one_collatz_iff_shortcut
#print axioms bernstein_basin_one_characterization
#print axioms de_mol_tag_system_simulates_shortcut_collatz
#print axioms collatz_conjecture_iff_de_mol_tag_halting
#print axioms control_cycle_witnesses_mod2
#print axioms modulus_two_negative_drift_classification
#print axioms eight_control_cycles_realized

end Collatz.Wave36.CycleFinitenessBarriersAndConwayBoundary
