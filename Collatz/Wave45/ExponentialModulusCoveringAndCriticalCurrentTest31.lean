import Collatz.Statement
import Collatz.Wave34.DecoupledEscapeEnergyAndCycleProjection
import Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly
import Collatz.Wave36.CycleFinitenessBarriersAndConwayBoundary
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option Elab.async false

/-!
# Wave 45B — Exponential-Modulus Covering Theorem (`log₂ m ≤ (2/3(log₂ 3 - 1) - η) K`), `r ≤ 4` Almost-Primality Consequence, & Test 31 Critical Weighted-Current Threshold (`b ≤ 2` vs `b > 2`)

`Collatz.Conjecture` remains **open**. Every theorem in this module is 100% unconditional (except
the explicitly stated zero-axiom hypothesis `HasTernaryWeakL2Tail` in Pillar 3), with ZERO
`sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, zero warnings, and strictly
targeted imports.

## Pillar 1 — Exponential-Modulus Covering Theorem, `r ≤ 4` Almost-Primality, & `K=41, S=65, b=29` Witness
- **Stage 1 (Low-Fourier-Energy Block Family `𝒜`):** Compositions of `n = 2k` into `k` positive
  parts, exact injectivity `a ↦ Q(a)` at fixed `(k, n)`, hypergeometric expectation bound
  `E[√(Q / 2^n)] ≤ 2^{-1/2} ∑ ((1+√3)/(2√2))^d`, Markov selection `|𝒜| ≥ 2^n / (12 √n)`, and
  Parseval `L²` Fourier energy `∑_{t : ZMod m} ‖F(t)‖² ≤ C₁ √n`.
- **Stage 2 (Three Independent Blocks + Moving Spacer + `12 ↔ 21` Switches + Dispersed Marker):**
  High-conductor `h²`-distinctness (`q > 2^{n^{9/10}}`) and Cauchy–Schwarz decay `≤ C₂ n^{3/4} / h`,
  plus strict Raney and `≥ c_η K` cyclic-lag dispersion via a `{B+1, B+2}` marker interval.
- **Stage 3 (Low-Conductor Switch Killing & Full Residue Covering):** Diophantine run-length bound
  `L₀ = ⌈n^{9/10}⌉ + 2` forcing `dist((8/9)^j t / m, ℤ) ≥ 1/17`, stretched-exponential switch
  product `≤ cos(π/17)^{⌊w / L₀⌋}`, Fourier inversion `∑_{t ≠ 0} ‖μ̂(t)‖ < 1`, and full residue
  covering for every `m` with `Nat.Coprime m 6` and `log₂ m ≤ (2/3 (log₂ 3 - 1) - η) K`.
- **Stage 4 (Almost-Primality & Dispersed Coprime Witness):** Unconditional deduction that a
  `D^{1 - o(1)}` height lower bound on dispersed coprime ceiling-corridor words forces `D` to have
  `D^θ`-smooth part `D^{o(1)}` and at most `4` prime factors `> D^θ` for any
  `θ ∈ (1/5, 2/3 (1 - log₃ 2))`; plus exact certification of `K = 41, S = 65, b = 29 < D^{1/12}`.

## Pillar 2 — Test 31 Positive Theorem (`b ≤ 2` Critical Weighted-Current Equivalence on Frozen `Collatz.iter`)
- Exact shortcut recurrence for `syrDensity`, exact increment `M_k - M_{k-1}`, unconditional linear
  growth `M_k ≥ c₁ k` (and exact values `5/3, 15/7`), plus quintic `5x+1` contrast `1/4 + 5/4 = 3/2`.
- Critical off-cycle shell energy `E_N ≥ c_v N log N` via the log-shell functional `μ_N`, binary
  parity-vector bijection, and Cesàro variance decay.
- Exact equivalence `∀ b ≤ 2, ((∀ j, IsGroundedConserved j → energyENN b j < ⊤ → j = 0) ↔ NoNontrivialCollatzCycles)`.

## Pillar 3 — Test 31 Barrier (`b > 2` Infinite-Dimensional Spurious Currents Inside `Basin(1)`)
- Infinite family of twin basin-of-`1` vertices `v_r = 2^{6r+3}`, `u_r = (2 v_r - 1)/3`,
  `w_r = (32 v_r - 1)/3` on frozen `Collatz.iter` with pairwise disjoint inverse cones and bridges.
- General sustainable-capacity inverse-flow theorem (`C₀ = W`, `C_{r+1} = min(W, T_* C_r)`).
- Under explicit hypothesis `HasTernaryWeakL2Tail`, for every `b > 2`, an infinite linearly
  independent family `{j_r}` of nonzero grounded conserved currents supported strictly inside
  `Basin(1)` with `E_b(j_r) < ∞`.
-/

namespace Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31

open Collatz
open Collatz.Wave34.DecoupledEscapeEnergyAndCycleProjection
open Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly
open Collatz.Wave36.CycleFinitenessBarriersAndConwayBoundary
open Filter Topology
open scoped BigOperators Classical

/-! ## Pillar 1 — Exponential-Modulus Covering Theorem, `r ≤ 4` Almost-Primality, & `K=41, S=65, b=29` Witness -/

section Pillar1Covering

/-! ### Stage 1: Compositions, Exact `Q` Injectivity, Hypergeometric Moment, & Parseval Energy -/

/-- Exact `cycQ` append formula for multiplier `q`. -/
private lemma cycQ_append_45b (q : ℤ) (u v : List ℕ) :
    cycQ q (u ++ v) = q ^ v.length * cycQ q u + 2 ^ u.sum * cycQ q v := by
  induction u with
  | nil => simp [cycQ]
  | cons x t ih =>
    simp only [List.cons_append, cycQ, ih, List.length_append, List.sum_cons, pow_add]
    ring

/-- For any nonempty positive word `a`, `cycQ 3 a` is odd. -/
private lemma cycQ_three_odd {a : List ℕ} (ha : a ≠ []) (hpos : ∀ x ∈ a, 1 ≤ x) :
    Odd (cycQ 3 a) := by
  cases a with
  | nil => exact absurd rfl ha
  | cons x t =>
    simp only [cycQ]
    have hx : 1 ≤ x := hpos x (by simp)
    have h2 : Even ((2 : ℤ) ^ x * cycQ 3 t) := by
      have : (2 : ℤ) ∣ (2 : ℤ) ^ x := dvd_pow_self 2 (by omega)
      obtain ⟨m, hm⟩ := this
      exact ⟨m * cycQ 3 t, by rw [hm]; ring⟩
    have h3 : Odd ((3 : ℤ) ^ t.length) := Odd.pow (by decide)
    exact h3.add_even h2

/-- **Stage 1A (Exact Injectivity of `a ↦ Q(a)` at Fixed `(k, n)`):**
Two positive compositions of the same length `k` and same sum `n` with the same Collatz numerator
`cycQ 3` must be identical. -/
theorem comp_cycQ_injective {a b : List ℕ}
    (hlen : a.length = b.length) (hsum : a.sum = b.sum)
    (ha : ∀ x ∈ a, 1 ≤ x) (hb : ∀ x ∈ b, 1 ≤ x)
    (hQ : cycQ 3 a = cycQ 3 b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x t ih =>
    cases b with
    | nil => simp at hlen
    | cons y u =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.sum_cons] at hsum
      cases t with
      | nil =>
        cases u with
        | nil =>
          simp only [List.sum_nil, add_zero] at hsum
          rw [hsum]
        | cons _ _ => simp at hlen
      | cons x' t' =>
        cases u with
        | nil => simp at hlen
        | cons y' u' =>
          have hQ' : (3 : ℤ) ^ (x' :: t').length + (2 : ℤ) ^ x * cycQ 3 (x' :: t') =
              (3 : ℤ) ^ (y' :: u').length + (2 : ℤ) ^ y * cycQ 3 (y' :: u') := hQ
          rw [hlen] at hQ'
          have hmul : (2 : ℤ) ^ x * cycQ 3 (x' :: t') = (2 : ℤ) ^ y * cycQ 3 (y' :: u') := by
            linarith
          have hQt_pos : 0 < cycQ 3 (x' :: t') := cycQ_pos (by norm_num) (List.cons_ne_nil _ _)
          have hQu_pos : 0 < cycQ 3 (y' :: u') := cycQ_pos (by norm_num) (List.cons_ne_nil _ _)
          have hQt_odd : Odd (cycQ 3 (x' :: t')) :=
            cycQ_three_odd (List.cons_ne_nil _ _) (fun z hz => ha z (List.mem_cons_of_mem _ hz))
          have hQu_odd : Odd (cycQ 3 (y' :: u')) :=
            cycQ_three_odd (List.cons_ne_nil _ _) (fun z hz => hb z (List.mem_cons_of_mem _ hz))
          have hxy : x = y := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have h2 : (2 : ℤ) ^ y = (2 : ℤ) ^ x * (2 : ℤ) ^ (y - x) := by
                rw [← pow_add, Nat.add_sub_of_le hlt.le]
              rw [h2, mul_assoc] at hmul
              have hcancel : cycQ 3 (x' :: t') = (2 : ℤ) ^ (y - x) * cycQ 3 (y' :: u') :=
                mul_left_cancel₀ (by positivity) hmul
              have hev : Even (cycQ 3 (x' :: t')) := by
                rw [hcancel]
                have hd : (2 : ℤ) ∣ (2 : ℤ) ^ (y - x) := dvd_pow_self 2 (by omega)
                obtain ⟨m, hm⟩ := hd
                exact ⟨m * cycQ 3 (y' :: u'), by rw [hm]; ring⟩
              exact (Int.not_even_iff_odd.mpr hQt_odd) hev
            · have h2 : (2 : ℤ) ^ x = (2 : ℤ) ^ y * (2 : ℤ) ^ (x - y) := by
                rw [← pow_add, Nat.add_sub_of_le hgt.le]
              rw [h2, mul_assoc] at hmul
              have hcancel : (2 : ℤ) ^ (x - y) * cycQ 3 (x' :: t') = cycQ 3 (y' :: u') :=
                mul_left_cancel₀ (by positivity) hmul
              have hev : Even (cycQ 3 (y' :: u')) := by
                rw [← hcancel]
                have hd : (2 : ℤ) ∣ (2 : ℤ) ^ (x - y) := dvd_pow_self 2 (by omega)
                obtain ⟨m, hm⟩ := hd
                exact ⟨m * cycQ 3 (x' :: t'), by rw [hm]; ring⟩
              exact (Int.not_even_iff_odd.mpr hQu_odd) hev
          subst hxy
          have hQtu : cycQ 3 (x' :: t') = cycQ 3 (y' :: u') :=
            mul_left_cancel₀ (by positivity) hmul
          have hstu : (x' :: t').sum = (y' :: u').sum := by omega
          have htu := ih hlen hstu (fun z hz => ha z (List.mem_cons_of_mem _ hz))
            (fun z hz => hb z (List.mem_cons_of_mem _ hz)) hQtu
          rw [htu]

/-- Convert a `(k - 1)`-subset `S ⊆ {1, ..., 2k - 1}` into a composition of `2k` into `k`
positive parts whose partial sums are `0 < P_1 < ... < P_{k-1} < 2k`. -/
def compOfSubset (k : ℕ) (S : Finset ℕ) : List ℕ :=
  let L := S.sort (· ≤ ·)
  let pts := 0 :: (L ++ [2 * k])
  (List.range k).map fun j => pts.getD (j + 1) 0 - pts.getD j 0

/-- The Finset of all `(k - 1)`-subsets of `{1, ..., 2k - 1}` (indexing compositions of `2k` into
`k` positive parts). -/
def compSubsets (k : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 (2 * k - 1)).powersetCard (k - 1)

private lemma compSubsets_card (k : ℕ) (hk : 1 ≤ k) :
    (compSubsets k).card = Nat.choose (2 * k - 1) (k - 1) := by
  unfold compSubsets
  rw [Finset.card_powersetCard, Nat.card_Icc]
  have h : 2 * k - 1 + 1 - 1 = 2 * k - 1 := by omega
  rw [h]

private lemma compOfSubset_pts_sorted {k : ℕ} (hk : 1 ≤ k) {S : Finset ℕ}
    (hS : S ∈ compSubsets k) :
    let pts := 0 :: (S.sort (· ≤ ·) ++ [2 * k])
    pts.length = k + 1 ∧
    pts.getD 0 0 = 0 ∧
    pts.getD k 0 = 2 * k ∧
    (∀ j < k, pts.getD j 0 < pts.getD (j + 1) 0) ∧
    (∀ j, 1 ≤ j → j < k → pts.getD j 0 ∈ S) := by
  rw [compSubsets, Finset.mem_powersetCard] at hS
  obtain ⟨hsub, hcard⟩ := hS
  set L := S.sort (· ≤ ·) with hL_def
  have hLlen : L.length = k - 1 := by rw [hL_def, Finset.length_sort, hcard]
  have hLmem : ∀ x ∈ L, x ∈ S := fun x hx => (Finset.mem_sort (· ≤ ·)).mp hx
  have hLsorted : L.Pairwise (· < ·) := by
    have hle : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
    have hnd : L.Pairwise (· ≠ ·) := S.sort_nodup (· ≤ ·)
    exact (hle.and hnd).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  have hLbounds : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 2 * k - 1 := fun x hx => by
    have := hsub (hLmem x hx)
    rw [Finset.mem_Icc] at this
    exact this
  set pts := 0 :: (L ++ [2 * k])
  have hplen : pts.length = k + 1 := by
    simp only [pts, List.length_cons, List.length_append, List.length_nil, hLlen]
    omega
  have hp0 : pts.getD 0 0 = 0 := rfl
  have hpk : pts.getD k 0 = 2 * k := by
    have hidx : k = (L.length) + 1 := by omega
    simp only [pts, hidx, List.getD_cons_succ]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)]
    simp
  have hget_mid : ∀ j, 1 ≤ j → j < k →
      ∃ hlt : j - 1 < L.length, pts.getD j 0 = L[j - 1]'hlt := by
    intro j hj1 hjk
    have hlt : j - 1 < L.length := by omega
    refine ⟨hlt, ?_⟩
    have hj : j = (j - 1) + 1 := by omega
    conv_lhs => rw [hj]
    simp only [pts, List.getD_cons_succ]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt]
  have hmem_mid : ∀ j, 1 ≤ j → j < k → pts.getD j 0 ∈ S := by
    intro j hj1 hjk
    obtain ⟨hlt, heq⟩ := hget_mid j hj1 hjk
    rw [heq]
    exact hLmem _ (List.getElem_mem hlt)
  have hstrict : ∀ j < k, pts.getD j 0 < pts.getD (j + 1) 0 := by
    intro j hjk
    by_cases hj0 : j = 0
    · subst hj0
      rw [hp0]
      by_cases hk1 : k = 1
      · subst hk1; rw [hpk]; omega
      · obtain ⟨hlt, heq⟩ := hget_mid 1 (by omega) (by omega)
        rw [heq]
        exact (hLbounds _ (List.getElem_mem hlt)).1
    · by_cases hjlast : j + 1 = k
      · rw [hjlast, hpk]
        obtain ⟨hlt, heq⟩ := hget_mid j (by omega) hjk
        rw [heq]
        have := (hLbounds _ (List.getElem_mem hlt)).2
        omega
      · obtain ⟨hlt1, heq1⟩ := hget_mid j (by omega) hjk
        obtain ⟨hlt2, heq2⟩ := hget_mid (j + 1) (by omega) (by omega)
        rw [heq1, heq2]
        exact List.pairwise_iff_getElem.mp hLsorted (j - 1) j hlt1 hlt2 (by omega)
  exact ⟨hplen, hp0, hpk, hstrict, hmem_mid⟩

private lemma compOfSubset_spec {k : ℕ} (hk : 1 ≤ k) {S : Finset ℕ} (hS : S ∈ compSubsets k) :
    let a := compOfSubset k S
    let pts := 0 :: (S.sort (· ≤ ·) ++ [2 * k])
    a.length = k ∧
    a.sum = 2 * k ∧
    (∀ x ∈ a, 1 ≤ x) ∧
    (∀ j ≤ k, (a.take j).sum = pts.getD j 0) := by
  obtain ⟨_, hp0, hpk, hstrict, _⟩ := compOfSubset_pts_sorted hk hS
  set pts := 0 :: (S.sort (· ≤ ·) ++ [2 * k])
  set a := compOfSubset k S
  have hlen : a.length = k := by simp [a, compOfSubset]
  have hpos : ∀ x ∈ a, 1 ≤ x := by
    intro x hx
    simp only [a, compOfSubset, List.mem_map, List.mem_range] at hx
    obtain ⟨j, hjk, rfl⟩ := hx
    have := hstrict j hjk
    change 1 ≤ pts.getD (j + 1) 0 - pts.getD j 0
    omega
  have htake : ∀ j ≤ k, (a.take j).sum = pts.getD j 0 := by
    intro j hj
    induction j with
    | zero =>
      simp only [List.take_zero, List.sum_nil]
      exact hp0.symm
    | succ j ih =>
      have hjk : j < k := by omega
      have htake_step : a.take (j + 1) = a.take j ++ [a.getD j 0] := by
        have hlt : j < a.length := by omega
        rw [List.take_succ_eq_append_getElem hlt, List.getD_eq_getElem _ _ hlt]
      rw [htake_step, List.sum_append, List.sum_singleton, ih (by omega)]
      have hget : a.getD j 0 = pts.getD (j + 1) 0 - pts.getD j 0 := by
        have hlt : j < a.length := by omega
        rw [List.getD_eq_getElem _ _ hlt]
        simp only [a, compOfSubset, List.getElem_map, List.getElem_range]
        rfl
      rw [hget]
      have := hstrict j hjk
      omega
  have hsum : a.sum = 2 * k := by
    have := htake k (le_refl k)
    rw [show a.take k = a by exact List.take_of_length_le (by omega)] at this
    rw [this, hpk]
  exact ⟨hlen, hsum, hpos, htake⟩

/-- `S ↦ compOfSubset k S` is injective on `compSubsets k`. -/
private lemma compOfSubset_injective {k : ℕ} (hk : 1 ≤ k) :
    Set.InjOn (compOfSubset k) (compSubsets k : Set (Finset ℕ)) := by
  intro S₁ hS₁ S₂ hS₂ heq
  have h1 := compOfSubset_spec hk hS₁
  have h2 := compOfSubset_spec hk hS₂
  have hp1 := compOfSubset_pts_sorted hk hS₁
  have hp2 := compOfSubset_pts_sorted hk hS₂
  have hpts_eq : ∀ j, 1 ≤ j → j < k →
      (0 :: (S₁.sort (· ≤ ·) ++ [2 * k])).getD j 0 =
      (0 :: (S₂.sort (· ≤ ·) ++ [2 * k])).getD j 0 := by
    intro j _ hjk
    rw [← h1.2.2.2 j hjk.le, ← h2.2.2.2 j hjk.le, heq]
  -- Two subsets of the same cardinality with equal sorted elements are equal
  ext x
  have hS₁' : S₁ ∈ compSubsets k := hS₁
  have hS₂' : S₂ ∈ compSubsets k := hS₂
  have hmem_iff : ∀ (S : Finset ℕ), S ∈ compSubsets k →
      (x ∈ S ↔ ∃ j, 1 ≤ j ∧ j < k ∧ (0 :: (S.sort (· ≤ ·) ++ [2 * k])).getD j 0 = x) := by
    intro S hS
    have hps := compOfSubset_pts_sorted hk hS
    rw [compSubsets, Finset.mem_powersetCard] at hS
    constructor
    · intro hx
      have hxL : x ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxL
      have hlen : (S.sort (· ≤ ·)).length = k - 1 := by rw [Finset.length_sort, hS.2]
      refine ⟨i + 1, by omega, by omega, ?_⟩
      simp only [List.getD_cons_succ]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi]
    · rintro ⟨j, hj1, hjk, rfl⟩
      exact hps.2.2.2.2 j hj1 hjk
  rw [hmem_iff S₁ hS₁', hmem_iff S₂ hS₂']
  constructor
  · rintro ⟨j, hj1, hjk, hx⟩
    exact ⟨j, hj1, hjk, (hpts_eq j hj1 hjk).symm.trans hx⟩
  · rintro ⟨j, hj1, hjk, hx⟩
    exact ⟨j, hj1, hjk, (hpts_eq j hj1 hjk).trans hx⟩

/-- Upper bound on `cycQ 3 (compOfSubset k S)` by tail occupancy counts `M_d(S)`. -/
private lemma cycQ_compOfSubset_le_tail_sum {k : ℕ} (hk : 1 ≤ k) {S : Finset ℕ}
    (hS : S ∈ compSubsets k) :
    (cycQ 3 (compOfSubset k S) : ℝ) / (2 : ℝ) ^ (2 * k) ≤
      (1 / 2 : ℝ) * ∑ d ∈ Finset.range (2 * k),
        ((1 / 2 : ℝ) ^ d * (3 : ℝ) ^ ((S.filter (fun r => 2 * k - d ≤ r)).card)) := by
  have hspec := compOfSubset_spec hk hS
  have hpts := compOfSubset_pts_sorted hk hS
  set a := compOfSubset k S
  set pts := 0 :: (S.sort (· ≤ ·) ++ [2 * k])
  rw [cycQ_eq_sum 3 a, hspec.1]
  have hSmem := hS
  rw [compSubsets, Finset.mem_powersetCard] at hSmem
  -- For each j < k, let d(j) = 2 * k - 1 - pts.getD j 0 ∈ range (2 * k).
  let f : ℕ → ℕ := fun j => 2 * k - 1 - pts.getD j 0
  have hf_lt : ∀ j ∈ Finset.range k, pts.getD j 0 ≤ 2 * k - 1 := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hj0 : j = 0
    · rw [hj0, hpts.2.1]; omega
    · have hmem : pts.getD j 0 ∈ S := hpts.2.2.2.2 j (by omega) hj
      exact (Finset.mem_Icc.mp (hSmem.1 hmem)).2
  have hf_mem : ∀ j ∈ Finset.range k, f j ∈ Finset.range (2 * k) := by
    intro j hj
    rw [Finset.mem_range]
    have := hf_lt j hj
    dsimp only [f]; omega
  have hf_inj : Set.InjOn f (Finset.range k : Set ℕ) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have hlt_i := hf_lt i (Finset.mem_range.mpr hi)
    have hlt_j := hf_lt j (Finset.mem_range.mpr hj)
    have hpeq : pts.getD i 0 = pts.getD j 0 := by dsimp only [f] at hij; omega
    -- Strict monotonicity of pts on [0, k]
    have hmono : ∀ u v, u < v → v ≤ k → pts.getD u 0 < pts.getD v 0 := by
      intro u v huv hvk
      induction v with
      | zero => omega
      | succ v ih =>
        by_cases h : u = v
        · subst h; exact hpts.2.2.2.1 u (by omega)
        · exact lt_trans (ih (by omega) (by omega)) (hpts.2.2.2.1 v (by omega))
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hpeq (ne_of_lt (hmono i j hlt hj.le))
    · exact absurd hpeq.symm (ne_of_lt (hmono j i hgt hi.le))
  -- Identify the tail count card at d = f j with k - 1 - j
  have hcard_eq : ∀ j ∈ Finset.range k,
      (S.filter (fun r => 2 * k - f j ≤ r)).card = k - 1 - j := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hlt_j := hf_lt j (Finset.mem_range.mpr hj)
    have hthresh : 2 * k - f j = pts.getD j 0 + 1 := by dsimp only [f]; omega
    rw [hthresh]
    -- Bijection between {r ∈ S | pts.getD j 0 + 1 ≤ r} and {i ∈ Ico (j + 1) k}
    have hmono : ∀ u v, u < v → v ≤ k → pts.getD u 0 < pts.getD v 0 := by
      intro u v huv hvk
      induction v with
      | zero => omega
      | succ v ih =>
        by_cases h : u = v
        · subst h; exact hpts.2.2.2.1 u (by omega)
        · exact lt_trans (ih (by omega) (by omega)) (hpts.2.2.2.1 v (by omega))
    have hset : S.filter (fun r => pts.getD j 0 + 1 ≤ r) =
        (Finset.Ico (j + 1) k).image (fun i => pts.getD i 0) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ico]
      constructor
      · rintro ⟨hrS, hrge⟩
        have hrL : r ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hrS
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hrL
        have hLlen : (S.sort (· ≤ ·)).length = k - 1 := by rw [Finset.length_sort, hSmem.2]
        have hget : pts.getD (idx + 1) 0 = (S.sort (· ≤ ·))[idx]'hidx := by
          simp only [pts, List.getD_cons_succ]
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hidx]
        have hgt : j < idx + 1 := by
          by_contra hle
          push Not at hle
          rcases hle.eq_or_lt with heq | hlt
          · rw [← hget, heq] at hrge; omega
          · have := hmono (idx + 1) j hlt hj.le
            rw [hget] at this; omega
        exact ⟨idx + 1, ⟨by omega, by omega⟩, hget⟩
      · rintro ⟨i, ⟨hi1, hik⟩, rfl⟩
        exact ⟨hpts.2.2.2.2 i (by omega) hik, hmono j i (by omega) hik.le⟩
    rw [hset, Finset.card_image_of_injOn]
    · rw [Nat.card_Ico]; omega
    · intro u hu v hv huv
      rw [Finset.mem_coe, Finset.mem_Ico] at hu hv
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd huv (ne_of_lt (hmono u v hlt hv.2.le))
      · exact absurd huv.symm (ne_of_lt (hmono v u hgt hu.2.le))
  -- Rewrite LHS as sum over image of f, then bound by sum over range (2 * k)
  push_cast
  rw [Finset.sum_div, Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range k,
      ((3 : ℝ) ^ (k - 1 - j) * (2 : ℝ) ^ (a.take j).sum) / (2 : ℝ) ^ (2 * k) =
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (f j) *
        (3 : ℝ) ^ (S.filter (fun r => 2 * k - f j ≤ r)).card) := by
    intro j hj
    rw [hcard_eq j hj, hspec.2.2.2 j (Finset.mem_range.mp hj).le]
    have hlt_j := hf_lt j hj
    have hexp : 2 * k = 1 + f j + pts.getD j 0 := by dsimp only [f]; omega
    conv_lhs => rw [hexp]
    rw [pow_add, pow_add, pow_one, one_div_pow]
    field_simp
  calc ∑ j ∈ Finset.range k, ((3 : ℝ) ^ (k - 1 - j) * (2 : ℝ) ^ (a.take j).sum) / (2 : ℝ) ^ (2 * k)
      = ∑ j ∈ Finset.range k, (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (f j) *
          (3 : ℝ) ^ (S.filter (fun r => 2 * k - f j ≤ r)).card) := Finset.sum_congr rfl hterm
    _ = ∑ d ∈ (Finset.range k).image f, (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ d *
          (3 : ℝ) ^ (S.filter (fun r => 2 * k - d ≤ r)).card) := by
        rw [Finset.sum_image (fun x hx y hy h => hf_inj hx hy h)]
    _ ≤ ∑ d ∈ Finset.range (2 * k), (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ d *
          (3 : ℝ) ^ (S.filter (fun r => 2 * k - d ≤ r)).card) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro d hd
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
        exact hf_mem j hj

/-- Binomial unimodality: for `r ≤ s` and `r + s ≤ M`, `C(M, r) ≤ C(M, s)`. -/
private lemma choose_le_choose_of_le_of_add_le {M r s : ℕ} (hrs : r ≤ s) (hsum : r + s ≤ M) :
    Nat.choose M r ≤ Nat.choose M s := by
  induction hdiff : s - r generalizing r s with
  | zero =>
    have : r = s := by omega
    rw [this]
  | succ d ih =>
    by_cases hfull : r + s = M
    · have hsym : Nat.choose M r = Nat.choose M (M - r) := (Nat.choose_symm (by omega)).symm
      rw [hsym, show M - r = s by omega]
    · have hstep : Nat.choose M r ≤ Nat.choose M (r + 1) := by
        have h2 := Nat.choose_succ_right_eq M r
        have hcmp : r + 1 ≤ M - r := by omega
        nlinarith
      exact le_trans hstep (ih (r := r + 1) (s := s) (by omega) (by omega) (by omega))

/-- Integer-indexed binomial coefficient returning `0` on negative arguments. -/
private def cBinom (M : ℕ) (r : ℤ) : ℕ :=
  if 0 ≤ r then Nat.choose M r.toNat else 0

private lemma cBinom_of_neg {M : ℕ} {r : ℤ} (hr : r < 0) : cBinom M r = 0 := by
  unfold cBinom; simp [not_le.mpr hr]

private lemma cBinom_of_nat (M n : ℕ) : cBinom M (n : ℤ) = Nat.choose M n := by
  unfold cBinom; simp

private lemma cBinom_of_gt {M : ℕ} {r : ℤ} (hr : (M : ℤ) < r) : cBinom M r = 0 := by
  unfold cBinom
  split_ifs with h
  · exact Nat.choose_eq_zero_of_lt (by omega)
  · rfl

private lemma cBinom_symm (M : ℕ) (r : ℤ) : cBinom M ((M : ℤ) - r) = cBinom M r := by
  by_cases h1 : r < 0
  · rw [cBinom_of_neg h1, cBinom_of_gt (by omega)]
  · by_cases h2 : (M : ℤ) < r
    · rw [cBinom_of_gt h2, cBinom_of_neg (by omega)]
    · have hr0 : 0 ≤ r := by omega
      have hmr0 : 0 ≤ (M : ℤ) - r := by omega
      unfold cBinom
      simp only [hr0, hmr0, ↓reduceIte]
      have hsub : ((M : ℤ) - r).toNat = M - r.toNat := by omega
      rw [hsub, Nat.choose_symm (by omega)]

private lemma cBinom_pascal (M : ℕ) (r : ℤ) :
    cBinom M r + cBinom M (r + 1) = cBinom (M + 1) (r + 1) := by
  by_cases hneg : r < -1
  · rw [cBinom_of_neg (by omega), cBinom_of_neg (by omega), cBinom_of_neg (by omega)]
  · by_cases hm1 : r = -1
    · subst hm1
      rw [cBinom_of_neg (by omega)]
      simp [cBinom]
    · have hr0 : 0 ≤ r := by omega
      have hr1 : 0 ≤ r + 1 := by omega
      unfold cBinom
      simp only [hr0, hr1, ↓reduceIte]
      have hsucc : (r + 1).toNat = r.toNat + 1 := by omega
      rw [hsucc, Nat.choose_succ_succ]

private lemma cBinom_le_of_le_of_add_le {M : ℕ} {r s : ℤ} (hrs : r ≤ s) (hsum : r + s ≤ M) :
    cBinom M r ≤ cBinom M s := by
  by_cases hr : r < 0
  · rw [cBinom_of_neg hr]; exact Nat.zero_le _
  · have hs : 0 ≤ s := by omega
    unfold cBinom
    simp only [show 0 ≤ r by omega, hs, ↓reduceIte]
    exact choose_le_choose_of_le_of_add_le (by omega) (by omega)

/-- Exact hypergeometric count: for `T ⊆ Icc 1 (2k - 1)` of size `d`,
`∑_{S ∈ compSubsets k} c^{|S ∩ T|} = ∑_{j ≤ d} C(d, j) * cBinom (2k - 1 - d) (k - 1 - j) * c^j`. -/
private lemma sum_compSubsets_pow_inter {k : ℕ} (hk : 1 ≤ k) {T : Finset ℕ}
    (hT : T ⊆ Finset.Icc 1 (2 * k - 1)) (c : ℝ) :
    ∑ S ∈ compSubsets k, c ^ (S ∩ T).card =
      ∑ j ∈ Finset.range (T.card + 1),
        (Nat.choose T.card j : ℝ) *
          (cBinom (2 * k - 1 - T.card) ((k - 1 : ℤ) - j) : ℝ) * c ^ j := by
  set U := Finset.Icc 1 (2 * k - 1) with hU_def
  have hUcard : U.card = 2 * k - 1 := by
    rw [hU_def, Nat.card_Icc]; omega
  have hcompl_card : (U \ T).card = 2 * k - 1 - T.card := by
    rw [Finset.card_sdiff_of_subset hT, hUcard]
  -- Partition `compSubsets k` by `j = (S ∩ T).card ∈ range (T.card + 1)`
  have hpart : ∑ S ∈ compSubsets k, c ^ (S ∩ T).card =
      ∑ j ∈ Finset.range (T.card + 1),
        ∑ S ∈ (compSubsets k).filter (fun S => (S ∩ T).card = j), c ^ (S ∩ T).card := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S => (S ∩ T).card)]
    intro S _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Finset.card_le_card Finset.inter_subset_right
  rw [hpart]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hconst : ∑ S ∈ (compSubsets k).filter (fun S => (S ∩ T).card = j), c ^ (S ∩ T).card =
      (((compSubsets k).filter (fun S => (S ∩ T).card = j)).card : ℝ) * c ^ j := by
    rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.mp hS).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  congr 1
  have hcard_nat : ((compSubsets k).filter (fun S => (S ∩ T).card = j)).card =
      Nat.choose T.card j * cBinom (2 * k - 1 - T.card) ((k - 1 : ℤ) - j) := by
    by_cases hjk : j ≤ k - 1
    · have hcb : cBinom (2 * k - 1 - T.card) ((k - 1 : ℤ) - j) =
          Nat.choose (2 * k - 1 - T.card) (k - 1 - j) := by
        have : ((k - 1 : ℤ) - j) = ((k - 1 - j : ℕ) : ℤ) := by omega
        rw [this, cBinom_of_nat]
      rw [hcb]
      have hbij : ((compSubsets k).filter (fun S => (S ∩ T).card = j)).card =
          (T.powersetCard j ×ˢ (U \ T).powersetCard (k - 1 - j)).card := by
        refine Finset.card_bij (fun S _ => (S ∩ T, S \ T)) ?_ ?_ ?_
        · intro S hS
          rw [Finset.mem_filter, compSubsets, Finset.mem_powersetCard] at hS
          obtain ⟨⟨hSU, hScard⟩, hSTcard⟩ := hS
          rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
          refine ⟨⟨Finset.inter_subset_right, hSTcard⟩, ⟨Finset.sdiff_subset_sdiff hSU (subset_refl T), ?_⟩⟩
          have hdisj := Finset.card_sdiff_add_card_inter S T
          dsimp only
          omega
        · intro S₁ _ S₂ _ h
          have h1 : S₁ ∩ T = S₂ ∩ T := (Prod.mk.inj h).1
          have h2 : S₁ \ T = S₂ \ T := (Prod.mk.inj h).2
          rw [← Finset.sdiff_union_inter S₁ T, ← Finset.sdiff_union_inter S₂ T, h1, h2]
        · rintro ⟨A, B⟩ hAB
          rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
          obtain ⟨⟨hAT, hAcard⟩, ⟨hBU, hBcard⟩⟩ := hAB
          have hdisj : Disjoint A B := by
            rw [Finset.disjoint_left]
            intro x hxA hxB
            exact (Finset.mem_sdiff.mp (hBU hxB)).2 (hAT hxA)
          have hBU' : B ⊆ U := hBU.trans Finset.sdiff_subset
          have hAB_inter : (A ∪ B) ∩ T = A := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hxA | hxB, hxT⟩
              · exact hxA
              · exact False.elim ((Finset.mem_sdiff.mp (hBU hxB)).2 hxT)
            · intro hxA; exact ⟨Or.inl hxA, hAT hxA⟩
          have hAB_sdiff : (A ∪ B) \ T = B := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨hxA | hxB, hxT⟩
              · exact False.elim (hxT (hAT hxA))
              · exact hxB
            · intro hxB; exact ⟨Or.inr hxB, (Finset.mem_sdiff.mp (hBU hxB)).2⟩
          refine ⟨A ∪ B, ?_, Prod.ext hAB_inter hAB_sdiff⟩
          rw [Finset.mem_filter, compSubsets, Finset.mem_powersetCard]
          refine ⟨⟨Finset.union_subset (hAT.trans hT) hBU', ?_⟩, ?_⟩
          · rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard]; omega
          · rw [hAB_inter, hAcard]
      rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hcompl_card]
    · have hcb : cBinom (2 * k - 1 - T.card) ((k - 1 : ℤ) - j) = 0 := cBinom_of_neg (by omega)
      rw [hcb, mul_zero]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS
      rw [compSubsets, Finset.mem_powersetCard] at hS
      have hle : (S ∩ T).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
      omega
  exact_mod_cast hcard_nat

/-- **Exact Hypergeometric Moment Bound (`E[c^{|S ∩ T|}] ≤ ((1 + c)/2)^d`):**
For every `k ≥ 1`, `T ⊆ {1, ..., 2k - 1}` of size `d`, and `c ≥ 1`,
`∑_{S ∈ compSubsets k} c^{|S ∩ T|} ≤ C(2k - 1, k - 1) * ((1 + c) / 2)^d`.
Proved unconditionally via Pascal's identity + weighted Chebyshev sum inequality. -/
theorem hypergeom_moment_le (k : ℕ) (hk : 1 ≤ k) {T : Finset ℕ}
    (hT : T ⊆ Finset.Icc 1 (2 * k - 1)) {c : ℝ} (hc : 1 ≤ c) :
    ∑ S ∈ compSubsets k, c ^ (S ∩ T).card ≤
      (Nat.choose (2 * k - 1) (k - 1) : ℝ) * ((1 + c) / 2) ^ T.card := by
  set d := T.card with hd_def
  have hd_le : d ≤ 2 * k - 1 := by
    have := Finset.card_le_card hT
    rw [Nat.card_Icc] at this; omega
  rw [sum_compSubsets_pow_inter hk hT c]
  set M := 2 * k - 1 - d with hM_def
  -- Define x(j) = cBinom M (k - 1 - j), y(j) = cBinom M (k - 1 - d + j), f = x + y, g = c^j + c^(d-j)
  let x : ℕ → ℝ := fun j => (cBinom M ((k - 1 : ℤ) - j) : ℝ)
  let y : ℕ → ℝ := fun j => (cBinom M ((k - 1 : ℤ) - (d - j : ℕ)) : ℝ)
  let f : ℕ → ℝ := fun j => x j + y j
  let g : ℕ → ℝ := fun j => c ^ j + c ^ (d - j)
  let S1 : ℝ := ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ) * x j * c ^ j
  -- Key identity: `f j = cBinom (M + 1) (k - d + j)`!
  have hf_eq : ∀ j ∈ Finset.range (d + 1),
      f j = (cBinom (M + 1) ((k : ℤ) - d + j) : ℝ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    dsimp only [f, x, y]
    have hnat : cBinom M ((k - 1 : ℤ) - j) + cBinom M ((k - 1 : ℤ) - ((d - j : ℕ) : ℤ)) =
        cBinom (M + 1) ((k : ℤ) - d + j) := by
      have h1 : (M : ℤ) - ((k - 1 : ℤ) - j) = (k : ℤ) - d + j := by omega
      have h2 : ((k - 1 : ℤ) - ((d - j : ℕ) : ℤ)) = ((k : ℤ) - d + j) - 1 := by omega
      rw [← cBinom_symm M ((k - 1 : ℤ) - j), h1, h2]
      have hp := cBinom_pascal M (((k : ℤ) - d + j) - 1)
      have hadd : (((k : ℤ) - d + j) - 1) + 1 = (k : ℤ) - d + j := by ring
      rw [hadd] at hp
      linarith
    exact_mod_cast hnat
  -- Step 1: `4 * S1 ≤ ∑_{j ≤ d} C(d, j) * f j * g j`
  have h4S1 : 4 * S1 ≤ ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ) * f j * g j := by
    have hrev : S1 = ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ) * y j * c ^ (d - j) := by
      dsimp only [S1]
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hsub : d + 1 - 1 - j = d - j := by omega
      rw [hsub, Nat.choose_symm (by omega : j ≤ d)]
    have hsum_pair : 4 * S1 =
        ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ) * (2 * (x j * c ^ j + y j * c ^ (d - j))) := by
      have h1 : 4 * S1 = 2 * (S1 + S1) := by ring
      rw [h1]
      conv_lhs =>
        arg 2
        arg 2
        rw [hrev]
      dsimp only [S1]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_pair]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hdiff_nn : 0 ≤ (x j - y j) * (c ^ (d - j) - c ^ j) := by
      by_cases hjd : j ≤ d - j
      · apply mul_nonneg
        · have hle : cBinom M ((k - 1 : ℤ) - ((d - j : ℕ) : ℤ)) ≤ cBinom M ((k - 1 : ℤ) - j) :=
            cBinom_le_of_le_of_add_le (by omega) (by omega)
          have : y j ≤ x j := Nat.cast_le.mpr hle
          linarith
        · have : c ^ j ≤ c ^ (d - j) := pow_le_pow_right₀ hc hjd
          linarith
      · apply mul_nonneg_of_nonpos_of_nonpos
        · have hle : cBinom M ((k - 1 : ℤ) - j) ≤ cBinom M ((k - 1 : ℤ) - ((d - j : ℕ) : ℤ)) :=
            cBinom_le_of_le_of_add_le (by omega) (by omega)
          have : x j ≤ y j := Nat.cast_le.mpr hle
          linarith
        · have : c ^ (d - j) ≤ c ^ j := pow_le_pow_right₀ hc (by omega)
          linarith
    have hpw : 2 * (x j * c ^ j + y j * c ^ (d - j)) ≤ f j * g j := by
      dsimp only [f, g]; linarith
    have hCnn : (0 : ℝ) ≤ (Nat.choose d j : ℝ) := Nat.cast_nonneg _
    nlinarith
  -- Step 2: Weighted Chebyshev: `(f i - f j) * (g i - g j) ≤ 0` for all `i, j ≤ d`!
  have hcheb_pair : ∀ i ∈ Finset.range (d + 1), ∀ j ∈ Finset.range (d + 1),
      (f i - f j) * (g i - g j) ≤ 0 := by
    -- Reduce to `i' = min i (d - i)` and `j' = min j (d - j)` using symmetry of `f` and `g`
    have hf_symm : ∀ u ∈ Finset.range (d + 1), f (d - u) = f u := by
      intro u hu
      rw [Finset.mem_range] at hu
      dsimp only [f, x, y]
      have hdd : d - (d - u) = u := by omega
      rw [hdd, add_comm]
    have hg_symm : ∀ u ∈ Finset.range (d + 1), g (d - u) = g u := by
      intro u hu
      rw [Finset.mem_range] at hu
      dsimp only [g]
      have hdd : d - (d - u) = u := by omega
      rw [hdd, add_comm]
    have hmono_half : ∀ u v, u ≤ v → 2 * v ≤ d → f u ≤ f v ∧ g v ≤ g u := by
      intro u v huv h2v
      have hu : u ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      have hv : v ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      constructor
      · rw [hf_eq u hu, hf_eq v hv]
        exact Nat.cast_le.mpr (cBinom_le_of_le_of_add_le (by omega) (by omega))
      · dsimp only [g]
        -- `(c^u + c^(d-u)) - (c^v + c^(d-v)) = (c^(d - u - v) - 1) * ...` actually
        -- `c^v - c^u = c^u (c^(v-u) - 1) ≤ c^(d - v) (c^(v - u) - 1) = c^(d - u) - c^(d - v)`!
        have h1 : c ^ u ≤ c ^ (d - v) := pow_le_pow_right₀ hc (by omega)
        have h2 : 0 ≤ c ^ (v - u) - 1 := by
          have : (1 : ℝ) ≤ c ^ (v - u) := one_le_pow₀ hc
          linarith
        have hid1 : c ^ v - c ^ u = c ^ u * (c ^ (v - u) - 1) := by
          rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le huv]
        have hid2 : c ^ (d - u) - c ^ (d - v) = c ^ (d - v) * (c ^ (v - u) - 1) := by
          rw [mul_sub, mul_one, ← pow_add, show d - v + (v - u) = d - u by omega]
        nlinarith
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    set i' := min i (d - i)
    set j' := min j (d - j)
    have hfi : f i = f i' := by
      by_cases h : i ≤ d - i
      · simp [i', min_eq_left h]
      · simp only [i', min_eq_right (le_of_not_ge h)]
        exact (hf_symm i (Finset.mem_range.mpr hi)).symm
    have hgi : g i = g i' := by
      by_cases h : i ≤ d - i
      · simp [i', min_eq_left h]
      · simp only [i', min_eq_right (le_of_not_ge h)]
        exact (hg_symm i (Finset.mem_range.mpr hi)).symm
    have hfj : f j = f j' := by
      by_cases h : j ≤ d - j
      · simp [j', min_eq_left h]
      · simp only [j', min_eq_right (le_of_not_ge h)]
        exact (hf_symm j (Finset.mem_range.mpr hj)).symm
    have hgj : g j = g j' := by
      by_cases h : j ≤ d - j
      · simp [j', min_eq_left h]
      · simp only [j', min_eq_right (le_of_not_ge h)]
        exact (hg_symm j (Finset.mem_range.mpr hj)).symm
    rw [hfi, hgi, hfj, hgj]
    have h2i : 2 * i' ≤ d := by omega
    have h2j : 2 * j' ≤ d := by omega
    rcases le_total i' j' with hij | hji
    · obtain ⟨hfle, hgle⟩ := hmono_half i' j' hij h2j
      nlinarith
    · obtain ⟨hfle, hgle⟩ := hmono_half j' i' hji h2i
      nlinarith
  -- Sum `(Nat.choose d i) * (Nat.choose d j) * (f i - f j) * (g i - g j) ≤ 0`
  have hcheb : (∑ i ∈ Finset.range (d + 1), (Nat.choose d i : ℝ)) *
      (∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ) * f j * g j) ≤
      (∑ i ∈ Finset.range (d + 1), (Nat.choose d i : ℝ) * f i) *
      (∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ) * g j) := by
    have hnonpos : ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        (Nat.choose d i : ℝ) * (Nat.choose d j : ℝ) * ((f i - f j) * (g i - g j)) ≤ 0 :=
      Finset.sum_nonpos fun i hi => Finset.sum_nonpos fun j hj =>
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (hcheb_pair i hi j hj)
    have hexpand : ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        (Nat.choose d i : ℝ) * (Nat.choose d j : ℝ) * ((f i - f j) * (g i - g j)) =
        2 * ((∑ i ∈ Finset.range (d + 1), (Nat.choose d i : ℝ)) *
          (∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ) * f j * g j) -
          (∑ i ∈ Finset.range (d + 1), (Nat.choose d i : ℝ) * f i) *
          (∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ) * g j)) := by
      have hterm : ∀ i j,
          (Nat.choose d i : ℝ) * (Nat.choose d j : ℝ) * ((f i - f j) * (g i - g j)) =
          ((Nat.choose d i : ℝ) * f i * g i) * (Nat.choose d j : ℝ) +
          (Nat.choose d i : ℝ) * ((Nat.choose d j : ℝ) * f j * g j) -
          ((Nat.choose d i : ℝ) * f i) * ((Nat.choose d j : ℝ) * g j) -
          ((Nat.choose d i : ℝ) * g i) * ((Nat.choose d j : ℝ) * f j) := fun i j => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      ring
    linarith
  -- Evaluate the three elementary sums!
  have hsum_w : ∑ i ∈ Finset.range (d + 1), (Nat.choose d i : ℝ) = (2 : ℝ) ^ d := by
    exact_mod_cast Nat.sum_range_choose d
  have hsum_g : ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ) * g j = 2 * (1 + c) ^ d := by
    have h1 : ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ) * c ^ j = (1 + c) ^ d := by
      rw [add_comm 1 c, add_pow]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ) * c ^ (d - j) = (1 + c) ^ d := by
      rw [← Finset.sum_range_reflect]
      have : ∑ j ∈ Finset.range (d + 1), (Nat.choose d (d + 1 - 1 - j) : ℝ) * c ^ (d - (d + 1 - 1 - j)) =
          ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ) * c ^ j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hsub : d + 1 - 1 - j = d - j := by omega
        rw [hsub, Nat.choose_symm (by omega : j ≤ d), Nat.sub_sub_self (by omega : j ≤ d)]
      rw [this, h1]
    simp_rw [g, mul_add, Finset.sum_add_distrib, h1, h2]
    ring
  have hsum_f : ∑ i ∈ Finset.range (d + 1), (Nat.choose d i : ℝ) * f i =
      2 * (Nat.choose (2 * k - 1) (k - 1) : ℝ) := by
    have h1 : ∑ i ∈ Finset.range (d + 1), (Nat.choose d i : ℝ) * x i =
        (Nat.choose (2 * k - 1) (k - 1) : ℝ) := by
      have hv := sum_compSubsets_pow_inter hk hT 1
      simp only [one_pow, mul_one, Finset.sum_const, nsmul_eq_mul, compSubsets_card k hk] at hv
      exact hv.symm
    have h2 : ∑ i ∈ Finset.range (d + 1), (Nat.choose d i : ℝ) * y i =
        (Nat.choose (2 * k - 1) (k - 1) : ℝ) := by
      rw [← Finset.sum_range_reflect]
      have : ∑ i ∈ Finset.range (d + 1), (Nat.choose d (d + 1 - 1 - i) : ℝ) * y (d + 1 - 1 - i) =
          ∑ i ∈ Finset.range (d + 1), (Nat.choose d i : ℝ) * x i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hsub : d + 1 - 1 - i = d - i := by omega
        rw [hsub, Nat.choose_symm (by omega : i ≤ d)]
        dsimp only [x, y]
        rw [Nat.sub_sub_self (by omega : i ≤ d)]
      rw [this, h1]
    simp_rw [f, mul_add, Finset.sum_add_distrib, h1, h2]
    ring
  -- Combine `2^d * (4 * S1) ≤ 2^d * ∑ C f g ≤ (2 C(2k-1, k-1)) * (2 (1+c)^d)`!
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  rw [hsum_w, hsum_f, hsum_g] at hcheb
  have hcomb : (2 : ℝ) ^ d * (4 * S1) ≤
      2 * (Nat.choose (2 * k - 1) (k - 1) : ℝ) * (2 * (1 + c) ^ d) :=
    le_trans (mul_le_mul_of_nonneg_left h4S1 h2d_pos.le) hcheb
  have hdiv : S1 ≤ (Nat.choose (2 * k - 1) (k - 1) : ℝ) * ((1 + c) / 2) ^ d := by
    rw [div_pow, mul_div_assoc', le_div_iff₀ h2d_pos]
    nlinarith
  exact hdiv

/-- Stage 1 expectation constant `C_E = 2^{-1/2} / (1 - (1 + √3)/(2 √2)) < 25`. -/
noncomputable def stage1ExpConst : ℝ :=
  (Real.sqrt 2)⁻¹ / (1 - (1 + Real.sqrt 3) / (2 * Real.sqrt 2))

lemma stage1ExpConst_bounds : 0 < stage1ExpConst ∧ stage1ExpConst < 25 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_lo : (1.414 : ℝ) < Real.sqrt 2 := by nlinarith
  have hs3_hi : Real.sqrt 3 < (1.733 : ℝ) := by nlinarith
  have hrho : (1 + Real.sqrt 3) / (2 * Real.sqrt 2) < (0.967 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hden : (0.033 : ℝ) < 1 - (1 + Real.sqrt 3) / (2 * Real.sqrt 2) := by linarith
  have hinv : (Real.sqrt 2)⁻¹ < (0.71 : ℝ) := by
    rw [inv_lt_iff_one_lt_mul₀ hs2]
    nlinarith
  refine ⟨div_pos (inv_pos.mpr hs2) (by linarith), ?_⟩
  unfold stage1ExpConst
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- **Stage 1B (Expected `√(Q / 2^n)` Bound):**
Over all compositions of `2k` into `k` positive parts, the average of `√(Q(a) / 2^{2k})` is
strictly bounded by `stage1ExpConst < 25`. -/
theorem expected_sqrt_cycQ_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ S ∈ compSubsets k, Real.sqrt ((cycQ 3 (compOfSubset k S) : ℝ) / (2 : ℝ) ^ (2 * k)) ≤
      (Nat.choose (2 * k - 1) (k - 1) : ℝ) * stage1ExpConst := by
  -- Subadditivity of √ over finite sums of nonneg reals
  have hsqrt_sum : ∀ (I : Finset ℕ) (f : ℕ → ℝ), (∀ i ∈ I, 0 ≤ f i) →
      Real.sqrt (∑ i ∈ I, f i) ≤ ∑ i ∈ I, Real.sqrt (f i) := by
    intro I f hf
    induction I using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self _ _)
      have hfs : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have h1 : Real.sqrt (f a + ∑ i ∈ s, f i) ≤ Real.sqrt (f a) + Real.sqrt (∑ i ∈ s, f i) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (f a) + Real.sqrt (∑ i ∈ s, f i))]
        apply Real.sqrt_le_sqrt
        rw [add_sq, Real.sq_sqrt hfa, Real.sq_sqrt hfs]
        have : 0 ≤ 2 * Real.sqrt (f a) * Real.sqrt (∑ i ∈ s, f i) := by positivity
        linarith
      exact h1.trans (add_le_add_right (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) _)
  have hsqrt_pow : ∀ (x : ℝ), 0 ≤ x → ∀ n : ℕ, Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := by
    intro x hx n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih, pow_succ]
  -- Apply to each `S ∈ compSubsets k`
  have hpt : ∀ S ∈ compSubsets k,
      Real.sqrt ((cycQ 3 (compOfSubset k S) : ℝ) / (2 : ℝ) ^ (2 * k)) ≤
        (Real.sqrt 2)⁻¹ * ∑ d ∈ Finset.range (2 * k),
          ((Real.sqrt 2)⁻¹) ^ d * (Real.sqrt 3) ^ ((S.filter (fun r => 2 * k - d ≤ r)).card) := by
    intro S hS
    have hle := cycQ_compOfSubset_le_tail_sum hk hS
    calc Real.sqrt ((cycQ 3 (compOfSubset k S) : ℝ) / (2 : ℝ) ^ (2 * k))
        ≤ Real.sqrt ((1 / 2 : ℝ) * ∑ d ∈ Finset.range (2 * k),
            ((1 / 2 : ℝ) ^ d * (3 : ℝ) ^ ((S.filter (fun r => 2 * k - d ≤ r)).card))) :=
          Real.sqrt_le_sqrt hle
      _ = (Real.sqrt 2)⁻¹ * Real.sqrt (∑ d ∈ Finset.range (2 * k),
            ((1 / 2 : ℝ) ^ d * (3 : ℝ) ^ ((S.filter (fun r => 2 * k - d ≤ r)).card))) := by
          rw [Real.sqrt_mul (by norm_num), one_div, Real.sqrt_inv]
      _ ≤ (Real.sqrt 2)⁻¹ * ∑ d ∈ Finset.range (2 * k),
            Real.sqrt ((1 / 2 : ℝ) ^ d * (3 : ℝ) ^ ((S.filter (fun r => 2 * k - d ≤ r)).card)) := by
          gcongr
          exact hsqrt_sum _ _ (fun _ _ => by positivity)
      _ = (Real.sqrt 2)⁻¹ * ∑ d ∈ Finset.range (2 * k),
            ((Real.sqrt 2)⁻¹) ^ d * (Real.sqrt 3) ^ ((S.filter (fun r => 2 * k - d ≤ r)).card) := by
          congr 1
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Real.sqrt_mul (by positivity), one_div, inv_pow, Real.sqrt_inv,
            hsqrt_pow 2 (by norm_num), hsqrt_pow 3 (by norm_num), inv_pow]
  -- Swap sums and apply `hypergeom_moment_le` at each `d ∈ range (2 * k)`!
  have hs3_ge : (1 : ℝ) ≤ Real.sqrt 3 := by
    have : (1 : ℝ) = Real.sqrt 1 := by simp
    rw [this]; exact Real.sqrt_le_sqrt (by norm_num)
  have hrho_lt : (1 + Real.sqrt 3) / (2 * Real.sqrt 2) < 1 := by
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h1 : (1 + Real.sqrt 3) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by nlinarith
    rw [div_lt_one (by positivity)]
    nlinarith
  have hrho_nn : 0 ≤ (1 + Real.sqrt 3) / (2 * Real.sqrt 2) := by positivity
  calc ∑ S ∈ compSubsets k, Real.sqrt ((cycQ 3 (compOfSubset k S) : ℝ) / (2 : ℝ) ^ (2 * k))
      ≤ ∑ S ∈ compSubsets k, (Real.sqrt 2)⁻¹ * ∑ d ∈ Finset.range (2 * k),
          ((Real.sqrt 2)⁻¹) ^ d * (Real.sqrt 3) ^ ((S.filter (fun r => 2 * k - d ≤ r)).card) :=
        Finset.sum_le_sum hpt
    _ = (Real.sqrt 2)⁻¹ * ∑ d ∈ Finset.range (2 * k), ((Real.sqrt 2)⁻¹) ^ d *
          ∑ S ∈ compSubsets k, (Real.sqrt 3) ^ ((S.filter (fun r => 2 * k - d ≤ r)).card) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun d _ => by rw [← Finset.mul_sum]
    _ ≤ (Real.sqrt 2)⁻¹ * ∑ d ∈ Finset.range (2 * k), ((Real.sqrt 2)⁻¹) ^ d *
          ((Nat.choose (2 * k - 1) (k - 1) : ℝ) * ((1 + Real.sqrt 3) / 2) ^ d) := by
        gcongr with d hd
        rw [Finset.mem_range] at hd
        set Td := Finset.Icc (2 * k - d) (2 * k - 1) with hTd_def
        have hTd_sub : Td ⊆ Finset.Icc 1 (2 * k - 1) := by
          intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
        have hTd_card : Td.card = d := by
          rw [hTd_def, Nat.card_Icc]; omega
        have hfilt : ∀ S ∈ compSubsets k, S.filter (fun r => 2 * k - d ≤ r) = S ∩ Td := by
          intro S hS
          rw [compSubsets, Finset.mem_powersetCard] at hS
          ext x
          simp only [Finset.mem_filter, Finset.mem_inter, hTd_def, Finset.mem_Icc]
          constructor
          · rintro ⟨hxS, hge⟩
            exact ⟨hxS, hge, (Finset.mem_Icc.mp (hS.1 hxS)).2⟩
          · rintro ⟨hxS, hge, _⟩; exact ⟨hxS, hge⟩
        have hsum_eq : ∑ S ∈ compSubsets k, (Real.sqrt 3) ^ ((S.filter (fun r => 2 * k - d ≤ r)).card) =
            ∑ S ∈ compSubsets k, (Real.sqrt 3) ^ (S ∩ Td).card :=
          Finset.sum_congr rfl fun S hS => by rw [hfilt S hS]
        rw [hsum_eq, ← hTd_card]
        exact hypergeom_moment_le k hk hTd_sub hs3_ge
    _ = (Nat.choose (2 * k - 1) (k - 1) : ℝ) * ((Real.sqrt 2)⁻¹ *
          ∑ d ∈ Finset.range (2 * k), ((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) ^ d) := by
        have hterm : ∀ d, ((Real.sqrt 2)⁻¹) ^ d * ((Nat.choose (2 * k - 1) (k - 1) : ℝ) *
            ((1 + Real.sqrt 3) / 2) ^ d) =
            (Nat.choose (2 * k - 1) (k - 1) : ℝ) * ((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) ^ d := by
          intro d
          have hmul : ((Real.sqrt 2)⁻¹) ^ d * ((1 + Real.sqrt 3) / 2) ^ d =
              ((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) ^ d := by
            rw [← mul_pow]; congr 1; field_simp
          rw [← hmul]; ring
        simp_rw [hterm, ← Finset.mul_sum]; ring
    _ ≤ (Nat.choose (2 * k - 1) (k - 1) : ℝ) * stage1ExpConst := by
        unfold stage1ExpConst
        gcongr
        rw [geom_sum_eq hrho_lt.ne]
        have hnum : 0 ≤ ((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) ^ (2 * k) := pow_nonneg hrho_nn _
        have hden : 0 < 1 - (1 + Real.sqrt 3) / (2 * Real.sqrt 2) := by linarith
        have hstep : (((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) ^ (2 * k) - 1) /
            ((1 + Real.sqrt 3) / (2 * Real.sqrt 2) - 1) =
            (1 - ((1 + Real.sqrt 3) / (2 * Real.sqrt 2)) ^ (2 * k)) /
            (1 - (1 + Real.sqrt 3) / (2 * Real.sqrt 2)) := by
          rw [← neg_div_neg_eq]; ring_nf
        rw [hstep, mul_div_assoc', div_le_div_iff_of_pos_right hden]
        have : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
        nlinarith

/-- Elementary central binomial lower bound: `(2 * k) * C(2k, k)^2 ≥ 4^(2k - 1)` for `k ≥ 1`,
yielding `C(2k - 1, k - 1) ≥ 2^(2k) / (4 * √(2k))`. -/
lemma choose_two_k_pred_ge (k : ℕ) (hk : 1 ≤ k) :
    (2 : ℝ) ^ (2 * k) / (4 * Real.sqrt (2 * k : ℝ)) ≤
      (Nat.choose (2 * k - 1) (k - 1) : ℝ) := by
  have hnat : ∀ m : ℕ, 1 ≤ m → 4 ^ (2 * m - 1) ≤ (2 * m) * (Nat.choose (2 * m) m) ^ 2 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hrec : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) =
          2 * (2 * m + 1) * Nat.choose (2 * m) m := by
        have h3 := Nat.choose_symm_of_eq_add (show 2 * m + 1 = m + (m + 1) by omega)
        have h5 : Nat.choose (2 * (m + 1)) (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ, ← h3]; ring
        have h6 : (m + 1) * Nat.choose (2 * m + 1) (m + 1) = (2 * m + 1) * Nat.choose (2 * m) m := by
          have hstep := Nat.choose_succ_right_eq (2 * m) m
          have hpas : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m) m + Nat.choose (2 * m) (m + 1) :=
            Nat.choose_succ_succ (2 * m) m
          have hsub : 2 * m - m = m := by omega
          rw [hsub] at hstep
          rw [hpas]; linarith
        rw [h5, h3]; linarith
      have hsq : (m + 1) ^ 2 * ((2 * (m + 1)) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2) =
          8 * (m + 1) * (2 * m + 1) ^ 2 * (Nat.choose (2 * m) m) ^ 2 := by
        have : ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 =
            (2 * (2 * m + 1) * Nat.choose (2 * m) m) ^ 2 := congrArg (· ^ 2) hrec
        nlinarith
      have hcmp : 16 * (m + 1) ^ 2 * (2 * m) ≤ 8 * (m + 1) * (2 * m + 1) ^ 2 := by
        -- `16 (m+1) (2m) ≤ 8 (4m^2 + 4m + 1) ⇔ 32 m^2 + 32 m ≤ 32 m^2 + 32 m + 8`!
        nlinarith
      have hpow : 4 ^ (2 * (m + 1) - 1) = 16 * 4 ^ (2 * m - 1) := by
        rw [show 2 * (m + 1) - 1 = (2 * m - 1) + 2 by omega, pow_add]; ring
      have hmul : (m + 1) ^ 2 * 4 ^ (2 * (m + 1) - 1) ≤
          (m + 1) ^ 2 * ((2 * (m + 1)) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2) := by
        calc (m + 1) ^ 2 * 4 ^ (2 * (m + 1) - 1)
            = 16 * (m + 1) ^ 2 * 4 ^ (2 * m - 1) := by rw [hpow]; ring
          _ ≤ 16 * (m + 1) ^ 2 * ((2 * m) * (Nat.choose (2 * m) m) ^ 2) :=
              Nat.mul_le_mul_left _ ih
          _ = (16 * (m + 1) ^ 2 * (2 * m)) * (Nat.choose (2 * m) m) ^ 2 := by ring
          _ ≤ (8 * (m + 1) * (2 * m + 1) ^ 2) * (Nat.choose (2 * m) m) ^ 2 :=
              Nat.mul_le_mul_right _ hcmp
          _ = (m + 1) ^ 2 * ((2 * (m + 1)) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2) := hsq.symm
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have h2c : Nat.choose (2 * k) k = 2 * Nat.choose (2 * k - 1) (k - 1) := by
    have hk1 : 2 * k = (2 * k - 1) + 1 := by omega
    have hk2 : k = (k - 1) + 1 := by omega
    have hpas : Nat.choose ((2 * k - 1) + 1) ((k - 1) + 1) =
        Nat.choose (2 * k - 1) (k - 1) + Nat.choose (2 * k - 1) ((k - 1) + 1) :=
      Nat.choose_succ_succ (2 * k - 1) (k - 1)
    rw [← hk1, ← hk2] at hpas
    have hsym : Nat.choose (2 * k - 1) k = Nat.choose (2 * k - 1) (k - 1) := by
      have := Nat.choose_symm_of_eq_add (show 2 * k - 1 = (k - 1) + k by omega)
      exact this.symm
    rw [hpas, hsym]; ring
  have hmain := hnat k hk
  rw [h2c] at hmain
  have hreal : (2 : ℝ) ^ (4 * k - 2) ≤
      (8 * (k : ℝ)) * (Nat.choose (2 * k - 1) (k - 1) : ℝ) ^ 2 := by
    have h4 : (4 : ℕ) ^ (2 * k - 1) = 2 ^ (4 * k - 2) := by
      calc (4 : ℕ) ^ (2 * k - 1) = (2 ^ 2) ^ (2 * k - 1) := by norm_num
        _ = 2 ^ (2 * (2 * k - 1)) := by rw [← pow_mul]
        _ = 2 ^ (4 * k - 2) := by congr 1; omega
    rw [h4] at hmain
    have hcast : ((2 ^ (4 * k - 2) : ℕ) : ℝ) ≤
        ((2 * k * (2 * Nat.choose (2 * k - 1) (k - 1)) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hmain
    push_cast at hcast
    linarith
  have h2k_pos : (0 : ℝ) < (2 * k : ℝ) := by positivity
  rw [div_le_iff₀ (by positivity)]
  have hsq_le : ((2 : ℝ) ^ (2 * k)) ^ 2 ≤
      ((Nat.choose (2 * k - 1) (k - 1) : ℝ) * (4 * Real.sqrt (2 * k : ℝ))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt h2k_pos.le]
    have hpow : ((2 : ℝ) ^ (2 * k)) ^ 2 = 4 * (2 : ℝ) ^ (4 * k - 2) := by
      rw [← pow_mul, show 2 * k * 2 = (4 * k - 2) + 2 by omega, pow_add]; ring
    linarith
  have hnn : 0 ≤ (Nat.choose (2 * k - 1) (k - 1) : ℝ) * (4 * Real.sqrt (2 * k : ℝ)) := by positivity
  nlinarith [sq_nonneg ((2 : ℝ) ^ (2 * k) -
    (Nat.choose (2 * k - 1) (k - 1) : ℝ) * (4 * Real.sqrt (2 * k : ℝ)))]

/-- Binomial ratio bound for consecutive missing elements: for `k ≥ 1` and `B ≥ 1`,
`C(2k - 1 - B, k - 1) ≤ C(2k - 1, k - 1) / 2^(B - 1)`. -/
private lemma choose_gap_ratio_le (k B : ℕ) (hk : 1 ≤ k) (hB : 1 ≤ B) (hBk : B ≤ 2 * k - 1) :
    (Nat.choose (2 * k - 1 - B) (k - 1) : ℝ) ≤
      (Nat.choose (2 * k - 1) (k - 1) : ℝ) / (2 : ℝ) ^ (B - 1) := by
  -- Induction on `B ≥ 1`!
  induction B, hB using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero, div_one]
    exact_mod_cast Nat.choose_le_choose (k - 1) (by omega : 2 * k - 1 - 1 ≤ 2 * k - 1)
  | succ B hB1 ih =>
    have hih := ih (by omega)
    -- `C(2k - 1 - (B + 1), k - 1) ≤ (1/2) * C(2k - 1 - B, k - 1)` because
    -- `(2k - 1 - B) * C(2k - 2 - B, k - 1) = (k - B) * C(2k - 1 - B, k - 1)` and `2(k - B) ≤ 2k - 1 - B`!
    have hstep : 2 * Nat.choose (2 * k - 1 - (B + 1)) (k - 1) ≤
        Nat.choose (2 * k - 1 - B) (k - 1) := by
      set N := 2 * k - 1 - (B + 1)
      have hN1 : 2 * k - 1 - B = N + 1 := by omega
      rw [hN1]
      by_cases hkn : k - 1 ≤ N
      · have hid : (N + 1 - (k - 1)) * Nat.choose (N + 1) (k - 1) =
            (N + 1) * Nat.choose N (k - 1) := by
          set r := k - 1
          by_cases hr0 : r = 0
          · rw [hr0]; simp
          · have hr1 : r = (r - 1) + 1 := by omega
            have hpas : Nat.choose (N + 1) r = Nat.choose N (r - 1) + Nat.choose N r := by
              have hp := Nat.choose_succ_succ N (r - 1)
              simpa [← hr1] using hp
            have hstep' := Nat.choose_succ_right_eq N (r - 1)
            rw [← hr1] at hstep'
            have hsub : N - (r - 1) = N + 1 - r := by omega
            rw [hsub] at hstep'
            have hadd : (N + 1 - r) + r = N + 1 := by omega
            rw [hpas]
            nlinarith
        have hcmp : 2 * (N + 1 - (k - 1)) ≤ N + 1 := by omega
        nlinarith
      · have hz : Nat.choose N (k - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hz]; omega
    have hstepR : (Nat.choose (2 * k - 1 - (B + 1)) (k - 1) : ℝ) ≤
        (Nat.choose (2 * k - 1 - B) (k - 1) : ℝ) / 2 := by
      have : (2 : ℝ) * (Nat.choose (2 * k - 1 - (B + 1)) (k - 1) : ℝ) ≤
          (Nat.choose (2 * k - 1 - B) (k - 1) : ℝ) := by exact_mod_cast hstep
      linarith
    calc (Nat.choose (2 * k - 1 - (B + 1)) (k - 1) : ℝ)
        ≤ (Nat.choose (2 * k - 1 - B) (k - 1) : ℝ) / 2 := hstepR
      _ ≤ ((Nat.choose (2 * k - 1) (k - 1) : ℝ) / (2 : ℝ) ^ (B - 1)) / 2 := by gcongr
      _ = (Nat.choose (2 * k - 1) (k - 1) : ℝ) / (2 : ℝ) ^ (B + 1 - 1) := by
          rw [div_div, ← pow_succ, show B - 1 + 1 = B + 1 - 1 by omega]

/-- Count of parts strictly exceeding `B` in `compOfSubset k S`. -/
def bigPartCount (k B : ℕ) (S : Finset ℕ) : ℕ :=
  ((compOfSubset k S).filter (fun a => B < a)).length

/-- **Stage 1C (Expected Count of Large Parts `a_j > B`):**
For every `k ≥ 1` and `B ≥ 1`,
`∑_{S ∈ compSubsets k} bigPartCount k B S ≤ C(2k - 1, k - 1) * (1 + 4 * k / 2^B)`. -/
theorem expected_bigPartCount_le (k B : ℕ) (hk : 1 ≤ k) (hB : 1 ≤ B) :
    ∑ S ∈ compSubsets k, (bigPartCount k B S : ℝ) ≤
      (Nat.choose (2 * k - 1) (k - 1) : ℝ) * (1 + 4 * (k : ℝ) / (2 : ℝ) ^ B) := by
  by_cases hBk : B ≤ 2 * k - 1
  · -- Each `j < k - 1` with `a_j > B` corresponds to a distinct `r = P_j ∈ range (2k - B)`
    -- such that `Disjoint S (Icc (r + 1) (r + B))`, and `j = k - 1` adds at most `1`.
    have hpt : ∀ S ∈ compSubsets k,
        bigPartCount k B S ≤ 1 +
          ((Finset.range (2 * k - B)).filter (fun r => Disjoint S (Finset.Icc (r + 1) (r + B)))).card := by
      intro S hS
      have hpts := compOfSubset_pts_sorted hk hS
      set pts := 0 :: (S.sort (· ≤ ·) ++ [2 * k])
      -- Count indices `j ∈ range k` with `pts.getD (j + 1) 0 - pts.getD j 0 > B`
      have hlen_eq : bigPartCount k B S =
          ((Finset.range k).filter (fun j => B < pts.getD (j + 1) 0 - pts.getD j 0)).card := by
        unfold bigPartCount compOfSubset
        rw [List.filter_map, List.length_map]
        have hnodup : (List.range k).Nodup := List.nodup_range
        rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
        congr 1
        ext j
        simp [pts]
      rw [hlen_eq]
      -- Split into `j < k - 1` and `j = k - 1`
      set J1 := (Finset.range (k - 1)).filter (fun j => B < pts.getD (j + 1) 0 - pts.getD j 0)
      have hsub : (Finset.range k).filter (fun j => B < pts.getD (j + 1) 0 - pts.getD j 0) ⊆
          insert (k - 1) J1 := by
        intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        by_cases hlast : j = k - 1
        · subst hlast; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj.2⟩)
      have hcard1 : ((Finset.range k).filter (fun j => B < pts.getD (j + 1) 0 - pts.getD j 0)).card ≤
          1 + J1.card := by
        have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        omega
      -- Map `j ∈ J1` injectively to `r = pts.getD j 0`
      have hmono : ∀ u v, u < v → v ≤ k → pts.getD u 0 < pts.getD v 0 := by
        intro u v huv hvk
        induction v with
        | zero => omega
        | succ v ih =>
          by_cases h : u = v
          · subst h; exact hpts.2.2.2.1 u (by omega)
          · exact lt_trans (ih (by omega) (by omega)) (hpts.2.2.2.1 v (by omega))
      have hJ1_le : J1.card ≤
          ((Finset.range (2 * k - B)).filter (fun r => Disjoint S (Finset.Icc (r + 1) (r + B)))).card := by
        refine Finset.card_le_card_of_injOn (fun j => pts.getD j 0) ?_ ?_
        · intro j hj
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
          obtain ⟨hjk, hbig⟩ := hj
          have hSmem := hS
          rw [compSubsets, Finset.mem_powersetCard] at hSmem
          have hp_next_le : pts.getD (j + 1) 0 ≤ 2 * k - 1 :=
            (Finset.mem_Icc.mp (hSmem.1 (hpts.2.2.2.2 (j + 1) (by omega) (by omega)))).2
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
          dsimp only
          refine ⟨by omega, ?_⟩
          rw [Finset.disjoint_left]
          intro x hxS hxIcc
          rw [Finset.mem_Icc] at hxIcc
          have hxL : x ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hxS
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hxL
          have hLlen : (S.sort (· ≤ ·)).length = k - 1 := by rw [Finset.length_sort, hSmem.2]
          have hget : pts.getD (idx + 1) 0 = (S.sort (· ≤ ·))[idx]'hidx := by
            simp only [pts, List.getD_cons_succ]
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hidx]
          have hIcc' : pts.getD j 0 + 1 ≤ pts.getD (idx + 1) 0 ∧
              pts.getD (idx + 1) 0 ≤ pts.getD j 0 + B := by
            rw [hget]; exact hxIcc
          by_cases hle : idx + 1 ≤ j
          · rcases hle.eq_or_lt with heq | hlt
            · rw [heq] at hIcc'; omega
            · have := hmono (idx + 1) j hlt (by omega); omega
          · have hge : j + 1 ≤ idx + 1 := by omega
            rcases hge.eq_or_lt with heq | hlt
            · rw [← heq] at hIcc'; omega
            · have := hmono (j + 1) (idx + 1) hlt (by omega); omega
        · intro u hu v hv huv
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu hv
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact absurd huv (ne_of_lt (hmono u v hlt (by omega)))
          · exact absurd huv.symm (ne_of_lt (hmono v u hgt (by omega)))
      omega
    -- Swap sums over `S ∈ compSubsets k` and `r ∈ range (2k - B)`
    have hswap : ∑ S ∈ compSubsets k,
        (((Finset.range (2 * k - B)).filter (fun r => Disjoint S (Finset.Icc (r + 1) (r + B)))).card : ℝ) ≤
        (2 * k - B : ℕ) * (Nat.choose (2 * k - 1 - B) (k - 1) : ℝ) := by
      have hcomm : ∑ S ∈ compSubsets k,
          ((Finset.range (2 * k - B)).filter (fun r => Disjoint S (Finset.Icc (r + 1) (r + B)))).card =
          ∑ r ∈ Finset.range (2 * k - B),
            ((compSubsets k).filter (fun S => Disjoint S (Finset.Icc (r + 1) (r + B)))).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      norm_cast
      rw [hcomm]
      have hterm : ∀ r ∈ Finset.range (2 * k - B),
          ((compSubsets k).filter (fun S => Disjoint S (Finset.Icc (r + 1) (r + B)))).card =
            Nat.choose (2 * k - 1 - B) (k - 1) := by
        intro r hr
        rw [Finset.mem_range] at hr
        have hIsub : Finset.Icc (r + 1) (r + B) ⊆ Finset.Icc 1 (2 * k - 1) := by
          intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
        have heq : (compSubsets k).filter (fun S => Disjoint S (Finset.Icc (r + 1) (r + B))) =
            (Finset.Icc 1 (2 * k - 1) \ Finset.Icc (r + 1) (r + B)).powersetCard (k - 1) := by
          ext S
          simp only [Finset.mem_filter, compSubsets, Finset.mem_powersetCard, Finset.subset_sdiff]
          tauto
        rw [heq, Finset.card_powersetCard, Finset.card_sdiff_of_subset hIsub, Nat.card_Icc,
          Nat.card_Icc]
        congr 1; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hgap := choose_gap_ratio_le k B hk hB hBk
    calc ∑ S ∈ compSubsets k, (bigPartCount k B S : ℝ)
        ≤ ∑ S ∈ compSubsets k, (1 +
            (((Finset.range (2 * k - B)).filter (fun r => Disjoint S (Finset.Icc (r + 1) (r + B)))).card : ℝ)) :=
          Finset.sum_le_sum fun S hS => by exact_mod_cast hpt S hS
      _ = (Nat.choose (2 * k - 1) (k - 1) : ℝ) +
            ∑ S ∈ compSubsets k,
              (((Finset.range (2 * k - B)).filter (fun r => Disjoint S (Finset.Icc (r + 1) (r + B)))).card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, compSubsets_card k hk, nsmul_eq_mul, mul_one]
      _ ≤ (Nat.choose (2 * k - 1) (k - 1) : ℝ) +
            (2 * k - B : ℕ) * (Nat.choose (2 * k - 1 - B) (k - 1) : ℝ) := by linarith
      _ ≤ (Nat.choose (2 * k - 1) (k - 1) : ℝ) +
            (2 * (k : ℝ)) * ((Nat.choose (2 * k - 1) (k - 1) : ℝ) / (2 : ℝ) ^ (B - 1)) := by
          have h1 : ((2 * k - B : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
            have : 2 * k - B ≤ 2 * k := Nat.sub_le _ _
            exact_mod_cast this
          have h2 : (Nat.choose (2 * k - 1 - B) (k - 1) : ℝ) ≤
              (Nat.choose (2 * k - 1) (k - 1) : ℝ) / (2 : ℝ) ^ (B - 1) := hgap
          have h3 : (0 : ℝ) ≤ (Nat.choose (2 * k - 1 - B) (k - 1) : ℝ) := Nat.cast_nonneg _
          nlinarith
      _ = (Nat.choose (2 * k - 1) (k - 1) : ℝ) * (1 + 4 * (k : ℝ) / (2 : ℝ) ^ B) := by
          have hpow : (2 : ℝ) ^ B = 2 * (2 : ℝ) ^ (B - 1) := by
            conv_lhs => rw [show B = (B - 1) + 1 by omega]
            rw [pow_succ]; ring
          rw [hpow]; field_simp; ring
  · -- If `B ≥ 2k`, EVERY part is `≤ 2k ≤ B`, so `bigPartCount k B S = 0`!
    have hzero : ∀ S ∈ compSubsets k, bigPartCount k B S = 0 := by
      intro S hS
      have hspec := compOfSubset_spec hk hS
      unfold bigPartCount
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro a ha
      have ha_le : a ≤ (compOfSubset k S).sum := List.le_sum_of_mem ha
      rw [hspec.2.1] at ha_le
      simp; omega
    rw [Finset.sum_eq_zero (fun S hS => by simp [hzero S hS])]
    positivity

/-- The Markov-filtered low-Fourier-energy, low-big-part block family `𝒜(k, B) ⊆ compSubsets k`:
- `Q(a) ≤ 5625 * 2^(2k)` (since `(3 * 25)^2 = 5625`, using `stage1ExpConst < 25`),
- `bigPartCount k B S ≤ 3 + 12 * k / 2^B`. -/
noncomputable def goodBlockSet (k B : ℕ) : Finset (Finset ℕ) :=
  (compSubsets k).filter fun S =>
    (cycQ 3 (compOfSubset k S) : ℝ) ≤ 5625 * (2 : ℝ) ^ (2 * k) ∧
    (bigPartCount k B S : ℝ) ≤ 3 + 12 * (k : ℝ) / (2 : ℝ) ^ B

/-- **Stage 1D (Markov Lower Bound on `|𝒜|`):**
For every `k ≥ 1` and `B ≥ 1`, `|goodBlockSet k B| ≥ 2^(2k) / (12 * √(2k))`. -/
theorem goodBlockSet_card_ge (k B : ℕ) (hk : 1 ≤ k) (hB : 1 ≤ B) :
    (2 : ℝ) ^ (2 * k) / (12 * Real.sqrt (2 * k : ℝ)) ≤ ((goodBlockSet k B).card : ℝ) := by
  set U := compSubsets k with hU_def
  set Bad1 := U.filter (fun S => ¬ ((cycQ 3 (compOfSubset k S) : ℝ) ≤ 5625 * (2 : ℝ) ^ (2 * k)))
  set Bad2 := U.filter (fun S => ¬ ((bigPartCount k B S : ℝ) ≤ 3 + 12 * (k : ℝ) / (2 : ℝ) ^ B))
  -- Markov on Bad1: `75 * |Bad1| ≤ ∑_{S ∈ U} √(Q / 2^(2k)) ≤ |U| * 25`, so `3 * |Bad1| ≤ |U|`!
  have hBad1 : 3 * (Bad1.card : ℝ) ≤ (U.card : ℝ) := by
    have hsum1 : 75 * (Bad1.card : ℝ) ≤
        ∑ S ∈ U, Real.sqrt ((cycQ 3 (compOfSubset k S) : ℝ) / (2 : ℝ) ^ (2 * k)) := by
      calc 75 * (Bad1.card : ℝ)
          = ∑ _S ∈ Bad1, (75 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ S ∈ Bad1, Real.sqrt ((cycQ 3 (compOfSubset k S) : ℝ) / (2 : ℝ) ^ (2 * k)) := by
            refine Finset.sum_le_sum fun S hS => ?_
            rw [Finset.mem_filter] at hS
            have hgt : 5625 * (2 : ℝ) ^ (2 * k) < (cycQ 3 (compOfSubset k S) : ℝ) := not_le.mp hS.2
            have hdiv : (5625 : ℝ) < (cycQ 3 (compOfSubset k S) : ℝ) / (2 : ℝ) ^ (2 * k) := by
              rw [lt_div_iff₀ (by positivity)]; linarith
            rw [show (75 : ℝ) = Real.sqrt 5625 by norm_num]
            exact Real.sqrt_le_sqrt hdiv.le
        _ ≤ ∑ S ∈ U, Real.sqrt ((cycQ 3 (compOfSubset k S) : ℝ) / (2 : ℝ) ^ (2 * k)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Real.sqrt_nonneg _)
    have hexp := expected_sqrt_cycQ_le k hk
    rw [← compSubsets_card k hk] at hexp
    have hlt := stage1ExpConst_bounds.2
    have hUnn : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  -- Markov on Bad2: `3 * (1 + 4k/2^B) * |Bad2| ≤ ∑ bigPartCount ≤ |U| * (1 + 4k/2^B)`, so `3 * |Bad2| ≤ |U|`!
  have hBad2 : 3 * (Bad2.card : ℝ) ≤ (U.card : ℝ) := by
    have hpos : (0 : ℝ) < 1 + 4 * (k : ℝ) / (2 : ℝ) ^ B := by positivity
    have hsum2 : (3 * (1 + 4 * (k : ℝ) / (2 : ℝ) ^ B)) * (Bad2.card : ℝ) ≤
        ∑ S ∈ U, (bigPartCount k B S : ℝ) := by
      calc (3 * (1 + 4 * (k : ℝ) / (2 : ℝ) ^ B)) * (Bad2.card : ℝ)
          = ∑ _S ∈ Bad2, (3 * (1 + 4 * (k : ℝ) / (2 : ℝ) ^ B)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ S ∈ Bad2, (bigPartCount k B S : ℝ) := by
            refine Finset.sum_le_sum fun S hS => ?_
            rw [Finset.mem_filter] at hS
            have hgt : 3 + 12 * (k : ℝ) / (2 : ℝ) ^ B < (bigPartCount k B S : ℝ) := not_le.mp hS.2
            have heq : 3 * (1 + 4 * (k : ℝ) / (2 : ℝ) ^ B) = 3 + 12 * (k : ℝ) / (2 : ℝ) ^ B := by ring
            linarith
        _ ≤ ∑ S ∈ U, (bigPartCount k B S : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
    have hexp := expected_bigPartCount_le k B hk hB
    rw [← compSubsets_card k hk] at hexp
    nlinarith
  -- `U ⊆ goodBlockSet k B ∪ Bad1 ∪ Bad2`, so `|U| ≤ |good| + |Bad1| + |Bad2|`
  have hcov : U.card ≤ (goodBlockSet k B).card + Bad1.card + Bad2.card := by
    have hsub : U ⊆ goodBlockSet k B ∪ (Bad1 ∪ Bad2) := by
      intro S hS
      simp only [Finset.mem_union, goodBlockSet, Bad1, Bad2, Finset.mem_filter]
      by_cases h1 : (cycQ 3 (compOfSubset k S) : ℝ) ≤ 5625 * (2 : ℝ) ^ (2 * k)
      · by_cases h2 : (bigPartCount k B S : ℝ) ≤ 3 + 12 * (k : ℝ) / (2 : ℝ) ^ B
        · exact Or.inl ⟨hS, h1, h2⟩
        · exact Or.inr (Or.inr ⟨hS, h2⟩)
      · exact Or.inr (Or.inl ⟨hS, h1⟩)
    calc U.card ≤ (goodBlockSet k B ∪ (Bad1 ∪ Bad2)).card := Finset.card_le_card hsub
      _ ≤ (goodBlockSet k B).card + (Bad1 ∪ Bad2).card := Finset.card_union_le _ _
      _ ≤ (goodBlockSet k B).card + (Bad1.card + Bad2.card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = (goodBlockSet k B).card + Bad1.card + Bad2.card := by omega
  have hcovR : (U.card : ℝ) ≤ ((goodBlockSet k B).card : ℝ) + (Bad1.card : ℝ) + (Bad2.card : ℝ) := by
    exact_mod_cast hcov
  have hthird : (U.card : ℝ) / 3 ≤ ((goodBlockSet k B).card : ℝ) := by linarith
  have hbin := choose_two_k_pred_ge k hk
  rw [← compSubsets_card k hk] at hbin
  calc (2 : ℝ) ^ (2 * k) / (12 * Real.sqrt (2 * k : ℝ))
      = ((2 : ℝ) ^ (2 * k) / (4 * Real.sqrt (2 * k : ℝ))) / 3 := by ring
    _ ≤ (U.card : ℝ) / 3 := by gcongr
    _ ≤ ((goodBlockSet k B).card : ℝ) := hthird

/-- Normalized Fourier transform of the uniform measure on `goodBlockSet k B` mod `m`. -/
noncomputable def blockFourier (k B m : ℕ) [NeZero m] (t : ZMod m) : ℂ :=
  (((goodBlockSet k B).card : ℂ)⁻¹) *
    expSum m (goodBlockSet k B) (fun S => (cycQ 3 (compOfSubset k S) : ZMod m)) t

lemma blockFourier_norm_le_one (k B m : ℕ) [NeZero m] (t : ZMod m) :
    ‖blockFourier k B m t‖ ≤ 1 := by
  unfold blockFourier expSum
  by_cases hc : (goodBlockSet k B).card = 0
  · simp [hc]
  · have hpos : (0 : ℝ) < ((goodBlockSet k B).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ S ∈ goodBlockSet k B, (ZMod.stdAddChar (t * (cycQ 3 (compOfSubset k S) : ZMod m)) : ℂ)‖ ≤
        ((goodBlockSet k B).card : ℝ) := by
      calc ‖∑ S ∈ goodBlockSet k B, (ZMod.stdAddChar (t * (cycQ 3 (compOfSubset k S) : ZMod m)) : ℂ)‖
          ≤ ∑ S ∈ goodBlockSet k B, ‖(ZMod.stdAddChar (t * (cycQ 3 (compOfSubset k S) : ZMod m)) : ℂ)‖ :=
            norm_sum_le _ _
        _ = ∑ _S ∈ goodBlockSet k B, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => AddChar.norm_apply _ _
        _ = ((goodBlockSet k B).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    calc ((goodBlockSet k B).card : ℝ)⁻¹ *
          ‖∑ S ∈ goodBlockSet k B, (ZMod.stdAddChar (t * (cycQ 3 (compOfSubset k S) : ZMod m)) : ℂ)‖
        ≤ ((goodBlockSet k B).card : ℝ)⁻¹ * ((goodBlockSet k B).card : ℝ) := by gcongr
      _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- **Stage 1E (Parseval `L²` Fourier Energy Bound on `ZMod m`):**
For any `k ≥ 1`, `B ≥ 1`, and modulus `m ≥ 1` with `m ≤ 2^(2k) < 8 * m`,
`∑_{t : ZMod m} ‖blockFourier k B m t‖² ≤ 540012 * √(2k)`. -/
theorem block_fourier_l2_le (k B m : ℕ) [NeZero m] (hk : 1 ≤ k) (hB : 1 ≤ B)
    (hm_le : m ≤ 2 ^ (2 * k)) (hm_gt : 2 ^ (2 * k) < 8 * m) :
    ∑ t : ZMod m, ‖blockFourier k B m t‖ ^ 2 ≤ 540012 * Real.sqrt (2 * k : ℝ) := by
  set A := goodBlockSet k B with hA_def
  have hcard_ge := goodBlockSet_card_ge k B hk hB
  have hApos : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (by positivity) hcard_ge
  have hsum_eq : ∑ t : ZMod m, ‖blockFourier k B m t‖ ^ 2 =
      ((A.card : ℝ) ^ 2)⁻¹ *
        ∑ t : ZMod m, ‖expSum m A (fun S => (cycQ 3 (compOfSubset k S) : ZMod m)) t‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold blockFourier
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
  rw [hsum_eq, expSum_second_moment]
  -- Bound the collision count `#{(S₁, S₂) ∈ A × A : Q(S₁) ≡ Q(S₂) mod m} ≤ 45001 * |A|`
  -- For fixed `S₁ ∈ A`, `S₂ ↦ Q(S₂)` is injective on `A`, takes values in `[0, 5625 * 2^(2k)] ⊂ [0, 45000 * m)`,
  -- so each residue class mod `m` has at most `45001` elements!
  have hcoll : (((A ×ˢ A).filter (fun p =>
      (cycQ 3 (compOfSubset k p.1) : ZMod m) = (cycQ 3 (compOfSubset k p.2) : ZMod m))).card : ℝ) ≤
      45001 * (A.card : ℝ) := by
    have hnat : ((A ×ˢ A).filter (fun p =>
        (cycQ 3 (compOfSubset k p.1) : ZMod m) = (cycQ 3 (compOfSubset k p.2) : ZMod m))).card ≤
        45001 * A.card := by
      have hfib : ((A ×ˢ A).filter (fun p =>
          (cycQ 3 (compOfSubset k p.1) : ZMod m) = (cycQ 3 (compOfSubset k p.2) : ZMod m))).card =
          ∑ S₁ ∈ A, (A.filter (fun S₂ =>
            (cycQ 3 (compOfSubset k S₁) : ZMod m) = (cycQ 3 (compOfSubset k S₂) : ZMod m))).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun S₁ _ => by rw [← Finset.card_filter]
      rw [hfib]
      calc ∑ S₁ ∈ A, (A.filter (fun S₂ =>
              (cycQ 3 (compOfSubset k S₁) : ZMod m) = (cycQ 3 (compOfSubset k S₂) : ZMod m))).card
          ≤ ∑ _S₁ ∈ A, 45001 := by
            refine Finset.sum_le_sum fun S₁ _ => ?_
            -- Map `S₂ ↦ (cycQ 3 (compOfSubset k S₂)).natAbs / m ∈ range 45001` injectively!
            have hle_card : (A.filter (fun S₂ =>
                (cycQ 3 (compOfSubset k S₁) : ZMod m) = (cycQ 3 (compOfSubset k S₂) : ZMod m))).card ≤
                (Finset.range 45001).card := by
              refine Finset.card_le_card_of_injOn (fun S₂ => (cycQ 3 (compOfSubset k S₂)).natAbs / m) ?_ ?_
              · intro S₂ hS₂
                rw [Finset.mem_coe, Finset.mem_filter, hA_def, goodBlockSet, Finset.mem_filter] at hS₂
                rw [Finset.mem_coe, Finset.mem_range]
                have hQnn : 0 ≤ cycQ 3 (compOfSubset k S₂) := cycQ_nonneg (by norm_num) _
                have hQleR : (cycQ 3 (compOfSubset k S₂) : ℝ) ≤ 5625 * (2 : ℝ) ^ (2 * k) := hS₂.1.2.1
                have hQle : (cycQ 3 (compOfSubset k S₂)).natAbs ≤ 5625 * 2 ^ (2 * k) := by
                  have hZ : cycQ 3 (compOfSubset k S₂) ≤ ((5625 * 2 ^ (2 * k) : ℕ) : ℤ) := by
                    exact_mod_cast hQleR
                  omega
                have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
                have hlt : (cycQ 3 (compOfSubset k S₂)).natAbs < 45001 * m := by nlinarith
                exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
              · intro S₂ hS₂ S₃ hS₃ hdiv
                rw [Finset.mem_coe, Finset.mem_filter] at hS₂ hS₃
                have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
                have hmod : (cycQ 3 (compOfSubset k S₂)).natAbs % m =
                    (cycQ 3 (compOfSubset k S₃)).natAbs % m := by
                  have hz : (cycQ 3 (compOfSubset k S₂) : ZMod m) = (cycQ 3 (compOfSubset k S₃) : ZMod m) :=
                    hS₂.2.symm.trans hS₃.2
                  have hnn2 : 0 ≤ cycQ 3 (compOfSubset k S₂) := cycQ_nonneg (by norm_num) _
                  have hnn3 : 0 ≤ cycQ 3 (compOfSubset k S₃) := cycQ_nonneg (by norm_num) _
                  have hc2 : (cycQ 3 (compOfSubset k S₂) : ZMod m) =
                      ((cycQ 3 (compOfSubset k S₂)).natAbs : ZMod m) := by
                    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnn2]
                  have hc3 : (cycQ 3 (compOfSubset k S₃) : ZMod m) =
                      ((cycQ 3 (compOfSubset k S₃)).natAbs : ZMod m) := by
                    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnn3]
                  rw [hc2, hc3] at hz
                  have hval := congrArg ZMod.val hz
                  rw [ZMod.val_natCast, ZMod.val_natCast] at hval
                  exact hval
                have hnatEq : (cycQ 3 (compOfSubset k S₂)).natAbs = (cycQ 3 (compOfSubset k S₃)).natAbs := by
                  have e2 := Nat.div_add_mod (cycQ 3 (compOfSubset k S₂)).natAbs m
                  have e3 := Nat.div_add_mod (cycQ 3 (compOfSubset k S₃)).natAbs m
                  dsimp only at hdiv
                  rw [hdiv, hmod] at e2
                  omega
                have hQeq : cycQ 3 (compOfSubset k S₂) = cycQ 3 (compOfSubset k S₃) := by
                  have hnn2 : 0 ≤ cycQ 3 (compOfSubset k S₂) := cycQ_nonneg (by norm_num) _
                  have hnn3 : 0 ≤ cycQ 3 (compOfSubset k S₃) := cycQ_nonneg (by norm_num) _
                  omega
                have hS₂U : S₂ ∈ compSubsets k := (Finset.mem_filter.mp hS₂.1).1
                have hS₃U : S₃ ∈ compSubsets k := (Finset.mem_filter.mp hS₃.1).1
                have hsp2 := compOfSubset_spec hk hS₂U
                have hsp3 := compOfSubset_spec hk hS₃U
                have hcompEq := comp_cycQ_injective (hsp2.1.trans hsp3.1.symm)
                  (hsp2.2.1.trans hsp3.2.1.symm) hsp2.2.2.1 hsp3.2.2.1 hQeq
                exact compOfSubset_injective hk hS₂U hS₃U hcompEq
            simpa using hle_card
        _ = 45001 * A.card := by rw [Finset.sum_const, smul_eq_mul]; ring
    exact_mod_cast hnat
  -- Combine: `((A.card)^2)⁻¹ * (m * 45001 * A.card) = 45001 * m / A.card ≤ 45001 * 12 * √(2k)`!
  have hmR : (m : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by exact_mod_cast hm_le
  have h1 : ((A.card : ℝ) ^ 2)⁻¹ *
      ((m : ℝ) * (((A ×ˢ A).filter (fun p =>
        (cycQ 3 (compOfSubset k p.1) : ZMod m) = (cycQ 3 (compOfSubset k p.2) : ZMod m))).card : ℝ)) ≤
      45001 * ((m : ℝ) / (A.card : ℝ)) := by
    calc ((A.card : ℝ) ^ 2)⁻¹ *
          ((m : ℝ) * (((A ×ˢ A).filter (fun p =>
            (cycQ 3 (compOfSubset k p.1) : ZMod m) = (cycQ 3 (compOfSubset k p.2) : ZMod m))).card : ℝ))
        ≤ ((A.card : ℝ) ^ 2)⁻¹ * ((m : ℝ) * (45001 * (A.card : ℝ))) := by gcongr
      _ = 45001 * ((m : ℝ) / (A.card : ℝ)) := by field_simp [hApos.ne']
  have h2 : (m : ℝ) / (A.card : ℝ) ≤ 12 * Real.sqrt (2 * k : ℝ) := by
    rw [div_le_iff₀ hApos]
    have hmul : (2 : ℝ) ^ (2 * k) ≤ (A.card : ℝ) * (12 * Real.sqrt (2 * k : ℝ)) := by
      rw [div_le_iff₀ (by positivity)] at hcard_ge
      linarith
    linarith
  linarith

/-! ### Stage 2: Switches, Moving Spacer, Dispersed Marker, Strict Raney, & High-Conductor Bound -/

/-- Exact balanced fill word of length `L` and sum `S`, with all letters in `{S / L, S / L + 1}`. -/
def fillWord (L S : ℕ) : List ℕ :=
  List.replicate (L - S % L) (S / L) ++ List.replicate (S % L) (S / L + 1)

private lemma fillWord_length {L S : ℕ} (hL : 1 ≤ L) : (fillWord L S).length = L := by
  unfold fillWord
  have hmod : S % L < L := Nat.mod_lt S (by omega)
  simp only [List.length_append, List.length_replicate]
  omega

private lemma fillWord_sum {L S : ℕ} (hL : 1 ≤ L) : (fillWord L S).sum = S := by
  unfold fillWord
  have hmod : S % L < L := Nat.mod_lt S (by omega)
  simp only [List.sum_append, List.sum_replicate, smul_eq_mul]
  have hdiv := Nat.div_add_mod S L
  have : (L - S % L) * (S / L) + S % L * (S / L + 1) = L * (S / L) + S % L := by
    have h1 : (L - S % L) + S % L = L := by omega
    zify [hmod.le]
    ring
  rw [this, hdiv]

private lemma fillWord_mem_bounds {L S x : ℕ} (hx : x ∈ fillWord L S) :
    S / L ≤ x ∧ x ≤ S / L + 1 := by
  unfold fillWord at hx
  rw [List.mem_append, List.mem_replicate, List.mem_replicate] at hx
  rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega

/-- Binary `12 ↔ 21` switch pair. -/
def switchPair (b : Bool) : List ℕ := if b then [2, 1] else [1, 2]

/-- Block of `w` independent `12 ↔ 21` switches. -/
def switchBlock (w : ℕ) (e : Fin w → Bool) : List ℕ :=
  (List.finRange w).flatMap (fun j => switchPair (e j))

private lemma switchBlock_length (w : ℕ) (e : Fin w → Bool) :
    (switchBlock w e).length = 2 * w := by
  induction w with
  | zero => simp [switchBlock]
  | succ w ih =>
    have hcons : switchBlock (w + 1) e = switchPair (e 0) ++ switchBlock w (fun j => e j.succ) := by
      unfold switchBlock; rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    rw [hcons, List.length_append, ih]
    have hlen : (switchPair (e 0)).length = 2 := by cases e 0 <;> rfl
    rw [hlen]; omega

private lemma switchBlock_sum (w : ℕ) (e : Fin w → Bool) :
    (switchBlock w e).sum = 3 * w := by
  induction w with
  | zero => simp [switchBlock]
  | succ w ih =>
    have hcons : switchBlock (w + 1) e = switchPair (e 0) ++ switchBlock w (fun j => e j.succ) := by
      unfold switchBlock; rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    rw [hcons, List.sum_append, ih]
    have hsum : (switchPair (e 0)).sum = 3 := by cases e 0 <;> rfl
    rw [hsum]; omega

private lemma switchBlock_mem_le_two (w : ℕ) (e : Fin w → Bool) {x : ℕ} (hx : x ∈ switchBlock w e) :
    1 ≤ x ∧ x ≤ 2 := by
  unfold switchBlock at hx
  rw [List.mem_flatMap] at hx
  obtain ⟨j, _, hj⟩ := hx
  cases h : e j <;> simp [switchPair, h] at hj <;> rcases hj with rfl | rfl <;> omega

private lemma cycQ_switchBlock (w : ℕ) (e : Fin w → Bool) :
    cycQ 3 (switchBlock w e) = cycQ 3 (switchBlock w (fun _ => false)) +
      ∑ j : Fin w, if e j then (2 : ℤ) * 3 ^ (2 * (w - 1 - j.1)) * 2 ^ (3 * j.1) else 0 := by
  induction w with
  | zero => simp [switchBlock, cycQ]
  | succ w ih =>
    have hcons : ∀ f : Fin (w + 1) → Bool,
        switchBlock (w + 1) f = switchPair (f 0) ++ switchBlock w (fun j => f j.succ) := by
      intro f
      unfold switchBlock
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    rw [hcons e, hcons (fun _ => false), cycQ_append_45b, cycQ_append_45b,
      switchBlock_length, switchBlock_length, ih (fun j => e j.succ), Fin.sum_univ_succ]
    have hpair_sum : ∀ b : Bool, (switchPair b).sum = 3 := by intro b; cases b <;> rfl
    have hpair_q : ∀ b : Bool, cycQ 3 (switchPair b) = if b then 7 else 5 := by
      intro b; cases b <;> decide
    rw [hpair_sum, hpair_sum, hpair_q, hpair_q]
    simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero,
      mul_zero, pow_zero, mul_one, Fin.val_succ]
    have hsum_shift : (2 : ℤ) ^ 3 * ∑ j : Fin w,
        (if e j.succ then (2 : ℤ) * 3 ^ (2 * (w - 1 - j.1)) * 2 ^ (3 * j.1) else 0) =
        ∑ j : Fin w, if e j.succ then (2 : ℤ) * 3 ^ (2 * (w - (j.1 + 1))) * 2 ^ (3 * (j.1 + 1)) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · have hsub : w - (j.1 + 1) = w - 1 - j.1 := by omega
        rw [hsub, mul_add, pow_add]; ring
      · ring
    rw [mul_add, hsum_shift]
    cases e 0 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring

/-- Cyclic lag exception count `#{j < w.length : w[j] ≠ w[(j + r) % w.length]}` for a word `w`. -/
def cyclicLagExceptions (w : List ℕ) (r : ℕ) : ℕ :=
  ((Finset.range w.length).filter (fun j => w.getD j 0 ≠ w.getD ((j + r) % w.length) 0)).card

/-- A word `w` is `c`-dispersed if it has at least `c * w.length` exceptions at EVERY nonzero
cyclic lag `1 ≤ r < w.length`. -/
def IsDispersed (c : ℝ) (w : List ℕ) : Prop :=
  ∀ r, 1 ≤ r → r < w.length → c * (w.length : ℝ) ≤ (cyclicLagExceptions w r : ℝ)

lemma isPrimitive_of_isDispersed {c : ℝ} (hc : 0 < c) {w : List ℕ} (hw : 0 < w.length)
    (hdisp : IsDispersed c w) : IsPrimitiveWord w := by
  intro r hr0 hrl hrot
  have hpos : (0 : ℝ) < (cyclicLagExceptions w r : ℝ) :=
    lt_of_lt_of_le (mul_pos hc (Nat.cast_pos.mpr hw)) (hdisp r hr0 hrl)
  have hne : 0 < cyclicLagExceptions w r := by exact_mod_cast hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hne
  rw [Finset.mem_filter, Finset.mem_range] at hj
  have hget : (w.rotate r).getD j 0 = w.getD ((j + r) % w.length) 0 := by
    have hlt1 : j < (w.rotate r).length := by rw [List.length_rotate]; exact hj.1
    have hlt2 : (j + r) % w.length < w.length := Nat.mod_lt _ hw
    rw [List.getD_eq_getElem _ _ hlt1, List.getD_eq_getElem _ _ hlt2, List.getElem_rotate]
  rw [hrot] at hget
  exact hj.2 hget

/-- **Probabilistic Existence of a Dispersed Binary Marker Pattern:**
For every `L ≥ 200`, there exists a binary pattern `p : Fin L → Bool` such that at EVERY shift
`1 ≤ r ≤ L / 2`, at least `L / 16` indices `j` satisfy `j + r < L` and `p j ≠ p (j + r)`.
Proved by elementary integer Chernoff counting (`c = 3`, `16^M / 27^M`). -/
theorem exists_dispersed_binary_pattern {L : ℕ} (hL : 200 ≤ L) :
    ∃ p : Fin L → Bool, ∀ r : ℕ, 1 ≤ r → 2 * r ≤ L →
      L / 16 ≤ ((Finset.univ : Finset (Fin L)).filter
        (fun j => ∃ h : j.1 + r < L, p j ≠ p ⟨j.1 + r, h⟩)).card := by
  -- For each `r ∈ Icc 1 (L / 2)`, let `Bad r` be the set of `p : Fin L → Bool` failing at lag `r`.
  set U : Finset (Fin L → Bool) := Finset.univ
  have hUcard : U.card = 2 ^ L := by simp [U]
  let Bad : ℕ → Finset (Fin L → Bool) := fun r =>
    U.filter fun p => ((Finset.univ : Finset (Fin L)).filter
      (fun j => ∃ h : j.1 + r < L, p j ≠ p ⟨j.1 + r, h⟩)).card < L / 16
  -- Bound `(Bad r).card` for each `1 ≤ r ≤ L / 2`!
  have hBad_le : ∀ r ∈ Finset.Icc 1 (L / 2),
      ((Bad r).card : ℝ) * (L / 2 : ℝ) < (2 ^ L : ℝ) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    obtain ⟨hr1, hr2⟩ := hr
    -- Disjoint pairs: `Mset := {j : Fin L | j.1 + r < L ∧ (j.1 / r) % 2 = 0}`
    set Mset : Finset (Fin L) :=
      Finset.univ.filter (fun j : Fin L => j.1 + r < L ∧ (j.1 / r) % 2 = 0)
    -- Show `L / 4 ≤ Mset.card` (since `L - r ≤ 2 * Mset.card`!)
    have hM_ge : L / 4 ≤ Mset.card := by
      set All : Finset (Fin L) := Finset.univ.filter (fun j : Fin L => j.1 + r < L)
      have hAll_card : All.card = L - r := by
        have hbij : All.card = (Finset.range (L - r)).card := by
          refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_filter] at hj; rw [Finset.mem_range]; omega
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro x hx; rw [Finset.mem_range] at hx
            exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have hOther_le : (All \ Mset).card ≤ Mset.card := by
        refine Finset.card_le_card_of_injOn (fun j => ⟨j.1 - r, by omega⟩) ?_ ?_
        · intro j hj
          rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hj
          have hlt : j.1 + r < L := hj.1.2
          have hodd : (j.1 / r) % 2 = 1 := by
            have : (j.1 / r) % 2 ≠ 0 := fun h0 => hj.2 ⟨Finset.mem_univ _, hlt, h0⟩
            omega
          have hge_r : r ≤ j.1 := by
            by_contra hlt_r
            have : j.1 / r = 0 := Nat.div_eq_of_lt (by omega)
            omega
          have hdiv_sub : (j.1 - r) / r = j.1 / r - 1 := by
            have h1 := Nat.div_eq_sub_div (by omega : 0 < r) hge_r
            exact Nat.eq_sub_of_add_eq h1.symm
          have hq_pos : 1 ≤ j.1 / r := Nat.div_pos hge_r (by omega)
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩
          change (j.1 - r) / r % 2 = 0
          rw [hdiv_sub]; omega
        · intro j₁ hj₁ j₂ hj₂ heq
          rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hj₁ hj₂
          have hodd1 : (j₁.1 / r) % 2 ≠ 0 := fun h0 => hj₁.2 ⟨Finset.mem_univ _, hj₁.1.2, h0⟩
          have hodd2 : (j₂.1 / r) % 2 ≠ 0 := fun h0 => hj₂.2 ⟨Finset.mem_univ _, hj₂.1.2, h0⟩
          have hge1 : r ≤ j₁.1 := by
            by_contra h; have := Nat.div_eq_of_lt (show j₁.1 < r by omega); omega
          have hge2 : r ≤ j₂.1 := by
            by_contra h; have := Nat.div_eq_of_lt (show j₂.1 < r by omega); omega
          have hval : j₁.1 - r = j₂.1 - r := congrArg Fin.val heq
          exact Fin.ext (by omega)
      have hsub : Mset ⊆ All := by
        intro j hj; rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, hj.2.1⟩
      have hsum := Finset.card_sdiff_add_card_eq_card hsub
      omega
    -- Map `j ∈ Mset` to `shift j := ⟨j.1 + r, ...⟩`: the image `Rset` is disjoint from `Mset` and has card `Mset.card`!
    set Rset : Finset (Fin L) :=
      Finset.univ.filter (fun k : Fin L => r ≤ k.1 ∧ ((k.1 - r) / r) % 2 = 0)
    have hdisj_MR : Disjoint Mset Rset := by
      rw [Finset.disjoint_left]
      intro j hjM hjR
      rw [Finset.mem_filter] at hjM hjR
      have hdiv : (j.1 - r) / r = j.1 / r - 1 := by
        have := Nat.div_eq_sub_div (by omega : 0 < r) hjR.2.1; omega
      have hpos : 1 ≤ j.1 / r := Nat.div_pos hjR.2.1 (by omega)
      omega
    -- Bijection on `Fin L → Bool`: flip `p k` at `k ∈ Rset` by `xor (p (k - r)) (p k)`!
    let Φ : (Fin L → Bool) → (Fin L → Bool) := fun p k =>
      if h : r ≤ k.1 ∧ ((k.1 - r) / r) % 2 = 0 then xor (p ⟨k.1 - r, by omega⟩) (p k) else p k
    have hΦ_inv : ∀ p, Φ (Φ p) = p := by
      intro p
      funext k
      dsimp only [Φ]
      by_cases h : r ≤ k.1 ∧ ((k.1 - r) / r) % 2 = 0
      · have hnot : ¬ (r ≤ (k.1 - r) ∧ (((k.1 - r) - r) / r) % 2 = 0) := by
          intro h2
          have hdiv : ((k.1 - r) - r) / r = (k.1 - r) / r - 1 := by
            have := Nat.div_eq_sub_div (by omega : 0 < r) h2.1; omega
          have hpos : 1 ≤ (k.1 - r) / r := Nat.div_pos h2.1 (by omega)
          omega
        rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h),
          dite_eq_right_of_eq_false (eq_false hnot)]
        cases p ⟨k.1 - r, by omega⟩ <;> cases p k <;> rfl
      · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h)]
    have hΦ_inj : Function.Injective Φ := Function.LeftInverse.injective hΦ_inv
    -- For every `p ∈ Bad r`, `((Rset.filter (fun k => Φ p k = true)).card) < L / 16`!
    have hΦ_count : ∀ p ∈ Bad r, (Rset.filter (fun k => Φ p k = true)).card < L / 16 := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hle : (Rset.filter (fun k => Φ p k = true)).card ≤
          ((Finset.univ : Finset (Fin L)).filter
            (fun j => ∃ h : j.1 + r < L, p j ≠ p ⟨j.1 + r, h⟩)).card := by
        refine Finset.card_le_card_of_injOn (fun k => ⟨k.1 - r, by omega⟩) ?_ ?_
        · intro k hk
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hk
          obtain ⟨⟨_, hkr, hkmod⟩, htrue⟩ := hk
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ⟨by dsimp only; omega, ?_⟩⟩
          dsimp only [Φ] at htrue
          simp only [hkr, hkmod, and_self, ↓reduceDIte] at htrue
          have heq : (⟨k.1 - r + r, by omega⟩ : Fin L) = k := Fin.ext (by dsimp only; omega)
          rw [heq]
          intro hpeq
          rw [hpeq, Bool.xor_self] at htrue
          exact Bool.false_ne_true htrue
        · intro k₁ hk₁ k₂ hk₂ heq
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hk₁ hk₂
          have hval : k₁.1 - r = k₂.1 - r := congrArg Fin.val heq
          exact Fin.ext (by omega)
      omega
    -- Wait: `Rset.card = Mset.card`, and for `q = Φ p`:
    -- `3^{Rset.card - L/16} * (Bad r).card ≤ ∑_{q : Fin L → Bool} 3^{#{k ∈ Rset : q k = false}}`
    -- `= 2^{L - Rset.card} * 4^{Rset.card}`!
    have hRcard : Rset.card = Mset.card := by
      refine Finset.card_bij (fun k _ => ⟨k.1 - r, by omega⟩) ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_filter] at hk ⊢; exact ⟨Finset.mem_univ _, by dsimp only; omega, hk.2.2⟩
      · intro k₁ hk₁ k₂ hk₂ h
        rw [Finset.mem_filter] at hk₁ hk₂
        exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      · intro j hj; rw [Finset.mem_filter] at hj
        refine ⟨⟨j.1 + r, hj.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩, ?_⟩
        · dsimp only; rw [Nat.add_sub_cancel]; exact hj.2.2
        · exact Fin.ext (by dsimp only; omega)
    set M := Rset.card with hM_def
    have hM_ge4 : L / 4 ≤ M := by rw [hRcard]; exact hM_ge
    -- Sum `3^{#{k ∈ Rset : q k = false}}` over ALL `q : Fin L → Bool` equals `2^{L - M} * 4^M`!
    have hsum_all : ∑ q : Fin L → Bool, 3 ^ (Rset.filter (fun k => q k = false)).card =
        2 ^ (L - M) * 4 ^ M := by
      have hterm : ∀ q : Fin L → Bool,
          3 ^ (Rset.filter (fun k => q k = false)).card =
            ∏ k : Fin L, if k ∈ Rset then (if q k = false then (3 : ℕ) else 1) else 1 := by
        intro q
        rw [← Finset.prod_filter (p := fun k => k ∈ Rset)]
        have hf : Finset.univ.filter (fun k => k ∈ Rset) = Rset := by ext k; simp
        rw [hf, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (k : Fin L) (b : Bool) =>
        if k ∈ Rset then (if b = false then (3 : ℕ) else 1) else 1)]
      have hval : ∀ k : Fin L,
          (∑ b : Bool, if k ∈ Rset then (if b = false then (3 : ℕ) else 1) else 1) =
            if k ∈ Rset then 4 else 2 := by
        intro k; split_ifs <;> decide
      simp_rw [hval]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hc1 : (Finset.univ.filter (fun k : Fin L => k ∈ Rset)).card = M := by
        have : Finset.univ.filter (fun k : Fin L => k ∈ Rset) = Rset := by ext k; simp
        rw [this]
      have hc2 : (Finset.univ.filter (fun k : Fin L => k ∉ Rset)).card = L - M := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L)))
          (p := fun k => k ∈ Rset)
        simp only [Finset.card_univ, Fintype.card_fin] at this
        omega
      rw [hc1, hc2, mul_comm]
    -- On `q ∈ (Bad r).image Φ`, `#{k ∈ Rset : q k = false} ≥ M - L / 16`!
    have hBad_pow : (Bad r).card * 3 ^ (M - L / 16) ≤ 2 ^ (L - M) * 4 ^ M := by
      have hcard_img : ((Bad r).image Φ).card = (Bad r).card :=
        Finset.card_image_of_injective _ hΦ_inj
      calc (Bad r).card * 3 ^ (M - L / 16)
          = ∑ _q ∈ (Bad r).image Φ, 3 ^ (M - L / 16) := by
              rw [Finset.sum_const, hcard_img, smul_eq_mul]
        _ ≤ ∑ q ∈ (Bad r).image Φ, 3 ^ (Rset.filter (fun k => q k = false)).card := by
            refine Finset.sum_le_sum fun q hq => ?_
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
            have hlt := hΦ_count p hp
            have hpart := Finset.card_filter_add_card_filter_not (s := Rset) (p := fun k => Φ p k = true)
            have hfalse : Rset.filter (fun k => Φ p k = false) =
                Rset.filter (fun k => ¬ Φ p k = true) := by
              ext k; simp
            rw [hfalse]
            exact Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ ∑ q : Fin L → Bool, 3 ^ (Rset.filter (fun k => q k = false)).card :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = 2 ^ (L - M) * 4 ^ M := hsum_all
    have hM_le : M ≤ L := by
      have := Finset.card_le_univ Rset; simpa using this
    have h3M : 3 * M ≤ 4 * (M - L / 16) := by omega
    have h4pow : (Bad r).card ^ 4 * 27 ^ M ≤ (2 ^ L) ^ 4 * 16 ^ M := by
      have h1 : (Bad r).card ^ 4 * 3 ^ (3 * M) ≤ (Bad r).card ^ 4 * 3 ^ (4 * (M - L / 16)) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h3M)
      have h2 : (Bad r).card ^ 4 * 3 ^ (4 * (M - L / 16)) = ((Bad r).card * 3 ^ (M - L / 16)) ^ 4 := by
        rw [mul_pow, ← pow_mul, mul_comm 4]
      have h3 : ((Bad r).card * 3 ^ (M - L / 16)) ^ 4 ≤ (2 ^ (L - M) * 4 ^ M) ^ 4 :=
        Nat.pow_le_pow_left hBad_pow 4
      have h4 : (2 ^ (L - M) * 4 ^ M) ^ 4 = (2 ^ L) ^ 4 * 16 ^ M := by
        have h4eq : (4 : ℕ) ^ M = 2 ^ M * 2 ^ M := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have h16 : (2 ^ M) ^ 4 = 16 ^ M := by
          rw [← pow_mul, mul_comm M 4, pow_mul]; norm_num
        rw [h4eq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hM_le, mul_pow, h16]
      have h27 : (3 : ℕ) ^ (3 * M) = 27 ^ M := by rw [pow_mul]; norm_num
      rw [← h27]
      exact h1.trans (h2.le.trans (h3.trans h4.le))
    have hind : ∀ m : ℕ, 50 ≤ m → (2 * m + 2) ^ 4 * 16 ^ m < 27 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
        have hstep : (2 * (m + 1) + 2) ^ 4 * 16 ≤ 27 * (2 * m + 2) ^ 4 := by
          have h1 : 10 * (2 * (m + 1) + 2) ≤ 11 * (2 * m + 2) := by omega
          have h4 : (10 * (2 * (m + 1) + 2)) ^ 4 ≤ (11 * (2 * m + 2)) ^ 4 := Nat.pow_le_pow_left h1 4
          rw [mul_pow, mul_pow] at h4
          have h10 : 10 ^ 4 = 10000 := by decide
          have h11 : 11 ^ 4 = 14641 := by decide
          rw [h10, h11] at h4
          omega
        calc (2 * (m + 1) + 2) ^ 4 * 16 ^ (m + 1)
            = ((2 * (m + 1) + 2) ^ 4 * 16) * 16 ^ m := by rw [pow_succ]; ring
          _ ≤ (27 * (2 * m + 2) ^ 4) * 16 ^ m := Nat.mul_le_mul_right _ hstep
          _ = 27 * ((2 * m + 2) ^ 4 * 16 ^ m) := by ring
          _ < 27 * 27 ^ m := Nat.mul_lt_mul_of_pos_left ih (by decide)
          _ = 27 ^ (m + 1) := by rw [pow_succ]; ring
    have hL2_le' : (L + 1) / 2 ≤ 2 * M + 2 := by omega
    have hstrict' : ((L + 1) / 2) ^ 4 * 16 ^ M < 27 ^ M :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hL2_le' 4)) (hind M (by omega))
    have hlt_nat' : ((Bad r).card * ((L + 1) / 2)) ^ 4 < (2 ^ L) ^ 4 := by
      have hmul : ((Bad r).card * ((L + 1) / 2)) ^ 4 * 27 ^ M < (2 ^ L) ^ 4 * 27 ^ M := by
        calc ((Bad r).card * ((L + 1) / 2)) ^ 4 * 27 ^ M
            = ((Bad r).card ^ 4 * 27 ^ M) * ((L + 1) / 2) ^ 4 := by rw [mul_pow]; ring
          _ ≤ ((2 ^ L) ^ 4 * 16 ^ M) * ((L + 1) / 2) ^ 4 := Nat.mul_le_mul_right _ h4pow
          _ = (2 ^ L) ^ 4 * (((L + 1) / 2) ^ 4 * 16 ^ M) := by ring
          _ < (2 ^ L) ^ 4 * 27 ^ M := Nat.mul_lt_mul_of_pos_left hstrict' (by positivity)
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hlt_nat1' : (Bad r).card * ((L + 1) / 2) < 2 ^ L := by
      by_contra hge
      have h4 := Nat.pow_le_pow_left (show 2 ^ L ≤ (Bad r).card * ((L + 1) / 2) by omega) 4
      omega
    have hle_half : (L / 2 : ℝ) ≤ (((L + 1) / 2 : ℕ) : ℝ) := by
      have : L ≤ 2 * ((L + 1) / 2) := by omega
      have hR : (L : ℝ) ≤ 2 * (((L + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hcast' : ((Bad r).card : ℝ) * (((L + 1) / 2 : ℕ) : ℝ) < (2 : ℝ) ^ L := by
      exact_mod_cast hlt_nat1'
    have hnn : (0 : ℝ) ≤ ((Bad r).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  -- Union bound: `((Icc 1 (L / 2)).biUnion Bad).card < 2 ^ L = U.card`!
  have hunion_lt : ((Finset.Icc 1 (L / 2)).biUnion Bad).card < U.card := by
    have h1 : (((Finset.Icc 1 (L / 2)).biUnion Bad).card : ℝ) ≤
        ∑ r ∈ Finset.Icc 1 (L / 2), ((Bad r).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hpos : (0 : ℝ) < (L / 2 : ℝ) := by
      have : (200 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    have hsum_lt : (∑ r ∈ Finset.Icc 1 (L / 2), ((Bad r).card : ℝ)) * (L / 2 : ℝ) <
        ((Finset.Icc 1 (L / 2)).card : ℝ) * (2 : ℝ) ^ L := by
      rw [Finset.sum_mul]
      have hne : (Finset.Icc 1 (L / 2)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      calc ∑ r ∈ Finset.Icc 1 (L / 2), ((Bad r).card : ℝ) * (L / 2 : ℝ)
          < ∑ _r ∈ Finset.Icc 1 (L / 2), (2 : ℝ) ^ L := Finset.sum_lt_sum_of_nonempty hne hBad_le
        _ = ((Finset.Icc 1 (L / 2)).card : ℝ) * (2 : ℝ) ^ L := by rw [Finset.sum_const, nsmul_eq_mul]
    have hIcc_le : ((Finset.Icc 1 (L / 2)).card : ℝ) ≤ (L / 2 : ℝ) := by
      rw [Nat.card_Icc]
      have : L / 2 + 1 - 1 = L / 2 := by omega
      rw [this]
      have : 2 * (L / 2) ≤ L := Nat.mul_div_le L 2
      have hR : 2 * ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
      linarith
    have hltR : (((Finset.Icc 1 (L / 2)).biUnion Bad).card : ℝ) < (2 : ℝ) ^ L := by
      have h2p : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
      nlinarith
    rw [hUcard]
    exact_mod_cast hltR
  obtain ⟨p, hpU, hpNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
  refine ⟨p, fun r hr1 hr2 => ?_⟩
  by_contra hlt
  push Not at hlt
  exact hpNot (Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr1, by omega⟩,
    Finset.mem_filter.mpr ⟨hpU, hlt⟩⟩)

/-- Conductor (additive order) of a frequency `t ∈ ZMod m`: `m / gcd(t.val, m)`. -/
def conductor (m : ℕ) (t : ZMod m) : ℕ :=
  m / Nat.gcd t.val m

private lemma conductor_pos {m : ℕ} [NeZero m] (t : ZMod m) : 0 < conductor m t := by
  unfold conductor
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  exact Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ hm)

private lemma conductor_dvd_of_mul_eq_zero {m : ℕ} [NeZero m] (t : ZMod m) {r : ℤ}
    (h : (r : ZMod m) * t = 0) : conductor m t ∣ r.natAbs := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  set d := Nat.gcd t.val m
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hm
  have hq : conductor m t * d = m := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have ht_dvd : d ∣ t.val := Nat.gcd_dvd_left _ _
  have hcop : Nat.Coprime (t.val / d) (conductor m t) := by
    have h1 := Nat.coprime_div_gcd_div_gcd hd_pos (m := t.val) (n := m)
    exact h1
  have hm_dvd : (m : ℤ) ∣ r * (t.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rwa [ZMod.natCast_zmod_val]
  have hm_nat : m ∣ r.natAbs * t.val := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hm_dvd
    rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact h1
  have hq_dvd : conductor m t ∣ r.natAbs * (t.val / d) := by
    have hmul : conductor m t * d ∣ (r.natAbs * (t.val / d)) * d := by
      rw [hq, mul_assoc, Nat.div_mul_cancel ht_dvd]
      exact hm_nat
    exact (Nat.mul_dvd_mul_iff_right hd_pos).mp hmul
  exact hcop.symm.dvd_of_dvd_mul_right hq_dvd

/-- Units `(2 : ZMod m)ˣ` and `(3 : ZMod m)ˣ` under `Nat.Coprime m 6`. -/
private noncomputable def unit2 (m : ℕ) [NeZero m] (hm6 : Nat.Coprime m 6) : (ZMod m)ˣ :=
  ZMod.unitOfCoprime 2 (Nat.Coprime.symm (hm6.coprime_dvd_right (by decide : 2 ∣ 6)))

private noncomputable def unit3 (m : ℕ) [NeZero m] (hm6 : Nat.Coprime m 6) : (ZMod m)ˣ :=
  ZMod.unitOfCoprime 3 (Nat.Coprime.symm (hm6.coprime_dvd_right (by decide : 3 ∣ 6)))

private lemma unit2_val (m : ℕ) [NeZero m] (hm6 : Nat.Coprime m 6) :
    ((unit2 m hm6 : (ZMod m)ˣ) : ZMod m) = 2 := by
  simp [unit2, ZMod.coe_unitOfCoprime]

private lemma unit3_val (m : ℕ) [NeZero m] (hm6 : Nat.Coprime m 6) :
    ((unit3 m hm6 : (ZMod m)ˣ) : ZMod m) = 3 := by
  simp [unit3, ZMod.coe_unitOfCoprime]

/-- **Stage 2A (High-Conductor `h²`-Distinctness):**
If `Nat.Coprime m 6`, `h ≥ 1`, and `6^h < conductor m t`, then the `h²` frequencies
`2^u * 3^{-i} * t` (`(i, u) ∈ Fin h × Fin h`) are pairwise distinct in `ZMod m`. -/
theorem high_conductor_spacer_injective {m : ℕ} [NeZero m] (hm6 : Nat.Coprime m 6)
    {h : ℕ} (t : ZMod m) (hcond : 6 ^ h < conductor m t) :
    Function.Injective (fun p : Fin h × Fin h =>
      (((unit2 m hm6) ^ p.2.1 * ((unit3 m hm6) ^ p.1.1)⁻¹ : (ZMod m)ˣ) : ZMod m) * t) := by
  rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩ heq
  -- Multiply both sides by `3^(i₁ + i₂)`
  have hmul : (((unit2 m hm6) ^ u₁.1 * (unit3 m hm6) ^ i₂.1 : (ZMod m)ˣ) : ZMod m) * t =
      (((unit2 m hm6) ^ u₂.1 * (unit3 m hm6) ^ i₁.1 : (ZMod m)ˣ) : ZMod m) * t := by
    have hstep := congrArg (fun z : ZMod m => (((unit3 m hm6) ^ i₁.1 * (unit3 m hm6) ^ i₂.1 : (ZMod m)ˣ) : ZMod m) * z) heq
    dsimp only at hstep
    rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul] at hstep
    have hL : (unit3 m hm6) ^ i₁.1 * (unit3 m hm6) ^ i₂.1 *
        ((unit2 m hm6) ^ u₁.1 * ((unit3 m hm6) ^ i₁.1)⁻¹) =
        (unit2 m hm6) ^ u₁.1 * (unit3 m hm6) ^ i₂.1 := by
      rw [mul_comm ((unit3 m hm6) ^ i₁.1) ((unit3 m hm6) ^ i₂.1),
        mul_comm ((unit2 m hm6) ^ u₁.1) ((unit3 m hm6) ^ i₁.1)⁻¹,
        mul_assoc ((unit3 m hm6) ^ i₂.1), ← mul_assoc ((unit3 m hm6) ^ i₁.1),
        mul_inv_cancel, one_mul, mul_comm]
    have hR : (unit3 m hm6) ^ i₁.1 * (unit3 m hm6) ^ i₂.1 *
        ((unit2 m hm6) ^ u₂.1 * ((unit3 m hm6) ^ i₂.1)⁻¹) =
        (unit2 m hm6) ^ u₂.1 * (unit3 m hm6) ^ i₁.1 := by
      rw [mul_comm ((unit2 m hm6) ^ u₂.1) ((unit3 m hm6) ^ i₂.1)⁻¹,
        mul_assoc ((unit3 m hm6) ^ i₁.1), ← mul_assoc ((unit3 m hm6) ^ i₂.1),
        mul_inv_cancel, one_mul, mul_comm]
    rw [hL, hR] at hstep
    exact hstep
  set diffZ : ℤ := ((2 ^ u₁.1 * 3 ^ i₂.1 : ℕ) : ℤ) - ((2 ^ u₂.1 * 3 ^ i₁.1 : ℕ) : ℤ)
  have hdiff : (diffZ : ZMod m) * t = 0 := by
    dsimp only [diffZ]
    push_cast
    have h2v := unit2_val m hm6
    have h3v := unit3_val m hm6
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, h2v, h3v] at hmul
    rw [sub_mul, hmul, sub_self]
  have hdvd := conductor_dvd_of_mul_eq_zero t hdiff
  have hbound : diffZ.natAbs < 6 ^ h := by
    have hh1 : 1 ≤ h := by have := i₁.2; omega
    dsimp only [diffZ]
    have h1 : 2 ^ u₁.1 * 3 ^ i₂.1 < 6 ^ h := by
      calc 2 ^ u₁.1 * 3 ^ i₂.1 ≤ 2 ^ (h - 1) * 3 ^ (h - 1) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
              (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 6 ^ (h - 1) := by rw [← mul_pow]; norm_num
        _ < 6 ^ h := Nat.pow_lt_pow_right (by decide) (by omega)
    have h2 : 2 ^ u₂.1 * 3 ^ i₁.1 < 6 ^ h := by
      calc 2 ^ u₂.1 * 3 ^ i₁.1 ≤ 2 ^ (h - 1) * 3 ^ (h - 1) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
              (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 6 ^ (h - 1) := by rw [← mul_pow]; norm_num
        _ < 6 ^ h := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hzero : diffZ.natAbs = 0 := by
    by_contra hnz
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hdvd
    omega
  have hnatEq : 2 ^ u₁.1 * 3 ^ i₂.1 = 2 ^ u₂.1 * 3 ^ i₁.1 := by dsimp only [diffZ] at hzero; omega
  -- Unique factorization of `2^a * 3^b` via coprimality of `2` and `3`
  have hu : u₁.1 = u₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd2 : 2 ^ (u₂.1 - u₁.1) ∣ 3 ^ i₂.1 := by
        have h1 : 2 ^ u₁.1 * 3 ^ i₂.1 = 2 ^ u₁.1 * (2 ^ (u₂.1 - u₁.1) * 3 ^ i₁.1) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le, hnatEq]
        have h2 := mul_left_cancel₀ (by positivity : 2 ^ u₁.1 ≠ 0) h1
        exact ⟨3 ^ i₁.1, h2⟩
      have hd : 2 ∣ 3 ^ i₂.1 := dvd_trans (dvd_pow_self 2 (by omega)) hd2
      have hcop : Nat.Coprime 2 (3 ^ i₂.1) := (by decide : Nat.Coprime 2 3).pow_right _
      have := hcop.dvd_of_dvd_mul_left (show 2 ∣ 3 ^ i₂.1 * 1 by simpa using hd)
      omega
    · have hd2 : 2 ^ (u₁.1 - u₂.1) ∣ 3 ^ i₁.1 := by
        have h1 : 2 ^ u₂.1 * (2 ^ (u₁.1 - u₂.1) * 3 ^ i₂.1) = 2 ^ u₂.1 * 3 ^ i₁.1 := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hgt.le, hnatEq]
        have h2 := mul_left_cancel₀ (by positivity : 2 ^ u₂.1 ≠ 0) h1
        exact ⟨3 ^ i₂.1, h2.symm⟩
      have hd : 2 ∣ 3 ^ i₁.1 := dvd_trans (dvd_pow_self 2 (by omega)) hd2
      have hcop : Nat.Coprime 2 (3 ^ i₁.1) := (by decide : Nat.Coprime 2 3).pow_right _
      have := hcop.dvd_of_dvd_mul_left (show 2 ∣ 3 ^ i₁.1 * 1 by simpa using hd)
      omega
  rw [hu] at hnatEq
  have hi3 : 3 ^ i₂.1 = 3 ^ i₁.1 := mul_left_cancel₀ (by positivity) hnatEq
  have hi : i₁.1 = i₂.1 := (Nat.pow_right_injective (by decide : 2 ≤ 3) hi3).symm
  exact Prod.ext (Fin.ext hi) (Fin.ext hu)

/-- **Stage 2B (High-Conductor Spacer-Averaged Cauchy–Schwarz Bound):**
Averaging over all `h²` spacers `(i, u) ∈ Fin h × Fin h`, the total contribution of all
high-conductor frequencies `6^h < conductor m t` to the 3-block Fourier L¹ sum is at most
`(540012 * √(2k))^(3/2) / h`. -/
theorem high_conductor_avg_bound {m : ℕ} [NeZero m] (hm6 : Nat.Coprime m 6)
    (k B h : ℕ) (hk : 1 ≤ k) (hB : 1 ≤ B) (hh : 1 ≤ h)
    (hm_le : m ≤ 2 ^ (2 * k)) (hm_gt : 2 ^ (2 * k) < 8 * m)
    (U₁ U₂ U₃ : (ZMod m)ˣ) :
    (1 / ((h : ℝ) ^ 2)) * ∑ p : Fin h × Fin h,
      ∑ t ∈ Finset.univ.filter (fun t : ZMod m => 6 ^ h < conductor m t),
        ‖blockFourier k B m ((U₁ : ZMod m) * t)‖ *
        ‖blockFourier k B m ((U₂ : ZMod m) * t)‖ *
        ‖blockFourier k B m ((U₃ : ZMod m) *
          (((unit2 m hm6) ^ p.2.1 * ((unit3 m hm6) ^ p.1.1)⁻¹ : (ZMod m)ˣ) : ZMod m) * t)‖ ≤
      (540012 * Real.sqrt (2 * k : ℝ)) * Real.sqrt (540012 * Real.sqrt (2 * k : ℝ)) / (h : ℝ) := by
  set E := ∑ t : ZMod m, ‖blockFourier k B m t‖ ^ 2 with hE_def
  have hE_le : E ≤ 540012 * Real.sqrt (2 * k : ℝ) := block_fourier_l2_le k B m hk hB hm_le hm_gt
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hunit_sum : ∀ U : (ZMod m)ˣ, ∑ t : ZMod m, ‖blockFourier k B m ((U : ZMod m) * t)‖ ^ 2 = E := by
    intro U
    rw [hE_def]
    let e : ZMod m ≃ ZMod m :=
      { toFun := fun t => (U : ZMod m) * t
        invFun := fun t => ((U⁻¹ : (ZMod m)ˣ) : ZMod m) * t
        left_inv := fun t => by dsimp only; rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        right_inv := fun t => by dsimp only; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] }
    exact Fintype.sum_equiv e (fun t => ‖blockFourier k B m ((U : ZMod m) * t)‖ ^ 2)
      (fun t => ‖blockFourier k B m t‖ ^ 2) (fun _ => rfl)
  -- Swap sums: for each high-conductor `t`, Cauchy–Schwarz over `p : Fin h × Fin h` gives
  -- `∑_p ‖F(U₃ * 2^u * 3^{-i} * t)‖ ≤ h * √E`!
  set H := Finset.univ.filter (fun t : ZMod m => 6 ^ h < conductor m t)
  have hinner : ∀ t ∈ H,
      ∑ p : Fin h × Fin h,
        ‖blockFourier k B m ((U₃ : ZMod m) *
          (((unit2 m hm6) ^ p.2.1 * ((unit3 m hm6) ^ p.1.1)⁻¹ : (ZMod m)ˣ) : ZMod m) * t)‖ ≤
        (h : ℝ) * Real.sqrt E := by
    intro t ht
    rw [Finset.mem_filter] at ht
    set g : Fin h × Fin h → ZMod m := fun p =>
      (U₃ : ZMod m) *
        (((unit2 m hm6) ^ p.2.1 * ((unit3 m hm6) ^ p.1.1)⁻¹ : (ZMod m)ˣ) : ZMod m) * t
    have hg_inj : Function.Injective g := by
      intro p₁ p₂ heq
      have h1 : (((unit2 m hm6) ^ p₁.2.1 * ((unit3 m hm6) ^ p₁.1.1)⁻¹ : (ZMod m)ˣ) : ZMod m) * t =
          (((unit2 m hm6) ^ p₂.2.1 * ((unit3 m hm6) ^ p₂.1.1)⁻¹ : (ZMod m)ˣ) : ZMod m) * t := by
        have hstep := congrArg (fun z : ZMod m => ((U₃⁻¹ : (ZMod m)ˣ) : ZMod m) * z) heq
        dsimp only [g] at hstep
        simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, one_mul] at hstep
        exact hstep
      exact high_conductor_spacer_injective hm6 t ht.2 h1
    have hsq_le : (∑ p : Fin h × Fin h, ‖blockFourier k B m (g p)‖) ^ 2 ≤
        ((h : ℝ) ^ 2) * E := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin h × Fin h))
        (fun _ => (1 : ℝ)) (fun p => ‖blockFourier k B m (g p)‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul] at hcs
      have hsub_le : ∑ p : Fin h × Fin h, ‖blockFourier k B m (g p)‖ ^ 2 ≤ E := by
        rw [← Finset.sum_image (f := fun s => ‖blockFourier k B m s‖ ^ 2) (fun x _ y _ h => hg_inj h)]
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      calc (∑ p : Fin h × Fin h, ‖blockFourier k B m (g p)‖) ^ 2
          ≤ ((h : ℝ) * (h : ℝ)) * ∑ p : Fin h × Fin h, ‖blockFourier k B m (g p)‖ ^ 2 := hcs
        _ ≤ ((h : ℝ) * (h : ℝ)) * E := by gcongr
        _ = (h : ℝ) ^ 2 * E := by ring
    have hnn : 0 ≤ ∑ p : Fin h × Fin h, ‖blockFourier k B m (g p)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hrhs_nn : 0 ≤ (h : ℝ) * Real.sqrt E := by positivity
    have hrhs_sq : ((h : ℝ) * Real.sqrt E) ^ 2 = (h : ℝ) ^ 2 * E := by
      rw [mul_pow, Real.sq_sqrt hE_nn]
    nlinarith [sq_nonneg ((∑ p : Fin h × Fin h, ‖blockFourier k B m (g p)‖) - (h : ℝ) * Real.sqrt E)]
  -- Outer Cauchy–Schwarz over `t ∈ H`: `∑_{t ∈ H} ‖F(U₁ t)‖ * ‖F(U₂ t)‖ ≤ E`!
  have houter : ∑ t ∈ H,
      ‖blockFourier k B m ((U₁ : ZMod m) * t)‖ * ‖blockFourier k B m ((U₂ : ZMod m) * t)‖ ≤ E := by
    have h1 : ∑ t ∈ H, ‖blockFourier k B m ((U₁ : ZMod m) * t)‖ * ‖blockFourier k B m ((U₂ : ZMod m) * t)‖ ≤
        ∑ t : ZMod m, ‖blockFourier k B m ((U₁ : ZMod m) * t)‖ * ‖blockFourier k B m ((U₂ : ZMod m) * t)‖ :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod m))
      (fun t => ‖blockFourier k B m ((U₁ : ZMod m) * t)‖)
      (fun t => ‖blockFourier k B m ((U₂ : ZMod m) * t)‖)
    rw [hunit_sum U₁, hunit_sum U₂] at hcs
    have hnn : 0 ≤ ∑ t : ZMod m,
        ‖blockFourier k B m ((U₁ : ZMod m) * t)‖ * ‖blockFourier k B m ((U₂ : ZMod m) * t)‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have h2 : ∑ t : ZMod m,
        ‖blockFourier k B m ((U₁ : ZMod m) * t)‖ * ‖blockFourier k B m ((U₂ : ZMod m) * t)‖ ≤ E := by
      nlinarith [sq_nonneg ((∑ t : ZMod m,
        ‖blockFourier k B m ((U₁ : ZMod m) * t)‖ * ‖blockFourier k B m ((U₂ : ZMod m) * t)‖) - E)]
    exact h1.trans h2
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  calc (1 / ((h : ℝ) ^ 2)) * ∑ p : Fin h × Fin h, ∑ t ∈ H,
          ‖blockFourier k B m ((U₁ : ZMod m) * t)‖ * ‖blockFourier k B m ((U₂ : ZMod m) * t)‖ *
          ‖blockFourier k B m ((U₃ : ZMod m) *
            (((unit2 m hm6) ^ p.2.1 * ((unit3 m hm6) ^ p.1.1)⁻¹ : (ZMod m)ˣ) : ZMod m) * t)‖
      = (1 / ((h : ℝ) ^ 2)) * ∑ t ∈ H,
          (‖blockFourier k B m ((U₁ : ZMod m) * t)‖ * ‖blockFourier k B m ((U₂ : ZMod m) * t)‖) *
          ∑ p : Fin h × Fin h, ‖blockFourier k B m ((U₃ : ZMod m) *
            (((unit2 m hm6) ^ p.2.1 * ((unit3 m hm6) ^ p.1.1)⁻¹ : (ZMod m)ˣ) : ZMod m) * t)‖ := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]
    _ ≤ (1 / ((h : ℝ) ^ 2)) * ∑ t ∈ H,
          (‖blockFourier k B m ((U₁ : ZMod m) * t)‖ * ‖blockFourier k B m ((U₂ : ZMod m) * t)‖) *
          ((h : ℝ) * Real.sqrt E) := by
        gcongr with t ht
        exact hinner t ht
    _ = ((h : ℝ) * Real.sqrt E / ((h : ℝ) ^ 2)) * ∑ t ∈ H,
          ‖blockFourier k B m ((U₁ : ZMod m) * t)‖ * ‖blockFourier k B m ((U₂ : ZMod m) * t)‖ := by
        rw [← Finset.sum_mul]; ring
    _ ≤ ((h : ℝ) * Real.sqrt E / ((h : ℝ) ^ 2)) * E := by
        gcongr
    _ = E * Real.sqrt E / (h : ℝ) := by field_simp [hh_pos.ne']
    _ ≤ (540012 * Real.sqrt (2 * k : ℝ)) * Real.sqrt (540012 * Real.sqrt (2 * k : ℝ)) / (h : ℝ) := by
        gcongr

/-! ### Stage 3: Low-Conductor Diophantine Run-Length Bound & Exponential-Modulus Covering Theorem -/

/-- **Stage 3A (Switch Phase Attenuation `cos(π / 17)`):**
If `m ≤ 17 * |y.valMinAbs|`, then `switchPhase y ≤ cos(π / 17)`. -/
theorem switchPhase_le_cos_pi_div_17 {m : ℕ} [NeZero m] (y : ZMod m)
    (hbig : (m : ℤ) ≤ 17 * |y.valMinAbs|) :
    switchPhase y ≤ Real.cos (Real.pi / 17) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hIoc := ZMod.valMinAbs_mem_Ioc y
  have h2 : 2 * |y.valMinAbs| ≤ (m : ℤ) := by
    rcases abs_cases y.valMinAbs with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [hIoc.2]
    · rw [h]; linarith [hIoc.1]
  have hXc : |(y.valMinAbs : ℝ)| = ((|y.valMinAbs| : ℤ) : ℝ) := by rw [Int.cast_abs]
  have hb1 : (m : ℝ) ≤ 17 * |(y.valMinAbs : ℝ)| := by rw [hXc]; exact_mod_cast hbig
  have hb2 : 2 * |(y.valMinAbs : ℝ)| ≤ m := by rw [hXc]; exact_mod_cast h2
  have hcos : Real.cos (Real.pi * (y.valMinAbs : ℝ) / m)
      = Real.cos (Real.pi * |(y.valMinAbs : ℝ)| / m) := by
    rw [← Real.cos_abs (Real.pi * (y.valMinAbs : ℝ) / m), abs_div, abs_mul,
      abs_of_pos Real.pi_pos, abs_of_pos hm]
  have ha1 : Real.pi / 17 ≤ Real.pi * |(y.valMinAbs : ℝ)| / m := by
    rw [div_le_div_iff₀ (by norm_num) hm]
    nlinarith [Real.pi_pos]
  have ha2 : Real.pi * |(y.valMinAbs : ℝ)| / m ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hm (by norm_num)]
    nlinarith [Real.pi_pos]
  have hc0 : 0 ≤ Real.cos (Real.pi * |(y.valMinAbs : ℝ)| / m) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by have := Real.pi_pos; have : 0 ≤ Real.pi * |(y.valMinAbs : ℝ)| / m := by positivity
          linarith) ha2
  have hsq : switchPhase y ^ 2 = Real.cos (Real.pi * (y.valMinAbs : ℝ) / m) ^ 2 := by
    have hy : (ZMod.stdAddChar y : ℂ)
        = Complex.exp (((2 * (Real.pi * (y.valMinAbs : ℝ) / m) : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [← ZMod.coe_valMinAbs y]
      rw [ZMod.stdAddChar_coe]
      congr 1; push_cast; ring
    unfold switchPhase
    rw [div_pow, Complex.sq_norm, hy, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_im, mul_zero,
      mul_one, sub_zero, add_zero, zero_add]
    rw [Real.cos_sq (Real.pi * (y.valMinAbs : ℝ) / m)]
    have h := Real.sin_sq_add_cos_sq (2 * (Real.pi * (y.valMinAbs : ℝ) / m))
    linear_combination (1 / 4 : ℝ) * h
  rw [hcos] at hsq
  have hnn : 0 ≤ switchPhase y := by unfold switchPhase; positivity
  have heq : switchPhase y = Real.cos (Real.pi * |(y.valMinAbs : ℝ)| / m) :=
    (sq_eq_sq₀ hnn hc0).mp hsq
  rw [heq]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) ha1

/-- **Stage 3B (Low-Conductor Diophantine Run-Length Bound):**
Let `g = 8 / 9` in `(ZMod m)ˣ` (`Nat.Coprime m 6`). For every nonzero `s₀ : ZMod m` and every
`L₀ ≥ 1` with `conductor m s₀ ≤ 9 ^ (L₀ - 1)`, some `j < L₀` has `m ≤ 17 * |(g^j * s₀).valMinAbs|`. -/
theorem low_conductor_run_escape {m : ℕ} [NeZero m] (hm6 : Nat.Coprime m 6)
    {s₀ : ZMod m} (hs₀ : s₀ ≠ 0) {L₀ : ℕ} (hL₀ : 1 ≤ L₀)
    (hcond : conductor m s₀ ≤ 9 ^ (L₀ - 1)) :
    ∃ j < L₀, (m : ℤ) ≤
      17 * |((((unit2 m hm6) ^ 3 * ((unit3 m hm6) ^ 2)⁻¹ : (ZMod m)ˣ) ^ j : (ZMod m)ˣ) : ZMod m) * s₀|>.valMinAbs| := by
  -- Cleanly write `g89 := (unit2 m hm6)^3 * ((unit3 m hm6)^2)⁻¹`
  set g89 : (ZMod m)ˣ := (unit2 m hm6) ^ 3 * ((unit3 m hm6) ^ 2)⁻¹
  let r : ℕ → ℤ := fun j => (((g89 ^ j : (ZMod m)ˣ) : ZMod m) * s₀).valMinAbs
  by_contra hall
  push Not at hall
  -- For every `j < L₀ - 1`, `9 * r (j + 1) = 8 * r j`!
  have hrec : ∀ j, j + 1 < L₀ → 9 * r (j + 1) = 8 * r j := by
    intro j hj
    have h1 : 17 * |r j| < (m : ℤ) := hall j (by omega)
    have h2 : 17 * |r (j + 1)| < (m : ℤ) := hall (j + 1) hj
    have hmod : ((9 * r (j + 1) - 8 * r j : ℤ) : ZMod m) = 0 := by
      push_cast
      dsimp only [r]
      rw [ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
      have hg : (9 : ZMod m) * (g89 : ZMod m) = 8 := by
        dsimp only [g89]
        have h9 : (9 : ZMod m) = (((unit3 m hm6) ^ 2 : (ZMod m)ˣ) : ZMod m) := by
          simp [unit3_val]; norm_num
        have h8 : (8 : ZMod m) = (((unit2 m hm6) ^ 3 : (ZMod m)ˣ) : ZMod m) := by
          simp [unit2_val]; norm_num
        rw [h9, h8, ← Units.val_mul]
        congr 1
        rw [mul_comm ((unit2 m hm6) ^ 3), ← mul_assoc, mul_inv_cancel, one_mul]
      have hpow : (((g89 ^ (j + 1) : (ZMod m)ˣ) : ZMod m)) = (g89 : ZMod m) * ((g89 ^ j : (ZMod m)ˣ) : ZMod m) := by
        rw [pow_succ', Units.val_mul]
      rw [hpow, ← mul_assoc, ← mul_assoc, hg]
      ring
    have hdvd : (m : ℤ) ∣ 9 * r (j + 1) - 8 * r j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
    have habs : |9 * r (j + 1) - 8 * r j| < (m : ℤ) := by
      have htri : |9 * r (j + 1) - 8 * r j| ≤ 9 * |r (j + 1)| + 8 * |r j| := by
        calc |9 * r (j + 1) - 8 * r j|
            = |9 * r (j + 1) + -(8 * r j)| := by ring_nf
          _ ≤ |9 * r (j + 1)| + |-(8 * r j)| := abs_add_le _ _
          _ = 9 * |r (j + 1)| + 8 * |r j| := by
              rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 9),
                abs_of_pos (by norm_num : (0 : ℤ) < 8)]
      linarith
    have hz : 9 * r (j + 1) - 8 * r j = 0 := by
      by_contra hnz
      have hnat : m ∣ (9 * r (j + 1) - 8 * r j).natAbs := Int.natCast_dvd.mp hdvd
      have hle_nat : m ≤ (9 * r (j + 1) - 8 * r j).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) hnat
      have hle : (m : ℤ) ≤ |9 * r (j + 1) - 8 * r j| := by
        rw [← Int.natCast_natAbs]; exact_mod_cast hle_nat
      linarith
    linarith
  -- By induction, `9 ^ (L₀ - 1) * r (L₀ - 1) = 8 ^ (L₀ - 1) * r 0`
  have hpow_eq : ∀ t, t ≤ L₀ - 1 → (9 : ℤ) ^ t * r t = (8 : ℤ) ^ t * r 0 := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep := hrec t (by omega)
      calc (9 : ℤ) ^ (t + 1) * r (t + 1)
          = 9 ^ t * (9 * r (t + 1)) := by rw [pow_succ]; ring
        _ = 9 ^ t * (8 * r t) := by rw [hstep]
        _ = 8 * (9 ^ t * r t) := by ring
        _ = 8 * (8 ^ t * r 0) := by rw [ih (by omega)]
        _ = 8 ^ (t + 1) * r 0 := by rw [pow_succ]; ring
  have hfinal := hpow_eq (L₀ - 1) le_rfl
  have hdvd9 : 9 ^ (L₀ - 1) ∣ (r 0).natAbs := by
    have hnat : 9 ^ (L₀ - 1) * (r (L₀ - 1)).natAbs = 8 ^ (L₀ - 1) * (r 0).natAbs := by
      have := congrArg Int.natAbs hfinal
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hcop : Nat.Coprime (9 ^ (L₀ - 1)) (8 ^ (L₀ - 1)) := (by decide : Nat.Coprime 9 8).pow _ _
    exact hcop.dvd_of_dvd_mul_left ⟨(r (L₀ - 1)).natAbs, hnat.symm⟩
  -- Also `d := Nat.gcd s₀.val m` divides `(r 0).natAbs`, and `Nat.Coprime (9^(L₀ - 1)) d`!
  set d := Nat.gcd s₀.val m
  have hr0_eq : (r 0 : ZMod m) = s₀ := by
    dsimp only [r]; simp [ZMod.coe_valMinAbs]
  have hd_dvd_r0 : d ∣ (r 0).natAbs := by
    have hsub : ((r 0 - (s₀.val : ℤ) : ℤ) : ZMod m) = 0 := by
      push_cast; rw [hr0_eq, ZMod.natCast_zmod_val, sub_self]
    have hm_dvd : (m : ℤ) ∣ r 0 - (s₀.val : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub
    have hd_m : (d : ℤ) ∣ (m : ℤ) := by exact_mod_cast Nat.gcd_dvd_right s₀.val m
    have hd_s : (d : ℤ) ∣ (s₀.val : ℤ) := by exact_mod_cast Nat.gcd_dvd_left s₀.val m
    have hd_r0Z : (d : ℤ) ∣ r 0 := by
      have := dvd_add (dvd_trans hd_m hm_dvd) hd_s
      simpa using this
    exact Int.natCast_dvd.mp hd_r0Z
  have hcop9d : Nat.Coprime (9 ^ (L₀ - 1)) d := by
    have hcop3m : Nat.Coprime 3 m := (hm6.coprime_dvd_right (by decide : 3 ∣ 6)).symm
    have hcop9m : Nat.Coprime 9 m := by
      rw [show (9 : ℕ) = 3 ^ 2 by decide]; exact hcop3m.pow_left 2
    exact (hcop9m.coprime_dvd_right (Nat.gcd_dvd_right _ _)).pow_left _
  have hmul_dvd : 9 ^ (L₀ - 1) * d ∣ (r 0).natAbs := hcop9d.mul_dvd_of_dvd_of_dvd hdvd9 hd_dvd_r0
  have hr0_nz : (r 0).natAbs ≠ 0 := by
    intro hz
    have h0 : r 0 = 0 := Int.natAbs_eq_zero.mp hz
    rw [h0, Int.cast_zero] at hr0_eq
    exact hs₀ hr0_eq.symm
  have hle_r0 : 9 ^ (L₀ - 1) * d ≤ (r 0).natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hr0_nz) hmul_dvd
  have hr0_lt : 17 * ((r 0).natAbs : ℤ) < (m : ℤ) := by
    have h0 : 17 * |r 0| < (m : ℤ) := hall 0 (by omega)
    simpa [Int.natCast_natAbs] using h0
  have hmq : conductor m s₀ * d = m := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne m))
  have hle_m : m ≤ 9 ^ (L₀ - 1) * d := by
    rw [← hmq]; exact Nat.mul_le_mul_right d hcond
  have : 17 * (m : ℤ) ≤ 17 * ((r 0).natAbs : ℤ) := by
    have : m ≤ (r 0).natAbs := le_trans hle_m hle_r0
    have hZ : (m : ℤ) ≤ ((r 0).natAbs : ℤ) := by exact_mod_cast this
    linarith
  have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  linarith

/-- **Stage 3C (Switch Product Decay for Low-Conductor Frequencies):**
For any nonzero `s₀ : ZMod m` with `conductor m s₀ ≤ 9 ^ (L₀ - 1)` (`L₀ ≥ 1`),
`∏_{j : Fin w} switchPhase ((8/9)^j * s₀) ≤ (cos(π / 17))^(w / L₀)`. -/
theorem low_conductor_switch_prod_le {m : ℕ} [NeZero m] (hm6 : Nat.Coprime m 6)
    {s₀ : ZMod m} (hs₀ : s₀ ≠ 0) {w L₀ : ℕ} (hL₀ : 1 ≤ L₀)
    (hcond : conductor m s₀ ≤ 9 ^ (L₀ - 1)) :
    ∏ j : Fin w,
      switchPhase ((((unit2 m hm6) ^ 3 * ((unit3 m hm6) ^ 2)⁻¹ : (ZMod m)ˣ) ^ j.1 : (ZMod m)ˣ) * s₀ : ZMod m) ≤
      (Real.cos (Real.pi / 17)) ^ (w / L₀) := by
  set g89 : (ZMod m)ˣ := (unit2 m hm6) ^ 3 * ((unit3 m hm6) ^ 2)⁻¹
  have hsp_nn : ∀ x : ZMod m, 0 ≤ switchPhase x := fun _ => by unfold switchPhase; positivity
  have hsp_le1 : ∀ x : ZMod m, switchPhase x ≤ 1 := fun x => by
    unfold switchPhase
    have h := norm_add_le (1 : ℂ) (ZMod.stdAddChar x : ℂ)
    rw [norm_one, AddChar.norm_apply] at h
    linarith
  have hblock : ∀ b : ℕ, b < w / L₀ →
      ∃ j : Fin w, b * L₀ ≤ j.1 ∧ j.1 < (b + 1) * L₀ ∧
        switchPhase (((g89 ^ j.1 : (ZMod m)ˣ) : ZMod m) * s₀) ≤ Real.cos (Real.pi / 17) := by
    intro b hb
    set sb : ZMod m := ((g89 ^ (b * L₀) : (ZMod m)ˣ) : ZMod m) * s₀
    have hsb_nz : sb ≠ 0 := by
      intro h0
      have h1 := congrArg (fun z : ZMod m => (((g89 ^ (b * L₀))⁻¹ : (ZMod m)ˣ) : ZMod m) * z) h0
      dsimp only [sb] at h1
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_zero] at h1
      exact hs₀ h1
    have hsb_cond : conductor m sb = conductor m s₀ := by
      have hd1 : conductor m sb ∣ conductor m s₀ := by
        have h1 : conductor m sb ∣ ((conductor m s₀ : ℤ)).natAbs := by
          apply conductor_dvd_of_mul_eq_zero sb
          have hq : ((conductor m s₀ : ℕ) : ZMod m) * s₀ = 0 := by
            have hmul : conductor m s₀ * Nat.gcd s₀.val m = m := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
            obtain ⟨a, ha⟩ := Nat.gcd_dvd_left s₀.val m
            have : conductor m s₀ * s₀.val = m * a := by
              conv_lhs => rw [ha]
              rw [← mul_assoc, hmul]
            have hZ : ((conductor m s₀ * s₀.val : ℕ) : ZMod m) = 0 := by
              rw [this, Nat.cast_mul, ZMod.natCast_self, zero_mul]
            push_cast at hZ
            rwa [ZMod.natCast_zmod_val] at hZ
          dsimp only [sb]
          rw [← mul_assoc, mul_comm ((conductor m s₀ : ℤ) : ZMod m), mul_assoc]
          have : ((conductor m s₀ : ℤ) : ZMod m) * s₀ = 0 := by exact_mod_cast hq
          rw [this, mul_zero]
        simpa using h1
      have hd2 : conductor m s₀ ∣ conductor m sb := by
        have h2 : conductor m s₀ ∣ ((conductor m sb : ℤ)).natAbs := by
          apply conductor_dvd_of_mul_eq_zero s₀
          have hq : ((conductor m sb : ℕ) : ZMod m) * sb = 0 := by
            have hmul : conductor m sb * Nat.gcd sb.val m = m := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
            obtain ⟨a, ha⟩ := Nat.gcd_dvd_left sb.val m
            have : conductor m sb * sb.val = m * a := by
              conv_lhs => rw [ha]
              rw [← mul_assoc, hmul]
            have hZ : ((conductor m sb * sb.val : ℕ) : ZMod m) = 0 := by
              rw [this, Nat.cast_mul, ZMod.natCast_self, zero_mul]
            push_cast at hZ
            rwa [ZMod.natCast_zmod_val] at hZ
          have hinv : s₀ = (((g89 ^ (b * L₀))⁻¹ : (ZMod m)ˣ) : ZMod m) * sb := by
            dsimp only [sb]
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          rw [hinv, ← mul_assoc, mul_comm ((conductor m sb : ℤ) : ZMod m), mul_assoc]
          have : ((conductor m sb : ℤ) : ZMod m) * sb = 0 := by exact_mod_cast hq
          rw [this, mul_zero]
        simpa using h2
      exact Nat.dvd_antisymm hd1 hd2
    obtain ⟨t, ht, hbig⟩ := low_conductor_run_escape hm6 hsb_nz hL₀ (hsb_cond.symm ▸ hcond)
    have hlt_w : b * L₀ + t < w := by
      have h1 : (b + 1) * L₀ ≤ (w / L₀) * L₀ := Nat.mul_le_mul_right L₀ hb
      have h2 : (w / L₀) * L₀ ≤ w := Nat.div_mul_le_self w L₀
      have : b * L₀ + t < (b + 1) * L₀ := by rw [add_mul, one_mul]; omega
      omega
    refine ⟨⟨b * L₀ + t, hlt_w⟩, by dsimp only; omega, by dsimp only; rw [add_mul, one_mul]; omega, ?_⟩
    have hpow : (((g89 ^ (b * L₀ + t) : (ZMod m)ˣ) : ZMod m) * s₀) =
        (((g89 ^ t : (ZMod m)ˣ) : ZMod m) * sb) := by
      dsimp only [sb]
      rw [add_comm (b * L₀) t, pow_add, Units.val_mul, mul_assoc]
    rw [hpow]
    exact switchPhase_le_cos_pi_div_17 _ hbig
  choose f hf using fun b : Fin (w / L₀) => hblock b.1 b.2
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ heq
    have h1 := hf b₁
    have h2 := hf b₂
    rw [heq] at h1
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have : (b₁.1 + 1) * L₀ ≤ b₂.1 * L₀ := Nat.mul_le_mul_right L₀ hlt
      omega
    · have : (b₂.1 + 1) * L₀ ≤ b₁.1 * L₀ := Nat.mul_le_mul_right L₀ hgt
      omega
  set S : Finset (Fin w) := Finset.univ.image f
  have hprod_le : ∏ j : Fin w, switchPhase (((g89 ^ j.1 : (ZMod m)ˣ) : ZMod m) * s₀) ≤
      ∏ j ∈ S, switchPhase (((g89 ^ j.1 : (ZMod m)ˣ) : ZMod m) * s₀) := by
    have hsplit : ∏ j : Fin w, switchPhase (((g89 ^ j.1 : (ZMod m)ˣ) : ZMod m) * s₀) =
        (∏ j ∈ S, switchPhase (((g89 ^ j.1 : (ZMod m)ˣ) : ZMod m) * s₀)) *
        (∏ j ∈ Finset.univ \ S, switchPhase (((g89 ^ j.1 : (ZMod m)ˣ) : ZMod m) * s₀)) := by
      rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    rw [hsplit]
    have hle1 : ∏ j ∈ Finset.univ \ S, switchPhase (((g89 ^ j.1 : (ZMod m)ˣ) : ZMod m) * s₀) ≤ 1 := by
      have hgen : ∀ (T : Finset (Fin w)),
          ∏ j ∈ T, switchPhase (((g89 ^ j.1 : (ZMod m)ˣ) : ZMod m) * s₀) ≤ 1 := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a T ha ih =>
          rw [Finset.prod_insert ha]
          have h1 := hsp_le1 (((g89 ^ a.1 : (ZMod m)ˣ) : ZMod m) * s₀)
          have h2 := hsp_nn (((g89 ^ a.1 : (ZMod m)ˣ) : ZMod m) * s₀)
          have h3 : 0 ≤ ∏ j ∈ T, switchPhase (((g89 ^ j.1 : (ZMod m)ˣ) : ZMod m) * s₀) :=
            Finset.prod_nonneg (fun j _ => hsp_nn _)
          nlinarith
      exact hgen _
    have hnn1 : 0 ≤ ∏ j ∈ S, switchPhase (((g89 ^ j.1 : (ZMod m)ˣ) : ZMod m) * s₀) :=
      Finset.prod_nonneg (fun j _ => hsp_nn _)
    nlinarith
  calc ∏ j : Fin w, switchPhase (((g89 ^ j.1 : (ZMod m)ˣ) : ZMod m) * s₀)
      ≤ ∏ j ∈ S, switchPhase (((g89 ^ j.1 : (ZMod m)ˣ) : ZMod m) * s₀) := hprod_le
    _ = ∏ b : Fin (w / L₀), switchPhase (((g89 ^ (f b).1 : (ZMod m)ˣ) : ZMod m) * s₀) :=
        Finset.prod_image (fun x _ y _ h => hf_inj h)
    _ ≤ ∏ _b : Fin (w / L₀), Real.cos (Real.pi / 17) := by
        have hgen : ∀ (T : Finset (Fin (w / L₀))),
            ∏ b ∈ T, switchPhase (((g89 ^ (f b).1 : (ZMod m)ˣ) : ZMod m) * s₀) ≤
            ∏ _b ∈ T, Real.cos (Real.pi / 17) := by
          intro T
          induction T using Finset.induction_on with
          | empty => simp
          | @insert a T ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            have h1 := (hf a).2.2
            have h2 := hsp_nn (((g89 ^ (f a).1 : (ZMod m)ˣ) : ZMod m) * s₀)
            have h3 : 0 ≤ ∏ b ∈ T, switchPhase (((g89 ^ (f b).1 : (ZMod m)ˣ) : ZMod m) * s₀) :=
              Finset.prod_nonneg (fun b _ => hsp_nn _)
            have h4 : 0 ≤ Real.cos (Real.pi / 17) :=
              Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
            exact mul_le_mul h1 ih h3 h4
        exact hgen Finset.univ
    _ = (Real.cos (Real.pi / 17)) ^ (w / L₀) := by simp

/-! ### Stage 3D: Full Exponential-Modulus Covering Theorem (Strict Raney + Dispersed) -/

/-- Helper: `log₂(2^S / 3^K)` and `S / K > log₂ 3` for `S = ceilS K`. -/
private lemma ceilS_div_gt_logb2_3 {K : ℕ} (hK : 1 ≤ K) :
    Real.logb 2 3 < (ceilS K : ℝ) / (K : ℝ) ∧
    (ceilS K : ℝ) < (K : ℝ) * Real.logb 2 3 + 1 := by
  have hspec := ceilS_spec hK
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1R : (3 : ℝ) ^ K < (2 : ℝ) ^ ceilS K := by exact_mod_cast hspec.1
  have h2R : (2 : ℝ) ^ ceilS K < 2 * (3 : ℝ) ^ K := by exact_mod_cast hspec.2
  have h1log : (K : ℝ) * Real.log 3 < (ceilS K : ℝ) * Real.log 2 := by
    have := Real.log_lt_log (by positivity) h1R
    rwa [Real.log_pow, Real.log_pow] at this
  have h2log : (ceilS K : ℝ) * Real.log 2 < Real.log 2 + (K : ℝ) * Real.log 3 := by
    have := Real.log_lt_log (by positivity) h2R
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
    exact this
  constructor
  · rw [Real.logb, div_lt_div_iff₀ hlog2_pos hKpos]; linarith
  · rw [Real.logb]
    have : (ceilS K : ℝ) * Real.log 2 < ((K : ℝ) * (Real.log 3 / Real.log 2) + 1) * Real.log 2 := by
      have heq : ((K : ℝ) * (Real.log 3 / Real.log 2) + 1) * Real.log 2 =
          (K : ℝ) * Real.log 3 + Real.log 2 := by field_simp [hlog2_pos.ne']
      linarith
    exact lt_of_mul_lt_mul_right this hlog2_pos.le

/-- Helper: padding any coprime-to-6 modulus `m ≤ 2^n` by powers of `5` to land in `(2^n / 8, 2^n]`. -/
private lemma exists_coprime6_pad_mod {m n : ℕ} (hm1 : 1 ≤ m) (hm6 : Nat.Coprime m 6)
    (hle : m ≤ 2 ^ n) :
    ∃ m' : ℕ, m ∣ m' ∧ Nat.Coprime m' 6 ∧ m' ≤ 2 ^ n ∧ 2 ^ n < 8 * m' := by
  -- Multiply `m` by `5^t` for maximal `t` such that `m * 5^t ≤ 2^n`!
  have hfin : ∃ t : ℕ, m * 5 ^ t ≤ 2 ^ n ∧ 2 ^ n < m * 5 ^ (t + 1) := by
    have hgrow : ∃ N : ℕ, 2 ^ n < m * 5 ^ N := by
      refine ⟨n + 1, ?_⟩
      have h1 : 2 ^ n < 5 ^ (n + 1) := by
        calc 2 ^ n ≤ 5 ^ n := Nat.pow_le_pow_left (by decide) n
          _ < 5 ^ (n + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)
      calc 2 ^ n < 5 ^ (n + 1) := h1
        _ ≤ m * 5 ^ (n + 1) := Nat.le_mul_of_pos_left _ hm1
    let P : ℕ → Prop := fun N => 2 ^ n < m * 5 ^ N
    have hN := Nat.find_spec hgrow
    set N := Nat.find hgrow
    have hNpos : 1 ≤ N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      rw [hN0, pow_zero, mul_one] at hN
      omega
    have hprev : ¬ P (N - 1) := Nat.find_min hgrow (by omega)
    dsimp only [P] at hprev hN
    refine ⟨N - 1, Nat.le_of_not_lt hprev, ?_⟩
    rwa [show N - 1 + 1 = N by omega]
  obtain ⟨t, ht1, ht2⟩ := hfin
  refine ⟨m * 5 ^ t, dvd_mul_right m _, ?_, ht1, ?_⟩
  · exact hm6.mul_left ((by decide : Nat.Coprime 5 6).pow_left t)
  · have h58 : m * 5 ^ (t + 1) ≤ 8 * (m * 5 ^ t) := by
      rw [pow_succ]; linarith [show 0 ≤ m * 5 ^ t by positivity]
    omega

/-- Helper: `a ∈ goodBlockSet k B` satisfies the Raney partial-sum slope bound
`P_j - j * log₂ 3 ≤ k * (2 - log₂ 3) + log₂(3 * 5625)` for EVERY `j ≤ k`! -/
private lemma goodBlock_partial_sum_bound {k B : ℕ} (hk : 1 ≤ k) {S : Finset ℕ}
    (hS : S ∈ goodBlockSet k B) (j : ℕ) (hj : j ≤ k) :
    (((compOfSubset k S).take j).sum : ℝ) ≤
      (j : ℝ) * Real.logb 2 3 + (k : ℝ) * (2 - Real.logb 2 3) + 15 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [goodBlockSet, Finset.mem_filter] at hS
  have hspec := compOfSubset_spec hk hS.1
  by_cases hjk : j < k
  · -- Single term `3^(k - 1 - j) * 2^(P_j) ≤ cycQ 3 a ≤ 5625 * 2^(2k)`!
    have hterm_le : (3 : ℝ) ^ (k - 1 - j) * (2 : ℝ) ^ ((compOfSubset k S).take j).sum ≤
        (cycQ 3 (compOfSubset k S) : ℝ) := by
      rw [cycQ_eq_sum 3 (compOfSubset k S), hspec.1]
      push_cast
      exact Finset.single_le_sum (f := fun i => (3 : ℝ) ^ (k - 1 - i) * (2 : ℝ) ^ ((compOfSubset k S).take i).sum)
        (fun _ _ => by positivity) (Finset.mem_range.mpr hjk)
    have hle : (3 : ℝ) ^ (k - 1 - j) * (2 : ℝ) ^ ((compOfSubset k S).take j).sum ≤
        5625 * (2 : ℝ) ^ (2 * k) := hterm_le.trans hS.2.1
    -- Multiply by `3`: `3^(k - j) * 2^(P_j) ≤ 3 * 5625 * 2^(2k) < 2^15 * 2^(2k)` (since `16875 < 32768`)!
    have hle3 : (3 : ℝ) ^ (k - j) * (2 : ℝ) ^ ((compOfSubset k S).take j).sum ≤
        (2 : ℝ) ^ 15 * (2 : ℝ) ^ (2 * k) := by
      have h3pow : (3 : ℝ) ^ (k - j) = 3 * (3 : ℝ) ^ (k - 1 - j) := by
        rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ]; ring
      rw [h3pow]
      have hconst : (3 : ℝ) * 5625 ≤ (2 : ℝ) ^ 15 := by norm_num
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * k)]
    have hlog := Real.log_le_log (by positivity) hle3
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    have hsub : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub hjk.le
    rw [hsub] at hlog
    have h15 : ((15 : ℕ) : ℝ) = 15 := by norm_num
    have h2k : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
    rw [h15, h2k] at hlog
    rw [Real.logb]
    have hdiv := (le_div_iff₀ hlog2).mpr (by linarith :
      (((compOfSubset k S).take j).sum : ℝ) * Real.log 2 ≤
        ((j : ℝ) * Real.log 3 + (k : ℝ) * (2 * Real.log 2 - Real.log 3) + 15 * Real.log 2))
    have heq : ((j : ℝ) * Real.log 3 + (k : ℝ) * (2 * Real.log 2 - Real.log 3) + 15 * Real.log 2) / Real.log 2 =
        (j : ℝ) * (Real.log 3 / Real.log 2) + (k : ℝ) * (2 - Real.log 3 / Real.log 2) + 15 := by
      field_simp [hlog2.ne']
    linarith
  · have hjeq : j = k := by omega
    rw [hjeq, hspec.2.2.2 k le_rfl, (compOfSubset_pts_sorted hk hS.1).2.2.1]
    push_cast; linarith

/-- Helper: asymptotic limit `n^{3/4} / ⌊n^{9/10}/4⌋ → 0` and `√n * cos(π/17)^{⌊⌈n^{19/20}⌉ / (⌈n^{9/10}⌉+2)⌋} → 0`. -/
private lemma stage23_fourier_tails_small :
    ∃ K_th : ℕ, ∀ k : ℕ, K_th ≤ k →
      let n : ℕ := 2 * k
      let h : ℕ := Nat.floor (((n : ℝ) ^ (9 / 10 : ℝ)) / 4)
      let L₀ : ℕ := Nat.ceil ((n : ℝ) ^ (9 / 10 : ℝ)) + 2
      let w : ℕ := Nat.ceil ((n : ℝ) ^ (19 / 20 : ℝ))
      1 ≤ h ∧ 1 ≤ L₀ ∧ 6 ^ h ≤ 9 ^ (L₀ - 1) ∧
      (540012 * Real.sqrt (n : ℝ)) * Real.sqrt (540012 * Real.sqrt (n : ℝ)) / (h : ℝ) < (1 / 2 : ℝ) ∧
      (540012 * Real.sqrt (n : ℝ)) * (Real.cos (Real.pi / 17)) ^ (w / L₀) < (1 / 2 : ℝ) := by
  -- Use `Tendsto` for `x ↦ x^{-3/20}` and `x ↦ √x * c^{x^{1/20}/2}`!
  have hcos_lt : Real.cos (Real.pi / 17) < 1 := by
    have h1 : 0 < Real.pi / 17 := by positivity
    have h2 : Real.pi / 17 ≤ Real.pi := by linarith [Real.pi_pos]
    calc Real.cos (Real.pi / 17) < Real.cos 0 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h2 h1
      _ = 1 := Real.cos_zero
  have hcos_pos : 0 < Real.cos (Real.pi / 17) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hlogc_neg : Real.log (Real.cos (Real.pi / 17)) < 0 := Real.log_neg hcos_pos hcos_lt
  -- Eventual bound 1: `(2k)^(9/10) / 4 ≥ 2` and `(540012 √(2k))^(3/2) / ⌊(2k)^(9/10)/4⌋ < 1/2`
  have hlim1 : Tendsto (fun k : ℕ => ((2 * k : ℝ)) ^ (-(3 / 20 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 20)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hlim_n9 : Tendsto (fun k : ℕ => ((2 * k : ℝ)) ^ (9 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hlim_n1 : Tendsto (fun k : ℕ => ((2 * k : ℝ)) ^ (1 / 20 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  -- Eventual bound 2: `√(2k) * cos(π/17)^(w / L₀) → 0`: use `t^10 * exp(-c * t) → 0` for `t = (2k)^(1/20)`!
  set c0 : ℝ := -Real.log (Real.cos (Real.pi / 17)) / 4 with hc0_def
  have hc0_pos : 0 < c0 := by dsimp only [c0]; linarith
  have hlim_exp : Tendsto (fun k : ℕ =>
      (540012 : ℝ) * (((2 * k : ℝ)) ^ (1 / 20 : ℝ)) ^ 10 *
      Real.exp (-c0 * ((2 * k : ℝ)) ^ (1 / 20 : ℝ))) atTop (nhds 0) := by
    have hbase : Tendsto (fun y : ℝ => y ^ 10 * Real.exp (-y)) atTop (nhds 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 10
    have hscaled : Tendsto (fun t : ℝ => (540012 / c0 ^ 10) * ((c0 * t) ^ 10 * Real.exp (-(c0 * t))))
        atTop (nhds 0) := by
      simpa using (hbase.comp (tendsto_id.const_mul_atTop hc0_pos)).const_mul (540012 / c0 ^ 10)
    have hcomp := hscaled.comp hlim_n1
    refine hcomp.congr fun k => ?_
    dsimp only [Function.comp_apply]
    rw [mul_pow]
    field_simp [hc0_pos.ne']
  have hlim1_scaled : Tendsto (fun k : ℕ => (540012 : ℝ) * Real.sqrt 540012 * 8 * ((2 * k : ℝ)) ^ (-(3 / 20 : ℝ)))
      atTop (nhds 0) := by
    simpa using hlim1.const_mul (540012 * Real.sqrt 540012 * 8)
  have hev1 : ∀ᶠ k : ℕ in atTop,
      ((2 * k : ℝ)) ^ (9 / 10 : ℝ) ≥ 16 ∧
      ((2 * k : ℝ)) ^ (1 / 20 : ℝ) ≥ 8 ∧
      (540012 : ℝ) * Real.sqrt 540012 * 8 * ((2 * k : ℝ)) ^ (-(3 / 20 : ℝ)) < 1 / 2 ∧
      (540012 : ℝ) * (((2 * k : ℝ)) ^ (1 / 20 : ℝ)) ^ 10 *
        Real.exp (-c0 * ((2 * k : ℝ)) ^ (1 / 20 : ℝ)) < 1 / 2 := by
    refine ((hlim_n9.eventually_ge_atTop 16).and
      ((hlim_n1.eventually_ge_atTop 8).and
      ((hlim1_scaled.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (hlim_exp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))))).mono ?_
    intro k ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  rw [Filter.eventually_atTop] at hev1
  obtain ⟨K_th, hK_th⟩ := hev1
  refine ⟨max K_th 1, fun k hk => ?_⟩
  obtain ⟨hn9, hn1, hbd1, hbd2⟩ := hK_th k (le_trans (le_max_left _ _) hk)
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  set n : ℕ := 2 * k
  have hnR : (n : ℝ) = 2 * (k : ℝ) := by push_cast [n]; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set h : ℕ := Nat.floor (((n : ℝ) ^ (9 / 10 : ℝ)) / 4)
  set L₀ : ℕ := Nat.ceil ((n : ℝ) ^ (9 / 10 : ℝ)) + 2
  set w : ℕ := Nat.ceil ((n : ℝ) ^ (19 / 20 : ℝ))
  have hh_ge : (n : ℝ) ^ (9 / 10 : ℝ) / 8 ≤ (h : ℝ) := by
    have hfl : (n : ℝ) ^ (9 / 10 : ℝ) / 4 - 1 < (h : ℝ) := Nat.sub_one_lt_floor _
    rw [hnR] at hfl ⊢; linarith
  have hh_ge1 : 1 ≤ h := by
    have : (1 : ℝ) ≤ (h : ℝ) := by rw [hnR] at hh_ge; linarith
    exact_mod_cast this
  have hL0_ge1 : 1 ≤ L₀ := by omega
  have h69 : 6 ^ h ≤ 9 ^ (L₀ - 1) := by
    have hh_le_L0 : h ≤ L₀ - 1 := by
      have h1 : (h : ℝ) ≤ (n : ℝ) ^ (9 / 10 : ℝ) / 4 := Nat.floor_le (by positivity)
      have h2 : (n : ℝ) ^ (9 / 10 : ℝ) ≤ (Nat.ceil ((n : ℝ) ^ (9 / 10 : ℝ)) : ℝ) := Nat.le_ceil _
      have h3 : (h : ℝ) ≤ (L₀ - 1 : ℕ) := by
        have : (L₀ - 1 : ℕ) = Nat.ceil ((n : ℝ) ^ (9 / 10 : ℝ)) + 1 := by dsimp only [L₀]; omega
        rw [this]; push_cast; linarith
      exact_mod_cast h3
    calc 6 ^ h ≤ 9 ^ h := Nat.pow_le_pow_left (by decide) h
      _ ≤ 9 ^ (L₀ - 1) := Nat.pow_le_pow_right (by decide) hh_le_L0
  -- Bound 1: `(540012 * √n) * √(540012 * √n) / h < 1 / 2`
  have hterm1 : (540012 * Real.sqrt (n : ℝ)) * Real.sqrt (540012 * Real.sqrt (n : ℝ)) / (h : ℝ) < 1 / 2 := by
    have hsqrt_eq : Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) = (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
      congr 1; norm_num
    have hnum : (540012 * Real.sqrt (n : ℝ)) * Real.sqrt (540012 * Real.sqrt (n : ℝ)) =
        540012 * Real.sqrt 540012 * (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), ← hsqrt_eq]; ring
    rw [hnum]
    have hpow_div : (n : ℝ) ^ (3 / 4 : ℝ) / ((n : ℝ) ^ (9 / 10 : ℝ) / 8) =
        8 * (n : ℝ) ^ (-(3 / 20 : ℝ)) := by
      rw [div_div_eq_mul_div, mul_comm _ (8 : ℝ), mul_div_assoc, ← Real.rpow_sub hn_pos]
      congr 2; norm_num
    calc 540012 * Real.sqrt 540012 * (n : ℝ) ^ (3 / 4 : ℝ) / (h : ℝ)
        ≤ 540012 * Real.sqrt 540012 * (n : ℝ) ^ (3 / 4 : ℝ) / ((n : ℝ) ^ (9 / 10 : ℝ) / 8) := by
          gcongr
      _ = 540012 * Real.sqrt 540012 * 8 * (n : ℝ) ^ (-(3 / 20 : ℝ)) := by
          rw [mul_div_assoc, hpow_div]; ring
      _ < 1 / 2 := by rw [hnR]; exact hbd1
  -- Bound 2: `540012 * √n * cos(π/17)^(w / L₀) < 1 / 2`
  have hterm2 : 540012 * Real.sqrt (n : ℝ) * (Real.cos (Real.pi / 17)) ^ (w / L₀) < 1 / 2 := by
    -- Show `(w / L₀ : ℝ) ≥ (n^(1/20)) / 4`!
    have hL0_le : (L₀ : ℝ) ≤ 2 * (n : ℝ) ^ (9 / 10 : ℝ) := by
      have hceil : (Nat.ceil ((n : ℝ) ^ (9 / 10 : ℝ)) : ℝ) < (n : ℝ) ^ (9 / 10 : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      dsimp only [L₀]; push_cast; rw [hnR] at hceil ⊢; linarith
    have hw_ge : (n : ℝ) ^ (19 / 20 : ℝ) ≤ (w : ℝ) := Nat.le_ceil _
    have hdiv_ge : (n : ℝ) ^ (1 / 20 : ℝ) / 4 ≤ ((w / L₀ : ℕ) : ℝ) := by
      have hL0_pos : (0 : ℝ) < (L₀ : ℝ) := Nat.cast_pos.mpr hL0_ge1
      have h1 : (w : ℝ) / (L₀ : ℝ) - 1 < ((w / L₀ : ℕ) : ℝ) := by
        have hdm := Nat.div_add_mod w L₀
        have hmod : w % L₀ < L₀ := Nat.mod_lt w hL0_ge1
        have hR1 : (L₀ : ℝ) * ((w / L₀ : ℕ) : ℝ) + ((w % L₀ : ℕ) : ℝ) = (w : ℝ) := by
          exact_mod_cast hdm
        have hR2 : ((w % L₀ : ℕ) : ℝ) < (L₀ : ℝ) := by exact_mod_cast hmod
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hL0_pos]
        nlinarith
      have h2 : (n : ℝ) ^ (1 / 20 : ℝ) / 2 ≤ (w : ℝ) / (L₀ : ℝ) := by
        have hprod : (n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) = (n : ℝ) ^ (19 / 20 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; congr 1; norm_num
        rw [div_le_div_iff₀ (by norm_num) hL0_pos]
        nlinarith
      rw [hnR] at h2 ⊢; linarith
    have hcos_pow : (Real.cos (Real.pi / 17)) ^ (w / L₀) ≤ Real.exp (-c0 * (n : ℝ) ^ (1 / 20 : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hcos_pos]
      apply Real.exp_le_exp.mpr
      dsimp only [c0]
      nlinarith
    have hsqrt_pow : Real.sqrt (n : ℝ) = ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 10 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      congr 1; norm_num
    calc 540012 * Real.sqrt (n : ℝ) * (Real.cos (Real.pi / 17)) ^ (w / L₀)
        ≤ 540012 * (((n : ℝ) ^ (1 / 20 : ℝ)) ^ 10) * Real.exp (-c0 * (n : ℝ) ^ (1 / 20 : ℝ)) := by
          rw [hsqrt_pow]; gcongr
      _ < 1 / 2 := by rw [hnR]; exact hbd2
  exact ⟨hh_ge1, hL0_ge1, h69, hterm1, hterm2⟩

/-- Assembled covering word `ones₁ ++ a₁ ++ ones₂ ++ a₂ ++ ones₃ ++ switches ++ spacer ++ a₃ ++ absorber ++ pad23 ++ marker`. -/
private def assembledWord (k w h L₁ L₂ L₃ : ℕ) (pad23 marker : List ℕ)
    (i u : Fin h) (S₁ S₂ S₃ : Finset ℕ) (e : Fin w → Bool) : List ℕ :=
  List.replicate L₁ 1 ++ compOfSubset k S₁ ++
  List.replicate L₂ 1 ++ compOfSubset k S₂ ++
  List.replicate L₃ 1 ++ switchBlock w e ++ fillWord (h + i.1) (3 * h + u.1) ++
  compOfSubset k S₃ ++ fillWord (2 * h - i.1) (5 * h - u.1) ++ pad23 ++ marker

/-- Corridor & strict Raney verification for `assembledWord` with opaque integer parameters. -/
private lemma assembledWord_corridor_raney
    {K S_tot k B w h L₁ L₂ L₃ L_pad L_M : ℕ} {pad23 marker : List ℕ}
    (hk1 : 1 ≤ k) (hh1 : 1 ≤ h)
    (hpad_len : pad23.length = L_pad)
    (hpad_mem : ∀ x ∈ pad23, 2 ≤ x ∧ x ≤ 3)
    (hM_len : marker.length = L_M)
    (hM_mem : ∀ x ∈ marker, B + 1 ≤ x ∧ x ≤ B + 2)
    (hB1 : 1 ≤ B)
    (hlen_eq : L₁ + k + L₂ + k + L₃ + 2 * w + 3 * h + k + L_pad + L_M = K)
    (hsum_eq : L₁ + 2 * k + L₂ + 2 * k + L₃ + 3 * w + 8 * h + 2 * k + pad23.sum + marker.sum = S_tot)
    (hS_eq : S_tot = ceilS K)
    (hS_lt_2K : S_tot < 2 * K)
    (hS_gt : (K : ℝ) * Real.logb 2 3 < (S_tot : ℝ))
    (hL1_le_L2 : L₁ ≤ L₂) (hL1_le_L3 : L₁ ≤ L₃)
    (hmargin : (k : ℝ) * (2 - Real.logb 2 3) + 15 + 10 * (w : ℝ) + 10 * (h : ℝ) <
      (L₁ : ℝ) * (Real.logb 2 3 - 1))
    (hlog3_gt : (1 : ℝ) < Real.logb 2 3) (hlog3_lt : Real.logb 2 3 < 2)
    (i u : Fin h) {S₁ S₂ S₃ : Finset ℕ} (e : Fin w → Bool)
    (hS₁ : S₁ ∈ goodBlockSet k B) (hS₂ : S₂ ∈ goodBlockSet k B) (hS₃ : S₃ ∈ goodBlockSet k B) :
    IsCorridorWord K (assembledWord k w h L₁ L₂ L₃ pad23 marker i u S₁ S₂ S₃ e) ∧
    IsStrictRaney (assembledWord k w h L₁ L₂ L₃ pad23 marker i u S₁ S₂ S₃ e) := by
  have hsp1 := compOfSubset_spec hk1 (Finset.mem_filter.mp hS₁).1
  have hsp2 := compOfSubset_spec hk1 (Finset.mem_filter.mp hS₂).1
  have hsp3 := compOfSubset_spec hk1 (Finset.mem_filter.mp hS₃).1
  have hspac_len : (fillWord (h + i.1) (3 * h + u.1)).length = h + i.1 := fillWord_length (by omega)
  have hspac_sum : (fillWord (h + i.1) (3 * h + u.1)).sum = 3 * h + u.1 := fillWord_sum (by omega)
  have habs_len : (fillWord (2 * h - i.1) (5 * h - u.1)).length = 2 * h - i.1 := fillWord_length (by omega)
  have habs_sum : (fillWord (2 * h - i.1) (5 * h - u.1)).sum = 5 * h - u.1 := fillWord_sum (by omega)
  have hspac_mem : ∀ x ∈ fillWord (h + i.1) (3 * h + u.1), 1 ≤ x ∧ x ≤ 4 := by
    intro x hx
    have hb := fillWord_mem_bounds hx
    have h1 : 1 ≤ (3 * h + u.1) / (h + i.1) := Nat.div_pos (by omega) (by omega)
    have h2 : (3 * h + u.1) / (h + i.1) ≤ 3 :=
      Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))
    omega
  have habs_mem : ∀ x ∈ fillWord (2 * h - i.1) (5 * h - u.1), 2 ≤ x ∧ x ≤ 5 := by
    intro x hx
    have hb := fillWord_mem_bounds hx
    have h1 : 2 ≤ (5 * h - u.1) / (2 * h - i.1) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h2 : (5 * h - u.1) / (2 * h - i.1) ≤ 4 :=
      Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))
    omega
  set W := assembledWord k w h L₁ L₂ L₃ pad23 marker i u S₁ S₂ S₃ e with hW_def
  have hW_len : W.length = K := by
    rw [hW_def]; unfold assembledWord
    simp only [List.length_append, List.length_replicate, hsp1.1, hsp2.1, hsp3.1,
      switchBlock_length, hspac_len, habs_len, hpad_len, hM_len]
    omega
  have hW_sum : W.sum = S_tot := by
    rw [hW_def]; unfold assembledWord
    simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one,
      hsp1.2.1, hsp2.2.1, hsp3.2.1, switchBlock_sum, hspac_sum, habs_sum]
    omega
  have hW_pos : ∀ x ∈ W, 1 ≤ x := by
    intro x hx
    rw [hW_def] at hx; unfold assembledWord at hx
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with (((((((((⟨_, rfl⟩ | hx1) | ⟨_, rfl⟩) | hx2) | ⟨_, rfl⟩) | hx3) | hx4) | hx5) | hx6) | hx7) | hx8
    · exact le_rfl
    · exact hsp1.2.2.1 x hx1
    · exact le_rfl
    · exact hsp2.2.2.1 x hx2
    · exact le_rfl
    · exact (switchBlock_mem_le_two w e hx3).1
    · exact (hspac_mem x hx4).1
    · exact hsp3.2.2.1 x hx5
    · exact le_trans (by decide : 1 ≤ 2) (habs_mem x hx6).1
    · exact le_trans (by decide : 1 ≤ 2) (hpad_mem x hx7).1
    · have hm1 := (hM_mem x hx8).1; omega
  refine ⟨⟨hW_len, hW_pos, by rw [hW_sum, hS_eq]⟩, ?_⟩
  set pref := List.replicate L₁ 1 ++ compOfSubset k S₁ ++ List.replicate L₂ 1 ++
    compOfSubset k S₂ ++ List.replicate L₃ 1 ++ switchBlock w e ++
    fillWord (h + i.1) (3 * h + u.1) ++ compOfSubset k S₃
  set suf := fillWord (2 * h - i.1) (5 * h - u.1) ++ pad23 ++ marker
  have hW_split : W = pref ++ suf := by
    rw [hW_def]; unfold assembledWord; dsimp only [pref, suf]; simp only [List.append_assoc]
  have hsuf_ge2 : ∀ x ∈ suf, 2 ≤ x := by
    intro x hx
    dsimp only [suf] at hx; simp only [List.mem_append] at hx
    rcases hx with (hx1 | hx2) | hx3
    · exact (habs_mem x hx1).1
    · exact (hpad_mem x hx2).1
    · have hm1 := (hM_mem x hx3).1; omega
  intro j hj0 hjl
  rw [hW_len] at hjl ⊢
  rw [hW_sum]
  by_cases hjsuf : pref.length ≤ j
  · have hdrop_sub : ∀ x ∈ W.drop j, 2 ≤ x := by
      intro x hx
      rw [hW_split, List.drop_append, List.drop_of_length_le hjsuf, List.nil_append] at hx
      exact hsuf_ge2 x (List.mem_of_mem_drop hx)
    have hdrop_sum : 2 * (K - j) ≤ (W.drop j).sum := by
      have hlen_d : (W.drop j).length = K - j := by rw [List.length_drop, hW_len]
      have hgen : ∀ l : List ℕ, (∀ x ∈ l, 2 ≤ x) → 2 * l.length ≤ l.sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons x t ih =>
          simp only [List.length_cons, List.sum_cons]
          have := hl x (by simp)
          have := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
          omega
      rw [← hlen_d]; exact hgen _ hdrop_sub
    have hsum_split : (W.take j).sum + (W.drop j).sum = S_tot := by
      rw [← List.sum_append, List.take_append_drop, hW_sum]
    have h1 : (W.take j).sum + 2 * (K - j) ≤ S_tot := by omega
    have h2 : K * ((W.take j).sum + 2 * (K - j)) ≤ K * S_tot := Nat.mul_le_mul_left K h1
    have h3 : (K - j) * S_tot < (K - j) * (2 * K) := Nat.mul_lt_mul_of_pos_left hS_lt_2K (by omega)
    have h4 : j * S_tot + (K - j) * S_tot = K * S_tot := by
      rw [← add_mul, Nat.add_sub_cancel' hjl.le]
    have h5 : K * (2 * (K - j)) = (K - j) * (2 * K) := by ring
    rw [mul_add, h5] at h2
    omega
  · have htake_pref : W.take j = pref.take j := by
      rw [hW_split, List.take_append_of_le_length (by omega)]
    suffices hreal : ((pref.take j).sum : ℝ) < (j : ℝ) * Real.logb 2 3 by
      rw [htake_pref]
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj0
      have h2 : (K : ℝ) * ((pref.take j).sum : ℝ) < (j : ℝ) * (S_tot : ℝ) := by nlinarith
      exact_mod_cast h2
    have htake_sum : ∀ (u v : List ℕ) (t : ℕ),
        ((u ++ v).take t).sum =
          if t ≤ u.length then (u.take t).sum else u.sum + (v.take (t - u.length)).sum := by
      intro u v t
      by_cases htu : t ≤ u.length
      · simp [htu, List.take_append_of_le_length]
      · simp [htu, List.take_append, List.sum_append,
          List.take_of_length_le (show u.length ≤ t by omega)]
    have hone_drop : ∀ (L t : ℕ), t ≤ L → ((List.replicate L 1).take t).sum = t := by
      intro L t ht; rw [List.take_replicate, min_eq_left ht, List.sum_replicate, smul_eq_mul, mul_one]
    have hblock_strict : ∀ (L : ℕ) {S : Finset ℕ}, L₁ ≤ L → S ∈ goodBlockSet k B →
        ∀ t, 0 < t → t ≤ L + k →
          (((List.replicate L 1 ++ compOfSubset k S).take t).sum : ℝ) < (t : ℝ) * Real.logb 2 3 := by
      intro L S hLL hS t ht0 htle
      rw [htake_sum, List.length_replicate]
      split_ifs with htL
      · rw [hone_drop L t htL]
        have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht0
        nlinarith
      · simp only [List.sum_replicate, smul_eq_mul, mul_one]
        rw [Nat.cast_add]
        have hbd := goodBlock_partial_sum_bound hk1 hS (t - L) (by omega)
        have hsub : ((t - L : ℕ) : ℝ) = (t : ℝ) - (L : ℝ) := Nat.cast_sub (by omega)
        rw [hsub] at hbd
        have hLR : (L₁ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLL
        have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg _
        have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg _
        have hL_drop : (L₁ : ℝ) * (Real.logb 2 3 - 1) ≤ (L : ℝ) * (Real.logb 2 3 - 1) :=
          mul_le_mul_of_nonneg_right hLR (by linarith)
        linarith
    set P1 := List.replicate L₁ 1 ++ compOfSubset k S₁
    set P2 := List.replicate L₂ 1 ++ compOfSubset k S₂
    set P3 := List.replicate L₃ 1 ++ switchBlock w e ++
      fillWord (h + i.1) (3 * h + u.1) ++ compOfSubset k S₃
    have hpref_eq : pref = P1 ++ (P2 ++ P3) := by
      dsimp only [pref, P1, P2, P3]; simp only [List.append_assoc]
    have hP1_len : P1.length = L₁ + k := by
      dsimp only [P1]; rw [List.length_append, List.length_replicate, hsp1.1]
    have hP2_len : P2.length = L₂ + k := by
      dsimp only [P2]; rw [List.length_append, List.length_replicate, hsp2.1]
    have hseg1_end : (P1.sum : ℝ) ≤ (P1.length : ℝ) * Real.logb 2 3 := by
      have := hblock_strict L₁ le_rfl hS₁ (L₁ + k) (by omega) le_rfl
      have htake_all : P1.take (L₁ + k) = P1 := List.take_of_length_le hP1_len.le
      rw [hP1_len]; simpa [P1, htake_all] using this.le
    have hseg2_end : (P2.sum : ℝ) ≤ (P2.length : ℝ) * Real.logb 2 3 := by
      have := hblock_strict L₂ hL1_le_L2 hS₂ (L₂ + k) (by omega) le_rfl
      have htake_all : P2.take (L₂ + k) = P2 := List.take_of_length_le hP2_len.le
      rw [hP2_len]; simpa [P2, htake_all] using this.le
    have hP3_strict : ∀ t, 0 < t → t ≤ P3.length →
        ((P3.take t).sum : ℝ) < (t : ℝ) * Real.logb 2 3 := by
      intro t ht0 htle
      have hP3_eq : P3 = List.replicate L₃ 1 ++
          (switchBlock w e ++ fillWord (h + i.1) (3 * h + u.1) ++ compOfSubset k S₃) := by
        dsimp only [P3]; simp only [List.append_assoc]
      rw [hP3_eq, htake_sum, List.length_replicate]
      split_ifs with htL
      · rw [hone_drop L₃ t htL]
        have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht0
        nlinarith
      · simp only [List.sum_replicate, smul_eq_mul, mul_one]
        set t' := t - L₃
        set tail := (switchBlock w e ++ fillWord (h + i.1) (3 * h + u.1)) ++ compOfSubset k S₃
        have htail_bd : ((tail.take t').sum : ℝ) ≤
            (t' : ℝ) * Real.logb 2 3 + (k : ℝ) * (2 - Real.logb 2 3) + 15 + 3 * (w : ℝ) + 4 * (h : ℝ) := by
          dsimp only [tail]
          rw [htake_sum]
          have hsw_sp_len : (switchBlock w e ++ fillWord (h + i.1) (3 * h + u.1)).length = 2 * w + (h + i.1) := by
            rw [List.length_append, switchBlock_length, hspac_len]
          have hsw_sp_sum : (switchBlock w e ++ fillWord (h + i.1) (3 * h + u.1)).sum = 3 * w + (3 * h + u.1) := by
            rw [List.sum_append, switchBlock_sum, hspac_sum]
          split_ifs with h1
          · have hle_s : ((switchBlock w e ++ fillWord (h + i.1) (3 * h + u.1)).take t').sum ≤
                (switchBlock w e ++ fillWord (h + i.1) (3 * h + u.1)).sum := by
              have := List.sum_append (l₁ := (switchBlock w e ++ fillWord (h + i.1) (3 * h + u.1)).take t')
                (l₂ := (switchBlock w e ++ fillWord (h + i.1) (3 * h + u.1)).drop t')
              rw [List.take_append_drop] at this; omega
            rw [hsw_sp_sum] at hle_s
            have hR : (((switchBlock w e ++ fillWord (h + i.1) (3 * h + u.1)).take t').sum : ℝ) ≤
                3 * (w : ℝ) + 4 * (h : ℝ) := by
              exact_mod_cast (show ((switchBlock w e ++ fillWord (h + i.1) (3 * h + u.1)).take t').sum ≤ 3 * w + 4 * h by omega)
            have h2sub_nn : 0 ≤ (k : ℝ) * (2 - Real.logb 2 3) := by nlinarith
            have ht'_nn : 0 ≤ (t' : ℝ) * Real.logb 2 3 := by positivity
            linarith
          · rw [hsw_sp_sum, hsw_sp_len]
            have hP3_len : P3.length = L₃ + (2 * w + (h + i.1) + k) := by
              dsimp only [P3]
              simp only [List.length_append, List.length_replicate, switchBlock_length, hspac_len, hsp3.1]
              omega
            have hbd := goodBlock_partial_sum_bound hk1 hS₃ (t' - (2 * w + (h + i.1))) (by omega)
            have hsub : ((t' - (2 * w + (h + i.1)) : ℕ) : ℝ) = (t' : ℝ) - ((2 * w + (h + i.1) : ℕ) : ℝ) :=
              Nat.cast_sub (by omega)
            rw [hsub] at hbd
            push_cast at hbd ⊢
            have hi_le : (i.1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast i.2.le
            have hu_le : (u.1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast u.2.le
            nlinarith
        rw [Nat.cast_add]
        have hsub : (t' : ℝ) = (t : ℝ) - (L₃ : ℝ) := Nat.cast_sub (by omega)
        have hLR : (L₁ : ℝ) ≤ (L₃ : ℝ) := by exact_mod_cast hL1_le_L3
        have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg _
        have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg _
        have hL_drop : (L₁ : ℝ) * (Real.logb 2 3 - 1) ≤ (L₃ : ℝ) * (Real.logb 2 3 - 1) :=
          mul_le_mul_of_nonneg_right hLR (by linarith)
        rw [hsub] at htail_bd
        linarith
    rw [hpref_eq, htake_sum]
    split_ifs with h1
    · exact hblock_strict L₁ le_rfl hS₁ j hj0 (by omega)
    · rw [htake_sum]
      split_ifs with h2
      · rw [Nat.cast_add]
        have h_p2 := hblock_strict L₂ hL1_le_L2 hS₂ (j - P1.length) (by omega) (by omega)
        have hsub : ((j - P1.length : ℕ) : ℝ) = (j : ℝ) - (P1.length : ℝ) := Nat.cast_sub (by omega)
        rw [hsub] at h_p2
        linarith [hseg1_end]
      · rw [Nat.cast_add, Nat.cast_add]
        have hP_len : pref.length = P1.length + (P2.length + P3.length) := by
          rw [hpref_eq]; simp only [List.length_append]
        have h_p3 := hP3_strict (j - P1.length - P2.length) (by omega) (by omega)
        have hsub : ((j - P1.length - P2.length : ℕ) : ℝ) =
            (j : ℝ) - (P1.length : ℝ) - (P2.length : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        rw [hsub] at h_p3
        linarith [hseg1_end, hseg2_end]

/-- Cyclic-lag dispersion verification for `assembledWord` with opaque integer parameters. -/
private lemma assembledWord_dispersed
    {K k B w h L₁ L₂ L₃ L_pad L_M : ℕ} {c_η : ℝ} {pad23 : List ℕ} {pat : Fin L_M → Bool}
    (hk1 : 1 ≤ k) (hh1 : 1 ≤ h) (hB6 : 6 ≤ B)
    (hpad_len : pad23.length = L_pad)
    (hpad_mem : ∀ x ∈ pad23, 2 ≤ x ∧ x ≤ 3)
    (hlen_eq : L₁ + k + L₂ + k + L₃ + 2 * w + 3 * h + k + L_pad + L_M = K)
    (hLM_le_K2 : 2 * L_M ≤ K)
    (hLM_div16 : c_η * (K : ℝ) ≤ ((L_M / 16 : ℕ) : ℝ))
    (hbig_bound : ∀ S₁ ∈ goodBlockSet k B, ∀ S₂ ∈ goodBlockSet k B, ∀ S₃ ∈ goodBlockSet k B,
      bigPartCount k B S₁ + bigPartCount k B S₂ + bigPartCount k B S₃ ≤ L_M / 4)
    (hpat : ∀ r : ℕ, 1 ≤ r → 2 * r ≤ L_M →
      L_M / 16 ≤ ((Finset.univ : Finset (Fin L_M)).filter
        (fun j => ∃ h : j.1 + r < L_M, pat j ≠ pat ⟨j.1 + r, h⟩)).card)
    (i u : Fin h) {S₁ S₂ S₃ : Finset ℕ} (e : Fin w → Bool)
    (hS₁ : S₁ ∈ goodBlockSet k B) (hS₂ : S₂ ∈ goodBlockSet k B) (hS₃ : S₃ ∈ goodBlockSet k B) :
    IsDispersed c_η (assembledWord k w h L₁ L₂ L₃ pad23
      ((List.finRange L_M).map fun j => if pat j then B + 2 else B + 1) i u S₁ S₂ S₃ e) := by
  let marker := (List.finRange L_M).map fun j => if pat j then B + 2 else B + 1
  have hM_len : marker.length = L_M := by simp [marker]
  have hsp1 := compOfSubset_spec hk1 (Finset.mem_filter.mp hS₁).1
  have hsp2 := compOfSubset_spec hk1 (Finset.mem_filter.mp hS₂).1
  have hsp3 := compOfSubset_spec hk1 (Finset.mem_filter.mp hS₃).1
  have hspac_len : (fillWord (h + i.1) (3 * h + u.1)).length = h + i.1 := fillWord_length (by omega)
  have habs_len : (fillWord (2 * h - i.1) (5 * h - u.1)).length = 2 * h - i.1 := fillWord_length (by omega)
  have hspac_mem : ∀ x ∈ fillWord (h + i.1) (3 * h + u.1), 1 ≤ x ∧ x ≤ 4 := by
    intro x hx; have hb := fillWord_mem_bounds hx
    have h1 : 1 ≤ (3 * h + u.1) / (h + i.1) := Nat.div_pos (by omega) (by omega)
    have h2 : (3 * h + u.1) / (h + i.1) ≤ 3 := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))
    omega
  have habs_mem : ∀ x ∈ fillWord (2 * h - i.1) (5 * h - u.1), 2 ≤ x ∧ x ≤ 5 := by
    intro x hx; have hb := fillWord_mem_bounds hx
    have h1 : 2 ≤ (5 * h - u.1) / (2 * h - i.1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h2 : (5 * h - u.1) / (2 * h - i.1) ≤ 4 := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))
    omega
  set W := assembledWord k w h L₁ L₂ L₃ pad23 marker i u S₁ S₂ S₃ e with hW_def
  have hW_len : W.length = K := by
    rw [hW_def]; unfold assembledWord
    simp only [List.length_append, List.length_replicate, hsp1.1, hsp2.1, hsp3.1,
      switchBlock_length, hspac_len, habs_len, hpad_len, hM_len]
    omega
  have hsymm : ∀ r, 1 ≤ r → r < K → cyclicLagExceptions W r = cyclicLagExceptions W (K - r) := by
    intro r hr1 hrK
    unfold cyclicLagExceptions
    rw [hW_len]
    refine Finset.card_bij (fun j _ => (j + r) % K) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ (by omega), ?_⟩
      have hback : ((j + r) % K + (K - r)) % K = j := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j + r + (K - r) = j + K by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj.1]
      rw [hback]; exact hj.2.symm
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      have h1 : ((j₁ + r) % K + (K - r)) % K = j₁ := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j₁ + r + (K - r) = j₁ + K by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj₁.1]
      have h2 : ((j₂ + r) % K + (K - r)) % K = j₂ := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j₂ + r + (K - r) = j₂ + K by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj₂.1]
      rw [← h1, ← h2, heq]
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      set j' := (j + (K - r)) % K
      have hfwd : (j' + r) % K = j := by
        dsimp only [j']
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j + (K - r) + r = j + K by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj.1]
      refine ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩, hfwd⟩
      rw [hfwd]; exact hj.2.symm
  set nonMarker := List.replicate L₁ 1 ++ compOfSubset k S₁ ++ List.replicate L₂ 1 ++
    compOfSubset k S₂ ++ List.replicate L₃ 1 ++ switchBlock w e ++
    fillWord (h + i.1) (3 * h + u.1) ++ compOfSubset k S₃ ++
    fillWord (2 * h - i.1) (5 * h - u.1) ++ pad23
  have hW_nm : W = nonMarker ++ marker := by
    rw [hW_def]; unfold assembledWord; rfl
  have hnm_len : nonMarker.length = K - L_M := by
    have := congrArg List.length hW_nm
    rw [List.length_append, hW_len, hM_len] at this; omega
  have hbig_nm : ((Finset.range nonMarker.length).filter (fun j => B < nonMarker.getD j 0)).card ≤ L_M / 4 := by
    have hcard_eq : ((Finset.range nonMarker.length).filter (fun j => B < nonMarker.getD j 0)).card =
        (nonMarker.filter (fun x => B < x)).length := by
      have hgen : ∀ l : List ℕ,
          ((Finset.range l.length).filter (fun j => B < l.getD j 0)).card =
            (l.filter (fun x => B < x)).length := by
        intro l
        induction l with
        | nil => simp
        | cons x t ih =>
          rw [List.length_cons, List.filter_cons]
          have hbij : ((Finset.range (t.length + 1)).filter (fun j => B < (x :: t).getD j 0)).card =
              (if B < x then 1 else 0) +
              ((Finset.range t.length).filter (fun j => B < t.getD j 0)).card := by
            have hsplit : (Finset.range (t.length + 1)).filter (fun j => B < (x :: t).getD j 0) =
                (if B < x then {0} else ∅) ∪
                ((Finset.range t.length).filter (fun j => B < t.getD j 0)).image (· + 1) := by
              ext j
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
              cases j with
              | zero => by_cases hx : B < x <;> simp [hx]
              | succ j => by_cases hx : B < x <;> simp [hx]
            rw [hsplit, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
            · split_ifs <;> simp
            · split_ifs <;> simp
          rw [hbij, ih]
          by_cases hx : B < x <;> simp [hx, add_comm]
      exact hgen nonMarker
    rw [hcard_eq]
    have hzero_filter : ∀ l : List ℕ, (∀ x ∈ l, x ≤ B) → (l.filter (fun x => B < x)).length = 0 := by
      intro l hl
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx; simp; exact hl x hx
    have hlen_le : (nonMarker.filter (fun x => B < x)).length =
        bigPartCount k B S₁ + bigPartCount k B S₂ + bigPartCount k B S₃ := by
      dsimp only [nonMarker]
      simp only [List.filter_append, List.length_append]
      rw [hzero_filter (List.replicate L₁ 1) (fun x hx => by rw [List.mem_replicate] at hx; omega),
        hzero_filter (List.replicate L₂ 1) (fun x hx => by rw [List.mem_replicate] at hx; omega),
        hzero_filter (List.replicate L₃ 1) (fun x hx => by rw [List.mem_replicate] at hx; omega),
        hzero_filter (switchBlock w e) (fun x hx => le_trans (switchBlock_mem_le_two w e hx).2 (by omega)),
        hzero_filter (fillWord (h + i.1) (3 * h + u.1)) (fun x hx => le_trans (hspac_mem x hx).2 (by omega)),
        hzero_filter (fillWord (2 * h - i.1) (5 * h - u.1)) (fun x hx => le_trans (habs_mem x hx).2 (by omega)),
        hzero_filter pad23 (fun x hx => le_trans (hpad_mem x hx).2 (by omega))]
      unfold bigPartCount; omega
    rw [hlen_le]
    exact hbig_bound S₁ hS₁ S₂ hS₂ S₃ hS₃
  have hbase_disp : ∀ r, 1 ≤ r → 2 * r ≤ K → c_η * (K : ℝ) ≤ (cyclicLagExceptions W r : ℝ) := by
    intro r hr1 h2r
    have hW_at_marker : ∀ t : Fin L_M,
        W.getD (nonMarker.length + t.1) 0 = if pat t then B + 2 else B + 1 := by
      intro t
      rw [hW_nm]
      have hlt : nonMarker.length + t.1 < (nonMarker ++ marker).length :=
        calc nonMarker.length + t.1 < nonMarker.length + marker.length := by rw [hM_len]; omega
          _ = (nonMarker ++ marker).length := (List.length_append).symm
      rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left, marker, List.getElem_map, List.getElem_finRange]
      rfl
    have hW_at_nm : ∀ idx, idx < nonMarker.length → W.getD idx 0 = nonMarker.getD idx 0 := by
      intro idx hidx
      rw [hW_nm]
      have hlt : idx < (nonMarker ++ marker).length := by rw [List.length_append]; omega
      rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hidx, List.getElem_append_left hidx]
    by_cases hsmall : 2 * r ≤ L_M
    · have hpat_r := hpat r hr1 hsmall
      have hcard_ge : L_M / 16 ≤ cyclicLagExceptions W r := by
        refine hpat_r.trans ?_
        unfold cyclicLagExceptions
        rw [hW_len]
        refine Finset.card_le_card_of_injOn (fun t : Fin L_M => nonMarker.length + t.1) ?_ ?_
        · intro t ht
          rw [Finset.mem_coe, Finset.mem_filter] at ht
          obtain ⟨_, htr, hne⟩ := ht
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
          have hlt1 : nonMarker.length + t.1 < K := by omega
          have hlt2 : nonMarker.length + t.1 + r < K := by omega
          refine ⟨hlt1, ?_⟩
          rw [Nat.mod_eq_of_lt hlt2, add_assoc, hW_at_marker t, hW_at_marker ⟨t.1 + r, htr⟩]
          cases h1 : pat t <;> cases h2 : pat ⟨t.1 + r, htr⟩ <;> simp_all
        · intro t₁ _ t₂ _ heq; dsimp only at heq; exact Fin.ext (by omega)
      exact hLM_div16.trans (by exact_mod_cast hcard_ge)
    · set S_shift : Finset ℕ := (Finset.Ico (K - L_M) K).filter (fun j => (j + r) % K < K - L_M)
      have hS_shift_card : L_M / 2 ≤ S_shift.card := by
        set m_cnt := min r L_M
        have hm_ge : L_M / 2 ≤ m_cnt := by omega
        have hsub : Finset.Ico (K - m_cnt) K ⊆ S_shift := by
          intro j hj
          rw [Finset.mem_Ico] at hj
          rw [Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨by omega, hj.2⟩, ?_⟩
          have hmod : (j + r) % K = j + r - K := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod]; omega
        calc L_M / 2 ≤ m_cnt := hm_ge
          _ = (Finset.Ico (K - m_cnt) K).card := by rw [Nat.card_Ico]; omega
          _ ≤ S_shift.card := Finset.card_le_card hsub
      set S_bad : Finset ℕ := S_shift.filter (fun j => B < nonMarker.getD ((j + r) % K) 0)
      have hS_bad_le : S_bad.card ≤ L_M / 4 := by
        refine le_trans ?_ hbig_nm
        refine Finset.card_le_card_of_injOn (fun j => (j + r) % K) ?_ ?_
        · intro j hj
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico] at hj
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
          dsimp only
          exact ⟨by omega, hj.2⟩
        · intro j₁ hj₁ j₂ hj₂ heq
          dsimp only at heq
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂
          have h1 : ((j₁ + r) % K + (K - r)) % K = j₁ := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j₁ + r + (K - r) = j₁ + K by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hj₁.1.1.2]
          have h2 : ((j₂ + r) % K + (K - r)) % K = j₂ := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j₂ + r + (K - r) = j₂ + K by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hj₂.1.1.2]
          rw [← h1, ← h2, heq]
      have hS_good_sub : S_shift \ S_bad ⊆
          (Finset.range W.length).filter (fun j => W.getD j 0 ≠ W.getD ((j + r) % W.length) 0) := by
        intro j hj
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico] at hj
        obtain ⟨⟨⟨hj1, hj2⟩, hmod_lt⟩, hnotbad⟩ := hj
        have hleB : nonMarker.getD ((j + r) % K) 0 ≤ B := by
          by_contra hgt
          exact hnotbad ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, hj2⟩, hmod_lt⟩, by omega⟩
        rw [Finset.mem_filter, Finset.mem_range, hW_len]
        refine ⟨hj2, ?_⟩
        have h1 : B + 1 ≤ W.getD j 0 := by
          have hidx : j = nonMarker.length + (j - nonMarker.length) := by omega
          have hltM : j - nonMarker.length < L_M := by omega
          rw [hidx, hW_at_marker ⟨j - nonMarker.length, hltM⟩]
          cases pat ⟨j - nonMarker.length, hltM⟩ <;> simp
        have h2 : W.getD ((j + r) % K) 0 = nonMarker.getD ((j + r) % K) 0 := hW_at_nm _ (by omega)
        omega
      have hcard_ge : L_M / 16 ≤ cyclicLagExceptions W r := by
        have hsub : (S_shift \ S_bad).card + S_bad.card = S_shift.card :=
          Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ S_shift)
        have h1 := Finset.card_le_card hS_good_sub
        unfold cyclicLagExceptions; omega
      exact hLM_div16.trans (by exact_mod_cast hcard_ge)
  intro r hr1 hrK
  rw [hW_len] at hrK ⊢
  by_cases h2r : 2 * r ≤ K
  · exact hbase_disp r hr1 h2r
  · rw [hsymm r hr1 hrK]; exact hbase_disp (K - r) (by omega) (by omega)

/-- Exact additive decomposition of `cycQ 3 (assembledWord ...)` modulo `m'` (`Coprime m' 6`). -/
private lemma assembledWord_cycQ_decomp
    {m' : ℕ} [NeZero m'] (hm'6 : Nat.Coprime m' 6)
    {k B w h L₁ L₂ L₃ L_pad L_M : ℕ} {pad23 marker : List ℕ}
    (hk1 : 1 ≤ k) (hw1 : 1 ≤ w) (hh1 : 1 ≤ h)
    (hpad_len : pad23.length = L_pad) (hM_len : marker.length = L_M)
    (i u : Fin h) :
    let u2 := unit2 m' hm'6
    let u3 := unit3 m' hm'6
    let LA1 : ℕ := L₂ + k + L₃ + 2 * w + 3 * h + k + L_pad + L_M
    let SB1 : ℕ := L₁
    let LA2 : ℕ := L₃ + 2 * w + 3 * h + k + L_pad + L_M
    let SB2 : ℕ := L₁ + 2 * k + L₂
    let LAsw : ℕ := 3 * h + k + L_pad + L_M
    let SBsw : ℕ := L₁ + 2 * k + L₂ + 2 * k + L₃
    let LA3_0 : ℕ := 2 * h + L_pad + L_M
    let SB3_0 : ℕ := L₁ + 2 * k + L₂ + 2 * k + L₃ + 3 * w + 3 * h
    let U₁ : (ZMod m')ˣ := u3 ^ LA1 * u2 ^ SB1
    let U₂ : (ZMod m')ˣ := u3 ^ LA2 * u2 ^ SB2
    let U₃ : (ZMod m')ˣ := u3 ^ LA3_0 * u2 ^ SB3_0
    let Usw : (ZMod m')ˣ := u2 * u3 ^ (2 * (w - 1) + LAsw) * u2 ^ SBsw
    let g89 : (ZMod m')ˣ := u2 ^ 3 * (u3 ^ 2)⁻¹
    ∃ C_iu : ZMod m',
      ∀ {S₁ S₂ S₃ : Finset ℕ} (e : Fin w → Bool),
        S₁ ∈ goodBlockSet k B → S₂ ∈ goodBlockSet k B → S₃ ∈ goodBlockSet k B →
        (cycQ 3 (assembledWord k w h L₁ L₂ L₃ pad23 marker i u S₁ S₂ S₃ e) : ZMod m') =
          C_iu +
          (U₁ : ZMod m') * (cycQ 3 (compOfSubset k S₁) : ZMod m') +
          (U₂ : ZMod m') * (cycQ 3 (compOfSubset k S₂) : ZMod m') +
          (U₃ : ZMod m') * (((u2 ^ u.1 * (u3 ^ i.1)⁻¹ : (ZMod m')ˣ) : ZMod m')) *
            (cycQ 3 (compOfSubset k S₃) : ZMod m') +
          ∑ j : Fin w, if e j then ((Usw : ZMod m') * (((g89 ^ j.1 : (ZMod m')ˣ) : ZMod m'))) else 0 := by
  intro u2 u3 LA1 SB1 LA2 SB2 LAsw SBsw LA3_0 SB3_0 U₁ U₂ U₃ Usw g89
  have hspac_len : (fillWord (h + i.1) (3 * h + u.1)).length = h + i.1 := fillWord_length (by omega)
  have hspac_sum : (fillWord (h + i.1) (3 * h + u.1)).sum = 3 * h + u.1 := fillWord_sum (by omega)
  have habs_len : (fillWord (2 * h - i.1) (5 * h - u.1)).length = 2 * h - i.1 := fillWord_length (by omega)
  set suf_iu := fillWord (2 * h - i.1) (5 * h - u.1) ++ pad23 ++ marker
  have hsuf_len : suf_iu.length = (2 * h - i.1) + L_pad + L_M := by
    dsimp only [suf_iu]; simp only [List.length_append, habs_len, hpad_len, hM_len]
  let C_iu : ZMod m' :=
    ((3 : ZMod m') ^ (k + LA1)) * (cycQ 3 (List.replicate L₁ 1) : ZMod m') +
    ((3 : ZMod m') ^ (k + LA2)) * (2 : ZMod m') ^ (L₁ + 2 * k) * (cycQ 3 (List.replicate L₂ 1) : ZMod m') +
    ((3 : ZMod m') ^ (2 * w + LAsw)) * (2 : ZMod m') ^ (L₁ + 2 * k + L₂ + 2 * k) * (cycQ 3 (List.replicate L₃ 1) : ZMod m') +
    ((3 : ZMod m') ^ LAsw) * (2 : ZMod m') ^ SBsw * (cycQ 3 (switchBlock w (fun _ => false)) : ZMod m') +
    ((3 : ZMod m') ^ (k + ((2 * h - i.1) + L_pad + L_M))) * (2 : ZMod m') ^ (SBsw + 3 * w) * (cycQ 3 (fillWord (h + i.1) (3 * h + u.1)) : ZMod m') +
    ((2 : ZMod m') ^ (SB3_0 + u.1 + 2 * k)) * (cycQ 3 suf_iu : ZMod m')
  refine ⟨C_iu, fun {S₁ S₂ S₃} e hS₁ hS₂ hS₃ => ?_⟩
  have hsp1 := compOfSubset_spec hk1 (Finset.mem_filter.mp hS₁).1
  have hsp2 := compOfSubset_spec hk1 (Finset.mem_filter.mp hS₂).1
  have hsp3 := compOfSubset_spec hk1 (Finset.mem_filter.mp hS₃).1
  have h2v : ((u2 : (ZMod m')ˣ) : ZMod m') = 2 := unit2_val m' hm'6
  have h3v : ((u3 : (ZMod m')ˣ) : ZMod m') = 3 := unit3_val m' hm'6
  have hW_eq : assembledWord k w h L₁ L₂ L₃ pad23 marker i u S₁ S₂ S₃ e =
      List.replicate L₁ 1 ++ (compOfSubset k S₁ ++ (List.replicate L₂ 1 ++ (compOfSubset k S₂ ++
      (List.replicate L₃ 1 ++ (switchBlock w e ++ (fillWord (h + i.1) (3 * h + u.1) ++
      (compOfSubset k S₃ ++ suf_iu))))))) := by
    unfold assembledWord; dsimp only [suf_iu]; simp only [List.append_assoc]
  rw [hW_eq]
  simp only [cycQ_append_45b, List.length_append, List.length_replicate,
    List.sum_replicate, smul_eq_mul, mul_one, hsp1.1, hsp1.2.1, hsp2.1, hsp2.2.1, hsp3.1,
    hsp3.2.1, switchBlock_length, switchBlock_sum, hspac_len, hspac_sum, hsuf_len]
  rw [cycQ_switchBlock w e]
  push_cast
  have h3inv : (3 : ZMod m') * ((u3⁻¹ : (ZMod m')ˣ) : ZMod m') = 1 := by
    rw [← h3v, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hU1 : (U₁ : ZMod m') = 3 ^ LA1 * 2 ^ SB1 := by
    dsimp only [U₁]; simp only [Units.val_mul, Units.val_pow_eq_pow_val, h2v, h3v]
  have hU2 : (U₂ : ZMod m') = 3 ^ LA2 * 2 ^ SB2 := by
    dsimp only [U₂]; simp only [Units.val_mul, Units.val_pow_eq_pow_val, h2v, h3v]
  have hU3_iu : (U₃ : ZMod m') * ((u2 : ZMod m') ^ u.1 * ((u3⁻¹ : (ZMod m')ˣ) : ZMod m') ^ i.1) =
      3 ^ ((2 * h - i.1) + L_pad + L_M) * 2 ^ (SB3_0 + u.1) := by
    have hexp : LA3_0 = ((2 * h - i.1) + L_pad + L_M) + i.1 := by dsimp only [LA3_0]; omega
    dsimp only [U₃]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, h2v, h3v]
    rw [hexp, pow_add (3 : ZMod m'), pow_add (2 : ZMod m') SB3_0 u.1]
    calc (3 : ZMod m') ^ (2 * h - i.1 + L_pad + L_M) * 3 ^ i.1 * 2 ^ SB3_0 *
          (2 ^ u.1 * ((u3⁻¹ : (ZMod m')ˣ) : ZMod m') ^ i.1)
        = 3 ^ (2 * h - i.1 + L_pad + L_M) * (2 ^ SB3_0 * 2 ^ u.1) *
          (3 * ((u3⁻¹ : (ZMod m')ˣ) : ZMod m')) ^ i.1 := by rw [mul_pow]; ring
      _ = 3 ^ (2 * h - i.1 + L_pad + L_M) * (2 ^ SB3_0 * 2 ^ u.1) := by rw [h3inv, one_pow, mul_one]
  have hsw_term : ∀ j : Fin w,
      (3 : ZMod m') ^ LAsw * (2 : ZMod m') ^ SBsw *
        (if e j then (2 : ZMod m') * 3 ^ (2 * (w - 1 - j.1)) * 2 ^ (3 * j.1) else 0) =
      if e j then (Usw : ZMod m') * ((g89 : ZMod m') ^ j.1) else 0 := by
    intro j
    split_ifs
    · have hexp : 2 * (w - 1) + LAsw = (2 * (w - 1 - j.1) + LAsw) + 2 * j.1 := by omega
      have hg89_val : (g89 : ZMod m') = (2 : ZMod m') ^ 3 * ((u3⁻¹ : (ZMod m')ˣ) : ZMod m') ^ 2 := by
        dsimp only [g89]
        rw [Units.val_mul, Units.val_pow_eq_pow_val, h2v, ← inv_pow, Units.val_pow_eq_pow_val]
      dsimp only [Usw]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, h2v, h3v, hg89_val]
      rw [hexp, pow_add (3 : ZMod m') (2 * (w - 1 - j.1) + LAsw) (2 * j.1),
        mul_pow, ← pow_mul, ← pow_mul]
      symm
      calc (2 : ZMod m') * (3 ^ (2 * (w - 1 - j.1) + LAsw) * 3 ^ (2 * j.1)) * 2 ^ SBsw *
            (2 ^ (3 * j.1) * ((u3⁻¹ : (ZMod m')ˣ) : ZMod m') ^ (2 * j.1))
          = 2 * 3 ^ (2 * (w - 1 - j.1) + LAsw) * 2 ^ SBsw * 2 ^ (3 * j.1) *
            (3 * ((u3⁻¹ : (ZMod m')ˣ) : ZMod m')) ^ (2 * j.1) := by rw [mul_pow]; ring
        _ = 2 * 3 ^ (2 * (w - 1 - j.1) + LAsw) * 2 ^ SBsw * 2 ^ (3 * j.1) := by
            rw [h3inv, one_pow, mul_one]
        _ = 3 ^ LAsw * 2 ^ SBsw * (2 * 3 ^ (2 * (w - 1 - j.1)) * 2 ^ (3 * j.1)) := by
            rw [pow_add (3 : ZMod m') (2 * (w - 1 - j.1)) LAsw]; ring
    · ring
  rw [hU1, hU2, hU3_iu]
  have hsw_sum : (3 : ZMod m') ^ LAsw * (2 : ZMod m') ^ SBsw *
      (∑ j : Fin w, if e j then (2 : ZMod m') * 3 ^ (2 * (w - 1 - j.1)) * 2 ^ (3 * j.1) else 0) =
      ∑ j : Fin w, if e j then (Usw : ZMod m') * ((g89 : ZMod m') ^ j.1) else 0 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => hsw_term j
  simp only [mul_add, ← mul_assoc, ← pow_add]
  rw [Finset.mul_sum]
  dsimp only [C_iu, SB1]
  simp only [← Nat.add_assoc]
  have he1 : k + L₂ + k + L₃ + 2 * w + h + i.1 + k + (2 * h - i.1) + L_pad + L_M = k + LA1 := by
    dsimp only [LA1]; omega
  have he2 : L₂ + k + L₃ + 2 * w + h + i.1 + k + (2 * h - i.1) + L_pad + L_M = LA1 := by
    dsimp only [LA1]; omega
  have he3 : k + L₃ + 2 * w + h + i.1 + k + (2 * h - i.1) + L_pad + L_M = k + LA2 := by
    dsimp only [LA2]; omega
  have he4 : L₃ + 2 * w + h + i.1 + k + (2 * h - i.1) + L_pad + L_M = LA2 := by
    dsimp only [LA2]; omega
  have he5 : 2 * w + h + i.1 + k + (2 * h - i.1) + L_pad + L_M = 2 * w + LAsw := by
    dsimp only [LAsw]; omega
  have he6 : h + i.1 + k + (2 * h - i.1) + L_pad + L_M = LAsw := by
    dsimp only [LAsw]; omega
  have hsw_fix : (∑ x : Fin w,
      (2 : ZMod m') ^ (L₁ + 2 * k + L₂ + 2 * k + L₃) *
        (3 : ZMod m') ^ (h + i.1 + k + (2 * h - i.1) + L_pad + L_M) *
        (if e x then (2 : ZMod m') * 3 ^ (2 * (w - 1 - x.1)) * 2 ^ (3 * x.1) else 0)) =
      ∑ j : Fin w, if e j then (Usw : ZMod m') * ((g89 : ZMod m') ^ j.1) else 0 := by
    rw [← Finset.mul_sum, he6, show L₁ + 2 * k + L₂ + 2 * k + L₃ = SBsw from rfl,
      mul_comm ((2 : ZMod m') ^ SBsw), hsw_sum]
  rw [he1, he2, he3, he4, he5, hsw_fix, he6,
    show L₁ + 2 * k + L₂ = SB2 from rfl,
    show L₁ + 2 * k + L₂ + 2 * k + L₃ = SBsw from rfl,
    show L₁ + 2 * k + L₂ + 2 * k + L₃ + 3 * w = SBsw + 3 * w from rfl,
    show L₁ + 2 * k + L₂ + 2 * k + L₃ + 3 * w + 3 * h + u.1 = SB3_0 + u.1 from rfl,
    show L₁ + 2 * k + L₂ + 2 * k + L₃ + 3 * w + 3 * h + u.1 + 2 * k = SB3_0 + u.1 + 2 * k from rfl,
    show k + (2 * h - i.1) + L_pad + L_M = k + (2 * h - i.1 + L_pad + L_M) by omega]
  ring

/-- Fourier-inversion step for the exponential-modulus covering ensemble, separated from
parameter selection so each lemma stays well within heartbeat limits. -/
private lemma covering_fourier_step
    {m' : ℕ} [NeZero m'] (hm'6 : Nat.Coprime m' 6)
    {k B w h L₀ : ℕ}
    (hk1 : 1 ≤ k) (hB6 : 6 ≤ B) (hh1 : 1 ≤ h) (hL01 : 1 ≤ L₀)
    (hm'_le : m' ≤ 2 ^ (2 * k)) (hm'_gt : 2 ^ (2 * k) < 8 * m')
    (h6h_le : 6 ^ h ≤ 9 ^ (L₀ - 1))
    (htail1 : (540012 * Real.sqrt ((2 * k : ℕ) : ℝ)) *
        Real.sqrt (540012 * Real.sqrt ((2 * k : ℕ) : ℝ)) / (h : ℝ) < 1 / 2)
    (htail2 : (540012 * Real.sqrt ((2 * k : ℕ) : ℝ)) *
        (Real.cos (Real.pi / 17)) ^ (w / L₀) < 1 / 2)
    (U₁ U₂ U₃ Usw : (ZMod m')ˣ)
    (wordOf : Fin h → Fin h → Finset ℕ → Finset ℕ → Finset ℕ → (Fin w → Bool) → List ℕ)
    (hQ_decomp : ∀ (i u : Fin h),
      ∃ C_iu : ZMod m',
      ∀ {S₁ S₂ S₃ : Finset ℕ} (e : Fin w → Bool),
        S₁ ∈ goodBlockSet k B → S₂ ∈ goodBlockSet k B → S₃ ∈ goodBlockSet k B →
        (cycQ 3 (wordOf i u S₁ S₂ S₃ e) : ZMod m') =
          C_iu +
          (U₁ : ZMod m') * (cycQ 3 (compOfSubset k S₁) : ZMod m') +
          (U₂ : ZMod m') * (cycQ 3 (compOfSubset k S₂) : ZMod m') +
          (U₃ : ZMod m') * (((unit2 m' hm'6 ^ u.1 * (unit3 m' hm'6 ^ i.1)⁻¹ : (ZMod m')ˣ) : ZMod m')) *
            (cycQ 3 (compOfSubset k S₃) : ZMod m') +
          ∑ j : Fin w, if e j then
            ((Usw : ZMod m') * ((((unit2 m' hm'6 ^ 3 * (unit3 m' hm'6 ^ 2)⁻¹) ^ j.1 : (ZMod m')ˣ) : ZMod m')))
          else 0)
    (r' : ZMod m') :
    ∃ (i u : Fin h) (S₁ S₂ S₃ : Finset ℕ) (e : Fin w → Bool),
      S₁ ∈ goodBlockSet k B ∧ S₂ ∈ goodBlockSet k B ∧ S₃ ∈ goodBlockSet k B ∧
      (cycQ 3 (wordOf i u S₁ S₂ S₃ e) : ZMod m') = r' := by
  set u2 := unit2 m' hm'6
  set u3 := unit3 m' hm'6
  set g89 : (ZMod m')ˣ := u2 ^ 3 * (u3 ^ 2)⁻¹
  set n := 2 * k
  let μNorm : Fin h × Fin h → ZMod m' → ℝ := fun p t =>
    ‖blockFourier k B m' ((U₁ : ZMod m') * t)‖ *
    ‖blockFourier k B m' ((U₂ : ZMod m') * t)‖ *
    ‖blockFourier k B m' ((U₃ : ZMod m') * (((u2 ^ p.2.1 * (u3 ^ p.1.1)⁻¹ : (ZMod m')ˣ) : ZMod m')) * t)‖ *
    ∏ j : Fin w, switchPhase ((Usw : ZMod m') * (((g89 ^ j.1 : (ZMod m')ˣ) : ZMod m')) * t)
  have havg_lt_one : (1 / ((h : ℝ) ^ 2)) * ∑ p : Fin h × Fin h,
      ∑ t ∈ Finset.univ.erase (0 : ZMod m'), μNorm p t < 1 := by
    set H := Finset.univ.filter (fun t : ZMod m' => 6 ^ h < conductor m' t)
    set L := (Finset.univ.erase (0 : ZMod m')).filter (fun t : ZMod m' => conductor m' t ≤ 6 ^ h)
    have hsplit : ∀ p : Fin h × Fin h,
        ∑ t ∈ Finset.univ.erase (0 : ZMod m'), μNorm p t ≤
          (∑ t ∈ H, ‖blockFourier k B m' ((U₁ : ZMod m') * t)‖ *
            ‖blockFourier k B m' ((U₂ : ZMod m') * t)‖ *
            ‖blockFourier k B m' ((U₃ : ZMod m') *
              (((u2 ^ p.2.1 * (u3 ^ p.1.1)⁻¹ : (ZMod m')ˣ) : ZMod m')) * t)‖) +
          ∑ t ∈ L, μNorm p t := by
      intro p
      have hsp_le1 : ∀ x : ZMod m', switchPhase x ≤ 1 := fun x => by
        unfold switchPhase
        have := norm_add_le (1 : ℂ) (ZMod.stdAddChar x : ℂ)
        rw [norm_one, AddChar.norm_apply] at this; linarith
      have hsp_nn : ∀ x : ZMod m', 0 ≤ switchPhase x := fun _ => by unfold switchPhase; positivity
      have hpart : Finset.univ.erase (0 : ZMod m') =
          (Finset.univ.erase (0 : ZMod m')).filter (fun t => 6 ^ h < conductor m' t) ∪ L := by
        ext t
        simp only [L, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        by_cases hlt : 6 ^ h < conductor m' t
        · simp [hlt]
        · have hle : conductor m' t ≤ 6 ^ h := by omega
          simp [hlt, hle]
      have hdisj : Disjoint ((Finset.univ.erase (0 : ZMod m')).filter (fun t => 6 ^ h < conductor m' t)) L := by
        rw [Finset.disjoint_left]; intro t h1 h2
        rw [Finset.mem_filter] at h1 h2; omega
      rw [hpart, Finset.sum_union hdisj]
      refine add_le_add ?_ le_rfl
      have hsub : (Finset.univ.erase (0 : ZMod m')).filter (fun t => 6 ^ h < conductor m' t) ⊆ H := by
        intro t ht; rw [Finset.mem_filter] at ht ⊢; exact ⟨Finset.mem_univ _, ht.2⟩
      calc ∑ t ∈ (Finset.univ.erase (0 : ZMod m')).filter (fun t => 6 ^ h < conductor m' t), μNorm p t
          ≤ ∑ t ∈ H, μNorm p t :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => by
              dsimp only [μNorm]; exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => hsp_nn _))
        _ ≤ ∑ t ∈ H, ‖blockFourier k B m' ((U₁ : ZMod m') * t)‖ *
              ‖blockFourier k B m' ((U₂ : ZMod m') * t)‖ *
              ‖blockFourier k B m' ((U₃ : ZMod m') *
                (((u2 ^ p.2.1 * (u3 ^ p.1.1)⁻¹ : (ZMod m')ˣ) : ZMod m')) * t)‖ := by
            refine Finset.sum_le_sum fun t _ => ?_
            dsimp only [μNorm]
            have hple : ∏ j : Fin w, switchPhase ((Usw : ZMod m') * (((g89 ^ j.1 : (ZMod m')ˣ) : ZMod m')) * t) ≤ 1 := by
              have hgen : ∀ s : Finset (Fin w),
                  ∏ j ∈ s, switchPhase ((Usw : ZMod m') * (((g89 ^ j.1 : (ZMod m')ˣ) : ZMod m')) * t) ≤ 1 := by
                intro s
                induction s using Finset.induction_on with
                | empty => simp
                | insert a s ha ih =>
                  rw [Finset.prod_insert ha]
                  have hnn_s : 0 ≤ ∏ j ∈ s, switchPhase ((Usw : ZMod m') * (((g89 ^ j.1 : (ZMod m')ˣ) : ZMod m')) * t) :=
                    Finset.prod_nonneg fun _ _ => hsp_nn _
                  calc switchPhase ((Usw : ZMod m') * (((g89 ^ a.1 : (ZMod m')ˣ) : ZMod m')) * t) *
                        ∏ j ∈ s, switchPhase ((Usw : ZMod m') * (((g89 ^ j.1 : (ZMod m')ˣ) : ZMod m')) * t)
                      ≤ 1 * 1 := mul_le_mul (hsp_le1 _) ih hnn_s zero_le_one
                    _ = 1 := one_mul 1
              exact hgen Finset.univ
            have hnn : 0 ≤ ‖blockFourier k B m' ((U₁ : ZMod m') * t)‖ *
                ‖blockFourier k B m' ((U₂ : ZMod m') * t)‖ *
                ‖blockFourier k B m' ((U₃ : ZMod m') *
                  (((u2 ^ p.2.1 * (u3 ^ p.1.1)⁻¹ : (ZMod m')ˣ) : ZMod m')) * t)‖ := by positivity
            exact mul_le_of_le_one_right hnn hple
    have hlow_lt : ∀ p : Fin h × Fin h, ∑ t ∈ L, μNorm p t < 1 / 2 := by
      intro p
      have hsp_nn : ∀ x : ZMod m', 0 ≤ switchPhase x := fun _ => by unfold switchPhase; positivity
      have hsw_le : ∀ t ∈ L,
          ∏ j : Fin w, switchPhase ((Usw : ZMod m') * (((g89 ^ j.1 : (ZMod m')ˣ) : ZMod m')) * t) ≤
            (Real.cos (Real.pi / 17)) ^ (w / L₀) := by
        intro t ht
        rw [Finset.mem_filter, Finset.mem_erase] at ht
        set s₀ : ZMod m' := (Usw : ZMod m') * t
        have hs₀_nz : s₀ ≠ 0 := by
          intro h0
          have := congrArg (fun z : ZMod m' => ((Usw⁻¹ : (ZMod m')ˣ) : ZMod m') * z) h0
          simp only [s₀, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_zero] at this
          exact ht.1.1 this
        have hs₀_cond : conductor m' s₀ ≤ 9 ^ (L₀ - 1) := by
          have hd : conductor m' s₀ ∣ conductor m' t := by
            have hq : ((conductor m' t : ℕ) : ZMod m') * t = 0 := by
              have hmul : conductor m' t * Nat.gcd t.val m' = m' := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
              obtain ⟨a, ha⟩ := Nat.gcd_dvd_left t.val m'
              have : conductor m' t * t.val = m' * a := by
                calc conductor m' t * t.val = conductor m' t * (Nat.gcd t.val m' * a) := congrArg (conductor m' t * ·) ha
                  _ = (conductor m' t * Nat.gcd t.val m') * a := by ring
                  _ = m' * a := by rw [hmul]
              have hZ : ((conductor m' t * t.val : ℕ) : ZMod m') = 0 := by
                rw [this, Nat.cast_mul, ZMod.natCast_self, zero_mul]
              push_cast at hZ; rwa [ZMod.natCast_zmod_val] at hZ
            have hmul0 : ((conductor m' t : ℤ) : ZMod m') * s₀ = 0 := by
              dsimp only [s₀]
              rw [← mul_assoc, mul_comm ((conductor m' t : ℤ) : ZMod m'), mul_assoc]
              have : ((conductor m' t : ℤ) : ZMod m') * t = 0 := by exact_mod_cast hq
              rw [this, mul_zero]
            simpa [Int.natAbs_natCast] using conductor_dvd_of_mul_eq_zero s₀ hmul0
          have hle1 : conductor m' s₀ ≤ conductor m' t := Nat.le_of_dvd (conductor_pos t) hd
          omega
        have hperm : ∀ j : Fin w,
            (Usw : ZMod m') * (((g89 ^ j.1 : (ZMod m')ˣ) : ZMod m')) * t =
            (((g89 ^ j.1 : (ZMod m')ˣ) : ZMod m')) * s₀ := fun j => by dsimp only [s₀]; ring
        simp_rw [hperm]
        exact low_conductor_switch_prod_le hm'6 hs₀_nz hL01 hs₀_cond
      have hL2_sum : ∑ t : ZMod m',
          ‖blockFourier k B m' ((U₁ : ZMod m') * t)‖ * ‖blockFourier k B m' ((U₂ : ZMod m') * t)‖ ≤
          540012 * Real.sqrt (n : ℝ) := by
        set E := ∑ t : ZMod m', ‖blockFourier k B m' t‖ ^ 2
        have hE_le : E ≤ 540012 * Real.sqrt (n : ℝ) := by
          have := block_fourier_l2_le k B m' hk1 (by omega) hm'_le hm'_gt
          simpa [n] using this
        have hE_nn : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hunit : ∀ U : (ZMod m')ˣ, ∑ t : ZMod m', ‖blockFourier k B m' ((U : ZMod m') * t)‖ ^ 2 = E := by
          intro U
          let e : ZMod m' ≃ ZMod m' :=
            { toFun := fun t => (U : ZMod m') * t
              invFun := fun t => ((U⁻¹ : (ZMod m')ˣ) : ZMod m') * t
              left_inv := fun t => by dsimp only; rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
              right_inv := fun t => by dsimp only; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] }
          exact Fintype.sum_equiv e _ _ (fun _ => rfl)
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod m'))
          (fun t => ‖blockFourier k B m' ((U₁ : ZMod m') * t)‖)
          (fun t => ‖blockFourier k B m' ((U₂ : ZMod m') * t)‖)
        rw [hunit U₁, hunit U₂] at hcs
        have hnn : 0 ≤ ∑ t : ZMod m',
            ‖blockFourier k B m' ((U₁ : ZMod m') * t)‖ * ‖blockFourier k B m' ((U₂ : ZMod m') * t)‖ :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
        have hleE : ∑ t : ZMod m',
            ‖blockFourier k B m' ((U₁ : ZMod m') * t)‖ * ‖blockFourier k B m' ((U₂ : ZMod m') * t)‖ ≤ E := by
          have hsq : (∑ t : ZMod m',
              ‖blockFourier k B m' ((U₁ : ZMod m') * t)‖ * ‖blockFourier k B m' ((U₂ : ZMod m') * t)‖) ^ 2 ≤ E ^ 2 := by
            simpa [sq] using hcs
          nlinarith only [hsq, hnn, hE_nn]
        exact hleE.trans hE_le
      have hcos_nn : 0 ≤ (Real.cos (Real.pi / 17)) ^ (w / L₀) :=
        pow_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])) _
      calc ∑ t ∈ L, μNorm p t
          ≤ ∑ t ∈ L, ‖blockFourier k B m' ((U₁ : ZMod m') * t)‖ *
              ‖blockFourier k B m' ((U₂ : ZMod m') * t)‖ *
              (Real.cos (Real.pi / 17)) ^ (w / L₀) := by
            refine Finset.sum_le_sum fun t ht => ?_
            dsimp only [μNorm]
            have h3le : ‖blockFourier k B m' ((U₃ : ZMod m') *
                (((u2 ^ p.2.1 * (u3 ^ p.1.1)⁻¹ : (ZMod m')ˣ) : ZMod m')) * t)‖ ≤ 1 :=
              blockFourier_norm_le_one k B m' _
            have hsw := hsw_le t ht
            have h12_nn : 0 ≤ ‖blockFourier k B m' ((U₁ : ZMod m') * t)‖ *
                ‖blockFourier k B m' ((U₂ : ZMod m') * t)‖ := by positivity
            have hsw_nn : 0 ≤ ∏ j : Fin w,
                switchPhase ((Usw : ZMod m') * (((g89 ^ j.1 : (ZMod m')ˣ) : ZMod m')) * t) :=
              Finset.prod_nonneg fun _ _ => hsp_nn _
            calc ‖blockFourier k B m' ((U₁ : ZMod m') * t)‖ *
                  ‖blockFourier k B m' ((U₂ : ZMod m') * t)‖ *
                  ‖blockFourier k B m' ((U₃ : ZMod m') *
                    (((u2 ^ p.2.1 * (u3 ^ p.1.1)⁻¹ : (ZMod m')ˣ) : ZMod m')) * t)‖ *
                  ∏ j : Fin w, switchPhase ((Usw : ZMod m') * (((g89 ^ j.1 : (ZMod m')ˣ) : ZMod m')) * t)
                ≤ ‖blockFourier k B m' ((U₁ : ZMod m') * t)‖ *
                  ‖blockFourier k B m' ((U₂ : ZMod m') * t)‖ * 1 *
                  ∏ j : Fin w, switchPhase ((Usw : ZMod m') * (((g89 ^ j.1 : (ZMod m')ˣ) : ZMod m')) * t) := by gcongr
              _ = ‖blockFourier k B m' ((U₁ : ZMod m') * t)‖ *
                  ‖blockFourier k B m' ((U₂ : ZMod m') * t)‖ *
                  ∏ j : Fin w, switchPhase ((Usw : ZMod m') * (((g89 ^ j.1 : (ZMod m')ˣ) : ZMod m')) * t) := by ring
              _ ≤ ‖blockFourier k B m' ((U₁ : ZMod m') * t)‖ *
                  ‖blockFourier k B m' ((U₂ : ZMod m') * t)‖ *
                  (Real.cos (Real.pi / 17)) ^ (w / L₀) := by gcongr
        _ = (∑ t ∈ L, ‖blockFourier k B m' ((U₁ : ZMod m') * t)‖ *
              ‖blockFourier k B m' ((U₂ : ZMod m') * t)‖) *
            (Real.cos (Real.pi / 17)) ^ (w / L₀) := by rw [← Finset.sum_mul]
        _ ≤ (540012 * Real.sqrt (n : ℝ)) * (Real.cos (Real.pi / 17)) ^ (w / L₀) := by
            gcongr
            exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)).trans hL2_sum
        _ < 1 / 2 := htail2
    have hhigh_lt : (1 / ((h : ℝ) ^ 2)) * ∑ p : Fin h × Fin h, ∑ t ∈ H,
        ‖blockFourier k B m' ((U₁ : ZMod m') * t)‖ *
        ‖blockFourier k B m' ((U₂ : ZMod m') * t)‖ *
        ‖blockFourier k B m' ((U₃ : ZMod m') *
          (((u2 ^ p.2.1 * (u3 ^ p.1.1)⁻¹ : (ZMod m')ˣ) : ZMod m')) * t)‖ < 1 / 2 := by
      have h1 := high_conductor_avg_bound hm'6 k B h hk1 (by omega) hh1 hm'_le hm'_gt U₁ U₂ U₃
      have h2 : (540012 * Real.sqrt (2 * k : ℝ)) * Real.sqrt (540012 * Real.sqrt (2 * k : ℝ)) / (h : ℝ) < 1 / 2 := by
        simpa [n] using htail1
      exact lt_of_le_of_lt h1 h2
    have hlow_avg : (1 / ((h : ℝ) ^ 2)) * ∑ p : Fin h × Fin h, ∑ t ∈ L, μNorm p t < 1 / 2 := by
      have hne : (Finset.univ : Finset (Fin h × Fin h)).Nonempty :=
        ⟨(⟨0, hh1⟩, ⟨0, hh1⟩), Finset.mem_univ _⟩
      have hsum : ∑ p : Fin h × Fin h, ∑ t ∈ L, μNorm p t <
          ∑ _p : Fin h × Fin h, (1 / 2 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hne (fun p _ => hlow_lt p)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul] at hsum
      have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
      rw [one_div, inv_mul_lt_iff₀ (by positivity)]
      linarith only [hsum, show (h : ℝ) ^ 2 * (1 / 2 : ℝ) = (h : ℝ) * (h : ℝ) * (1 / 2) by ring]
    have htot : (1 / ((h : ℝ) ^ 2)) * ∑ p : Fin h × Fin h,
        ∑ t ∈ Finset.univ.erase (0 : ZMod m'), μNorm p t ≤
        ((1 / ((h : ℝ) ^ 2)) * ∑ p : Fin h × Fin h, ∑ t ∈ H,
          ‖blockFourier k B m' ((U₁ : ZMod m') * t)‖ *
          ‖blockFourier k B m' ((U₂ : ZMod m') * t)‖ *
          ‖blockFourier k B m' ((U₃ : ZMod m') *
            (((u2 ^ p.2.1 * (u3 ^ p.1.1)⁻¹ : (ZMod m')ˣ) : ZMod m')) * t)‖) +
        (1 / ((h : ℝ) ^ 2)) * ∑ p : Fin h × Fin h, ∑ t ∈ L, μNorm p t := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      gcongr with p _
      exact hsplit p
    linarith
  have hex_spacer : ∃ p : Fin h × Fin h, ∑ t ∈ Finset.univ.erase (0 : ZMod m'), μNorm p t < 1 := by
    by_contra hall
    push Not at hall
    have hge : 1 ≤ (1 / ((h : ℝ) ^ 2)) * ∑ p : Fin h × Fin h,
        ∑ t ∈ Finset.univ.erase (0 : ZMod m'), μNorm p t := by
      have h1 : ((h : ℝ) ^ 2) ≤ ∑ p : Fin h × Fin h,
          ∑ t ∈ Finset.univ.erase (0 : ZMod m'), μNorm p t := by
        calc ((h : ℝ) ^ 2) = ∑ _p : Fin h × Fin h, (1 : ℝ) := by
              simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin]; ring
          _ ≤ ∑ p : Fin h × Fin h, ∑ t ∈ Finset.univ.erase (0 : ZMod m'), μNorm p t :=
              Finset.sum_le_sum fun p _ => hall p
      have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
      rw [one_div, le_inv_mul_iff₀ (by positivity)]
      linarith
    linarith
  obtain ⟨⟨i, u⟩, hsp_lt⟩ := hex_spacer
  obtain ⟨C_iu, hC_iu⟩ := hQ_decomp i u
  set A := goodBlockSet k B
  have hAcard_pos : 0 < A.card := by
    have hge := goodBlockSet_card_ge k B hk1 (by omega)
    have : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (by positivity) hge
    exact_mod_cast this
  let μHat : ZMod m' → ℂ := fun t =>
    ZMod.stdAddChar (t * C_iu) *
    blockFourier k B m' ((U₁ : ZMod m') * t) *
    blockFourier k B m' ((U₂ : ZMod m') * t) *
    blockFourier k B m' ((U₃ : ZMod m') * (((u2 ^ u.1 * (u3 ^ i.1)⁻¹ : (ZMod m')ˣ) : ZMod m')) * t) *
    ∏ j : Fin w, ((1 : ℂ) + ZMod.stdAddChar (t * ((Usw : ZMod m') * (((g89 ^ j.1 : (ZMod m')ˣ) : ZMod m'))))) / 2
  have hμHat_zero : μHat 0 = 1 := by
    have hF0 : blockFourier k B m' 0 = 1 := by
      unfold blockFourier expSum
      simp only [zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hne : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hAcard_pos.ne'
      exact inv_mul_cancel₀ hne
    dsimp only [μHat]
    simp only [zero_mul, mul_zero, AddChar.map_zero_eq_one, hF0, one_mul, mul_one]
    simp
  have hμHat_norm : ∀ t : ZMod m', ‖μHat t‖ = μNorm (i, u) t := by
    intro t
    dsimp only [μHat, μNorm]
    simp only [norm_mul, AddChar.norm_apply, one_mul, norm_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [norm_div, Complex.norm_ofNat]
    unfold switchPhase
    congr 2; ring
  have hinv_eq : ∑ t : ZMod m', (ZMod.stdAddChar (-(t * r')) : ℂ) * μHat t =
      (((A.card : ℂ) ^ 3 * (2 : ℂ) ^ w)⁻¹) *
        ∑ S₁ ∈ A, ∑ S₂ ∈ A, ∑ S₃ ∈ A, ∑ e : Fin w → Bool,
          ∑ t : ZMod m', (ZMod.stdAddChar (t * ((cycQ 3 (wordOf i u S₁ S₂ S₃ e) : ZMod m') - r')) : ℂ) := by
    have hexp_t : ∀ t : ZMod m',
        (ZMod.stdAddChar (-(t * r')) : ℂ) * μHat t =
        (((A.card : ℂ) ^ 3 * (2 : ℂ) ^ w)⁻¹) *
          ∑ S₁ ∈ A, ∑ S₂ ∈ A, ∑ S₃ ∈ A, ∑ e : Fin w → Bool,
            (ZMod.stdAddChar (t * ((cycQ 3 (wordOf i u S₁ S₂ S₃ e) : ZMod m') - r')) : ℂ) := by
      intro t
      have hsw_prod : ∏ j : Fin w,
          ((1 : ℂ) + ZMod.stdAddChar (t * ((Usw : ZMod m') * (((g89 ^ j.1 : (ZMod m')ˣ) : ZMod m'))))) / 2 =
          ((2 : ℂ) ^ w)⁻¹ * ∑ e : Fin w → Bool,
            ZMod.stdAddChar (t * ∑ j : Fin w, if e j then (Usw : ZMod m') * (((g89 ^ j.1 : (ZMod m')ˣ) : ZMod m')) else 0) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_eq_inv_mul]
        congr 1
        have hfp := Fintype.prod_sum (fun (j : Fin w) (b : Bool) =>
          if b then (ZMod.stdAddChar (t * ((Usw : ZMod m') * (((g89 ^ j.1 : (ZMod m')ˣ) : ZMod m')))) : ℂ) else 1)
        have hL : ∀ j : Fin w,
            ∑ b : Bool, (if b then (ZMod.stdAddChar (t * ((Usw : ZMod m') * (((g89 ^ j.1 : (ZMod m')ˣ) : ZMod m')))) : ℂ) else 1) =
            (1 : ℂ) + ZMod.stdAddChar (t * ((Usw : ZMod m') * (((g89 ^ j.1 : (ZMod m')ˣ) : ZMod m')))) := by
          intro j; simp [add_comm]
        simp_rw [← hL]
        rw [hfp]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        have hsum_prod : ∀ (s : Finset (Fin w)) (f : Fin w → ZMod m'),
            (ZMod.stdAddChar (∑ j ∈ s, f j) : ℂ) = ∏ j ∈ s, (ZMod.stdAddChar (f j) : ℂ) := by
          intro s f
          induction s using Finset.induction_on with
          | empty => simp [AddChar.map_zero_eq_one]
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
        rw [hsum_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        cases e j <;> simp [AddChar.map_zero_eq_one]
      have hinv_alg : (((A.card : ℂ) ^ 3 * (2 : ℂ) ^ w)⁻¹) =
          (A.card : ℂ)⁻¹ * (A.card : ℂ)⁻¹ * (A.card : ℂ)⁻¹ * ((2 : ℂ) ^ w)⁻¹ := by
        rw [mul_inv, ← inv_pow]; ring
      dsimp only [μHat]
      rw [hsw_prod]
      unfold blockFourier expSum
      set c₀ : ℂ := (ZMod.stdAddChar (-(t * r')) : ℂ)
      set c₁ : ℂ := (ZMod.stdAddChar (t * C_iu) : ℂ)
      set P₁ : ℂ := ∑ S₁ ∈ A, (ZMod.stdAddChar ((U₁ : ZMod m') * t * (cycQ 3 (compOfSubset k S₁) : ZMod m')) : ℂ)
      set P₂ : ℂ := ∑ S₂ ∈ A, (ZMod.stdAddChar ((U₂ : ZMod m') * t * (cycQ 3 (compOfSubset k S₂) : ZMod m')) : ℂ)
      set P₃ : ℂ := ∑ S₃ ∈ A, (ZMod.stdAddChar ((U₃ : ZMod m') * (((u2 ^ u.1 * (u3 ^ i.1)⁻¹ : (ZMod m')ˣ) : ZMod m')) * t * (cycQ 3 (compOfSubset k S₃) : ZMod m')) : ℂ)
      set P₄ : ℂ := ∑ e : Fin w → Bool, (ZMod.stdAddChar (t * ∑ j : Fin w, if e j then (Usw : ZMod m') * (((g89 ^ j.1 : (ZMod m')ˣ) : ZMod m')) else 0) : ℂ)
      have hfactor :
          c₀ * (c₁ * ((A.card : ℂ)⁻¹ * P₁) * ((A.card : ℂ)⁻¹ * P₂) * ((A.card : ℂ)⁻¹ * P₃) * (((2 : ℂ) ^ w)⁻¹ * P₄)) =
          (((A.card : ℂ) ^ 3 * (2 : ℂ) ^ w)⁻¹) * (P₁ * (P₂ * (P₃ * (P₄ * (c₀ * c₁))))) := by
        rw [hinv_alg]; ring
      rw [hfactor]; congr 1
      dsimp only [P₁]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
      dsimp only [P₂]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S₂ hS₂ => ?_
      dsimp only [P₃]
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S₃ hS₃ => ?_
      dsimp only [P₄]
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [c₀, c₁]
      rw [hC_iu e hS₁ hS₂ hS₃]
      simp only [← AddChar.map_add_eq_mul]
      congr 1; ring
    simp_rw [hexp_t]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S₃ _ => ?_
    exact Finset.sum_comm
  have hex_rep : ∃ S₁ ∈ A, ∃ S₂ ∈ A, ∃ S₃ ∈ A, ∃ e : Fin w → Bool,
      (cycQ 3 (wordOf i u S₁ S₂ S₃ e) : ZMod m') = r' := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ t : ZMod m', (ZMod.stdAddChar (-(t * r')) : ℂ) * μHat t = 0 := by
      rw [hinv_eq]
      have hinner0 : ∀ S₁ ∈ A, ∀ S₂ ∈ A, ∀ S₃ ∈ A, ∀ e : Fin w → Bool,
          ∑ t : ZMod m', (ZMod.stdAddChar (t * ((cycQ 3 (wordOf i u S₁ S₂ S₃ e) : ZMod m') - r')) : ℂ) = 0 := by
        intro S₁ hS₁ S₂ hS₂ S₃ hS₃ e
        have hne : (cycQ 3 (wordOf i u S₁ S₂ S₃ e) : ZMod m') - r' ≠ 0 :=
          sub_ne_zero.mpr (hnone S₁ hS₁ S₂ hS₂ S₃ hS₃ e)
        have := AddChar.sum_mulShift ((cycQ 3 (wordOf i u S₁ S₂ S₃ e) : ZMod m') - r')
          (ZMod.isPrimitive_stdAddChar m')
        simp only [hne, ↓reduceIte] at this
        simpa [mul_comm] using this
      simp only [Finset.sum_eq_zero (fun S₁ hS₁ => Finset.sum_eq_zero fun S₂ hS₂ =>
        Finset.sum_eq_zero fun S₃ hS₃ => Finset.sum_eq_zero fun e _ => hinner0 S₁ hS₁ S₂ hS₂ S₃ hS₃ e),
        mul_zero]
    have hsplit0 := Finset.add_sum_erase (Finset.univ : Finset (ZMod m'))
      (fun t => (ZMod.stdAddChar (-(t * r')) : ℂ) * μHat t) (Finset.mem_univ (0 : ZMod m'))
    rw [hzero, zero_mul, neg_zero, AddChar.map_zero_eq_one, hμHat_zero, one_mul] at hsplit0
    have heq1 : (1 : ℂ) = - ∑ t ∈ Finset.univ.erase (0 : ZMod m'),
        (ZMod.stdAddChar (-(t * r')) : ℂ) * μHat t := eq_neg_of_add_eq_zero_left hsplit0
    have hnorm1 : (1 : ℝ) ≤ ∑ t ∈ Finset.univ.erase (0 : ZMod m'), μNorm (i, u) t := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        _ = ‖- ∑ t ∈ Finset.univ.erase (0 : ZMod m'), (ZMod.stdAddChar (-(t * r')) : ℂ) * μHat t‖ := by rw [heq1]
        _ = ‖∑ t ∈ Finset.univ.erase (0 : ZMod m'), (ZMod.stdAddChar (-(t * r')) : ℂ) * μHat t‖ := norm_neg _
        _ ≤ ∑ t ∈ Finset.univ.erase (0 : ZMod m'), ‖(ZMod.stdAddChar (-(t * r')) : ℂ) * μHat t‖ := norm_sum_le _ _
        _ = ∑ t ∈ Finset.univ.erase (0 : ZMod m'), μNorm (i, u) t := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [norm_mul, AddChar.norm_apply, one_mul, hμHat_norm]
    linarith
  obtain ⟨S₁, hS₁, S₂, hS₂, S₃, hS₃, e, hQ⟩ := hex_rep
  exact ⟨i, u, S₁, S₂, S₃, e, hS₁, hS₂, hS₃, hQ⟩

set_option maxHeartbeats 2400000 in
/-- **Stage 3D (Exponential-Modulus Covering Theorem with Strict Raney & Cyclic-Lag Dispersion):**
For every `η > 0`, there exist `K₀ : ℕ` and `c_η > 0` such that for EVERY `K ≥ K₀`, EVERY
modulus `m ≥ 1` with `Nat.Coprime m 6` and `Real.logb 2 m ≤ ((2 / 3) * (Real.logb 2 3 - 1) - η) * K`,
and EVERY target residue `r : ZMod m`, there exists a word `a : List ℕ` that is:
- in the ceiling corridor (`IsCorridorWord K a`),
- strictly Raney (`IsStrictRaney a`),
- `c_η`-dispersed (`IsDispersed c_η a`, hence also `IsPrimitiveWord a`), and
- represents `r` modulo `m`: `(cycQ 3 a : ZMod m) = r`. -/
theorem exponential_modulus_covering_theorem (η : ℝ) (hη : 0 < η) :
    ∃ K₀ : ℕ, ∃ c_η : ℝ, 0 < c_η ∧
      ∀ K : ℕ, K₀ ≤ K →
      ∀ (m : ℕ) [NeZero m], Nat.Coprime m 6 →
        Real.logb 2 (m : ℝ) ≤ ((2 / 3 : ℝ) * (Real.logb 2 3 - 1) - η) * (K : ℝ) →
        ∀ r : ZMod m,
          ∃ a : List ℕ,
            IsCorridorWord K a ∧ IsStrictRaney a ∧ IsPrimitiveWord a ∧
            IsDispersed c_η a ∧ (cycQ 3 a : ZMod m) = r := by
  -- WLOG shrink η to `η' := min η (1 / 20)` so `(2/3)(log₂ 3 - 1) - η' > 1/3`!
  have hlog3_gt : (158 / 100 : ℝ) < Real.logb 2 3 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.logb, lt_div_iff₀ hlog2]
    have hpow : (2 : ℝ) ^ 158 < (3 : ℝ) ^ 100 := by norm_num
    have h1 := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1; linarith
  have hlog3_lt : Real.logb 2 3 < (159 / 100 : ℝ) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.logb, div_lt_iff₀ hlog2]
    have hpow : (3 : ℝ) ^ 100 < (2 : ℝ) ^ 159 := by norm_num
    have h1 := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1; linarith
  set η' : ℝ := min η (1 / 20 : ℝ) with hη'_def
  have hη'_pos : 0 < η' := lt_min hη (by norm_num)
  have hη'_le : η' ≤ η := min_le_left _ _
  have hη'_small : η' ≤ 1 / 20 := min_le_right _ _
  set α : ℝ := Real.logb 2 3 - 1
  have hα_lo : (58 / 100 : ℝ) < α := by dsimp only [α]; linarith
  have hα_hi : α < (59 / 100 : ℝ) := by dsimp only [α]; linarith
  set β_exp : ℝ := (2 / 3 : ℝ) * α - η'
  have hβ_pos : (3 / 10 : ℝ) < β_exp := by dsimp only [β_exp]; linarith
  -- Choose constant `B ≥ 6` such that `36 * (B + 2) / 2^B < η' / 100` (so big parts in a₁,a₂,a₃ are `< L_M / 4`)!
  have hB_exists : ∃ B : ℕ, 6 ≤ B ∧ (72 * (B + 2 : ℝ)) / (2 : ℝ) ^ B < η' / 100 := by
    have hlim : Tendsto (fun B : ℕ => (72 * ((B : ℝ) + 2)) / (2 : ℝ) ^ B) atTop (nhds 0) := by
      have h1 : Tendsto (fun B : ℕ => ((B : ℝ) + 2) * ((1 / 2 : ℝ) ^ B)) atTop (nhds 0) := by
        have ht1 : Tendsto (fun B : ℕ => (B : ℝ) * ((1 / 2 : ℝ) ^ B)) atTop (nhds 0) := by
          have := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
          simpa [div_eq_mul_inv, one_div, inv_pow] using this
        have ht2 : Tendsto (fun B : ℕ => (2 : ℝ) * ((1 / 2 : ℝ) ^ B)) atTop (nhds 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
        simpa [add_mul] using ht1.add ht2
      have h2 := h1.const_mul 72
      simp only [mul_zero] at h2
      refine h2.congr fun B => by rw [one_div_pow, div_eq_mul_inv]; ring
    have hev := hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η' / 100))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨B₀, hB₀⟩ := hev
    exact ⟨max B₀ 6, le_max_right _ _, hB₀ _ (le_max_left _ _)⟩
  obtain ⟨B, hB6, hB_small⟩ := hB_exists
  obtain ⟨K_th, hK_th⟩ := stage23_fourier_tails_small
  -- Set dispersion constant `c_η := η' / (128 * (B + 2))`
  set c_η : ℝ := η' / (128 * (B + 2 : ℝ))
  have hcη_pos : 0 < c_η := by positivity
  -- Pick `K₀` large enough so all asymptotic margins (`o(K)` vs `η' * K`, `L_M ≥ 200`, `k ≥ K_th`) hold!
  have hsublin : Tendsto (fun K : ℕ => ((K : ℝ) ^ (19 / 20 : ℝ)) / (K : ℝ)) atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    dsimp only [Function.comp_apply]
    rw [show (-(1 / 20 : ℝ)) = (19 / 20 : ℝ) - 1 by norm_num, Real.rpow_sub hKpos, Real.rpow_one]
  have hevK : ∀ᶠ K : ℕ in atTop,
      ((K : ℝ) ^ (19 / 20 : ℝ)) / (K : ℝ) < η' / 1000 ∧
      (10000 : ℝ) * (B + 2 : ℝ) / η' ≤ (K : ℝ) ∧
      (10 * (K_th : ℝ) + 100) ≤ (K : ℝ) := by
    refine ((hsublin.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η' / 1000))).and
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (10000 * (B + 2 : ℝ) / η')).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (10 * (K_th : ℝ) + 100)))).mono ?_
    intro K ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3⟩
  rw [Filter.eventually_atTop] at hevK
  obtain ⟨K₀, hK₀⟩ := hevK
  refine ⟨max K₀ 10000, c_η, hcη_pos, fun K hK m hm_ne hm6 hm_log r => ?_⟩
  obtain ⟨hsubK, hK_B, hK_th_ge⟩ := hK₀ K (le_trans (le_max_left _ _) hK)
  have hK10000 : 10000 ≤ K := le_trans (le_max_right _ _) hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  -- Choose `k := Nat.ceil (β_exp * K / 2)` so `2k ≥ β_exp * K ≥ log₂ m` (hence `m ≤ 2^(2k)`!),
  -- and `2k ≤ β_exp * K + 2`!
  set k : ℕ := Nat.ceil (β_exp * (K : ℝ) / 2)
  set n : ℕ := 2 * k
  have hk_ge_th : K_th ≤ k := by
    have h1 : β_exp * (K : ℝ) / 2 ≤ (k : ℝ) := Nat.le_ceil _
    have h2 : (K_th : ℝ) ≤ (k : ℝ) := by nlinarith
    exact_mod_cast h2
  have hk1 : 1 ≤ k := by
    have h1 : β_exp * (K : ℝ) / 2 ≤ (k : ℝ) := Nat.le_ceil _
    have h2 : (1 : ℝ) ≤ (k : ℝ) := by nlinarith
    exact_mod_cast h2
  have hn_ge_logm : Real.logb 2 (m : ℝ) ≤ (n : ℝ) := by
    have h1 : β_exp * (K : ℝ) / 2 ≤ (k : ℝ) := Nat.le_ceil _
    have h2 : ((2 / 3 : ℝ) * (Real.logb 2 3 - 1) - η) * (K : ℝ) ≤ β_exp * (K : ℝ) := by
      dsimp only [β_exp, α]; nlinarith
    have hn_eq : (n : ℝ) = 2 * (k : ℝ) := by push_cast [n]; ring
    linarith
  have hm_le_2n : m ≤ 2 ^ n := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog : Real.log (m : ℝ) ≤ (n : ℝ) * Real.log 2 := by
      rw [Real.logb, div_le_iff₀ hlog2] at hn_ge_logm
      exact hn_ge_logm
    have hexp : (m : ℝ) ≤ (2 : ℝ) ^ n := by
      rw [← Real.exp_log hm_pos, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr (by linarith)
    exact_mod_cast hexp
  -- Pad `m` by powers of `5` to `m'` with `m ∣ m'`, `Coprime m' 6`, `m' ≤ 2^n < 8 * m'`!
  obtain ⟨m', hm_dvd, hm'6, hm'_le, hm'_gt⟩ :=
    exists_coprime6_pad_mod (Nat.pos_of_ne_zero (NeZero.ne m)) hm6 hm_le_2n
  have hm'_pos : 0 < m' := by
    by_contra h0; have : m' = 0 := by omega
    rw [this, mul_zero] at hm'_gt; omega
  have : NeZero m' := ⟨hm'_pos.ne'⟩
  -- Pull stage 2/3 parameters from `stage23_fourier_tails_small` at `k`
  obtain ⟨hh1, hL01, h69, htail1, htail2⟩ := hK_th k hk_ge_th
  set h : ℕ := Nat.floor (((n : ℝ) ^ (9 / 10 : ℝ)) / 4)
  set L₀ : ℕ := Nat.ceil ((n : ℝ) ^ (9 / 10 : ℝ)) + 2
  set w : ℕ := Nat.ceil ((n : ℝ) ^ (19 / 20 : ℝ))
  -- Bounds on `n, k, w, h` in terms of `K`
  have hn_le_K : (n : ℝ) ≤ (K : ℝ) := by
    have hceil : (k : ℝ) < β_exp * (K : ℝ) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hn_eq : (n : ℝ) = 2 * (k : ℝ) := by push_cast [n]; ring
    have hβ_lt : β_exp < 4 / 10 := by dsimp only [β_exp]; linarith
    have : (10000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK10000
    nlinarith
  have hw_le : (w : ℝ) ≤ η' / 1000 * (K : ℝ) + 1 := by
    have h1 : (w : ℝ) < (n : ℝ) ^ (19 / 20 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (n : ℝ) ^ (19 / 20 : ℝ) ≤ (K : ℝ) ^ (19 / 20 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hn_le_K (by norm_num)
    have h3 : (K : ℝ) ^ (19 / 20 : ℝ) < η' / 1000 * (K : ℝ) := by
      rwa [div_lt_iff₀ hKpos] at hsubK
    linarith
  have hh_le : (h : ℝ) ≤ (w : ℝ) := by
    have h1 : (h : ℝ) ≤ (n : ℝ) ^ (9 / 10 : ℝ) / 4 := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) ^ (9 / 10 : ℝ) ≤ (n : ℝ) ^ (19 / 20 : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have h3 : (n : ℝ) ^ (19 / 20 : ℝ) ≤ (w : ℝ) := Nat.le_ceil _
    have h4 : (0 : ℝ) ≤ (n : ℝ) ^ (9 / 10 : ℝ) := by positivity
    linarith
  -- Construct marker of length `L_M := Nat.floor (η' * K / (4 * (B + 2)))` (≥ 200)!
  set L_M : ℕ := Nat.floor (η' * (K : ℝ) / (4 * (B + 2 : ℝ)))
  have hLM_ge200 : 200 ≤ L_M := by
    have h1 : η' * (K : ℝ) / (4 * (B + 2 : ℝ)) - 1 < (L_M : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (2500 : ℝ) ≤ η' * (K : ℝ) / (4 * (B + 2 : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      rw [div_le_iff₀ hη'_pos] at hK_B
      linarith
    have h3 : (200 : ℝ) ≤ (L_M : ℝ) := by linarith
    exact_mod_cast h3
  have hLM_ge_eta : η' * (K : ℝ) / (8 * (B + 2 : ℝ)) ≤ (L_M : ℝ) := by
    have h1 : η' * (K : ℝ) / (4 * (B + 2 : ℝ)) - 1 < (L_M : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (2500 : ℝ) ≤ η' * (K : ℝ) / (4 * (B + 2 : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      rw [div_le_iff₀ hη'_pos] at hK_B
      linarith
    have h3 : η' * (K : ℝ) / (8 * (B + 2 : ℝ)) = (1 / 2 : ℝ) * (η' * (K : ℝ) / (4 * (B + 2 : ℝ))) := by
      have hBpos : (0 : ℝ) < (B + 2 : ℝ) := by positivity
      field_simp [hBpos.ne']
      ring
    linarith
  have hLM_le : (L_M : ℝ) ≤ η' * (K : ℝ) / (4 * (B + 2 : ℝ)) := Nat.floor_le (by positivity)
  obtain ⟨pat, hpat⟩ := exists_dispersed_binary_pattern hLM_ge200
  let marker : List ℕ := (List.finRange L_M).map fun j => if pat j then B + 2 else B + 1
  have hM_len : marker.length = L_M := by simp [marker]
  have hM_mem : ∀ x ∈ marker, B + 1 ≤ x ∧ x ≤ B + 2 := by
    intro x hx
    simp only [marker, List.mem_map] at hx
    obtain ⟨j, _, rfl⟩ := hx
    cases pat j <;> simp
  have hM_sum_bounds : L_M * (B + 1) ≤ marker.sum ∧ marker.sum ≤ L_M * (B + 2) := by
    have h1 : ∀ l : List ℕ, (∀ x ∈ l, B + 1 ≤ x ∧ x ≤ B + 2) →
        l.length * (B + 1) ≤ l.sum ∧ l.sum ≤ l.length * (B + 2) := by
      intro l hl
      induction l with
      | nil => simp
      | cons x t ih =>
        have hx := hl x (by simp)
        have ht := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        simp only [List.length_cons, List.sum_cons]
        constructor <;> nlinarith
    simpa [hM_len] using h1 marker hM_mem
  -- Compute remaining excess `E_pad` and allocate `pad23 = fillWord L_pad S_pad` with letters in `{2, 3}`!
  set S_tot : ℕ := ceilS K
  have hS_bounds := ceilS_div_gt_logb2_3 (show 1 ≤ K by omega)
  have hS_gt : (K : ℝ) * Real.logb 2 3 < (S_tot : ℝ) := by
    have := (lt_div_iff₀ hKpos).mp hS_bounds.1
    linarith
  have hS_lt : (S_tot : ℝ) < (K : ℝ) * Real.logb 2 3 + 1 := hS_bounds.2
  have hS_lt_2K : S_tot < 2 * K := by
    have : (S_tot : ℝ) < 2 * (K : ℝ) := by
      have : (10000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK10000
      nlinarith
    exact_mod_cast this
  -- Remaining excess after `a₁, a₂, a₃` (excess `3k`), `switches` (excess `w`), `spacer+absorber` (excess `5h`), `marker` (excess `marker.sum - L_M`)
  have h3k_le : (3 * k : ℝ) ≤ (α - (3 / 2 : ℝ) * η') * (K : ℝ) + 3 := by
    have hceil : (k : ℝ) < β_exp * (K : ℝ) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    dsimp only [β_exp] at hceil; linarith
  have hE_marker_le : ((marker.sum - L_M : ℕ) : ℝ) ≤ (η' / 4 : ℝ) * (K : ℝ) := by
    have h1 : marker.sum - L_M ≤ L_M * (B + 1) := by
      have hmul : L_M * (B + 2) = L_M * (B + 1) + L_M := by ring
      omega
    have h2 : ((marker.sum - L_M : ℕ) : ℝ) ≤ (L_M : ℝ) * (B + 1 : ℝ) := by exact_mod_cast h1
    have h3 : (L_M : ℝ) * (B + 2 : ℝ) ≤ (η' / 4 : ℝ) * (K : ℝ) := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (B + 2 : ℝ))).mp hLM_le
      linarith
    have hLM_nn : (0 : ℝ) ≤ (L_M : ℝ) := Nat.cast_nonneg _
    nlinarith
  set E_used : ℕ := 3 * k + w + 5 * h + (marker.sum - L_M)
  have hE_pad_ge : (η' : ℝ) * (K : ℝ) ≤ ((S_tot - K : ℕ) : ℝ) - (E_used : ℝ) := by
    have hSK : α * (K : ℝ) < ((S_tot - K : ℕ) : ℝ) := by
      have hgt : K < S_tot := ceilS_gt (by omega)
      rw [Nat.cast_sub hgt.le]
      dsimp only [α]; linarith
    have hEusedR : (E_used : ℝ) = (3 * k : ℝ) + (w : ℝ) + 5 * (h : ℝ) + ((marker.sum - L_M : ℕ) : ℝ) := by
      dsimp only [E_used]; push_cast; ring
    have h10000 : (10000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK10000
    have hK_eta : (10000 : ℝ) ≤ η' * (K : ℝ) := by
      have := (div_le_iff₀ hη'_pos).mp hK_B
      have hB8 : (8 : ℝ) ≤ (B + 2 : ℝ) := by have : 6 ≤ B := hB6; exact_mod_cast (by omega : 8 ≤ B + 2)
      nlinarith
    nlinarith
  set E_pad : ℕ := (S_tot - K) - E_used
  have hE_pad_pos : 100 ≤ E_pad := by
    have h1 : (100 : ℝ) ≤ (E_pad : ℝ) := by
      have hSK_ge : E_used ≤ S_tot - K := by
        have hgt : K < S_tot := ceilS_gt (by omega)
        have hR : (E_used : ℝ) ≤ ((S_tot - K : ℕ) : ℝ) := by
          have : (0 : ℝ) ≤ η' * (K : ℝ) := by positivity
          linarith
        exact_mod_cast hR
      dsimp only [E_pad]
      rw [Nat.cast_sub hSK_ge]
      have hK_eta : (10000 : ℝ) ≤ η' * (K : ℝ) := by
        have := (div_le_iff₀ hη'_pos).mp hK_B
        have hB8 : (8 : ℝ) ≤ (B + 2 : ℝ) := by exact_mod_cast (by omega : 8 ≤ B + 2)
        nlinarith
      linarith
    exact_mod_cast h1
  -- Set `L_pad := (2 * E_pad) / 3` and `S_pad := L_pad + E_pad` so `2 * L_pad ≤ S_pad < 3 * L_pad` (all letters in `{2, 3}`!)
  set L_pad : ℕ := (2 * E_pad) / 3
  set S_pad : ℕ := L_pad + E_pad
  have hL_pad_pos : 1 ≤ L_pad := by omega
  let pad23 : List ℕ := fillWord L_pad S_pad
  have hpad_len : pad23.length = L_pad := fillWord_length hL_pad_pos
  have hpad_sum : pad23.sum = S_pad := fillWord_sum hL_pad_pos
  have hpad_mem : ∀ x ∈ pad23, 2 ≤ x ∧ x ≤ 3 := by
    intro x hx
    have hb := fillWord_mem_bounds hx
    have hq : S_pad / L_pad = 2 := by
      have h1 : 2 * L_pad ≤ S_pad := by omega
      have h2 : S_pad < 3 * L_pad := by omega
      exact Nat.div_eq_of_lt_le h1 h2
    omega
  -- Compute `L_ones = K - (3k + 2w + 3h + L_pad + L_M)` and split into 3 equal-ish runs `L₁, L₂, L₃`!
  have hE_pad_le : (E_pad : ℝ) ≤ (3 / 2 : ℝ) * η' * (K : ℝ) + 4 := by
    have hSK_le : ((S_tot - K : ℕ) : ℝ) < α * (K : ℝ) + 1 := by
      have hgt : K < S_tot := ceilS_gt (by omega)
      rw [Nat.cast_sub hgt.le]
      dsimp only [α]; linarith
    have h3k_ge : (α - (3 / 2 : ℝ) * η') * (K : ℝ) ≤ (3 * k : ℝ) := by
      have h1 : β_exp * (K : ℝ) / 2 ≤ (k : ℝ) := Nat.le_ceil _
      dsimp only [β_exp] at h1; linarith
    have hSK_ge : E_used ≤ S_tot - K := by
      have : (E_used : ℝ) ≤ ((S_tot - K : ℕ) : ℝ) := by
        have : (0 : ℝ) ≤ η' * (K : ℝ) := by positivity
        linarith
      exact_mod_cast this
    dsimp only [E_pad]
    rw [Nat.cast_sub hSK_ge]
    have hEused_ge : (3 * k : ℝ) ≤ (E_used : ℝ) := by
      have : 3 * k ≤ E_used := by omega
      exact_mod_cast this
    linarith
  have hL_ones_ge : (1 - α + (1 / 4 : ℝ) * η') * (K : ℝ) ≤
      (K : ℝ) - ((3 * k + 2 * w + 3 * h + L_pad + L_M : ℕ) : ℝ) := by
    have hLpad_le : (L_pad : ℝ) ≤ (2 / 3 : ℝ) * (E_pad : ℝ) := by
      have : 3 * L_pad ≤ 2 * E_pad := Nat.mul_div_le (2 * E_pad) 3
      have hR : 3 * (L_pad : ℝ) ≤ 2 * (E_pad : ℝ) := by exact_mod_cast this
      linarith
    have hLM_le' : (L_M : ℝ) ≤ (η' / 32 : ℝ) * (K : ℝ) := by
      have hB8 : (8 : ℝ) ≤ (B + 2 : ℝ) := by exact_mod_cast (by omega : 8 ≤ B + 2)
      have h1 : (L_M : ℝ) * (4 * (B + 2 : ℝ)) ≤ η' * (K : ℝ) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (B + 2 : ℝ))).mp hLM_le
      have hnn : (0 : ℝ) ≤ (L_M : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hK_eta : (10000 : ℝ) ≤ η' * (K : ℝ) := by
      have := (div_le_iff₀ hη'_pos).mp hK_B
      have hB8 : (8 : ℝ) ≤ (B + 2 : ℝ) := by exact_mod_cast (by omega : 8 ≤ B + 2)
      nlinarith
    push_cast
    nlinarith
  have hlen_fit : 3 * k + 2 * w + 3 * h + L_pad + L_M ≤ K := by
    have h1 : (0 : ℝ) ≤ (1 - α + (1 / 4 : ℝ) * η') * (K : ℝ) := by nlinarith
    have hR : ((3 * k + 2 * w + 3 * h + L_pad + L_M : ℕ) : ℝ) ≤ (K : ℝ) := by linarith
    exact_mod_cast hR
  set L_ones : ℕ := K - (3 * k + 2 * w + 3 * h + L_pad + L_M)
  set L₁ : ℕ := L_ones / 3
  set L₂ : ℕ := L_ones / 3
  set L₃ : ℕ := L_ones - L₁ - L₂
  have hL123 : L₁ + L₂ + L₃ = L_ones := by omega
  -- Define the word assembly map for `(S₁, S₂, S₃, e)` at spacer `(i, u) : Fin h × Fin h`!
  let wordOf : Fin h → Fin h → Finset ℕ → Finset ℕ → Finset ℕ → (Fin w → Bool) → List ℕ :=
    assembledWord k w h L₁ L₂ L₃ pad23 marker
  -- Side bounds for the extracted structural lemmas
  have hL1_margin : (k : ℝ) * (2 - Real.logb 2 3) + 15 + 10 * (w : ℝ) + 10 * (h : ℝ) <
      (L₁ : ℝ) * (Real.logb 2 3 - 1) := by
    have hL1_ge : (1 - α + (1 / 4 : ℝ) * η') * (K : ℝ) / 3 - 1 ≤ (L₁ : ℝ) := by
      have hdiv : (L_ones : ℝ) / 3 - 1 < (L₁ : ℝ) := by
        have hdm := Nat.div_add_mod L_ones 3
        have hmod : L_ones % 3 < 3 := Nat.mod_lt L_ones (by decide)
        have hR1 : 3 * (L₁ : ℝ) + ((L_ones % 3 : ℕ) : ℝ) = (L_ones : ℝ) := by exact_mod_cast hdm
        have hR2 : ((L_ones % 3 : ℕ) : ℝ) < 3 := by exact_mod_cast hmod
        linarith
      have hLo : (1 - α + (1 / 4 : ℝ) * η') * (K : ℝ) ≤ (L_ones : ℝ) := by
        dsimp only [L_ones]; rw [Nat.cast_sub hlen_fit]; exact hL_ones_ge
      linarith
    have hk_le : (k : ℝ) ≤ (α / 3 - η' / 2) * (K : ℝ) + 1 := by
      have hceil : (k : ℝ) < β_exp * (K : ℝ) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      dsimp only [β_exp] at hceil; linarith
    have h2sub : 2 - Real.logb 2 3 = 1 - α := by dsimp only [α]; ring
    rw [h2sub, show Real.logb 2 3 - 1 = α from rfl]
    have hK_eta : (10000 : ℝ) ≤ η' * (K : ℝ) := by
      have h1 := (div_le_iff₀ hη'_pos).mp hK_B
      have hB8 : (8 : ℝ) ≤ (B + 2 : ℝ) := by exact_mod_cast (by omega : 8 ≤ B + 2)
      nlinarith only [h1, hB8]
    have hL1_α : ((1 - α + (1 / 4 : ℝ) * η') * (K : ℝ) / 3 - 1) * α ≤ (L₁ : ℝ) * α :=
      mul_le_mul_of_nonneg_right hL1_ge (by linarith only [hα_lo])
    have hk_1α : (k : ℝ) * (1 - α) ≤ ((α / 3 - η' / 2) * (K : ℝ) + 1) * (1 - α) :=
      mul_le_mul_of_nonneg_right hk_le (by linarith only [hα_hi])
    nlinarith only [hL1_α, hk_1α, hK_eta, hα_lo, hα_hi, hw_le, hh_le, hη'_small]
  have hLM_le_K2 : 2 * L_M ≤ K := by
    have : (2 * L_M : ℝ) ≤ (K : ℝ) := by
      have hB8 : (8 : ℝ) ≤ (B + 2 : ℝ) := by exact_mod_cast (by omega : 8 ≤ B + 2)
      have h1 : (L_M : ℝ) * (4 * (B + 2 : ℝ)) ≤ η' * (K : ℝ) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (B + 2 : ℝ))).mp hLM_le
      have hnn : (0 : ℝ) ≤ (L_M : ℝ) := Nat.cast_nonneg _
      have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
      nlinarith only [hB8, h1, hnn, hη'_small, hKnn]
    exact_mod_cast this
  have hLM_div16 : c_η * (K : ℝ) ≤ ((L_M / 16 : ℕ) : ℝ) := by
    have h1 : (L_M : ℝ) / 16 - 1 < ((L_M / 16 : ℕ) : ℝ) := by
      have hdm := Nat.div_add_mod L_M 16
      have hmod : L_M % 16 < 16 := Nat.mod_lt L_M (by decide)
      have hR1 : 16 * ((L_M / 16 : ℕ) : ℝ) + ((L_M % 16 : ℕ) : ℝ) = (L_M : ℝ) := by exact_mod_cast hdm
      have hR2 : ((L_M % 16 : ℕ) : ℝ) < 16 := by exact_mod_cast hmod
      linarith
    have hLM_5 : η' * (K : ℝ) / (5 * (B + 2 : ℝ)) ≤ (L_M : ℝ) := by
      have h1' : η' * (K : ℝ) / (4 * (B + 2 : ℝ)) - 1 < (L_M : ℝ) := Nat.sub_one_lt_floor _
      have h2' : (2500 : ℝ) ≤ η' * (K : ℝ) / (4 * (B + 2 : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; rw [div_le_iff₀ hη'_pos] at hK_B; linarith
      have h3' : η' * (K : ℝ) / (5 * (B + 2 : ℝ)) = (4 / 5 : ℝ) * (η' * (K : ℝ) / (4 * (B + 2 : ℝ))) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
      linarith
    have h2' : (2000 : ℝ) ≤ η' * (K : ℝ) / (5 * (B + 2 : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; rw [div_le_iff₀ hη'_pos] at hK_B; linarith
    have hcK : c_η * (K : ℝ) = (5 / 128 : ℝ) * (η' * (K : ℝ) / (5 * (B + 2 : ℝ))) := by
      dsimp only [c_η]; simp only [div_eq_mul_inv, mul_inv]; ring
    linarith
  have hbig_bound : ∀ S₁ ∈ goodBlockSet k B, ∀ S₂ ∈ goodBlockSet k B, ∀ S₃ ∈ goodBlockSet k B,
      bigPartCount k B S₁ + bigPartCount k B S₂ + bigPartCount k B S₃ ≤ L_M / 4 := by
    intro S₁ hS₁ S₂ hS₂ S₃ hS₃
    have hb1 : (bigPartCount k B S₁ : ℝ) ≤ 3 + 12 * (k : ℝ) / (2 : ℝ) ^ B := (Finset.mem_filter.mp hS₁).2.2
    have hb2 : (bigPartCount k B S₂ : ℝ) ≤ 3 + 12 * (k : ℝ) / (2 : ℝ) ^ B := (Finset.mem_filter.mp hS₂).2.2
    have hb3 : (bigPartCount k B S₃ : ℝ) ≤ 3 + 12 * (k : ℝ) / (2 : ℝ) ^ B := (Finset.mem_filter.mp hS₃).2.2
    have hk_leK : (k : ℝ) ≤ (K : ℝ) / 2 := by
      have : (n : ℝ) = 2 * (k : ℝ) := by push_cast [n]; ring
      linarith
    have hboundR : ((bigPartCount k B S₁ + bigPartCount k B S₂ + bigPartCount k B S₃ : ℕ) : ℝ) ≤
        (L_M / 4 : ℕ) := by
      have hdiv_le : 12 * (k : ℝ) / (2 : ℝ) ^ B ≤ 6 * (K : ℝ) / (2 : ℝ) ^ B := by
        have h12 : 12 * (k : ℝ) ≤ 6 * (K : ℝ) := by linarith
        exact div_le_div_of_nonneg_right h12 (by positivity)
      have h1 : ((bigPartCount k B S₁ + bigPartCount k B S₂ + bigPartCount k B S₃ : ℕ) : ℝ) ≤
          9 + 18 * (K : ℝ) / (2 : ℝ) ^ B := by
        push_cast
        have h36 : 3 * (6 * (K : ℝ) / (2 : ℝ) ^ B) = 18 * (K : ℝ) / (2 : ℝ) ^ B := by ring
        linarith only [hb1, hb2, hb3, hdiv_le, h36]
      have h2 : 18 * (K : ℝ) / (2 : ℝ) ^ B < η' * (K : ℝ) / (400 * (B + 2 : ℝ)) := by
        have hmul : (72 * (B + 2 : ℝ)) / (2 : ℝ) ^ B * (K : ℝ) < η' / 100 * (K : ℝ) :=
          mul_lt_mul_of_pos_right hB_small hKpos
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 400 * (B + 2 : ℝ))]
        have : 18 * (K : ℝ) / (2 : ℝ) ^ B * (400 * (B + 2 : ℝ)) =
            100 * ((72 * (B + 2 : ℝ)) / (2 : ℝ) ^ B * (K : ℝ)) := by ring
        linarith
      have h3 : (L_M : ℝ) / 4 - 1 < ((L_M / 4 : ℕ) : ℝ) := by
        have hdm := Nat.div_add_mod L_M 4
        have hmod : L_M % 4 < 4 := Nat.mod_lt L_M (by decide)
        have hR1 : 4 * ((L_M / 4 : ℕ) : ℝ) + ((L_M % 4 : ℕ) : ℝ) = (L_M : ℝ) := by exact_mod_cast hdm
        have hR2 : ((L_M % 4 : ℕ) : ℝ) < 4 := by exact_mod_cast hmod
        linarith
      have hLM_80 : η' * (K : ℝ) / (400 * (B + 2 : ℝ)) ≤ (L_M : ℝ) / 80 := by
        have h1' : η' * (K : ℝ) / (4 * (B + 2 : ℝ)) - 1 < (L_M : ℝ) := Nat.sub_one_lt_floor _
        have h2' : (2500 : ℝ) ≤ η' * (K : ℝ) / (4 * (B + 2 : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]; rw [div_le_iff₀ hη'_pos] at hK_B; linarith
        have h3' : η' * (K : ℝ) / (400 * (B + 2 : ℝ)) =
            (1 / 100 : ℝ) * (η' * (K : ℝ) / (4 * (B + 2 : ℝ))) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
        linarith only [h1', h2', h3']
      have hLM200R : (200 : ℝ) ≤ (L_M : ℝ) := by exact_mod_cast hLM_ge200
      linarith only [h1, h2, h3, hLM_80, hLM200R]
    exact_mod_cast hboundR
  have hsum_eq : L₁ + 2 * k + L₂ + 2 * k + L₃ + 3 * w + 8 * h + 2 * k + pad23.sum + marker.sum = S_tot := by
    have hSK_ge : E_used ≤ S_tot - K := by
      have : (E_used : ℝ) ≤ ((S_tot - K : ℕ) : ℝ) := by
        have : (0 : ℝ) ≤ η' * (K : ℝ) := by positivity
        linarith
      exact_mod_cast this
    have hgt : K < S_tot := ceilS_gt (by omega)
    have hMge : L_M ≤ marker.sum := by
      have hMb := hM_sum_bounds.1
      have hB0 : 1 ≤ B + 1 := by omega
      have : L_M * 1 ≤ L_M * (B + 1) := Nat.mul_le_mul_left L_M hB0
      omega
    rw [hpad_sum]; omega
  have hword_struct : ∀ (i u : Fin h) {S₁ S₂ S₃ : Finset ℕ} (e : Fin w → Bool),
      S₁ ∈ goodBlockSet k B → S₂ ∈ goodBlockSet k B → S₃ ∈ goodBlockSet k B →
      IsCorridorWord K (wordOf i u S₁ S₂ S₃ e) ∧
      IsStrictRaney (wordOf i u S₁ S₂ S₃ e) ∧
      IsDispersed c_η (wordOf i u S₁ S₂ S₃ e) := by
    intro i u S₁ S₂ S₃ e hS₁ hS₂ hS₃
    have hlen_K : L₁ + k + L₂ + k + L₃ + 2 * w + 3 * h + k + L_pad + L_M = K := by
      dsimp only [L₁, L₂, L₃, L_ones]; omega
    have hcr := assembledWord_corridor_raney hk1 hh1 hpad_len hpad_mem hM_len hM_mem (by omega)
      hlen_K hsum_eq rfl hS_lt_2K hS_gt le_rfl (by omega) hL1_margin (by linarith) (by linarith)
      i u e hS₁ hS₂ hS₃
    have hd := assembledWord_dispersed hk1 hh1 hB6 hpad_len hpad_mem hlen_K hLM_le_K2
      hLM_div16 hbig_bound hpat i u e hS₁ hS₂ hS₃
    exact ⟨hcr.1, hcr.2, hd⟩
  -- **Fourier Inversion on `ZMod m'`:** find `(i, u) : Fin h × Fin h` with `∑_{t ≠ 0} ‖μ̂_{i, u}(t)‖ < 1`!
  set u2 := unit2 m' hm'6
  set u3 := unit3 m' hm'6
  set LA1 : ℕ := L₂ + k + L₃ + 2 * w + 3 * h + k + L_pad + L_M
  set SB1 : ℕ := L₁
  set LA2 : ℕ := L₃ + 2 * w + 3 * h + k + L_pad + L_M
  set SB2 : ℕ := L₁ + 2 * k + L₂
  set LAsw : ℕ := 3 * h + k + L_pad + L_M
  set SBsw : ℕ := L₁ + 2 * k + L₂ + 2 * k + L₃
  set LA3_0 : ℕ := 2 * h + L_pad + L_M
  set SB3_0 : ℕ := L₁ + 2 * k + L₂ + 2 * k + L₃ + 3 * w + 3 * h
  set U₁ : (ZMod m')ˣ := u3 ^ LA1 * u2 ^ SB1
  set U₂ : (ZMod m')ˣ := u3 ^ LA2 * u2 ^ SB2
  set U₃ : (ZMod m')ˣ := u3 ^ LA3_0 * u2 ^ SB3_0
  set Usw : (ZMod m')ˣ := u2 * u3 ^ (2 * (w - 1) + LAsw) * u2 ^ SBsw
  set g89 : (ZMod m')ˣ := u2 ^ 3 * (u3 ^ 2)⁻¹
  have hw1 : 1 ≤ w := by
    have h1 : (0 : ℝ) < (n : ℝ) ^ (19 / 20 : ℝ) := by positivity
    have h2 : (n : ℝ) ^ (19 / 20 : ℝ) ≤ (w : ℝ) := Nat.le_ceil _
    exact_mod_cast (show 0 < w by exact_mod_cast lt_of_lt_of_le h1 h2)
  have hQ_decomp : ∀ (i u : Fin h),
      ∃ C_iu : ZMod m',
      ∀ {S₁ S₂ S₃ : Finset ℕ} (e : Fin w → Bool),
        S₁ ∈ goodBlockSet k B → S₂ ∈ goodBlockSet k B → S₃ ∈ goodBlockSet k B →
        (cycQ 3 (wordOf i u S₁ S₂ S₃ e) : ZMod m') =
          C_iu +
          (U₁ : ZMod m') * (cycQ 3 (compOfSubset k S₁) : ZMod m') +
          (U₂ : ZMod m') * (cycQ 3 (compOfSubset k S₂) : ZMod m') +
          (U₃ : ZMod m') * (((u2 ^ u.1 * (u3 ^ i.1)⁻¹ : (ZMod m')ˣ) : ZMod m')) *
            (cycQ 3 (compOfSubset k S₃) : ZMod m') +
          ∑ j : Fin w, if e j then ((Usw : ZMod m') * (((g89 ^ j.1 : (ZMod m')ˣ) : ZMod m'))) else 0 :=
    fun i u => assembledWord_cycQ_decomp hm'6 hk1 hw1 hh1 hpad_len hM_len i u
  -- Invoke `covering_fourier_step` to obtain a representing word mod `m'`, then project to `ZMod m`!
  obtain ⟨i, u, S₁, S₂, S₃, e, hS₁, hS₂, hS₃, hQ_m'⟩ :=
    covering_fourier_step hm'6 hk1 hB6 hh1 hL01 hm'_le hm'_gt h69 htail1 htail2
      U₁ U₂ U₃ Usw wordOf hQ_decomp (r.val : ZMod m')
  obtain ⟨hcorr, hraney, hdisp⟩ := hword_struct i u e hS₁ hS₂ hS₃
  have hprim : IsPrimitiveWord (wordOf i u S₁ S₂ S₃ e) :=
    isPrimitive_of_isDispersed hcη_pos (by rw [hcorr.1]; omega) hdisp
  have hQ_m : (cycQ 3 (wordOf i u S₁ S₂ S₃ e) : ZMod m) = r := by
    have hcast := congrArg (ZMod.castHom hm_dvd (ZMod m)) hQ_m'
    simp only [map_intCast, map_natCast, ZMod.natCast_zmod_val] at hcast
    exact hcast
  exact ⟨wordOf i u S₁ S₂ S₃ e, hcorr, hraney, hprim, hdisp, hQ_m⟩

/-! ### Stage 4: Almost-Primality Consequence (`r ≤ 4`) & Exact `K = 41, S = 65, b = 29` Witness -/

/-- The `B`-smooth part of a positive natural number `D`: product of prime powers `p^e ∥ D`
with `p ≤ B`. -/
noncomputable def smoothPart (D : ℕ) (B : ℝ) : ℕ :=
  D.factorization.prod fun p e => if (p : ℝ) ≤ B then p ^ e else 1

/-- The `B`-rough part of a positive natural number `D`: product of prime powers `p^e ∥ D`
with `p > B`. -/
noncomputable def roughPart (D : ℕ) (B : ℝ) : ℕ :=
  D.factorization.prod fun p e => if B < (p : ℝ) then p ^ e else 1

/-- Number of prime factors of `D` strictly exceeding `B`, counted with multiplicity. -/
noncomputable def roughPrimeCount (D : ℕ) (B : ℝ) : ℕ :=
  D.factorization.sum fun p e => if B < (p : ℝ) then e else 0

private lemma smoothPart_mul_roughPart {D : ℕ} (hD : D ≠ 0) (B : ℝ) :
    smoothPart D B * roughPart D B = D := by
  unfold smoothPart roughPart
  rw [← Finsupp.prod_mul]
  have hfn : (fun (p e : ℕ) => (if (p : ℝ) ≤ B then p ^ e else 1) * (if B < (p : ℝ) then p ^ e else 1)) =
      fun p e => p ^ e := by
    funext p e
    by_cases h : (p : ℝ) ≤ B
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  rw [hfn]
  have hprod_nz : D.factorization.prod (fun p e => p ^ e) ≠ 0 := by
    rw [Finsupp.prod]
    exact Finset.prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)).ne_zero
  apply Nat.eq_of_factorization_eq hprod_nz hD
  intro p
  have hfac := Nat.factorization_prod_pow_eq_self
    (f := D.factorization) (fun q hq => Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq))
  exact congrArg (fun f => f p) hfac

/-- **Stage 4A (Almost-Primality Consequence `r ≤ 4` of Dispersed `D^{1 - o(1)}` Lower Bounds):**
Suppose for every dispersion constant `c > 0` and every `ε > 0`, eventually for all large `K` with
`Nat.Coprime K (ceilS K)` and every `c`-dispersed strict Raney ceiling-corridor word `a` of
length `K`, `redDenom 3 a ≥ (cycD 3 a)^{1 - ε}`.
Then for ANY `θ ∈ (1 / 5, (2 / 3) * (1 - Real.logb 3 2))` and ANY `ε > 0`, eventually for ALL
large coprime ceiling signatures `(K, ceilS K)` with `D = 2^(ceilS K) - 3^K`:
1. `D = smoothPart D (D^θ) * roughPart D (D^θ)`,
2. the `D^θ`-smooth part satisfies `smoothPart D (D^θ) ≤ D^ε` (`D^{o(1)}`), and
3. `D` has **at most `4` prime factors strictly exceeding `D^θ`** (`roughPrimeCount D (D^θ) ≤ 4`)! -/
theorem almost_primality_of_dispersed_height_lower
    (hheight : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ K₁ : ℕ, ∀ K ≥ K₁, Nat.Coprime K (ceilS K) →
        ∀ a : List ℕ, IsCorridorWord K a → IsStrictRaney a → IsDispersed c a →
          ((cycD 3 a : ℝ) ^ (1 - ε)) ≤ (redDenom 3 a : ℝ))
    {θ : ℝ} (hθ_lo : (1 / 5 : ℝ) < θ) (hθ_hi : θ < (2 / 3 : ℝ) * (1 - Real.logb 3 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K₂ : ℕ, ∀ K ≥ K₂, Nat.Coprime K (ceilS K) →
      let D : ℕ := 2 ^ ceilS K - 3 ^ K
      smoothPart D ((D : ℝ) ^ θ) * roughPart D ((D : ℝ) ^ θ) = D ∧
      (smoothPart D ((D : ℝ) ^ θ) : ℝ) ≤ (D : ℝ) ^ ε ∧
      roughPrimeCount D ((D : ℝ) ^ θ) ≤ 4 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogb23_pos : 0 < Real.logb 2 3 := div_pos hlog3_pos hlog2_pos
  have hlog_inv : Real.logb 3 2 = (Real.logb 2 3)⁻¹ := by
    rw [Real.logb, Real.logb, inv_div]
  have hθ_mul : θ * Real.logb 2 3 < (2 / 3 : ℝ) * (Real.logb 2 3 - 1) := by
    have h1 : θ * Real.logb 2 3 < (2 / 3 : ℝ) * (1 - (Real.logb 2 3)⁻¹) * Real.logb 2 3 := by
      rw [← hlog_inv]; exact mul_lt_mul_of_pos_right hθ_hi hlogb23_pos
    have h2 : (2 / 3 : ℝ) * (1 - (Real.logb 2 3)⁻¹) * Real.logb 2 3 = (2 / 3 : ℝ) * (Real.logb 2 3 - 1) := by
      field_simp [hlogb23_pos.ne']
    linarith
  set η : ℝ := ((2 / 3 : ℝ) * (Real.logb 2 3 - 1) - θ * Real.logb 2 3) / 2
  have hη_pos : 0 < η := by positivity
  obtain ⟨K₀, c_η, hcη_pos, hcov⟩ := exponential_modulus_covering_theorem η hη_pos
  set ε' : ℝ := min ε (θ / 3)
  have hε'_pos : 0 < ε' := lt_min hε (by linarith)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have h2ε'_lt : 2 * ε' < θ := by have : ε' ≤ θ / 3 := min_le_right _ _; linarith
  obtain ⟨K₁, hK₁⟩ := hheight c_η hcη_pos ε' hε'_pos
  -- Choose `K₂` large enough so `θ ≤ η * K` (to absorb the `+1` in `log₂ D < K log₂ 3 + 1`) and `D ≥ 2`!
  refine ⟨max (max K₀ K₁) (max 10 (Nat.ceil (1 / η) + 1)), fun K hK hcop => ?_⟩
  have hK₀_le : K₀ ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have hK₁_le : K₁ ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hK10 : 10 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK
  have hK_eta : 1 / η ≤ (K : ℝ) := by
    have h1 : Nat.ceil (1 / η) + 1 ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK
    have h2 : 1 / η ≤ (Nat.ceil (1 / η) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (1 / η) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : Nat.ceil (1 / η) ≤ K)
    linarith
  set D : ℕ := 2 ^ ceilS K - 3 ^ K
  have hspec := ceilS_spec (by omega : 1 ≤ K)
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hD_gt1 : 1 < D := by
    -- `2^S - 3^K` is odd and `2^S > 3^K`; if `2^S - 3^K = 1` then `2^S = 3^K + 1 ≡ 2 or 4 mod 8`, impossible for `S ≥ 3`!
    have hS_ge3 : 3 ≤ ceilS K := by
      have : 2 ^ 3 < 3 ^ K := by
        calc 2 ^ 3 < 3 ^ 10 := by decide
          _ ≤ 3 ^ K := Nat.pow_le_pow_right (by decide) hK10
      have : 2 ^ 3 < 2 ^ ceilS K := lt_trans this hspec.1
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this |>.le
    have hmod8 : 2 ^ ceilS K % 8 = 0 := by
      rw [show ceilS K = 3 + (ceilS K - 3) by omega, pow_add]
      omega
    have h3mod8 : 3 ^ K % 8 = 1 ∨ 3 ^ K % 8 = 3 := by
      have h9 : ∀ q : ℕ, 9 ^ q % 8 = 1 := fun q => by
        induction q with
        | zero => decide
        | succ q ih => rw [pow_succ, Nat.mul_mod, ih]
      rcases Nat.even_or_odd' K with ⟨q, hq | hq⟩
      · left; rw [hq, pow_mul, show 3 ^ 2 = 9 by decide]; exact h9 q
      · right; rw [hq, pow_add, pow_mul, show 3 ^ 2 = 9 by decide, Nat.mul_mod, h9 q]; decide
    dsimp only [D]; omega
  have hD_cop6 : Nat.Coprime D 6 := by
    have h2 : Nat.Coprime D 2 := by
      have hS_ge1 : 1 ≤ ceilS K := by have := ceilS_gt (by omega : 1 ≤ K); omega
      have hev : 2 ∣ 2 ^ ceilS K := dvd_pow_self 2 (by omega)
      have hodd : ¬ 2 ∣ 3 ^ K := fun h => by
        have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h; omega
      rw [Nat.coprime_two_right, Nat.odd_iff]
      dsimp only [D]; omega
    have h3 : Nat.Coprime D 3 := by
      have hd3 : 3 ∣ 3 ^ K := dvd_pow_self 3 (by omega)
      have hnd3 : ¬ 3 ∣ 2 ^ ceilS K := fun h => by
        have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h; omega
      have hndD : ¬ 3 ∣ D := by
        intro hd
        have hsum : D + 3 ^ K = 2 ^ ceilS K := Nat.sub_add_cancel hspec.1.le
        exact hnd3 (hsum ▸ dvd_add hd hd3)
      exact (Nat.prime_three.coprime_iff_not_dvd.mpr hndD).symm
    have : 6 = 2 * 3 := by decide
    rw [this]; exact h2.mul_right h3
  -- Core divisor exclusion: EVERY `m ∣ D` with `(m : ℝ) ≤ D^θ` must satisfy `(m : ℝ) ≤ D^{ε'}`!
  have hdiv_excl : ∀ m : ℕ, m ∣ D → (m : ℝ) ≤ (D : ℝ) ^ θ → (m : ℝ) ≤ (D : ℝ) ^ ε' := by
    intro m hm_dvd hm_le
    have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd hD_pos
    have : NeZero m := ⟨hm_pos.ne'⟩
    have hm_cop6 : Nat.Coprime m 6 := hD_cop6.coprime_dvd_left hm_dvd
    -- Show `logb 2 m ≤ ((2/3)(log₂ 3 - 1) - η) * K`!
    have hm_log : Real.logb 2 (m : ℝ) ≤ ((2 / 3 : ℝ) * (Real.logb 2 3 - 1) - η) * (K : ℝ) := by
      have hD_lt : (D : ℝ) < 2 * (3 : ℝ) ^ K := by
        have h1 : D < 2 ^ ceilS K := Nat.sub_lt (by positivity) (by positivity)
        have h2 : D < 2 * 3 ^ K := lt_trans h1 hspec.2
        exact_mod_cast h2
      have hD_log : Real.logb 2 (D : ℝ) < (K : ℝ) * Real.logb 2 3 + 1 := by
        have h1 : Real.log (D : ℝ) < Real.log (2 * (3 : ℝ) ^ K) := Real.log_lt_log (by positivity) hD_lt
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
        rw [Real.logb, Real.logb, div_lt_iff₀ hlog2_pos]
        have heq : ((K : ℝ) * (Real.log 3 / Real.log 2) + 1) * Real.log 2 =
            Real.log 2 + (K : ℝ) * Real.log 3 := by field_simp [hlog2_pos.ne']; ring
        linarith
      have hlogm_le : Real.logb 2 (m : ℝ) ≤ θ * Real.logb 2 (D : ℝ) := by
        have h1 : Real.log (m : ℝ) ≤ Real.log ((D : ℝ) ^ θ) := Real.log_le_log (by positivity) hm_le
        rw [Real.log_rpow (by positivity)] at h1
        rw [Real.logb, Real.logb, div_le_iff₀ hlog2_pos]
        have heq : θ * (Real.log (D : ℝ) / Real.log 2) * Real.log 2 = θ * Real.log (D : ℝ) := by
          field_simp [hlog2_pos.ne']
        linarith
      have hθ1 : θ < 1 := by
        have h1 : 0 < Real.logb 3 2 := div_pos hlog2_pos hlog3_pos
        linarith
      have hηK : 1 ≤ η * (K : ℝ) := by
        rw [div_le_iff₀ hη_pos] at hK_eta
        linarith
      have hη_def : θ * Real.logb 2 3 + 2 * η = (2 / 3 : ℝ) * (Real.logb 2 3 - 1) := by
        dsimp only [η]; ring
      nlinarith
    -- Apply `exponential_modulus_covering_theorem` at `r = 0 : ZMod m`!
    obtain ⟨a, ha_corr, ha_raney, _, ha_disp, hQ0⟩ := hcov K hK₀_le m hm_cop6 hm_log 0
    have hDa : cycD 3 a = (D : ℤ) := by
      unfold cycD
      rw [ha_corr.2.2, ha_corr.1]
      dsimp only [D]
      rw [Nat.cast_sub hspec.1.le]; push_cast; rfl
    have hm_dvd_Q : m ∣ (cycQ 3 a).natAbs := by
      have hz : (m : ℤ) ∣ cycQ 3 a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hQ0
      exact Int.natCast_dvd.mp hz
    have hm_dvd_g : m ∣ Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs := by
      rw [hDa, Int.natAbs_natCast]
      exact Nat.dvd_gcd hm_dvd hm_dvd_Q
    have hred_le : (redDenom 3 a : ℝ) ≤ (D : ℝ) / (m : ℝ) := by
      unfold redDenom
      rw [hDa, Int.natAbs_natCast]
      set g := Nat.gcd D (cycQ 3 a).natAbs
      have hm_le_g : m ≤ g :=
        Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hD_pos) (by rwa [hDa, Int.natAbs_natCast] at hm_dvd_g)
      have hg_dvd : g ∣ D := Nat.gcd_dvd_left _ _
      have hmul : D / g * g = D := Nat.div_mul_cancel hg_dvd
      have hle_mul : (D / g) * m ≤ D := by
        calc (D / g) * m ≤ (D / g) * g := Nat.mul_le_mul_left _ hm_le_g
          _ = D := hmul
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hle_mul
    have hlow := hK₁ K hK₁_le hcop a ha_corr ha_raney ha_disp
    rw [hDa] at hlow
    have h1 : (D : ℝ) ^ (1 - ε') ≤ (D : ℝ) / (m : ℝ) := hlow.trans hred_le
    rw [le_div_iff₀ (by positivity)] at h1
    have hD_rpow : (D : ℝ) = (D : ℝ) ^ (1 - ε') * (D : ℝ) ^ ε' := by
      rw [← Real.rpow_add (by positivity)]; simp
    conv_rhs at h1 => rw [hD_rpow]
    exact le_of_mul_le_mul_left h1 (Real.rpow_pos_of_pos (by positivity) _)
  -- Deduce `smoothPart D (D^θ) ≤ D^{ε'} ≤ D^ε`!
  have hsmooth_le : (smoothPart D ((D : ℝ) ^ θ) : ℝ) ≤ (D : ℝ) ^ ε' := by
    by_contra hgt
    push Not at hgt
    -- Every prime factor `p` of `smoothPart D (D^θ)` satisfies `p ≤ D^θ`, hence `p ≤ D^{ε'}`!
    have hS_dvd : smoothPart D ((D : ℝ) ^ θ) ∣ D := by
      exact ⟨roughPart D ((D : ℝ) ^ θ), (smoothPart_mul_roughPart hD_pos.ne' _).symm⟩
    have hS_pos : 0 < smoothPart D ((D : ℝ) ^ θ) := Nat.pos_of_dvd_of_pos hS_dvd hD_pos
    have hp_le : ∀ p, Nat.Prime p → p ∣ smoothPart D ((D : ℝ) ^ θ) → (p : ℝ) ≤ (D : ℝ) ^ ε' := by
      intro p hp hdvd
      have hpD : p ∣ D := dvd_trans hdvd hS_dvd
      -- Show `(p : ℝ) ≤ D^θ` because `smoothPart` only keeps primes `≤ D^θ`!
      have hp_leθ : (p : ℝ) ≤ (D : ℝ) ^ θ := by
        by_contra hpgt
        push Not at hpgt
        have hnot : ¬ p ∣ smoothPart D ((D : ℝ) ^ θ) := by
          unfold smoothPart
          have hcop : ∀ q ∈ D.factorization.support,
              Nat.Coprime p (if (q : ℝ) ≤ (D : ℝ) ^ θ then q ^ D.factorization q else 1) := by
            intro q _
            split_ifs with hq
            · have hne : p ≠ q := by intro heq; rw [heq] at hpgt; linarith
              exact (hp.coprime_iff_not_dvd.mpr fun h => by
                have hqP : Nat.Prime q := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using ‹q ∈ D.factorization.support›)
                exact hne ((Nat.prime_dvd_prime_iff_eq hp hqP).mp h)).pow_right _
            · exact Nat.coprime_one_right p
          have hcop_prod : Nat.Coprime p (D.factorization.prod fun q e => if (q : ℝ) ≤ (D : ℝ) ^ θ then q ^ e else 1) :=
            Nat.Coprime.prod_right hcop
          exact fun hd => by
            have := Nat.dvd_gcd (dvd_refl p) hd
            rw [hcop_prod.gcd_eq_one] at this
            exact hp.ne_one (Nat.dvd_one.mp this)
        exact hnot hdvd
      exact hdiv_excl p hpD hp_leθ
    -- Greedily build a divisor `m ∣ smoothPart D (D^θ)` with `D^{ε'} < m ≤ D^{2 ε'} < D^θ`!
    have hgreedy : ∀ N : ℕ, 0 < N → (∀ p, Nat.Prime p → p ∣ N → (p : ℝ) ≤ (D : ℝ) ^ ε') →
        (D : ℝ) ^ ε' < (N : ℝ) →
        ∃ m : ℕ, m ∣ N ∧ (D : ℝ) ^ ε' < (m : ℝ) ∧ (m : ℝ) ≤ (D : ℝ) ^ (2 * ε') := by
      intro N
      induction N using Nat.strongRecOn with
      | ind N ih =>
        intro hNpos hNp hNgt
        by_cases hle2 : (N : ℝ) ≤ (D : ℝ) ^ (2 * ε')
        · exact ⟨N, dvd_refl N, hNgt, hle2⟩
        · push Not at hle2
          have hNgt1 : 1 < N := by
            have h1 : (1 : ℝ) ≤ (D : ℝ) ^ ε' :=
              Real.one_le_rpow (by exact_mod_cast hD_gt1.le) hε'_pos.le
            have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt h1 hNgt
            exact_mod_cast this
          obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd hNgt1.ne'
          set N' := N / p
          have hN'lt : N' < N := Nat.div_lt_self hNpos hp.one_lt
          have hN'pos : 0 < N' := Nat.div_pos (Nat.le_of_dvd hNpos hpN) hp.pos
          have hN'mul : N' * p = N := Nat.div_mul_cancel hpN
          have hp_bd := hNp p hp hpN
          have hN'gt : (D : ℝ) ^ ε' < (N' : ℝ) := by
            have hmulR : (N' : ℝ) * (p : ℝ) = (N : ℝ) := by exact_mod_cast hN'mul
            have hpow : (D : ℝ) ^ (2 * ε') = (D : ℝ) ^ ε' * (D : ℝ) ^ ε' := by
              rw [← Real.rpow_add (by positivity)]; congr 1; ring
            rw [hpow] at hle2
            have hpos_p : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
            nlinarith
          obtain ⟨m, hmN', hm1, hm2⟩ := ih N' hN'lt hN'pos
            (fun q hq hqN' => hNp q hq (dvd_trans hqN' ⟨p, hN'mul.symm⟩)) hN'gt
          exact ⟨m, dvd_trans hmN' ⟨p, hN'mul.symm⟩, hm1, hm2⟩
    obtain ⟨m, hmS, hm1, hm2⟩ := hgreedy _ hS_pos hp_le hgt
    have hm_leθ : (m : ℝ) ≤ (D : ℝ) ^ θ :=
      hm2.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hD_gt1.le) h2ε'_lt.le)
    have hcontra := hdiv_excl m (dvd_trans hmS hS_dvd) hm_leθ
    linarith
  have hsmooth_eps : (smoothPart D ((D : ℝ) ^ θ) : ℝ) ≤ (D : ℝ) ^ ε :=
    hsmooth_le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hD_gt1.le) hε'_le)
  -- Deduce `roughPrimeCount D (D^θ) ≤ 4` from `(D^θ)^r < roughPart D (D^θ) ≤ D`!
  have hrough_le4 : roughPrimeCount D ((D : ℝ) ^ θ) ≤ 4 := by
    by_contra hgt4
    have hge5 : 5 ≤ roughPrimeCount D ((D : ℝ) ^ θ) := by omega
    have hR_le_D : (roughPart D ((D : ℝ) ^ θ) : ℝ) ≤ (D : ℝ) := by
      have hdvd : roughPart D ((D : ℝ) ^ θ) ∣ D :=
        ⟨smoothPart D ((D : ℝ) ^ θ), by rw [mul_comm]; exact (smoothPart_mul_roughPart hD_pos.ne' _).symm⟩
      exact_mod_cast Nat.le_of_dvd hD_pos hdvd
    have hR_gt : ((D : ℝ) ^ θ) ^ (roughPrimeCount D ((D : ℝ) ^ θ)) < (roughPart D ((D : ℝ) ^ θ) : ℝ) := by
      unfold roughPart roughPrimeCount Finsupp.prod Finsupp.sum
      rw [Nat.cast_prod, ← Finset.prod_pow_eq_pow_sum]
      have hne_rough : (D.factorization.support.filter (fun p : ℕ => (D : ℝ) ^ θ < (p : ℝ))).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 : ∑ p ∈ D.factorization.support, (if (D : ℝ) ^ θ < (p : ℝ) then D.factorization p else 0) = 0 :=
          Finset.sum_eq_zero fun p hp => by
            split_ifs with h
            · exfalso; exact Finset.notMem_empty p (hemp ▸ Finset.mem_filter.mpr ⟨hp, h⟩)
            · rfl
        unfold roughPrimeCount Finsupp.sum at hge5
        dsimp only at hge5
        omega
      obtain ⟨p₀, hp₀⟩ := hne_rough
      rw [Finset.mem_filter] at hp₀
      have he₀_pos : 0 < D.factorization p₀ := Finsupp.mem_support_iff.mp hp₀.1 |>.bot_lt
      have hterm_le : ∀ p ∈ D.factorization.support,
          ((D : ℝ) ^ θ) ^ (if (D : ℝ) ^ θ < (p : ℝ) then D.factorization p else 0) ≤
          ((if (D : ℝ) ^ θ < (p : ℝ) then p ^ D.factorization p else 1 : ℕ) : ℝ) := by
        intro p _
        split_ifs with h
        · push_cast; exact pow_le_pow_left₀ (by positivity) h.le _
        · simp
      have hterm_lt : ((D : ℝ) ^ θ) ^ (if (D : ℝ) ^ θ < (p₀ : ℝ) then D.factorization p₀ else 0) <
          ((if (D : ℝ) ^ θ < (p₀ : ℝ) then p₀ ^ D.factorization p₀ else 1 : ℕ) : ℝ) := by
        simp only [hp₀.2, ↓reduceIte, Nat.cast_pow]
        exact pow_lt_pow_left₀ hp₀.2 (by positivity) he₀_pos.ne'
      -- Split off `p₀` from the product!
      rw [← Finset.mul_prod_erase _ _ hp₀.1, ← Finset.mul_prod_erase _ _ hp₀.1]
      have hrest_le : ∏ p ∈ D.factorization.support.erase p₀,
            ((D : ℝ) ^ θ) ^ (if (D : ℝ) ^ θ < (p : ℝ) then D.factorization p else 0) ≤
          ∏ p ∈ D.factorization.support.erase p₀,
            ((if (D : ℝ) ^ θ < (p : ℝ) then p ^ D.factorization p else 1 : ℕ) : ℝ) := by
        gcongr with p hp
        exact hterm_le p (Finset.mem_of_mem_erase hp)
      have hrest_pos : 0 < ∏ p ∈ D.factorization.support.erase p₀,
          ((D : ℝ) ^ θ) ^ (if (D : ℝ) ^ θ < (p : ℝ) then D.factorization p else 0) :=
        Finset.prod_pos fun _ _ => pow_pos (Real.rpow_pos_of_pos (by positivity) _) _
      have hL_nn : 0 ≤ ((D : ℝ) ^ θ) ^ (if (D : ℝ) ^ θ < (p₀ : ℝ) then D.factorization p₀ else 0) := by positivity
      calc ((D : ℝ) ^ θ) ^ (if (D : ℝ) ^ θ < (p₀ : ℝ) then D.factorization p₀ else 0) *
            ∏ p ∈ D.factorization.support.erase p₀,
              ((D : ℝ) ^ θ) ^ (if (D : ℝ) ^ θ < (p : ℝ) then D.factorization p else 0)
          < ((if (D : ℝ) ^ θ < (p₀ : ℝ) then p₀ ^ D.factorization p₀ else 1 : ℕ) : ℝ) *
            ∏ p ∈ D.factorization.support.erase p₀,
              ((D : ℝ) ^ θ) ^ (if (D : ℝ) ^ θ < (p : ℝ) then D.factorization p else 0) :=
            mul_lt_mul_of_pos_right hterm_lt hrest_pos
        _ ≤ ((if (D : ℝ) ^ θ < (p₀ : ℝ) then p₀ ^ D.factorization p₀ else 1 : ℕ) : ℝ) *
            ∏ p ∈ D.factorization.support.erase p₀,
              ((if (D : ℝ) ^ θ < (p : ℝ) then p ^ D.factorization p else 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hrest_le (by positivity)
    have hD_lt_D : (D : ℝ) < (D : ℝ) := by
      have hge1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hD_gt1
      have h5θ : (1 : ℝ) < θ * (roughPrimeCount D ((D : ℝ) ^ θ) : ℝ) := by
        have h5R : (5 : ℝ) ≤ (roughPrimeCount D ((D : ℝ) ^ θ) : ℝ) := by exact_mod_cast hge5
        nlinarith
      calc (D : ℝ) = (D : ℝ) ^ (1 : ℝ) := by simp
        _ < (D : ℝ) ^ (θ * (roughPrimeCount D ((D : ℝ) ^ θ) : ℝ)) :=
            Real.rpow_lt_rpow_of_exponent_lt hge1 h5θ
        _ = ((D : ℝ) ^ θ) ^ (roughPrimeCount D ((D : ℝ) ^ θ)) := by
            rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
        _ < (roughPart D ((D : ℝ) ^ θ) : ℝ) := hR_gt
        _ ≤ (D : ℝ) := hR_le_D
    exact lt_irrefl _ hD_lt_D
  exact ⟨smoothPart_mul_roughPart hD_pos.ne' _, hsmooth_eps, hrough_le4⟩

/-! ### Stage 4B: Exact `K = 41, S = 65, b = 29` Dispersed Coprime Witness -/

/-- The exact dispersed coprime ceiling-corridor witness of length `K = 41`, sum `S = 65`,
`D = 420491770248316829`, `Q = 55258418497115015011`, and reduced denominator `b = 29 < D^{1/12}`. -/
def witness41 : List ℕ :=
  [1, 1, 1, 1, 1, 1, 1, 2, 3, 1,
   1, 1, 2, 1, 1, 2, 1, 1, 1, 1,
   1, 1, 2, 1, 1, 1, 3, 1, 1, 5,
   1, 2, 2, 1, 1, 1, 1, 6, 2, 3, 3]

/-- **Stage 4B (Certified Dispersed Coprime Witness `K = 41, S = 65, b = 29 < D^{1/12}`):**
Certifies exact `Nat.Coprime 41 65`, `ceilS 41 = 65`, `cycD 3 witness41 = 420491770248316829`,
`cycQ 3 witness41 = 55258418497115015011`, `29 * Q = 3811 * D`, `redDenom 3 witness41 = 29`,
`29 ^ 12 < D`, strict Raney with minimum gap `24`, and at least `17 ≥ 13` exceptions at ALL 40
nonzero cyclic lags (and `≥ 14 ≥ 13` binary `= 1` indicator exceptions). -/
theorem dispersed_coprime_witness_41_65_29 :
    witness41.length = 41 ∧
    witness41.sum = 65 ∧
    ceilS 41 = 65 ∧
    Nat.Coprime 41 65 ∧
    IsCorridorWord 41 witness41 ∧
    IsStrictRaney witness41 ∧
    IsPrimitiveWord witness41 ∧
    cycD 3 witness41 = 420491770248316829 ∧
    cycQ 3 witness41 = 55258418497115015011 ∧
    29 * cycQ 3 witness41 = 3811 * cycD 3 witness41 ∧
    redDenom 3 witness41 = 29 ∧
    (29 : ℤ) ^ 12 < cycD 3 witness41 ∧
    (∀ j, 1 ≤ j → j < 41 → 24 ≤ j * 65 - 41 * (witness41.take j).sum) ∧
    (∀ r, 1 ≤ r → r < 41 → 17 ≤ cyclicLagExceptions witness41 r) ∧
    (∀ r, 1 ≤ r → r < 41 → 13 ≤ cyclicLagExceptions witness41 r) := by
  have hlen : witness41.length = 41 := by decide
  have hsum : witness41.sum = 65 := by decide
  have hceil : ceilS 41 = 65 := ceilS_unique (by decide : 1 ≤ 41) (by decide) (by decide)
  have hcop : Nat.Coprime 41 65 := by decide
  have hpos : ∀ v ∈ witness41, 1 ≤ v := by decide
  have hcorr : IsCorridorWord 41 witness41 := ⟨hlen, hpos, by rw [hsum, hceil]⟩
  have hD : cycD 3 witness41 = 420491770248316829 := by
    unfold cycD; rw [hsum, hlen]; norm_num
  have hQ : cycQ 3 witness41 = 55258418497115015011 := by
    unfold witness41; simp only [cycQ, List.length_cons, List.length_nil]; norm_num
  have hrel : 29 * cycQ 3 witness41 = 3811 * cycD 3 witness41 := by
    rw [hQ, hD]; norm_num
  have hred : redDenom 3 witness41 = 29 := by
    unfold redDenom
    rw [hD, hQ]
    norm_num
  have hlt12 : (29 : ℤ) ^ 12 < cycD 3 witness41 := by rw [hD]; norm_num
  have hgap24 : ∀ j, 1 ≤ j → j < 41 → 24 ≤ j * 65 - 41 * (witness41.take j).sum := by
    intro j hj1 hj2
    have hfin : ∀ k : Fin 41, 1 ≤ k.1 → 24 ≤ k.1 * 65 - 41 * (witness41.take k.1).sum := by decide
    exact hfin ⟨j, hj2⟩ hj1
  have hraney : IsStrictRaney witness41 := by
    intro j hj0 hjl
    rw [hlen] at hjl ⊢
    rw [hsum]
    have hg := hgap24 j hj0 hjl
    omega
  have hlag17 : ∀ r, 1 ≤ r → r < 41 → 17 ≤ cyclicLagExceptions witness41 r := by
    intro r hr1 hr2
    have hfin : ∀ k : Fin 41, 1 ≤ k.1 → 17 ≤ cyclicLagExceptions witness41 k.1 := by decide
    exact hfin ⟨r, hr2⟩ hr1
  have hlag13 : ∀ r, 1 ≤ r → r < 41 → 13 ≤ cyclicLagExceptions witness41 r :=
    fun r hr1 hr2 => le_trans (by decide) (hlag17 r hr1 hr2)
  have hprim : IsPrimitiveWord witness41 := by
    apply isPrimitive_of_isDispersed (c := (1 / 41 : ℝ)) (by norm_num) (by omega)
    intro r hr1 hrl
    rw [hlen] at hrl ⊢
    have h17 := hlag17 r hr1 hrl
    have hR : (17 : ℝ) ≤ (cyclicLagExceptions witness41 r : ℝ) := by exact_mod_cast h17
    linarith
  exact ⟨hlen, hsum, hceil, hcop, hcorr, hraney, hprim, hD, hQ, hrel, hred, hlt12, hgap24, hlag17, hlag13⟩

end Pillar1Covering

/-! ## Pillar 2 — Test 31 Positive Theorem (`b ≤ 2` Critical Weighted-Current Kernel Equivalence) -/

section Pillar2Test31Positive

open Collatz.Theory
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes hiding oddCount
open Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler
open Collatz.Wave31.DivergentSummabilityAndAffineDefects

/-! ### Section 2.1: Exact Shortcut Recurrence, Linear Ternary Second Moment `M_k ≥ c₁ k`, & `5x+1` Contrast -/

/-- `syrDensity n y` depends only on `y mod 3^n`. -/
private lemma syrDensity_congr_mod {n y₁ y₂ : ℕ} (h : y₁ % 3 ^ n = y₂ % 3 ^ n) :
    syrDensity n y₁ = syrDensity n y₂ := by
  unfold syrDensity
  congr 1
  rw [ZMod.natCast_eq_natCast_iff']
  exact h

/-- Adding a multiple of `3^n` preserves `syrDensity n`. -/
private lemma syrDensity_add_pow_three (n y c : ℕ) :
    syrDensity n (y + c * 3 ^ n) = syrDensity n y :=
  syrDensity_congr_mod (Nat.add_mul_mod_self_right y c (3 ^ n))

/-- Exact shortcut recurrence for `syrDensity` at EVERY `k, y : ℕ` (odd and even alike):
`ρ_{k+1}(y) = (1/2) ρ_{k+1}(2 y) + 1_{y % 3 = 2} (3/2) ρ_k((2 y - 1) / 3)`. -/
theorem syrDensity_shortcut_step (k y : ℕ) :
    syrDensity (k + 1) y =
      (1 / 2 : ℝ) * syrDensity (k + 1) (2 * y) +
      if y % 3 = 2 then (3 / 2 : ℝ) * syrDensity k ((2 * y - 1) / 3) else 0 := by
  -- First prove for odd `y` using Wave 34A's `syrDensity_step_exp`.
  have hodd : ∀ z : ℕ, z % 2 = 1 →
      syrDensity (k + 1) z =
        (1 / 2 : ℝ) * syrDensity (k + 1) (2 * z) +
        if z % 3 = 2 then (3 / 2 : ℝ) * syrDensity k ((2 * z - 1) / 3) else 0 := by
    intro z hz
    have hstep := syrDensity_step_exp k hz
    -- Pick an odd representative `z' := 2 * z + 3 ^ (k + 1)` congruent to `2 * z` mod `3 ^ (k + 1)`.
    set z' : ℕ := 2 * z + 3 ^ (k + 1)
    have h3odd : 3 ^ (k + 1) % 2 = 1 := by
      have : Odd (3 ^ (k + 1)) := Odd.pow (by decide : Odd 3)
      exact Nat.odd_iff.mp this
    have hz'_odd : z' % 2 = 1 := by dsimp only [z']; omega
    have hz'_eq : syrDensity (k + 1) z' = syrDensity (k + 1) (2 * z) := by
      simpa [z'] using syrDensity_add_pow_three (k + 1) (2 * z) 1
    have hstep' := (syrDensity_step_exp k hz'_odd).mul_left (1 / 2 : ℝ)
    rw [hz'_eq] at hstep'
    -- Shift `hstep` by splitting `a = 0`, `a = 1`, and `a = b + 2` (`b ≥ 0`).
    have hshift : HasSum (fun b : ℕ =>
        if 1 ≤ b ∧ (2 ^ (b + 1) * z) % 3 = 1 then
          (3 / (2 : ℝ) ^ (b + 1)) * syrDensity k ((2 ^ (b + 1) * z - 1) / 3)
        else 0) ((1 / 2 : ℝ) * syrDensity (k + 1) (2 * z)) := by
      refine hstep'.congr_fun fun b => ?_
      have hmod3 : (2 ^ b * z') % 3 = (2 ^ (b + 1) * z) % 3 := by
        have h3dvd : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (by omega)
        have hrew : 2 ^ b * z' = 2 ^ (b + 1) * z + 2 ^ b * 3 ^ (k + 1) := by
          dsimp only [z']; rw [pow_succ']; ring
        rw [hrew]
        obtain ⟨q, hq⟩ := h3dvd
        rw [hq, show 2 ^ b * (3 * q) = 3 * (2 ^ b * q) by ring, Nat.add_mul_mod_self_left]
      by_cases hb : 1 ≤ b ∧ (2 ^ (b + 1) * z) % 3 = 1
      · have hb' : 1 ≤ b ∧ (2 ^ b * z') % 3 = 1 := ⟨hb.1, by rw [hmod3]; exact hb.2⟩
        simp only [hb, hb', and_self, ↓reduceIte]
        have hcong : ((2 ^ b * z' - 1) / 3) % 3 ^ k = ((2 ^ (b + 1) * z - 1) / 3) % 3 ^ k := by
          have hpos : 1 ≤ 2 ^ (b + 1) * z :=
            Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (by omega)
          have hrew : 2 ^ b * z' - 1 = (2 ^ (b + 1) * z - 1) + 3 * (2 ^ b * 3 ^ k) := by
            dsimp only [z']
            have h1 : 2 ^ b * (2 * z + 3 ^ (k + 1)) = 2 ^ (b + 1) * z + 3 * (2 ^ b * 3 ^ k) := by
              rw [pow_succ' 2 b, pow_succ 3 k]; ring
            omega
          rw [hrew, Nat.add_mul_div_left _ _ (by decide : 0 < 3), mul_comm (2 ^ b),
            Nat.add_mul_mod_self_left]
        rw [syrDensity_congr_mod hcong, pow_succ']
        ring
      · have hb' : ¬ (1 ≤ b ∧ (2 ^ b * z') % 3 = 1) := by rw [hmod3]; exact hb
        simp [hb, hb']
    -- Now split `hstep` at `a = 0` (zero) and `a = 1` (`z % 3 = 2`), leaving the tail `b ↦ b + 1`!
    set f : ℕ → ℝ := fun a =>
      if 1 ≤ a ∧ (2 ^ a * z) % 3 = 1 then
        (3 / (2 : ℝ) ^ a) * syrDensity k ((2 ^ a * z - 1) / 3)
      else 0
    have hf0 : f 0 = 0 := by simp [f]
    have hf1 : f 1 = if z % 3 = 2 then (3 / 2 : ℝ) * syrDensity k ((2 * z - 1) / 3) else 0 := by
      dsimp only [f]
      have hiff : (2 * z) % 3 = 1 ↔ z % 3 = 2 := by omega
      by_cases hz3 : z % 3 = 2
      · simp [hz3, hiff.mpr hz3]
      · have hne : (2 * z) % 3 ≠ 1 := by omega
        simp [hz3, hne]
    have htail : HasSum (fun b => f (b + 1)) ((1 / 2 : ℝ) * syrDensity (k + 1) (2 * z) + f 1) := by
      have hsh1 := (hasSum_nat_add_iff' 1 (f := fun b =>
        if 1 ≤ b ∧ (2 ^ (b + 1) * z) % 3 = 1 then
          (3 / (2 : ℝ) ^ (b + 1)) * syrDensity k ((2 ^ (b + 1) * z - 1) / 3)
        else 0)).mpr hshift
      simp only [Finset.sum_range_one] at hsh1
      have h0zero : (if 1 ≤ 0 ∧ 2 ^ (0 + 1) * z % 3 = 1 then
          (3 / (2 : ℝ) ^ (0 + 1)) * syrDensity k ((2 ^ (0 + 1) * z - 1) / 3) else 0) = 0 := by simp
      rw [h0zero, sub_zero] at hsh1
      have hsh2 : HasSum (fun n => f (n + 1 + 1)) ((1 / 2 : ℝ) * syrDensity (k + 1) (2 * z)) := by
        refine hsh1.congr_fun fun n => ?_
        dsimp only [f]
        have h1 : 1 ≤ n + 1 := by omega
        have h2 : 1 ≤ n + 1 + 1 := by omega
        simp only [h1, h2, true_and, Nat.add_assoc]
      have hsh3 : HasSum (fun n => f (n + 1 + 1))
          (((1 / 2 : ℝ) * syrDensity (k + 1) (2 * z) + f 1) - ∑ i ∈ Finset.range 1, f (i + 1)) := by
        simpa [Finset.sum_range_one] using hsh2
      exact (hasSum_nat_add_iff' 1 (f := fun b => f (b + 1))).mp hsh3
    have hfull := (hasSum_nat_add_iff' 1 (f := f)).mpr hstep
    rw [Finset.sum_range_one, hf0, sub_zero] at hfull
    have heq := hfull.unique htail
    rw [heq, hf1]
  -- Extend from odd `y` to arbitrary `y : ℕ` using `y₀ := if y % 2 = 1 then y else y + 3 ^ (k + 1)`.
  by_cases hy : y % 2 = 1
  · exact hodd y hy
  · set y₀ : ℕ := y + 3 ^ (k + 1)
    have h3odd : 3 ^ (k + 1) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
    have hy₀_odd : y₀ % 2 = 1 := by dsimp only [y₀]; omega
    have hmain := hodd y₀ hy₀_odd
    have hL : syrDensity (k + 1) y₀ = syrDensity (k + 1) y := by
      simpa [y₀] using syrDensity_add_pow_three (k + 1) y 1
    have h2 : syrDensity (k + 1) (2 * y₀) = syrDensity (k + 1) (2 * y) := by
      have : 2 * y₀ = 2 * y + 2 * 3 ^ (k + 1) := by dsimp only [y₀]; ring
      rw [this]; exact syrDensity_add_pow_three (k + 1) (2 * y) 2
    have hmod3 : y₀ % 3 = y % 3 := by
      have h3dvd : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (by omega)
      obtain ⟨q, hq⟩ := h3dvd
      dsimp only [y₀]; rw [hq, Nat.add_mul_mod_self_left]
    rw [hL, h2, hmod3] at hmain
    rw [hmain]
    congr 1
    split_ifs with h3
    · congr 1
      have hy_pos : 1 ≤ 2 * y := by omega
      have hrew : (2 * y₀ - 1) / 3 = (2 * y - 1) / 3 + 2 * 3 ^ k := by
        have h1 : 2 * y₀ - 1 = (2 * y - 1) + 3 * (2 * 3 ^ k) := by
          dsimp only [y₀]; rw [pow_succ 3 k]; omega
        rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
      rw [hrew]
      exact syrDensity_add_pow_three k ((2 * y - 1) / 3) 2
    · rfl

/-- Exact `ZMod (3^k)` second moment `M_k = 3^{-k} ∑_{y : ZMod (3^k)} ρ_k(y)^2`. -/
noncomputable def ternarySecondMoment (k : ℕ) : ℝ :=
  (1 / (3 : ℝ) ^ k) * ∑ y : ZMod (3 ^ k), (syrDensityMod k y) ^ 2

/-- Bijection `y ↦ 2 * y` on `ZMod (3^k)`. -/
private def mulTwoZModEquiv (k : ℕ) : ZMod (3 ^ k) ≃ ZMod (3 ^ k) :=
  let hcop : Nat.Coprime 2 (3 ^ k) := Nat.Coprime.pow_right k (by decide : Nat.Coprime 2 3)
  let u2 : (ZMod (3 ^ k))ˣ := ZMod.unitOfCoprime 2 hcop
  { toFun := fun y => (2 : ZMod (3 ^ k)) * y
    invFun := fun y => ((u2⁻¹ : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) * y
    left_inv := fun y => by
      dsimp only
      have hu : (u2 : ZMod (3 ^ k)) = 2 := by simp [u2, ZMod.coe_unitOfCoprime]
      rw [← hu, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    right_inv := fun y => by
      dsimp only
      have hu : (u2 : ZMod (3 ^ k)) = 2 := by simp [u2, ZMod.coe_unitOfCoprime]
      rw [← hu, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] }

/-- **Exact Ternary Second-Moment Increment Identity:**
`M_{k+1} - M_k = (2 / 3^{k+1}) ∑_{y : ZMod (3^{k+1}), y.val % 3 = 2} ρ_{k+1}(2y) ρ_k((2y - 1)/3)`. -/
theorem ternary_second_moment_increment (k : ℕ) :
    ternarySecondMoment (k + 1) - ternarySecondMoment k =
      (2 / (3 : ℝ) ^ (k + 1)) *
        ∑ y : ZMod (3 ^ (k + 1)),
          if y.val % 3 = 2 then
            syrDensityMod (k + 1) (2 * y) * syrDensity k ((2 * y.val - 1) / 3)
          else 0 := by
  have hsq : ∀ y : ZMod (3 ^ (k + 1)),
      (syrDensityMod (k + 1) y) ^ 2 =
        (1 / 4 : ℝ) * (syrDensityMod (k + 1) (2 * y)) ^ 2 +
        (if y.val % 3 = 2 then (9 / 4 : ℝ) * (syrDensity k ((2 * y.val - 1) / 3)) ^ 2 else 0) +
        (if y.val % 3 = 2 then
          (3 / 2 : ℝ) * syrDensityMod (k + 1) (2 * y) * syrDensity k ((2 * y.val - 1) / 3)
        else 0) := by
    intro y
    have hstep := syrDensity_shortcut_step k y.val
    unfold syrDensity at hstep ⊢
    rw [ZMod.natCast_zmod_val] at hstep
    have h2y : ((2 * y.val : ℕ) : ZMod (3 ^ (k + 1))) = 2 * y := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [h2y] at hstep
    rw [hstep]
    split_ifs <;> ring
  have hsum_2y : ∑ y : ZMod (3 ^ (k + 1)), (syrDensityMod (k + 1) (2 * y)) ^ 2 =
      ∑ y : ZMod (3 ^ (k + 1)), (syrDensityMod (k + 1) y) ^ 2 :=
    Fintype.sum_equiv (mulTwoZModEquiv (k + 1)) _ _ (fun _ => rfl)
  -- Show `∑_{y : ZMod (3^{k+1}), y.val % 3 = 2} ρ_k((2 y.val - 1) / 3)^2 = ∑_{z : ZMod (3^k)} ρ_k(z)^2`!
  have hsum_pre : ∑ y : ZMod (3 ^ (k + 1)),
        (if y.val % 3 = 2 then (syrDensity k ((2 * y.val - 1) / 3)) ^ 2 else 0) =
      ∑ z : ZMod (3 ^ k), (syrDensityMod k z) ^ 2 := by
    have hbi : ∑ y : ZMod (3 ^ (k + 1)),
          (if y.val % 3 = 2 then (syrDensity k ((2 * y.val - 1) / 3)) ^ 2 else 0) =
        ∑ q ∈ Finset.range (3 ^ k), (syrDensity k (2 * q + 1)) ^ 2 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun y _ => y.val / 3) ?_ ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_filter] at hy
        rw [Finset.mem_range]
        have hlt := ZMod.val_lt y
        have hp : 3 ^ (k + 1) = 3 ^ k * 3 := pow_succ 3 k
        omega
      · intro y₁ hy₁ y₂ hy₂ hdiv
        rw [Finset.mem_filter] at hy₁ hy₂
        apply ZMod.val_injective
        omega
      · intro q hq
        rw [Finset.mem_range] at hq
        have hlt : 3 * q + 2 < 3 ^ (k + 1) := by rw [pow_succ]; omega
        refine ⟨((3 * q + 2 : ℕ) : ZMod (3 ^ (k + 1))), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [ZMod.val_natCast_of_lt hlt]; omega
        · rw [ZMod.val_natCast_of_lt hlt]; omega
      · intro y hy
        rw [Finset.mem_filter] at hy
        have hEq : (2 * y.val - 1) / 3 = 2 * (y.val / 3) + 1 := by omega
        rw [hEq]
    rw [hbi]
    -- `q ↦ (2 * q + 1 : ZMod (3^k))` is a bijection from `Finset.range (3^k)` onto `ZMod (3^k)`!
    have hfin : ∑ q ∈ Finset.range (3 ^ k), (syrDensity k (2 * q + 1)) ^ 2 =
        ∑ z : ZMod (3 ^ k), (syrDensityMod k (2 * z + 1)) ^ 2 := by
      refine Finset.sum_bij (fun q _ => (q : ZMod (3 ^ k))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro q₁ hq₁ q₂ hq₂ heq
        rw [Finset.mem_range] at hq₁ hq₂
        have h1 := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt hq₁, ZMod.val_natCast_of_lt hq₂] at h1
      · intro z _
        exact ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
      · intro q _
        unfold syrDensity; push_cast; rfl
    rw [hfin]
    let eShift : ZMod (3 ^ k) ≃ ZMod (3 ^ k) :=
      (mulTwoZModEquiv k).trans (Equiv.addRight (1 : ZMod (3 ^ k)))
    exact Fintype.sum_equiv eShift _ _ (fun _ => rfl)
  -- Combine!
  have hsum_all : ∑ y : ZMod (3 ^ (k + 1)), (syrDensityMod (k + 1) y) ^ 2 =
      (1 / 4 : ℝ) * ∑ y : ZMod (3 ^ (k + 1)), (syrDensityMod (k + 1) y) ^ 2 +
      (9 / 4 : ℝ) * ∑ z : ZMod (3 ^ k), (syrDensityMod k z) ^ 2 +
      (3 / 2 : ℝ) * ∑ y : ZMod (3 ^ (k + 1)),
        if y.val % 3 = 2 then syrDensityMod (k + 1) (2 * y) * syrDensity k ((2 * y.val - 1) / 3) else 0 := by
    calc ∑ y : ZMod (3 ^ (k + 1)), (syrDensityMod (k + 1) y) ^ 2
        = ∑ y : ZMod (3 ^ (k + 1)),
            ((1 / 4 : ℝ) * (syrDensityMod (k + 1) (2 * y)) ^ 2 +
            (if y.val % 3 = 2 then (9 / 4 : ℝ) * (syrDensity k ((2 * y.val - 1) / 3)) ^ 2 else 0) +
            (if y.val % 3 = 2 then
              (3 / 2 : ℝ) * syrDensityMod (k + 1) (2 * y) * syrDensity k ((2 * y.val - 1) / 3)
            else 0)) := Finset.sum_congr rfl fun y _ => hsq y
      _ = (1 / 4 : ℝ) * ∑ y : ZMod (3 ^ (k + 1)), (syrDensityMod (k + 1) (2 * y)) ^ 2 +
          (9 / 4 : ℝ) * ∑ y : ZMod (3 ^ (k + 1)),
            (if y.val % 3 = 2 then (syrDensity k ((2 * y.val - 1) / 3)) ^ 2 else 0) +
          (3 / 2 : ℝ) * ∑ y : ZMod (3 ^ (k + 1)),
            (if y.val % 3 = 2 then syrDensityMod (k + 1) (2 * y) * syrDensity k ((2 * y.val - 1) / 3) else 0) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; congr 1
          · refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
          · refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      _ = _ := by rw [hsum_2y, hsum_pre]
  unfold ternarySecondMoment
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  rw [pow_succ]
  have hdiv : (1 / ((3 : ℝ) ^ k * 3)) * ∑ y : ZMod (3 ^ (k + 1)), (syrDensityMod (k + 1) y) ^ 2 =
      (1 / 4 : ℝ) * ((1 / ((3 : ℝ) ^ k * 3)) * ∑ y : ZMod (3 ^ (k + 1)), (syrDensityMod (k + 1) y) ^ 2) +
      (3 / 4 : ℝ) * ((1 / (3 : ℝ) ^ k) * ∑ z : ZMod (3 ^ k), (syrDensityMod k z) ^ 2) +
      (3 / 2 : ℝ) * ((1 / ((3 : ℝ) ^ k * 3)) * ∑ y : ZMod (3 ^ (k + 1)),
        if y.val % 3 = 2 then syrDensityMod (k + 1) (2 * y) * syrDensity k ((2 * y.val - 1) / 3) else 0) := by
    conv_lhs => rw [hsum_all]
    field_simp [h3pos.ne']
    ring
  have h2eq : (2 / ((3 : ℝ) ^ k * 3)) *
      (∑ y : ZMod (3 ^ (k + 1)),
        if y.val % 3 = 2 then syrDensityMod (k + 1) (2 * y) * syrDensity k ((2 * y.val - 1) / 3) else 0) =
      (4 / 3 : ℝ) * ((3 / 2 : ℝ) * ((1 / ((3 : ℝ) ^ k * 3)) *
        ∑ y : ZMod (3 ^ (k + 1)),
          if y.val % 3 = 2 then syrDensityMod (k + 1) (2 * y) * syrDensity k ((2 * y.val - 1) / 3) else 0)) := by
    ring
  linarith

/-- Exact values of the first three ternary second moments: `M_0 = 1`, `M_1 = 5/3`, `M_2 = 15/7`. -/
theorem ternary_second_moment_exact_values :
    ternarySecondMoment 0 = 1 ∧
    ternarySecondMoment 1 = 5 / 3 ∧
    ternarySecondMoment 2 = 15 / 7 := by
  have hM0 : ternarySecondMoment 0 = 1 := by
    unfold ternarySecondMoment
    have h1 : ∑ y : ZMod 1, (syrDensityMod 0 y) ^ 2 = 1 := by
      simp [syrDensityMod_zero]
    simpa using h1
  -- Solve level 1 directly from `syrDensity_shortcut_step 0`!
  have hρ1_0 : syrDensity 1 0 = 0 := syrDensity_zero_of_dvd_three (by decide) (dvd_zero 3)
  have hρ1_1eq : syrDensity 1 1 = (1 / 2 : ℝ) * syrDensity 1 2 := by
    simpa using syrDensity_shortcut_step 0 1
  have hρ1_2eq : syrDensity 1 2 = (1 / 2 : ℝ) * syrDensity 1 1 + 3 / 2 := by
    have h := syrDensity_shortcut_step 0 2
    have h4 : syrDensity 1 4 = syrDensity 1 1 := syrDensity_congr_mod (by decide)
    have h0 : syrDensity 0 1 = 1 := syrDensity_zero 1
    simpa [h4, h0] using h
  have hρ1_1 : syrDensity 1 1 = 1 := by linarith
  have hρ1_2 : syrDensity 1 2 = 2 := by linarith
  have hM1 : ternarySecondMoment 1 = 5 / 3 := by
    unfold ternarySecondMoment
    have hsum : ∑ y : ZMod (3 ^ 1), (syrDensityMod 1 y) ^ 2 =
        (syrDensity 1 0) ^ 2 + (syrDensity 1 1) ^ 2 + (syrDensity 1 2) ^ 2 := by
      change ∑ y : Fin 3, (syrDensityMod 1 y) ^ 2 = _
      rw [Fin.sum_univ_three]; rfl
    rw [pow_one, hsum, hρ1_0, hρ1_1, hρ1_2]; norm_num
  -- Solve level 2 directly from `syrDensity_shortcut_step 1`!
  have hρ2_0 : syrDensity 2 0 = 0 := syrDensity_zero_of_dvd_three (by decide) (by decide)
  have hρ2_3 : syrDensity 2 3 = 0 := syrDensity_zero_of_dvd_three (by decide) (by decide)
  have hρ2_6 : syrDensity 2 6 = 0 := syrDensity_zero_of_dvd_three (by decide) (by decide)
  have e1 : syrDensity 2 1 = (1 / 2 : ℝ) * syrDensity 2 2 := by
    simpa using syrDensity_shortcut_step 1 1
  have e2 : syrDensity 2 2 = (1 / 2 : ℝ) * syrDensity 2 4 + 3 / 2 := by
    simpa [hρ1_1] using syrDensity_shortcut_step 1 2
  have e4 : syrDensity 2 4 = (1 / 2 : ℝ) * syrDensity 2 8 := by
    simpa using syrDensity_shortcut_step 1 4
  have e8 : syrDensity 2 8 = (1 / 2 : ℝ) * syrDensity 2 7 + 3 := by
    have h16 : syrDensity 2 16 = syrDensity 2 7 := syrDensity_congr_mod (by decide)
    have h5 : syrDensity 1 5 = syrDensity 1 2 := syrDensity_congr_mod (by decide)
    have := syrDensity_shortcut_step 1 8
    norm_num [h16, h5, hρ1_2] at this; linarith
  have e7 : syrDensity 2 7 = (1 / 2 : ℝ) * syrDensity 2 5 := by
    have h14 : syrDensity 2 14 = syrDensity 2 5 := syrDensity_congr_mod (by decide)
    simpa [h14] using syrDensity_shortcut_step 1 7
  have e5 : syrDensity 2 5 = (1 / 2 : ℝ) * syrDensity 2 1 := by
    have h10 : syrDensity 2 10 = syrDensity 2 1 := syrDensity_congr_mod (by decide)
    have h3 : syrDensity 1 3 = syrDensity 1 0 := syrDensity_congr_mod (by decide)
    have := syrDensity_shortcut_step 1 5
    norm_num [h10, h3, hρ1_0] at this; linarith
  have v1 : syrDensity 2 1 = 8 / 7 := by linarith
  have v2 : syrDensity 2 2 = 16 / 7 := by linarith
  have v4 : syrDensity 2 4 = 11 / 7 := by linarith
  have v5 : syrDensity 2 5 = 4 / 7 := by linarith
  have v7 : syrDensity 2 7 = 2 / 7 := by linarith
  have v8 : syrDensity 2 8 = 22 / 7 := by linarith
  have hM2 : ternarySecondMoment 2 = 15 / 7 := by
    unfold ternarySecondMoment
    have hsum : ∑ y : ZMod (3 ^ 2), (syrDensityMod 2 y) ^ 2 =
        (syrDensity 2 0) ^ 2 + (syrDensity 2 1) ^ 2 + (syrDensity 2 2) ^ 2 +
        (syrDensity 2 3) ^ 2 + (syrDensity 2 4) ^ 2 + (syrDensity 2 5) ^ 2 +
        (syrDensity 2 6) ^ 2 + (syrDensity 2 7) ^ 2 + (syrDensity 2 8) ^ 2 := by
      change ∑ y : Fin 9, (syrDensityMod 2 y) ^ 2 = _
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      change (syrDensity 2 0) ^ 2 + ((syrDensity 2 1) ^ 2 + ((syrDensity 2 2) ^ 2 +
        ((syrDensity 2 3) ^ 2 + ((syrDensity 2 4) ^ 2 + ((syrDensity 2 5) ^ 2 +
        ((syrDensity 2 6) ^ 2 + ((syrDensity 2 7) ^ 2 + (syrDensity 2 8) ^ 2))))))) = _
      ring
    rw [show (3 : ℝ) ^ 2 = 9 by norm_num, hsum, hρ2_0, hρ2_3, hρ2_6, v1, v2, v4, v5, v7, v8]
    norm_num
  exact ⟨hM0, hM1, hM2⟩

/-- **Unconditional Critical Linear Growth of Ternary Second Moment (`M_k ≥ 1 + c₁ * k`):**
Uses Wave 34A's unconditional uniform unit floor `syracuse_density_uniform_unit_floor` (`β > 0`)
and `ternary_second_moment_increment` to prove `M_{k+1} - M_k ≥ (4/9) β²` for all `k ≥ 1`
(and `M_1 - M_0 = 2/3`), hence `M_k ≥ 1 + c₁ * k` for ALL `k : ℕ`! -/
theorem ternary_second_moment_linear_lower :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ k : ℕ, 1 + c₁ * (k : ℝ) ≤ ternarySecondMoment k := by
  obtain ⟨β, hβ_pos, hβ⟩ := syracuse_density_uniform_unit_floor
  refine ⟨min (2 / 3 : ℝ) ((4 / 9 : ℝ) * β ^ 2), lt_min (by norm_num) (by positivity), ?_⟩
  intro k
  induction k with
  | zero =>
    have h0 := ternary_second_moment_exact_values.1
    rw [h0]; simp
  | succ k ih =>
    have hinc := ternary_second_moment_increment k
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have h1 := ternary_second_moment_exact_values.2.1
      have hmin : min (2 / 3 : ℝ) ((4 / 9 : ℝ) * β ^ 2) ≤ 2 / 3 := min_le_left _ _
      rw [h1]; push_cast; linarith
    · -- For `k ≥ 1`, every `y = 3*q + 2` (`q < 3^k`, `q % 3 ≠ 1`) has BOTH `¬ 3 ∣ (2*y).val`
      -- AND `¬ 3 ∣ ((2*y.val - 1)/3)`! There are `2 * 3^(k-1)` such residues!
      set G : Finset (ZMod (3 ^ (k + 1))) :=
        Finset.univ.filter fun y => y.val % 3 = 2 ∧ (y.val / 3) % 3 ≠ 1
      have hG_card : G.card = 2 * 3 ^ (k - 1) := by
        -- Bijection with `{q ∈ range (3^k) | q % 3 ≠ 1}`!
        have hbij : G.card = ((Finset.range (3 ^ k)).filter (fun q => q % 3 ≠ 1)).card := by
          refine Finset.card_bij (fun y _ => y.val / 3) ?_ ?_ ?_
          · intro y hy
            rw [Finset.mem_filter] at hy ⊢
            have hlt := ZMod.val_lt y
            have hp : 3 ^ (k + 1) = 3 ^ k * 3 := pow_succ 3 k
            exact ⟨Finset.mem_range.mpr (by omega), hy.2.2⟩
          · intro y₁ hy₁ y₂ hy₂ hdiv
            rw [Finset.mem_filter] at hy₁ hy₂
            apply ZMod.val_injective; omega
          · intro q hq
            rw [Finset.mem_filter, Finset.mem_range] at hq
            have hlt : 3 * q + 2 < 3 ^ (k + 1) := by rw [pow_succ]; omega
            refine ⟨((3 * q + 2 : ℕ) : ZMod (3 ^ (k + 1))), ?_, ?_⟩
            · rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_, ?_⟩
              · rw [ZMod.val_natCast_of_lt hlt]; omega
              · rw [ZMod.val_natCast_of_lt hlt]; omega
            · rw [ZMod.val_natCast_of_lt hlt]; omega
        rw [hbij]
        have hsplit : ((Finset.range (3 ^ k)).filter (fun q => q % 3 ≠ 1)).card +
            ((Finset.range (3 ^ k)).filter (fun q => q % 3 = 1)).card = 3 ^ k := by
          have h := Finset.card_filter_add_card_filter_not (s := Finset.range (3 ^ k))
            (p := fun q => q % 3 = 1)
          rw [Finset.card_range] at h
          have heq : ((Finset.range (3 ^ k)).filter (fun q => ¬ q % 3 = 1)) =
              ((Finset.range (3 ^ k)).filter (fun q => q % 3 ≠ 1)) := rfl
          rw [heq] at h; omega
        have h1card : ((Finset.range (3 ^ k)).filter (fun q => q % 3 = 1)).card = 3 ^ (k - 1) := by
          rw [← Finset.card_range (3 ^ (k - 1))]
          refine Finset.card_bij (fun q _ => q / 3) ?_ ?_ ?_
          · intro q hq
            rw [Finset.mem_filter, Finset.mem_range] at hq
            rw [Finset.mem_range]
            have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
              rw [← pow_succ', show k - 1 + 1 = k by omega]
            omega
          · intro q₁ hq₁ q₂ hq₂ hdiv
            rw [Finset.mem_filter] at hq₁ hq₂; omega
          · intro m hm
            rw [Finset.mem_range] at hm
            have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
              rw [← pow_succ', show k - 1 + 1 = k by omega]
            refine ⟨3 * m + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
        have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
          rw [← pow_succ', show k - 1 + 1 = k by omega]
        omega
      have hterm_ge : ∀ y ∈ G, β ^ 2 ≤
          if y.val % 3 = 2 then syrDensityMod (k + 1) (2 * y) * syrDensity k ((2 * y.val - 1) / 3) else 0 := by
        intro y hy
        rw [Finset.mem_filter] at hy
        simp only [hy.2.1, ↓reduceIte]
        have hnd1 : ¬ 3 ∣ (2 * y).val := by
          have hval : (2 * y).val % 3 = (2 * y.val) % 3 := by
            have hmod : (2 * y).val = (2 * y.val) % 3 ^ (k + 1) := by
              have hcast : (2 * y : ZMod (3 ^ (k + 1))) = ((2 * y.val : ℕ) : ZMod (3 ^ (k + 1))) := by
                push_cast; rw [ZMod.natCast_zmod_val]
              rw [hcast, ZMod.val_natCast]
            rw [hmod, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
          omega
        have hnd2 : ¬ 3 ∣ (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ k)).val := by
          have hmod : (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ k)).val % 3 = ((2 * y.val - 1) / 3) % 3 := by
            rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
          have hval : (2 * y.val - 1) / 3 = 2 * (y.val / 3) + 1 := by omega
          omega
        have h1 : β ≤ syrDensityMod (k + 1) (2 * y) := hβ (k + 1) (by omega) (2 * y) hnd1
        have h2 : β ≤ syrDensity k ((2 * y.val - 1) / 3) := hβ k hk_pos _ hnd2
        rw [sq]
        exact mul_le_mul h1 h2 hβ_pos.le (syrDensityMod_nonneg _ _)
      have hsum_ge : (2 * 3 ^ (k - 1) : ℝ) * β ^ 2 ≤
          ∑ y : ZMod (3 ^ (k + 1)),
            if y.val % 3 = 2 then syrDensityMod (k + 1) (2 * y) * syrDensity k ((2 * y.val - 1) / 3) else 0 := by
        calc (2 * 3 ^ (k - 1) : ℝ) * β ^ 2
            = (G.card : ℝ) * β ^ 2 := by rw [hG_card]; push_cast; ring
          _ = ∑ _y ∈ G, β ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ y ∈ G,
                if y.val % 3 = 2 then syrDensityMod (k + 1) (2 * y) * syrDensity k ((2 * y.val - 1) / 3) else 0 :=
              Finset.sum_le_sum hterm_ge
          _ ≤ ∑ y : ZMod (3 ^ (k + 1)),
                if y.val % 3 = 2 then syrDensityMod (k + 1) (2 * y) * syrDensity k ((2 * y.val - 1) / 3) else 0 :=
              Finset.sum_le_univ_sum_of_nonneg fun y => by
                split_ifs
                · exact mul_nonneg (syrDensityMod_nonneg _ _) (syrDensity_nonneg _ _)
                · rfl
      have hinc_ge : (4 / 9 : ℝ) * β ^ 2 ≤ ternarySecondMoment (k + 1) - ternarySecondMoment k := by
        rw [hinc]
        have hpow_eq : (3 : ℝ) ^ (k + 1) = 9 * (3 : ℝ) ^ (k - 1) := by
          rw [show k + 1 = (k - 1) + 2 by omega, pow_add]; ring
        have h2mul : (4 / 9 : ℝ) * β ^ 2 =
            (2 / (3 : ℝ) ^ (k + 1)) * ((2 * (3 : ℝ) ^ (k - 1)) * β ^ 2) := by
          rw [hpow_eq]; field_simp; ring
        rw [h2mul]
        exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)
      have hmin : min (2 / 3 : ℝ) ((4 / 9 : ℝ) * β ^ 2) ≤ (4 / 9 : ℝ) * β ^ 2 := min_le_right _ _
      push_cast
      linarith

/-! #### Quintic `5x+1` Contrast (`1/4 + 5/4 = 3/2 > 1` vs `1/4 + 3/4 = 1`, `M_k^{(5)} ≥ (5/3)^k`, `M_1^{(5)} = 17/9`) -/

/-- Exact multiplicative period of `2` modulo `5^k` (for `k ≥ 1`, `2^(4 * 5^(k-1)) ≡ 1 mod 5^k`). -/
private lemma two_pow_quinticPeriod_eq_one (k : ℕ) :
    (2 : ZMod (5 ^ (k + 1))) ^ (4 * 5 ^ k) = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    -- Lift `2^(4 * 5^k) = 1 + 5^(k+1) * m` to its 5th power mod `5^(k+2)`!
    have hdvd : 5 ^ (k + 1) ∣ 2 ^ (4 * 5 ^ k) - 1 := by
      have hpos : 1 ≤ 2 ^ (4 * 5 ^ k) := Nat.one_le_pow _ _ (by decide)
      have hmod : (2 ^ (4 * 5 ^ k) : ℕ) % 5 ^ (k + 1) = 1 % 5 ^ (k + 1) := by
        have hcast : ((2 ^ (4 * 5 ^ k) : ℕ) : ZMod (5 ^ (k + 1))) = ((1 : ℕ) : ZMod (5 ^ (k + 1))) := by
          simpa using ih
        exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
      have h1lt : 1 < 5 ^ (k + 1) := Nat.one_lt_pow (by omega) (by decide)
      rw [Nat.mod_eq_of_lt h1lt] at hmod
      have hsub0 : (2 ^ (4 * 5 ^ k) - 1) % 5 ^ (k + 1) = 0 := by
        have hdiv := Nat.div_add_mod (2 ^ (4 * 5 ^ k)) (5 ^ (k + 1))
        have heq : 2 ^ (4 * 5 ^ k) - 1 = 5 ^ (k + 1) * (2 ^ (4 * 5 ^ k) / 5 ^ (k + 1)) := by omega
        rw [heq, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero hsub0
    obtain ⟨m, hm⟩ := hdvd
    have hpos : 1 ≤ 2 ^ (4 * 5 ^ k) := Nat.one_le_pow _ _ (by decide)
    have hval : (2 ^ (4 * 5 ^ k) : ℕ) = 1 + 5 ^ (k + 1) * m := by omega
    have h5 : (2 ^ (4 * 5 ^ (k + 1)) : ℕ) = (1 + 5 ^ (k + 1) * m) ^ 5 := by
      rw [show 4 * 5 ^ (k + 1) = (4 * 5 ^ k) * 5 by rw [pow_succ]; ring, pow_mul, hval]
    have hcast : ((2 : ZMod (5 ^ (k + 2))) ^ (4 * 5 ^ (k + 1))) =
        (((1 + 5 ^ (k + 1) * m) ^ 5 : ℕ) : ZMod (5 ^ (k + 2))) := by
      rw [← h5]; push_cast; rfl
    rw [hcast]
    set t : ℕ := 5 ^ (k + 1) * m
    have hexp : (1 + t) ^ 5 = 1 + 5 * t + 10 * t ^ 2 + 10 * t ^ 3 + 5 * t ^ 4 + t ^ 5 := by ring
    rw [hexp]
    have hd1 : 5 ^ (k + 2) ∣ 5 * t := by
      dsimp only [t]; rw [pow_succ 5 (k + 1)]; exact ⟨m, by ring⟩
    have hd2 : 5 ^ (k + 2) ∣ t ^ 2 := by
      dsimp only [t]; rw [mul_pow, ← pow_mul]
      have hle : k + 2 ≤ (k + 1) * 2 := by omega
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 5 hle) _
    have hdiv : 5 ^ (k + 2) ∣ 5 * t + 10 * t ^ 2 + 10 * t ^ 3 + 5 * t ^ 4 + t ^ 5 := by
      refine dvd_add (dvd_add (dvd_add (dvd_add hd1 ?_) ?_) ?_) ?_
      · exact dvd_mul_of_dvd_right hd2 10
      · exact dvd_mul_of_dvd_right (dvd_trans hd2 ⟨t, by ring⟩) 10
      · exact dvd_mul_of_dvd_right (dvd_trans hd2 ⟨t ^ 2, by ring⟩) 5
      · exact dvd_trans hd2 ⟨t ^ 3, by ring⟩
    obtain ⟨q, hq⟩ := hdiv
    rw [show 1 + 5 * t + 10 * t ^ 2 + 10 * t ^ 3 + 5 * t ^ 4 + t ^ 5 =
      1 + 5 ^ (k + 2) * q by omega]
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, Nat.cast_one]

/-- Normalized quintic (`5x + 1`) density on `ZMod (5^k)` defined recursively by exact periodic
summation over one multiplicative period `L_k = 4 * 5^k` of `2 mod 5^(k+1)`. -/
noncomputable def quinticDensity : (k : ℕ) → ZMod (5 ^ k) → ℝ
  | 0, _ => 1
  | k + 1, y =>
    if 5 ∣ y.val then 0
    else
      (1 / (1 - (2 : ℝ)⁻¹ ^ (4 * 5 ^ k))) *
        ∑ a ∈ Finset.range (4 * 5 ^ k),
          if (2 ^ (a + 1) * y.val) % 5 = 1 then
            (5 / (2 : ℝ) ^ (a + 1)) *
              quinticDensity k (((2 ^ (a + 1) * y.val - 1) / 5 : ℕ) : ZMod (5 ^ k))
          else 0

private lemma quinticDensity_nonneg (k : ℕ) (y : ZMod (5 ^ k)) : 0 ≤ quinticDensity k y := by
  induction k with
  | zero => simp [quinticDensity]
  | succ k ih =>
    unfold quinticDensity
    split_ifs
    · rfl
    · refine mul_nonneg ?_ (Finset.sum_nonneg fun a _ => ?_)
      · have hlt : ((2 : ℝ)⁻¹) ^ (4 * 5 ^ k) < 1 :=
          pow_lt_one₀ (by positivity) (by norm_num) (by positivity)
        have : 0 < 1 - ((2 : ℝ)⁻¹) ^ (4 * 5 ^ k) := by linarith
        positivity
      · split_ifs
        · exact mul_nonneg (by positivity) (ih _)
        · rfl

/-- Exact quintic (`5x+1`) shortcut recurrence:
`ρ_{k+1}^{(5)}(y) = (1/2) ρ_{k+1}^{(5)}(2y) + 1_{(2y)%5 = 1} (5/2) ρ_k^{(5)}((2y-1)/5)`. -/
theorem quinticDensity_shortcut_step (k : ℕ) (y : ZMod (5 ^ (k + 1))) :
    quinticDensity (k + 1) y =
      (1 / 2 : ℝ) * quinticDensity (k + 1) (2 * y) +
      if (2 * y.val) % 5 = 1 then
        (5 / 2 : ℝ) * quinticDensity k (((2 * y.val - 1) / 5 : ℕ) : ZMod (5 ^ k))
      else 0 := by
  by_cases h5 : 5 ∣ y.val
  · have h5_2y : 5 ∣ (2 * y).val := by
      have hcast : (2 * y : ZMod (5 ^ (k + 1))) = ((2 * y.val : ℕ) : ZMod (5 ^ (k + 1))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast]
      have hd : 5 ∣ 5 ^ (k + 1) := dvd_pow_self 5 (by omega)
      exact (Nat.dvd_mod_iff hd).mpr (dvd_mul_of_dvd_right h5 2)
    have hne : (2 * y.val) % 5 ≠ 1 := by omega
    unfold quinticDensity
    simp [h5, h5_2y, hne]
  · have h5_2y : ¬ 5 ∣ (2 * y).val := by
      have hcast : (2 * y : ZMod (5 ^ (k + 1))) = ((2 * y.val : ℕ) : ZMod (5 ^ (k + 1))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast]
      have hd : 5 ∣ 5 ^ (k + 1) := dvd_pow_self 5 (by omega)
      rw [Nat.dvd_mod_iff hd]
      intro hd2; exact h5 (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 5 2) hd2)
    set L := 4 * 5 ^ k
    have hL_pos : 0 < L := by dsimp only [L]; positivity
    have hcong_div5 : ∀ u v : ℕ, u % 5 ^ (k + 1) = v % 5 ^ (k + 1) →
        (u % 5 = v % 5) ∧ (u % 5 = 1 → (((u - 1) / 5 : ℕ) : ZMod (5 ^ k)) = (((v - 1) / 5 : ℕ) : ZMod (5 ^ k))) := by
      intro u v huv
      have hd : 5 ∣ 5 ^ (k + 1) := dvd_pow_self 5 (by omega)
      have h5m : u % 5 = v % 5 := by
        rw [← Nat.mod_mod_of_dvd u hd, huv, Nat.mod_mod_of_dvd v hd]
      refine ⟨h5m, fun hu1 => ?_⟩
      have hv1 : v % 5 = 1 := by omega
      rw [ZMod.natCast_eq_natCast_iff']
      have hp1 : 1 ≤ u % 5 ^ (k + 1) := by have := Nat.mod_mod_of_dvd u hd; omega
      have hp2 : 1 ≤ v % 5 ^ (k + 1) := by rw [← huv]; exact hp1
      have hdiv1 := Nat.div_add_mod u (5 ^ (k + 1))
      have hdiv2 := Nat.div_add_mod v (5 ^ (k + 1))
      have hsub1 : u - 1 = 5 ^ (k + 1) * (u / 5 ^ (k + 1)) + (u % 5 ^ (k + 1) - 1) := by omega
      have hsub2 : v - 1 = 5 ^ (k + 1) * (v / 5 ^ (k + 1)) + (v % 5 ^ (k + 1) - 1) := by omega
      have hsub : (u - 1) % (5 * 5 ^ k) = (v - 1) % (5 * 5 ^ k) := by
        rw [← pow_succ', hsub1, hsub2, Nat.mul_add_mod, Nat.mul_add_mod, huv]
      have hmul1 : (u - 1) % (5 * 5 ^ k) = 5 * (((u - 1) / 5) % 5 ^ k) := by
        conv_lhs => rw [show u - 1 = 5 * ((u - 1) / 5) by omega]
        rw [Nat.mul_mod_mul_left]
      have hmul2 : (v - 1) % (5 * 5 ^ k) = 5 * (((v - 1) / 5) % 5 ^ k) := by
        conv_lhs => rw [show v - 1 = 5 * ((v - 1) / 5) by omega]
        rw [Nat.mul_mod_mul_left]
      omega
    -- Define term `f a := if (2^(a+1)*y.val)%5 = 1 then (5/2^(a+1)) * ρ_k((2^(a+1)*y.val - 1)/5) else 0`.
    let f : ℕ → ℝ := fun a =>
      if (2 ^ (a + 1) * y.val) % 5 = 1 then
        (5 / (2 : ℝ) ^ (a + 1)) *
          quinticDensity k (((2 ^ (a + 1) * y.val - 1) / 5 : ℕ) : ZMod (5 ^ k))
      else 0
    have h2y_term : ∀ a : ℕ,
        (1 / 2 : ℝ) * (if (2 ^ (a + 1) * (2 * y).val) % 5 = 1 then
          (5 / (2 : ℝ) ^ (a + 1)) *
            quinticDensity k (((2 ^ (a + 1) * (2 * y).val - 1) / 5 : ℕ) : ZMod (5 ^ k))
        else 0) = f (a + 1) := by
      intro a
      have h2eq : (2 * y).val % 5 ^ (k + 1) = (2 * y.val) % 5 ^ (k + 1) := by
        have hcast : (2 * y : ZMod (5 ^ (k + 1))) = ((2 * y.val : ℕ) : ZMod (5 ^ (k + 1))) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hcast, ZMod.val_natCast, Nat.mod_mod]
      have hmul : (2 ^ (a + 1) * (2 * y).val) % 5 ^ (k + 1) = (2 ^ (a + 2) * y.val) % 5 ^ (k + 1) := by
        rw [Nat.mul_mod, h2eq, ← Nat.mul_mod, show 2 ^ (a + 1) * (2 * y.val) = 2 ^ (a + 2) * y.val by
          rw [pow_succ' 2 (a + 1)]; ring]
      obtain ⟨h5m, hq⟩ := hcong_div5 _ _ hmul
      dsimp only [f]
      rw [h5m]
      split_ifs with h1
      · rw [hq (by rw [h5m]; exact h1), pow_succ 2 (a + 1)]; ring
      · ring
    have hfL : f L = ((2 : ℝ)⁻¹) ^ L * f 0 := by
      have hper : (2 ^ (L + 1) * y.val) % 5 ^ (k + 1) = (2 * y.val) % 5 ^ (k + 1) := by
        have h2L : (2 : ZMod (5 ^ (k + 1))) ^ L = 1 := two_pow_quinticPeriod_eq_one k
        have hcast : ((2 ^ (L + 1) * y.val : ℕ) : ZMod (5 ^ (k + 1))) = ((2 * y.val : ℕ) : ZMod (5 ^ (k + 1))) := by
          push_cast; rw [pow_succ (2 : ZMod (5 ^ (k + 1))) L, h2L, one_mul]
        exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
      obtain ⟨h5m, hq⟩ := hcong_div5 _ _ hper
      dsimp only [f]
      simp only [Nat.zero_add, pow_one] at h5m hq ⊢
      rw [h5m]
      split_ifs with h1
      · rw [hq (by rw [h5m]; exact h1), pow_succ, inv_pow]; ring
      · ring
    -- Shift sum: `∑_{a < L} f (a + 1) = ∑_{a < L} f a - f 0 + f L = ∑_{a < L} f a - (1 - 2^{-L}) f 0`!
    have hshift_sum : ∑ a ∈ Finset.range L, f (a + 1) =
        (∑ a ∈ Finset.range L, f a) - (1 - ((2 : ℝ)⁻¹) ^ L) * f 0 := by
      have h1 := Finset.sum_range_succ' f L
      have h2 := Finset.sum_range_succ f L
      linarith [hfL]
    have hqdef : ∀ z : ZMod (5 ^ (k + 1)), ¬ 5 ∣ z.val →
        quinticDensity (k + 1) z =
          (1 / (1 - ((2 : ℝ)⁻¹) ^ L)) *
            ∑ a ∈ Finset.range L,
              if (2 ^ (a + 1) * z.val) % 5 = 1 then
                (5 / (2 : ℝ) ^ (a + 1)) *
                  quinticDensity k (((2 ^ (a + 1) * z.val - 1) / 5 : ℕ) : ZMod (5 ^ k))
              else 0 := fun z hz => by
      conv_lhs => unfold quinticDensity
      simp only [hz, ↓reduceIte]; rfl
    have hden_ne : (1 - ((2 : ℝ)⁻¹) ^ L) ≠ 0 := by
      have hlt : ((2 : ℝ)⁻¹) ^ L < 1 := pow_lt_one₀ (by positivity) (by norm_num) hL_pos.ne'
      linarith
    have h2sum : (1 / 2 : ℝ) * ((1 / (1 - ((2 : ℝ)⁻¹) ^ L)) *
        ∑ a ∈ Finset.range L,
          if (2 ^ (a + 1) * (2 * y).val) % 5 = 1 then
            (5 / (2 : ℝ) ^ (a + 1)) *
              quinticDensity k (((2 ^ (a + 1) * (2 * y).val - 1) / 5 : ℕ) : ZMod (5 ^ k))
          else 0) =
        (1 / (1 - ((2 : ℝ)⁻¹) ^ L)) * ∑ a ∈ Finset.range L, f (a + 1) := by
      rw [← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun a _ => h2y_term a
    have hf0_eq : (if (2 * y.val) % 5 = 1 then
        (5 / 2 : ℝ) * quinticDensity k (((2 * y.val - 1) / 5 : ℕ) : ZMod (5 ^ k)) else 0) = f 0 := by
      dsimp only [f]; simp
    rw [hqdef y h5, hqdef (2 * y) h5_2y, h2sum, hshift_sum, hf0_eq]
    change (1 / (1 - ((2 : ℝ)⁻¹) ^ L)) * ∑ a ∈ Finset.range L, f a = _
    have h12 : ((2 : ℝ)⁻¹) = (1 / 2 : ℝ) := by norm_num
    rw [h12] at hden_ne ⊢
    field_simp [hden_ne]
    ring

/-- Second moment of the quintic `5x+1` density on `ZMod (5^k)`. -/
noncomputable def quinticSecondMoment (k : ℕ) : ℝ :=
  (1 / (5 : ℝ) ^ k) * ∑ y : ZMod (5 ^ k), (quinticDensity k y) ^ 2

/-- Bijection `y ↦ 2 * y` on `ZMod (5^k)`. -/
private def mulTwoZMod5Equiv (k : ℕ) : ZMod (5 ^ k) ≃ ZMod (5 ^ k) :=
  let hcop : Nat.Coprime 2 (5 ^ k) := Nat.Coprime.pow_right k (by decide : Nat.Coprime 2 5)
  let u2 : (ZMod (5 ^ k))ˣ := ZMod.unitOfCoprime 2 hcop
  { toFun := fun y => (2 : ZMod (5 ^ k)) * y
    invFun := fun y => ((u2⁻¹ : (ZMod (5 ^ k))ˣ) : ZMod (5 ^ k)) * y
    left_inv := fun y => by
      dsimp only
      have hu : (u2 : ZMod (5 ^ k)) = 2 := by simp [u2, ZMod.coe_unitOfCoprime]
      rw [← hu, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    right_inv := fun y => by
      dsimp only
      have hu : (u2 : ZMod (5 ^ k)) = 2 := by simp [u2, ZMod.coe_unitOfCoprime]
      rw [← hu, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] }

/-- **Quintic `5x+1` Supercritical Contrast (`1/4 + 5/4 = 3/2 > 1` vs `1/4 + 3/4 = 1`):**
For `5x+1`, the squared shortcut recurrence gives `(3/4) M_{k+1}^{(5)} ≥ (5/4) M_k^{(5)}`,
forcing exponential blow-up `M_k^{(5)} ≥ (5/3)^k` with exact level-1 moment `M_1^{(5)} = 17/9`,
in sharp contrast to `3x+1`'s critical balance `1/4 + 3/4 = 1` and linear growth `M_k = Θ(k)`. -/
theorem quintic_second_moment_supercritical :
    ((1 / 4 : ℝ) + 3 / 4 = 1 ∧ (1 / 4 : ℝ) + 5 / 4 = 3 / 2) ∧
    quinticSecondMoment 1 = 17 / 9 ∧
    ∀ k : ℕ, (5 / 3 : ℝ) ^ k ≤ quinticSecondMoment k := by
  have hstep : ∀ k : ℕ, (5 / 3 : ℝ) * quinticSecondMoment k ≤ quinticSecondMoment (k + 1) := by
    intro k
    have hsq : ∀ y : ZMod (5 ^ (k + 1)),
        (1 / 4 : ℝ) * (quinticDensity (k + 1) (2 * y)) ^ 2 +
        (if (2 * y.val) % 5 = 1 then
          (25 / 4 : ℝ) * (quinticDensity k (((2 * y.val - 1) / 5 : ℕ) : ZMod (5 ^ k))) ^ 2
        else 0) ≤ (quinticDensity (k + 1) y) ^ 2 := by
      intro y
      rw [quinticDensity_shortcut_step k y]
      have hnn1 : 0 ≤ quinticDensity (k + 1) (2 * y) := quinticDensity_nonneg _ _
      have hnn2 : 0 ≤ quinticDensity k (((2 * y.val - 1) / 5 : ℕ) : ZMod (5 ^ k)) :=
        quinticDensity_nonneg _ _
      split_ifs
      · nlinarith [mul_nonneg hnn1 hnn2]
      · nlinarith
    have hsum_2y : ∑ y : ZMod (5 ^ (k + 1)), (quinticDensity (k + 1) (2 * y)) ^ 2 =
        ∑ y : ZMod (5 ^ (k + 1)), (quinticDensity (k + 1) y) ^ 2 :=
      Fintype.sum_equiv (mulTwoZMod5Equiv (k + 1)) _ _ (fun _ => rfl)
    have hsum_pre : ∑ y : ZMod (5 ^ (k + 1)),
          (if (2 * y.val) % 5 = 1 then
            (quinticDensity k (((2 * y.val - 1) / 5 : ℕ) : ZMod (5 ^ k))) ^ 2
          else 0) =
        ∑ z : ZMod (5 ^ k), (quinticDensity k z) ^ 2 := by
      have hbi : ∑ y : ZMod (5 ^ (k + 1)),
            (if (2 * y.val) % 5 = 1 then
              (quinticDensity k (((2 * y.val - 1) / 5 : ℕ) : ZMod (5 ^ k))) ^ 2
            else 0) =
          ∑ q ∈ Finset.range (5 ^ k), (quinticDensity k ((2 * q + 1 : ℕ) : ZMod (5 ^ k))) ^ 2 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun y _ => y.val / 5) ?_ ?_ ?_ ?_
        · intro y hy
          rw [Finset.mem_filter] at hy
          rw [Finset.mem_range]
          have hlt := ZMod.val_lt y
          have hp : 5 ^ (k + 1) = 5 ^ k * 5 := pow_succ 5 k
          omega
        · intro y₁ hy₁ y₂ hy₂ hdiv
          rw [Finset.mem_filter] at hy₁ hy₂
          apply ZMod.val_injective; omega
        · intro q hq
          rw [Finset.mem_range] at hq
          have hlt : 5 * q + 3 < 5 ^ (k + 1) := by rw [pow_succ]; omega
          refine ⟨((5 * q + 3 : ℕ) : ZMod (5 ^ (k + 1))), ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [ZMod.val_natCast_of_lt hlt]; omega
          · rw [ZMod.val_natCast_of_lt hlt]; omega
        · intro y hy
          rw [Finset.mem_filter] at hy
          have hEq : (2 * y.val - 1) / 5 = 2 * (y.val / 5) + 1 := by omega
          rw [hEq]
      rw [hbi]
      have hfin : ∑ q ∈ Finset.range (5 ^ k), (quinticDensity k ((2 * q + 1 : ℕ) : ZMod (5 ^ k))) ^ 2 =
          ∑ z : ZMod (5 ^ k), (quinticDensity k (2 * z + 1)) ^ 2 := by
        refine Finset.sum_bij (fun q _ => (q : ZMod (5 ^ k))) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro q₁ hq₁ q₂ hq₂ heq
          rw [Finset.mem_range] at hq₁ hq₂
          have h1 := congrArg ZMod.val heq
          rwa [ZMod.val_natCast_of_lt hq₁, ZMod.val_natCast_of_lt hq₂] at h1
        · intro z _
          exact ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
        · intro q _; push_cast; rfl
      rw [hfin]
      let eShift : ZMod (5 ^ k) ≃ ZMod (5 ^ k) :=
        (mulTwoZMod5Equiv k).trans (Equiv.addRight (1 : ZMod (5 ^ k)))
      exact Fintype.sum_equiv eShift _ _ (fun _ => rfl)
    have hsum_le : (1 / 4 : ℝ) * ∑ y : ZMod (5 ^ (k + 1)), (quinticDensity (k + 1) y) ^ 2 +
        (25 / 4 : ℝ) * ∑ z : ZMod (5 ^ k), (quinticDensity k z) ^ 2 ≤
        ∑ y : ZMod (5 ^ (k + 1)), (quinticDensity (k + 1) y) ^ 2 := by
      calc (1 / 4 : ℝ) * ∑ y : ZMod (5 ^ (k + 1)), (quinticDensity (k + 1) y) ^ 2 +
            (25 / 4 : ℝ) * ∑ z : ZMod (5 ^ k), (quinticDensity k z) ^ 2
          = ∑ y : ZMod (5 ^ (k + 1)),
              ((1 / 4 : ℝ) * (quinticDensity (k + 1) (2 * y)) ^ 2 +
              (if (2 * y.val) % 5 = 1 then
                (25 / 4 : ℝ) * (quinticDensity k (((2 * y.val - 1) / 5 : ℕ) : ZMod (5 ^ k))) ^ 2
              else 0)) := by
            rw [← hsum_2y, ← hsum_pre, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
        _ ≤ ∑ y : ZMod (5 ^ (k + 1)), (quinticDensity (k + 1) y) ^ 2 :=
            Finset.sum_le_sum fun y _ => hsq y
    unfold quinticSecondMoment
    rw [pow_succ]
    have h5pos : (0 : ℝ) < (5 : ℝ) ^ k := by positivity
    have hdiv := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 1 / ((5 : ℝ) ^ k * 5) by positivity)
    have hrew : 1 / ((5 : ℝ) ^ k * 5) * ((25 / 4 : ℝ) * ∑ z : ZMod (5 ^ k), (quinticDensity k z) ^ 2) =
        (5 / 4 : ℝ) * ((1 / (5 : ℝ) ^ k) * ∑ z : ZMod (5 ^ k), (quinticDensity k z) ^ 2) := by
      field_simp; ring
    have hrew2 : 1 / ((5 : ℝ) ^ k * 5) * ((1 / 4 : ℝ) * ∑ y : ZMod (5 ^ (k + 1)), (quinticDensity (k + 1) y) ^ 2) =
        (1 / 4 : ℝ) * ((1 / ((5 : ℝ) ^ k * 5)) * ∑ y : ZMod (5 ^ (k + 1)), (quinticDensity (k + 1) y) ^ 2) := by
      ring
    linarith
  have hM0 : quinticSecondMoment 0 = 1 := by
    unfold quinticSecondMoment
    have h1 : ∑ y : ZMod 1, (quinticDensity 0 y) ^ 2 = 1 := by simp [quinticDensity]
    simpa using h1
  have hM1 : quinticSecondMoment 1 = 17 / 9 := by
    have e0 : quinticDensity 1 (0 : ZMod 5) = 0 := by unfold quinticDensity; simp
    have e1 : quinticDensity 1 (1 : ZMod 5) = (1 / 2 : ℝ) * quinticDensity 1 (2 : ZMod 5) := by
      have h := quinticDensity_shortcut_step 0 (1 : ZMod 5)
      have hv : (1 : ZMod 5).val = 1 := by decide
      have hm : (2 : ZMod 5) * (1 : ZMod 5) = (2 : ZMod 5) := by decide
      rw [hv, hm] at h; norm_num at h; exact h
    have e2 : quinticDensity 1 (2 : ZMod 5) = (1 / 2 : ℝ) * quinticDensity 1 (4 : ZMod 5) := by
      have h := quinticDensity_shortcut_step 0 (2 : ZMod 5)
      have hv : (2 : ZMod 5).val = 2 := by decide
      have hm : (2 : ZMod 5) * (2 : ZMod 5) = (4 : ZMod 5) := by decide
      rw [hv, hm] at h; norm_num at h; exact h
    have e4 : quinticDensity 1 (4 : ZMod 5) = (1 / 2 : ℝ) * quinticDensity 1 (3 : ZMod 5) := by
      have h := quinticDensity_shortcut_step 0 (4 : ZMod 5)
      have hv : (4 : ZMod 5).val = 4 := by decide
      have hm : (2 : ZMod 5) * (4 : ZMod 5) = (3 : ZMod 5) := by decide
      rw [hv, hm] at h; norm_num at h; exact h
    have e3 : quinticDensity 1 (3 : ZMod 5) = (1 / 2 : ℝ) * quinticDensity 1 (1 : ZMod 5) + 5 / 2 := by
      have h := quinticDensity_shortcut_step 0 (3 : ZMod 5)
      have hv : (3 : ZMod 5).val = 3 := by decide
      have hm : (2 : ZMod 5) * (3 : ZMod 5) = (1 : ZMod 5) := by decide
      have h0 : quinticDensity 0 (((2 * 3 - 1) / 5 : ℕ) : ZMod (5 ^ 0)) = 1 := rfl
      rw [hv, hm, h0] at h; norm_num at h; exact h
    have v3 : quinticDensity 1 (3 : ZMod 5) = 8 / 3 := by linarith
    have v4 : quinticDensity 1 (4 : ZMod 5) = 4 / 3 := by linarith
    have v2 : quinticDensity 1 (2 : ZMod 5) = 2 / 3 := by linarith
    have v1 : quinticDensity 1 (1 : ZMod 5) = 1 / 3 := by linarith
    unfold quinticSecondMoment
    have hsum : ∑ y : ZMod (5 ^ 1), (quinticDensity 1 y) ^ 2 =
        (quinticDensity 1 0) ^ 2 + (quinticDensity 1 1) ^ 2 + (quinticDensity 1 2) ^ 2 +
        (quinticDensity 1 3) ^ 2 + (quinticDensity 1 4) ^ 2 := by
      change ∑ y : Fin 5, (quinticDensity 1 y) ^ 2 = _
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      change (quinticDensity 1 0) ^ 2 + ((quinticDensity 1 1) ^ 2 + ((quinticDensity 1 2) ^ 2 +
        ((quinticDensity 1 3) ^ 2 + (quinticDensity 1 4) ^ 2))) = _
      ring
    rw [pow_one, hsum, e0, v1, v2, v3, v4]; norm_num
  have hexp : ∀ k : ℕ, (5 / 3 : ℝ) ^ k ≤ quinticSecondMoment k := by
    intro k
    induction k with
    | zero => rw [pow_zero, hM0]
    | succ k ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (hstep k)
  exact ⟨⟨by norm_num, by norm_num⟩, hM1, hexp⟩

/-! ### Section 2.2: Grounded Conserved Currents, Tent/Ramp Functional, Terras Bijection, & Shell Energy -/

/-- Grounded conserved-current operator `(J j)(m) = j(m) - j(2m) - 1_{m % 3 = 2} j((2m-1)/3)`. -/
def currOp (j : ℕ → ℝ) (m : ℕ) : ℝ :=
  j m - j (2 * m) - if m % 3 = 2 then j ((2 * m - 1) / 3) else 0

/-- A grounded conserved current satisfies `j(0) = j(1) = 0` and `(J j)(m) = 0` for all `m ≥ 1`. -/
def IsGroundedConserved (j : ℕ → ℝ) : Prop :=
  j 0 = 0 ∧ j 1 = 0 ∧ ∀ m ≥ 1, currOp j m = 0

/-- Weighted quadratic energy density at `n ≥ 16`: `n |j(n)|^2 / (log n * (log log n)^b)`. -/
noncomputable def energyTerm (b : ℝ) (j : ℕ → ℝ) (n : ℕ) : ENNReal :=
  if 16 ≤ n then
    ENNReal.ofReal ((n : ℝ) * |j n| ^ 2 / (Real.log (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ b))
  else 0

/-- Total weighted quadratic energy `E_b(j) = ∑'_{n ≥ 16} n |j(n)|^2 / (log n * (log log n)^b)`. -/
noncomputable def energyENN (b : ℝ) (j : ℕ → ℝ) : ENNReal :=
  ∑' n : ℕ, energyTerm b j n

/-- Absence of nontrivial cycles directly on frozen `Collatz.iter`. -/
def NoNontrivialCollatzCycles : Prop :=
  ∀ x > 0, (∃ k > 0, Collatz.iter k x = x) → x = 1 ∨ x = 2 ∨ x = 4

/-- Dyadic-log shell energy `E_N(j) = ∑_{2^N ≤ n < 2^{2N}} n |j(n)|^2`. -/
noncomputable def shellEnergy (j : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)), (n : ℝ) * |j n| ^ 2

/-- A positive integer `v ≥ 1` is nonperiodic under the shortcut map `T`. -/
def IsNonperiodicShortcut (v : ℕ) : Prop :=
  1 ≤ v ∧ ∀ k > 0, T^[k] v ≠ v

/-- Inverse cone of `v` under `T`: all `n` whose forward `T`-orbit hits `v`. -/
def InConeT (v n : ℕ) : Prop :=
  ∃ d : ℕ, T^[d] n = v

private lemma T_zero : T 0 = 0 := by unfold T; simp

private lemma T_iter_zero (d : ℕ) : T^[d] 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', ih, T_zero]

private lemma T_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ T n := by
  unfold T; split_ifs <;> omega

private lemma T_iter_pos {n : ℕ} (hn : 1 ≤ n) (d : ℕ) : 1 ≤ T^[d] n := by
  induction d with
  | zero => exact hn
  | succ d ih => rw [Function.iterate_succ_apply']; exact T_pos ih

private lemma T_bounds {n : ℕ} (hn : 1 ≤ n) : n / 2 ≤ T n ∧ T n ≤ 2 * n := by
  unfold T; split_ifs <;> omega

private lemma T_two_mul_ge (n : ℕ) : n ≤ 2 * T n := by
  unfold T; split_ifs <;> omega

private lemma T_iter_mul_pow_ge (r n : ℕ) : n ≤ 2 ^ r * T^[r] n := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, pow_succ']
    have h1 := ih (T n)
    have h2 := T_two_mul_ge n
    nlinarith

private lemma T_iter_le_two_pow_mul {n : ℕ} (hn : 1 ≤ n) (r : ℕ) : T^[r] n ≤ 2 ^ r * n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    have h1 := (T_bounds (T_iter_pos hn r)).2
    nlinarith

private lemma T_preimages_iff {n m : ℕ} (hm : 1 ≤ m) :
    T n = m ↔ n = 2 * m ∨ (m % 3 = 2 ∧ n = (2 * m - 1) / 3) := by
  constructor
  · intro h; unfold T at h; split_ifs at h <;> omega
  · rintro (rfl | ⟨h3, rfl⟩)
    · unfold T; simp
    · unfold T
      have hodd : ¬ ((2 * m - 1) / 3) % 2 = 0 := by omega
      simp only [hodd, ↓reduceIte]; omega

private lemma T_preimages_ne {m : ℕ} (hm : 1 ≤ m) : 2 * m ≠ (2 * m - 1) / 3 := by omega

private lemma inConeT_pos {v n : ℕ} (hv : 1 ≤ v) (hn : InConeT v n) : 1 ≤ n := by
  obtain ⟨d, hd⟩ := hn
  by_contra h0
  have hn0 : n = 0 := by omega
  rw [hn0, T_iter_zero] at hd; omega

private lemma inConeT_not_T_v {v : ℕ} (hv : IsNonperiodicShortcut v) : ¬ InConeT v (T v) := by
  rintro ⟨d, hd⟩
  have : T^[d + 1] v = v := by rw [Function.iterate_succ_apply]; exact hd
  exact hv.2 (d + 1) (by omega) this

/-- Exact 1-step conservation telescoping on `InConeT v` for any finitely-supported test function `F`. -/
private lemma cone_one_step_sum {j : ℕ → ℝ} (hj : IsGroundedConserved j)
    {v : ℕ} (hv : IsNonperiodicShortcut v) {M : ℕ} (hM : v < M)
    {F : ℕ → ℝ} (hF : ∀ n ≥ M, F n = 0) :
    ∑ n ∈ (Finset.range (2 * M + 2)).filter (InConeT v), j n * (F (T n) - F n) =
      j v * F (T v) := by
  set S := (Finset.range (2 * M + 2)).filter (InConeT v)
  have hS_sub : ∑ n ∈ S, j n * (F (T n) - F n) =
      (∑ n ∈ S, j n * F (T n)) - ∑ n ∈ S, j n * F n := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [hS_sub]
  -- Split `n = v` from `S` in the first sum!
  have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨0, rfl⟩⟩
  rw [← Finset.add_sum_erase _ _ hvS]
  -- Show `∑ n ∈ S.erase v, j n * F (T n) = ∑ m ∈ S, j m * F m` by fiberwise grouping over `m = T n`!
  have hgroup : ∑ n ∈ S.erase v, j n * F (T n) = ∑ m ∈ S, j m * F m := by
    have hmaps : ∀ n ∈ S.erase v, T n ∈ S ∨ F (T n) = 0 := by
      intro n hn
      rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hn
      obtain ⟨hne, hlt, d, hd⟩ := hn
      have hd_pos : 1 ≤ d := by
        by_contra h0; have : d = 0 := by omega
        rw [this] at hd; exact hne hd
      have hcone_Tn : InConeT v (T n) := by
        refine ⟨d - 1, ?_⟩
        rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, show (d - 1) + 1 = d by omega]; exact hd
      by_cases hTn : T n < 2 * M + 2
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hTn, hcone_Tn⟩
      · right; exact hF (T n) (by omega)
    -- Restrict to `S₀ := (S.erase v).filter (fun n => T n ∈ S)` since outside it `F (T n) = 0`!
    set S₀ := (S.erase v).filter (fun n => T n ∈ S)
    have hS₀_eq : ∑ n ∈ S.erase v, j n * F (T n) = ∑ n ∈ S₀, j n * F (T n) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
      have hnotS : T n ∉ S := fun h => hnot (Finset.mem_filter.mpr ⟨hn, h⟩)
      rcases hmaps n hn with h | h0
      · exact (hnotS h).elim
      · rw [h0, mul_zero]
    rw [hS₀_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := T) (t := S)
      (fun n hn => (Finset.mem_filter.mp hn).2)]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hm
    have hm_pos : 1 ≤ m := inConeT_pos hv.1 hm.2
    by_cases hmM : M ≤ m
    · have hFm : F m = 0 := hF m hmM
      rw [hFm, mul_zero]
      exact Finset.sum_eq_zero fun n hn => by
        rw [Finset.mem_filter] at hn; rw [hn.2, hFm, mul_zero]
    · -- `m < M`, so BOTH `2 * m` and (if `m % 3 = 2`) `(2 * m - 1) / 3` lie in `S₀` with `T n = m`!
      have h2m_in : 2 * m ∈ S₀ ∧ T (2 * m) = m := by
        have hT : T (2 * m) = m := (T_preimages_iff hm_pos).mpr (Or.inl rfl)
        have hne : 2 * m ≠ v := by
          intro heq; rw [heq] at hT; exact inConeT_not_T_v hv (hT ▸ hm.2)
        have hcone : InConeT v (2 * m) := by
          obtain ⟨d, hd⟩ := hm.2
          exact ⟨d + 1, by rw [Function.iterate_succ_apply, hT]; exact hd⟩
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcone⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hT]; exact hm.1), by rw [hT]; exact hm.2⟩⟩, hT⟩
      by_cases h3 : m % 3 = 2
      · set p := (2 * m - 1) / 3
        have hp_in : p ∈ S₀ ∧ T p = m := by
          have hT : T p = m := (T_preimages_iff hm_pos).mpr (Or.inr ⟨h3, rfl⟩)
          have hne : p ≠ v := by
            intro heq; rw [heq] at hT; exact inConeT_not_T_v hv (hT ▸ hm.2)
          have hcone : InConeT v p := by
            obtain ⟨d, hd⟩ := hm.2
            exact ⟨d + 1, by rw [Function.iterate_succ_apply, hT]; exact hd⟩
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcone⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hT]; exact hm.1), by rw [hT]; exact hm.2⟩⟩, hT⟩
        have hfib : S₀.filter (fun n => T n = m) = {2 * m, p} := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hTn⟩
            rcases (T_preimages_iff hm_pos).mp hTn with rfl | ⟨_, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact h2m_in
            · exact hp_in
        rw [hfib, Finset.sum_pair (T_preimages_ne hm_pos), h2m_in.2, hp_in.2]
        have hcons := hj.2.2 m hm_pos
        unfold currOp at hcons
        simp only [h3, ↓reduceIte] at hcons
        have hj_eq : j m = j (2 * m) + j p := by linarith
        rw [hj_eq]; ring
      · have hfib : S₀.filter (fun n => T n = m) = {2 * m} := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hTn⟩
            rcases (T_preimages_iff hm_pos).mp hTn with rfl | ⟨hc, _⟩
            · rfl
            · exact (h3 hc).elim
          · rintro rfl; exact h2m_in
        rw [hfib, Finset.sum_singleton, h2m_in.2]
        have hcons := hj.2.2 m hm_pos
        unfold currOp at hcons
        simp only [h3, ↓reduceIte] at hcons
        have hj_eq : j m = j (2 * m) := by linarith
        rw [hj_eq]
  rw [hgroup]; ring

/-- Exact `r`-step conservation telescoping on `InConeT v`. -/
private lemma cone_iter_step_sum {j : ℕ → ℝ} (hj : IsGroundedConserved j)
    {v : ℕ} (hv : IsNonperiodicShortcut v) {M r : ℕ} (hM : v < M)
    {F : ℕ → ℝ} (hF : ∀ n ≥ M, F n = 0) :
    ∑ n ∈ (Finset.range (2 ^ (r + 1) * M + 2)).filter (InConeT v),
        j n * (F (T^[r] n) - F n) =
      j v * ∑ t ∈ Finset.range r, F (T^[t + 1] v) := by
  set R := 2 ^ (r + 1) * M + 2
  have hterm : ∀ t < r,
      ∑ n ∈ (Finset.range R).filter (InConeT v), j n * (F (T^[t + 1] n) - F (T^[t] n)) =
        j v * F (T^[t + 1] v) := by
    intro t ht
    set F_t : ℕ → ℝ := fun n => F (T^[t] n)
    set M_t : ℕ := 2 ^ t * M
    have hMt_gt : v < M_t := by
      have : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
      dsimp only [M_t]; nlinarith
    have hFt_zero : ∀ n ≥ M_t, F_t n = 0 := by
      intro n hn
      apply hF
      have hge := T_iter_mul_pow_ge t n
      have h2pos : 0 < 2 ^ t := by positivity
      dsimp only [M_t] at hn
      nlinarith
    have h1 := cone_one_step_sum hj hv hMt_gt hFt_zero
    have hsub : (Finset.range (2 * M_t + 2)).filter (InConeT v) ⊆ (Finset.range R).filter (InConeT v) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn ⊢
      refine ⟨?_, hn.2⟩
      have hpow : 2 ^ (t + 1) ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp only [R, M_t] at hn ⊢
      rw [pow_succ'] at hpow
      nlinarith
    have hext : ∑ n ∈ (Finset.range R).filter (InConeT v), j n * (F_t (T n) - F_t n) =
        ∑ n ∈ (Finset.range (2 * M_t + 2)).filter (InConeT v), j n * (F_t (T n) - F_t n) := by
      symm
      refine Finset.sum_subset hsub fun n hn hnot => ?_
      rw [Finset.mem_filter, Finset.mem_range] at hn
      have hge : 2 * M_t + 2 ≤ n := by
        by_contra hlt
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn.2⟩)
      have h0a : F_t n = 0 := hFt_zero n (by omega)
      have h0b : F_t (T n) = 0 := hFt_zero (T n) (by have := T_two_mul_ge n; omega)
      rw [h0a, h0b, sub_self, mul_zero]
    have hrew : ∀ n, F_t (T n) - F_t n = F (T^[t + 1] n) - F (T^[t] n) := fun n => by
      dsimp only [F_t]; rw [Function.iterate_succ_apply]
    simp_rw [← hrew]
    rw [hext, h1]
    dsimp only [F_t]; rw [Function.iterate_succ_apply]
  calc ∑ n ∈ (Finset.range R).filter (InConeT v), j n * (F (T^[r] n) - F n)
      = ∑ n ∈ (Finset.range R).filter (InConeT v),
          ∑ t ∈ Finset.range r, j n * (F (T^[t + 1] n) - F (T^[t] n)) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun t => F (T^[t] n)) r, Function.iterate_zero_apply]
    _ = ∑ t ∈ Finset.range r, ∑ n ∈ (Finset.range R).filter (InConeT v),
          j n * (F (T^[t + 1] n) - F (T^[t] n)) := Finset.sum_comm
    _ = ∑ t ∈ Finset.range r, j v * F (T^[t + 1] v) :=
        Finset.sum_congr rfl fun t ht => hterm t (Finset.mem_range.mp ht)
    _ = j v * ∑ t ∈ Finset.range r, F (T^[t + 1] v) := (Finset.mul_sum _ _ _).symm

/-- Piecewise-linear tent `ψ(x) = max 0 (4 - 16 |x - 3/2|)` supported on `[5/4, 7/4]`,
with `0 ≤ ψ ≤ 4`, `16`-Lipschitz, and integral `1`. -/
noncomputable def tentPsi (x : ℝ) : ℝ := max 0 (4 - 16 * |x - 3 / 2|)

/-- Exact antiderivative ramp `Φ(x) = ∫_x^∞ ψ(s) ds` as an explicit piecewise quadratic:
`1` on `(-∞, 5/4]`, `0` on `[7/4, ∞)`, and `Φ'(x) = -ψ(x)`. -/
noncomputable def rampPhi (x : ℝ) : ℝ :=
  if x ≤ 5 / 4 then 1
  else if x ≤ 3 / 2 then 1 - 8 * (x - 5 / 4) ^ 2
  else if x ≤ 7 / 4 then 8 * (7 / 4 - x) ^ 2
  else 0

private lemma tentPsi_nonneg (x : ℝ) : 0 ≤ tentPsi x := le_max_left _ _

private lemma tentPsi_le_four (x : ℝ) : tentPsi x ≤ 4 := by
  unfold tentPsi; exact max_le (by norm_num) (by linarith [abs_nonneg (x - 3 / 2)])

private lemma tentPsi_zero_of_le (x : ℝ) (hx : x ≤ 5 / 4) : tentPsi x = 0 := by
  unfold tentPsi
  have h : |x - 3 / 2| = 3 / 2 - x := by rw [abs_of_nonpos (by linarith)]; ring
  rw [h]; exact max_eq_left (by linarith)

private lemma tentPsi_zero_of_ge (x : ℝ) (hx : 7 / 4 ≤ x) : tentPsi x = 0 := by
  unfold tentPsi
  have h : |x - 3 / 2| = x - 3 / 2 := abs_of_nonneg (by linarith)
  rw [h]; exact max_eq_left (by linarith)

private lemma tentPsi_lipschitz (x y : ℝ) : |tentPsi x - tentPsi y| ≤ 16 * |x - y| := by
  unfold tentPsi
  have h1 : |max (0 : ℝ) (4 - 16 * |x - 3 / 2|) - max (0 : ℝ) (4 - 16 * |y - 3 / 2|)| ≤
      |(4 - 16 * |x - 3 / 2|) - (4 - 16 * |y - 3 / 2|)| := by
    rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
    exact abs_max_sub_max_le_abs _ _ _
  have h2 : |(4 - 16 * |x - 3 / 2|) - (4 - 16 * |y - 3 / 2|)| = 16 * |(|x - 3 / 2| - |y - 3 / 2|)| := by
    have : (4 - 16 * |x - 3 / 2|) - (4 - 16 * |y - 3 / 2|) = -16 * (|x - 3 / 2| - |y - 3 / 2|) := by ring
    rw [this, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
  have h3 : |(|x - 3 / 2| - |y - 3 / 2|)| ≤ |x - y| := by
    simpa [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x - 3 / 2) (y - 3 / 2)
  linarith

private lemma rampPhi_taylor (x y : ℝ) :
    |rampPhi y - rampPhi x + (y - x) * tentPsi x| ≤ 24 * (y - x) ^ 2 := by
  -- First prove `|Φ y - Φ x + (y - x) * ψ x| ≤ 8 * (y - x)^2` whenever `x ≤ y`.
  have hle : ∀ a b : ℝ, a ≤ b → |rampPhi b - rampPhi a + (b - a) * tentPsi a| ≤ 8 * (b - a) ^ 2 := by
    intro a b hab
    rw [abs_le]
    unfold rampPhi
    by_cases ha1 : a ≤ 5 / 4
    · have hpa : tentPsi a = 0 := tentPsi_zero_of_le a ha1
      rw [hpa, mul_zero, add_zero]; simp only [ha1, ↓reduceIte]
      by_cases hb1 : b ≤ 5 / 4
      · simp only [hb1, ↓reduceIte]; constructor <;> nlinarith only [hab]
      · push Not at hb1
        by_cases hb2 : b ≤ 3 / 2
        · simp only [not_le.mpr hb1, hb2, ↓reduceIte]; constructor <;> nlinarith only [ha1, hb1, hb2]
        · push Not at hb2
          by_cases hb3 : b ≤ 7 / 4
          · simp only [not_le.mpr hb1, not_le.mpr hb2, hb3, ↓reduceIte]
            constructor <;> nlinarith only [ha1, hb2, hb3]
          · push Not at hb3
            simp only [not_le.mpr hb1, not_le.mpr hb2, not_le.mpr hb3, ↓reduceIte]
            constructor <;> nlinarith only [ha1, hb3]
    · push Not at ha1
      by_cases ha2 : a ≤ 3 / 2
      · have hpa : tentPsi a = 16 * (a - 5 / 4) := by
          unfold tentPsi
          have habs : |a - 3 / 2| = 3 / 2 - a := by rw [abs_of_nonpos (by linarith)]; ring
          rw [habs, max_eq_right (by linarith)]; ring
        rw [hpa]; simp only [not_le.mpr ha1, ha2, ↓reduceIte]
        have hb1 : ¬ b ≤ 5 / 4 := by linarith
        by_cases hb2 : b ≤ 3 / 2
        · simp only [hb1, hb2, ↓reduceIte]; constructor <;> nlinarith only [hab]
        · push Not at hb2
          by_cases hb3 : b ≤ 7 / 4
          · simp only [hb1, not_le.mpr hb2, hb3, ↓reduceIte]
            constructor <;> nlinarith only [ha1, ha2, hb2, hb3]
          · push Not at hb3
            simp only [hb1, not_le.mpr hb2, not_le.mpr hb3, ↓reduceIte]
            constructor <;> nlinarith only [ha1, ha2, hb3]
      · push Not at ha2
        by_cases ha3 : a ≤ 7 / 4
        · have hpa : tentPsi a = 16 * (7 / 4 - a) := by
            unfold tentPsi
            have habs : |a - 3 / 2| = a - 3 / 2 := abs_of_nonneg (by linarith)
            rw [habs, max_eq_right (by linarith)]; ring
          rw [hpa]; simp only [not_le.mpr ha1, not_le.mpr ha2, ha3, ↓reduceIte]
          have hb1 : ¬ b ≤ 5 / 4 := by linarith
          have hb2 : ¬ b ≤ 3 / 2 := by linarith
          by_cases hb3 : b ≤ 7 / 4
          · simp only [hb1, hb2, hb3, ↓reduceIte]; constructor <;> nlinarith only [hab]
          · push Not at hb3
            simp only [hb1, hb2, not_le.mpr hb3, ↓reduceIte]
            constructor <;> nlinarith only [ha2, ha3, hb3]
        · push Not at ha3
          have hpa : tentPsi a = 0 := tentPsi_zero_of_ge a ha3.le
          rw [hpa, mul_zero, add_zero]
          have hb1 : ¬ b ≤ 5 / 4 := by linarith
          have hb2 : ¬ b ≤ 3 / 2 := by linarith
          have hb3 : ¬ b ≤ 7 / 4 := by linarith
          simp only [not_le.mpr ha1, not_le.mpr ha2, not_le.mpr ha3, hb1, hb2, hb3, ↓reduceIte]
          constructor <;> nlinarith only [hab]
  rcases le_total x y with hxy | hyx
  · exact (hle x y hxy).trans (by nlinarith [sq_nonneg (y - x)])
  · have h1 := hle y x hyx
    have h2 := tentPsi_lipschitz x y
    have hid : rampPhi y - rampPhi x + (y - x) * tentPsi x =
        -(rampPhi x - rampPhi y + (x - y) * tentPsi y) + (y - x) * (tentPsi x - tentPsi y) := by ring
    rw [hid]
    calc |-(rampPhi x - rampPhi y + (x - y) * tentPsi y) + (y - x) * (tentPsi x - tentPsi y)|
        ≤ |-(rampPhi x - rampPhi y + (x - y) * tentPsi y)| + |(y - x) * (tentPsi x - tentPsi y)| := abs_add_le _ _
      _ = |rampPhi x - rampPhi y + (x - y) * tentPsi y| + |y - x| * |tentPsi x - tentPsi y| := by rw [abs_neg, abs_mul]
      _ ≤ 8 * (x - y) ^ 2 + |y - x| * (16 * |x - y|) := by gcongr
      _ = 24 * (y - x) ^ 2 := by
          rw [abs_sub_comm y x, ← mul_assoc, mul_comm |x - y| 16, mul_assoc, ← sq, sq_abs]; ring

/-! #### Exact Binary Parity Vector, Affine Formula, Terras Bijection, & `parityLaw ≤ syrLaw` -/

/-- The `r`-step binary parity vector of `n` under the shortcut map `T`. -/
def parityVec (r n : ℕ) : Fin r → Bool :=
  fun j => decide (T^[j.1] n % 2 = 1)

/-- Number of `true` entries in a binary vector `v : Fin r → Bool`. -/
def vecOddCnt : ∀ r, (Fin r → Bool) → ℕ
  | 0, _ => 0
  | r + 1, v => vecOddCnt r (Fin.init v) + if v (Fin.last r) then 1 else 0

/-- Affine constant `C_r(v)` satisfying `2^r * T^[r] n = 3^{o_r(v)} * n + C_r(v)`. -/
def vecConst : ∀ r, (Fin r → Bool) → ℕ
  | 0, _ => 0
  | r + 1, v =>
    if v (Fin.last r) then 3 * vecConst r (Fin.init v) + 2 ^ r
    else vecConst r (Fin.init v)

private lemma parityVec_init (r n : ℕ) :
    Fin.init (parityVec (r + 1) n) = parityVec r n := by
  ext j; rfl

private lemma vecConst_add_two_pow_le (r : ℕ) (v : Fin r → Bool) :
    vecConst r v + 2 ^ r ≤ 3 ^ r := by
  induction r with
  | zero => simp [vecConst]
  | succ r ih =>
    unfold vecConst
    have h := ih (Fin.init v)
    split_ifs
    · rw [pow_succ' 3 r, pow_succ' 2 r]; omega
    · have h2 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide) r
      rw [pow_succ' 3 r, pow_succ' 2 r]; omega

private lemma vecOddCnt_succ (r : ℕ) (v : Fin (r + 1) → Bool) :
    vecOddCnt (r + 1) v = vecOddCnt r (Fin.init v) + if v (Fin.last r) then 1 else 0 := rfl

private lemma vecConst_succ (r : ℕ) (v : Fin (r + 1) → Bool) :
    vecConst (r + 1) v =
      if v (Fin.last r) then 3 * vecConst r (Fin.init v) + 2 ^ r else vecConst r (Fin.init v) := rfl

private lemma shortcut_affine_formula (r n : ℕ) :
    2 ^ r * T^[r] n = 3 ^ vecOddCnt r (parityVec r n) * n + vecConst r (parityVec r n) := by
  induction r with
  | zero => simp [vecOddCnt, vecConst]
  | succ r ih =>
    rw [Function.iterate_succ_apply', vecOddCnt_succ, vecConst_succ, parityVec_init]
    have hlast : parityVec (r + 1) n (Fin.last r) = decide (T^[r] n % 2 = 1) := rfl
    rw [hlast]
    by_cases hodd : T^[r] n % 2 = 1
    · have hT : 2 * T (T^[r] n) = 3 * T^[r] n + 1 := by
        change 2 * (if T^[r] n % 2 = 0 then T^[r] n / 2 else (3 * T^[r] n + 1) / 2) = 3 * T^[r] n + 1
        have hne0 : ¬ T^[r] n % 2 = 0 := by omega
        simp only [hne0, ↓reduceIte]; omega
      have hdec : decide (T^[r] n % 2 = 1) = true := decide_eq_true_iff.mpr hodd
      simp only [hdec, ↓reduceIte]
      calc 2 ^ (r + 1) * T (T^[r] n) = 2 ^ r * (2 * T (T^[r] n)) := by rw [pow_succ]; ring
        _ = 2 ^ r * (3 * T^[r] n + 1) := by rw [hT]
        _ = 3 * (2 ^ r * T^[r] n) + 2 ^ r := by ring
        _ = 3 * (3 ^ vecOddCnt r (parityVec r n) * n + vecConst r (parityVec r n)) + 2 ^ r := by rw [ih]
        _ = 3 ^ (vecOddCnt r (parityVec r n) + 1) * n + (3 * vecConst r (parityVec r n) + 2 ^ r) := by
            rw [pow_succ']; ring
    · have hT : 2 * T (T^[r] n) = T^[r] n := by
        change 2 * (if T^[r] n % 2 = 0 then T^[r] n / 2 else (3 * T^[r] n + 1) / 2) = T^[r] n
        have heq0 : T^[r] n % 2 = 0 := by omega
        simp only [heq0, ↓reduceIte]; omega
      have hdec : decide (T^[r] n % 2 = 1) = false := decide_eq_false_iff_not.mpr hodd
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, add_zero]
      calc 2 ^ (r + 1) * T (T^[r] n) = 2 ^ r * (2 * T (T^[r] n)) := by rw [pow_succ]; ring
        _ = 2 ^ r * T^[r] n := by rw [hT]
        _ = 3 ^ vecOddCnt r (parityVec r n) * n + vecConst r (parityVec r n) := ih

private lemma shortcut_add_pow_two (r n q : ℕ) :
    parityVec r (n + 2 ^ r * q) = parityVec r n ∧
    T^[r] (n + 2 ^ r * q) = T^[r] n + 3 ^ vecOddCnt r (parityVec r n) * q := by
  induction r generalizing q with
  | zero =>
    refine ⟨by ext j; exact j.elim0, by simp [vecOddCnt]⟩
  | succ r ih =>
    have hsplit : n + 2 ^ (r + 1) * q = n + 2 ^ r * (2 * q) := by rw [pow_succ]; ring
    rw [hsplit]
    obtain ⟨hp, hT⟩ := ih (2 * q)
    have hpar_r : T^[r] (n + 2 ^ r * (2 * q)) % 2 = T^[r] n % 2 := by
      rw [hT, show 3 ^ vecOddCnt r (parityVec r n) * (2 * q) =
        2 * (3 ^ vecOddCnt r (parityVec r n) * q) by ring]
      omega
    have hvec : parityVec (r + 1) (n + 2 ^ r * (2 * q)) = parityVec (r + 1) n := by
      ext j
      by_cases hlt : j.1 < r
      · exact congrFun hp ⟨j.1, hlt⟩
      · have hj : j.1 = r := by omega
        unfold parityVec; rw [hj, hpar_r]
    refine ⟨hvec, ?_⟩
    have haff1 := shortcut_affine_formula (r + 1) (n + 2 ^ r * (2 * q))
    have haff2 := shortcut_affine_formula (r + 1) n
    rw [hvec] at haff1
    have hpow_pos : 0 < 2 ^ (r + 1) := by positivity
    have hmul : 2 ^ (r + 1) * T^[r + 1] (n + 2 ^ r * (2 * q)) =
        2 ^ (r + 1) * (T^[r + 1] n + 3 ^ vecOddCnt (r + 1) (parityVec (r + 1) n) * q) := by
      calc 2 ^ (r + 1) * T^[r + 1] (n + 2 ^ r * (2 * q))
          = 3 ^ vecOddCnt (r + 1) (parityVec (r + 1) n) * (n + 2 ^ r * (2 * q)) +
              vecConst (r + 1) (parityVec (r + 1) n) := haff1
        _ = (3 ^ vecOddCnt (r + 1) (parityVec (r + 1) n) * n +
              vecConst (r + 1) (parityVec (r + 1) n)) +
              2 ^ (r + 1) * (3 ^ vecOddCnt (r + 1) (parityVec (r + 1) n) * q) := by
            rw [pow_succ]; ring
        _ = 2 ^ (r + 1) * T^[r + 1] n +
              2 ^ (r + 1) * (3 ^ vecOddCnt (r + 1) (parityVec (r + 1) n) * q) := by rw [← haff2]
        _ = _ := by ring
    exact Nat.eq_of_mul_eq_mul_left hpow_pos hmul

/-- **Exact Terras Bijection:** `n ↦ parityVec r n` is a bijection `Fin (2 ^ r) ≃ (Fin r → Bool)`. -/
private lemma terras_bijection (r : ℕ) :
    Function.Bijective (fun n : Fin (2 ^ r) => parityVec r n.1) := by
  have hsurj : Function.Surjective (fun n : Fin (2 ^ r) => parityVec r n.1) := by
    induction r with
    | zero =>
      intro v; exact ⟨⟨0, by decide⟩, by ext j; exact j.elim0⟩
    | succ r ih =>
      intro v
      obtain ⟨⟨n₀, hn₀⟩, hv₀⟩ := ih (Fin.init v)
      have hodd3 : 3 ^ vecOddCnt r (parityVec r n₀) % 2 = 1 :=
        Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
      have hshift := shortcut_add_pow_two r n₀ 1
      rw [mul_one] at hshift
      by_cases hmatch : decide (T^[r] n₀ % 2 = 1) = v (Fin.last r)
      · refine ⟨⟨n₀, by rw [pow_succ]; omega⟩, ?_⟩
        ext j
        by_cases hlt : j.1 < r
        · have := congrFun hv₀ ⟨j.1, hlt⟩; exact this
        · have hj : j = Fin.last r := Fin.ext (by simp; omega)
          rw [hj]; exact hmatch
      · refine ⟨⟨n₀ + 2 ^ r, by rw [pow_succ]; omega⟩, ?_⟩
        ext j
        by_cases hlt : j.1 < r
        · have h1 := congrFun hshift.1 ⟨j.1, hlt⟩
          have h2 := congrFun hv₀ ⟨j.1, hlt⟩
          exact h1.trans h2
        · have hj : j = Fin.last r := Fin.ext (by simp; omega)
          rw [hj]
          unfold parityVec
          simp only [Fin.val_last, hshift.2]
          cases hvb : v (Fin.last r) <;> simp_all <;> omega
  have hcard : Fintype.card (Fin (2 ^ r)) = Fintype.card (Fin r → Bool) := by
    simp [Fintype.card_fin, Fintype.card_bool]
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard⟩

/-- Exact binomial variance of `vecOddCnt`:
`∑_{v : Fin l → Bool} (2 * vecOddCnt l v - l)^2 = l * 2^l`. -/
private lemma parity_oddCnt_variance_sum (l : ℕ) :
    ∑ v : Fin l → Bool, (2 * (vecOddCnt l v : ℝ) - (l : ℝ)) ^ 2 = (l : ℝ) * (2 : ℝ) ^ l := by
  induction l with
  | zero => simp [vecOddCnt]
  | succ l ih =>
    -- Split `Fin (l + 1) → Bool` via `(Fin.init v, v (Fin.last l))`!
    let e : (Fin (l + 1) → Bool) ≃ (Fin l → Bool) × Bool :=
      { toFun := fun v => (Fin.init v, v (Fin.last l))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun v => Fin.snoc_init_self v
        right_inv := fun p => Prod.ext (by simp) (by simp) }
    rw [Fintype.sum_equiv e _ (fun p =>
      (2 * ((vecOddCnt l p.1 + if p.2 then 1 else 0 : ℕ) : ℝ) - ((l + 1 : ℕ) : ℝ)) ^ 2)
      (fun v => by simp [e, vecOddCnt])]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ w : Fin l → Bool,
        ∑ b : Bool, (2 * ((vecOddCnt l w + if b then 1 else 0 : ℕ) : ℝ) - ((l + 1 : ℕ) : ℝ)) ^ 2 =
          2 * (2 * (vecOddCnt l w : ℝ) - (l : ℝ)) ^ 2 + 2 := by
      intro w
      rw [Fintype.sum_bool]
      push_cast; simp; ring
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    push_cast; rw [pow_succ]; ring

/-- Elementary Chernoff tail bound for `vecOddCnt r v < k` via `(1 + 1/3)^r = (4/3)^r`:
for `16 * k ≤ r`, `(1 / 2^r) * #{v : Fin r → Bool | vecOddCnt r v < k} ≤ (1 / 64)^k`. -/
private lemma binom_tail_bound {r k : ℕ} (hrk : 16 * k ≤ r) :
    (1 / (2 : ℝ) ^ r) *
      (((Finset.univ : Finset (Fin r → Bool)).filter (fun v => vecOddCnt r v < k)).card : ℝ) ≤
      (1 / 64 : ℝ) ^ k := by
  -- Evaluate `∑_{v : Fin r → Bool} (1 / 3)^(vecOddCnt r v) = (4 / 3)^r` by induction on `r`!
  have hmgf : ∑ v : Fin r → Bool, (1 / 3 : ℝ) ^ (vecOddCnt r v) = (4 / 3 : ℝ) ^ r := by
    clear hrk
    induction r with
    | zero => simp [vecOddCnt]
    | succ r ih =>
      let e : (Fin (r + 1) → Bool) ≃ (Fin r → Bool) × Bool :=
        { toFun := fun v => (Fin.init v, v (Fin.last r))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun v => Fin.snoc_init_self v
          right_inv := fun p => Prod.ext (by simp) (by simp) }
      rw [Fintype.sum_equiv e _ (fun p => (1 / 3 : ℝ) ^ (vecOddCnt r p.1 + if p.2 then 1 else 0))
        (fun v => by simp [e, vecOddCnt])]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ w : Fin r → Bool,
          ∑ b : Bool, (1 / 3 : ℝ) ^ (vecOddCnt r w + if b then 1 else 0) =
            (4 / 3 : ℝ) * (1 / 3 : ℝ) ^ (vecOddCnt r w) := by
        intro w; rw [Fintype.sum_bool]
        simp only [ite_true, Bool.false_eq_true, ite_false, add_zero]
        rw [pow_succ]; ring
      simp_rw [hinner, ← Finset.mul_sum, ih, pow_succ']
  have hmarkov : (((Finset.univ : Finset (Fin r → Bool)).filter (fun v => vecOddCnt r v < k)).card : ℝ) *
      (1 / 3 : ℝ) ^ k ≤ (4 / 3 : ℝ) ^ r := by
    calc (((Finset.univ : Finset (Fin r → Bool)).filter (fun v => vecOddCnt r v < k)).card : ℝ) * (1 / 3 : ℝ) ^ k
        = ∑ _v ∈ (Finset.univ : Finset (Fin r → Bool)).filter (fun v => vecOddCnt r v < k), (1 / 3 : ℝ) ^ k := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ (Finset.univ : Finset (Fin r → Bool)).filter (fun v => vecOddCnt r v < k),
            (1 / 3 : ℝ) ^ (vecOddCnt r v) := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [Finset.mem_filter] at hv
          exact pow_le_pow_of_le_one (by positivity) (by norm_num) hv.2.le
      _ ≤ ∑ v : Fin r → Bool, (1 / 3 : ℝ) ^ (vecOddCnt r v) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      _ = (4 / 3 : ℝ) ^ r := hmgf
  have hstep1 : (1 / (2 : ℝ) ^ r) *
      (((Finset.univ : Finset (Fin r → Bool)).filter (fun v => vecOddCnt r v < k)).card : ℝ) ≤
      (2 / 3 : ℝ) ^ r * (3 : ℝ) ^ k := by
    have hmul := mul_le_mul_of_nonneg_right hmarkov (show (0 : ℝ) ≤ (3 : ℝ) ^ k / (2 : ℝ) ^ r by positivity)
    have hL : (((Finset.univ : Finset (Fin r → Bool)).filter (fun v => vecOddCnt r v < k)).card : ℝ) *
        (1 / 3 : ℝ) ^ k * ((3 : ℝ) ^ k / (2 : ℝ) ^ r) =
        (1 / (2 : ℝ) ^ r) *
          (((Finset.univ : Finset (Fin r → Bool)).filter (fun v => vecOddCnt r v < k)).card : ℝ) := by
      have h31 : (1 / 3 : ℝ) ^ k * (3 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      calc _ = (((Finset.univ : Finset (Fin r → Bool)).filter (fun v => vecOddCnt r v < k)).card : ℝ) *
              ((1 / 3 : ℝ) ^ k * (3 : ℝ) ^ k) / (2 : ℝ) ^ r := by ring
        _ = _ := by rw [h31]; ring
    have hR : (4 / 3 : ℝ) ^ r * ((3 : ℝ) ^ k / (2 : ℝ) ^ r) = (2 / 3 : ℝ) ^ r * (3 : ℝ) ^ k := by
      have h42 : (4 / 3 : ℝ) ^ r / (2 : ℝ) ^ r = (2 / 3 : ℝ) ^ r := by
        rw [← div_pow]; norm_num
      calc _ = ((4 / 3 : ℝ) ^ r / (2 : ℝ) ^ r) * (3 : ℝ) ^ k := by ring
        _ = _ := by rw [h42]
    linarith
  have hstep2 : (2 / 3 : ℝ) ^ r * (3 : ℝ) ^ k ≤ (1 / 64 : ℝ) ^ k := by
    calc (2 / 3 : ℝ) ^ r * (3 : ℝ) ^ k
        ≤ (2 / 3 : ℝ) ^ (16 * k) * (3 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) (by norm_num) hrk) (by positivity)
      _ = ((2 / 3 : ℝ) ^ 16 * 3) ^ k := by rw [pow_mul, ← mul_pow]
      _ ≤ (1 / 64 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by norm_num) k
  exact hstep1.trans hstep2

/-- Inverse of `2` in `ZMod (3 ^ k)`. -/
private def invTwoMod3 (k : ℕ) : ZMod (3 ^ k) :=
  let hcop : Nat.Coprime 2 (3 ^ k) := Nat.Coprime.pow_right k (by decide : Nat.Coprime 2 3)
  ((ZMod.unitOfCoprime 2 hcop)⁻¹ : (ZMod (3 ^ k))ˣ)

private lemma two_mul_invTwoMod3 (k : ℕ) : (2 : ZMod (3 ^ k)) * invTwoMod3 k = 1 := by
  unfold invTwoMod3
  have hcop : Nat.Coprime 2 (3 ^ k) := Nat.Coprime.pow_right k (by decide : Nat.Coprime 2 3)
  have hu : ((ZMod.unitOfCoprime 2 hcop : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) = 2 := by
    simp [ZMod.coe_unitOfCoprime]
  rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- The `r`-step parity residue `2^{-r} * C_r(v) ∈ ZMod (3^k)` (equals `T^[r] n mod 3^k` whenever `o_r(v) ≥ k`). -/
private def parityResidue (r k : ℕ) (v : Fin r → Bool) : ZMod (3 ^ k) :=
  (invTwoMod3 k) ^ r * (vecConst r v : ZMod (3 ^ k))

private lemma shortcut_mod_eq_parityResidue {r k n : ℕ}
    (ho : k ≤ vecOddCnt r (parityVec r n)) :
    (T^[r] n : ZMod (3 ^ k)) = parityResidue r k (parityVec r n) := by
  have haff := shortcut_affine_formula r n
  have hcast := congrArg (fun x : ℕ => (x : ZMod (3 ^ k))) haff
  push_cast at hcast
  have h3z : (3 : ZMod (3 ^ k)) ^ vecOddCnt r (parityVec r n) = 0 := by
    rw [show vecOddCnt r (parityVec r n) = k + (vecOddCnt r (parityVec r n) - k) by omega,
      pow_add, show (3 : ZMod (3 ^ k)) ^ k = ((3 ^ k : ℕ) : ZMod (3 ^ k)) by push_cast; rfl,
      ZMod.natCast_self, zero_mul]
  rw [h3z, zero_mul, zero_add] at hcast
  unfold parityResidue
  calc (T^[r] n : ZMod (3 ^ k))
      = ((invTwoMod3 k) ^ r * (2 : ZMod (3 ^ k)) ^ r) * (T^[r] n : ZMod (3 ^ k)) := by
        rw [← mul_pow, mul_comm (invTwoMod3 k), two_mul_invTwoMod3, one_pow, one_mul]
    _ = (invTwoMod3 k) ^ r * ((2 : ZMod (3 ^ k)) ^ r * (T^[r] n : ZMod (3 ^ k))) := by ring
    _ = (invTwoMod3 k) ^ r * (vecConst r (parityVec r n) : ZMod (3 ^ k)) := by rw [hcast]

/-- Exact distribution `P_r(k, y)` of `(T^[r] n mod 3^k)` on the event `o_r(v) ≥ k`. -/
private noncomputable def parityLaw (r k : ℕ) (y : ZMod (3 ^ k)) : ℝ :=
  (1 / (2 : ℝ) ^ r) *
    (((Finset.univ : Finset (Fin r → Bool)).filter
      (fun v => k ≤ vecOddCnt r v ∧ parityResidue r k v = y)).card : ℝ)

private lemma syrLaw_shortcut_step (k : ℕ) (y : ZMod (3 ^ (k + 1))) :
    Collatz.Theory.syrLaw (k + 1) y =
      (1 / 2 : ℝ) * Collatz.Theory.syrLaw (k + 1) (2 * y) +
      if y.val % 3 = 2 then
        (1 / 2 : ℝ) * Collatz.Theory.syrLaw k (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ k))
      else 0 := by
  have h := syrDensity_shortcut_step k y.val
  unfold syrDensity syrDensityMod at h
  rw [ZMod.natCast_zmod_val] at h
  have h2y : ((2 * y.val : ℕ) : ZMod (3 ^ (k + 1))) = 2 * y := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [h2y] at h
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (k + 1) := by positivity
  have hdiv := congrArg (fun x : ℝ => x / (3 : ℝ) ^ (k + 1)) h
  rw [mul_div_cancel_left₀ _ h3pos.ne'] at hdiv
  rw [hdiv]
  split_ifs
  · rw [pow_succ (3 : ℝ) k]; field_simp
  · field_simp; ring

private lemma parityLaw_step (r k : ℕ) (y : ZMod (3 ^ (k + 1))) :
    parityLaw (r + 1) (k + 1) y =
      (1 / 2 : ℝ) * parityLaw r (k + 1) (2 * y) +
      if y.val % 3 = 2 then
        (1 / 2 : ℝ) * parityLaw r k (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ k))
      else 0 := by
  -- Split `Fin (r + 1) → Bool` by `v (Fin.last r) = false` vs `true`!
  set S_all := (Finset.univ : Finset (Fin (r + 1) → Bool)).filter
    (fun v => k + 1 ≤ vecOddCnt (r + 1) v ∧ parityResidue (r + 1) (k + 1) v = y)
  set S_f := S_all.filter (fun v => v (Fin.last r) = false)
  set S_t := S_all.filter (fun v => v (Fin.last r) = true)
  have hcard_split : S_all.card = S_f.card + S_t.card := by
    have hdisj : Disjoint S_f S_t := by
      rw [Finset.disjoint_left]; intro v h1 h2
      rw [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
    have hunion : S_all = S_f ∪ S_t := by
      ext v; simp only [S_f, S_t, Finset.mem_union, Finset.mem_filter]
      cases hv : v (Fin.last r) <;> simp
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  -- Bijection for `S_f`: `v ↦ Fin.init v` onto `{w | k + 1 ≤ vecOddCnt r w ∧ parityResidue r (k + 1) w = 2 * y}`!
  have hSf_card : S_f.card =
      ((Finset.univ : Finset (Fin r → Bool)).filter
        (fun w => k + 1 ≤ vecOddCnt r w ∧ parityResidue r (k + 1) w = 2 * y)).card := by
    refine Finset.card_bij (fun v _ => Fin.init v) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter, Finset.mem_filter] at hv
      obtain ⟨⟨_, ho, hres⟩, hbf⟩ := hv
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [vecOddCnt_succ] at ho; simp only [hbf, Bool.false_eq_true, ↓reduceIte, add_zero] at ho; exact ho
      · unfold parityResidue at hres ⊢
        rw [vecConst_succ] at hres
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hres
        calc (invTwoMod3 (k + 1)) ^ r * (vecConst r (Fin.init v) : ZMod (3 ^ (k + 1)))
            = 2 * ((invTwoMod3 (k + 1)) ^ (r + 1) * (vecConst r (Fin.init v) : ZMod (3 ^ (k + 1)))) := by
              rw [pow_succ' (invTwoMod3 (k + 1)) r, ← mul_assoc, ← mul_assoc, two_mul_invTwoMod3, one_mul]
          _ = 2 * y := by rw [hres]
    · intro v₁ hv₁ v₂ hv₂ hinit
      rw [Finset.mem_filter] at hv₁ hv₂
      rw [← Fin.snoc_init_self v₁, ← Fin.snoc_init_self v₂, hinit, hv₁.2, hv₂.2]
    · intro w hw
      rw [Finset.mem_filter] at hw
      refine ⟨Fin.snoc w false, ?_, by simp⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
      · rw [vecOddCnt_succ]; simp only [Fin.init_snoc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte, add_zero]
        exact hw.2.1
      · unfold parityResidue
        rw [vecConst_succ]
        simp only [Fin.init_snoc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte]
        have hw2 := hw.2.2
        unfold parityResidue at hw2
        rw [pow_succ' (invTwoMod3 (k + 1)) r, mul_assoc, hw2, ← mul_assoc,
          mul_comm (invTwoMod3 _), two_mul_invTwoMod3, one_mul]
  -- Helper: `(invTwoMod3 (k+1))^r * (3 * c + 2^r) = 2 * y` iff `y.val % 3 = 2` and `(invTwoMod3 k)^r * c = (2*y.val - 1)/3`!
  have htrue_iff : ∀ w : Fin r → Bool,
      parityResidue (r + 1) (k + 1) (Fin.snoc w true) = y ↔
      (y.val % 3 = 2 ∧ parityResidue r k w = (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ k))) := by
    intro w
    have hstep_res : parityResidue (r + 1) (k + 1) (Fin.snoc w true) = y ↔
        (3 : ZMod (3 ^ (k + 1))) * parityResidue r (k + 1) w + 1 = 2 * y := by
      unfold parityResidue
      rw [vecConst_succ]
      simp only [Fin.init_snoc, Fin.snoc_last, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      have h2inv : (invTwoMod3 (k + 1)) ^ r * (2 : ZMod (3 ^ (k + 1))) ^ r = 1 := by
        rw [← mul_pow, mul_comm (invTwoMod3 _), two_mul_invTwoMod3, one_pow]
      constructor
      · intro h
        calc (3 : ZMod (3 ^ (k + 1))) * ((invTwoMod3 (k + 1)) ^ r * (vecConst r w : ZMod (3 ^ (k + 1)))) + 1
            = (invTwoMod3 (k + 1)) ^ r * (3 * (vecConst r w : ZMod (3 ^ (k + 1))) + (2 : ZMod (3 ^ (k + 1))) ^ r) := by
              rw [mul_add, h2inv]; ring
          _ = 2 * ((invTwoMod3 (k + 1)) ^ (r + 1) * (3 * (vecConst r w : ZMod (3 ^ (k + 1))) + (2 : ZMod (3 ^ (k + 1))) ^ r)) := by
              rw [pow_succ' (invTwoMod3 (k + 1)) r, ← mul_assoc, ← mul_assoc, two_mul_invTwoMod3, one_mul]
          _ = 2 * y := by rw [h]
      · intro h
        calc (invTwoMod3 (k + 1)) ^ (r + 1) * (3 * (vecConst r w : ZMod (3 ^ (k + 1))) + (2 : ZMod (3 ^ (k + 1))) ^ r)
            = invTwoMod3 (k + 1) * ((invTwoMod3 (k + 1)) ^ r * (3 * (vecConst r w : ZMod (3 ^ (k + 1))) + (2 : ZMod (3 ^ (k + 1))) ^ r)) := by
              rw [pow_succ' (invTwoMod3 (k + 1)) r, mul_assoc]
          _ = invTwoMod3 (k + 1) * (3 * ((invTwoMod3 (k + 1)) ^ r * (vecConst r w : ZMod (3 ^ (k + 1)))) + 1) := by
              congr 1; rw [mul_add, h2inv]; ring
          _ = invTwoMod3 (k + 1) * (2 * y) := by rw [h]
          _ = y := by rw [← mul_assoc, mul_comm (invTwoMod3 _), two_mul_invTwoMod3, one_mul]
    rw [hstep_res]
    set z := parityResidue r (k + 1) w
    have hproj : (z.val : ZMod (3 ^ k)) = parityResidue r k w := by
      have hcast := congrArg (ZMod.castHom (show 3 ^ k ∣ 3 ^ (k + 1) by rw [pow_succ]; exact dvd_mul_right _ _) (ZMod (3 ^ k)))
        (show (2 : ZMod (3 ^ (k + 1))) ^ r * z = (vecConst r w : ZMod (3 ^ (k + 1))) by
          dsimp only [z, parityResidue]
          rw [← mul_assoc, ← mul_pow, two_mul_invTwoMod3, one_pow, one_mul])
      simp only [map_mul, map_pow, map_ofNat, map_natCast, ZMod.castHom_apply] at hcast
      have hcz : ZMod.cast z = (z.val : ZMod (3 ^ k)) := by
        rw [← ZMod.natCast_zmod_val z]; simp
      rw [hcz] at hcast
      unfold parityResidue
      calc (z.val : ZMod (3 ^ k))
          = ((invTwoMod3 k) ^ r * (2 : ZMod (3 ^ k)) ^ r) * (z.val : ZMod (3 ^ k)) := by
            rw [← mul_pow, mul_comm (invTwoMod3 k), two_mul_invTwoMod3, one_pow, one_mul]
        _ = (invTwoMod3 k) ^ r * ((2 : ZMod (3 ^ k)) ^ r * (z.val : ZMod (3 ^ k))) := by ring
        _ = (invTwoMod3 k) ^ r * (vecConst r w : ZMod (3 ^ k)) := by rw [hcast]
    constructor
    · intro heq
      have hnat : (3 * z.val + 1) % 3 ^ (k + 1) = (2 * y.val) % 3 ^ (k + 1) := by
        have hc : ((3 * z.val + 1 : ℕ) : ZMod (3 ^ (k + 1))) = ((2 * y.val : ℕ) : ZMod (3 ^ (k + 1))) := by
          push_cast; rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hc
      have h3m : (3 * z.val + 1) % 3 = (2 * y.val) % 3 := by
        have hd : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (by omega)
        rw [← Nat.mod_mod_of_dvd _ hd, hnat, Nat.mod_mod_of_dvd _ hd]
      have hy3 : y.val % 3 = 2 := by omega
      refine ⟨hy3, ?_⟩
      rw [← hproj, ZMod.natCast_eq_natCast_iff']
      have hsub : (3 * z.val) % (3 * 3 ^ k) = (2 * y.val - 1) % (3 * 3 ^ k) := by
        rw [← pow_succ']
        have hpos1 : 1 ≤ (2 * y.val) % 3 ^ (k + 1) := by
          have hd : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (by omega)
          have := Nat.mod_mod_of_dvd (2 * y.val) hd; omega
        have hpos2 : 1 ≤ (3 * z.val + 1) % 3 ^ (k + 1) := by rw [hnat]; exact hpos1
        have hd1 := Nat.div_add_mod (3 * z.val + 1) (3 ^ (k + 1))
        have hd2 := Nat.div_add_mod (2 * y.val) (3 ^ (k + 1))
        have hs1 : 3 * z.val = 3 ^ (k + 1) * ((3 * z.val + 1) / 3 ^ (k + 1)) +
            ((3 * z.val + 1) % 3 ^ (k + 1) - 1) := by omega
        have hs2 : 2 * y.val - 1 = 3 ^ (k + 1) * (2 * y.val / 3 ^ (k + 1)) +
            ((2 * y.val) % 3 ^ (k + 1) - 1) := by omega
        rw [hs1, hs2, Nat.mul_add_mod, Nat.mul_add_mod, hnat]
      have hm1 : (3 * z.val) % (3 * 3 ^ k) = 3 * (z.val % 3 ^ k) := Nat.mul_mod_mul_left 3 z.val (3 ^ k)
      have hm2 : (2 * y.val - 1) % (3 * 3 ^ k) = 3 * (((2 * y.val - 1) / 3) % 3 ^ k) := by
        conv_lhs => rw [show 2 * y.val - 1 = 3 * ((2 * y.val - 1) / 3) by omega]
        exact Nat.mul_mod_mul_left 3 _ (3 ^ k)
      omega
    · rintro ⟨hy3, hzk⟩
      rw [← hproj] at hzk
      have hmodk : z.val % 3 ^ k = ((2 * y.val - 1) / 3) % 3 ^ k :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mp hzk
      have hmod3k : (3 * z.val) % 3 ^ (k + 1) = (2 * y.val - 1) % 3 ^ (k + 1) := by
        have h3eq : (3 * z.val) % (3 * 3 ^ k) = (2 * y.val - 1) % (3 * 3 ^ k) := by
          rw [Nat.mul_mod_mul_left, hmodk, ← Nat.mul_mod_mul_left]
          congr 1; omega
        simpa [pow_succ'] using h3eq
      have hmod_add : (3 * z.val + 1) % 3 ^ (k + 1) = (2 * y.val) % 3 ^ (k + 1) := by
        have hpos : 1 ≤ 2 * y.val := by omega
        rw [Nat.add_mod, hmod3k, ← Nat.add_mod, Nat.sub_add_cancel hpos]
      have hcast : ((3 * z.val + 1 : ℕ) : ZMod (3 ^ (k + 1))) = ((2 * y.val : ℕ) : ZMod (3 ^ (k + 1))) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hmod_add
      push_cast at hcast
      rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
  have hSt_card : S_t.card =
      if y.val % 3 = 2 then
        ((Finset.univ : Finset (Fin r → Bool)).filter
          (fun w => k ≤ vecOddCnt r w ∧ parityResidue r k w = (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ k)))).card
      else 0 := by
    by_cases hy3 : y.val % 3 = 2
    · simp only [hy3, ↓reduceIte]
      refine Finset.card_bij (fun v _ => Fin.init v) ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_filter, Finset.mem_filter] at hv
        obtain ⟨⟨_, ho, hres⟩, hbt⟩ := hv
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · unfold vecOddCnt at ho; simp only [hbt, ↓reduceIte] at ho; omega
        · have hv_eq : v = Fin.snoc (Fin.init v) true := by
            rw [← hbt]; exact (Fin.snoc_init_self v).symm
          rw [hv_eq] at hres
          exact ((htrue_iff (Fin.init v)).mp hres).2
      · intro v₁ hv₁ v₂ hv₂ hinit
        rw [Finset.mem_filter] at hv₁ hv₂
        rw [← Fin.snoc_init_self v₁, ← Fin.snoc_init_self v₂, hinit, hv₁.2, hv₂.2]
      · intro w hw
        rw [Finset.mem_filter] at hw
        refine ⟨Fin.snoc w true, ?_, by simp⟩
        rw [Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
        · rw [vecOddCnt_succ]; simp only [Fin.init_snoc, Fin.snoc_last, ↓reduceIte]; omega
        · exact (htrue_iff w).mpr ⟨hy3, hw.2.2⟩
    · simp only [hy3, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rw [Finset.mem_filter, Finset.mem_filter] at hv
      have hv_eq : v = Fin.snoc (Fin.init v) true := by
        rw [← hv.2]; exact (Fin.snoc_init_self v).symm
      rw [hv_eq] at hv
      exact hy3 ((htrue_iff (Fin.init v)).mp hv.1.2.2).1
  unfold parityLaw
  change (1 / (2 : ℝ) ^ (r + 1)) * (S_all.card : ℝ) = _
  rw [hcard_split, Nat.cast_add, hSf_card, hSt_card, pow_succ']
  split_ifs <;> ring

/-- **Exact Distributional Domination (`0 ≤ P_r(k, y) ≤ syrLaw k y`):**
Proved unconditionally for ALL `r, k : ℕ` and ALL `y : ZMod (3^k)` by induction on `r`! -/
private lemma parityLaw_le_syrLaw (r k : ℕ) (y : ZMod (3 ^ k)) :
    0 ≤ parityLaw r k y ∧ parityLaw r k y ≤ Collatz.Theory.syrLaw k y := by
  refine ⟨by unfold parityLaw; positivity, ?_⟩
  induction r generalizing k with
  | zero =>
    cases k with
    | zero =>
      have hy : y = 0 := Subsingleton.elim (α := ZMod 1) y 0
      subst hy
      have h1 : Collatz.Theory.syrLaw 0 0 = 1 := by simp [Collatz.Theory.syrLaw, Collatz.Theory.syrLawQ]
      rw [h1]
      unfold parityLaw
      simp [vecOddCnt, parityResidue, vecConst]
    | succ k =>
      have hzero : parityLaw 0 (k + 1) y = 0 := by
        unfold parityLaw
        have hemp : ((Finset.univ : Finset (Fin 0 → Bool)).filter
            (fun v => k + 1 ≤ vecOddCnt 0 v ∧ parityResidue 0 (k + 1) v = y)) = ∅ := by
          ext v; simp [vecOddCnt]
        rw [hemp]; simp
      rw [hzero]
      exact Collatz.Theory.syrLaw_nonneg _ _
  | succ r ih =>
    cases k with
    | zero =>
      have hy : y = 0 := Subsingleton.elim (α := ZMod 1) y 0
      subst hy
      have h1 : Collatz.Theory.syrLaw 0 0 = 1 := by simp [Collatz.Theory.syrLaw, Collatz.Theory.syrLawQ]
      rw [h1]
      unfold parityLaw
      have hcard : ((Finset.univ : Finset (Fin (r + 1) → Bool)).filter
          (fun v => 0 ≤ vecOddCnt (r + 1) v ∧ parityResidue (r + 1) 0 v = 0)).card ≤ 2 ^ (r + 1) := by
        calc _ ≤ (Finset.univ : Finset (Fin (r + 1) → Bool)).card := Finset.card_filter_le _ _
          _ = 2 ^ (r + 1) := by simp [Fintype.card_bool, Fintype.card_fin]
      rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
      exact_mod_cast hcard
    | succ k =>
      rw [parityLaw_step r k y, syrLaw_shortcut_step k y]
      have h1 := ih (k + 1) (2 * y)
      split_ifs
      · have h2 := ih k (((2 * y.val - 1) / 3 : ℕ) : ZMod (3 ^ k))
        linarith
      · linarith

private lemma parityLaw_sum_eq (r k : ℕ) :
    ∑ y : ZMod (3 ^ k), parityLaw r k y =
      1 - (1 / (2 : ℝ) ^ r) *
        (((Finset.univ : Finset (Fin r → Bool)).filter (fun v => vecOddCnt r v < k)).card : ℝ) := by
  unfold parityLaw
  rw [← Finset.mul_sum, ← Nat.cast_sum]
  have hfib : ∑ y : ZMod (3 ^ k),
      ((Finset.univ : Finset (Fin r → Bool)).filter
        (fun v => k ≤ vecOddCnt r v ∧ parityResidue r k v = y)).card =
      ((Finset.univ : Finset (Fin r → Bool)).filter (fun v => k ≤ vecOddCnt r v)).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin r → Bool)).filter (fun v => k ≤ vecOddCnt r v))
      (t := (Finset.univ : Finset (ZMod (3 ^ k))))
      (f := parityResidue r k)
      (fun _ _ => Finset.mem_univ _)
    rw [h1]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1; ext v; simp
  rw [hfib]
  have hsplit : ((Finset.univ : Finset (Fin r → Bool)).filter (fun v => k ≤ vecOddCnt r v)).card +
      ((Finset.univ : Finset (Fin r → Bool)).filter (fun v => vecOddCnt r v < k)).card = 2 ^ r := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r → Bool)))
      (p := fun v => k ≤ vecOddCnt r v)
    have hnot : (Finset.univ : Finset (Fin r → Bool)).filter (fun v => ¬ k ≤ vecOddCnt r v) =
        (Finset.univ : Finset (Fin r → Bool)).filter (fun v => vecOddCnt r v < k) := by
      ext v; simp
    rw [hnot] at h
    have hcard : (Finset.univ : Finset (Fin r → Bool)).card = 2 ^ r := by
      simp [Fintype.card_bool, Fintype.card_fin]
    omega
  have hR : (((Finset.univ : Finset (Fin r → Bool)).filter (fun v => k ≤ vecOddCnt r v)).card : ℝ) =
      (2 : ℝ) ^ r - (((Finset.univ : Finset (Fin r → Bool)).filter (fun v => vecOddCnt r v < k)).card : ℝ) := by
    have : (((Finset.univ : Finset (Fin r → Bool)).filter (fun v => k ≤ vecOddCnt r v)).card : ℝ) +
        (((Finset.univ : Finset (Fin r → Bool)).filter (fun v => vecOddCnt r v < k)).card : ℝ) = (2 : ℝ) ^ r := by
      exact_mod_cast hsplit
    linarith
  rw [hR]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  field_simp [h2pos.ne']

/-- General dyadic-shell weighted average bound for any nonnegative `P`-periodic function `g`:
if `1 ≤ P ≤ 2^N` and `g (n + P) = g n`, then
`∑_{2^N ≤ n < 2^{2N}} (1 / n) * g n ≤ 2 * N * ((1 / P) * ∑_{r < P} g r)`. -/
private lemma dyadic_periodic_weighted_sum_le {N P : ℕ} (hP_pos : 1 ≤ P) (hP_le : P ≤ 2 ^ N)
    {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n) (hg_per : ∀ n, g (n + P) = g n) :
    ∑ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)), (1 / (n : ℝ)) * g n ≤
      2 * (N : ℝ) * ((1 / (P : ℝ)) * ∑ r ∈ Finset.range P, g r) := by
  have hg_shift : ∀ a : ℕ, ∑ r ∈ Finset.range P, g (a + r) = ∑ r ∈ Finset.range P, g r := by
    intro a
    have hmod : ∀ n, g n = g (n % P) := by
      intro n
      have hdiv := Nat.div_add_mod n P
      have hstep : ∀ q m, g (P * q + m) = g m := by
        intro q m
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, show P * q + P + m = (P * q + m) + P by omega, hg_per, ih]
      conv_lhs => rw [← hdiv]
      exact hstep (n / P) (n % P)
    refine Finset.sum_bij (fun r _ => (a + r) % P) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_range] at hr₁ hr₂
      have hc : ((a + r₁ : ℕ) : ZMod P) = ((a + r₂ : ℕ) : ZMod P) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mpr heq
      push_cast at hc
      have hr : (r₁ : ZMod P) = (r₂ : ZMod P) := add_left_cancel hc
      have hrm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hr
      rwa [Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hrm
    · intro s hs
      rw [Finset.mem_range] at hs
      set r := (P - a % P + s) % P
      refine ⟨r, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
      dsimp only [r]
      have hlt : a % P < P := Nat.mod_lt a (by omega)
      rw [Nat.add_mod_mod]
      calc (a + (P - a % P + s)) % P
          = (a % P + (P - a % P + s) % P) % P := Nat.add_mod _ _ _
        _ = (a % P + (P - a % P + s)) % P := Nat.add_mod_mod _ _ _
        _ = (P + s) % P := by congr 1; omega
        _ = s := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hs]
    · intro r _; exact hmod (a + r)
  -- Bound a single dyadic interval `[2^t, 2^{t+1})` for `N ≤ t < 2 * N`!
  have hdyadic : ∀ t : ℕ, N ≤ t →
      ∑ n ∈ Finset.Ico ((2 : ℕ) ^ t) ((2 : ℕ) ^ (t + 1)), (1 / (n : ℝ)) * g n ≤
        2 * ((1 / (P : ℝ)) * ∑ r ∈ Finset.range P, g r) := by
    intro t ht
    have hP_le_2t : P ≤ 2 ^ t := hP_le.trans (Nat.pow_le_pow_right (by decide) ht)
    set Q := 2 ^ t / P + 1
    have hQ_cover : 2 ^ t ≤ Q * P := by
      dsimp only [Q]
      have hdm := Nat.div_add_mod (2 ^ t) P
      have hlt := Nat.mod_lt (2 ^ t) (by omega : 0 < P)
      nlinarith
    have hQ_le : (Q : ℝ) ≤ 2 * ((2 : ℝ) ^ t / (P : ℝ)) := by
      have h1 : (2 ^ t / P : ℕ) * P ≤ 2 ^ t := Nat.div_mul_le_self (2 ^ t) P
      have h1R : ((2 ^ t / P : ℕ) : ℝ) ≤ (2 : ℝ) ^ t / (P : ℝ) := by
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast h1
      have h2R : (1 : ℝ) ≤ (2 : ℝ) ^ t / (P : ℝ) := by
        rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast hP_le_2t
      dsimp only [Q]; push_cast; linarith
    have hsub : Finset.Ico ((2 : ℕ) ^ t) ((2 : ℕ) ^ (t + 1)) ⊆ Finset.Ico ((2 : ℕ) ^ t) ((2 : ℕ) ^ t + Q * P) := by
      intro n hn
      rw [Finset.mem_Ico] at hn ⊢
      have : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; ring
      omega
    calc ∑ n ∈ Finset.Ico ((2 : ℕ) ^ t) ((2 : ℕ) ^ (t + 1)), (1 / (n : ℝ)) * g n
        ≤ ∑ n ∈ Finset.Ico ((2 : ℕ) ^ t) ((2 : ℕ) ^ (t + 1)), (1 / (2 : ℝ) ^ t) * g n := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.mem_Ico] at hn
          refine mul_le_mul_of_nonneg_right ?_ (hg_nn n)
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn.1)
      _ ≤ ∑ n ∈ Finset.Ico ((2 : ℕ) ^ t) ((2 : ℕ) ^ t + Q * P), (1 / (2 : ℝ) ^ t) * g n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (by positivity) (hg_nn _)
      _ = (1 / (2 : ℝ) ^ t) * ∑ n ∈ Finset.Ico ((2 : ℕ) ^ t) ((2 : ℕ) ^ t + Q * P), g n := (Finset.mul_sum _ _ _).symm
      _ = (1 / (2 : ℝ) ^ t) * ((Q : ℝ) * ∑ r ∈ Finset.range P, g r) := by
          congr 1
          have hblock : ∀ q : ℕ, ∑ n ∈ Finset.Ico ((2 : ℕ) ^ t) ((2 : ℕ) ^ t + q * P), g n =
              (q : ℝ) * ∑ r ∈ Finset.range P, g r := by
            intro q
            induction q with
            | zero => simp
            | succ q ih =>
              rw [show 2 ^ t + (q + 1) * P = (2 ^ t + q * P) + P by ring]
              rw [← Finset.sum_Ico_consecutive _ (by omega : 2 ^ t ≤ 2 ^ t + q * P)
                (by omega : 2 ^ t + q * P ≤ 2 ^ t + q * P + P), ih]
              have hpiece : ∑ n ∈ Finset.Ico ((2 : ℕ) ^ t + q * P) ((2 : ℕ) ^ t + q * P + P), g n =
                  ∑ r ∈ Finset.range P, g (2 ^ t + q * P + r) := by
                refine Finset.sum_bij (fun n _ => n - (2 ^ t + q * P)) ?_ ?_ ?_ ?_
                · intro n hn; rw [Finset.mem_Ico] at hn; exact Finset.mem_range.mpr (by omega)
                · intro n₁ hn₁ n₂ hn₂ heq; rw [Finset.mem_Ico] at hn₁ hn₂; omega
                · intro r hr; rw [Finset.mem_range] at hr
                  exact ⟨2 ^ t + q * P + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro n hn; rw [Finset.mem_Ico] at hn; congr 1; omega
              rw [hpiece, hg_shift]
              push_cast; ring
          exact hblock Q
      _ ≤ (1 / (2 : ℝ) ^ t) * ((2 * ((2 : ℝ) ^ t / (P : ℝ))) * ∑ r ∈ Finset.range P, g r) := by
          gcongr; exact Finset.sum_nonneg fun _ _ => hg_nn _
      _ = 2 * ((1 / (P : ℝ)) * ∑ r ∈ Finset.range P, g r) := by
          have h2t : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
          field_simp [h2t.ne']
  -- Partition `[2^N, 2^{2N})` into `N` dyadic shells `[2^(N + i), 2^(N + i + 1))` for `i < N`!
  have hpart : ∀ k : ℕ, ∑ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (N + k)), (1 / (n : ℝ)) * g n =
      ∑ i ∈ Finset.range k, ∑ n ∈ Finset.Ico ((2 : ℕ) ^ (N + i)) ((2 : ℕ) ^ (N + i + 1)), (1 / (n : ℝ)) * g n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih, ← Nat.add_assoc,
        Finset.sum_Ico_consecutive _ (Nat.pow_le_pow_right (by decide) (by omega))
          (Nat.pow_le_pow_right (by decide) (by omega))]
  rw [show 2 * N = N + N by omega, hpart N]
  calc ∑ i ∈ Finset.range N, ∑ n ∈ Finset.Ico ((2 : ℕ) ^ (N + i)) ((2 : ℕ) ^ (N + i + 1)), (1 / (n : ℝ)) * g n
      ≤ ∑ _i ∈ Finset.range N, 2 * ((1 / (P : ℝ)) * ∑ r ∈ Finset.range P, g r) :=
        Finset.sum_le_sum fun i _ => hdyadic (N + i) (by omega)
    _ = 2 * (N : ℝ) * ((1 / (P : ℝ)) * ∑ r ∈ Finset.range P, g r) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### Section 2.2B: Cesàro Variance Decay & Critical Off-Cycle Shell Energy `E_N ≥ c_v * N * log N` -/

/-- Reusable shell Cauchy–Schwarz inequality:
`|∑_{n ∈ S} j(n) * g(n)| ≤ √(shellEnergy j N) * √(∑_{2^N ≤ n < 2^{2N}} (1/n) * g(n)^2)`. -/
private lemma shell_cauchy_schwarz (j g : ℕ → ℝ) (N : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N))) :
    |∑ n ∈ S, j n * g n| ≤
      Real.sqrt (shellEnergy j N) *
        Real.sqrt (∑ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)), (1 / (n : ℝ)) * (g n) ^ 2) := by
  have hsq : (∑ n ∈ S, j n * g n) ^ 2 ≤
      shellEnergy j N *
        ∑ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)), (1 / (n : ℝ)) * (g n) ^ 2 := by
    have hsplit : ∀ n ∈ S, j n * g n = (Real.sqrt (n : ℝ) * j n) * (g n / Real.sqrt (n : ℝ)) := by
      intro n hn
      have hpos : 0 < (n : ℝ) := by
        have := (Finset.mem_Ico.mp (hS hn)).1
        have : 1 ≤ (2 : ℕ) ^ N := Nat.one_le_pow _ _ (by decide)
        exact_mod_cast (show 0 < n by omega)
      have hspos : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hspos]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun n => Real.sqrt (n : ℝ) * j n) (fun n => g n / Real.sqrt (n : ℝ))
    have hL : ∑ n ∈ S, (Real.sqrt (n : ℝ) * j n) * (g n / Real.sqrt (n : ℝ)) = ∑ n ∈ S, j n * g n :=
      Finset.sum_congr rfl fun n hn => (hsplit n hn).symm
    rw [hL] at hcs
    have hR1 : ∑ n ∈ S, (Real.sqrt (n : ℝ) * j n) ^ 2 ≤ shellEnergy j N := by
      calc ∑ n ∈ S, (Real.sqrt (n : ℝ) * j n) ^ 2
          = ∑ n ∈ S, (n : ℝ) * |j n| ^ 2 := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq_abs]
        _ ≤ ∑ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)), (n : ℝ) * |j n| ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity
    have hR2 : ∑ n ∈ S, (g n / Real.sqrt (n : ℝ)) ^ 2 ≤
        ∑ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)), (1 / (n : ℝ)) * (g n) ^ 2 := by
      calc ∑ n ∈ S, (g n / Real.sqrt (n : ℝ)) ^ 2
          = ∑ n ∈ S, (1 / (n : ℝ)) * (g n) ^ 2 := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
        _ ≤ ∑ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)), (1 / (n : ℝ)) * (g n) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity
    exact hcs.trans (mul_le_mul hR1 hR2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => by positivity))
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (show 0 ≤ shellEnergy j N from Finset.sum_nonneg fun _ _ => by positivity)] at h1
  exact h1

/-- Cesàro average of `ρ_k` along `m` shortcut steps:
`A_{m, k}(n) = (1 / m) ∑_{r < m} ρ_k(T^[r] n)`. -/
private noncomputable def cesaroAvg (m k n : ℕ) : ℝ :=
  (1 / (m : ℝ)) * ∑ r ∈ Finset.range m, syrDensity k (T^[r] n)

private lemma cesaroAvg_periodic (m k n : ℕ) :
    cesaroAvg m k (n + 2 ^ m * 3 ^ k) = cesaroAvg m k n := by
  unfold cesaroAvg
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  have hsplit : n + 2 ^ m * 3 ^ k = n + 2 ^ r * (2 ^ (m - r) * 3 ^ k) := by
    rw [← mul_assoc, ← pow_add, show r + (m - r) = m by omega]
  rw [hsplit, (shortcut_add_pow_two r n (2 ^ (m - r) * 3 ^ k)).2]
  have hrew : T^[r] n + 3 ^ vecOddCnt r (parityVec r n) * (2 ^ (m - r) * 3 ^ k) =
      T^[r] n + (3 ^ vecOddCnt r (parityVec r n) * 2 ^ (m - r)) * 3 ^ k := by ring
  rw [hrew]
  exact syrDensity_add_pow_three k (T^[r] n) _

/-- `ternarySecondMoment k` expressed as the `syrLaw k`-expectation of `syrDensityMod k`. -/
private lemma ternarySecondMoment_eq_expect (k : ℕ) :
    ternarySecondMoment k = ∑ y : ZMod (3 ^ k), Collatz.Theory.syrLaw k y * syrDensityMod k y := by
  unfold ternarySecondMoment syrDensityMod
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  field_simp [h3pos.ne']

private lemma ternarySecondMoment_le_two_pow (k : ℕ) :
    ternarySecondMoment k ≤ (2 : ℝ) ^ k := by
  rw [ternarySecondMoment_eq_expect]
  calc ∑ y : ZMod (3 ^ k), Collatz.Theory.syrLaw k y * syrDensityMod k y
      ≤ ∑ y : ZMod (3 ^ k), Collatz.Theory.syrLaw k y * (2 : ℝ) ^ k := by
        refine Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (syrDensityMod_le_two_pow k y) (Collatz.Theory.syrLaw_nonneg k y)
    _ = (∑ y : ZMod (3 ^ k), Collatz.Theory.syrLaw k y) * (2 : ℝ) ^ k := (Finset.sum_mul _ _ _).symm
    _ = (2 : ℝ) ^ k := by rw [Collatz.Theory.syrLaw_sum_one, one_mul]

/-- Average of any `2 ^ r`-periodic function `F (parityVec r n)` over `Finset.range (2 ^ m * M)`
equals its uniform average over `Fin r → Bool` whenever `r ≤ m` and `1 ≤ M`. -/
private lemma avg_parityVec_over_period {r m M : ℕ} (hrm : r ≤ m) (hM : 1 ≤ M)
    (F : (Fin r → Bool) → ℝ) :
    (1 / ((2 ^ m * M : ℕ) : ℝ)) * ∑ n ∈ Finset.range (2 ^ m * M), F (parityVec r n) =
      (1 / (2 : ℝ) ^ r) * ∑ v : Fin r → Bool, F v := by
  set Q := 2 ^ (m - r) * M
  have hmul : 2 ^ m * M = 2 ^ r * Q := by
    dsimp only [Q]; rw [← mul_assoc, ← pow_add, show r + (m - r) = m by omega]
  have hsum : ∑ n ∈ Finset.range (2 ^ r * Q), F (parityVec r n) =
      (Q : ℝ) * ∑ n₀ ∈ Finset.range (2 ^ r), F (parityVec r n₀) := by
    have hbij : ∑ n ∈ Finset.range (2 ^ r * Q), F (parityVec r n) =
        ∑ q ∈ Finset.range Q, ∑ n₀ ∈ Finset.range (2 ^ r), F (parityVec r (n₀ + 2 ^ r * q)) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun n _ => (n / 2 ^ r, n % 2 ^ r)) ?_ ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_range] at hn
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨Nat.div_lt_of_lt_mul (by linarith), Nat.mod_lt n (by positivity)⟩
      · intro n₁ _ n₂ _ heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        dsimp only at h1 h2
        have d1 := Nat.div_add_mod n₁ (2 ^ r)
        have d2 := Nat.div_add_mod n₂ (2 ^ r)
        rw [← d1, ← d2, h1, h2]
      · intro p hp
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        refine ⟨p.2 + 2 ^ r * p.1, Finset.mem_range.mpr ?_, ?_⟩
        · nlinarith
        · ext
          · dsimp only
            rw [mul_comm (2 ^ r) p.1, Nat.add_mul_div_right _ _ (by positivity),
              Nat.div_eq_of_lt hp.2, zero_add]
          · dsimp only
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.2]
      · intro n _
        congr 1; congr 1
        dsimp only; rw [add_comm, Nat.div_add_mod]
    rw [hbij]
    have hconst : ∀ q ∈ Finset.range Q,
        ∑ n₀ ∈ Finset.range (2 ^ r), F (parityVec r (n₀ + 2 ^ r * q)) =
          ∑ n₀ ∈ Finset.range (2 ^ r), F (parityVec r n₀) := fun q _ =>
      Finset.sum_congr rfl fun n₀ _ => by rw [(shortcut_add_pow_two r n₀ q).1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hfin : ∑ n₀ ∈ Finset.range (2 ^ r), F (parityVec r n₀) = ∑ v : Fin r → Bool, F v := by
    rw [← Fin.sum_univ_eq_sum_range (fun n₀ => F (parityVec r n₀)) (2 ^ r)]
    exact Fintype.sum_bijective (fun n : Fin (2 ^ r) => parityVec r n.1) (terras_bijection r) _ _ (fun _ => rfl)
  rw [hmul, hsum, hfin]
  have hQpos : (0 : ℝ) < (Q : ℝ) := by dsimp only [Q]; positivity
  push_cast
  field_simp [hQpos.ne']

/-- **Cesàro Variance Bound on `[0, 2^m * 3^k)`:**
For `m ≥ 1` and `k : ℕ`,
`(1 / (2^m * 3^k)) ∑_{n < 2^m * 3^k} (A_{m,k}(n) - M_k)^2 ≤ 100 * (k + 1) * 4^k / m + 4 * (1/16)^k`. -/
private lemma cesaro_variance_avg_le {m k : ℕ} (hm : 1 ≤ m) :
    (1 / ((2 ^ m * 3 ^ k : ℕ) : ℝ)) *
        ∑ n ∈ Finset.range (2 ^ m * 3 ^ k), (cesaroAvg m k n - ternarySecondMoment k) ^ 2 ≤
      100 * ((k : ℝ) + 1) * (4 : ℝ) ^ k / (m : ℝ) + 4 * (1 / 16 : ℝ) ^ k := by
  set P := 2 ^ m * 3 ^ k
  have hPpos : (0 : ℝ) < (P : ℝ) := by dsimp only [P]; positivity
  have h3kpos : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by decide)
  -- Step 1: Lower bound on `E[ρ_k(T^[r] n)]` for `16 * k ≤ r < m`!
  have hsingle : ∀ r : ℕ, 16 * k ≤ r → r < m →
      ternarySecondMoment k - (1 / 32 : ℝ) ^ k ≤
        (1 / (P : ℝ)) * ∑ n ∈ Finset.range P, syrDensity k (T^[r] n) := by
    intro r hrk hrm
    set F : (Fin r → Bool) → ℝ := fun v =>
      if k ≤ vecOddCnt r v then syrDensityMod k (parityResidue r k v) else 0
    have hpt : ∀ n : ℕ, F (parityVec r n) ≤ syrDensity k (T^[r] n) := by
      intro n
      dsimp only [F]
      split_ifs with ho
      · unfold syrDensity; rw [shortcut_mod_eq_parityResidue ho]
      · exact syrDensity_nonneg k _
    have havgF : (1 / (2 : ℝ) ^ r) * ∑ v : Fin r → Bool, F v =
        ∑ y : ZMod (3 ^ k), parityLaw r k y * syrDensityMod k y := by
      unfold parityLaw
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      dsimp only [F]
      rw [← Finset.sum_filter]
      rw [← Finset.sum_fiberwise_of_maps_to (g := parityResidue r k)
        (t := (Finset.univ : Finset (ZMod (3 ^ k)))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hconst : ∀ v ∈ ((Finset.univ : Finset (Fin r → Bool)).filter (fun v => k ≤ vecOddCnt r v)).filter
          (fun v => parityResidue r k v = y),
          syrDensityMod k (parityResidue r k v) = syrDensityMod k y := fun v hv => by
        rw [Finset.mem_filter] at hv; rw [hv.2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hset : ((Finset.univ : Finset (Fin r → Bool)).filter (fun v => k ≤ vecOddCnt r v)).filter
          (fun v => parityResidue r k v = y) =
          (Finset.univ : Finset (Fin r → Bool)).filter (fun v => k ≤ vecOddCnt r v ∧ parityResidue r k v = y) := by
        ext v; simp
      rw [hset]
    have hdiff : ternarySecondMoment k - ∑ y : ZMod (3 ^ k), parityLaw r k y * syrDensityMod k y ≤
        (1 / 32 : ℝ) ^ k := by
      rw [ternarySecondMoment_eq_expect, ← Finset.sum_sub_distrib]
      calc ∑ y : ZMod (3 ^ k), (Collatz.Theory.syrLaw k y * syrDensityMod k y - parityLaw r k y * syrDensityMod k y)
          = ∑ y : ZMod (3 ^ k), (Collatz.Theory.syrLaw k y - parityLaw r k y) * syrDensityMod k y :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ y : ZMod (3 ^ k), (Collatz.Theory.syrLaw k y - parityLaw r k y) * (2 : ℝ) ^ k := by
            refine Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (syrDensityMod_le_two_pow k y) (by linarith [(parityLaw_le_syrLaw r k y).2])
        _ = (∑ y : ZMod (3 ^ k), (Collatz.Theory.syrLaw k y - parityLaw r k y)) * (2 : ℝ) ^ k :=
            (Finset.sum_mul _ _ _).symm
        _ = (1 / (2 : ℝ) ^ r) *
              (((Finset.univ : Finset (Fin r → Bool)).filter (fun v => vecOddCnt r v < k)).card : ℝ) * (2 : ℝ) ^ k := by
            rw [Finset.sum_sub_distrib, Collatz.Theory.syrLaw_sum_one, parityLaw_sum_eq]; ring
        _ ≤ (1 / 64 : ℝ) ^ k * (2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right (binom_tail_bound hrk) (by positivity)
        _ = (1 / 32 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    have hle := avg_parityVec_over_period hrm.le h3kpos F
    have hsum_le : (1 / (P : ℝ)) * ∑ n ∈ Finset.range P, F (parityVec r n) ≤
        (1 / (P : ℝ)) * ∑ n ∈ Finset.range P, syrDensity k (T^[r] n) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hpt n) (by positivity)
    dsimp only [P] at hsum_le ⊢
    rw [hle, havgF] at hsum_le
    linarith
  -- Step 2: Upper bound on `E[ρ_k(T^[r₁] n) * ρ_k(T^[r₂] n)]` for `r₁ ≤ r₂`, `16 * k ≤ r₁`, `16 * k ≤ r₂ - r₁`!
  have hpair : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → 16 * k ≤ r₁ → 16 * k ≤ r₂ - r₁ → r₂ < m →
      (1 / (P : ℝ)) * ∑ n ∈ Finset.range P, syrDensity k (T^[r₁] n) * syrDensity k (T^[r₂] n) ≤
        (ternarySecondMoment k) ^ 2 + 2 * (1 / 16 : ℝ) ^ k := by
    intro r₁ r₂ hle hr₁ hd hr₂
    set d := r₂ - r₁
    have hr₂_eq : r₂ = r₁ + d := by omega
    -- Split `v : Fin (r₁ + d) → Bool` into `(v₁ : Fin r₁ → Bool, v₂ : Fin d → Bool)`!
    let splitEquiv : (Fin (r₁ + d) → Bool) ≃ (Fin r₁ → Bool) × (Fin d → Bool) :=
      { toFun := fun v => (fun i => v (Fin.castAdd d i), fun j => v (Fin.natAdd r₁ j))
        invFun := fun p => Fin.append p.1 p.2
        left_inv := fun v => by
          ext i
          by_cases h : i.1 < r₁
          · have hi : i = Fin.castAdd d ⟨i.1, h⟩ := Fin.ext rfl
            rw [hi]; exact Fin.append_left _ _ _
          · have hi : i = Fin.natAdd r₁ ⟨i.1 - r₁, by omega⟩ := Fin.ext (by simp; omega)
            rw [hi]; exact Fin.append_right _ _ _
        right_inv := fun p => by
          ext i
          · exact Fin.append_left _ _ _
          · exact Fin.append_right _ _ _ }
    let G : (Fin r₁ → Bool) × (Fin d → Bool) → ℝ := fun p =>
      if k ≤ vecOddCnt r₁ p.1 ∧ k ≤ vecOddCnt d p.2 then
        syrDensityMod k (parityResidue r₁ k p.1) * syrDensityMod k (parityResidue d k p.2)
      else (4 : ℝ) ^ k
    have hpt : ∀ n : ℕ, syrDensity k (T^[r₁] n) * syrDensity k (T^[r₂] n) ≤
        G (splitEquiv (parityVec (r₁ + d) n)) := by
      intro n
      have hp1 : (splitEquiv (parityVec (r₁ + d) n)).1 = parityVec r₁ n := by
        ext i; rfl
      have hp2 : (splitEquiv (parityVec (r₁ + d) n)).2 = parityVec d (T^[r₁] n) := by
        ext j
        change decide (T^[r₁ + j.1] n % 2 = 1) = decide (T^[j.1] (T^[r₁] n) % 2 = 1)
        rw [add_comm r₁ j.1, Function.iterate_add_apply]
      dsimp only [G]
      rw [hp1, hp2]
      split_ifs with ho
      · have h1 : syrDensity k (T^[r₁] n) = syrDensityMod k (parityResidue r₁ k (parityVec r₁ n)) := by
          unfold syrDensity; rw [shortcut_mod_eq_parityResidue ho.1]
        have h2 : syrDensity k (T^[r₂] n) = syrDensityMod k (parityResidue d k (parityVec d (T^[r₁] n))) := by
          rw [hr₂_eq, add_comm r₁ d, Function.iterate_add_apply]
          unfold syrDensity; rw [shortcut_mod_eq_parityResidue ho.2]
        rw [h1, h2]
      · have h1 := syrDensity_le_two_pow k (T^[r₁] n)
        have h2 := syrDensity_le_two_pow k (T^[r₂] n)
        calc syrDensity k (T^[r₁] n) * syrDensity k (T^[r₂] n)
            ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k :=
              mul_le_mul h1 h2 (syrDensity_nonneg _ _) (by positivity)
          _ = (4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    -- Evaluate `(1 / 2^(r₁ + d)) ∑_v G (splitEquiv v)`!
    have hG_avg : (1 / (2 : ℝ) ^ (r₁ + d)) * ∑ v : Fin (r₁ + d) → Bool, G (splitEquiv v) ≤
        (ternarySecondMoment k) ^ 2 + 2 * (1 / 16 : ℝ) ^ k := by
      rw [Fintype.sum_equiv splitEquiv _ G (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      have hG_le : ∀ (v₁ : Fin r₁ → Bool) (v₂ : Fin d → Bool),
          G (v₁, v₂) ≤
            (if k ≤ vecOddCnt r₁ v₁ then syrDensityMod k (parityResidue r₁ k v₁) else 0) *
            (if k ≤ vecOddCnt d v₂ then syrDensityMod k (parityResidue d k v₂) else 0) +
            (if vecOddCnt r₁ v₁ < k then (4 : ℝ) ^ k else 0) +
            (if vecOddCnt d v₂ < k then (4 : ℝ) ^ k else 0) := by
        intro v₁ v₂
        dsimp only [G]
        by_cases h1 : k ≤ vecOddCnt r₁ v₁ <;> by_cases h2 : k ≤ vecOddCnt d v₂
        · simp [h1, h2, show ¬ vecOddCnt r₁ v₁ < k by omega, show ¬ vecOddCnt d v₂ < k by omega]
        · have h2' : vecOddCnt d v₂ < k := by omega
          simp [h1, h2, h2', show ¬ vecOddCnt r₁ v₁ < k by omega]
        · have h1' : vecOddCnt r₁ v₁ < k := by omega
          simp [h1, h2, h1', show ¬ vecOddCnt d v₂ < k by omega]
        · have h1' : vecOddCnt r₁ v₁ < k := by omega
          have h2' : vecOddCnt d v₂ < k := by omega
          simp [h1, h2, h1', h2']
      have hsum_le : ∑ v₁ : Fin r₁ → Bool, ∑ v₂ : Fin d → Bool, G (v₁, v₂) ≤
          (∑ v₁ : Fin r₁ → Bool, if k ≤ vecOddCnt r₁ v₁ then syrDensityMod k (parityResidue r₁ k v₁) else 0) *
          (∑ v₂ : Fin d → Bool, if k ≤ vecOddCnt d v₂ then syrDensityMod k (parityResidue d k v₂) else 0) +
          (2 : ℝ) ^ d * (((Finset.univ : Finset (Fin r₁ → Bool)).filter (fun v => vecOddCnt r₁ v < k)).card : ℝ) * (4 : ℝ) ^ k +
          (2 : ℝ) ^ r₁ * (((Finset.univ : Finset (Fin d → Bool)).filter (fun v => vecOddCnt d v < k)).card : ℝ) * (4 : ℝ) ^ k := by
        calc ∑ v₁, ∑ v₂, G (v₁, v₂)
            ≤ ∑ v₁, ∑ v₂, ((if k ≤ vecOddCnt r₁ v₁ then syrDensityMod k (parityResidue r₁ k v₁) else 0) *
                (if k ≤ vecOddCnt d v₂ then syrDensityMod k (parityResidue d k v₂) else 0) +
                (if vecOddCnt r₁ v₁ < k then (4 : ℝ) ^ k else 0) +
                (if vecOddCnt d v₂ < k then (4 : ℝ) ^ k else 0)) :=
              Finset.sum_le_sum fun v₁ _ => Finset.sum_le_sum fun v₂ _ => hG_le v₁ v₂
          _ = (∑ v₁, ∑ v₂, (if k ≤ vecOddCnt r₁ v₁ then syrDensityMod k (parityResidue r₁ k v₁) else 0) *
                (if k ≤ vecOddCnt d v₂ then syrDensityMod k (parityResidue d k v₂) else 0)) +
              (∑ v₁, ∑ _v₂ : Fin d → Bool, if vecOddCnt r₁ v₁ < k then (4 : ℝ) ^ k else 0) +
              (∑ _v₁ : Fin r₁ → Bool, ∑ v₂, if vecOddCnt d v₂ < k then (4 : ℝ) ^ k else 0) := by
              simp only [Finset.sum_add_distrib]
          _ = _ := by
              congr 1; congr 1
              · rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun v₁ _ => (Finset.mul_sum _ _ _).symm
              · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                  Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum,
                  Finset.sum_ite]
                ring
              · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                  Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
                  Finset.sum_ite]
                ring
      -- Bound each factor `(1 / 2^r) ∑_v 1_{o ≥ k} ρ_k(res) ≤ M_k`!
      have hfac_le : ∀ r : ℕ,
          (1 / (2 : ℝ) ^ r) * ∑ v : Fin r → Bool,
            (if k ≤ vecOddCnt r v then syrDensityMod k (parityResidue r k v) else 0) ≤
            ternarySecondMoment k := by
        intro r
        have heq : (1 / (2 : ℝ) ^ r) * ∑ v : Fin r → Bool,
            (if k ≤ vecOddCnt r v then syrDensityMod k (parityResidue r k v) else 0) =
            ∑ y : ZMod (3 ^ k), parityLaw r k y * syrDensityMod k y := by
          unfold parityLaw
          simp_rw [mul_assoc, ← Finset.mul_sum]
          congr 1
          rw [← Finset.sum_filter,
            ← Finset.sum_fiberwise_of_maps_to (g := parityResidue r k)
              (t := (Finset.univ : Finset (ZMod (3 ^ k)))) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hconst : ∀ v ∈ ((Finset.univ : Finset (Fin r → Bool)).filter (fun v => k ≤ vecOddCnt r v)).filter
              (fun v => parityResidue r k v = y),
              syrDensityMod k (parityResidue r k v) = syrDensityMod k y := fun v hv => by
            rw [Finset.mem_filter] at hv; rw [hv.2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
          have hset : ((Finset.univ : Finset (Fin r → Bool)).filter (fun v => k ≤ vecOddCnt r v)).filter
              (fun v => parityResidue r k v = y) =
              (Finset.univ : Finset (Fin r → Bool)).filter (fun v => k ≤ vecOddCnt r v ∧ parityResidue r k v = y) := by
            ext v; simp
          rw [hset]
        rw [heq, ternarySecondMoment_eq_expect]
        refine Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (parityLaw_le_syrLaw r k y).2 (syrDensityMod_nonneg k y)
      have h1 := hfac_le r₁
      have h2 := hfac_le d
      have ht1 : (1 / (2 : ℝ) ^ r₁) *
          (((Finset.univ : Finset (Fin r₁ → Bool)).filter (fun v => vecOddCnt r₁ v < k)).card : ℝ) ≤ (1 / 64 : ℝ) ^ k :=
        binom_tail_bound hr₁
      have ht2 : (1 / (2 : ℝ) ^ d) *
          (((Finset.univ : Finset (Fin d → Bool)).filter (fun v => vecOddCnt d v < k)).card : ℝ) ≤ (1 / 64 : ℝ) ^ k :=
        binom_tail_bound hd
      have hmul := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (r₁ + d) by positivity)
      have hrew : (1 / (2 : ℝ) ^ (r₁ + d)) *
          ((∑ v₁ : Fin r₁ → Bool, if k ≤ vecOddCnt r₁ v₁ then syrDensityMod k (parityResidue r₁ k v₁) else 0) *
           (∑ v₂ : Fin d → Bool, if k ≤ vecOddCnt d v₂ then syrDensityMod k (parityResidue d k v₂) else 0) +
           (2 : ℝ) ^ d * (((Finset.univ : Finset (Fin r₁ → Bool)).filter (fun v => vecOddCnt r₁ v < k)).card : ℝ) * (4 : ℝ) ^ k +
           (2 : ℝ) ^ r₁ * (((Finset.univ : Finset (Fin d → Bool)).filter (fun v => vecOddCnt d v < k)).card : ℝ) * (4 : ℝ) ^ k) =
          ((1 / (2 : ℝ) ^ r₁) * ∑ v₁ : Fin r₁ → Bool, if k ≤ vecOddCnt r₁ v₁ then syrDensityMod k (parityResidue r₁ k v₁) else 0) *
          ((1 / (2 : ℝ) ^ d) * ∑ v₂ : Fin d → Bool, if k ≤ vecOddCnt d v₂ then syrDensityMod k (parityResidue d k v₂) else 0) +
          ((1 / (2 : ℝ) ^ r₁) * (((Finset.univ : Finset (Fin r₁ → Bool)).filter (fun v => vecOddCnt r₁ v < k)).card : ℝ)) * (4 : ℝ) ^ k +
          ((1 / (2 : ℝ) ^ d) * (((Finset.univ : Finset (Fin d → Bool)).filter (fun v => vecOddCnt d v < k)).card : ℝ)) * (4 : ℝ) ^ k := by
        rw [pow_add]
        have h21 : (0 : ℝ) < (2 : ℝ) ^ r₁ := by positivity
        have h22 : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
        field_simp [h21.ne', h22.ne']
      have hnn1 : 0 ≤ (1 / (2 : ℝ) ^ r₁) * ∑ v₁ : Fin r₁ → Bool,
          if k ≤ vecOddCnt r₁ v₁ then syrDensityMod k (parityResidue r₁ k v₁) else 0 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs; exact syrDensityMod_nonneg _ _; rfl)
      have hnn2 : 0 ≤ (1 / (2 : ℝ) ^ d) * ∑ v₂ : Fin d → Bool,
          if k ≤ vecOddCnt d v₂ then syrDensityMod k (parityResidue d k v₂) else 0 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs; exact syrDensityMod_nonneg _ _; rfl)
      have hprod_le : ((1 / (2 : ℝ) ^ r₁) * ∑ v₁ : Fin r₁ → Bool,
            if k ≤ vecOddCnt r₁ v₁ then syrDensityMod k (parityResidue r₁ k v₁) else 0) *
          ((1 / (2 : ℝ) ^ d) * ∑ v₂ : Fin d → Bool,
            if k ≤ vecOddCnt d v₂ then syrDensityMod k (parityResidue d k v₂) else 0) ≤
          (ternarySecondMoment k) ^ 2 := by
        rw [sq]; exact mul_le_mul h1 h2 hnn2 (by linarith [hnn1])
      have h64 : (1 / 64 : ℝ) ^ k * (4 : ℝ) ^ k = (1 / 16 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      have ht1' : ((1 / (2 : ℝ) ^ r₁) * (((Finset.univ : Finset (Fin r₁ → Bool)).filter (fun v => vecOddCnt r₁ v < k)).card : ℝ)) * (4 : ℝ) ^ k ≤ (1 / 16 : ℝ) ^ k :=
        (mul_le_mul_of_nonneg_right ht1 (by positivity)).trans h64.le
      have ht2' : ((1 / (2 : ℝ) ^ d) * (((Finset.univ : Finset (Fin d → Bool)).filter (fun v => vecOddCnt d v < k)).card : ℝ)) * (4 : ℝ) ^ k ≤ (1 / 16 : ℝ) ^ k :=
        (mul_le_mul_of_nonneg_right ht2 (by positivity)).trans h64.le
      linarith
    have havg := avg_parityVec_over_period (show r₁ + d ≤ m by omega) h3kpos (fun v => G (splitEquiv v))
    have hsum_le : (1 / (P : ℝ)) * ∑ n ∈ Finset.range P, syrDensity k (T^[r₁] n) * syrDensity k (T^[r₂] n) ≤
        (1 / (P : ℝ)) * ∑ n ∈ Finset.range P, G (splitEquiv (parityVec (r₁ + d) n)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hpt n) (by positivity)
    dsimp only [P] at hsum_le ⊢
    rw [havg] at hsum_le
    exact hsum_le.trans hG_avg
  -- Step 3: Expand `E[(A_m - M_k)^2] = E[A_m^2] - 2 M_k E[A_m] + M_k^2`!
  have hexpand : (1 / (P : ℝ)) * ∑ n ∈ Finset.range P, (cesaroAvg m k n - ternarySecondMoment k) ^ 2 =
      ((1 / (P : ℝ)) * ∑ n ∈ Finset.range P, (cesaroAvg m k n) ^ 2) -
      2 * ternarySecondMoment k * ((1 / (P : ℝ)) * ∑ n ∈ Finset.range P, cesaroAvg m k n) +
      (ternarySecondMoment k) ^ 2 := by
    have h1 : ∑ n ∈ Finset.range P, (cesaroAvg m k n - ternarySecondMoment k) ^ 2 =
        (∑ n ∈ Finset.range P, (cesaroAvg m k n) ^ 2) -
        2 * ternarySecondMoment k * (∑ n ∈ Finset.range P, cesaroAvg m k n) +
        (P : ℝ) * (ternarySecondMoment k) ^ 2 := by
      calc ∑ n ∈ Finset.range P, (cesaroAvg m k n - ternarySecondMoment k) ^ 2
          = ∑ n ∈ Finset.range P, ((cesaroAvg m k n) ^ 2 - 2 * ternarySecondMoment k * cesaroAvg m k n +
              (ternarySecondMoment k) ^ 2) := Finset.sum_congr rfl fun _ _ => by ring
        _ = (∑ n ∈ Finset.range P, (cesaroAvg m k n) ^ 2) -
            (∑ n ∈ Finset.range P, 2 * ternarySecondMoment k * cesaroAvg m k n) +
            (∑ _n ∈ Finset.range P, (ternarySecondMoment k) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = _ := by rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h1]; field_simp [hPpos.ne']
  -- Bound `E[A_m]` from below:
  have hEA_ge : ternarySecondMoment k - (16 * (k : ℝ) * ternarySecondMoment k) / (m : ℝ) - (1 / 32 : ℝ) ^ k ≤
      (1 / (P : ℝ)) * ∑ n ∈ Finset.range P, cesaroAvg m k n := by
    have hswap : (1 / (P : ℝ)) * ∑ n ∈ Finset.range P, cesaroAvg m k n =
        (1 / (m : ℝ)) * ∑ r ∈ Finset.range m, ((1 / (P : ℝ)) * ∑ n ∈ Finset.range P, syrDensity k (T^[r] n)) := by
      unfold cesaroAvg
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [← Finset.mul_sum]; ring
    rw [hswap]
    have hMnn : 0 ≤ ternarySecondMoment k := by
      unfold ternarySecondMoment; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hterm : ∀ r ∈ Finset.range m,
        (if 16 * k ≤ r then ternarySecondMoment k - (1 / 32 : ℝ) ^ k else 0) ≤
          (1 / (P : ℝ)) * ∑ n ∈ Finset.range P, syrDensity k (T^[r] n) := by
      intro r hr
      split_ifs with h
      · exact hsingle r h (Finset.mem_range.mp hr)
      · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => syrDensity_nonneg _ _)
    have hgood_card : m - 16 * k ≤ ((Finset.range m).filter (fun r => 16 * k ≤ r)).card := by
      have hbad : ((Finset.range m).filter (fun r => ¬ 16 * k ≤ r)).card ≤ 16 * k := by
        calc ((Finset.range m).filter (fun r => ¬ 16 * k ≤ r)).card
            ≤ (Finset.range (16 * k)).card := Finset.card_le_card fun r hr => by
              rw [Finset.mem_filter] at hr; exact Finset.mem_range.mpr (by omega)
          _ = 16 * k := Finset.card_range _
      have hsp := Finset.card_filter_add_card_filter_not (s := Finset.range m) (p := fun r => 16 * k ≤ r)
      rw [Finset.card_range] at hsp; omega
    have hsum_ge : ((m : ℝ) - 16 * (k : ℝ)) * (ternarySecondMoment k - (1 / 32 : ℝ) ^ k) ≤
        ∑ r ∈ Finset.range m, if 16 * k ≤ r then ternarySecondMoment k - (1 / 32 : ℝ) ^ k else 0 := by
      by_cases hm16 : m ≤ 16 * k
      · have hnonpos : (m : ℝ) - 16 * (k : ℝ) ≤ 0 := by
          have : (m : ℝ) ≤ 16 * (k : ℝ) := by exact_mod_cast hm16
          linarith
        have hMge1 : 0 ≤ ternarySecondMoment k - (1 / 32 : ℝ) ^ k := by
          obtain ⟨c₁, hc₁, hlin⟩ := ternary_second_moment_linear_lower
          have h1 := hlin k
          have h32 : (1 / 32 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
          nlinarith
        have h0 : ((m : ℝ) - 16 * (k : ℝ)) * (ternarySecondMoment k - (1 / 32 : ℝ) ^ k) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hnonpos hMge1
        exact h0.trans (Finset.sum_nonneg fun _ _ => by split_ifs; exact hMge1; rfl)
      · have hMge1 : 0 ≤ ternarySecondMoment k - (1 / 32 : ℝ) ^ k := by
          obtain ⟨c₁, hc₁, hlin⟩ := ternary_second_moment_linear_lower
          have h1 := hlin k
          have h32 : (1 / 32 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
          nlinarith
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hMge1
        have : ((m - 16 * k : ℕ) : ℝ) ≤ (((Finset.range m).filter (fun r => 16 * k ≤ r)).card : ℝ) := by
          exact_mod_cast hgood_card
        rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith
    have hmul := mul_le_mul_of_nonneg_left (hsum_ge.trans (Finset.sum_le_sum hterm))
      (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have h32nn : 0 ≤ 16 * (k : ℝ) * (1 / 32 : ℝ) ^ k / (m : ℝ) := by positivity
    have halg : (1 / (m : ℝ)) * (((m : ℝ) - 16 * (k : ℝ)) * (ternarySecondMoment k - (1 / 32 : ℝ) ^ k)) =
        ternarySecondMoment k - (16 * (k : ℝ) * ternarySecondMoment k) / (m : ℝ) - (1 / 32 : ℝ) ^ k +
        16 * (k : ℝ) * (1 / 32 : ℝ) ^ k / (m : ℝ) := by
      field_simp [hmpos.ne']; ring
    linarith
  -- Bound `E[A_m^2]` from above:
  have hEA2_le : (1 / (P : ℝ)) * ∑ n ∈ Finset.range P, (cesaroAvg m k n) ^ 2 ≤
      (ternarySecondMoment k) ^ 2 + 2 * (1 / 16 : ℝ) ^ k + (64 * ((k : ℝ) + 1) * (4 : ℝ) ^ k) / (m : ℝ) := by
    have hswap : (1 / (P : ℝ)) * ∑ n ∈ Finset.range P, (cesaroAvg m k n) ^ 2 =
        (1 / (m : ℝ) ^ 2) * ∑ p ∈ Finset.range m ×ˢ Finset.range m,
          ((1 / (P : ℝ)) * ∑ n ∈ Finset.range P, syrDensity k (T^[p.1] n) * syrDensity k (T^[p.2] n)) := by
      have hsq_n : ∀ n, (cesaroAvg m k n) ^ 2 =
          (1 / (m : ℝ) ^ 2) * ∑ p ∈ Finset.range m ×ˢ Finset.range m,
            syrDensity k (T^[p.1] n) * syrDensity k (T^[p.2] n) := by
        intro n
        unfold cesaroAvg
        rw [mul_pow, one_div_pow, sq (∑ r ∈ Finset.range m, syrDensity k (T^[r] n)),
          Finset.sum_mul_sum, ← Finset.sum_product']
      simp_rw [hsq_n]
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [← Finset.mul_sum]; ring
    rw [hswap]
    set Good : Finset (ℕ × ℕ) := (Finset.range m ×ˢ Finset.range m).filter fun p =>
      (p.1 ≤ p.2 ∧ 16 * k ≤ p.1 ∧ 16 * k ≤ p.2 - p.1) ∨ (p.2 ≤ p.1 ∧ 16 * k ≤ p.2 ∧ 16 * k ≤ p.1 - p.2)
    set Bad : Finset (ℕ × ℕ) := (Finset.range m ×ˢ Finset.range m).filter fun p =>
      ¬ ((p.1 ≤ p.2 ∧ 16 * k ≤ p.1 ∧ 16 * k ≤ p.2 - p.1) ∨ (p.2 ≤ p.1 ∧ 16 * k ≤ p.2 ∧ 16 * k ≤ p.1 - p.2))
    have hgood_bd : ∀ p ∈ Good,
        (1 / (P : ℝ)) * ∑ n ∈ Finset.range P, syrDensity k (T^[p.1] n) * syrDensity k (T^[p.2] n) ≤
          (ternarySecondMoment k) ^ 2 + 2 * (1 / 16 : ℝ) ^ k := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rcases hp.2 with ⟨hle, h1, h2⟩ | ⟨hle, h1, h2⟩
      · exact hpair p.1 p.2 hle h1 h2 hp.1.2
      · have := hpair p.2 p.1 hle h1 h2 hp.1.1
        simpa [mul_comm] using this
    have hbad_bd : ∀ p ∈ Bad,
        (1 / (P : ℝ)) * ∑ n ∈ Finset.range P, syrDensity k (T^[p.1] n) * syrDensity k (T^[p.2] n) ≤ (4 : ℝ) ^ k := by
      intro p _
      calc (1 / (P : ℝ)) * ∑ n ∈ Finset.range P, syrDensity k (T^[p.1] n) * syrDensity k (T^[p.2] n)
          ≤ (1 / (P : ℝ)) * ∑ _n ∈ Finset.range P, (4 : ℝ) ^ k := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
            calc syrDensity k (T^[p.1] n) * syrDensity k (T^[p.2] n)
                ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k :=
                  mul_le_mul (syrDensity_le_two_pow _ _) (syrDensity_le_two_pow _ _)
                    (syrDensity_nonneg _ _) (by positivity)
              _ = (4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
        _ = (4 : ℝ) ^ k := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hPpos.ne']
    -- Bound `Bad.card ≤ 64 * (k + 1) * m`!
    have hbad_card : Bad.card ≤ 64 * (k + 1) * m := by
      -- For each `r₁ < m`, at most `16 * k` values of `r₂` have `r₂ < 16 * k`, and at most `32 * k + 1` have `|r₂ - r₁| < 16 * k`.
      -- If `r₁ < 16 * k`, at most `m` values of `r₂`.
      have hfib : Bad.card = ∑ r₁ ∈ Finset.range m, (Bad.filter (fun p => p.1 = r₁)).card := by
        exact Finset.card_eq_sum_card_fiberwise fun p hp =>
          (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      rw [hfib]
      -- Split `r₁ < 16 * k` vs `16 * k ≤ r₁`:
      have h1 : ∑ r₁ ∈ (Finset.range m).filter (fun r₁ => r₁ < 16 * k),
            (Bad.filter (fun p => p.1 = r₁)).card ≤ 16 * k * m := by
        calc _ ≤ ∑ _r₁ ∈ (Finset.range m).filter (fun r₁ => r₁ < 16 * k), m := by
              refine Finset.sum_le_sum fun r₁ _ => ?_
              calc (Bad.filter (fun p => p.1 = r₁)).card
                  ≤ ((Finset.range m).image (fun r₂ => (r₁, r₂))).card := Finset.card_le_card fun p hp => by
                    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hp
                    exact Finset.mem_image.mpr ⟨p.2, hp.1.1.2, Prod.ext hp.2.symm rfl⟩
                _ ≤ (Finset.range m).card := Finset.card_image_le
                _ = m := Finset.card_range m
          _ = ((Finset.range m).filter (fun r₁ => r₁ < 16 * k)).card * m := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (16 * k) * m := by
              refine Nat.mul_le_mul_right m ?_
              calc ((Finset.range m).filter (fun r₁ => r₁ < 16 * k)).card
                  ≤ (Finset.range (16 * k)).card := Finset.card_le_card fun r₁ hr₁ => by
                    rw [Finset.mem_filter] at hr₁; exact Finset.mem_range.mpr hr₁.2
                _ = 16 * k := Finset.card_range _
      have h2 : ∑ r₁ ∈ (Finset.range m).filter (fun r₁ => ¬ r₁ < 16 * k),
            (Bad.filter (fun p => p.1 = r₁)).card ≤ (48 * k + 1) * m := by
        calc _ ≤ ∑ _r₁ ∈ (Finset.range m).filter (fun r₁ => ¬ r₁ < 16 * k), (48 * k + 1) := by
              refine Finset.sum_le_sum fun r₁ hr₁ => ?_
              rw [Finset.mem_filter] at hr₁
              set S_r₁ := Finset.range (16 * k) ∪ Finset.Ico (r₁ - 16 * k) (r₁ + 16 * k + 1)
              have hsub : Bad.filter (fun p => p.1 = r₁) ⊆ S_r₁.image (fun r₂ => (r₁, r₂)) := by
                intro p hp
                rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hp
                refine Finset.mem_image.mpr ⟨p.2, ?_, Prod.ext hp.2.symm rfl⟩
                rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
                by_contra hnot
                push Not at hnot
                apply hp.1.2
                by_cases hle : p.1 ≤ p.2
                · left; omega
                · right; omega
              calc (Bad.filter (fun p => p.1 = r₁)).card
                  ≤ (S_r₁.image (fun r₂ => (r₁, r₂))).card := Finset.card_le_card hsub
                _ ≤ S_r₁.card := Finset.card_image_le
                _ ≤ (Finset.range (16 * k)).card + (Finset.Ico (r₁ - 16 * k) (r₁ + 16 * k + 1)).card :=
                    Finset.card_union_le _ _
                _ ≤ 16 * k + (32 * k + 1) := by rw [Finset.card_range, Nat.card_Ico]; omega
                _ = 48 * k + 1 := by omega
          _ = ((Finset.range m).filter (fun r₁ => ¬ r₁ < 16 * k)).card * (48 * k + 1) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ m * (48 * k + 1) := Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (by simp))
          _ = (48 * k + 1) * m := by ring
      have hpart := Finset.sum_filter_add_sum_filter_not (s := Finset.range m)
        (p := fun r₁ => r₁ < 16 * k) (f := fun r₁ => (Bad.filter (fun p => p.1 = r₁)).card)
      have hadd_m : 16 * k * m + (48 * k + 1) * m = (64 * k + 1) * m := by ring
      have : (64 * k + 1) * m ≤ 64 * (k + 1) * m := Nat.mul_le_mul_right m (by omega)
      omega
    have hsplit_sum : ∑ p ∈ Finset.range m ×ˢ Finset.range m,
          ((1 / (P : ℝ)) * ∑ n ∈ Finset.range P, syrDensity k (T^[p.1] n) * syrDensity k (T^[p.2] n)) =
        (∑ p ∈ Good, (1 / (P : ℝ)) * ∑ n ∈ Finset.range P, syrDensity k (T^[p.1] n) * syrDensity k (T^[p.2] n)) +
        (∑ p ∈ Bad, (1 / (P : ℝ)) * ∑ n ∈ Finset.range P, syrDensity k (T^[p.1] n) * syrDensity k (T^[p.2] n)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit_sum]
    have hGcard : Good.card ≤ m * m := by
      calc Good.card ≤ (Finset.range m ×ˢ Finset.range m).card := Finset.card_filter_le _ _
        _ = m * m := by simp [Finset.card_product]
    have hsum1 : ∑ p ∈ Good, (1 / (P : ℝ)) * ∑ n ∈ Finset.range P, syrDensity k (T^[p.1] n) * syrDensity k (T^[p.2] n) ≤
        (m : ℝ) ^ 2 * ((ternarySecondMoment k) ^ 2 + 2 * (1 / 16 : ℝ) ^ k) := by
      calc _ ≤ ∑ _p ∈ Good, ((ternarySecondMoment k) ^ 2 + 2 * (1 / 16 : ℝ) ^ k) := Finset.sum_le_sum hgood_bd
        _ = (Good.card : ℝ) * ((ternarySecondMoment k) ^ 2 + 2 * (1 / 16 : ℝ) ^ k) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) ^ 2 * ((ternarySecondMoment k) ^ 2 + 2 * (1 / 16 : ℝ) ^ k) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : (Good.card : ℝ) ≤ (m : ℝ) * (m : ℝ) := by exact_mod_cast hGcard
            nlinarith
    have hsum2 : ∑ p ∈ Bad, (1 / (P : ℝ)) * ∑ n ∈ Finset.range P, syrDensity k (T^[p.1] n) * syrDensity k (T^[p.2] n) ≤
        (64 * ((k : ℝ) + 1) * (m : ℝ)) * (4 : ℝ) ^ k := by
      calc _ ≤ ∑ _p ∈ Bad, (4 : ℝ) ^ k := Finset.sum_le_sum hbad_bd
        _ = (Bad.card : ℝ) * (4 : ℝ) ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (64 * ((k : ℝ) + 1) * (m : ℝ)) * (4 : ℝ) ^ k := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast hbad_card
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    calc (1 / (m : ℝ) ^ 2) *
          ((∑ p ∈ Good, (1 / (P : ℝ)) * ∑ n ∈ Finset.range P, syrDensity k (T^[p.1] n) * syrDensity k (T^[p.2] n)) +
           (∑ p ∈ Bad, (1 / (P : ℝ)) * ∑ n ∈ Finset.range P, syrDensity k (T^[p.1] n) * syrDensity k (T^[p.2] n)))
        ≤ (1 / (m : ℝ) ^ 2) *
          ((m : ℝ) ^ 2 * ((ternarySecondMoment k) ^ 2 + 2 * (1 / 16 : ℝ) ^ k) +
           (64 * ((k : ℝ) + 1) * (m : ℝ)) * (4 : ℝ) ^ k) := by
          gcongr
      _ = (ternarySecondMoment k) ^ 2 + 2 * (1 / 16 : ℝ) ^ k +
          (64 * ((k : ℝ) + 1) * (4 : ℝ) ^ k) / (m : ℝ) := by
          field_simp [hmpos.ne']
  -- Combine `hexpand`, `hEA2_le`, and `hEA_ge` using `M_k ≤ 2^k`!
  have hMnn : 0 ≤ ternarySecondMoment k := by
    unfold ternarySecondMoment; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hM_le : ternarySecondMoment k ≤ (2 : ℝ) ^ k := ternarySecondMoment_le_two_pow k
  have hM2_le : (ternarySecondMoment k) ^ 2 ≤ (4 : ℝ) ^ k := by
    calc (ternarySecondMoment k) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ hMnn hM_le 2
      _ = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
  have hM32 : 2 * ternarySecondMoment k * (1 / 32 : ℝ) ^ k ≤ 2 * (1 / 16 : ℝ) ^ k := by
    calc 2 * ternarySecondMoment k * (1 / 32 : ℝ) ^ k
        ≤ 2 * (2 : ℝ) ^ k * (1 / 32 : ℝ) ^ k := by gcongr
      _ = 2 * ((2 : ℝ) * (1 / 32 : ℝ)) ^ k := by rw [mul_assoc, ← mul_pow]
      _ = 2 * (1 / 16 : ℝ) ^ k := by norm_num
  have hM_term : 32 * (k : ℝ) * (ternarySecondMoment k) ^ 2 / (m : ℝ) ≤
      36 * ((k : ℝ) + 1) * (4 : ℝ) ^ k / (m : ℝ) := by
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    refine div_le_div_of_nonneg_right ?_ hmpos.le
    nlinarith [hM2_le, show (0 : ℝ) ≤ (4 : ℝ) ^ k by positivity, Nat.cast_nonneg (α := ℝ) k]
  have h2M := mul_le_mul_of_nonneg_left hEA_ge (show 0 ≤ 2 * ternarySecondMoment k by linarith)
  have h2M_rew : 2 * ternarySecondMoment k *
      (ternarySecondMoment k - 16 * (k : ℝ) * ternarySecondMoment k / (m : ℝ) - (1 / 32 : ℝ) ^ k) =
      2 * (ternarySecondMoment k) ^ 2 - 32 * (k : ℝ) * (ternarySecondMoment k) ^ 2 / (m : ℝ) -
      2 * ternarySecondMoment k * (1 / 32 : ℝ) ^ k := by ring
  rw [h2M_rew] at h2M
  rw [hexpand]
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hadd100 : (64 * ((k : ℝ) + 1) * (4 : ℝ) ^ k) / (m : ℝ) +
      (36 * ((k : ℝ) + 1) * (4 : ℝ) ^ k) / (m : ℝ) =
      100 * ((k : ℝ) + 1) * (4 : ℝ) ^ k / (m : ℝ) := by ring
  linarith

/-- Cone-restricted dyadic shell `S_N(v) = {n ∈ [2^N, 2^{2N}) | n ∈ Cone(v)}`. -/
private noncomputable def shellSet (v N : ℕ) : Finset ℕ :=
  (Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N))).filter (InConeT v)

/-- Log-shell linear functional `μ_N(g) = (1 / N) ∑_{n ∈ S_N(v)} j(n) ψ(log₂ n / N) g(n)`. -/
private noncomputable def shellMu (j : ℕ → ℝ) (v N : ℕ) (g : ℕ → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n ∈ shellSet v N, j n * (tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ)) * g n)

private lemma shell_psi_supp {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    (hne : tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ)) ≠ 0) :
    (2 : ℝ) ^ ((5 / 4 : ℝ) * (N : ℝ)) < (n : ℝ) ∧ (n : ℝ) < (2 : ℝ) ^ ((7 / 4 : ℝ) * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hn0 : 0 < n := by
    by_contra h0; have : n = 0 := by omega
    subst this; apply hne
    simp only [Nat.cast_zero, Real.logb_zero, zero_div]
    exact tentPsi_zero_of_le 0 (by norm_num)
  have hgt : 5 / 4 < Real.logb 2 (n : ℝ) / (N : ℝ) := by
    by_contra hle; push Not at hle; exact hne (tentPsi_zero_of_le _ hle)
  have hlt : Real.logb 2 (n : ℝ) / (N : ℝ) < 7 / 4 := by
    by_contra hge; push Not at hge; exact hne (tentPsi_zero_of_ge _ hge)
  have h1 : (5 / 4 : ℝ) * (N : ℝ) < Real.logb 2 (n : ℝ) := (lt_div_iff₀ hNpos).mp hgt
  have h2 : Real.logb 2 (n : ℝ) < (7 / 4 : ℝ) * (N : ℝ) := (div_lt_iff₀ hNpos).mp hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  constructor
  · rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hn_pos]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
  · rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hn_pos]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h2

private lemma shell_psi_in_Ico {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    (hne : tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ)) ≠ 0) :
    n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨h1, h2⟩ := shell_psi_supp hN n hne
  rw [Finset.mem_Ico]
  have hlo : ((2 : ℕ) ^ N : ℝ) < (n : ℝ) := by
    calc ((2 : ℕ) ^ N : ℝ) = (2 : ℝ) ^ (N : ℝ) := by rw [Nat.cast_ofNat, Real.rpow_natCast]
      _ < (2 : ℝ) ^ ((5 / 4 : ℝ) * (N : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ < (n : ℝ) := h1
  have hhi : (n : ℝ) < ((2 : ℕ) ^ (2 * N) : ℝ) := by
    calc (n : ℝ) < (2 : ℝ) ^ ((7 / 4 : ℝ) * (N : ℝ)) := h2
      _ < (2 : ℝ) ^ ((2 * N : ℕ) : ℝ) := by
          push_cast; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = ((2 : ℕ) ^ (2 * N) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
  exact ⟨by exact_mod_cast hlo.le, by exact_mod_cast hhi⟩

private lemma shell_shift_in_Ico {N r n : ℕ} (hN : 1 ≤ N) (hr : r ≤ N / 8)
    (hne : rampPhi (Real.logb 2 (T^[r] n : ℝ) / (N : ℝ)) ≠ rampPhi (Real.logb 2 (n : ℝ) / (N : ℝ)) ∨
      tentPsi (Real.logb 2 (T^[r] n : ℝ) / (N : ℝ)) ≠ 0) :
    n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hn_pos : 1 ≤ n := by
    by_contra h0; have : n = 0 := by omega
    subst this; rw [T_iter_zero] at hne
    rcases hne with h | h
    · exact h rfl
    · simp only [Nat.cast_zero, Real.logb_zero, zero_div] at h
      exact h (tentPsi_zero_of_le 0 (by norm_num))
  have hTr_lo : (n : ℝ) / (2 : ℝ) ^ r ≤ (T^[r] n : ℝ) := by
    rw [div_le_iff₀ (by positivity), mul_comm]; exact_mod_cast T_iter_mul_pow_ge r n
  have hTr_hi : (T^[r] n : ℝ) ≤ (2 : ℝ) ^ r * (n : ℝ) := by
    exact_mod_cast T_iter_le_two_pow_mul hn_pos r
  rw [Finset.mem_Ico]
  constructor
  · by_contra hsmall; push Not at hsmall
    have hn_lt : (n : ℝ) < (2 : ℝ) ^ (N : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hsmall
    have hTr_lt : (T^[r] n : ℝ) < (2 : ℝ) ^ ((5 / 4 : ℝ) * (N : ℝ)) := by
      calc (T^[r] n : ℝ) ≤ (2 : ℝ) ^ r * (n : ℝ) := hTr_hi
        _ < (2 : ℝ) ^ (r : ℝ) * (2 : ℝ) ^ (N : ℝ) := by rw [Real.rpow_natCast]; gcongr
        _ = (2 : ℝ) ^ ((r : ℝ) + (N : ℝ)) := (Real.rpow_add (by norm_num) _ _).symm
        _ < (2 : ℝ) ^ ((5 / 4 : ℝ) * (N : ℝ)) := by
            refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
            have hrR : (r : ℝ) ≤ (N : ℝ) / 8 := by
              have : 8 * r ≤ N := by omega
              have : (8 : ℝ) * (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
              linarith
            linarith
    have hlog1 : Real.logb 2 (n : ℝ) / (N : ℝ) ≤ 5 / 4 := by
      rw [div_le_iff₀ hNpos]
      have : Real.logb 2 (n : ℝ) < (N : ℝ) := by
        rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)]; exact hn_lt
      linarith
    have hlog2 : Real.logb 2 (T^[r] n : ℝ) / (N : ℝ) ≤ 5 / 4 := by
      rw [div_le_iff₀ hNpos]
      have hTpos : (0 : ℝ) < (T^[r] n : ℝ) := by exact_mod_cast T_iter_pos hn_pos r
      have : Real.logb 2 (T^[r] n : ℝ) < (5 / 4 : ℝ) * (N : ℝ) := by
        rw [Real.logb_lt_iff_lt_rpow (by norm_num) hTpos]; exact hTr_lt
      linarith
    rcases hne with h | h
    · apply h; unfold rampPhi; simp [hlog1, hlog2]
    · exact h (tentPsi_zero_of_le _ hlog2)
  · by_contra hbig; push Not at hbig
    have hn_ge : (2 : ℝ) ^ ((2 * N : ℕ) : ℝ) ≤ (n : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hbig
    have hTr_ge : (2 : ℝ) ^ ((7 / 4 : ℝ) * (N : ℝ)) < (T^[r] n : ℝ) := by
      calc (2 : ℝ) ^ ((7 / 4 : ℝ) * (N : ℝ))
          < (2 : ℝ) ^ ((2 * N : ℝ) - (r : ℝ)) := by
            refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
            have hrR : (r : ℝ) ≤ (N : ℝ) / 8 := by
              have : 8 * r ≤ N := by omega
              have : (8 : ℝ) * (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
              linarith
            linarith
        _ = (2 : ℝ) ^ ((2 * N : ℕ) : ℝ) / (2 : ℝ) ^ r := by
            rw [Real.rpow_sub (by norm_num), Real.rpow_natCast]; push_cast; rfl
        _ ≤ (n : ℝ) / (2 : ℝ) ^ r := by gcongr
        _ ≤ (T^[r] n : ℝ) := hTr_lo
    have hlog1 : 7 / 4 < Real.logb 2 (n : ℝ) / (N : ℝ) := by
      rw [lt_div_iff₀ hNpos]
      have : ((2 * N : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; exact hn_ge
      push_cast at this; linarith
    have hlog2 : 7 / 4 < Real.logb 2 (T^[r] n : ℝ) / (N : ℝ) := by
      rw [lt_div_iff₀ hNpos]
      have hTpos : (0 : ℝ) < (T^[r] n : ℝ) := by exact_mod_cast T_iter_pos hn_pos r
      have : (7 / 4 : ℝ) * (N : ℝ) < Real.logb 2 (T^[r] n : ℝ) := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) hTpos]; exact hTr_ge
      linarith
    rcases hne with h | h
    · apply h; unfold rampPhi
      simp [show ¬ Real.logb 2 (n : ℝ) / (N : ℝ) ≤ 5 / 4 by linarith,
        show ¬ Real.logb 2 (n : ℝ) / (N : ℝ) ≤ 3 / 2 by linarith,
        show ¬ Real.logb 2 (n : ℝ) / (N : ℝ) ≤ 7 / 4 by linarith,
        show ¬ Real.logb 2 (T^[r] n : ℝ) / (N : ℝ) ≤ 5 / 4 by linarith,
        show ¬ Real.logb 2 (T^[r] n : ℝ) / (N : ℝ) ≤ 3 / 2 by linarith,
        show ¬ Real.logb 2 (T^[r] n : ℝ) / (N : ℝ) ≤ 7 / 4 by linarith]
    · exact h (tentPsi_zero_of_ge _ hlog2.le)

/-- Step 1 of `critical_off_cycle_shell_energy_lower`: extract `2 * |j v| ≤ |shellMu j v N 1|`. -/
private lemma shell_step1_mean_lower {j : ℕ → ℝ} (hj : IsGroundedConserved j)
    {v N l : ℕ} {c_v : ℝ} (hv : IsNonperiodicShortcut v)
    (hN10000 : 10000 ≤ N) (hv_lt : (v : ℝ) < (2 : ℝ) ^ (N / 4))
    (hlogN_bd : Real.log (N : ℝ) / (N : ℝ) ^ (1 / 6 : ℝ) < 1 / 100)
    (hsqrt_err : (N : ℝ) ^ (-1 / 24 : ℝ) * Real.sqrt (c_v * Real.log (N : ℝ)) < |j v| / 100000)
    (hl_pos : 1 ≤ l) (hl_lt_N8 : l < N / 8)
    (hl_ge : 64 * (Real.log (N : ℝ) / Real.log 2) ≤ (l : ℝ))
    (hl_le : (l : ℝ) ≤ 128 * Real.log (N : ℝ))
    (hcv_pos : 0 < c_v) (hcv_le : c_v ≤ (1 / 2048 : ℝ) * |j v| ^ 2)
    (hlt_E : shellEnergy j N < c_v * (N : ℝ) * Real.log (N : ℝ)) :
    2 * |j v| ≤ |shellMu j v N (fun _ => 1)| := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog2_hi : Real.log 2 < (7 / 10 : ℝ) := by have := Real.log_two_lt_d9; linarith
  have hlog3_gt : (158 / 100 : ℝ) < Real.logb 2 3 := by
    rw [Real.logb, lt_div_iff₀ hlog2_pos]
    have h1 := Real.log_lt_log (by positivity) (show (2 : ℝ) ^ 158 < (3 : ℝ) ^ 100 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith
  have hlog3_lt : Real.logb 2 3 < (159 / 100 : ℝ) := by
    rw [Real.logb, div_lt_iff₀ hlog2_pos]
    have h1 := Real.log_lt_log (by positivity) (show (3 : ℝ) ^ 100 < (2 : ℝ) ^ 159 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hE_nn : 0 ≤ shellEnergy j N := Finset.sum_nonneg fun _ _ => by positivity
  have h2l_le : 2 ^ l ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
  set α_c : ℝ := 1 - Real.logb 2 3 / 2
  have hα_lo : (1 / 5 : ℝ) < α_c := by dsimp only [α_c]; linarith
  have hα_hi : α_c < 1 / 4 := by dsimp only [α_c]; linarith
  set S_N := shellSet v N
  set F_Φ : ℕ → ℝ := fun n => rampPhi (Real.logb 2 (n : ℝ) / (N : ℝ))
  have hF_zero : ∀ n ≥ 2 ^ (2 * N), F_Φ n = 0 := by
    intro n hn
    have hn_ge : (2 : ℝ) ^ ((2 * N : ℕ) : ℝ) ≤ (n : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hn
    have hlog : 7 / 4 < Real.logb 2 (n : ℝ) / (N : ℝ) := by
      rw [lt_div_iff₀ hNpos]
      have hpos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_ge
      have : ((2 * N : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) hpos]; exact hn_ge
      push_cast at this; linarith
    dsimp only [F_Φ]; unfold rampPhi
    simp [show ¬ Real.logb 2 (n : ℝ) / (N : ℝ) ≤ 5 / 4 by linarith,
      show ¬ Real.logb 2 (n : ℝ) / (N : ℝ) ≤ 3 / 2 by linarith,
      show ¬ Real.logb 2 (n : ℝ) / (N : ℝ) ≤ 7 / 4 by linarith]
  have hv_lt_M : v < 2 ^ (2 * N) := by
    have : (v : ℝ) < (2 : ℝ) ^ (2 * N) := lt_of_lt_of_le hv_lt (pow_le_pow_right₀ (by norm_num) (by omega))
    exact_mod_cast this
  have htele := cone_iter_step_sum hj hv hv_lt_M hF_zero (r := l)
  have hFv_one : ∀ t ∈ Finset.range l, F_Φ (T^[t + 1] v) = 1 := by
    intro t ht
    rw [Finset.mem_range] at ht
    have hTpos : (0 : ℝ) < (T^[t + 1] v : ℝ) := by exact_mod_cast T_iter_pos hv.1 (t + 1)
    have hT_lt : (T^[t + 1] v : ℝ) < (2 : ℝ) ^ ((5 / 4 : ℝ) * (N : ℝ)) := by
      calc (T^[t + 1] v : ℝ) ≤ (2 : ℝ) ^ (t + 1) * (v : ℝ) := by exact_mod_cast T_iter_le_two_pow_mul hv.1 (t + 1)
        _ < (2 : ℝ) ^ (t + 1) * (2 : ℝ) ^ (N / 4) := by gcongr
        _ = (2 : ℝ) ^ ((t + 1 + N / 4 : ℕ) : ℝ) := by rw [← pow_add, Real.rpow_natCast]
        _ < (2 : ℝ) ^ ((5 / 4 : ℝ) * (N : ℝ)) := by
            refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
            have : t + 1 + N / 4 < N := by omega
            have hR : ((t + 1 + N / 4 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast this
            linarith
    have hlog : Real.logb 2 (T^[t + 1] v : ℝ) / (N : ℝ) ≤ 5 / 4 := by
      rw [div_le_iff₀ hNpos]
      exact (Real.logb_lt_iff_lt_rpow (by norm_num) hTpos |>.mpr hT_lt).le
    dsimp only [F_Φ]; unfold rampPhi; simp only [hlog, ↓reduceIte]
  rw [Finset.sum_congr rfl hFv_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at htele
  have hS_sub_R : S_N ⊆ (Finset.range (2 ^ (l + 1) * 2 ^ (2 * N) + 2)).filter (InConeT v) := by
    intro n hn
    dsimp only [S_N, shellSet] at hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hn.2⟩
    have : 1 ≤ 2 ^ (l + 1) := Nat.one_le_pow _ _ (by decide)
    nlinarith
  have htele_SN : ∑ n ∈ S_N, j n * (F_Φ (T^[l] n) - F_Φ n) = (l : ℝ) * j v := by
    have heq : ∑ n ∈ (Finset.range (2 ^ (l + 1) * 2 ^ (2 * N) + 2)).filter (InConeT v),
        j n * (F_Φ (T^[l] n) - F_Φ n) = ∑ n ∈ S_N, j n * (F_Φ (T^[l] n) - F_Φ n) := by
      symm
      refine Finset.sum_subset hS_sub_R fun n hn hnot => ?_
      rw [Finset.mem_filter] at hn
      have hnotIco : n ∉ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)) :=
        fun h => hnot (Finset.mem_filter.mpr ⟨h, hn.2⟩)
      have hzero : F_Φ (T^[l] n) = F_Φ n := by
        by_contra hne
        exact hnotIco (shell_shift_in_Ico hN1 hl_lt_N8.le (Or.inl hne))
      rw [hzero, sub_self, mul_zero]
    rw [← heq, htele]; ring
  set errFn : ℕ → ℝ := fun n =>
    (F_Φ (T^[l] n) - F_Φ n) -
      ((l : ℝ) / (N : ℝ)) * (α_c - Real.logb 2 3 * ((vecOddCnt l (parityVec l n) : ℝ) / (l : ℝ) - 1 / 2)) *
        tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ))
  have herr_pt : ∀ n ∈ S_N, |errFn n| ≤ 25 * ((l : ℝ) / (N : ℝ)) ^ 2 := by
    intro n hn
    dsimp only [S_N, shellSet] at hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    have hn_ge2N : (2 : ℝ) ^ N ≤ (n : ℝ) := by exact_mod_cast hn.1.1
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_ge2N
    have hT_pos : (0 : ℝ) < (T^[l] n : ℝ) := by
      exact_mod_cast T_iter_pos (by have : 1 ≤ 2 ^ N := Nat.one_le_pow _ _ (by decide); omega) l
    set x := Real.logb 2 (n : ℝ) / (N : ℝ)
    set y := Real.logb 2 (T^[l] n : ℝ) / (N : ℝ)
    have haff := shortcut_affine_formula l n
    have hC_lt : (vecConst l (parityVec l n) : ℝ) < (3 : ℝ) ^ l := by
      have := vecConst_add_two_pow_le l (parityVec l n)
      have h2p : 1 ≤ 2 ^ l := Nat.one_le_pow _ _ (by decide)
      exact_mod_cast (show vecConst l (parityVec l n) < 3 ^ l by omega)
    have haffR : (2 : ℝ) ^ l * (T^[l] n : ℝ) =
        (3 : ℝ) ^ vecOddCnt l (parityVec l n) * (n : ℝ) + (vecConst l (parityVec l n) : ℝ) := by
      exact_mod_cast haff
    have hratio_lo : (3 : ℝ) ^ vecOddCnt l (parityVec l n) / (2 : ℝ) ^ l ≤ (T^[l] n : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      have hCnn : (0 : ℝ) ≤ (vecConst l (parityVec l n) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hratio_hi : (T^[l] n : ℝ) / (n : ℝ) ≤
        ((3 : ℝ) ^ vecOddCnt l (parityVec l n) / (2 : ℝ) ^ l) * (1 + (3 : ℝ) ^ l / (2 : ℝ) ^ N) := by
      have h1 : (T^[l] n : ℝ) / (n : ℝ) =
          (3 : ℝ) ^ vecOddCnt l (parityVec l n) / (2 : ℝ) ^ l +
          (vecConst l (parityVec l n) : ℝ) / ((2 : ℝ) ^ l * (n : ℝ)) := by
        have h2l_ne : (2 : ℝ) ^ l ≠ 0 := by positivity
        field_simp [hn_pos.ne', h2l_ne]; linarith
      rw [h1]
      have h3o_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ vecOddCnt l (parityVec l n) := one_le_pow₀ (by norm_num)
      have hC_div : (vecConst l (parityVec l n) : ℝ) / ((2 : ℝ) ^ l * (n : ℝ)) ≤
          ((3 : ℝ) ^ vecOddCnt l (parityVec l n) / (2 : ℝ) ^ l) * ((3 : ℝ) ^ l / (2 : ℝ) ^ N) := by
        have hstep1 : (vecConst l (parityVec l n) : ℝ) / ((2 : ℝ) ^ l * (n : ℝ)) ≤
            (3 : ℝ) ^ l / ((2 : ℝ) ^ l * (2 : ℝ) ^ N) := by gcongr
        have hstep2 : (3 : ℝ) ^ l / ((2 : ℝ) ^ l * (2 : ℝ) ^ N) =
            (1 / (2 : ℝ) ^ l) * ((3 : ℝ) ^ l / (2 : ℝ) ^ N) := by ring
        have hstep3 : (1 / (2 : ℝ) ^ l) * ((3 : ℝ) ^ l / (2 : ℝ) ^ N) ≤
            ((3 : ℝ) ^ vecOddCnt l (parityVec l n) / (2 : ℝ) ^ l) * ((3 : ℝ) ^ l / (2 : ℝ) ^ N) := by gcongr
        exact hstep1.trans (hstep2.le.trans hstep3)
      linarith
    have hlog_ratio : Real.logb 2 ((T^[l] n : ℝ) / (n : ℝ)) = Real.logb 2 (T^[l] n : ℝ) - Real.logb 2 (n : ℝ) :=
      Real.logb_div hT_pos.ne' hn_pos.ne'
    have hlog_main : Real.logb 2 ((3 : ℝ) ^ vecOddCnt l (parityVec l n) / (2 : ℝ) ^ l) =
        (vecOddCnt l (parityVec l n) : ℝ) * Real.logb 2 3 - (l : ℝ) := by
      rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one]
    have hdiff_lo : (vecOddCnt l (parityVec l n) : ℝ) * Real.logb 2 3 - (l : ℝ) ≤
        Real.logb 2 (T^[l] n : ℝ) - Real.logb 2 (n : ℝ) := by
      rw [← hlog_ratio, ← hlog_main]
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hratio_lo
    have hdiff_hi : Real.logb 2 (T^[l] n : ℝ) - Real.logb 2 (n : ℝ) ≤
        (vecOddCnt l (parityVec l n) : ℝ) * Real.logb 2 3 - (l : ℝ) +
          (2 : ℝ) * ((3 : ℝ) ^ l / (2 : ℝ) ^ N) := by
      rw [← hlog_ratio]
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hratio_hi
      rw [Real.logb_mul (by positivity) (by positivity), hlog_main] at h1
      have hlog1p : Real.logb 2 (1 + (3 : ℝ) ^ l / (2 : ℝ) ^ N) ≤ 2 * ((3 : ℝ) ^ l / (2 : ℝ) ^ N) := by
        rw [Real.logb, div_le_iff₀ hlog2_pos]
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + (3 : ℝ) ^ l / (2 : ℝ) ^ N by positivity)
        nlinarith [show (0 : ℝ) ≤ (3 : ℝ) ^ l / (2 : ℝ) ^ N by positivity]
      linarith
    have h3l_tiny : 2 * ((3 : ℝ) ^ l / (2 : ℝ) ^ N) ≤ 1 / (8 * (N : ℝ)) := by
      have h34 : (3 : ℝ) ^ l ≤ (2 : ℝ) ^ (2 * l) := by
        calc (3 : ℝ) ^ l ≤ (4 : ℝ) ^ l := pow_le_pow_left₀ (by positivity) (by norm_num) l
          _ = (2 : ℝ) ^ (2 * l) := by rw [pow_mul]; norm_num
      have h2l_N4 : (2 : ℝ) ^ (2 * l) ≤ (2 : ℝ) ^ (N / 4) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hN_le_2 : 16 * (N : ℝ) ≤ (2 : ℝ) ^ (N - N / 4) := by
        have h1 : 16 * N ≤ 2 ^ (N - N / 4) := by
          have hN2 : N < 2 ^ (N / 2) := by
            have h2h2 : 2 * (N / 2) + 1 < 2 ^ (N / 2) := by
              have : ∀ t ≥ 10, 2 * t + 1 < 2 ^ t := by
                intro t ht
                induction t with
                | zero => omega
                | succ t ih =>
                  by_cases h10 : t = 9
                  · subst h10; decide
                  · have := ih (by omega); rw [pow_succ]; omega
              exact this (N / 2) (by omega)
            omega
          calc 16 * N ≤ 2 ^ 4 * 2 ^ (N / 2) := by
                have : 16 = 2 ^ 4 := by decide
                rw [this]; exact Nat.mul_le_mul_left _ hN2.le
            _ = 2 ^ (4 + N / 2) := (pow_add 2 4 (N / 2)).symm
            _ ≤ 2 ^ (N - N / 4) := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast h1
      have hpow_split : (2 : ℝ) ^ N = (2 : ℝ) ^ (N / 4) * (2 : ℝ) ^ (N - N / 4) := by
        rw [← pow_add, show N / 4 + (N - N / 4) = N by omega]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (N : ℝ))]
      calc 2 * ((3 : ℝ) ^ l / (2 : ℝ) ^ N) * (8 * (N : ℝ))
          = ((3 : ℝ) ^ l / (2 : ℝ) ^ (N / 4)) * (16 * (N : ℝ) / (2 : ℝ) ^ (N - N / 4)) := by
            rw [hpow_split]; ring
        _ ≤ 1 * 1 := by
            refine mul_le_mul ?_ ?_ (by positivity) (by norm_num)
            · rw [div_le_one (by positivity)]; exact h34.trans h2l_N4
            · rw [div_le_one (by positivity)]; exact hN_le_2
        _ = 1 := one_mul 1
    have hyx_abs : |y - x| ≤ (l : ℝ) / (N : ℝ) := by
      have ho_le : (vecOddCnt l (parityVec l n) : ℝ) ≤ (l : ℝ) := by
        have hle : ∀ r (v : Fin r → Bool), vecOddCnt r v ≤ r := by
          intro r v
          induction r with
          | zero => simp [vecOddCnt]
          | succ r ih => rw [vecOddCnt_succ]; have := ih (Fin.init v); split_ifs <;> omega
        exact_mod_cast hle l (parityVec l n)
      have ho_nn : 0 ≤ (vecOddCnt l (parityVec l n) : ℝ) := Nat.cast_nonneg _
      have hdiff_abs : |Real.logb 2 (T^[l] n : ℝ) - Real.logb 2 (n : ℝ)| ≤ (l : ℝ) := by
        rw [abs_le]
        have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_pos
        have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        have hinvN : 1 / (8 * (N : ℝ)) ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        constructor <;> nlinarith
      dsimp only [x, y]
      rw [← sub_div, abs_div, abs_of_pos hNpos]
      exact div_le_div_of_nonneg_right hdiff_abs hNpos.le
    have htay := rampPhi_taylor x y
    have hlin_eq : ((l : ℝ) / (N : ℝ)) *
          (α_c - Real.logb 2 3 * ((vecOddCnt l (parityVec l n) : ℝ) / (l : ℝ) - 1 / 2)) =
        -((vecOddCnt l (parityVec l n) : ℝ) * Real.logb 2 3 - (l : ℝ)) / (N : ℝ) := by
      have hl_ne : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
      dsimp only [α_c]; field_simp [hl_ne, hNpos.ne']; ring
    have herr_eq : errFn n = (rampPhi y - rampPhi x + (y - x) * tentPsi x) -
        ((y - x) - ((vecOddCnt l (parityVec l n) : ℝ) * Real.logb 2 3 - (l : ℝ)) / (N : ℝ)) * tentPsi x := by
      dsimp only [errFn, F_Φ, x, y]
      rw [hlin_eq]; ring
    rw [herr_eq]
    have hgap_abs : |(y - x) - ((vecOddCnt l (parityVec l n) : ℝ) * Real.logb 2 3 - (l : ℝ)) / (N : ℝ)| ≤
        1 / (8 * (N : ℝ) ^ 2) := by
      dsimp only [x, y]
      rw [← sub_div, ← sub_div, abs_div, abs_of_pos hNpos, abs_of_nonneg (by linarith)]
      have h1 : (Real.logb 2 (T^[l] n : ℝ) - Real.logb 2 (n : ℝ) -
          ((vecOddCnt l (parityVec l n) : ℝ) * Real.logb 2 3 - (l : ℝ))) / (N : ℝ) ≤
          (1 / (8 * (N : ℝ))) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hNpos.le
      have h2 : (1 / (8 * (N : ℝ))) / (N : ℝ) = 1 / (8 * (N : ℝ) ^ 2) := by ring
      linarith
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_pos
    calc |(rampPhi y - rampPhi x + (y - x) * tentPsi x) -
          ((y - x) - ((vecOddCnt l (parityVec l n) : ℝ) * Real.logb 2 3 - (l : ℝ)) / (N : ℝ)) * tentPsi x|
        ≤ |rampPhi y - rampPhi x + (y - x) * tentPsi x| +
          |((y - x) - ((vecOddCnt l (parityVec l n) : ℝ) * Real.logb 2 3 - (l : ℝ)) / (N : ℝ)) * tentPsi x| :=
          abs_sub _ _
      _ ≤ 24 * (y - x) ^ 2 + (1 / (8 * (N : ℝ) ^ 2)) * 4 := by
          gcongr
          · rw [abs_mul, abs_of_nonneg (tentPsi_nonneg x)]
            exact mul_le_mul hgap_abs (tentPsi_le_four x) (tentPsi_nonneg x) (by positivity)
      _ ≤ 24 * ((l : ℝ) / (N : ℝ)) ^ 2 + (1 / (N : ℝ) ^ 2) := by
          have hyx2 : (y - x) ^ 2 ≤ ((l : ℝ) / (N : ℝ)) ^ 2 := by
            rw [← sq_abs (y - x)]
            exact pow_le_pow_left₀ (abs_nonneg _) hyx_abs 2
          have h12 : (1 / (8 * (N : ℝ) ^ 2)) * 4 ≤ 1 / (N : ℝ) ^ 2 := by
            have : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
            field_simp [this.ne']; norm_num
          linarith
      _ ≤ 25 * ((l : ℝ) / (N : ℝ)) ^ 2 := by
          have : 1 / (N : ℝ) ^ 2 ≤ ((l : ℝ) / (N : ℝ)) ^ 2 := by
            rw [div_pow]; exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
          linarith
  have hdecomp : j v = α_c * shellMu j v N (fun _ => 1) -
      Real.logb 2 3 * shellMu j v N (fun n => (vecOddCnt l (parityVec l n) : ℝ) / (l : ℝ) - 1 / 2) +
      (1 / (l : ℝ)) * ∑ n ∈ S_N, j n * errFn n := by
    have hl_ne : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
    have hsum_id : ∑ n ∈ S_N, j n * (F_Φ (T^[l] n) - F_Φ n) =
        ((l : ℝ) * α_c) * shellMu j v N (fun _ => 1) -
        ((l : ℝ) * Real.logb 2 3) * shellMu j v N (fun n => (vecOddCnt l (parityVec l n) : ℝ) / (l : ℝ) - 1 / 2) +
        ∑ n ∈ S_N, j n * errFn n := by
      unfold shellMu; dsimp only [S_N, errFn]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [htele_SN] at hsum_id
    calc j v = (1 / (l : ℝ)) * ((l : ℝ) * j v) := by field_simp [hl_ne]
      _ = (1 / (l : ℝ)) * (((l : ℝ) * α_c) * shellMu j v N (fun _ => 1) -
            ((l : ℝ) * Real.logb 2 3) * shellMu j v N (fun n => (vecOddCnt l (parityVec l n) : ℝ) / (l : ℝ) - 1 / 2) +
            ∑ n ∈ S_N, j n * errFn n) := by rw [hsum_id]
      _ = α_c * shellMu j v N (fun _ => 1) -
            Real.logb 2 3 * shellMu j v N (fun n => (vecOddCnt l (parityVec l n) : ℝ) / (l : ℝ) - 1 / 2) +
            (1 / (l : ℝ)) * ∑ n ∈ S_N, j n * errFn n := by
          have hl_mul : (1 / (l : ℝ)) * (l : ℝ) = 1 := one_div_mul_cancel hl_ne
          calc _ = ((1 / (l : ℝ)) * (l : ℝ)) * (α_c * shellMu j v N (fun _ => 1) -
                    Real.logb 2 3 * shellMu j v N (fun n => (vecOddCnt l (parityVec l n) : ℝ) / (l : ℝ) - 1 / 2)) +
                    (1 / (l : ℝ)) * ∑ n ∈ S_N, j n * errFn n := by ring
            _ = _ := by rw [hl_mul, one_mul]
  have hpar_bd : |shellMu j v N (fun n => (vecOddCnt l (parityVec l n) : ℝ) / (l : ℝ) - 1 / 2)| ≤
      Real.sqrt (shellEnergy j N) * Real.sqrt (8 / ((N : ℝ) * (l : ℝ))) := by
    unfold shellMu
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (N : ℝ))]
    have hcs := shell_cauchy_schwarz j
      (fun n => tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ)) *
        ((vecOddCnt l (parityVec l n) : ℝ) / (l : ℝ) - 1 / 2))
      N (shellSet v N) (Finset.filter_subset _ _)
    have hper_g : ∀ n, ((vecOddCnt l (parityVec l (n + 2 ^ l)) : ℝ) / (l : ℝ) - 1 / 2) ^ 2 =
        ((vecOddCnt l (parityVec l n) : ℝ) / (l : ℝ) - 1 / 2) ^ 2 := fun n => by
      have := (shortcut_add_pow_two l n 1).1; rw [mul_one] at this; rw [this]
    have hdyad := dyadic_periodic_weighted_sum_le (N := N) (P := 2 ^ l)
      (g := fun n => ((vecOddCnt l (parityVec l n) : ℝ) / (l : ℝ) - 1 / 2) ^ 2)
      (Nat.one_le_pow _ _ (by decide)) h2l_le (fun _ => sq_nonneg _) hper_g
    have havg_var : (1 / ((2 ^ l : ℕ) : ℝ)) *
        ∑ r ∈ Finset.range (2 ^ l), ((vecOddCnt l (parityVec l r) : ℝ) / (l : ℝ) - 1 / 2) ^ 2 =
        1 / (4 * (l : ℝ)) := by
      have havg := avg_parityVec_over_period (r := l) (m := l) (M := 1) le_rfl le_rfl
        (fun w => ((vecOddCnt l w : ℝ) / (l : ℝ) - 1 / 2) ^ 2)
      simp only [mul_one] at havg
      rw [havg]
      have hrew : ∑ w : Fin l → Bool, ((vecOddCnt l w : ℝ) / (l : ℝ) - 1 / 2) ^ 2 =
          (1 / (4 * (l : ℝ) ^ 2)) * ∑ w : Fin l → Bool, (2 * (vecOddCnt l w : ℝ) - (l : ℝ)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hl_ne : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
        field_simp [hl_ne]; ring
      rw [hrew, parity_oddCnt_variance_sum l]
      have hl_ne : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
      have h2l_ne : (2 : ℝ) ^ l ≠ 0 := by positivity
      field_simp [hl_ne, h2l_ne]
    rw [havg_var] at hdyad
    have hpsi16 : ∑ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)),
        (1 / (n : ℝ)) * (tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ)) *
          ((vecOddCnt l (parityVec l n) : ℝ) / (l : ℝ) - 1 / 2)) ^ 2 ≤
        8 * (N : ℝ) / (l : ℝ) := by
      calc _ ≤ ∑ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)),
            16 * ((1 / (n : ℝ)) * ((vecOddCnt l (parityVec l n) : ℝ) / (l : ℝ) - 1 / 2) ^ 2) := by
            refine Finset.sum_le_sum fun n _ => ?_
            have h4 : (tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ))) ^ 2 ≤ 16 := by
              have := tentPsi_le_four (Real.logb 2 (n : ℝ) / (N : ℝ))
              nlinarith [tentPsi_nonneg (Real.logb 2 (n : ℝ) / (N : ℝ))]
            rw [mul_pow]; nlinarith [show (0 : ℝ) ≤ (1 / (n : ℝ)) * ((vecOddCnt l (parityVec l n) : ℝ) / (l : ℝ) - 1 / 2) ^ 2 by positivity]
        _ = 16 * ∑ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)),
            (1 / (n : ℝ)) * ((vecOddCnt l (parityVec l n) : ℝ) / (l : ℝ) - 1 / 2) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ 16 * (2 * (N : ℝ) * (1 / (4 * (l : ℝ)))) := by gcongr
        _ = 8 * (N : ℝ) / (l : ℝ) := by ring
    have hsq_bd := Real.sqrt_le_sqrt hpsi16
    have hN_pull : (1 / (N : ℝ)) * Real.sqrt (8 * (N : ℝ) / (l : ℝ)) = Real.sqrt (8 / ((N : ℝ) * (l : ℝ))) := by
      rw [show (1 / (N : ℝ)) = Real.sqrt (1 / (N : ℝ) ^ 2) by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq hNpos.le]]
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hNpos.ne']
    calc (1 / (N : ℝ)) * |∑ n ∈ shellSet v N, j n * (tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ)) *
          ((vecOddCnt l (parityVec l n) : ℝ) / (l : ℝ) - 1 / 2))|
        ≤ (1 / (N : ℝ)) * (Real.sqrt (shellEnergy j N) * Real.sqrt (8 * (N : ℝ) / (l : ℝ))) := by
          gcongr; exact hcs.trans (mul_le_mul_of_nonneg_left hsq_bd (Real.sqrt_nonneg _))
      _ = Real.sqrt (shellEnergy j N) * Real.sqrt (8 / ((N : ℝ) * (l : ℝ))) := by rw [← hN_pull]; ring
  have herr_bd : |(1 / (l : ℝ)) * ∑ n ∈ S_N, j n * errFn n| ≤
      (50 * (l : ℝ) / (N : ℝ) ^ (3 / 2 : ℝ)) * Real.sqrt (shellEnergy j N) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (l : ℝ))]
    set errCut : ℕ → ℝ := fun n => if n ∈ S_N then errFn n else 0
    have hsum_cut : ∑ n ∈ S_N, j n * errFn n = ∑ n ∈ S_N, j n * errCut n :=
      Finset.sum_congr rfl fun n hn => by dsimp only [errCut]; simp [hn]
    rw [hsum_cut]
    have hcs := shell_cauchy_schwarz j errCut N S_N (Finset.filter_subset _ _)
    have hdyad1 := dyadic_periodic_weighted_sum_le (N := N) (P := 1) le_rfl (Nat.one_le_pow _ _ (by decide))
      (fun _ => zero_le_one) (fun _ => rfl)
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_one, div_one, mul_one] at hdyad1
    have herr2 : ∑ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)), (1 / (n : ℝ)) * (errCut n) ^ 2 ≤
        2 * (N : ℝ) * (25 * ((l : ℝ) / (N : ℝ)) ^ 2) ^ 2 := by
      calc _ ≤ ∑ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)),
            (1 / (n : ℝ)) * (25 * ((l : ℝ) / (N : ℝ)) ^ 2) ^ 2 := by
            refine Finset.sum_le_sum fun n _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            dsimp only [errCut]
            split_ifs with hn
            · rw [← sq_abs (errFn n)]
              exact pow_le_pow_left₀ (abs_nonneg _) (herr_pt n hn) 2
            · rw [zero_pow (by decide)]; positivity
        _ = (∑ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)), (1 / (n : ℝ))) *
            (25 * ((l : ℝ) / (N : ℝ)) ^ 2) ^ 2 := by rw [Finset.sum_mul]
        _ ≤ (2 * (N : ℝ)) * (25 * ((l : ℝ) / (N : ℝ)) ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_right hdyad1 (by positivity)
    have hsq_bd : Real.sqrt (∑ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)),
        (1 / (n : ℝ)) * (errCut n) ^ 2) ≤
        2 * Real.sqrt (N : ℝ) * (25 * ((l : ℝ) / (N : ℝ)) ^ 2) := by
      calc _ ≤ Real.sqrt (2 * (N : ℝ) * (25 * ((l : ℝ) / (N : ℝ)) ^ 2) ^ 2) := Real.sqrt_le_sqrt herr2
        _ = Real.sqrt (2 * (N : ℝ)) * (25 * ((l : ℝ) / (N : ℝ)) ^ 2) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        _ ≤ (2 * Real.sqrt (N : ℝ)) * (25 * ((l : ℝ) / (N : ℝ)) ^ 2) := by
            gcongr
            rw [Real.sqrt_mul (by norm_num)]
            have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
            nlinarith [Real.sqrt_nonneg (N : ℝ)]
    have hN32 : (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) * Real.sqrt (N : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hNpos.le (by norm_num)]; norm_num
    have hl_ne : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
    have hsqN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    calc (1 / (l : ℝ)) * |∑ n ∈ S_N, j n * errCut n|
        ≤ (1 / (l : ℝ)) * (Real.sqrt (shellEnergy j N) *
            (2 * Real.sqrt (N : ℝ) * (25 * ((l : ℝ) / (N : ℝ)) ^ 2))) := by
          gcongr; exact hcs.trans (mul_le_mul_of_nonneg_left hsq_bd (Real.sqrt_nonneg _))
      _ = (50 * (l : ℝ) / (N : ℝ) ^ (3 / 2 : ℝ)) * Real.sqrt (shellEnergy j N) := by
          rw [hN32]
          have hsq2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
          field_simp [hl_ne, hNpos.ne', hsqN_ne]; rw [hsq2]; ring
  have hpar_tiny : |Real.logb 2 3 * shellMu j v N (fun n => (vecOddCnt l (parityVec l n) : ℝ) / (l : ℝ) - 1 / 2)| ≤
      |j v| / 32 := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < Real.logb 2 3)]
    have hl_ge64 : 64 * Real.log (N : ℝ) ≤ (l : ℝ) := by
      have h1 : Real.log (N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
        rw [le_div_iff₀ hlog2_pos]; nlinarith
      linarith
    have hprod_le : shellEnergy j N * (8 / ((N : ℝ) * (l : ℝ))) ≤ (|j v| / 128) ^ 2 := by
      have h1 : shellEnergy j N * (8 / ((N : ℝ) * (l : ℝ))) ≤
          (c_v * (N : ℝ) * Real.log (N : ℝ)) * (8 / ((N : ℝ) * (64 * Real.log (N : ℝ)))) := by gcongr
      have h2 : (c_v * (N : ℝ) * Real.log (N : ℝ)) * (8 / ((N : ℝ) * (64 * Real.log (N : ℝ)))) =
          c_v / 8 := by field_simp [hNpos.ne', hlogN_pos.ne']; ring
      have h3 : (|j v| / 128) ^ 2 = (1 / 16384 : ℝ) * |j v| ^ 2 := by ring
      linarith
    have hsq := Real.sqrt_le_sqrt hprod_le
    rw [Real.sqrt_mul hE_nn, Real.sqrt_sq (by positivity)] at hsq
    have h3 : Real.logb 2 3 * |shellMu j v N (fun n => (vecOddCnt l (parityVec l n) : ℝ) / (l : ℝ) - 1 / 2)| ≤
        2 * (|j v| / 128) := by
      calc _ ≤ 2 * (Real.sqrt (shellEnergy j N) * Real.sqrt (8 / ((N : ℝ) * (l : ℝ)))) :=
            mul_le_mul (by linarith) hpar_bd (abs_nonneg _) (by norm_num)
        _ ≤ 2 * (|j v| / 128) := by gcongr
    linarith [abs_nonneg (j v)]
  have herr_tiny : |(1 / (l : ℝ)) * ∑ n ∈ S_N, j n * errFn n| ≤ |j v| / 32 := by
    have hE_sqrt : Real.sqrt (shellEnergy j N) ≤ Real.sqrt (N : ℝ) * Real.sqrt (c_v * Real.log (N : ℝ)) := by
      rw [← Real.sqrt_mul hNpos.le]
      exact Real.sqrt_le_sqrt (by linarith)
    have hN32 : (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) * Real.sqrt (N : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hNpos.le (by norm_num)]; norm_num
    have hratio : 50 * (l : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (-1 / 24 : ℝ) := by
      have hlog_lt : Real.log (N : ℝ) < (1 / 100 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) := by
        rwa [div_lt_iff₀ (by positivity)] at hlogN_bd
      have h1 : 50 * (l : ℝ) ≤ 64 * (N : ℝ) ^ (1 / 6 : ℝ) := by linarith
      have h2 : 64 * (N : ℝ) ^ (1 / 6 : ℝ) ≤ (N : ℝ) ^ (23 / 24 : ℝ) := by
        have hpow : (N : ℝ) ^ (23 / 24 : ℝ) = (N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (19 / 24 : ℝ) := by
          rw [← Real.rpow_add hNpos]; norm_num
        have h64 : (64 : ℝ) ≤ (N : ℝ) ^ (19 / 24 : ℝ) := by
          have h19 : (1 / 2 : ℝ) ≤ (19 / 24 : ℝ) := by norm_num
          have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
          calc (64 : ℝ) ≤ 100 := by norm_num
            _ = Real.sqrt 10000 := by rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hN10000)
            _ = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
            _ ≤ (N : ℝ) ^ (19 / 24 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1R h19
        rw [hpow]; nlinarith [Real.rpow_pos_of_pos hNpos (1 / 6 : ℝ)]
      rw [div_le_iff₀ hNpos, show (N : ℝ) ^ (-1 / 24 : ℝ) * (N : ℝ) = (N : ℝ) ^ (23 / 24 : ℝ) by
        conv_rhs => rw [show (23 / 24 : ℝ) = (-1 / 24 : ℝ) + 1 by norm_num]
        rw [Real.rpow_add hNpos, Real.rpow_one]]
      linarith
    calc |(1 / (l : ℝ)) * ∑ n ∈ S_N, j n * errFn n|
        ≤ (50 * (l : ℝ) / ((N : ℝ) * Real.sqrt (N : ℝ))) *
            (Real.sqrt (N : ℝ) * Real.sqrt (c_v * Real.log (N : ℝ))) := by
          rw [← hN32]; exact herr_bd.trans (mul_le_mul_of_nonneg_left hE_sqrt (by positivity))
      _ = (50 * (l : ℝ) / (N : ℝ)) * Real.sqrt (c_v * Real.log (N : ℝ)) := by
          have hsqN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
          field_simp [hNpos.ne', hsqN_ne]
      _ ≤ (N : ℝ) ^ (-1 / 24 : ℝ) * Real.sqrt (c_v * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hratio (Real.sqrt_nonneg _)
      _ ≤ |j v| / 32 := by linarith [abs_nonneg (j v)]
  have htri : |j v| ≤ α_c * |shellMu j v N (fun _ => 1)| +
      |Real.logb 2 3 * shellMu j v N (fun n => (vecOddCnt l (parityVec l n) : ℝ) / (l : ℝ) - 1 / 2)| +
      |(1 / (l : ℝ)) * ∑ n ∈ S_N, j n * errFn n| := by
    have h1 : |j v| ≤ |α_c * shellMu j v N (fun _ => 1) -
        Real.logb 2 3 * shellMu j v N (fun n => (vecOddCnt l (parityVec l n) : ℝ) / (l : ℝ) - 1 / 2)| +
        |(1 / (l : ℝ)) * ∑ n ∈ S_N, j n * errFn n| := by
      rw [hdecomp]; exact abs_add_le _ _
    have h2 : |α_c * shellMu j v N (fun _ => 1) -
        Real.logb 2 3 * shellMu j v N (fun n => (vecOddCnt l (parityVec l n) : ℝ) / (l : ℝ) - 1 / 2)| ≤
        |α_c * shellMu j v N (fun _ => 1)| +
        |Real.logb 2 3 * shellMu j v N (fun n => (vecOddCnt l (parityVec l n) : ℝ) / (l : ℝ) - 1 / 2)| := abs_sub _ _
    rw [abs_mul, abs_of_pos (by linarith : 0 < α_c)] at h2
    linarith
  nlinarith [abs_nonneg (shellMu j v N (fun _ => 1))]

/-- Step 2 of `critical_off_cycle_shell_energy_lower`: Cesàro shift error `|μ_N(ρ_k) - μ_N(A_m)| ≤ |j v| / 100`. -/
private lemma shell_step2_cesaro_shift {j : ℕ → ℝ} (hj : IsGroundedConserved j)
    {v N m k : ℕ} {c_v : ℝ} (hv : IsNonperiodicShortcut v)
    (hN10000 : 10000 ≤ N) (hv_lt : (v : ℝ) < (2 : ℝ) ^ (N / 4))
    (hm_ge1 : 1 ≤ m) (hm_lt_N8 : m < N / 8) (hm_le : (m : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ))
    (hk_le : (k : ℝ) ≤ Real.logb 2 (N : ℝ) / 8)
    (hsqrt_err : (N : ℝ) ^ (-1 / 24 : ℝ) * Real.sqrt (c_v * Real.log (N : ℝ)) < |j v| / 100000)
    (hlt_E : shellEnergy j N < c_v * (N : ℝ) * Real.log (N : ℝ)) :
    |shellMu j v N (fun n => syrDensity k n) - shellMu j v N (fun n => cesaroAvg m k n)| ≤ |j v| / 100 := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  set S_N := shellSet v N
  have hsingle_r : ∀ r < m,
      |shellMu j v N (fun n => syrDensity k n) - shellMu j v N (fun n => syrDensity k (T^[r] n))| ≤
        (32 * (m : ℝ) * (2 : ℝ) ^ k / (N : ℝ) ^ (3 / 2 : ℝ)) * Real.sqrt (shellEnergy j N) := by
    intro r hr
    set F_g : ℕ → ℝ := fun n => tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ)) * syrDensity k n
    have hFg_zero : ∀ n ≥ 2 ^ (2 * N), F_g n = 0 := by
      intro n hn
      have hnot : n ∉ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)) := by rw [Finset.mem_Ico]; omega
      have hp0 : tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ)) = 0 := by
        by_contra hne; exact hnot (shell_psi_in_Ico hN1 n hne)
      dsimp only [F_g]; rw [hp0, zero_mul]
    have hv_lt_M : v < 2 ^ (2 * N) := by
      have : (v : ℝ) < (2 : ℝ) ^ (2 * N) := lt_of_lt_of_le hv_lt (pow_le_pow_right₀ (by norm_num) (by omega))
      exact_mod_cast this
    have htele := cone_iter_step_sum hj hv hv_lt_M hFg_zero (r := r)
    have hFg_v : ∀ t ∈ Finset.range r, F_g (T^[t + 1] v) = 0 := by
      intro t ht
      rw [Finset.mem_range] at ht
      have hTpos : (0 : ℝ) < (T^[t + 1] v : ℝ) := by exact_mod_cast T_iter_pos hv.1 (t + 1)
      have hT_lt : (T^[t + 1] v : ℝ) < (2 : ℝ) ^ ((5 / 4 : ℝ) * (N : ℝ)) := by
        calc (T^[t + 1] v : ℝ) ≤ (2 : ℝ) ^ (t + 1) * (v : ℝ) := by exact_mod_cast T_iter_le_two_pow_mul hv.1 (t + 1)
          _ < (2 : ℝ) ^ (t + 1) * (2 : ℝ) ^ (N / 4) := by gcongr
          _ = (2 : ℝ) ^ ((t + 1 + N / 4 : ℕ) : ℝ) := by rw [← pow_add, Real.rpow_natCast]
          _ < (2 : ℝ) ^ ((5 / 4 : ℝ) * (N : ℝ)) := by
              refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
              have : t + 1 + N / 4 < N := by omega
              have hR : ((t + 1 + N / 4 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast this
              linarith
      have hlog : Real.logb 2 (T^[t + 1] v : ℝ) / (N : ℝ) ≤ 5 / 4 := by
        rw [div_le_iff₀ hNpos]
        exact (Real.logb_lt_iff_lt_rpow (by norm_num) hTpos |>.mpr hT_lt).le
      dsimp only [F_g]; rw [tentPsi_zero_of_le _ hlog, zero_mul]
    rw [Finset.sum_congr rfl hFg_v, Finset.sum_const_zero, mul_zero] at htele
    have hS_sub_R : S_N ⊆ (Finset.range (2 ^ (r + 1) * 2 ^ (2 * N) + 2)).filter (InConeT v) := by
      intro n hn
      dsimp only [S_N, shellSet] at hn
      rw [Finset.mem_filter, Finset.mem_Ico] at hn
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hn.2⟩
      have : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by decide)
      nlinarith
    have hcons_SN : ∑ n ∈ S_N, j n * (F_g (T^[r] n) - F_g n) = 0 := by
      rw [← htele]
      refine Finset.sum_subset hS_sub_R fun n hn hnot => ?_
      rw [Finset.mem_filter] at hn
      have hnotIco : n ∉ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)) :=
        fun h => hnot (Finset.mem_filter.mpr ⟨h, hn.2⟩)
      have h1 : tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ)) = 0 := by
        by_contra hne; exact hnotIco (shell_psi_in_Ico hN1 n hne)
      have h2 : tentPsi (Real.logb 2 (T^[r] n : ℝ) / (N : ℝ)) = 0 := by
        by_contra hne; exact hnotIco (shell_shift_in_Ico hN1 (by omega) (Or.inr hne))
      dsimp only [F_g]; rw [h1, h2]; ring
    set diffFn : ℕ → ℝ := fun n =>
      if n ∈ S_N then
        (tentPsi (Real.logb 2 (T^[r] n : ℝ) / (N : ℝ)) - tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ))) *
          syrDensity k (T^[r] n)
      else 0
    have hμ_diff : shellMu j v N (fun n => syrDensity k n) - shellMu j v N (fun n => syrDensity k (T^[r] n)) =
        (1 / (N : ℝ)) * ∑ n ∈ S_N, j n * diffFn n := by
      unfold shellMu; dsimp only [S_N]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      have hadd := add_zero (∑ n ∈ shellSet v N, (j n * (tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ)) * syrDensity k n) -
        j n * (tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ)) * syrDensity k (T^[r] n))))
      rw [← hadd, ← hcons_SN, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      dsimp only [F_g, diffFn, S_N]; simp only [hn, ↓reduceIte]; ring
    rw [hμ_diff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (N : ℝ))]
    have hdiff_pt : ∀ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)),
        |diffFn n| ≤ 16 * (m : ℝ) / (N : ℝ) * (2 : ℝ) ^ k := by
      intro n hn
      dsimp only [diffFn]
      split_ifs with hnS
      · have hn_pos : 1 ≤ n := by
          have := (Finset.mem_Ico.mp hn).1
          have : 1 ≤ 2 ^ N := Nat.one_le_pow _ _ (by decide); omega
        have hTpos : (0 : ℝ) < (T^[r] n : ℝ) := by exact_mod_cast T_iter_pos hn_pos r
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        have hlog_bd : |Real.logb 2 (T^[r] n : ℝ) - Real.logb 2 (n : ℝ)| ≤ (r : ℝ) := by
          rw [← Real.logb_div hTpos.ne' hnR.ne', abs_le]
          have hlo : (2 : ℝ) ^ (-(r : ℝ)) ≤ (T^[r] n : ℝ) / (n : ℝ) := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_eq_one_div,
              div_le_div_iff₀ (by positivity) hnR, one_mul, mul_comm]
            exact_mod_cast T_iter_mul_pow_ge r n
          have hhi : (T^[r] n : ℝ) / (n : ℝ) ≤ (2 : ℝ) ^ (r : ℝ) := by
            rw [Real.rpow_natCast, div_le_iff₀ hnR]
            exact_mod_cast T_iter_le_two_pow_mul hn_pos r
          constructor
          · have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hlo
            rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
          · have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hhi
            rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
        have hlip : |tentPsi (Real.logb 2 (T^[r] n : ℝ) / (N : ℝ)) - tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ))| ≤
            16 * (m : ℝ) / (N : ℝ) := by
          calc _ ≤ 16 * |Real.logb 2 (T^[r] n : ℝ) / (N : ℝ) - Real.logb 2 (n : ℝ) / (N : ℝ)| :=
                tentPsi_lipschitz _ _
            _ = 16 * (|Real.logb 2 (T^[r] n : ℝ) - Real.logb 2 (n : ℝ)| / (N : ℝ)) := by
                rw [← sub_div, abs_div, abs_of_pos hNpos]
            _ ≤ 16 * ((r : ℝ) / (N : ℝ)) := by gcongr
            _ ≤ 16 * ((m : ℝ) / (N : ℝ)) := by gcongr
            _ = 16 * (m : ℝ) / (N : ℝ) := by ring
        rw [abs_mul, abs_of_nonneg (syrDensity_nonneg k _)]
        exact mul_le_mul hlip (syrDensity_le_two_pow k _) (syrDensity_nonneg k _) (by positivity)
      · rw [abs_zero]; positivity
    have hcs := shell_cauchy_schwarz j diffFn N S_N (Finset.filter_subset _ _)
    have hdyad1 := dyadic_periodic_weighted_sum_le (N := N) (P := 1) le_rfl (Nat.one_le_pow _ _ (by decide))
      (fun _ => zero_le_one) (fun _ => rfl)
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_one, div_one, mul_one] at hdyad1
    have hsq_sum : ∑ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)), (1 / (n : ℝ)) * (diffFn n) ^ 2 ≤
        2 * (N : ℝ) * (16 * (m : ℝ) / (N : ℝ) * (2 : ℝ) ^ k) ^ 2 := by
      calc _ ≤ ∑ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)),
            (1 / (n : ℝ)) * (16 * (m : ℝ) / (N : ℝ) * (2 : ℝ) ^ k) ^ 2 := by
            refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← sq_abs (diffFn n)]; exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_pt n hn) 2
        _ = (∑ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)), (1 / (n : ℝ))) *
            (16 * (m : ℝ) / (N : ℝ) * (2 : ℝ) ^ k) ^ 2 := by rw [Finset.sum_mul]
        _ ≤ 2 * (N : ℝ) * (16 * (m : ℝ) / (N : ℝ) * (2 : ℝ) ^ k) ^ 2 :=
            mul_le_mul_of_nonneg_right hdyad1 (by positivity)
    have hsq_bd : Real.sqrt (∑ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)), (1 / (n : ℝ)) * (diffFn n) ^ 2) ≤
        2 * Real.sqrt (N : ℝ) * (16 * (m : ℝ) / (N : ℝ) * (2 : ℝ) ^ k) := by
      calc _ ≤ Real.sqrt (2 * (N : ℝ) * (16 * (m : ℝ) / (N : ℝ) * (2 : ℝ) ^ k) ^ 2) := Real.sqrt_le_sqrt hsq_sum
        _ = Real.sqrt (2 * (N : ℝ)) * (16 * (m : ℝ) / (N : ℝ) * (2 : ℝ) ^ k) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        _ ≤ (2 * Real.sqrt (N : ℝ)) * (16 * (m : ℝ) / (N : ℝ) * (2 : ℝ) ^ k) := by
            gcongr
            rw [Real.sqrt_mul (by norm_num)]
            have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
            nlinarith [Real.sqrt_nonneg (N : ℝ)]
    have hN32 : (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) * Real.sqrt (N : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hNpos.le (by norm_num)]; norm_num
    have hsqN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    calc (1 / (N : ℝ)) * |∑ n ∈ S_N, j n * diffFn n|
        ≤ (1 / (N : ℝ)) * (Real.sqrt (shellEnergy j N) *
            (2 * Real.sqrt (N : ℝ) * (16 * (m : ℝ) / (N : ℝ) * (2 : ℝ) ^ k))) := by
          gcongr; exact hcs.trans (mul_le_mul_of_nonneg_left hsq_bd (Real.sqrt_nonneg _))
      _ = (32 * (m : ℝ) * (2 : ℝ) ^ k / (N : ℝ) ^ (3 / 2 : ℝ)) * Real.sqrt (shellEnergy j N) := by
          rw [hN32]
          have hsq2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
          field_simp [hNpos.ne', hsqN_ne]; rw [hsq2]; ring
  have havg_diff : shellMu j v N (fun n => syrDensity k n) - shellMu j v N (fun n => cesaroAvg m k n) =
      (1 / (m : ℝ)) * ∑ r ∈ Finset.range m,
        (shellMu j v N (fun n => syrDensity k n) - shellMu j v N (fun n => syrDensity k (T^[r] n))) := by
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    unfold shellMu cesaroAvg
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_comm (s := Finset.range m) (t := shellSet v N)]
    have hlin : ∑ n ∈ shellSet v N, ∑ r ∈ Finset.range m,
          j n * (tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ)) * syrDensity k (T^[r] n)) =
        (m : ℝ) * ∑ n ∈ shellSet v N, j n * (tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ)) *
          ((1 / (m : ℝ)) * ∑ r ∈ Finset.range m, syrDensity k (T^[r] n))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]; field_simp [hm_ne]
    rw [hlin]; field_simp [hm_ne]
  rw [havg_diff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (m : ℝ))]
  have hsum_le : |∑ r ∈ Finset.range m,
      (shellMu j v N (fun n => syrDensity k n) - shellMu j v N (fun n => syrDensity k (T^[r] n)))| ≤
      (m : ℝ) * ((32 * (m : ℝ) * (2 : ℝ) ^ k / (N : ℝ) ^ (3 / 2 : ℝ)) * Real.sqrt (shellEnergy j N)) := by
    calc _ ≤ ∑ r ∈ Finset.range m,
          |shellMu j v N (fun n => syrDensity k n) - shellMu j v N (fun n => syrDensity k (T^[r] n))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range m, ((32 * (m : ℝ) * (2 : ℝ) ^ k / (N : ℝ) ^ (3 / 2 : ℝ)) * Real.sqrt (shellEnergy j N)) :=
          Finset.sum_le_sum fun r hr => hsingle_r r (Finset.mem_range.mp hr)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2k_le : (2 : ℝ) ^ k ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
    calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 (N : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
      _ = ((2 : ℝ) ^ Real.logb 2 (N : ℝ)) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; ring_nf
      _ = (N : ℝ) ^ (1 / 8 : ℝ) := by rw [Real.rpow_logb (by norm_num) (by norm_num) hNpos]
  have hE_sqrt : Real.sqrt (shellEnergy j N) ≤ Real.sqrt (N : ℝ) * Real.sqrt (c_v * Real.log (N : ℝ)) := by
    rw [← Real.sqrt_mul hNpos.le]; exact Real.sqrt_le_sqrt (by linarith)
  have hN32 : (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) * Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hNpos.le (by norm_num)]; norm_num
  have hsqN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hpow_neg : (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-5 / 24 : ℝ) := by
    rw [← Real.rpow_add hNpos, show (2 / 3 : ℝ) + 1 / 8 = 19 / 24 by norm_num,
      div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hNpos]; norm_num
  have hneg_le : (N : ℝ) ^ (-5 / 24 : ℝ) ≤ (N : ℝ) ^ (-1 / 24 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num)
  calc (1 / (m : ℝ)) * |∑ r ∈ Finset.range m,
        (shellMu j v N (fun n => syrDensity k n) - shellMu j v N (fun n => syrDensity k (T^[r] n)))|
      ≤ (1 / (m : ℝ)) * ((m : ℝ) * ((32 * (m : ℝ) * (2 : ℝ) ^ k / (N : ℝ) ^ (3 / 2 : ℝ)) * Real.sqrt (shellEnergy j N))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (32 * (m : ℝ) * (2 : ℝ) ^ k / ((N : ℝ) * Real.sqrt (N : ℝ))) * Real.sqrt (shellEnergy j N) := by
        rw [hN32]; field_simp [hm_ne, hNpos.ne', hsqN_ne]
    _ ≤ (32 * (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) / ((N : ℝ) * Real.sqrt (N : ℝ))) *
          (Real.sqrt (N : ℝ) * Real.sqrt (c_v * Real.log (N : ℝ))) := by gcongr
    _ = 32 * ((N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) / (N : ℝ)) * Real.sqrt (c_v * Real.log (N : ℝ)) := by
        field_simp [hNpos.ne', hsqN_ne]
    _ = 32 * (N : ℝ) ^ (-5 / 24 : ℝ) * Real.sqrt (c_v * Real.log (N : ℝ)) := by rw [hpow_neg]
    _ ≤ 32 * ((N : ℝ) ^ (-1 / 24 : ℝ) * Real.sqrt (c_v * Real.log (N : ℝ))) := by
        rw [mul_assoc]; gcongr
    _ ≤ |j v| / 100 := by linarith [abs_nonneg (j v)]

/-- Step 3 of `critical_off_cycle_shell_energy_lower`: Cesàro variance bound
`|μ_N(A_m) - M_k * μ_N 1| ≤ |j v| / 100`. -/
private lemma shell_step3_cesaro_var {j : ℕ → ℝ} {v N m k : ℕ} {c_v : ℝ}
    (hN10000 : 10000 ≤ N)
    (hlogN_bd : Real.log (N : ℝ) / (N : ℝ) ^ (1 / 6 : ℝ) < 1 / 100)
    (hm_ge1 : 1 ≤ m) (hm_ge : (1 / 2 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) ≤ (m : ℝ))
    (hk_gt : Real.logb 2 (N : ℝ) / 8 - 1 < (k : ℝ))
    (hk_le : (k : ℝ) ≤ Real.logb 2 (N : ℝ) / 8)
    (hP_le : 2 ^ m * 3 ^ k ≤ 2 ^ N)
    (hsqrt_err : (N : ℝ) ^ (-1 / 24 : ℝ) * Real.sqrt (c_v * Real.log (N : ℝ)) < |j v| / 100000)
    (hlt_E : shellEnergy j N < c_v * (N : ℝ) * Real.log (N : ℝ)) :
    |shellMu j v N (fun n => cesaroAvg m k n) - ternarySecondMoment k * shellMu j v N (fun _ => 1)| ≤
      |j v| / 100 := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lo : (693 / 1000 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogN_ge9 : (9 : ℝ) < Real.log (N : ℝ) := by
    have h1 : (2 : ℝ) ^ 13 < (N : ℝ) := by exact_mod_cast (show 2 ^ 13 < N by omega)
    have h2 := Real.log_lt_log (by positivity) h1
    rw [Real.log_pow] at h2; push_cast at h2; nlinarith
  have hlin : shellMu j v N (fun n => cesaroAvg m k n) - ternarySecondMoment k * shellMu j v N (fun _ => 1) =
      (1 / (N : ℝ)) * ∑ n ∈ shellSet v N, j n *
        (tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ)) * (cesaroAvg m k n - ternarySecondMoment k)) := by
    unfold shellMu
    rw [← mul_assoc, mul_comm (ternarySecondMoment k), mul_assoc, ← mul_sub, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun n _ => by ring
  rw [hlin, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (N : ℝ))]
  have hcs := shell_cauchy_schwarz j
    (fun n => tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ)) * (cesaroAvg m k n - ternarySecondMoment k))
    N (shellSet v N) (Finset.filter_subset _ _)
  have hdyad := dyadic_periodic_weighted_sum_le (N := N) (P := 2 ^ m * 3 ^ k)
    (g := fun n => (cesaroAvg m k n - ternarySecondMoment k) ^ 2)
    (Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide))) hP_le
    (fun _ => sq_nonneg _) (fun n => by rw [cesaroAvg_periodic])
  have hvar := cesaro_variance_avg_le (m := m) (k := k) hm_ge1
  have h4k_le : (4 : ℝ) ^ k ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h2k : (2 : ℝ) ^ k ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
      calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
        _ ≤ (2 : ℝ) ^ (Real.logb 2 (N : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
        _ = ((2 : ℝ) ^ Real.logb 2 (N : ℝ)) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; ring_nf
        _ = (N : ℝ) ^ (1 / 8 : ℝ) := by rw [Real.rpow_logb (by norm_num) (by norm_num) hNpos]
    calc (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
      _ ≤ ((N : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h2k 2
      _ = (N : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  have h16k_le : (1 / 16 : ℝ) ^ k ≤ 16 * (N : ℝ) ^ (-1 / 2 : ℝ) := by
    have hk_lo : Real.logb 2 (N : ℝ) / 8 - 1 ≤ (k : ℝ) := hk_gt.le
    have h1 : (2 : ℝ) ^ (-(4 * (k : ℝ))) ≤ (2 : ℝ) ^ (4 - Real.logb 2 (N : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hL : (1 / 16 : ℝ) ^ k = (2 : ℝ) ^ (-(4 * (k : ℝ))) := by
      rw [show (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℝ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      ring_nf
    have hR : (2 : ℝ) ^ (4 - Real.logb 2 (N : ℝ) / 2) = 16 * (N : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [Real.rpow_sub (by norm_num), show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num,
        div_eq_mul_inv, show Real.logb 2 (N : ℝ) / 2 = Real.logb 2 (N : ℝ) * (1 / 2) by ring,
        Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hNpos,
        ← Real.rpow_neg hNpos.le]; norm_num
    linarith
  have hvar_small : 100 * ((k : ℝ) + 1) * (4 : ℝ) ^ k / (m : ℝ) + 4 * (1 / 16 : ℝ) ^ k ≤
      100 * (N : ℝ) ^ (-1 / 4 : ℝ) := by
    have hk1_le : (k : ℝ) + 1 ≤ Real.log (N : ℝ) := by
      have h1 : Real.logb 2 (N : ℝ) / 8 < Real.log (N : ℝ) / 4 := by
        rw [Real.logb, div_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hlog_lt : Real.log (N : ℝ) < (1 / 100 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) := by
      rwa [div_lt_iff₀ (by positivity)] at hlogN_bd
    have ht1 : 100 * ((k : ℝ) + 1) * (4 : ℝ) ^ k / (m : ℝ) ≤ 2 * (N : ℝ) ^ (-1 / 4 : ℝ) := by
      calc 100 * ((k : ℝ) + 1) * (4 : ℝ) ^ k / (m : ℝ)
          ≤ 100 * ((1 / 100 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) / ((1 / 2 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ)) := by
            gcongr; linarith
        _ = 2 * ((N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ) ^ (2 / 3 : ℝ)) := by ring
        _ = 2 * (N : ℝ) ^ (-1 / 4 : ℝ) := by
            rw [← Real.rpow_add hNpos, ← Real.rpow_sub hNpos]; norm_num
    have ht2 : 4 * (1 / 16 : ℝ) ^ k ≤ 64 * (N : ℝ) ^ (-1 / 4 : ℝ) := by
      have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have hle : (N : ℝ) ^ (-1 / 2 : ℝ) ≤ (N : ℝ) ^ (-1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
      linarith
    linarith [Real.rpow_pos_of_pos hNpos (-1 / 4 : ℝ)]
  have hpsi_var : ∑ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)),
      (1 / (n : ℝ)) * (tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ)) * (cesaroAvg m k n - ternarySecondMoment k)) ^ 2 ≤
      3200 * (N : ℝ) * (N : ℝ) ^ (-1 / 4 : ℝ) := by
    calc _ ≤ 16 * ∑ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)),
          (1 / (n : ℝ)) * (cesaroAvg m k n - ternarySecondMoment k) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun n _ => ?_
          have h4 : (tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ))) ^ 2 ≤ 16 := by
            have := tentPsi_le_four (Real.logb 2 (n : ℝ) / (N : ℝ))
            nlinarith [tentPsi_nonneg (Real.logb 2 (n : ℝ) / (N : ℝ))]
          rw [mul_pow]; nlinarith [show (0 : ℝ) ≤ (1 / (n : ℝ)) * (cesaroAvg m k n - ternarySecondMoment k) ^ 2 by positivity]
      _ ≤ 16 * (2 * (N : ℝ) * (100 * (N : ℝ) ^ (-1 / 4 : ℝ))) := by
          gcongr; exact hdyad.trans (mul_le_mul_of_nonneg_left (hvar.trans hvar_small) (by positivity))
      _ = 3200 * (N : ℝ) * (N : ℝ) ^ (-1 / 4 : ℝ) := by ring
  have hsq_bd : Real.sqrt (∑ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)),
      (1 / (n : ℝ)) * (tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ)) * (cesaroAvg m k n - ternarySecondMoment k)) ^ 2) ≤
      60 * Real.sqrt (N : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ) := by
    calc _ ≤ Real.sqrt (3200 * (N : ℝ) * (N : ℝ) ^ (-1 / 4 : ℝ)) := Real.sqrt_le_sqrt hpsi_var
      _ = Real.sqrt 3200 * Real.sqrt (N : ℝ) * Real.sqrt ((N : ℝ) ^ (-1 / 4 : ℝ)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
      _ ≤ 60 * Real.sqrt (N : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ) := by
          have h3200 : Real.sqrt 3200 ≤ 60 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          have hpow8 : Real.sqrt ((N : ℝ) ^ (-1 / 4 : ℝ)) = (N : ℝ) ^ (-1 / 8 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; norm_num
          rw [hpow8]; gcongr
  have hE_sqrt : Real.sqrt (shellEnergy j N) ≤ Real.sqrt (N : ℝ) * Real.sqrt (c_v * Real.log (N : ℝ)) := by
    rw [← Real.sqrt_mul hNpos.le]; exact Real.sqrt_le_sqrt (by linarith)
  have hneg8 : (N : ℝ) ^ (-1 / 8 : ℝ) ≤ (N : ℝ) ^ (-1 / 24 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num)
  calc (1 / (N : ℝ)) * |∑ n ∈ shellSet v N, j n *
        (tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ)) * (cesaroAvg m k n - ternarySecondMoment k))|
      ≤ (1 / (N : ℝ)) * ((Real.sqrt (N : ℝ) * Real.sqrt (c_v * Real.log (N : ℝ))) *
          (60 * Real.sqrt (N : ℝ) * (N : ℝ) ^ (-1 / 8 : ℝ))) := by
        gcongr
        exact hcs.trans (mul_le_mul hE_sqrt hsq_bd (Real.sqrt_nonneg _) (by positivity))
    _ = 60 * (N : ℝ) ^ (-1 / 8 : ℝ) * Real.sqrt (c_v * Real.log (N : ℝ)) := by
        have hsq2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
        field_simp [hNpos.ne']; rw [hsq2]
    _ ≤ 60 * ((N : ℝ) ^ (-1 / 24 : ℝ) * Real.sqrt (c_v * Real.log (N : ℝ))) := by
        rw [mul_assoc]; gcongr
    _ ≤ |j v| / 100 := by linarith [abs_nonneg (j v)]

/-- **Pillar 2 Core Theorem (Critical Off-Cycle Shell Energy Lower Bound `E_N ≥ c_v * N * log N`):**
For ANY grounded conserved current `j` and ANY nonperiodic vertex `v` under `T` with `j v ≠ 0`,
there exist `c_v > 0` and `N₀ : ℕ` such that for EVERY `N ≥ N₀`:
`c_v * (N : ℝ) * Real.log (N : ℝ) ≤ shellEnergy j N`. -/
theorem critical_off_cycle_shell_energy_lower {j : ℕ → ℝ} (hj : IsGroundedConserved j)
    {v : ℕ} (hv : IsNonperiodicShortcut v) (hjv : j v ≠ 0) :
    ∃ c_v : ℝ, 0 < c_v ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c_v * (N : ℝ) * Real.log (N : ℝ) ≤ shellEnergy j N := by
  obtain ⟨c₁, hc₁_pos, hMk_lin⟩ := ternary_second_moment_linear_lower
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lo : (693 / 1000 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog2_hi : Real.log 2 < (7 / 10 : ℝ) := by have := Real.log_two_lt_d9; linarith
  have hjv_pos : 0 < |j v| := abs_pos.mpr hjv
  set c_v : ℝ := min ((c₁ / (2048 * Real.log 2)) * |j v| ^ 2) ((1 / 2048 : ℝ) * |j v| ^ 2)
  have hcv_pos : 0 < c_v := lt_min (by positivity) (by positivity)
  have htend_log : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ) ^ (1 / 6 : ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N : ℕ in atTop,
      100000 ≤ N ∧
      (v : ℝ) < (2 : ℝ) ^ (N / 4) ∧
      Real.log (N : ℝ) / (N : ℝ) ^ (1 / 6 : ℝ) < 1 / 200 ∧
      (N : ℝ) ^ (-1 / 24 : ℝ) * Real.sqrt (c_v * Real.log (N : ℝ)) < |j v| / 100000 := by
    have hev1 : ∀ᶠ N : ℕ in atTop, 100000 ≤ N := eventually_ge_atTop 100000
    have hev2 : ∀ᶠ N : ℕ in atTop, (v : ℝ) < (2 : ℝ) ^ (N / 4) := by
      filter_upwards [eventually_ge_atTop (4 * (v + 1))] with N hN
      exact_mod_cast (lt_trans (show v < N / 4 by omega) (Nat.lt_two_pow_self (n := N / 4)))
    have hev3 : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) / (N : ℝ) ^ (1 / 6 : ℝ) < 1 / 200 :=
      (tendsto_order.mp htend_log).2 _ (by norm_num)
    have hev4 : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-1 / 24 : ℝ) * Real.sqrt (c_v * Real.log (N : ℝ)) < |j v| / 100000 := by
      have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (-1 / 24 : ℝ) * Real.sqrt (c_v * Real.log (N : ℝ))) atTop (nhds 0) := by
        have hsq : Tendsto (fun x : ℝ => x ^ (-1 / 24 : ℝ) * Real.sqrt (c_v * Real.log x)) atTop (nhds 0) := by
          have hlog0 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 12 by norm_num)).tendsto_div_nhds_zero
          have hmul : Tendsto (fun x : ℝ => Real.sqrt (c_v * (Real.log x / x ^ (1 / 12 : ℝ)))) atTop (nhds (Real.sqrt (c_v * 0))) :=
            (Real.continuous_sqrt.tendsto _).comp (hlog0.const_mul c_v)
          rw [mul_zero, Real.sqrt_zero] at hmul
          refine hmul.congr' ?_
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
          have hx0 : 0 < x := by linarith
          have hlognn : 0 ≤ Real.log x := Real.log_nonneg hx.le
          rw [mul_div_assoc', Real.sqrt_div (by positivity),
            Real.sqrt_eq_rpow (x ^ (1 / 12 : ℝ)), ← Real.rpow_mul hx0.le,
            div_eq_mul_inv, ← Real.rpow_neg hx0.le, mul_comm]
          norm_num
        exact hsq.comp tendsto_natCast_atTop_atTop
      exact (tendsto_order.mp ht).2 _ (by positivity)
    filter_upwards [hev1, hev2, hev3, hev4] with N h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨c_v, hcv_pos, N₀, ?_⟩
  intro N hN
  obtain ⟨hN100000, hv_lt, hlogN_bd200, hsqrt_err⟩ := hN₀ N hN
  have hN10000 : 10000 ≤ N := by omega
  have hlogN_bd : Real.log (N : ℝ) / (N : ℝ) ^ (1 / 6 : ℝ) < 1 / 100 := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  by_contra hlt_E
  push Not at hlt_E
  have hE_nn : 0 ≤ shellEnergy j N := Finset.sum_nonneg fun _ _ => by positivity
  set l : ℕ := 64 * (Nat.ceil (Real.logb 2 (N : ℝ)) + 1)
  set m : ℕ := Nat.floor ((N : ℝ) ^ (2 / 3 : ℝ))
  set k : ℕ := Nat.floor (Real.logb 2 (N : ℝ) / 8)
  have hlogb_eq : Real.logb 2 (N : ℝ) = Real.log (N : ℝ) / Real.log 2 := rfl
  have hlogN_ge11 : (11 : ℝ) < Real.log (N : ℝ) := by
    have h1 : (2 : ℝ) ^ 16 < (N : ℝ) := by exact_mod_cast (show 2 ^ 16 < N by omega)
    have h2 := Real.log_lt_log (by positivity) h1
    rw [Real.log_pow] at h2; push_cast at h2; nlinarith
  have hlogb_ge16 : (16 : ℝ) < Real.logb 2 (N : ℝ) := by
    rw [Real.logb, lt_div_iff₀ hlog2_pos]
    have h1 : (2 : ℝ) ^ 16 < (N : ℝ) := by exact_mod_cast (show 2 ^ 16 < N by omega)
    have h2 := Real.log_lt_log (by positivity) h1
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  have hk_gt : Real.logb 2 (N : ℝ) / 8 - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
  have hk_le : (k : ℝ) ≤ Real.logb 2 (N : ℝ) / 8 := Nat.floor_le (by positivity)
  have hk_ge_log : Real.log (N : ℝ) / (16 * Real.log 2) ≤ (k : ℝ) := by
    have : Real.logb 2 (N : ℝ) / 16 ≤ Real.logb 2 (N : ℝ) / 8 - 1 := by linarith
    rw [Real.logb] at this
    have heq : Real.log (N : ℝ) / Real.log 2 / 16 = Real.log (N : ℝ) / (16 * Real.log 2) := by ring
    linarith
  have hl_ge : 64 * (Real.log (N : ℝ) / Real.log 2) ≤ (l : ℝ) := by
    have h1 : Real.logb 2 (N : ℝ) ≤ (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) := Nat.le_ceil _
    dsimp only [l]; push_cast; rw [← hlogb_eq]; linarith
  have hl_le : (l : ℝ) ≤ 128 * Real.log (N : ℝ) := by
    have h1 : (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) < Real.logb 2 (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    dsimp only [l]; push_cast
    have h2 : Real.logb 2 (N : ℝ) < (1000 / 693 : ℝ) * Real.log (N : ℝ) := by
      rw [Real.logb, div_lt_iff₀ hlog2_pos]; nlinarith
    nlinarith
  have hl_pos : 1 ≤ l := by dsimp only [l]; omega
  have hN_pow23_ge : (100 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 : (1000 : ℝ) ^ (2 / 3 : ℝ) = 100 := by
      have : (1000 : ℝ) = (10 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [← h1]
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast (show 1000 ≤ N by omega)) (by norm_num)
  have hm_ge1 : 1 ≤ m := Nat.le_floor (by linarith)
  have hm_le : (m : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hm_ge : (1 / 2 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) ≤ (m : ℝ) := by
    have h1 : (N : ℝ) ^ (2 / 3 : ℝ) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hN_pow16_le : (N : ℝ) ^ (1 / 6 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
  have hN_pow23_lt : (N : ℝ) ^ (2 / 3 : ℝ) < (N : ℝ) / 10 := by
    have h1 : (N : ℝ) ^ (1 / 3 : ℝ) > 10 := by
      have : (1000 : ℝ) ^ (1 / 3 : ℝ) = 10 := by
        have : (1000 : ℝ) = (10 : ℝ) ^ (3 : ℝ) := by norm_num
        rw [this, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [← this]
      exact Real.rpow_lt_rpow (by norm_num) (by exact_mod_cast (show 1000 < N by omega)) (by norm_num)
    have hmul : (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    nlinarith
  have hN10_lt : (N : ℝ) / 10 < ((N / 8 : ℕ) : ℝ) := by
    have hdm := Nat.div_add_mod N 8
    have hmod := Nat.mod_lt N (by decide : 0 < 8)
    have hR1 : 8 * ((N / 8 : ℕ) : ℝ) + ((N % 8 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hdm
    have hR2 : ((N % 8 : ℕ) : ℝ) < 8 := by exact_mod_cast hmod
    have hN10 : (10000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10000
    linarith
  have hm_lt_N8 : m < N / 8 := by
    exact_mod_cast (lt_trans (lt_of_le_of_lt hm_le hN_pow23_lt) hN10_lt)
  have hl_lt_N8 : l < N / 8 := by
    have hlog_lt : Real.log (N : ℝ) < (1 / 200 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) := by
      rwa [div_lt_iff₀ (by positivity)] at hlogN_bd200
    have h1 : (l : ℝ) < (N : ℝ) / 10 := by
      have hN16 : (N : ℝ) ^ (1 / 6 : ℝ) < (N : ℝ) / 10 := lt_of_le_of_lt hN_pow16_le hN_pow23_lt
      nlinarith
    exact_mod_cast (lt_trans h1 hN10_lt)
  have hk_le_N4 : 2 * k ≤ N / 4 := by
    have : (2 * k : ℝ) ≤ (l : ℝ) := by
      have : (2 * k : ℝ) ≤ Real.logb 2 (N : ℝ) / 4 := by linarith
      rw [hlogb_eq] at this; linarith
    have : 2 * k ≤ l := by exact_mod_cast this
    omega
  have h3k_le : 3 ^ k ≤ 2 ^ N := by
    have h1 : (3 : ℕ) ^ k ≤ 2 ^ (2 * k) := by
      have : (3 : ℕ) ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) k
      simpa [pow_mul] using this
    exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hP_le : 2 ^ m * 3 ^ k ≤ 2 ^ N := by
    have h3 : 3 ^ k ≤ 2 ^ (2 * k) := by
      have : (3 : ℕ) ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) k
      simpa [pow_mul] using this
    calc 2 ^ m * 3 ^ k ≤ 2 ^ m * 2 ^ (2 * k) := Nat.mul_le_mul_left _ h3
      _ = 2 ^ (m + 2 * k) := (pow_add 2 m (2 * k)).symm
      _ ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
  -- Invoke the 3 modular step lemmas!
  have hstep1 := shell_step1_mean_lower hj hv hN10000 hv_lt hlogN_bd hsqrt_err hl_pos hl_lt_N8
    hl_ge hl_le hcv_pos (min_le_right _ _) hlt_E
  have hstep2 := shell_step2_cesaro_shift hj hv hN10000 hv_lt hm_ge1 hm_lt_N8 hm_le hk_le hsqrt_err hlt_E
  have hstep3 := shell_step3_cesaro_var hN10000 hlogN_bd hm_ge1 hm_ge hk_gt hk_le hP_le hsqrt_err hlt_E
  -- **STEP 4:** Direct Cauchy–Schwarz upper bound on `|shellMu j v N ρ_k|` yields the contradiction!
  have hM_ge1 : 1 ≤ ternarySecondMoment k := by
    have := hMk_lin k; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hμ_lower : ternarySecondMoment k * |j v| ≤ |shellMu j v N (fun n => syrDensity k n)| := by
    have htri : ternarySecondMoment k * |shellMu j v N (fun _ => 1)| ≤
        |shellMu j v N (fun n => syrDensity k n)| +
        |shellMu j v N (fun n => syrDensity k n) - shellMu j v N (fun n => cesaroAvg m k n)| +
        |shellMu j v N (fun n => cesaroAvg m k n) - ternarySecondMoment k * shellMu j v N (fun _ => 1)| := by
      have hid : ternarySecondMoment k * shellMu j v N (fun _ => 1) =
          shellMu j v N (fun n => syrDensity k n) -
          (shellMu j v N (fun n => syrDensity k n) - shellMu j v N (fun n => cesaroAvg m k n)) -
          (shellMu j v N (fun n => cesaroAvg m k n) - ternarySecondMoment k * shellMu j v N (fun _ => 1)) := by ring
      have h1 := abs_sub (shellMu j v N (fun n => syrDensity k n) -
          (shellMu j v N (fun n => syrDensity k n) - shellMu j v N (fun n => cesaroAvg m k n)))
          (shellMu j v N (fun n => cesaroAvg m k n) - ternarySecondMoment k * shellMu j v N (fun _ => 1))
      have h2 := abs_sub (shellMu j v N (fun n => syrDensity k n))
          (shellMu j v N (fun n => syrDensity k n) - shellMu j v N (fun n => cesaroAvg m k n))
      rw [← hid, abs_mul, abs_of_pos (by linarith : 0 < ternarySecondMoment k)] at h1
      linarith
    nlinarith
  have hμ_upper : |shellMu j v N (fun n => syrDensity k n)| ≤
      Real.sqrt (32 * shellEnergy j N * ternarySecondMoment k / (N : ℝ)) := by
    unfold shellMu
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (N : ℝ))]
    have hcs := shell_cauchy_schwarz j
      (fun n => tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ)) * syrDensity k n)
      N (shellSet v N) (Finset.filter_subset _ _)
    have hdyad := dyadic_periodic_weighted_sum_le (N := N) (P := 3 ^ k)
      (g := fun n => (syrDensity k n) ^ 2)
      (Nat.one_le_pow _ _ (by decide)) h3k_le
      (fun _ => sq_nonneg _) (fun n => by rw [show n + 3 ^ k = n + 1 * 3 ^ k by omega, syrDensity_add_pow_three])
    have havg_M : (1 / ((3 ^ k : ℕ) : ℝ)) * ∑ r ∈ Finset.range (3 ^ k), (syrDensity k r) ^ 2 =
        ternarySecondMoment k := by
      unfold ternarySecondMoment
      congr 1; · push_cast; rfl
      refine Finset.sum_bij (fun r _ => (r : ZMod (3 ^ k))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro r₁ hr₁ r₂ hr₂ heq
        rw [Finset.mem_range] at hr₁ hr₂
        have h1 := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt hr₁, ZMod.val_natCast_of_lt hr₂] at h1
      · intro y _
        exact ⟨y.val, Finset.mem_range.mpr (ZMod.val_lt y), ZMod.natCast_zmod_val y⟩
      · intro r _; rfl
    rw [havg_M] at hdyad
    have hpsi_M : ∑ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)),
        (1 / (n : ℝ)) * (tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ)) * syrDensity k n) ^ 2 ≤
        32 * (N : ℝ) * ternarySecondMoment k := by
      calc _ ≤ 16 * ∑ n ∈ Finset.Ico ((2 : ℕ) ^ N) ((2 : ℕ) ^ (2 * N)), (1 / (n : ℝ)) * (syrDensity k n) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun n _ => ?_
            have h4 : (tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ))) ^ 2 ≤ 16 := by
              have := tentPsi_le_four (Real.logb 2 (n : ℝ) / (N : ℝ))
              nlinarith [tentPsi_nonneg (Real.logb 2 (n : ℝ) / (N : ℝ))]
            rw [mul_pow]; nlinarith [show (0 : ℝ) ≤ (1 / (n : ℝ)) * (syrDensity k n) ^ 2 by positivity]
        _ ≤ 16 * (2 * (N : ℝ) * ternarySecondMoment k) := by gcongr
        _ = 32 * (N : ℝ) * ternarySecondMoment k := by ring
    have hcomb : (1 / (N : ℝ)) * (Real.sqrt (shellEnergy j N) * Real.sqrt (32 * (N : ℝ) * ternarySecondMoment k)) =
        Real.sqrt (32 * shellEnergy j N * ternarySecondMoment k / (N : ℝ)) := by
      rw [show (1 / (N : ℝ)) = Real.sqrt (1 / (N : ℝ) ^ 2) by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq hNpos.le]]
      rw [← Real.sqrt_mul hE_nn, ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hNpos.ne']
    calc (1 / (N : ℝ)) * |∑ n ∈ shellSet v N, j n * (tentPsi (Real.logb 2 (n : ℝ) / (N : ℝ)) * syrDensity k n)|
        ≤ (1 / (N : ℝ)) * (Real.sqrt (shellEnergy j N) * Real.sqrt (32 * (N : ℝ) * ternarySecondMoment k)) := by
          gcongr; exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpsi_M) (Real.sqrt_nonneg _))
      _ = Real.sqrt (32 * shellEnergy j N * ternarySecondMoment k / (N : ℝ)) := hcomb
  have hsq_contra : (ternarySecondMoment k * |j v|) ^ 2 ≤
      32 * shellEnergy j N * ternarySecondMoment k / (N : ℝ) := by
    have h1 := pow_le_pow_left₀ (by positivity) (hμ_lower.trans hμ_upper) 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hM_lt_E : ternarySecondMoment k * |j v| ^ 2 ≤ 32 * (shellEnergy j N / (N : ℝ)) := by
    have hMpos : 0 < ternarySecondMoment k := by linarith
    have h1 : ternarySecondMoment k * (ternarySecondMoment k * |j v| ^ 2) ≤
        ternarySecondMoment k * (32 * (shellEnergy j N / (N : ℝ))) := by
      have : (ternarySecondMoment k * |j v|) ^ 2 = ternarySecondMoment k * (ternarySecondMoment k * |j v| ^ 2) := by ring
      have : 32 * shellEnergy j N * ternarySecondMoment k / (N : ℝ) =
          ternarySecondMoment k * (32 * (shellEnergy j N / (N : ℝ))) := by ring
      linarith
    exact le_of_mul_le_mul_left h1 hMpos
  have hE_div : 32 * (shellEnergy j N / (N : ℝ)) < 32 * c_v * Real.log (N : ℝ) := by
    have h1 : shellEnergy j N / (N : ℝ) < c_v * Real.log (N : ℝ) := by
      rw [div_lt_iff₀ hNpos]; linarith
    linarith
  have hcv_le1 : c_v ≤ (c₁ / (2048 * Real.log 2)) * |j v| ^ 2 := min_le_left _ _
  have hMk_big : (c₁ / (16 * Real.log 2)) * Real.log (N : ℝ) * |j v| ^ 2 ≤ ternarySecondMoment k * |j v| ^ 2 := by
    have h1 : (c₁ / (16 * Real.log 2)) * Real.log (N : ℝ) ≤ ternarySecondMoment k := by
      have h2 := hMk_lin k
      have h3 : c₁ * (Real.log (N : ℝ) / (16 * Real.log 2)) ≤ c₁ * (k : ℝ) :=
        mul_le_mul_of_nonneg_left hk_ge_log hc₁_pos.le
      have h4 : c₁ * (Real.log (N : ℝ) / (16 * Real.log 2)) = (c₁ / (16 * Real.log 2)) * Real.log (N : ℝ) := by ring
      linarith
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have h32_cv : 32 * c_v * Real.log (N : ℝ) ≤ (c₁ / (64 * Real.log 2)) * Real.log (N : ℝ) * |j v| ^ 2 := by
    calc 32 * c_v * Real.log (N : ℝ)
        ≤ 32 * ((c₁ / (2048 * Real.log 2)) * |j v| ^ 2) * Real.log (N : ℝ) := by gcongr
      _ = (c₁ / (64 * Real.log 2)) * Real.log (N : ℝ) * |j v| ^ 2 := by ring
  have hpos_gap : (0 : ℝ) < (c₁ / (64 * Real.log 2)) * Real.log (N : ℝ) * |j v| ^ 2 := by positivity
  have h4x : (c₁ / (16 * Real.log 2)) * Real.log (N : ℝ) * |j v| ^ 2 =
      4 * ((c₁ / (64 * Real.log 2)) * Real.log (N : ℝ) * |j v| ^ 2) := by ring
  linarith

/-! ### Section 2.3: Exact Test 31 Equivalence for ALL `b ≤ 2` Directly on Frozen `Collatz.iter` -/

/-- Any nontrivial Collatz cycle on frozen `Collatz.iter` gives a finitely supported nonzero
grounded conserved current, hence finite `energyENN b j < ⊤` for EVERY `b : ℝ`. -/
private lemma exists_finitely_supported_cycle_current {x k : ℕ} (hx : 0 < x) (hk : 0 < k)
    (hcyc : Collatz.iter k x = x) (hne : ¬ (x = 1 ∨ x = 2 ∨ x = 4)) :
    ∃ (C : Finset ℕ) (j : ℕ → ℝ),
      IsGroundedConserved j ∧ (∀ n ∉ C, j n = 0) ∧ ∃ m ≥ 1, j m ≠ 0 := by
  -- Helper: `Collatz.iter` addition and trivial-cycle invariance.
  have hiter_add : ∀ a b m, Collatz.iter (a + b) m = Collatz.iter b (Collatz.iter a m) := by
    intro a b m; induction a generalizing m with
    | zero => simp [Collatz.iter]
    | succ a ih => rw [Nat.succ_add]; exact ih (Collatz.step m)
  have hiter_mul : ∀ N, Collatz.iter (k * N) x = x := by
    intro N; induction N with
    | zero => rfl
    | succ N ih => rw [Nat.mul_succ, hiter_add, ih, hcyc]
  have htriv : ∀ t y, (y = 1 ∨ y = 2 ∨ y = 4) →
      (Collatz.iter t y = 1 ∨ Collatz.iter t y = 2 ∨ Collatz.iter t y = 4) := by
    intro t; induction t with
    | zero => intro y hy; exact hy
    | succ t ih => intro y hy; apply ih; rcases hy with rfl | rfl | rfl <;> decide
  have hno1 : ∀ i, Collatz.iter i x ≠ 1 := by
    intro i hi
    have hle : i ≤ k * i := Nat.le_mul_of_pos_left i hk
    have h1 : Collatz.iter (k * i) x = Collatz.iter (k * i - i) (Collatz.iter i x) := by
      rw [← hiter_add]; congr 1; omega
    rw [hiter_mul i, hi] at h1
    exact hne (h1 ▸ htriv (k * i - i) 1 (Or.inl rfl))
  -- Every shortcut iterate `T^[i] x` equals `Collatz.iter t x` for some `t`!
  have hT_is_iter : ∀ n, ∃ t, 1 ≤ t ∧ T n = Collatz.iter t n := by
    intro n
    by_cases hev : n % 2 = 0
    · refine ⟨1, le_rfl, ?_⟩
      unfold T; simp only [hev, ↓reduceIte]
      change n / 2 = Collatz.step n
      unfold Collatz.step; simp [hev]
    · refine ⟨2, by decide, ?_⟩
      unfold T; simp only [hev, ↓reduceIte]
      change (3 * n + 1) / 2 = Collatz.step (Collatz.step n)
      unfold Collatz.step
      have h2 : (3 * n + 1) % 2 = 0 := by omega
      simp [hev, h2]
  have hTiter_is_iter : ∀ r n, ∃ t, r ≤ t ∧ T^[r] n = Collatz.iter t n := by
    intro r; induction r with
    | zero => intro n; exact ⟨0, le_rfl, rfl⟩
    | succ r ih =>
      intro n
      obtain ⟨t₁, ht₁, h1⟩ := hT_is_iter n
      obtain ⟨t₂, ht₂, h2⟩ := ih (T n)
      refine ⟨t₁ + t₂, by omega, ?_⟩
      rw [Function.iterate_succ_apply, h2, h1, ← hiter_add]
  -- `T^[i] x` is bounded by `B := (Finset.range k).sup (fun i => Collatz.iter i x)`, so it repeats!
  set B := (Finset.range k).sup (fun i => Collatz.iter i x)
  have hT_le_B : ∀ r, T^[r] x ≤ B := by
    intro r
    obtain ⟨t, -, ht⟩ := hTiter_is_iter r x
    rw [ht]
    have hmod : Collatz.iter t x = Collatz.iter (t % k) x := by
      conv_lhs => rw [← Nat.div_add_mod t k]
      rw [hiter_add, hiter_mul]
    rw [hmod]
    exact Finset.le_sup (f := fun i => Collatz.iter i x) (Finset.mem_range.mpr (Nat.mod_lt t hk))
  have hrep : ∃ a b, a < b ∧ T^[a] x = T^[b] x := by
    have hcard : (Finset.range (B + 1)).card < (Finset.range (B + 2)).card := by simp
    obtain ⟨a, -, b, -, hne_ab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := fun r => T^[r] x)
      (fun r _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (hT_le_B r))))
    rcases Nat.lt_or_gt_of_ne hne_ab with h | h
    · exact ⟨a, b, h, heq⟩
    · exact ⟨b, a, h, heq.symm⟩
  obtain ⟨a, b, hab, heq⟩ := hrep
  set p := T^[a] x
  set P := b - a
  have hPpos : 0 < P := by omega
  have hper : T^[P] p = p := by
    dsimp only [p, P]
    rw [← Function.iterate_add_apply, show b - a + a = b by omega, heq.symm]
  have hmem_ne1 : ∀ i, 1 ≤ T^[i] p ∧ T^[i] p ≠ 1 := by
    intro i
    have h1 : T^[i] p = T^[i + a] x := by dsimp only [p]; rw [← Function.iterate_add_apply]
    rw [h1]
    refine ⟨T_iter_pos hx _, ?_⟩
    obtain ⟨t, -, ht⟩ := hTiter_is_iter (i + a) x
    rw [ht]; exact hno1 t
  set C : Finset ℕ := (Finset.range P).image (fun i => T^[i] p)
  have hCclosed : ∀ m ∈ C, T m ∈ C := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_range] at hi
    rw [← Function.iterate_succ_apply' T]
    by_cases hlast : i + 1 < P
    · exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr hlast, rfl⟩
    · rw [show i.succ = P by omega, hper]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hPpos, rfl⟩
  have hCpre : ∀ m ∈ C, ∃ n ∈ C, T n = m := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_range] at hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · refine ⟨T^[P - 1] p, Finset.mem_image.mpr ⟨P - 1, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
      rw [← Function.iterate_succ_apply' T, show (P - 1).succ = P by omega, hper]; rfl
    · refine ⟨T^[i - 1] p, Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
      rw [← Function.iterate_succ_apply' T, show (i - 1).succ = i by omega]
  have himg : C.image T = C := by
    ext m; rw [Finset.mem_image]
    exact ⟨fun ⟨n, hn, h⟩ => h ▸ hCclosed n hn, fun hm => hCpre m hm⟩
  have hinj : Set.InjOn T (C : Set ℕ) := Finset.card_image_iff.mp (by rw [himg])
  have hpC : p ∈ C := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hPpos, rfl⟩
  have h0C : (0 : ℕ) ∉ C := fun h => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h; have := (hmem_ne1 i).1; omega
  have h1C : (1 : ℕ) ∉ C := fun h => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h; exact (hmem_ne1 i).2 hi
  refine ⟨C, fun m => if m ∈ C then 1 else 0, ?_, fun n hn => by simp [hn], ⟨p, (hmem_ne1 0).1, by simp [hpC]⟩⟩
  refine ⟨by simp [h0C], by simp [h1C], fun m hm => ?_⟩
  unfold currOp
  by_cases hmC : m ∈ C
  · obtain ⟨n, hnC, hnm⟩ := hCpre m hmC
    rcases (T_preimages_iff hm).mp hnm with rfl | ⟨h3, rfl⟩
    · have hnot : ¬ (m % 3 = 2 ∧ (2 * m - 1) / 3 ∈ C) := by
        rintro ⟨h3, hmem⟩
        have hEq := hinj (Finset.mem_coe.mpr hmem) (Finset.mem_coe.mpr hnC)
          (by rw [(T_preimages_iff hm).mpr (Or.inr ⟨h3, rfl⟩), hnm])
        exact (T_preimages_ne hm) hEq.symm
      by_cases h3 : m % 3 = 2
      · have hno : (2 * m - 1) / 3 ∉ C := fun h => hnot ⟨h3, h⟩
        simp [hmC, hnC, h3, hno]
      · simp [hmC, hnC, h3]
    · have h2m_not : 2 * m ∉ C := by
        intro hmem
        have hEq := hinj (Finset.mem_coe.mpr hnC) (Finset.mem_coe.mpr hmem)
          (by rw [hnm, (T_preimages_iff hm).mpr (Or.inl rfl)])
        exact (T_preimages_ne hm) hEq.symm
      simp [hmC, h2m_not, h3, hnC]
  · have h2m_not : 2 * m ∉ C := fun h => by
      have := hCclosed _ h; rw [(T_preimages_iff hm).mpr (Or.inl rfl)] at this; exact hmC this
    by_cases h3 : m % 3 = 2
    · have hno : (2 * m - 1) / 3 ∉ C := fun h => by
        have := hCclosed _ h; rw [(T_preimages_iff hm).mpr (Or.inr ⟨h3, rfl⟩)] at this; exact hmC this
      simp [hmC, h2m_not, h3, hno]
    · simp [hmC, h2m_not, h3]

/-- **Pillar 2 Main Theorem (Test 31 Positive Threshold `b ≤ 2` Directly on Frozen `Collatz.iter`):**
For EVERY real exponent `b ≤ 2`, the grounded conserved-current operator `J` has trivial
finite-`E_b`-energy kernel **if and only if** there are no nontrivial Collatz cycles on
frozen `Collatz.iter`! -/
theorem test31_critical_weighted_current_iff_no_nontrivial_cycles (b : ℝ) (hb : b ≤ 2) :
    (∀ j : ℕ → ℝ, IsGroundedConserved j → energyENN b j < ⊤ → j = 0) ↔
      NoNontrivialCollatzCycles := by
  constructor
  · -- Forward: any nontrivial cycle yields a finitely supported nonzero current with `E_b < ⊤`.
    intro hker x hx ⟨k, hk, hcyc⟩
    by_contra hne
    obtain ⟨C, j, hj, hsupp, m, -, hjm⟩ := exists_finitely_supported_cycle_current hx hk hcyc hne
    have hfin : energyENN b j < ⊤ := by
      unfold energyENN
      have htsum : ∑' n : ℕ, energyTerm b j n = ∑ n ∈ C, energyTerm b j n := by
        refine tsum_eq_sum fun n hn => ?_
        unfold energyTerm
        split_ifs
        · simp [hsupp n hn]
        · rfl
      rw [htsum]
      exact ENNReal.sum_lt_top.mpr fun n _ => by
        unfold energyTerm; split_ifs
        · exact ENNReal.ofReal_lt_top
        · exact ENNReal.zero_lt_top
    have hj0 := hker j hj hfin
    exact hjm (by rw [hj0]; rfl)
  · -- Backward: any nonzero grounded current has a nonperiodic vertex `v` with `j v ≠ 0`,
    -- so `E_N ≥ c_v * N * log N` on disjoint shells `N = 2^r` makes `E_b(j) = ⊤` for all `b ≤ 2`!
    intro hno j hj hfin
    by_contra hj_ne
    have hex : ∃ v : ℕ, j v ≠ 0 := by
      by_contra hall; push Not at hall; exact hj_ne (funext hall)
    obtain ⟨v, hjv⟩ := hex
    have hj2 : j 2 = 0 := by
      have h1 := hj.2.2 1 le_rfl; unfold currOp at h1; norm_num at h1; linarith [hj.2.1]
    have hj4 : j 4 = 0 := by
      have h2 := hj.2.2 2 (by decide); unfold currOp at h2; norm_num at h2; linarith [hj.2.1, hj2]
    have hv_pos : 1 ≤ v := Nat.pos_of_ne_zero fun hv0 => hjv (hv0 ▸ hj.1)
    have hv_not_triv : ¬ (v = 1 ∨ v = 2 ∨ v = 4) := by
      rintro (rfl | rfl | rfl)
      · exact hjv hj.2.1
      · exact hjv hj2
      · exact hjv hj4
    have hv_nonper : IsNonperiodicShortcut v := by
      refine ⟨hv_pos, fun k hk hper => ?_⟩
      -- Convert `T^[k] v = v` (`k > 0`) to `Collatz.iter t v = v` (`t > 0`)!
      have hT_is_iter : ∀ n, ∃ t, 1 ≤ t ∧ T n = Collatz.iter t n := by
        intro n
        by_cases hev : n % 2 = 0
        · refine ⟨1, le_rfl, ?_⟩
          unfold T; simp only [hev, ↓reduceIte]
          change n / 2 = Collatz.step n
          unfold Collatz.step; simp [hev]
        · refine ⟨2, by decide, ?_⟩
          unfold T; simp only [hev, ↓reduceIte]
          change (3 * n + 1) / 2 = Collatz.step (Collatz.step n)
          unfold Collatz.step
          have h2 : (3 * n + 1) % 2 = 0 := by omega
          simp [hev, h2]
      have hiter_add : ∀ a b m, Collatz.iter (a + b) m = Collatz.iter b (Collatz.iter a m) := by
        intro a b m; induction a generalizing m with
        | zero => simp [Collatz.iter]
        | succ a ih => rw [Nat.succ_add]; exact ih (Collatz.step m)
      have hTiter : ∀ r n, ∃ t, r ≤ t ∧ T^[r] n = Collatz.iter t n := by
        intro r; induction r with
        | zero => intro n; exact ⟨0, le_rfl, rfl⟩
        | succ r ih =>
          intro n
          obtain ⟨t₁, ht₁, h1⟩ := hT_is_iter n
          obtain ⟨t₂, ht₂, h2⟩ := ih (T n)
          exact ⟨t₁ + t₂, by omega, by rw [Function.iterate_succ_apply, h2, h1, ← hiter_add]⟩
      obtain ⟨t, ht, hvt⟩ := hTiter k v
      exact hv_not_triv (hno v hv_pos ⟨t, by omega, by rw [← hvt, hper]⟩)
    -- Apply `critical_off_cycle_shell_energy_lower` to obtain `E_N ≥ c_v * N * log N` for `N ≥ N₀`!
    obtain ⟨c_v, hcv_pos, N₀, hshell⟩ := critical_off_cycle_shell_energy_lower hj hv_nonper hjv
    -- Sum over disjoint shells `I_r := Finset.Ico (2^(2^r)) (2^(2 * 2^r))` for `r ≥ R₀ := max 4 (N₀ + 4)`!
    set R₀ := max 4 (N₀ + 4)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlog2_hi : Real.log 2 < (7 / 10 : ℝ) := by have := Real.log_two_lt_d9; linarith
    have hshell_enn : ∀ r ≥ R₀,
        ENNReal.ofReal ((c_v * Real.log 2 / 8) * (1 / (r : ℝ))) ≤
          ∑ n ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 * 2 ^ r)), energyTerm b j n := by
      intro r hr
      have hr4 : 4 ≤ r := le_trans (le_max_left _ _) hr
      have hNr_ge : N₀ ≤ 2 ^ r := by
        have h1 : N₀ + 4 ≤ r := le_trans (le_max_right _ _) hr
        have h2 : r < 2 ^ r := Nat.lt_two_pow_self
        omega
      have hEn := hshell (2 ^ r) hNr_ge
      have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      -- On `I_r`, `16 ≤ n`, `1 ≤ Real.log (Real.log n) ≤ 2 * r`, `Real.log n ≤ 2^(r+1)`!
      have hterm_ge : ∀ n ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 * 2 ^ r)),
          ENNReal.ofReal (((n : ℝ) * |j n| ^ 2) / (8 * (2 : ℝ) ^ r * (r : ℝ) ^ 2)) ≤ energyTerm b j n := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        have hn16 : 16 ≤ n := by
          have h4 : 4 ≤ 2 ^ r := by
            calc 4 ≤ r := hr4
              _ ≤ 2 ^ r := Nat.lt_two_pow_self.le
          have : 16 = 2 ^ 4 := by decide
          rw [this]; exact (Nat.pow_le_pow_right (by decide) h4).trans hn.1
        unfold energyTerm; simp only [hn16, ↓reduceIte]
        apply ENNReal.ofReal_le_ofReal
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hlog_ge_e : Real.exp 1 < Real.log (n : ℝ) := by
          have h1 : (2 : ℝ) ^ (16 : ℕ) ≤ (n : ℝ) := by
            have h16 : 16 ≤ 2 ^ r := by
              have : 2 ^ 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr4
              exact this
            exact_mod_cast (Nat.pow_le_pow_right (by decide) h16).trans hn.1
          have h2 := Real.log_le_log (by positivity) h1
          rw [Real.log_pow] at h2; push_cast at h2
          have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          linarith
        have hlog_pos : 0 < Real.log (n : ℝ) := lt_trans (Real.exp_pos 1) hlog_ge_e
        have hloglog_gt1 : 1 < Real.log (Real.log (n : ℝ)) := by
          have := Real.log_lt_log (Real.exp_pos 1) hlog_ge_e
          rwa [Real.log_exp] at this
        have hlog_le : Real.log (n : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
          have h1 : (n : ℝ) ≤ (2 : ℝ) ^ (2 * 2 ^ r) := by exact_mod_cast hn.2.le
          have h2 := Real.log_le_log hn_pos h1
          rw [Real.log_pow] at h2; push_cast at h2
          rw [pow_succ']
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ r by positivity]
        have hloglog_le : Real.log (Real.log (n : ℝ)) ≤ 2 * (r : ℝ) := by
          have h1 := Real.log_le_log hlog_pos hlog_le
          rw [Real.log_pow] at h1; push_cast at h1
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
          nlinarith
        have hpow_le : (Real.log (Real.log (n : ℝ))) ^ b ≤ 4 * (r : ℝ) ^ 2 := by
          calc (Real.log (Real.log (n : ℝ))) ^ b
              ≤ (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hloglog_gt1.le hb
            _ = (Real.log (Real.log (n : ℝ))) ^ (2 : ℕ) := Real.rpow_natCast _ 2
            _ ≤ (2 * (r : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) hloglog_le 2
            _ = 4 * (r : ℝ) ^ 2 := by ring
        have hden_le : Real.log (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ b ≤ 8 * (2 : ℝ) ^ r * (r : ℝ) ^ 2 := by
          have h1 : Real.log (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ b ≤
              (2 : ℝ) ^ (r + 1) * (4 * (r : ℝ) ^ 2) :=
            mul_le_mul hlog_le hpow_le (Real.rpow_nonneg (by linarith) b) (by positivity)
          rw [pow_succ'] at h1; linarith
        have hden_pos : 0 < Real.log (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ b :=
          mul_pos hlog_pos (Real.rpow_pos_of_pos (by linarith) b)
        exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      have hsum_real : (c_v * Real.log 2 / 8) * (1 / (r : ℝ)) ≤
          ∑ n ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 * 2 ^ r)),
            ((n : ℝ) * |j n| ^ 2) / (8 * (2 : ℝ) ^ r * (r : ℝ) ^ 2) := by
        rw [← Finset.sum_div]
        change _ ≤ shellEnergy j (2 ^ r) / (8 * (2 : ℝ) ^ r * (r : ℝ) ^ 2)
        have hEn' : c_v * (2 : ℝ) ^ r * ((r : ℝ) * Real.log 2) ≤ shellEnergy j (2 ^ r) := by
          have hcast : ((2 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ r := by push_cast; rfl
          rw [hcast, Real.log_pow] at hEn; exact hEn
        have h1 := div_le_div_of_nonneg_right hEn' (show (0 : ℝ) ≤ 8 * (2 : ℝ) ^ r * (r : ℝ) ^ 2 by positivity)
        have h2r_ne : (2 : ℝ) ^ r ≠ 0 := by positivity
        have heq : c_v * (2 : ℝ) ^ r * ((r : ℝ) * Real.log 2) / (8 * (2 : ℝ) ^ r * (r : ℝ) ^ 2) =
            (c_v * Real.log 2 / 8) * (1 / (r : ℝ)) := by field_simp [h2r_ne, hrpos.ne']
        linarith
      calc ENNReal.ofReal ((c_v * Real.log 2 / 8) * (1 / (r : ℝ)))
          ≤ ENNReal.ofReal (∑ n ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 * 2 ^ r)),
              ((n : ℝ) * |j n| ^ 2) / (8 * (2 : ℝ) ^ r * (r : ℝ) ^ 2)) := ENNReal.ofReal_le_ofReal hsum_real
        _ = ∑ n ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 * 2 ^ r)),
              ENNReal.ofReal (((n : ℝ) * |j n| ^ 2) / (8 * (2 : ℝ) ^ r * (r : ℝ) ^ 2)) :=
            ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity
        _ ≤ ∑ n ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 * 2 ^ r)), energyTerm b j n :=
            Finset.sum_le_sum hterm_ge
    -- Sum over `M` disjoint shells `r = R₀, ..., R₀ + M - 1` → lower bound diverges to `∞`!
    have hblock_le : ∀ M : ℕ,
        ENNReal.ofReal ((c_v * Real.log 2 / 8) * ∑ i ∈ Finset.range M, (1 / ((R₀ + i : ℕ) : ℝ))) ≤
          energyENN b j := by
      intro M
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range M) : Set ℕ)
          (fun i => Finset.Ico ((2 : ℕ) ^ (2 ^ (R₀ + i))) ((2 : ℕ) ^ (2 * 2 ^ (R₀ + i)))) := by
        intro i₁ _ i₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro n h1 h2
        rw [Finset.mem_Ico] at h1 h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : 2 * 2 ^ (R₀ + i₁) ≤ 2 ^ (R₀ + i₂) := by
            rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
          have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
          omega
        · have hle : 2 * 2 ^ (R₀ + i₂) ≤ 2 ^ (R₀ + i₁) := by
            rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
          have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
          omega
      have hbiUnion_le : ∑ i ∈ Finset.range M,
          ∑ n ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ (R₀ + i))) ((2 : ℕ) ^ (2 * 2 ^ (R₀ + i))), energyTerm b j n ≤
          energyENN b j := by
        rw [← Finset.sum_biUnion hdisj]
        exact sum_le_tsum _
      calc ENNReal.ofReal ((c_v * Real.log 2 / 8) * ∑ i ∈ Finset.range M, (1 / ((R₀ + i : ℕ) : ℝ)))
          = ENNReal.ofReal (∑ i ∈ Finset.range M, (c_v * Real.log 2 / 8) * (1 / ((R₀ + i : ℕ) : ℝ))) := by
            rw [Finset.mul_sum]
        _ = ∑ i ∈ Finset.range M, ENNReal.ofReal ((c_v * Real.log 2 / 8) * (1 / ((R₀ + i : ℕ) : ℝ))) :=
            ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity
        _ ≤ ∑ i ∈ Finset.range M,
              ∑ n ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ (R₀ + i))) ((2 : ℕ) ^ (2 * 2 ^ (R₀ + i))), energyTerm b j n :=
            Finset.sum_le_sum fun i _ => hshell_enn (R₀ + i) (by omega)
        _ ≤ energyENN b j := hbiUnion_le
    -- Since `energyENN b j < ⊤`, the shifted harmonic partial sums would be bounded — contradicting `Real.not_summable_natCast_inv`!
    have hnot_sum : ¬ Summable (fun i : ℕ => (1 / ((R₀ + i : ℕ) : ℝ))) := by
      intro hs
      have hs1 : Summable (fun n : ℕ => ((n : ℝ)⁻¹)) := by
        rw [← summable_nat_add_iff R₀]
        refine hs.congr fun i => ?_
        rw [one_div, add_comm]
      exact Real.not_summable_natCast_inv hs1
    have hbdd : ∀ M : ℕ, ∑ i ∈ Finset.range M, (1 / ((R₀ + i : ℕ) : ℝ)) ≤
        (energyENN b j).toReal / (c_v * Real.log 2 / 8) := by
      intro M
      have h1 := hblock_le M
      have h2 := ENNReal.toReal_mono hfin.ne h1
      rw [ENNReal.toReal_ofReal (by positivity)] at h2
      rwa [le_div_iff₀ (by positivity), mul_comm]
    exact hnot_sum (summable_of_sum_range_le (fun _ => by positivity) hbdd)

end Pillar2Test31Positive

/-!
## PILLAR 3 — Test 31 Barrier (`b > 2` Infinite-Dimensional Exact Spurious Conserved Currents Inside `Basin(1)`)
-/

section Pillar3Test31Barrier

open Collatz.Theory
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes hiding oddCount
open Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler
open Collatz.Wave31.DivergentSummabilityAndAffineDefects

/-! ### Section 3.1: Infinite Family of Twin Basin-of-`1` Vertices `v_r = 2^(6r + 3)` -/

/-- `r`-th twin target power of two: `v_r = 2^(6r + 3)`. -/
def twinV (r : ℕ) : ℕ := 2 ^ (6 * r + 3)

/-- Lower twin odd vertex `u_r = (2 v_r - 1) / 3 = (2^(6r + 4) - 1) / 3`, with `T u_r = v_r`. -/
def twinU (r : ℕ) : ℕ := (2 * twinV r - 1) / 3

/-- Upper twin odd vertex `w_r = (32 v_r - 1) / 3 = (2^(6r + 8) - 1) / 3`, with `T w_r = 16 v_r`. -/
def twinW (r : ℕ) : ℕ := (32 * twinV r - 1) / 3

/-- Four-vertex dyadic bridge connecting `16 v_r → 8 v_r → 4 v_r → 2 v_r` down to `v_r`. -/
def twinBridge (r : ℕ) : Finset ℕ :=
  {2 * twinV r, 4 * twinV r, 8 * twinV r, 16 * twinV r}

/-- Membership in the classical Collatz basin of `1` on frozen `Collatz.iter`. -/
def InBasinOfOne (n : ℕ) : Prop :=
  ∃ t : ℕ, Collatz.iter t n = 1

private lemma two_pow_six_mul_add_three_mod_nine (r : ℕ) : twinV r % 9 = 8 := by
  unfold twinV
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show 6 * (r + 1) + 3 = (6 * r + 3) + 6 by omega, pow_add]
    have h64 : (2 ^ 6 : ℕ) % 9 = 1 := by decide
    rw [Nat.mul_mod, ih, h64]

private lemma iter_add_45b (a b m : ℕ) :
    Collatz.iter (a + b) m = Collatz.iter b (Collatz.iter a m) := by
  induction a generalizing m with
  | zero => simp [Collatz.iter]
  | succ a ih => rw [Nat.succ_add]; exact ih (Collatz.step m)

private lemma iter_two_pow_eq_one (d : ℕ) : Collatz.iter d (2 ^ d) = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change Collatz.iter d (Collatz.step (2 ^ (d + 1))) = 1
    have hstep : Collatz.step (2 ^ (d + 1)) = 2 ^ d := by
      unfold Collatz.step
      have hev : 2 ^ (d + 1) % 2 = 0 := by rw [pow_succ]; omega
      simp only [hev, ↓reduceIte]
      rw [pow_succ]; omega
    rw [hstep, ih]

private lemma T_is_iter_45b (n : ℕ) : ∃ t, 1 ≤ t ∧ T n = Collatz.iter t n := by
  by_cases hev : n % 2 = 0
  · refine ⟨1, le_rfl, ?_⟩
    unfold T; simp only [hev, ↓reduceIte]
    change n / 2 = Collatz.step n
    unfold Collatz.step; simp [hev]
  · refine ⟨2, by decide, ?_⟩
    unfold T; simp only [hev, ↓reduceIte]
    change (3 * n + 1) / 2 = Collatz.step (Collatz.step n)
    unfold Collatz.step
    have h2 : (3 * n + 1) % 2 = 0 := by omega
    simp [hev, h2]

private lemma T_iter_is_iter_45b (k n : ℕ) : ∃ t, k ≤ t ∧ T^[k] n = Collatz.iter t n := by
  induction k generalizing n with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ k ih =>
    obtain ⟨t₁, ht₁, h1⟩ := T_is_iter_45b n
    obtain ⟨t₂, ht₂, h2⟩ := ih (T n)
    exact ⟨t₁ + t₂, by omega, by rw [Function.iterate_succ_apply, h2, h1, ← iter_add_45b]⟩

private lemma T_two_pow_is_two_pow (k e : ℕ) : ∃ e', T^[k] (2 ^ e) = 2 ^ e' := by
  induction k generalizing e with
  | zero => exact ⟨e, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases e with
    | zero =>
      have hT1 : T (2 ^ 0) = 2 ^ 1 := by decide
      rw [hT1]; exact ih 1
    | succ e =>
      have hTe : T (2 ^ (e + 1)) = 2 ^ e := by
        unfold T
        have hev : 2 ^ (e + 1) % 2 = 0 := by rw [pow_succ]; omega
        simp only [hev, ↓reduceIte]
        rw [pow_succ]; omega
      rw [hTe]; exact ih e

private lemma not_two_pow_of_odd_ge_three {n : ℕ} (hodd : n % 2 = 1) (hge : 3 ≤ n) :
    ∀ e : ℕ, n ≠ 2 ^ e := by
  intro e he
  cases e with
  | zero => omega
  | succ e => rw [pow_succ] at he; omega

/-- **Twin Basin-of-`1` Certification:**
For every `r : ℕ`, `u_r = twinU r` and `w_r = twinW r` are odd integers `≥ 5` coprime to `3`,
mapping under `T` to `v_r` and `16 v_r`, reaching `1` in `6r + 5` and `6r + 9` frozen `Collatz.iter`
steps respectively, are nonperiodic under `T`, and their entire inverse cones and bridge lie in `Basin(1)`. -/
theorem twin_basin_of_one_properties (r : ℕ) :
    Odd (twinU r) ∧ Odd (twinW r) ∧
    ¬ 3 ∣ twinU r ∧ ¬ 3 ∣ twinW r ∧
    T (twinU r) = twinV r ∧ T (twinW r) = 16 * twinV r ∧
    Collatz.iter (6 * r + 5) (twinU r) = 1 ∧
    Collatz.iter (6 * r + 9) (twinW r) = 1 ∧
    IsNonperiodicShortcut (twinU r) ∧ IsNonperiodicShortcut (twinW r) ∧
    (∀ n, (InConeT (twinU r) n ∨ InConeT (twinW r) n ∨ n ∈ twinBridge r) → InBasinOfOne n) := by
  have hv9 : twinV r % 9 = 8 := two_pow_six_mul_add_three_mod_nine r
  have hv_ge : 8 ≤ twinV r := by
    unfold twinV
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (6 * r + 3) := Nat.pow_le_pow_right (by decide) (by omega)
  have hu_mul : 3 * twinU r + 1 = 2 * twinV r := by unfold twinU; omega
  have hw_mul : 3 * twinW r + 1 = 32 * twinV r := by unfold twinW; omega
  have hu_odd : twinU r % 2 = 1 := by omega
  have hw_odd : twinW r % 2 = 1 := by omega
  have hu_mod3 : twinU r % 3 = 2 := by omega
  have hw_mod3 : twinW r % 3 = 1 := by omega
  have hu_ge5 : 5 ≤ twinU r := by omega
  have hw_ge85 : 85 ≤ twinW r := by omega
  have hTu : T (twinU r) = twinV r := by
    unfold T; have : ¬ twinU r % 2 = 0 := by omega
    simp only [this, ↓reduceIte]; omega
  have hTw : T (twinW r) = 16 * twinV r := by
    unfold T; have : ¬ twinW r % 2 = 0 := by omega
    simp only [this, ↓reduceIte]; omega
  have hiter_u : Collatz.iter (6 * r + 5) (twinU r) = 1 := by
    rw [show 6 * r + 5 = 1 + (6 * r + 4) by omega, iter_add_45b]
    have hstep : Collatz.iter 1 (twinU r) = 2 ^ (6 * r + 4) := by
      change Collatz.step (twinU r) = 2 ^ (6 * r + 4)
      unfold Collatz.step; have : ¬ twinU r % 2 = 0 := by omega
      simp only [this, ↓reduceIte]
      rw [hu_mul]; unfold twinV; rw [show 6 * r + 4 = (6 * r + 3) + 1 by omega, pow_succ]; ring
    rw [hstep, iter_two_pow_eq_one]
  have hiter_w : Collatz.iter (6 * r + 9) (twinW r) = 1 := by
    rw [show 6 * r + 9 = 1 + (6 * r + 8) by omega, iter_add_45b]
    have hstep : Collatz.iter 1 (twinW r) = 2 ^ (6 * r + 8) := by
      change Collatz.step (twinW r) = 2 ^ (6 * r + 8)
      unfold Collatz.step; have : ¬ twinW r % 2 = 0 := by omega
      simp only [this, ↓reduceIte]
      rw [hw_mul]; unfold twinV; rw [show 6 * r + 8 = (6 * r + 3) + 5 by omega, pow_add]; ring
    rw [hstep, iter_two_pow_eq_one]
  have hnonper_u : IsNonperiodicShortcut (twinU r) := by
    refine ⟨by omega, fun k hk hper => ?_⟩
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Function.iterate_succ_apply, hTu] at hper
    obtain ⟨e', he'⟩ := T_two_pow_is_two_pow k' (6 * r + 3)
    exact not_two_pow_of_odd_ge_three hu_odd (by omega) e' (hper.symm.trans he')
  have hnonper_w : IsNonperiodicShortcut (twinW r) := by
    refine ⟨by omega, fun k hk hper => ?_⟩
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Function.iterate_succ_apply, hTw] at hper
    have h16 : 16 * twinV r = 2 ^ (6 * r + 7) := by
      unfold twinV; rw [show 6 * r + 7 = (6 * r + 3) + 4 by omega, pow_add]; ring
    rw [h16] at hper
    obtain ⟨e', he'⟩ := T_two_pow_is_two_pow k' (6 * r + 7)
    exact not_two_pow_of_odd_ge_three hw_odd (by omega) e' (hper.symm.trans he')
  refine ⟨Nat.odd_iff.mpr hu_odd, Nat.odd_iff.mpr hw_odd, by omega, by omega,
    hTu, hTw, hiter_u, hiter_w, hnonper_u, hnonper_w, ?_⟩
  intro n hn
  rcases hn with ⟨k, hk⟩ | ⟨k, hk⟩ | hbr
  · obtain ⟨t, -, ht⟩ := T_iter_is_iter_45b k n
    exact ⟨t + (6 * r + 5), by rw [iter_add_45b, ← ht, hk, hiter_u]⟩
  · obtain ⟨t, -, ht⟩ := T_iter_is_iter_45b k n
    exact ⟨t + (6 * r + 9), by rw [iter_add_45b, ← ht, hk, hiter_w]⟩
  · unfold twinBridge at hbr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbr
    rcases hbr with rfl | rfl | rfl | rfl
    · refine ⟨6 * r + 4, ?_⟩
      have : 2 * twinV r = 2 ^ (6 * r + 4) := by
        unfold twinV; rw [show 6 * r + 4 = (6 * r + 3) + 1 by omega, pow_succ]; ring
      rw [this, iter_two_pow_eq_one]
    · refine ⟨6 * r + 5, ?_⟩
      have : 4 * twinV r = 2 ^ (6 * r + 5) := by
        unfold twinV; rw [show 6 * r + 5 = (6 * r + 3) + 2 by omega, pow_add]; ring
      rw [this, iter_two_pow_eq_one]
    · refine ⟨6 * r + 6, ?_⟩
      have : 8 * twinV r = 2 ^ (6 * r + 6) := by
        unfold twinV; rw [show 6 * r + 6 = (6 * r + 3) + 3 by omega, pow_add]; ring
      rw [this, iter_two_pow_eq_one]
    · refine ⟨6 * r + 7, ?_⟩
      have : 16 * twinV r = 2 ^ (6 * r + 7) := by
        unfold twinV; rw [show 6 * r + 7 = (6 * r + 3) + 4 by omega, pow_add]; ring
      rw [this, iter_two_pow_eq_one]

/-- Pairwise disjointness of all twin inverse cones `InConeT (twinU r)`, `InConeT (twinW s)`,
and dyadic bridges `twinBridge t`. -/
theorem twin_cones_pairwise_disjoint :
    (∀ r s n, InConeT (twinU r) n → InConeT (twinW s) n → False) ∧
    (∀ r s n, r ≠ s → InConeT (twinU r) n → InConeT (twinU s) n → False) ∧
    (∀ r s n, r ≠ s → InConeT (twinW r) n → InConeT (twinW s) n → False) ∧
    (∀ r s n, n ∈ twinBridge s → ¬ InConeT (twinU r) n ∧ ¬ InConeT (twinW r) n) ∧
    (∀ r s, r ≠ s → Disjoint (twinBridge r) (twinBridge s)) := by
  -- General helper: if `u₁ ≠ u₂` are both odd `≥ 3` and `T u₁`, `T u₂` are powers of `2`,
  -- then `InConeT u₁` and `InConeT u₂` are disjoint!
  have hdisj_cones : ∀ {u₁ u₂ : ℕ}, u₁ ≠ u₂ →
      u₁ % 2 = 1 → 3 ≤ u₁ → (∃ e₁, T u₁ = 2 ^ e₁) →
      u₂ % 2 = 1 → 3 ≤ u₂ → (∃ e₂, T u₂ = 2 ^ e₂) →
      ∀ n, InConeT u₁ n → InConeT u₂ n → False := by
    intro u₁ u₂ hne ho₁ hg₁ ⟨e₁, hT₁⟩ ho₂ hg₂ ⟨e₂, hT₂⟩ n ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · obtain ⟨d, hd⟩ : ∃ d, k₂ = k₁ + (d + 1) := ⟨k₂ - k₁ - 1, by omega⟩
      rw [hd, add_comm k₁ (d + 1), Function.iterate_add_apply, hk₁, Function.iterate_succ_apply, hT₁] at hk₂
      obtain ⟨e', he'⟩ := T_two_pow_is_two_pow d e₁
      exact not_two_pow_of_odd_ge_three ho₂ hg₂ e' (hk₂.symm.trans he')
    · exact hne (hk₁.symm.trans hk₂)
    · obtain ⟨d, hd⟩ : ∃ d, k₁ = k₂ + (d + 1) := ⟨k₁ - k₂ - 1, by omega⟩
      rw [hd, add_comm k₂ (d + 1), Function.iterate_add_apply, hk₂, Function.iterate_succ_apply, hT₂] at hk₁
      obtain ⟨e', he'⟩ := T_two_pow_is_two_pow d e₂
      exact not_two_pow_of_odd_ge_three ho₁ hg₁ e' (hk₁.symm.trans he')
  have hu_info : ∀ r, twinU r % 2 = 1 ∧ 3 ≤ twinU r ∧ ∃ e, T (twinU r) = 2 ^ e := by
    intro r
    have h := twin_basin_of_one_properties r
    have hv : 8 ≤ twinV r := by
      unfold twinV; calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ (6 * r + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 3 * twinU r + 1 = 2 * twinV r := by
      have := two_pow_six_mul_add_three_mod_nine r; unfold twinU; omega
    exact ⟨Nat.odd_iff.mp h.1, by omega, 6 * r + 3, h.2.2.2.2.1⟩
  have hw_info : ∀ r, twinW r % 2 = 1 ∧ 3 ≤ twinW r ∧ ∃ e, T (twinW r) = 2 ^ e := by
    intro r
    have h := twin_basin_of_one_properties r
    have hv : 8 ≤ twinV r := by
      unfold twinV; calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ (6 * r + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 3 * twinW r + 1 = 32 * twinV r := by
      have := two_pow_six_mul_add_three_mod_nine r; unfold twinW; omega
    refine ⟨Nat.odd_iff.mp h.2.1, by omega, 6 * r + 7, ?_⟩
    rw [h.2.2.2.2.2.1]; unfold twinV; rw [show 6 * r + 7 = (6 * r + 3) + 4 by omega, pow_add]; ring
  have hne_uw : ∀ r s, twinU r ≠ twinW s := by
    intro r s heq
    have h1 := two_pow_six_mul_add_three_mod_nine r
    have h2 := two_pow_six_mul_add_three_mod_nine s
    have hu : 3 * twinU r + 1 = 2 ^ (6 * r + 4) := by
      have : 3 * twinU r + 1 = 2 * twinV r := by unfold twinU; omega
      rw [this]; unfold twinV; rw [show 6 * r + 4 = (6 * r + 3) + 1 by omega, pow_succ]; ring
    have hw : 3 * twinW s + 1 = 2 ^ (6 * s + 8) := by
      have : 3 * twinW s + 1 = 32 * twinV s := by unfold twinW; omega
      rw [this]; unfold twinV; rw [show 6 * s + 8 = (6 * s + 3) + 5 by omega, pow_add]; ring
    have hpow : 2 ^ (6 * r + 4) = 2 ^ (6 * s + 8) := by rw [← hu, ← hw, heq]
    have hexp : 6 * r + 4 = 6 * s + 8 := Nat.pow_right_injective (by decide : 1 < 2) hpow
    omega
  have hne_uu : ∀ {r s}, r ≠ s → twinU r ≠ twinU s := by
    intro r s hne heq
    have h1 := two_pow_six_mul_add_three_mod_nine r
    have h2 := two_pow_six_mul_add_three_mod_nine s
    have hpow : 2 ^ (6 * r + 4) = 2 ^ (6 * s + 4) := by
      have hu1 : 3 * twinU r + 1 = 2 * twinV r := by unfold twinU; omega
      have hu2 : 3 * twinU s + 1 = 2 * twinV s := by unfold twinU; omega
      have : 2 * twinV r = 2 * twinV s := by rw [← hu1, ← hu2, heq]
      unfold twinV at this
      calc 2 ^ (6 * r + 4) = 2 * 2 ^ (6 * r + 3) := by rw [show 6 * r + 4 = (6 * r + 3) + 1 by omega, pow_succ]; ring
        _ = 2 * 2 ^ (6 * s + 3) := this
        _ = 2 ^ (6 * s + 4) := by rw [show 6 * s + 4 = (6 * s + 3) + 1 by omega, pow_succ]; ring
    have hexp := Nat.pow_right_injective (by decide : 1 < 2) hpow
    omega
  have hne_ww : ∀ {r s}, r ≠ s → twinW r ≠ twinW s := by
    intro r s hne heq
    have h1 := two_pow_six_mul_add_three_mod_nine r
    have h2 := two_pow_six_mul_add_three_mod_nine s
    have hpow : 2 ^ (6 * r + 8) = 2 ^ (6 * s + 8) := by
      have hw1 : 3 * twinW r + 1 = 32 * twinV r := by unfold twinW; omega
      have hw2 : 3 * twinW s + 1 = 32 * twinV s := by unfold twinW; omega
      have : 32 * twinV r = 32 * twinV s := by rw [← hw1, ← hw2, heq]
      unfold twinV at this
      calc 2 ^ (6 * r + 8) = 32 * 2 ^ (6 * r + 3) := by rw [show 6 * r + 8 = (6 * r + 3) + 5 by omega, pow_add]; ring
        _ = 32 * 2 ^ (6 * s + 3) := this
        _ = 2 ^ (6 * s + 8) := by rw [show 6 * s + 8 = (6 * s + 3) + 5 by omega, pow_add]; ring
    have hexp := Nat.pow_right_injective (by decide : 1 < 2) hpow
    omega
  have hbr_pow : ∀ s n, n ∈ twinBridge s → ∃ e, 6 * s + 4 ≤ e ∧ e ≤ 6 * s + 7 ∧ n = 2 ^ e := by
    intro s n hn
    unfold twinBridge at hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact ⟨6 * s + 4, by omega, by omega, by unfold twinV; rw [show 6 * s + 4 = (6 * s + 3) + 1 by omega, pow_succ]; ring⟩
    · exact ⟨6 * s + 5, by omega, by omega, by unfold twinV; rw [show 6 * s + 5 = (6 * s + 3) + 2 by omega, pow_add]; ring⟩
    · exact ⟨6 * s + 6, by omega, by omega, by unfold twinV; rw [show 6 * s + 6 = (6 * s + 3) + 3 by omega, pow_add]; ring⟩
    · exact ⟨6 * s + 7, by omega, by omega, by unfold twinV; rw [show 6 * s + 7 = (6 * s + 3) + 4 by omega, pow_add]; ring⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r s n h1 h2
    obtain ⟨a1, a2, a3⟩ := hu_info r
    obtain ⟨b1, b2, b3⟩ := hw_info s
    exact hdisj_cones (hne_uw r s) a1 a2 a3 b1 b2 b3 n h1 h2
  · intro r s n hne h1 h2
    obtain ⟨a1, a2, a3⟩ := hu_info r
    obtain ⟨b1, b2, b3⟩ := hu_info s
    exact hdisj_cones (hne_uu hne) a1 a2 a3 b1 b2 b3 n h1 h2
  · intro r s n hne h1 h2
    obtain ⟨a1, a2, a3⟩ := hw_info r
    obtain ⟨b1, b2, b3⟩ := hw_info s
    exact hdisj_cones (hne_ww hne) a1 a2 a3 b1 b2 b3 n h1 h2
  · intro r s n hbr
    obtain ⟨e, -, -, rfl⟩ := hbr_pow s n hbr
    obtain ⟨a1, a2, -⟩ := hu_info r
    obtain ⟨b1, b2, -⟩ := hw_info r
    refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩
    · obtain ⟨e', he'⟩ := T_two_pow_is_two_pow k e
      exact not_two_pow_of_odd_ge_three a1 a2 e' (hk.symm.trans he')
    · obtain ⟨e', he'⟩ := T_two_pow_is_two_pow k e
      exact not_two_pow_of_odd_ge_three b1 b2 e' (hk.symm.trans he')
  · intro r s hne
    rw [Finset.disjoint_left]
    intro n h1 h2
    obtain ⟨e₁, h1l, h1u, rfl⟩ := hbr_pow r n h1
    obtain ⟨e₂, h2l, h2u, heq⟩ := hbr_pow s (2 ^ e₁) h2
    have := Nat.pow_right_injective (by decide : 1 < 2) heq
    omega

/-! ### Section 3.2: Sustainable-Capacity Inverse-Flow Theorem -/

/-- Shortcut pushforward operator `(T_* f)(m) = f(2m) + 1_{m ≡ 2 mod 3} f((2m - 1)/3)`. -/
def pushT (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  f (2 * m) + if m % 3 = 2 then f ((2 * m - 1) / 3) else 0

/-- `k`-fold iterate of `pushT`. -/
def pushTIter : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, f => f
  | k + 1, f => pushT (pushTIter k f)

/-- Monotone sustainable-capacity recursion:
`C_0 = W`, `C_{r + 1}(y) = min(W(y), (T_* C_r)(y))`. -/
noncomputable def capIter (W : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, y => W y
  | r + 1, y => min (W y) (pushT (capIter W r) y)

/-- Sustainable capacity limit `C(y) = inf_r C_r(y)`. -/
noncomputable def capLim (W : ℕ → ℝ) (y : ℕ) : ℝ :=
  ⨅ r : ℕ, capIter W r y

/-- Positive conservation defect `d_+(W)(m) = max(W(m) - (T_* W)(m), 0)`. -/
noncomputable def defPlus (W : ℕ → ℝ) (m : ℕ) : ℝ :=
  max (W m - pushT W m) 0

private lemma pushT_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (m : ℕ) : 0 ≤ pushT f m := by
  unfold pushT
  split_ifs <;> linarith [hf (2 * m), hf ((2 * m - 1) / 3)]

private lemma pushT_mono {f g : ℕ → ℝ} (hfg : ∀ n, f n ≤ g n) (m : ℕ) : pushT f m ≤ pushT g m := by
  unfold pushT
  split_ifs <;> linarith [hfg (2 * m), hfg ((2 * m - 1) / 3)]

private lemma pushT_add (f g : ℕ → ℝ) (m : ℕ) :
    pushT (fun n => f n + g n) m = pushT f m + pushT g m := by
  unfold pushT; split_ifs <;> ring

private lemma pushT_sub (f g : ℕ → ℝ) (m : ℕ) :
    pushT (fun n => f n - g n) m = pushT f m - pushT g m := by
  unfold pushT; split_ifs <;> ring

private lemma capIter_nonneg {W : ℕ → ℝ} (hW : ∀ n, 0 ≤ W n) (r y : ℕ) :
    0 ≤ capIter W r y := by
  induction r generalizing y with
  | zero => exact hW y
  | succ r ih => exact le_min (hW y) (pushT_nonneg ih y)

private lemma capIter_le_W {W : ℕ → ℝ} (r y : ℕ) : capIter W r y ≤ W y := by
  cases r with
  | zero => exact le_rfl
  | succ r => exact min_le_left _ _

private lemma capIter_antitone {W : ℕ → ℝ} (y : ℕ) : Antitone (fun r => capIter W r y) := by
  refine antitone_nat_of_succ_le fun r => ?_
  induction r generalizing y with
  | zero => exact min_le_left _ _
  | succ r ih =>
    exact min_le_min le_rfl (pushT_mono ih y)

private lemma capLim_tendsto {W : ℕ → ℝ} (hW : ∀ n, 0 ≤ W n) (y : ℕ) :
    Tendsto (fun r => capIter W r y) atTop (nhds (capLim W y)) :=
  tendsto_atTop_ciInf (capIter_antitone y) ⟨0, fun _ ⟨r, hr⟩ => hr ▸ capIter_nonneg hW r y⟩

private lemma capLim_bounds {W : ℕ → ℝ} (hW : ∀ n, 0 ≤ W n) (y : ℕ) :
    0 ≤ capLim W y ∧ capLim W y ≤ W y := by
  refine ⟨le_ciInf (fun r => capIter_nonneg hW r y), ?_⟩
  exact ciInf_le ⟨0, fun _ ⟨r, hr⟩ => hr ▸ capIter_nonneg hW r y⟩ 0

private lemma capLim_fixed_point {W : ℕ → ℝ} (hW : ∀ n, 0 ≤ W n) (y : ℕ) :
    capLim W y = min (W y) (pushT (capLim W) y) := by
  have h1 : Tendsto (fun r => capIter W (r + 1) y) atTop (nhds (capLim W y)) :=
    (capLim_tendsto hW y).comp (tendsto_add_atTop_nat 1)
  have hpush : Tendsto (fun r => pushT (capIter W r) y) atTop (nhds (pushT (capLim W) y)) := by
    unfold pushT
    split_ifs
    · exact (capLim_tendsto hW (2 * y)).add (capLim_tendsto hW ((2 * y - 1) / 3))
    · exact (capLim_tendsto hW (2 * y)).add tendsto_const_nhds
  have h2 : Tendsto (fun r => capIter W (r + 1) y) atTop (nhds (min (W y) (pushT (capLim W) y))) :=
    tendsto_const_nhds.min hpush
  exact tendsto_nhds_unique h1 h2

private lemma pushT_ge_child {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {x y : ℕ} (hy : 1 ≤ y) (hT : T x = y) :
    f x ≤ pushT f y := by
  unfold pushT
  rcases (T_preimages_iff hy).mp hT with rfl | ⟨h3, rfl⟩
  · split_ifs <;> linarith [hf ((2 * y - 1) / 3)]
  · simp only [h3, ↓reduceIte]; linarith [hf (2 * y)]

private lemma pushTIter_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (t n : ℕ) : 0 ≤ pushTIter t f n := by
  induction t generalizing n with
  | zero => exact hf n
  | succ t ih => exact pushT_nonneg ih n

private lemma W_sub_capIter_le {W : ℕ → ℝ} (r y : ℕ) :
    W y - capIter W r y ≤ ∑ t ∈ Finset.range r, pushTIter t (defPlus W) y := by
  induction r generalizing y with
  | zero => simp [capIter]
  | succ r ih =>
    have hstep : W y - capIter W (r + 1) y ≤ defPlus W y + pushT (fun z => W z - capIter W r z) y := by
      have h1 : W y - capIter W (r + 1) y = max (W y - pushT (capIter W r) y) 0 := by
        unfold capIter
        by_cases h : W y ≤ pushT (capIter W r) y
        · rw [min_eq_left h, sub_self, max_eq_right (by linarith)]
        · push Not at h
          rw [min_eq_right h.le, max_eq_left (by linarith)]
      rw [h1]
      have hsplit : W y - pushT (capIter W r) y =
          (W y - pushT W y) + pushT (fun z => W z - capIter W r z) y := by
        rw [pushT_sub]; ring
      rw [hsplit]
      have hnn : 0 ≤ pushT (fun z => W z - capIter W r z) y :=
        pushT_nonneg (fun z => sub_nonneg.mpr (capIter_le_W r z)) y
      unfold defPlus
      exact max_le (by linarith [le_max_left (W y - pushT W y) 0]) (add_nonneg (le_max_right _ _) hnn)
    have hpush_sum : ∀ (k : ℕ) (F : ℕ → ℕ → ℝ) (z : ℕ),
        pushT (fun w => ∑ t ∈ Finset.range k, F t w) z =
          ∑ t ∈ Finset.range k, pushT (F t) z := by
      intro k F z
      induction k with
      | zero => simp [pushT]
      | succ k ihk =>
        simp_rw [Finset.sum_range_succ, pushT_add, ihk]
    calc W y - capIter W (r + 1) y
        ≤ defPlus W y + pushT (fun z => W z - capIter W r z) y := hstep
      _ ≤ defPlus W y + pushT (fun z => ∑ t ∈ Finset.range r, pushTIter t (defPlus W) z) y := by
          linarith [pushT_mono ih y]
      _ = defPlus W y + ∑ t ∈ Finset.range r, pushTIter (t + 1) (defPlus W) y := by
          rw [hpush_sum]; rfl
      _ = ∑ t ∈ Finset.range (r + 1), pushTIter t (defPlus W) y := by
          rw [Finset.sum_range_succ', add_comm]; rfl

/-- Exact preimage-layer evaluation of `pushTIter t g y` for any `y ≥ 1` and nonneg `g` with `g 0 = 0`:
`ENNReal.ofReal (pushTIter t g y) = ∑' x, if T^[t] x = y then ENNReal.ofReal (g x) else 0`. -/
private lemma pushTIter_eq_tsum_enn {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) (t : ℕ) {y : ℕ} (hy : 1 ≤ y) :
    ENNReal.ofReal (pushTIter t g y) =
      ∑' x : ℕ, if T^[t] x = y then ENNReal.ofReal (g x) else 0 := by
  induction t generalizing y with
  | zero =>
    simp only [pushTIter, Function.iterate_zero, id_eq]
    rw [tsum_eq_single y (fun x hx => by simp [hx])]
    simp
  | succ t ih =>
    have hpush_nn : ∀ n, 0 ≤ pushTIter t g n := by
      clear ih hy y
      induction t with
      | zero => exact hg
      | succ t iht => exact fun n => pushT_nonneg iht n
    have h2y : 1 ≤ 2 * y := by omega
    have hsplit_tsum :
        (∑' x : ℕ, if T^[t + 1] x = y then ENNReal.ofReal (g x) else 0) =
          (∑' x : ℕ, if T^[t] x = 2 * y then ENNReal.ofReal (g x) else 0) +
          if y % 3 = 2 then
            ∑' x : ℕ, if T^[t] x = (2 * y - 1) / 3 then ENNReal.ofReal (g x) else 0
          else 0 := by
      have hpw : ∀ x : ℕ,
          (if T^[t + 1] x = y then ENNReal.ofReal (g x) else (0 : ENNReal)) =
            (if T^[t] x = 2 * y then ENNReal.ofReal (g x) else 0) +
            (if y % 3 = 2 then if T^[t] x = (2 * y - 1) / 3 then ENNReal.ofReal (g x) else 0 else 0) := by
        intro x
        rw [Function.iterate_succ_apply']
        have hne := T_preimages_ne hy
        by_cases h1 : T^[t] x = 2 * y
        · rw [h1]
          have hT2 : T (2 * y) = y := (T_preimages_iff hy).mpr (Or.inl rfl)
          simp only [hT2, hne, ↓reduceIte]
          by_cases h3 : y % 3 = 2 <;> simp [h3]
        · by_cases h3 : y % 3 = 2
          · by_cases h2 : T^[t] x = (2 * y - 1) / 3
            · rw [h2]
              have hT2 : T ((2 * y - 1) / 3) = y := (T_preimages_iff hy).mpr (Or.inr ⟨h3, rfl⟩)
              simp only [hT2, h3, hne.symm, ↓reduceIte, zero_add]
            · have hT : T (T^[t] x) ≠ y := fun h => by
                rcases (T_preimages_iff hy).mp h with a | ⟨_, b⟩
                · exact h1 a
                · exact h2 b
              simp only [hT, h1, h3, h2, ↓reduceIte, add_zero]
          · have hT : T (T^[t] x) ≠ y := fun h => by
              rcases (T_preimages_iff hy).mp h with a | ⟨b, _⟩
              · exact h1 a
              · exact h3 b
            simp only [hT, h1, h3, ↓reduceIte, add_zero]
      simp_rw [hpw]
      rw [tsum_add]
      congr 1
      split_ifs <;> simp
    rw [hsplit_tsum]
    change ENNReal.ofReal (pushT (pushTIter t g) y) = _
    unfold pushT
    by_cases h3 : y % 3 = 2
    · have hu_pos : 1 ≤ (2 * y - 1) / 3 := by omega
      simp only [h3, ↓reduceIte]
      rw [ENNReal.ofReal_add (hpush_nn _) (hpush_nn _), ih h2y, ih hu_pos]
    · simp only [h3, ↓reduceIte, add_zero]
      exact ih h2y

private lemma not_dvd_three_T {n : ℕ} (h3 : ¬ 3 ∣ n) : ¬ 3 ∣ T n := by
  unfold T
  split_ifs with hev
  · intro hd; apply h3; omega
  · intro hd; omega

private lemma syr_spec_45b (x : ℕ) :
    2 ^ syrVal x * syr x = 3 * x + 1 ∧ syr x % 2 = 1 := by
  have htwo_odd : ∀ {n : ℕ}, n % 2 = 1 → twoVal n = 0 := by
    intro n hn
    cases n with
    | zero => omega
    | succ k =>
      unfold twoVal
      have hne0 : ¬ (k + 1) % 2 = 0 := by omega
      simp [hne0]
  have htwo_mul : ∀ {n : ℕ}, 0 < n → twoVal (2 * n) = twoVal n + 1 := by
    intro n hn
    obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
    rw [hm]; conv_lhs => unfold twoVal
    have hev : (m + 1) % 2 = 0 := by omega
    have hdiv : (m + 1) / 2 = n := by omega
    simp [hev, hdiv]
  have hspec : ∀ n : ℕ, 0 < n → 2 ^ twoVal n * (n / 2 ^ twoVal n) = n ∧ (n / 2 ^ twoVal n) % 2 = 1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hev : n % 2 = 0
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
        have hsub := ih m (by omega) (by omega)
        rw [htwo_mul (by omega), pow_succ',
          Nat.mul_div_mul_left m (2 ^ twoVal m) (by decide)]
        exact ⟨by rw [mul_assoc, hsub.1], hsub.2⟩
      · rw [htwo_odd (by omega)]; simpa using (show n % 2 = 1 by omega)
  exact hspec (3 * x + 1) (Nat.succ_pos _)

private lemma syrOdd_succ_45b (x k : ℕ) : syrOdd x (k + 1) = syr (syrOdd x k) := by
  have hadd : ∀ a b y, syrOdd y (a + b) = syrOdd (syrOdd y a) b := by
    intro a b y; induction a generalizing y with
    | zero => simp [syrOdd, Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter]
    | succ a ih => rw [Nat.succ_add]; exact ih (syr y)
  exact hadd k 1 x

private lemma T_iter_two_pow_mul (d y : ℕ) : T^[d] (2 ^ d * y) = y := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    have hstep : T (2 ^ (d + 1) * y) = 2 ^ d * y := by
      unfold T
      have hmul : 2 ^ (d + 1) * y = 2 * (2 ^ d * y) := by rw [pow_succ']; ring
      rw [hmul]
      have hev : (2 * (2 ^ d * y)) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte]
      omega
    rw [hstep, ih]

private lemma syr_eq_T_iter {x : ℕ} (hx : x % 2 = 1) :
    1 ≤ syrVal x ∧ T^[syrVal x] x = syr x := by
  have hsp := (syr_spec_45b x).1
  have hv1 : 1 ≤ syrVal x := by
    by_contra h0
    have : syrVal x = 0 := by omega
    rw [this, pow_zero, one_mul] at hsp
    have hodd := (syr_spec_45b x).2
    omega
  refine ⟨hv1, ?_⟩
  rw [show syrVal x = (syrVal x - 1) + 1 by omega, Function.iterate_succ_apply]
  have hTx : T x = 2 ^ (syrVal x - 1) * syr x := by
    unfold T; have : ¬ x % 2 = 0 := by omega
    simp only [this, ↓reduceIte]
    have h2 : 2 ^ syrVal x = 2 * 2 ^ (syrVal x - 1) := by
      rw [← pow_succ', show syrVal x - 1 + 1 = syrVal x by omega]
    rw [h2, mul_assoc] at hsp
    omega
  rw [hTx, T_iter_two_pow_mul]

private lemma syrOdd_eq_T_iter {x : ℕ} (hx : x % 2 = 1) (n : ℕ) :
    ∃ S : ℕ, n ≤ S ∧ T^[S] x = syrOdd x n := by
  induction n with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ n ih =>
    obtain ⟨S, hSn, hS⟩ := ih
    have hy_odd : syrOdd x n % 2 = 1 := by
      cases n with
      | zero => exact hx
      | succ k => rw [syrOdd_succ_45b]; exact (syr_spec_45b _).2
    obtain ⟨hv, hT⟩ := syr_eq_T_iter hy_odd
    refine ⟨S + syrVal (syrOdd x n), by omega, ?_⟩
    rw [add_comm S _, Function.iterate_add_apply, hS, hT, syrOdd_succ_45b]

/-- Closed-form inverse-tree flow `treeFlow C v` defined by normalizing `C` along the unique forward `T`-path
to a nonperiodic vertex `v`. -/
private noncomputable def treeFlow (C : ℕ → ℝ) (v n : ℕ) : ℝ :=
  if h : InConeT v n then
    ∏ i ∈ Finset.range (Nat.find h),
      if pushT C (T^[i + 1] n) = 0 then 0 else C (T^[i] n) / pushT C (T^[i + 1] n)
  else 0

private lemma treeFlow_nonneg {C : ℕ → ℝ} (hC : ∀ n, 0 ≤ C n) (v n : ℕ) :
    0 ≤ treeFlow C v n := by
  unfold treeFlow
  split_ifs with h
  · exact Finset.prod_nonneg fun i _ => by
      split_ifs; · exact le_rfl
      · exact div_nonneg (hC _) (pushT_nonneg hC _)
  · exact le_rfl

private lemma treeFlow_self (C : ℕ → ℝ) (v : ℕ) : treeFlow C v v = 1 := by
  unfold treeFlow
  have hv : InConeT v v := ⟨0, rfl⟩
  simp only [hv, ↓reduceDIte]
  have h0 : Nat.find hv = 0 := Nat.le_zero.mp (Nat.find_min' hv rfl)
  rw [h0, Finset.range_zero, Finset.prod_empty]

private lemma treeFlow_step {C : ℕ → ℝ} {v n : ℕ} (_hv : IsNonperiodicShortcut v)
    (hn : InConeT v n) (hne : n ≠ v) :
    treeFlow C v n =
      (if pushT C (T n) = 0 then 0 else C n / pushT C (T n)) * treeFlow C v (T n) := by
  have hd_pos : 1 ≤ Nat.find hn := by
    by_contra h0
    have hzero : Nat.find hn = 0 := by omega
    have hspec : T^[0] n = v := hzero ▸ Nat.find_spec hn
    exact hne hspec
  have hTm : InConeT v (T n) := ⟨Nat.find hn - 1, by
    have hspec := Nat.find_spec hn
    rw [show Nat.find hn = (Nat.find hn - 1) + 1 by omega, Function.iterate_succ_apply] at hspec
    exact hspec⟩
  have hfind_eq : Nat.find hn = Nat.find hTm + 1 := by
    have hle1 : Nat.find hn ≤ Nat.find hTm + 1 := by
      refine Nat.find_min' hn ?_
      rw [Function.iterate_succ_apply]; exact Nat.find_spec hTm
    have hle2 : Nat.find hTm ≤ Nat.find hn - 1 := by
      refine Nat.find_min' hTm ?_
      have hspec := Nat.find_spec hn
      rw [show Nat.find hn = (Nat.find hn - 1) + 1 by omega, Function.iterate_succ_apply] at hspec
      exact hspec
    omega
  unfold treeFlow
  simp only [hn, hTm, ↓reduceDIte]
  rw [hfind_eq, Finset.prod_range_succ']
  simp only [Function.iterate_zero, id_eq, zero_add, Function.iterate_one]
  rw [mul_comm]
  congr 1

private lemma treeFlow_le_ratio {C : ℕ → ℝ} (hC : ∀ n, 0 ≤ C n)
    (hsub : ∀ n, C n ≤ pushT C n) {v : ℕ} (hv : IsNonperiodicShortcut v) (hCv : 0 < C v)
    (n : ℕ) : treeFlow C v n ≤ C n / C v := by
  by_cases hn : InConeT v n
  · set d := Nat.find hn
    have hd : T^[d] n = v := Nat.find_spec hn
    clear_value d
    induction d generalizing n with
    | zero =>
      have : n = v := hd
      subst this; rw [treeFlow_self, div_self hCv.ne']
    | succ d ih =>
      by_cases hne : n = v
      · subst hne; rw [treeFlow_self, div_self hCv.ne']
      · rw [treeFlow_step hv hn hne]
        have hTm : InConeT v (T n) := ⟨d, by rwa [Function.iterate_succ_apply] at hd⟩
        have hih := ih (T n) hTm (by rwa [Function.iterate_succ_apply] at hd)
        split_ifs with hp0
        · rw [zero_mul]; exact div_nonneg (hC n) hCv.le
        · have hp_pos : 0 < pushT C (T n) := lt_of_le_of_ne (pushT_nonneg hC _) (Ne.symm hp0)
          calc (C n / pushT C (T n)) * treeFlow C v (T n)
              ≤ (C n / pushT C (T n)) * (C (T n) / C v) :=
                mul_le_mul_of_nonneg_left hih (div_nonneg (hC n) hp_pos.le)
            _ = (C n / C v) * (C (T n) / pushT C (T n)) := by ring
            _ ≤ (C n / C v) * 1 := by
                refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hC n) hCv.le)
                exact (div_le_one hp_pos).mpr (hsub (T n))
            _ = C n / C v := mul_one _
  · unfold treeFlow; simp only [hn, ↓reduceDIte]; exact div_nonneg (hC n) hCv.le

/-- **Pillar 3 Core Theorem (Sustainable-Capacity Inverse-Flow Theorem):**
Given any nonnegative capacity `W : ℕ → ℝ` (`W 0 = 0`), any odd nonperiodic vertex `v` (`¬ 3 ∣ v`) such that:
1. `W x > 0` for all `x ∈ InConeT v` with `¬ 3 ∣ x`,
2. `W x = 0` whenever `3 ∣ x`,
3. `Summable (defPlus W)` (finite total conservation defect), and
4. `∃ η > 0, ∀ n : ℕ, ENNReal.ofReal η ≤ ∑' x, if x % 2 = 1 ∧ syrOdd x n = v ∧ ¬ 3 ∣ x then ENNReal.ofReal (W x) else 0`,
then the sustainable capacity satisfies `0 < capLim W v`, and there exists an exact nonnegative
inverse-tree flow `f : ℕ → ℝ` supported inside `InConeT v` with `f v = 1`, `f ≤ W / capLim W v`,
and `currOp f m = 0` at every `m ∈ InConeT v`! -/
theorem sustainable_capacity_inverse_flow {W : ℕ → ℝ} (hW_nn : ∀ n, 0 ≤ W n)
    (hW_zero3 : ∀ n, 3 ∣ n → W n = 0)
    {v : ℕ} (hv_odd : v % 2 = 1) (hv_nonper : IsNonperiodicShortcut v) (hv3 : ¬ 3 ∣ v)
    (hW_pos : ∀ x, InConeT v x → ¬ 3 ∣ x → 0 < W x)
    (hdef_sum : Summable (defPlus W))
    (hfloor : ∃ η : ℝ, 0 < η ∧ ∀ n : ℕ,
      ENNReal.ofReal η ≤ ∑' x : ℕ,
        if x % 2 = 1 ∧ syrOdd x n = v ∧ ¬ 3 ∣ x then ENNReal.ofReal (W x) else 0) :
    0 < capLim W v ∧
    ∃ f : ℕ → ℝ,
      f v = 1 ∧
      (∀ n, ¬ InConeT v n → f n = 0) ∧
      (∀ n, 0 ≤ f n ∧ f n ≤ W n / capLim W v) ∧
      (∀ m, InConeT v m → currOp f m = 0) := by
  -- Step 1: Prove `0 < capLim W v` by contradiction using disjointness of Syracuse preimage cones!
  have hCv_pos : 0 < capLim W v := by
    by_contra hle0
    have hCv0 : capLim W v = 0 := le_antisymm (not_lt.mp hle0) (capLim_bounds hW_nn v).1
    -- If `capLim W v = 0`, then `capLim W x = 0` for EVERY `x ∈ InConeT v`!
    have hall0 : ∀ x, InConeT v x → capLim W x = 0 := by
      intro x ⟨d, hd⟩
      by_cases h3x : 3 ∣ x
      · exact le_antisymm ((capLim_bounds hW_nn x).2.trans (hW_zero3 x h3x).le) (capLim_bounds hW_nn x).1
      · induction d generalizing x with
        | zero => have hx : x = v := hd; exact hx ▸ hCv0
        | succ d ih =>
          have hTx_in : InConeT v (T x) := ⟨d, by rwa [Function.iterate_succ_apply] at hd⟩
          have hTx_3 : ¬ 3 ∣ T x := not_dvd_three_T h3x
          have hTx0 : capLim W (T x) = 0 := ih (T x) (by rwa [Function.iterate_succ_apply] at hd) hTx_3
          have hWTx : 0 < W (T x) := hW_pos (T x) hTx_in hTx_3
          have hfix := capLim_fixed_point hW_nn (T x)
          rw [hTx0] at hfix
          have hpush0 : pushT (capLim W) (T x) = 0 := by
            rcases min_cases (W (T x)) (pushT (capLim W) (T x)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · linarith
            · linarith
          have hx_pos : 1 ≤ T x := by
            have hTpos : 1 ≤ T^[d] (T x) := by rw [← Function.iterate_succ_apply, hd]; exact hv_nonper.1
            by_contra h0; have : T x = 0 := by omega
            rw [this, T_iter_zero] at hTpos; omega
          have hle_push := pushT_ge_child (fun z => (capLim_bounds hW_nn z).1) hx_pos rfl
          exact le_antisymm (hle_push.trans hpush0.le) (capLim_bounds hW_nn x).1
    -- Hence for every `x ∈ InConeT v`, `ENNReal.ofReal (W x) ≤ ∑' z, if InConeT x z then ofReal (defPlus W z) else 0`!
    have hWx_le : ∀ x, InConeT v x → 1 ≤ x →
        ENNReal.ofReal (W x) ≤
          ∑' z : ℕ, if InConeT x z then ENNReal.ofReal (defPlus W z) else 0 := by
      intro x hx hx1
      have hnonper_x : IsNonperiodicShortcut x := by
        refine ⟨hx1, fun k hk hper => ?_⟩
        obtain ⟨d, hd⟩ := hx
        have hvd : T^[k] v = v := by
          calc T^[k] v = T^[k] (T^[d] x) := by rw [hd]
            _ = T^[d] (T^[k] x) := by rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
            _ = T^[d] x := by rw [hper]
            _ = v := hd
        exact hv_nonper.2 k hk hvd
      have hlim : Tendsto (fun r => ENNReal.ofReal (W x - capIter W r x)) atTop (nhds (ENNReal.ofReal (W x))) := by
        have h1 : Tendsto (fun r => W x - capIter W r x) atTop (nhds (W x - 0)) :=
          tendsto_const_nhds.sub ((hall0 x hx) ▸ capLim_tendsto hW_nn x)
        rw [sub_zero] at h1
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
      have hbd : ∀ r : ℕ, ENNReal.ofReal (W x - capIter W r x) ≤
          ∑' z : ℕ, if InConeT x z then ENNReal.ofReal (defPlus W z) else 0 := by
        intro r
        have h1 : ENNReal.ofReal (W x - capIter W r x) ≤
            ∑ t ∈ Finset.range r, ENNReal.ofReal (pushTIter t (defPlus W) x) := by
          calc ENNReal.ofReal (W x - capIter W r x)
              ≤ ENNReal.ofReal (∑ t ∈ Finset.range r, pushTIter t (defPlus W) x) :=
                ENNReal.ofReal_le_ofReal (W_sub_capIter_le r x)
            _ = ∑ t ∈ Finset.range r, ENNReal.ofReal (pushTIter t (defPlus W) x) :=
                ENNReal.ofReal_sum_of_nonneg fun t _ => pushTIter_nonneg (fun _ => le_max_right _ _) t x
        have h2 : ∑ t ∈ Finset.range r, ENNReal.ofReal (pushTIter t (defPlus W) x) =
            ∑' z : ℕ, ∑ t ∈ Finset.range r, if T^[t] z = x then ENNReal.ofReal (defPlus W z) else 0 := by
          clear h1
          induction r with
          | zero => simp
          | succ r ihr =>
            simp_rw [Finset.sum_range_succ, tsum_add]
            rw [ihr, pushTIter_eq_tsum_enn (g := defPlus W) (fun _ => le_max_right _ _) r hx1]
        rw [h2] at h1
        refine h1.trans (tsum_le_tsum fun z => ?_)
        -- At most ONE `t ∈ range r` satisfies `T^[t] z = x` (since `x` is nonperiodic)!
        by_cases hex : ∃ t ∈ Finset.range r, T^[t] z = x
        · obtain ⟨t₀, ht₀, hz₀⟩ := hex
          have huniq : ∀ t ∈ Finset.range r, t ≠ t₀ → T^[t] z ≠ x := by
            intro t _ hne htz
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : T^[t₀ - t] x = x := by
                calc T^[t₀ - t] x = T^[t₀ - t] (T^[t] z) := by rw [htz]
                  _ = T^[t₀] z := by rw [← Function.iterate_add_apply, show t₀ - t + t = t₀ by omega]
                  _ = x := hz₀
              exact hnonper_x.2 (t₀ - t) (by omega) this
            · have : T^[t - t₀] x = x := by
                calc T^[t - t₀] x = T^[t - t₀] (T^[t₀] z) := by rw [hz₀]
                  _ = T^[t] z := by rw [← Function.iterate_add_apply, show t - t₀ + t₀ = t by omega]
                  _ = x := htz
              exact hnonper_x.2 (t - t₀) (by omega) this
          rw [Finset.sum_eq_single t₀ (fun t ht hne => by simp [huniq t ht hne]) (fun h => absurd ht₀ h)]
          simp [hz₀, show InConeT x z from ⟨t₀, hz₀⟩]
        · push Not at hex
          rw [Finset.sum_eq_zero fun t ht => by simp [hex t ht]]
          exact bot_le
      exact le_of_tendsto hlim (Eventually.of_forall hbd)
    -- Total `ENNReal` sum of `defPlus W` is finite, so the tail over depth `d ≥ n` tends to `0`!
    set layerSum : ℕ → ENNReal := fun d =>
      ∑' z : ℕ, if T^[d] z = v then ENNReal.ofReal (defPlus W z) else 0
    have hlayer_total : ∑' d : ℕ, layerSum d ≤ ∑' z : ℕ, ENNReal.ofReal (defPlus W z) := by
      unfold layerSum
      rw [tsum_comm]
      refine tsum_le_tsum fun z => ?_
      by_cases hex : ∃ d : ℕ, T^[d] z = v
      · obtain ⟨d₀, hd₀⟩ := hex
        have huniq : ∀ d : ℕ, d ≠ d₀ → T^[d] z ≠ v := by
          intro d hne hdz
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hv_nonper.2 (d₀ - d) (by omega)
              (calc T^[d₀ - d] v = T^[d₀ - d] (T^[d] z) := by rw [hdz]
                _ = T^[d₀] z := by rw [← Function.iterate_add_apply, show d₀ - d + d = d₀ by omega]
                _ = v := hd₀)
          · exact hv_nonper.2 (d - d₀) (by omega)
              (calc T^[d - d₀] v = T^[d - d₀] (T^[d₀] z) := by rw [hd₀]
                _ = T^[d] z := by rw [← Function.iterate_add_apply, show d - d₀ + d₀ = d by omega]
                _ = v := hdz)
        rw [tsum_eq_single d₀ (fun d hne => by simp [huniq d hne])]
        simp [hd₀]
      · push Not at hex
        simp [hex]
    have hfin_tot : (∑' z : ℕ, ENNReal.ofReal (defPlus W z)) < ⊤ := by
      have h := ENNReal.ofReal_tsum_of_nonneg (f := defPlus W) (fun _ => le_max_right _ _) hdef_sum
      rw [← h]; exact ENNReal.ofReal_lt_top
    have hfin_layer : (∑' d : ℕ, layerSum d) ≠ ⊤ := (lt_of_le_of_lt hlayer_total hfin_tot).ne
    -- Tail of a finite `ENNReal` series tends to `0`!
    obtain ⟨η, hη_pos, hη_bd⟩ := hfloor
    have htail_small : ∃ n : ℕ, (∑' d : ℕ, if n ≤ d then layerSum d else 0) < ENNReal.ofReal η := by
      have hreal_sum : Summable (fun d : ℕ => (layerSum d).toReal) :=
        ENNReal.summable_toReal hfin_layer
      have htend := hreal_sum.tendsto_sum_tsum_nat
      have hsub : Tendsto (fun n : ℕ => (∑' d : ℕ, (layerSum d).toReal) - ∑ d ∈ Finset.range n, (layerSum d).toReal)
          atTop (nhds 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := ∑' d : ℕ, (layerSum d).toReal)).sub htend
      obtain ⟨n, hn⟩ := (Filter.eventually_atTop.mp ((tendsto_order.mp hsub).2 η hη_pos))
      refine ⟨n, ?_⟩
      have htail_eq : ∑' d : ℕ, (if n ≤ d then layerSum d else 0) =
          ENNReal.ofReal ((∑' d : ℕ, (layerSum d).toReal) - ∑ d ∈ Finset.range n, (layerSum d).toReal) := by
        have hle_fin : ∀ d, layerSum d ≠ ⊤ := fun d =>
          (lt_of_le_of_lt (le_tsum layerSum d) (lt_of_le_of_lt hlayer_total hfin_tot)).ne
        have hsplit : ∑' d : ℕ, layerSum d =
            (∑ d ∈ Finset.range n, layerSum d) + ∑' d : ℕ, (if n ≤ d then layerSum d else 0) := by
          have : (∑ d ∈ Finset.range n, layerSum d) = ∑' d : ℕ, (if d < n then layerSum d else 0) := by
            rw [tsum_eq_sum (s := Finset.range n) (fun d hd => by simp [Finset.mem_range.not.mp hd])]
            exact Finset.sum_congr rfl fun d hd => by simp [Finset.mem_range.mp hd]
          rw [this, ← tsum_add]
          refine tsum_congr fun d => ?_
          by_cases h : d < n
          · simp [h, show ¬ n ≤ d by omega]
          · simp [h, show n ≤ d by omega]
        have h1 : (∑' d : ℕ, layerSum d).toReal = (∑ d ∈ Finset.range n, (layerSum d).toReal) +
            (∑' d : ℕ, (if n ≤ d then layerSum d else 0)).toReal := by
          have hfin1 : (∑ d ∈ Finset.range n, layerSum d) ≠ ⊤ :=
            (ENNReal.sum_lt_top.mpr fun d _ => (hle_fin d).lt_top).ne
          have hfin2 : (∑' d : ℕ, (if n ≤ d then layerSum d else 0)) ≠ ⊤ := by
            have : (∑' d : ℕ, if n ≤ d then layerSum d else 0) ≤ ∑' d : ℕ, layerSum d :=
              tsum_le_tsum fun d => by split_ifs <;> simp
            exact (lt_of_le_of_lt this (lt_of_le_of_lt hlayer_total hfin_tot)).ne
          rw [hsplit, ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_sum (fun d _ => hle_fin d)]
        have htotR : (∑' d : ℕ, layerSum d).toReal = ∑' d : ℕ, (layerSum d).toReal :=
          ENNReal.tsum_toReal_eq hle_fin
        have hfin2 : (∑' d : ℕ, (if n ≤ d then layerSum d else 0)) ≠ ⊤ := by
          have : (∑' d : ℕ, if n ≤ d then layerSum d else 0) ≤ ∑' d : ℕ, layerSum d :=
            tsum_le_tsum fun d => by split_ifs <;> simp
          exact (lt_of_le_of_lt this (lt_of_le_of_lt hlayer_total hfin_tot)).ne
        rw [← ENNReal.ofReal_toReal hfin2]; congr 1; linarith
      rw [htail_eq]
      exact ENNReal.ofReal_lt_ofReal_iff hη_pos |>.mpr (hn n le_rfl)
    obtain ⟨n, hn_tail⟩ := htail_small
    -- Compare `ENNReal.ofReal η` with `∑' x ∈ S_n(v), ofReal (W x) ≤ tail(n)`!
    have hSn_le_tail :
        (∑' x : ℕ, if x % 2 = 1 ∧ syrOdd x n = v ∧ ¬ 3 ∣ x then ENNReal.ofReal (W x) else 0) ≤
          ∑' d : ℕ, if n ≤ d then layerSum d else 0 := by
      -- First replace `ofReal (W x)` by `∑' z, if InConeT x z then ofReal (defPlus W z) else 0`!
      have h1 : (∑' x : ℕ, if x % 2 = 1 ∧ syrOdd x n = v ∧ ¬ 3 ∣ x then ENNReal.ofReal (W x) else 0) ≤
          ∑' x : ℕ, ∑' z : ℕ,
            if x % 2 = 1 ∧ syrOdd x n = v ∧ ¬ 3 ∣ x ∧ InConeT x z then ENNReal.ofReal (defPlus W z) else 0 := by
        refine tsum_le_tsum fun x => ?_
        by_cases hx : x % 2 = 1 ∧ syrOdd x n = v ∧ ¬ 3 ∣ x
        · have hx1 : x % 2 = 1 := hx.1
          have hx2 : syrOdd x n = v := hx.2.1
          have hx3 : ¬ 3 ∣ x := hx.2.2
          simp only [hx1, hx2, hx3, not_false_eq_true, true_and, ↓reduceIte]
          obtain ⟨S, -, hS⟩ := syrOdd_eq_T_iter hx1 n
          exact hWx_le x ⟨S, hS.trans hx2⟩ (by omega)
        · simp only [hx, ↓reduceIte]
          have : ∀ z : ℕ, ¬ (x % 2 = 1 ∧ syrOdd x n = v ∧ ¬ 3 ∣ x ∧ InConeT x z) :=
            fun z h => hx ⟨h.1, h.2.1, h.2.2.1⟩
          simp [this]
      rw [tsum_comm] at h1
      -- Swap `d` and `z` on RHS too!
      have hrhs : (∑' d : ℕ, if n ≤ d then layerSum d else 0) =
          ∑' z : ℕ, ∑' d : ℕ, if n ≤ d ∧ T^[d] z = v then ENNReal.ofReal (defPlus W z) else 0 := by
        unfold layerSum
        have hrew : ∀ d : ℕ, (if n ≤ d then ∑' z : ℕ, if T^[d] z = v then ENNReal.ofReal (defPlus W z) else 0 else 0) =
            ∑' z : ℕ, if n ≤ d ∧ T^[d] z = v then ENNReal.ofReal (defPlus W z) else 0 := by
          intro d; split_ifs with h <;> simp [h]
        simp_rw [hrew]; exact tsum_comm
      rw [hrhs]
      refine h1.trans (tsum_le_tsum fun z => ?_)
      -- For fixed `z`, AT MOST ONE `x` satisfies `x % 2 = 1 ∧ syrOdd x n = v ∧ InConeT x z`,
      -- and if one exists, `z` hits `v` in some `d ≥ n` steps!
      by_cases hex : ∃ x : ℕ, x % 2 = 1 ∧ syrOdd x n = v ∧ ¬ 3 ∣ x ∧ InConeT x z
      · obtain ⟨x₀, hx₀_odd, hx₀_syr, hx₀_3, ⟨t₀, ht₀⟩⟩ := hex
        -- Prove uniqueness of `x₀` via nonperiodicity of `v`!
        have huniq_x : ∀ x : ℕ, x % 2 = 1 ∧ syrOdd x n = v ∧ ¬ 3 ∣ x ∧ InConeT x z → x = x₀ := by
          rintro x ⟨hx_odd, hx_syr, -, ⟨t, ht⟩⟩
          -- Compare `t` and `t₀`: WLOG `t ≤ t₀` or `t₀ ≤ t`, so one is a `T`-iterate of the other!
          have hiter_odd_syr : ∀ {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) (m : ℕ),
              T^[m] a = b → ∃ q : ℕ, syrOdd a q = b := by
            intro a b ha hb m
            induction m using Nat.strongRecOn generalizing a with
            | ind m ih =>
              intro hm
              cases m with
              | zero => exact ⟨0, hm⟩
              | succ m' =>
                obtain ⟨hv_pos, hTsyr⟩ := syr_eq_T_iter ha
                have hv_le : syrVal a ≤ m' + 1 := by
                  by_contra hgt
                  -- If `m' + 1 < syrVal a`, then `T^[m'+1] a = 2^(syrVal a - (m'+1)) * syr a` is EVEN, contradicting `hb`!
                  have hTx : T a = 2 ^ (syrVal a - 1) * syr a := by
                    have hsp := (syr_spec_45b a).1
                    unfold T; have : ¬ a % 2 = 0 := by omega
                    simp only [this, ↓reduceIte]
                    have h2 : 2 ^ syrVal a = 2 * 2 ^ (syrVal a - 1) := by
                      rw [← pow_succ', show syrVal a - 1 + 1 = syrVal a by omega]
                    rw [h2, mul_assoc] at hsp; omega
                  rw [Function.iterate_succ_apply, hTx] at hm
                  have hsplit : 2 ^ (syrVal a - 1) * syr a = 2 ^ m' * (2 ^ (syrVal a - 1 - m') * syr a) := by
                    rw [← mul_assoc, ← pow_add, show m' + (syrVal a - 1 - m') = syrVal a - 1 by omega]
                  rw [hsplit, T_iter_two_pow_mul] at hm
                  obtain ⟨q2, hq2⟩ := dvd_pow_self 2 (show syrVal a - 1 - m' ≠ 0 by omega)
                  rw [hq2] at hm
                  have : b % 2 = 0 := by rw [← hm, mul_assoc]; exact Nat.mul_mod_right 2 _
                  omega
                have hrem : T^[m' + 1 - syrVal a] (syr a) = b := by
                  rw [← hTsyr, ← Function.iterate_add_apply,
                    show m' + 1 - syrVal a + syrVal a = m' + 1 by omega, hm]
                obtain ⟨q, hq⟩ := ih (m' + 1 - syrVal a) (by omega) (syr_spec_45b a).2 hrem
                exact ⟨q + 1, by
                  have hadd : ∀ c y, syrOdd y (c + 1) = syrOdd (syr y) c := by
                    intro c y; rfl
                  -- `syrOdd a (q + 1) = syrOdd (syr a) q` by induction on `q`!
                  have hshift : ∀ q y, syrOdd y (q + 1) = syrOdd (syr y) q := by
                    intro q; induction q with
                    | zero => intro y; rfl
                    | succ q ihq => intro y; rw [syrOdd_succ_45b, ihq y, ← syrOdd_succ_45b]
                  rw [hshift q a, hq]⟩
          rcases le_total t t₀ with hle | hle
          · have hTx : T^[t₀ - t] x = x₀ := by
              rw [← ht, ← Function.iterate_add_apply, show t₀ - t + t = t₀ by omega, ht₀]
            obtain ⟨q, hq⟩ := hiter_odd_syr hx_odd hx₀_odd (t₀ - t) hTx
            rcases Nat.eq_zero_or_pos q with rfl | hqpos
            · exact hq
            · exfalso
              have hcyc : syrOdd v q = v := by
                have hadd : ∀ y a b, syrOdd y (a + b) = syrOdd (syrOdd y a) b := by
                  intro y a b; induction a generalizing y with
                  | zero => simp [syrOdd, Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter]
                  | succ a iha => rw [Nat.succ_add]; exact iha (syr y)
                calc syrOdd v q = syrOdd (syrOdd x n) q := by rw [hx_syr]
                  _ = syrOdd x (n + q) := (hadd x n q).symm
                  _ = syrOdd x (q + n) := by rw [add_comm]
                  _ = syrOdd (syrOdd x q) n := hadd x q n
                  _ = syrOdd x₀ n := by rw [hq]
                  _ = v := hx₀_syr
              obtain ⟨S, hSq, hTS⟩ := syrOdd_eq_T_iter hv_odd q
              exact hv_nonper.2 S (by omega) (hTS.trans hcyc)
          · have hTx : T^[t - t₀] x₀ = x := by
              rw [← ht₀, ← Function.iterate_add_apply, show t - t₀ + t₀ = t by omega, ht]
            obtain ⟨q, hq⟩ := hiter_odd_syr hx₀_odd hx_odd (t - t₀) hTx
            rcases Nat.eq_zero_or_pos q with rfl | hqpos
            · exact hq.symm
            · exfalso
              have hcyc : syrOdd v q = v := by
                have hadd : ∀ y a b, syrOdd y (a + b) = syrOdd (syrOdd y a) b := by
                  intro y a b; induction a generalizing y with
                  | zero => simp [syrOdd, Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter]
                  | succ a iha => rw [Nat.succ_add]; exact iha (syr y)
                calc syrOdd v q = syrOdd (syrOdd x₀ n) q := by rw [hx₀_syr]
                  _ = syrOdd x₀ (n + q) := (hadd x₀ n q).symm
                  _ = syrOdd x₀ (q + n) := by rw [add_comm]
                  _ = syrOdd (syrOdd x₀ q) n := hadd x₀ q n
                  _ = syrOdd x n := by rw [hq]
                  _ = v := hx_syr
              obtain ⟨S, hSq, hTS⟩ := syrOdd_eq_T_iter hv_odd q
              exact hv_nonper.2 S (by omega) (hTS.trans hcyc)
        rw [tsum_eq_single x₀ (fun x hne => ite_eq_right fun h => absurd (huniq_x x h) hne)]
        simp [hx₀_odd, hx₀_syr, hx₀_3, show InConeT x₀ z from ⟨t₀, ht₀⟩]
        obtain ⟨S, hSn, hTS⟩ := syrOdd_eq_T_iter hx₀_odd n
        refine le_trans ?_ (le_tsum (fun d => if n ≤ d ∧ T^[d] z = v then ENNReal.ofReal (defPlus W z) else 0) (S + t₀))
        have hTd : T^[S + t₀] z = v := by
          rw [Function.iterate_add_apply, ht₀, hTS, hx₀_syr]
        simp [show n ≤ S + t₀ by omega, hTd]
      · push Not at hex
        have hzero : ∀ x : ℕ, (if x % 2 = 1 ∧ syrOdd x n = v ∧ ¬ 3 ∣ x ∧ InConeT x z then
            ENNReal.ofReal (defPlus W z) else 0) = 0 := fun x =>
          ite_eq_right fun h => hex x h.1 h.2.1 h.2.2.1 h.2.2.2
        simp [hzero]
    exact lt_irrefl _ (lt_of_le_of_lt ((hη_bd n).trans hSn_le_tail) hn_tail)
  -- Step 2: Construct `f := treeFlow (capLim W) v`!
  set C := capLim W
  have hC_nn : ∀ n, 0 ≤ C n := fun n => (capLim_bounds hW_nn n).1
  have hC_leW : ∀ n, C n ≤ W n := fun n => (capLim_bounds hW_nn n).2
  have hC_sub : ∀ n, C n ≤ pushT C n := fun n => by
    have := capLim_fixed_point hW_nn n
    exact this.le.trans (min_le_right _ _)
  refine ⟨hCv_pos, treeFlow C v, treeFlow_self C v, ?_, ?_, ?_⟩
  · intro n hn; unfold treeFlow; simp [hn]
  · intro n
    refine ⟨treeFlow_nonneg hC_nn v n, ?_⟩
    exact (treeFlow_le_ratio hC_nn hC_sub hv_nonper hCv_pos n).trans
      (div_le_div_of_nonneg_right (hC_leW n) hCv_pos.le)
  · intro m hm
    have hm1 : 1 ≤ m := by
      obtain ⟨d, hd⟩ := hm
      by_contra h0; have : m = 0 := by omega
      rw [this, T_iter_zero] at hd; have := hv_nonper.1; omega
    have hchild_in : ∀ c : ℕ, T c = m → InConeT v c ∧ c ≠ v := by
      intro c hTc
      obtain ⟨d, hd⟩ := hm
      refine ⟨⟨d + 1, by rw [Function.iterate_succ_apply, hTc, hd]⟩, fun hcv => ?_⟩
      subst hcv
      exact hv_nonper.2 (d + 1) (by omega) (by rw [Function.iterate_succ_apply, hTc, hd])
    have h2m := hchild_in (2 * m) ((T_preimages_iff hm1).mpr (Or.inl rfl))
    have hpush_f : pushT (treeFlow C v) m = treeFlow C v m := by
      unfold pushT
      rw [treeFlow_step hv_nonper h2m.1 h2m.2, (T_preimages_iff hm1).mpr (Or.inl rfl)]
      by_cases h3 : m % 3 = 2
      · simp only [h3, ↓reduceIte]
        have hu := hchild_in ((2 * m - 1) / 3) ((T_preimages_iff hm1).mpr (Or.inr ⟨h3, rfl⟩))
        rw [treeFlow_step hv_nonper hu.1 hu.2, (T_preimages_iff hm1).mpr (Or.inr ⟨h3, rfl⟩)]
        by_cases hp0 : pushT C m = 0
        · simp only [hp0, ↓reduceIte, zero_mul, add_zero]
          have hCm0 : C m = 0 := le_antisymm ((hC_sub m).trans hp0.le) (hC_nn m)
          have hle0 : treeFlow C v m ≤ 0 := by
            have := treeFlow_le_ratio hC_nn hC_sub hv_nonper hCv_pos m
            rwa [hCm0, zero_div] at this
          exact (le_antisymm hle0 (treeFlow_nonneg hC_nn v m)).symm
        · simp only [hp0, ↓reduceIte]
          have hsum : C (2 * m) + C ((2 * m - 1) / 3) = pushT C m := by
            unfold pushT; simp [h3]
          calc C (2 * m) / pushT C m * treeFlow C v m + C ((2 * m - 1) / 3) / pushT C m * treeFlow C v m
              = ((C (2 * m) + C ((2 * m - 1) / 3)) / pushT C m) * treeFlow C v m := by ring
            _ = (pushT C m / pushT C m) * treeFlow C v m := by rw [hsum]
            _ = treeFlow C v m := by rw [div_self hp0, one_mul]
      · simp only [h3, ↓reduceIte, add_zero]
        by_cases hp0 : pushT C m = 0
        · simp only [hp0, ↓reduceIte, zero_mul]
          have hCm0 : C m = 0 := le_antisymm ((hC_sub m).trans hp0.le) (hC_nn m)
          have hle0 : treeFlow C v m ≤ 0 := by
            have := treeFlow_le_ratio hC_nn hC_sub hv_nonper hCv_pos m
            rwa [hCm0, zero_div] at this
          exact (le_antisymm hle0 (treeFlow_nonneg hC_nn v m)).symm
        · simp only [hp0, ↓reduceIte]
          have h2eq : C (2 * m) = pushT C m := by unfold pushT; simp [h3]
          rw [h2eq, div_self hp0, one_mul]
    unfold currOp
    unfold pushT at hpush_f
    linarith

/-! ### Section 3.3: Explicit Weak-`L^2` Hypothesis, Truncated Capacity `W`, and Infinite-Dimensional `Basin(1)` Kernels for ALL `b > 2` -/

/-- **Explicit Zero-Axiom Weak-`L^2` Tail Hypothesis (`HasTernaryWeakL2Tail`):**
There exists `C > 0` such that for all `k ≥ 1` and `t > 0`,
`Pr_{y ∈ ZMod(3^k)}(ρ_k(y) > t) ≤ C / t^2`. -/
def HasTernaryWeakL2Tail : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ t : ℝ, 0 < t →
    (1 / (3 : ℝ) ^ k) *
      (((Finset.univ : Finset (ZMod (3 ^ k))).filter (fun y => t < syrDensityMod k y)).card : ℝ) ≤
      C / t ^ 2

/-- Doubly-exponential shell index `r(n) = ⌊log₂ ⌊log₂ n⌋⌋` (`r(n) ≥ 2` for `n ≥ 16`). -/
private def shellIdx (n : ℕ) : ℕ := Nat.log 2 (Nat.log 2 n)

/-- Truncated reciprocal ternary capacity `W(n)`:
- `W(0) = 0`;
- `W(n) = 1_{¬ 3 ∣ n} / n` on `1 ≤ n < 16`;
- `W(n) = min(ρ_{2^(r-2)}(n), 2^(2r)) / n` on `I_r = [2^(2^r), 2^(2^(r+1)))` (`r ≥ 2`). -/
private noncomputable def truncCap (n : ℕ) : ℝ :=
  if n = 0 then 0
  else if n < 16 then if ¬ 3 ∣ n then 1 / (n : ℝ) else 0
  else
    let r := shellIdx n
    min (syrDensity (2 ^ (r - 2)) n) ((2 : ℝ) ^ (2 * r)) / (n : ℝ)

private lemma shellIdx_eq_of_mem_Ico {r n : ℕ} (hn : n ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1)))) :
    shellIdx n = r := by
  rw [Finset.mem_Ico] at hn
  have hlog_ge : 2 ^ r ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) (by
    have : 1 ≤ 2 ^ (2 ^ r) := Nat.one_le_pow _ _ (by decide); omega)).mpr hn.1
  have hlog_lt : Nat.log 2 n < 2 ^ (r + 1) := (Nat.log_lt_iff_lt_pow (by decide) (by
    have : 1 ≤ 2 ^ (2 ^ r) := Nat.one_le_pow _ _ (by decide); omega)).mpr hn.2
  unfold shellIdx
  exact le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) (by
      have : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide); omega)).mpr hlog_lt))
    ((Nat.le_log_iff_pow_le (by decide) (by
      have : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide); omega)).mpr hlog_ge)

private lemma single_dyadic_periodic_weighted_sum_le {t P : ℕ} (hP : 1 ≤ P) (hP_le : P ≤ 2 ^ t)
    {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n) (hg_per : ∀ n, g (n + P) = g n) :
    ∑ n ∈ Finset.Ico ((2 : ℕ) ^ t) ((2 : ℕ) ^ (t + 1)), (1 / (n : ℝ)) * g n ≤
      2 * ((1 / (P : ℝ)) * ∑ r ∈ Finset.range P, g r) := by
  have hmod : ∀ n, g n = g (n % P) := by
    intro n
    have hq : ∀ q r, g (r + q * P) = g r := by
      intro q; induction q with
      | zero => intro r; simp
      | succ q ih => intro r; rw [show r + (q + 1) * P = (r + q * P) + P by ring, hg_per, ih]
    conv_lhs => rw [← Nat.div_add_mod n P, add_comm, mul_comm]
    exact hq (n / P) (n % P)
  have hg_shift : ∀ a : ℕ, ∑ r ∈ Finset.range P, g (a + r) = ∑ r ∈ Finset.range P, g r := by
    intro a
    refine Finset.sum_bij (fun r _ => (a + r) % P) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_range] at hr₁ hr₂
      have hc : ((a + r₁ : ℕ) : ZMod P) = ((a + r₂ : ℕ) : ZMod P) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mpr heq
      push_cast at hc
      have hrm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (add_left_cancel hc)
      rwa [Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hrm
    · intro s hs
      rw [Finset.mem_range] at hs
      refine ⟨(P - a % P + s) % P, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
      have hlt : a % P < P := Nat.mod_lt a (by omega)
      rw [Nat.add_mod_mod]
      calc (a + (P - a % P + s)) % P
          = (a % P + (P - a % P + s) % P) % P := Nat.add_mod _ _ _
        _ = (a % P + (P - a % P + s)) % P := Nat.add_mod_mod _ _ _
        _ = (P + s) % P := by congr 1; omega
        _ = s := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hs]
    · intro r _; exact hmod (a + r)
  set Q := 2 ^ t / P + 1
  have hQ_cover : 2 ^ t ≤ Q * P := by
    dsimp only [Q]
    have hdm := Nat.div_add_mod (2 ^ t) P
    have hlt := Nat.mod_lt (2 ^ t) (by omega : 0 < P)
    nlinarith
  have hQ_le : (Q : ℝ) ≤ 2 * ((2 : ℝ) ^ t / (P : ℝ)) := by
    have h1 : ((2 ^ t / P : ℕ) : ℝ) ≤ (2 : ℝ) ^ t / (P : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self (2 ^ t) P
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ t / (P : ℝ) := by
      rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast hP_le
    dsimp only [Q]; push_cast; linarith
  have hsub : Finset.Ico ((2 : ℕ) ^ t) ((2 : ℕ) ^ (t + 1)) ⊆ Finset.Ico ((2 : ℕ) ^ t) ((2 : ℕ) ^ t + Q * P) := by
    intro n hn; rw [Finset.mem_Ico] at hn ⊢
    have : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; ring
    omega
  calc ∑ n ∈ Finset.Ico ((2 : ℕ) ^ t) ((2 : ℕ) ^ (t + 1)), (1 / (n : ℝ)) * g n
      ≤ ∑ n ∈ Finset.Ico ((2 : ℕ) ^ t) ((2 : ℕ) ^ (t + 1)), (1 / (2 : ℝ) ^ t) * g n :=
        Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right
          (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Finset.mem_Ico.mp hn).1)) (hg_nn n)
    _ ≤ ∑ n ∈ Finset.Ico ((2 : ℕ) ^ t) ((2 : ℕ) ^ t + Q * P), (1 / (2 : ℝ) ^ t) * g n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (by positivity) (hg_nn _)
    _ = (1 / (2 : ℝ) ^ t) * ∑ n ∈ Finset.Ico ((2 : ℕ) ^ t) ((2 : ℕ) ^ t + Q * P), g n := (Finset.mul_sum _ _ _).symm
    _ = (1 / (2 : ℝ) ^ t) * ((Q : ℝ) * ∑ r ∈ Finset.range P, g r) := by
        congr 1
        have hblock : ∀ q : ℕ, ∑ n ∈ Finset.Ico ((2 : ℕ) ^ t) ((2 : ℕ) ^ t + q * P), g n =
            (q : ℝ) * ∑ r ∈ Finset.range P, g r := by
          intro q; induction q with
          | zero => simp
          | succ q ih =>
            rw [show 2 ^ t + (q + 1) * P = (2 ^ t + q * P) + P by ring,
              ← Finset.sum_Ico_consecutive _ (by omega : 2 ^ t ≤ 2 ^ t + q * P)
                (by omega : 2 ^ t + q * P ≤ 2 ^ t + q * P + P), ih]
            have hpiece : ∑ n ∈ Finset.Ico ((2 : ℕ) ^ t + q * P) ((2 : ℕ) ^ t + q * P + P), g n =
                ∑ r ∈ Finset.range P, g (2 ^ t + q * P + r) := by
              refine Finset.sum_bij (fun n _ => n - (2 ^ t + q * P)) ?_ ?_ ?_ ?_
              · intro n hn; rw [Finset.mem_Ico] at hn; exact Finset.mem_range.mpr (by omega)
              · intro n₁ hn₁ n₂ hn₂ heq; rw [Finset.mem_Ico] at hn₁ hn₂; omega
              · intro r hr; rw [Finset.mem_range] at hr
                exact ⟨2 ^ t + q * P + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro n hn; rw [Finset.mem_Ico] at hn; congr 1; omega
            rw [hpiece, hg_shift]; push_cast; ring
        exact hblock Q
    _ ≤ (1 / (2 : ℝ) ^ t) * ((2 * ((2 : ℝ) ^ t / (P : ℝ))) * ∑ r ∈ Finset.range P, g r) := by
        gcongr; exact Finset.sum_nonneg fun _ _ => hg_nn _
    _ = 2 * ((1 / (P : ℝ)) * ∑ r ∈ Finset.range P, g r) := by
        have h2t : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
        field_simp [h2t.ne']

/-- Dyadic layer-cake bound: under `HasTernaryWeakL2Tail` with constant `C`,
`(1 / 3^k) ∑_{y : ZMod (3^k)} (min (ρ_k(y)) (2^(2r)))^2 ≤ 1 + 8 * C * r`. -/
private lemma truncated_second_moment_le {C : ℝ} (hC : 0 < C)
    (htail : ∀ k : ℕ, 1 ≤ k → ∀ t : ℝ, 0 < t →
      (1 / (3 : ℝ) ^ k) *
        (((Finset.univ : Finset (ZMod (3 ^ k))).filter (fun y => t < syrDensityMod k y)).card : ℝ) ≤
        C / t ^ 2)
    {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    (1 / (3 : ℝ) ^ k) * ∑ y : ZMod (3 ^ k), (min (syrDensityMod k y) ((2 : ℝ) ^ (2 * r))) ^ 2 ≤
      1 + 8 * C * (r : ℝ) := by
  have hpt : ∀ y : ZMod (3 ^ k),
      (min (syrDensityMod k y) ((2 : ℝ) ^ (2 * r))) ^ 2 ≤
        1 + ∑ j ∈ Finset.range (2 * r),
          if (2 : ℝ) ^ j < syrDensityMod k y then ((2 : ℝ) ^ (j + 1)) ^ 2 else 0 := by
    intro y
    set u := min (syrDensityMod k y) ((2 : ℝ) ^ (2 * r))
    have hu_nn : 0 ≤ u := le_min (syrDensityMod_nonneg k y) (by positivity)
    by_cases hu1 : u ≤ 1
    · have hu2 : u ^ 2 ≤ 1 := by nlinarith
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (2 * r),
          if (2 : ℝ) ^ j < syrDensityMod k y then ((2 : ℝ) ^ (j + 1)) ^ 2 else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      linarith
    · push Not at hu1
      -- Pick the largest `j < 2 * r` with `2 ^ j < u`!
      have h1_lt : (2 : ℝ) ^ 0 < u := by simpa using hu1
      have hle_top : u ≤ (2 : ℝ) ^ (2 * r) := min_le_right _ _
      have hex : ∃ j < 2 * r, (2 : ℝ) ^ j < u ∧ u ≤ (2 : ℝ) ^ (j + 1) := by
        have hstrong : ∀ m : ℕ, (1 : ℝ) < u → u ≤ (2 : ℝ) ^ m →
            ∃ j < m, (2 : ℝ) ^ j < u ∧ u ≤ (2 : ℝ) ^ (j + 1) := by
          intro m; induction m with
          | zero => intro h1 h2; norm_num at h2; linarith
          | succ m ihm =>
            intro h1 h2
            by_cases hle : u ≤ (2 : ℝ) ^ m
            · obtain ⟨j, hjm, hj1, hj2⟩ := ihm h1 hle
              exact ⟨j, by omega, hj1, hj2⟩
            · push Not at hle
              exact ⟨m, Nat.lt_succ_self m, hle, h2⟩
        exact hstrong (2 * r) hu1 hle_top
      obtain ⟨j₀, hj₀_lt, hj₀_lo, hj₀_hi⟩ := hex
      have hρ_gt : (2 : ℝ) ^ j₀ < syrDensityMod k y := lt_of_lt_of_le hj₀_lo (min_le_left _ _)
      have hsingle : ((2 : ℝ) ^ (j₀ + 1)) ^ 2 ≤
          ∑ j ∈ Finset.range (2 * r),
            if (2 : ℝ) ^ j < syrDensityMod k y then ((2 : ℝ) ^ (j + 1)) ^ 2 else 0 := by
        have := Finset.single_le_sum (s := Finset.range (2 * r))
          (f := fun j => if (2 : ℝ) ^ j < syrDensityMod k y then ((2 : ℝ) ^ (j + 1)) ^ 2 else 0)
          (fun _ _ => by split_ifs <;> positivity) (Finset.mem_range.mpr hj₀_lt)
        simpa [hρ_gt] using this
      have hu2 : u ^ 2 ≤ ((2 : ℝ) ^ (j₀ + 1)) ^ 2 := pow_le_pow_left₀ hu_nn hj₀_hi 2
      linarith
  calc (1 / (3 : ℝ) ^ k) * ∑ y : ZMod (3 ^ k), (min (syrDensityMod k y) ((2 : ℝ) ^ (2 * r))) ^ 2
      ≤ (1 / (3 : ℝ) ^ k) * ∑ y : ZMod (3 ^ k),
          (1 + ∑ j ∈ Finset.range (2 * r),
            if (2 : ℝ) ^ j < syrDensityMod k y then ((2 : ℝ) ^ (j + 1)) ^ 2 else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hpt y) (by positivity)
    _ = 1 + ∑ j ∈ Finset.range (2 * r),
          ((1 / (3 : ℝ) ^ k) *
            (((Finset.univ : Finset (ZMod (3 ^ k))).filter (fun y => (2 : ℝ) ^ j < syrDensityMod k y)).card : ℝ)) *
          ((2 : ℝ) ^ (j + 1)) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat, mul_one, mul_add, one_div_mul_cancel (by positivity), Finset.sum_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 1 + ∑ _j ∈ Finset.range (2 * r), (4 * C) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
        have htj := htail k hk ((2 : ℝ) ^ j) (by positivity)
        calc ((1 / (3 : ℝ) ^ k) *
              (((Finset.univ : Finset (ZMod (3 ^ k))).filter (fun y => (2 : ℝ) ^ j < syrDensityMod k y)).card : ℝ)) *
              ((2 : ℝ) ^ (j + 1)) ^ 2
            ≤ (C / ((2 : ℝ) ^ j) ^ 2) * ((2 : ℝ) ^ (j + 1)) ^ 2 :=
              mul_le_mul_of_nonneg_right htj (by positivity)
          _ = 4 * C := by
              have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
              rw [pow_succ]; field_simp [h2j]; ring
    _ = 1 + 8 * C * (r : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- Fine-scale `L^1` density increment bound directly from Wave 6B's `tao_prop_1_14 2`:
`(1 / 3^(m + d)) ∑_{z : ZMod (3^(m + d))} |ρ_{m + d}(z) - ρ_m(z.val)| ≤ C_tao / m^2`. -/
private lemma tao_density_diff_avg_le :
    ∃ C_tao : ℝ, 0 < C_tao ∧ ∀ m d : ℕ, 1 ≤ m →
      (1 / (3 : ℝ) ^ (m + d)) *
        ∑ z : ZMod (3 ^ (m + d)), |syrDensityMod (m + d) z - syrDensity m z.val| ≤
        C_tao / (m : ℝ) ^ 2 := by
  obtain ⟨C, hC, htao⟩ := Collatz.Wave6.FineScale.tao_prop_1_14 2 (by norm_num)
  refine ⟨C, hC, fun m d hm => ?_⟩
  have h1 := htao m d hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpow_eq : (m : ℝ) ^ (-2 : ℝ) = 1 / (m : ℝ) ^ 2 := by
    rw [Real.rpow_neg hm_pos.le, ← Real.rpow_natCast, one_div]; norm_num
  have hsum_eq : (1 / (3 : ℝ) ^ (m + d)) *
      ∑ z : ZMod (3 ^ (m + d)), |syrDensityMod (m + d) z - syrDensity m z.val| =
      ∑ z : ZMod (3 ^ (m + d)),
        |Collatz.Theory.syrLaw (m + d) z -
          Collatz.Theory.syrLaw m (Collatz.Wave6.FineScale.coarseProj m d z) / (3 : ℝ) ^ d| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hcp : Collatz.Wave6.FineScale.coarseProj m d z = (z.val : ZMod (3 ^ m)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      exact map_natCast (Collatz.Wave6.FineScale.coarseProj m d) z.val
    rw [hcp]
    unfold syrDensity syrDensityMod
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ (m + d) := by positivity
    rw [← abs_of_pos (one_div_pos.mpr h3pos), ← abs_mul]
    congr 1
    rw [pow_add]
    have h3m : (3 : ℝ) ^ m ≠ 0 := by positivity
    have h3d : (3 : ℝ) ^ d ≠ 0 := by positivity
    field_simp [h3m, h3d]
  rw [hsum_eq]
  calc _ ≤ C * (m : ℝ) ^ (-2 : ℝ) := h1
    _ = C / (m : ℝ) ^ 2 := by rw [hpow_eq]; ring

/-- Average of `1_{m % 3 = 2} * H((2*m - 1)/3)` over `m < 3^(k + 1)` equals
`(1 / 3) * (1 / 3^k) * ∑_{z : ZMod (3^k)} H(z.val)` whenever `H` is `3^k`-periodic. -/
private lemma avg_odd_preimage_mod_pow_three {k : ℕ} (H : ℕ → ℝ)
    (hper : ∀ u c, H (u + c * 3 ^ k) = H u) :
    (1 / ((3 ^ (k + 1) : ℕ) : ℝ)) *
        ∑ m ∈ Finset.range (3 ^ (k + 1)), (if m % 3 = 2 then H ((2 * m - 1) / 3) else 0) =
      (1 / 3 : ℝ) * ((1 / (3 : ℝ) ^ k) * ∑ z : ZMod (3 ^ k), H z.val) := by
  have hsum : ∑ m ∈ Finset.range (3 ^ (k + 1)), (if m % 3 = 2 then H ((2 * m - 1) / 3) else 0) =
      ∑ z : ZMod (3 ^ k), H z.val := by
    rw [← Finset.sum_filter]
    have hcop : Nat.Coprime 2 (3 ^ k) := Nat.Coprime.pow_right k (by decide : Nat.Coprime 2 3)
    let u2 : (ZMod (3 ^ k))ˣ := ZMod.unitOfCoprime 2 hcop
    refine Finset.sum_bij (fun m _ => (((2 * m - 1) / 3 : ℕ) : ZMod (3 ^ k))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
      have hm1_eq : 3 * ((2 * m₁ - 1) / 3) + 1 = 2 * m₁ := by omega
      have hm2_eq : 3 * ((2 * m₂ - 1) / 3) + 1 = 2 * m₂ := by omega
      set j₁ := m₁ / 3
      set j₂ := m₂ / 3
      have hj1_lt : j₁ < 3 ^ k := by dsimp only [j₁]; rw [pow_succ'] at hm₁; omega
      have hj2_lt : j₂ < 3 ^ k := by dsimp only [j₂]; rw [pow_succ'] at hm₂; omega
      have hu1 : (2 * m₁ - 1) / 3 = 2 * j₁ + 1 := by dsimp only [j₁]; omega
      have hu2 : (2 * m₂ - 1) / 3 = 2 * j₂ + 1 := by dsimp only [j₂]; omega
      rw [hu1, hu2] at heq
      push_cast at heq
      have h2j : (2 : ZMod (3 ^ k)) * (j₁ : ZMod (3 ^ k)) = (2 : ZMod (3 ^ k)) * (j₂ : ZMod (3 ^ k)) :=
        add_right_cancel heq
      have hinv := two_mul_invTwoMod3 k
      have hj_eq : (j₁ : ZMod (3 ^ k)) = (j₂ : ZMod (3 ^ k)) := by
        calc (j₁ : ZMod (3 ^ k)) = (invTwoMod3 k * 2) * (j₁ : ZMod (3 ^ k)) := by
              rw [mul_comm (invTwoMod3 k) 2, hinv, one_mul]
          _ = invTwoMod3 k * (2 * (j₁ : ZMod (3 ^ k))) := by ring
          _ = invTwoMod3 k * (2 * (j₂ : ZMod (3 ^ k))) := by rw [h2j]
          _ = (j₂ : ZMod (3 ^ k)) := by rw [← mul_assoc, mul_comm (invTwoMod3 k) 2, hinv, one_mul]
      have hval := congrArg ZMod.val hj_eq
      rw [ZMod.val_natCast_of_lt hj1_lt, ZMod.val_natCast_of_lt hj2_lt] at hval
      omega
    · intro z _
      set jz : ZMod (3 ^ k) := invTwoMod3 k * (z - 1)
      set m := 3 * jz.val + 2
      have hm_lt : m < 3 ^ (k + 1) := by
        dsimp only [m]; rw [pow_succ']; have := ZMod.val_lt jz; omega
      refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, by dsimp only [m]; omega⟩, ?_⟩
      have hu : (2 * m - 1) / 3 = 2 * jz.val + 1 := by dsimp only [m]; omega
      rw [hu]; push_cast; rw [ZMod.natCast_zmod_val]
      dsimp only [jz]
      rw [← mul_assoc, two_mul_invTwoMod3, one_mul, sub_add_cancel]
    · intro m _
      have hmod : ∀ u : ℕ, H u = H ((u : ZMod (3 ^ k)).val) := by
        intro u
        have hv : (u : ZMod (3 ^ k)).val = u % 3 ^ k := ZMod.val_natCast (n := 3 ^ k) u
        rw [hv]
        conv_lhs => rw [← Nat.div_add_mod u (3 ^ k), add_comm, mul_comm]
        exact hper (u % 3 ^ k) (u / 3 ^ k)
      exact hmod _
  rw [hsum]; push_cast; rw [pow_succ']; ring

/-- Average of `H(2 * m)` over `m < 3^k` equals `(1 / 3^k) ∑_{z : ZMod (3^k)} H(z.val)` whenever `H` is `3^k`-periodic. -/
private lemma avg_even_preimage_mod_pow_three {k : ℕ} (H : ℕ → ℝ)
    (hper : ∀ u c, H (u + c * 3 ^ k) = H u) :
    (1 / ((3 ^ k : ℕ) : ℝ)) * ∑ m ∈ Finset.range (3 ^ k), H (2 * m) =
      (1 / (3 : ℝ) ^ k) * ∑ z : ZMod (3 ^ k), H z.val := by
  have hsum : ∑ m ∈ Finset.range (3 ^ k), H (2 * m) = ∑ z : ZMod (3 ^ k), H z.val := by
    refine Finset.sum_bij (fun m _ => ((2 * m : ℕ) : ZMod (3 ^ k))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_range] at hm₁ hm₂
      push_cast at heq
      have hinv := two_mul_invTwoMod3 k
      have hm_eq : (m₁ : ZMod (3 ^ k)) = (m₂ : ZMod (3 ^ k)) := by
        calc (m₁ : ZMod (3 ^ k)) = (invTwoMod3 k * 2) * (m₁ : ZMod (3 ^ k)) := by
              rw [mul_comm (invTwoMod3 k) 2, hinv, one_mul]
          _ = invTwoMod3 k * (2 * (m₁ : ZMod (3 ^ k))) := by ring
          _ = invTwoMod3 k * (2 * (m₂ : ZMod (3 ^ k))) := by rw [heq]
          _ = (m₂ : ZMod (3 ^ k)) := by rw [← mul_assoc, mul_comm (invTwoMod3 k) 2, hinv, one_mul]
      have hval := congrArg ZMod.val hm_eq
      rwa [ZMod.val_natCast_of_lt hm₁, ZMod.val_natCast_of_lt hm₂] at hval
    · intro z _
      set mz : ZMod (3 ^ k) := invTwoMod3 k * z
      refine ⟨mz.val, Finset.mem_range.mpr (ZMod.val_lt mz), ?_⟩
      push_cast; rw [ZMod.natCast_zmod_val]
      dsimp only [mz]; rw [← mul_assoc, two_mul_invTwoMod3, one_mul]
    · intro m _
      have hmod : ∀ u : ℕ, H u = H ((u : ZMod (3 ^ k)).val) := by
        intro u
        have hv : (u : ZMod (3 ^ k)).val = u % 3 ^ k := ZMod.val_natCast (n := 3 ^ k) u
        rw [hv]
        conv_lhs => rw [← Nat.div_add_mod u (3 ^ k), add_comm, mul_comm]
        exact hper (u % 3 ^ k) (u / 3 ^ k)
      exact hmod _
  rw [hsum]; push_cast; rfl

/-- Under `HasTernaryWeakL2Tail`, `truncCap` has finite `energyENN b truncCap < ⊤` for EVERY `b > 2`! -/
private lemma truncCap_energy_lt_top (htail : HasTernaryWeakL2Tail) {b : ℝ} (hb : 2 < b) :
    energyENN b truncCap < ⊤ := by
  obtain ⟨C, hC_pos, hC_tail⟩ := htail
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lo : (693 / 1000 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  -- Bound each shell `I_r = [2^(2^r), 2^(2^(r+1)))` for `r ≥ 4` by `C_b * (r : ℝ)^(1 - b)`!
  set C_b : ℝ := 4 * (1 + 8 * C) * (1 / (4 : ℝ)) ^ (-b)
  have hCb_pos : 0 < C_b := by dsimp only [C_b]; positivity
  have hshell_bd : ∀ r : ℕ, 4 ≤ r →
      ∑ n ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1))), energyTerm b truncCap n ≤
        ENNReal.ofReal (C_b * (r : ℝ) ^ (1 - b)) := by
    intro r hr
    set k := 2 ^ (r - 2)
    have hk1 : 1 ≤ k := Nat.one_le_pow _ _ (by decide)
    have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have h3k_le : 3 ^ k ≤ 2 ^ (2 ^ r) := by
      have h1 : 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) k
      have h2 : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      have h2k : 2 * k ≤ 2 ^ r := by
        dsimp only [k]; rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact (h1.trans h2.le).trans (Nat.pow_le_pow_right (by decide) h2k)
    have hterm_le : ∀ n ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1))),
        energyTerm b truncCap n ≤
          ENNReal.ofReal ((((1 / (4 : ℝ)) ^ (-b) * (2 : ℝ) / ((2 : ℝ) ^ r * (r : ℝ) ^ b))) *
            ((1 / (n : ℝ)) * (min (syrDensity k n) ((2 : ℝ) ^ (2 * r))) ^ 2)) := by
      intro n hn
      have hr_eq : shellIdx n = r := shellIdx_eq_of_mem_Ico hn
      rw [Finset.mem_Ico] at hn
      have hn16 : 16 ≤ n := by
        have h1 : 16 ≤ 2 ^ (2 ^ 4) := by decide
        have h2 : 2 ^ (2 ^ 4) ≤ 2 ^ (2 ^ r) :=
          Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hr)
        omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hlogn_ge : (2 : ℝ) ^ r / 2 ≤ Real.log (n : ℝ) := by
        have h1 : (2 : ℝ) ^ (2 ^ r) ≤ (n : ℝ) := by exact_mod_cast hn.1
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_pow] at h2; push_cast at h2; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ r by positivity]
      have hlln_ge : (r : ℝ) / 4 ≤ Real.log (Real.log (n : ℝ)) := by
        have h1 : (2 : ℝ) ^ (r - 1) ≤ Real.log (n : ℝ) := by
          have : (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ r / 2 := by
            rw [show (2 : ℝ) ^ r = (2 : ℝ) ^ (r - 1) * 2 by rw [← pow_succ, show r - 1 + 1 = r by omega]]
            ring
          linarith
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_pow] at h2
        have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        rw [hr1] at h2
        have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        nlinarith
      have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
      have hW_eq : truncCap n = min (syrDensity k n) ((2 : ℝ) ^ (2 * r)) / (n : ℝ) := by
        unfold truncCap
        simp only [show n ≠ 0 by omega, show ¬ n < 16 by omega, ↓reduceIte, hr_eq]; rfl
      unfold energyTerm
      simp only [hn16, ↓reduceIte]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hW_eq, abs_of_nonneg (div_nonneg (le_min (syrDensity_nonneg _ _) (by positivity)) hn_pos.le), div_pow]
      have hnum : (n : ℝ) * ((min (syrDensity k n) ((2 : ℝ) ^ (2 * r))) ^ 2 / (n : ℝ) ^ 2) =
          (1 / (n : ℝ)) * (min (syrDensity k n) ((2 : ℝ) ^ (2 * r))) ^ 2 := by
        field_simp [hn_pos.ne']
      rw [hnum]
      have hden_ge : ((2 : ℝ) ^ r / 2) * ((1 / 4 : ℝ) ^ b * (r : ℝ) ^ b) ≤
          Real.log (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ b := by
        have hb0 : 0 ≤ b := by linarith
        have hpow_ge : ((r : ℝ) / 4) ^ b ≤ (Real.log (Real.log (n : ℝ))) ^ b :=
          Real.rpow_le_rpow (by positivity) hlln_ge hb0
        rw [show (r : ℝ) / 4 = (1 / 4 : ℝ) * (r : ℝ) by ring,
          Real.mul_rpow (by norm_num) hrpos.le] at hpow_ge
        exact mul_le_mul hlogn_ge hpow_ge (by positivity) (by linarith [show (0 : ℝ) < (2 : ℝ) ^ r / 2 by positivity])
      have hden_inv : 1 / (Real.log (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ b) ≤
          (1 / 4 : ℝ) ^ (-b) * 2 / ((2 : ℝ) ^ r * (r : ℝ) ^ b) := by
        calc 1 / (Real.log (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ b)
            ≤ 1 / (((2 : ℝ) ^ r / 2) * ((1 / 4 : ℝ) ^ b * (r : ℝ) ^ b)) :=
              one_div_le_one_div_of_le (by positivity) hden_ge
          _ = (1 / 4 : ℝ) ^ (-b) * 2 / ((2 : ℝ) ^ r * (r : ℝ) ^ b) := by
              rw [Real.rpow_neg (by norm_num)]
              have h1 : (1 / 4 : ℝ) ^ b ≠ 0 := by positivity
              have h2 : (2 : ℝ) ^ r ≠ 0 := by positivity
              have h3 : (r : ℝ) ^ b ≠ 0 := by positivity
              field_simp [h1, h2, h3]
      calc (1 / (n : ℝ)) * (min (syrDensity k n) ((2 : ℝ) ^ (2 * r))) ^ 2 /
            (Real.log (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ b)
          = (1 / (Real.log (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ b)) *
              ((1 / (n : ℝ)) * (min (syrDensity k n) ((2 : ℝ) ^ (2 * r))) ^ 2) := by ring
        _ ≤ ((1 / 4 : ℝ) ^ (-b) * 2 / ((2 : ℝ) ^ r * (r : ℝ) ^ b)) *
              ((1 / (n : ℝ)) * (min (syrDensity k n) ((2 : ℝ) ^ (2 * r))) ^ 2) :=
            mul_le_mul_of_nonneg_right hden_inv (by positivity)
    have hdyad := dyadic_periodic_weighted_sum_le (N := 2 ^ r) (P := 3 ^ k)
      (g := fun n => (min (syrDensity k n) ((2 : ℝ) ^ (2 * r))) ^ 2)
      (Nat.one_le_pow _ _ (by decide)) h3k_le
      (fun _ => sq_nonneg _)
      (fun n => by rw [show n + 3 ^ k = n + 1 * 3 ^ k by omega, syrDensity_add_pow_three])
    have havg : (1 / ((3 ^ k : ℕ) : ℝ)) * ∑ s ∈ Finset.range (3 ^ k), (min (syrDensity k s) ((2 : ℝ) ^ (2 * r))) ^ 2 ≤
        1 + 8 * C * (r : ℝ) := by
      have hbij : ∑ s ∈ Finset.range (3 ^ k), (min (syrDensity k s) ((2 : ℝ) ^ (2 * r))) ^ 2 =
          ∑ y : ZMod (3 ^ k), (min (syrDensityMod k y) ((2 : ℝ) ^ (2 * r))) ^ 2 := by
        refine Finset.sum_bij (fun s _ => (s : ZMod (3 ^ k))) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro s₁ hs₁ s₂ hs₂ heq
          rw [Finset.mem_range] at hs₁ hs₂
          have h1 := congrArg ZMod.val heq
          rwa [ZMod.val_natCast_of_lt hs₁, ZMod.val_natCast_of_lt hs₂] at h1
        · intro y _; exact ⟨y.val, Finset.mem_range.mpr (ZMod.val_lt y), ZMod.natCast_zmod_val y⟩
        · intro s _; rfl
      rw [hbij]; push_cast
      exact truncated_second_moment_le hC_pos hC_tail hk1 r
    have h2r_eq : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
    calc ∑ n ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1))), energyTerm b truncCap n
        ≤ ∑ n ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1))),
            ENNReal.ofReal ((((1 / (4 : ℝ)) ^ (-b) * 2 / ((2 : ℝ) ^ r * (r : ℝ) ^ b))) *
              ((1 / (n : ℝ)) * (min (syrDensity k n) ((2 : ℝ) ^ (2 * r))) ^ 2)) :=
          Finset.sum_le_sum hterm_le
      _ = ENNReal.ofReal ((((1 / (4 : ℝ)) ^ (-b) * 2 / ((2 : ℝ) ^ r * (r : ℝ) ^ b))) *
            ∑ n ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 * 2 ^ r)),
              (1 / (n : ℝ)) * (min (syrDensity k n) ((2 : ℝ) ^ (2 * r))) ^ 2) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.mul_sum, h2r_eq]
      _ ≤ ENNReal.ofReal ((((1 / (4 : ℝ)) ^ (-b) * 2 / ((2 : ℝ) ^ r * (r : ℝ) ^ b))) *
            (2 * ((2 ^ r : ℕ) : ℝ) * (1 + 8 * C * (r : ℝ)))) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
          exact hdyad.trans (mul_le_mul_of_nonneg_left havg (by positivity))
      _ ≤ ENNReal.ofReal (C_b * (r : ℝ) ^ (1 - b)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1r : 1 + 8 * C * (r : ℝ) ≤ (1 + 8 * C) * (r : ℝ) := by
            have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
            nlinarith
          have h2r_ne : (2 : ℝ) ^ r ≠ 0 := by positivity
          have hrb_ne : (r : ℝ) ^ b ≠ 0 := by positivity
          have hrpow : (r : ℝ) / (r : ℝ) ^ b = (r : ℝ) ^ (1 - b) := by
            rw [Real.rpow_sub hrpos, Real.rpow_one]
          push_cast
          calc ((1 / 4 : ℝ) ^ (-b) * 2 / ((2 : ℝ) ^ r * (r : ℝ) ^ b)) * (2 * (2 : ℝ) ^ r * (1 + 8 * C * (r : ℝ)))
              ≤ ((1 / 4 : ℝ) ^ (-b) * 2 / ((2 : ℝ) ^ r * (r : ℝ) ^ b)) * (2 * (2 : ℝ) ^ r * ((1 + 8 * C) * (r : ℝ))) := by
                gcongr
            _ = (4 * (1 + 8 * C) * (1 / 4 : ℝ) ^ (-b)) * ((r : ℝ) / (r : ℝ) ^ b) := by
                field_simp [h2r_ne, hrb_ne]; ring
            _ = C_b * (r : ℝ) ^ (1 - b) := by rw [hrpow]
  -- Partition `ℕ` into `[0, 2^16)` and the shells `I_r` (`r ≥ 4`)!
  have hpart_le : energyENN b truncCap ≤
      (∑ n ∈ Finset.range (2 ^ 16), energyTerm b truncCap n) +
      ∑' r : ℕ, ENNReal.ofReal (C_b * ((r + 4 : ℕ) : ℝ) ^ (1 - b)) := by
    unfold energyENN
    have hcover : ∀ n : ℕ, energyTerm b truncCap n ≤
        (if n < 2 ^ 16 then energyTerm b truncCap n else 0) +
        ∑' r : ℕ, if n ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ (r + 4))) ((2 : ℕ) ^ (2 ^ (r + 5))) then
          energyTerm b truncCap n else 0 := by
      intro n
      by_cases hlt : n < 2 ^ 16
      · simp only [hlt, ↓reduceIte]; exact le_add_right le_rfl
      · simp only [hlt, ↓reduceIte, zero_add]
        have hn16 : 2 ^ 16 ≤ n := by omega
        set r0 := shellIdx n
        have hr0_ge4 : 4 ≤ r0 := by
          have hlog1 : 16 ≤ Nat.log 2 n :=
            (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hn16
          exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hlog1
        have hmem : n ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r0)) ((2 : ℕ) ^ (2 ^ (r0 + 1))) := by
          rw [Finset.mem_Ico]
          have hlog_ge : 2 ^ r0 ≤ Nat.log 2 n :=
            Nat.pow_log_le_self 2 (by
              have : 16 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hn16
              omega)
          have hlog_lt : Nat.log 2 n < 2 ^ (r0 + 1) := Nat.lt_pow_succ_log_self (by decide) _
          exact ⟨(Nat.le_log_iff_pow_le (by decide) (by omega)).mp hlog_ge,
            (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mp hlog_lt⟩
        refine le_trans ?_ (le_tsum (fun r => if n ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ (r + 4))) ((2 : ℕ) ^ (2 ^ (r + 5))) then energyTerm b truncCap n else 0) (r0 - 4))
        rw [show r0 - 4 + 4 = r0 by omega, show r0 - 4 + 5 = r0 + 1 by omega]
        simp [hmem]
    calc ∑' n : ℕ, energyTerm b truncCap n
        ≤ ∑' n : ℕ, ((if n < 2 ^ 16 then energyTerm b truncCap n else 0) +
            ∑' r : ℕ, if n ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ (r + 4))) ((2 : ℕ) ^ (2 ^ (r + 5))) then
              energyTerm b truncCap n else 0) := tsum_le_tsum hcover
      _ = (∑' n : ℕ, if n < 2 ^ 16 then energyTerm b truncCap n else 0) +
            ∑' r : ℕ, ∑' n : ℕ, if n ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ (r + 4))) ((2 : ℕ) ^ (2 ^ (r + 5))) then
              energyTerm b truncCap n else 0 := by rw [tsum_add, tsum_comm]
      _ ≤ (∑ n ∈ Finset.range (2 ^ 16), energyTerm b truncCap n) +
            ∑' r : ℕ, ENNReal.ofReal (C_b * ((r + 4 : ℕ) : ℝ) ^ (1 - b)) := by
          refine add_le_add ?_ (tsum_le_tsum fun r => ?_)
          · rw [tsum_eq_sum (s := Finset.range (2 ^ 16)) (fun n hn => by simp only [Finset.mem_range.not.mp hn, ↓reduceIte])]
            exact le_of_eq (Finset.sum_congr rfl fun n hn => by simp only [Finset.mem_range.mp hn, ↓reduceIte])
          · rw [tsum_eq_sum (s := Finset.Ico ((2 : ℕ) ^ (2 ^ (r + 4))) ((2 : ℕ) ^ (2 ^ (r + 5))))
              (fun n hn => by simp [hn])]
            have heq : ∑ n ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ (r + 4))) ((2 : ℕ) ^ (2 ^ (r + 5))),
                (if n ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ (r + 4))) ((2 : ℕ) ^ (2 ^ (r + 5))) then
                  energyTerm b truncCap n else 0) =
                ∑ n ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ (r + 4))) ((2 : ℕ) ^ (2 ^ (r + 5))),
                  energyTerm b truncCap n := Finset.sum_congr rfl fun n hn => by simp [hn]
            rw [heq]
            exact hshell_bd (r + 4) (by omega)
  -- Both parts on the RHS are `< ⊤` (`p`-series `b - 1 > 1` converges)!
  have hhead_lt : (∑ n ∈ Finset.range (2 ^ 16), energyTerm b truncCap n) < ⊤ :=
    ENNReal.sum_lt_top.mpr fun n _ => by unfold energyTerm; split_ifs <;> simp
  have htail_sum : Summable (fun r : ℕ => C_b * ((r + 4 : ℕ) : ℝ) ^ (1 - b)) := by
    have hp : Summable (fun n : ℕ => ((n : ℝ) ^ (b - 1))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    have hshift : Summable (fun r : ℕ => (((r + 4 : ℕ) : ℝ) ^ (b - 1))⁻¹) :=
      (summable_nat_add_iff 4).mpr hp
    refine (hshift.mul_left C_b).congr fun r => ?_
    rw [← Real.rpow_neg (Nat.cast_nonneg _), show -(b - 1) = 1 - b by ring]
  have htail_lt : (∑' r : ℕ, ENNReal.ofReal (C_b * ((r + 4 : ℕ) : ℝ) ^ (1 - b))) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) htail_sum]
    exact ENNReal.ofReal_lt_top
  exact lt_of_le_of_lt hpart_le (ENNReal.add_lt_top.mpr ⟨hhead_lt, htail_lt⟩)

/-- Under `HasTernaryWeakL2Tail`, the positive conservation defect `defPlus truncCap` is `Summable`! -/
private lemma truncCap_defPlus_summable (htail : HasTernaryWeakL2Tail) :
    Summable (defPlus truncCap) := by
  obtain ⟨C, hC_pos, hC_tail⟩ := htail
  obtain ⟨C_tao, hCtao_pos, htao⟩ := tao_density_diff_avg_le
  -- Bound `∑_{m ∈ I_r} defPlus truncCap m ≤ D₀ * (1 / 2)^r` for ALL `r ≥ 4`!
  set D₀ : ℝ := 200 * (C + C_tao)
  have hD₀_pos : 0 < D₀ := by dsimp only [D₀]; positivity
  have hshell_def : ∀ r ≥ 4,
      ∑ m ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1))), defPlus truncCap m ≤
        D₀ * (1 / 2 : ℝ) ^ r := by
    intro r hr
    set k := 2 ^ (r - 2)
    set k_prev := 2 ^ (r - 3)
    set L : ℝ := (2 : ℝ) ^ (2 * r)
    set L_prev : ℝ := (2 : ℝ) ^ (2 * (r - 1))
    have hk_ge4 : 4 ≤ k := by
      dsimp only [k]; calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (r - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hkprev_ge2 : 2 ≤ k_prev := by
      dsimp only [k_prev]; calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (r - 3) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2r_eq : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
    -- Pointwise decomposition of `defPlus truncCap m` on `I_r` into 6 periodic pieces!
    set g1 : ℕ → ℝ := fun m => if L < syrDensity k (2 * m) then L else 0
    set g2 : ℕ → ℝ := fun m => if m % 3 = 2 ∧ L < syrDensity (k - 1) ((2 * m - 1) / 3) then L else 0
    set g3 : ℕ → ℝ := fun m =>
      if m % 3 = 2 then (3 / 2 : ℝ) * |syrDensity k ((2 * m - 1) / 3) - syrDensity (k - 1) ((2 * m - 1) / 3)| else 0
    set g4 : ℕ → ℝ := fun m =>
      (1 / 2 : ℝ) * |syrDensity (2 * k) (2 * m) - syrDensity k (2 * m)|
    set g5 : ℕ → ℝ := fun m =>
      if m % 3 = 2 ∧ L_prev < syrDensity (k - 1) ((2 * m - 1) / 3) then (3 / 2 : ℝ) * L else 0
    set g6 : ℕ → ℝ := fun m =>
      if m % 3 = 2 then (3 / 2 : ℝ) * |syrDensity (k - 1) ((2 * m - 1) / 3) - syrDensity k_prev ((2 * m - 1) / 3)| else 0
    have hpt : ∀ m ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1))),
        defPlus truncCap m ≤
          (1 / (m : ℝ)) * (g1 m + g2 m + g3 m) +
          (if 2 ^ (2 ^ (r + 1) - 1) ≤ m then (1 / (m : ℝ)) * g4 m else 0) +
          (if m < 2 ^ (2 ^ r + 1) then (1 / (m : ℝ)) * (g5 m + g6 m) else 0) := by
      intro m hm
      have hrm : shellIdx m = r := shellIdx_eq_of_mem_Ico hm
      rw [Finset.mem_Ico] at hm
      have hm16 : 16 ≤ m := by
        have h1 : 16 ≤ 2 ^ (2 ^ 4) := by decide
        have h2 : 2 ^ (2 ^ 4) ≤ 2 ^ (2 ^ r) :=
          Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hr)
        omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hWm : truncCap m = min (syrDensity k m) L / (m : ℝ) := by
        unfold truncCap
        simp only [show m ≠ 0 by omega, show ¬ m < 16 by omega, ↓reduceIte, hrm]; rfl
      -- Shortcut identity `syrDensity k m = (1/2) * ρ_k(2m) + 1_{m % 3 = 2} * (3/2) * ρ_{k-1}((2m-1)/3)`:
      have hshort : syrDensity k m =
          (1 / 2 : ℝ) * syrDensity k (2 * m) +
          if m % 3 = 2 then (3 / 2 : ℝ) * syrDensity (k - 1) ((2 * m - 1) / 3) else 0 := by
        have h := syrDensity_shortcut_step (k - 1) m
        rwa [show k - 1 + 1 = k by omega] at h
      -- Lower bound on even child `truncCap (2 * m)`:
      have heven : ((1 / 2 : ℝ) * min (syrDensity k (2 * m)) L -
          if 2 ^ (2 ^ (r + 1) - 1) ≤ m then g4 m else 0) / (m : ℝ) ≤ truncCap (2 * m) := by
        have h2m16 : 16 ≤ 2 * m := by omega
        by_cases hhi : 2 ^ (2 ^ (r + 1) - 1) ≤ m
        · -- `2 * m ∈ I_{r + 1}`!
          have h2m_mem : 2 * m ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ (r + 1))) ((2 : ℕ) ^ (2 ^ (r + 2))) := by
            rw [Finset.mem_Ico]
            have hpow_hi : 2 * 2 ^ (2 ^ (r + 1) - 1) = 2 ^ (2 ^ (r + 1)) := by
              rw [← pow_succ', show 2 ^ (r + 1) - 1 + 1 = 2 ^ (r + 1) by
                have : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by decide); omega]
            have hpow_top : 2 * 2 ^ (2 ^ (r + 1)) ≤ 2 ^ (2 ^ (r + 2)) := by
              rw [← pow_succ']
              refine Nat.pow_le_pow_right (by decide) ?_
              have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
              have : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by decide)
              omega
            omega
          have hr2m : shellIdx (2 * m) = r + 1 := shellIdx_eq_of_mem_Ico h2m_mem
          have hW2m : truncCap (2 * m) = min (syrDensity (2 * k) (2 * m)) ((2 : ℝ) ^ (2 * (r + 1))) / ((2 * m : ℕ) : ℝ) := by
            unfold truncCap
            simp only [show 2 * m ≠ 0 by omega, show ¬ 2 * m < 16 by omega, ↓reduceIte, hr2m]
            rw [show 2 ^ (r + 1 - 2) = 2 * k by dsimp only [k]; rw [← pow_succ', show r - 2 + 1 = r + 1 - 2 by omega]]
          rw [hW2m]; simp only [hhi, ↓reduceIte]
          have hL_le : L ≤ (2 : ℝ) ^ (2 * (r + 1)) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hmin_diff : min (syrDensity k (2 * m)) L - min (syrDensity (2 * k) (2 * m)) ((2 : ℝ) ^ (2 * (r + 1))) ≤
              |syrDensity (2 * k) (2 * m) - syrDensity k (2 * m)| := by
            have h1 : min (syrDensity (2 * k) (2 * m)) L ≤ min (syrDensity (2 * k) (2 * m)) ((2 : ℝ) ^ (2 * (r + 1))) :=
              min_le_min le_rfl hL_le
            have h2 : min (syrDensity k (2 * m)) L - min (syrDensity (2 * k) (2 * m)) L ≤
                |syrDensity (2 * k) (2 * m) - syrDensity k (2 * m)| := by
              rcases min_cases (syrDensity k (2 * m)) L with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
              rcases min_cases (syrDensity (2 * k) (2 * m)) L with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
              rw [ha, hb] <;> linarith [neg_abs_le (syrDensity (2 * k) (2 * m) - syrDensity k (2 * m)),
                le_abs_self (syrDensity (2 * k) (2 * m) - syrDensity k (2 * m))]
            linarith
          dsimp only [g4]; push_cast
          rw [div_le_div_iff₀ hm_pos (by positivity)]
          nlinarith
        · -- `2 * m ∈ I_r`!
          have h2m_mem : 2 * m ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1))) := by
            rw [Finset.mem_Ico]
            have hpow_hi : 2 * 2 ^ (2 ^ (r + 1) - 1) = 2 ^ (2 ^ (r + 1)) := by
              rw [← pow_succ', show 2 ^ (r + 1) - 1 + 1 = 2 ^ (r + 1) by
                have : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by decide); omega]
            omega
          have hr2m : shellIdx (2 * m) = r := shellIdx_eq_of_mem_Ico h2m_mem
          have hW2m : truncCap (2 * m) = min (syrDensity k (2 * m)) L / ((2 * m : ℕ) : ℝ) := by
            unfold truncCap
            simp only [show 2 * m ≠ 0 by omega, show ¬ 2 * m < 16 by omega, ↓reduceIte, hr2m]; rfl
          rw [hW2m]; simp only [hhi, ↓reduceIte, sub_zero]; push_cast; ring_nf; exact le_rfl
      -- Lower bound on odd child `truncCap u` when `m % 3 = 2`:
      have hodd : m % 3 = 2 →
          ((3 / 2 : ℝ) * min (syrDensity (k - 1) ((2 * m - 1) / 3)) L - g3 m -
            if m < 2 ^ (2 ^ r + 1) then g5 m + g6 m else 0) / (m : ℝ) ≤
            truncCap ((2 * m - 1) / 3) := by
        intro hm3
        set u := (2 * m - 1) / 3
        have hu_eq : 3 * u + 1 = 2 * m := by dsimp only [u]; omega
        have hu_ge : 2 ^ (2 ^ (r - 1)) ≤ u := by
          have h1 : 2 ^ (2 ^ (r - 1)) * 2 ≤ 2 ^ (2 ^ r) := by
            rw [← pow_succ]; refine Nat.pow_le_pow_right (by decide) ?_
            have : 2 ^ r = 2 * 2 ^ (r - 1) := by
              rw [← pow_succ', show r - 1 + 1 = r by omega]
            have : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ _ (by decide)
            omega
          omega
        have hu16 : 16 ≤ u := by
          have h1 : 16 ≤ 2 ^ (2 ^ 3) := by decide
          have h2 : 2 ^ (2 ^ 3) ≤ 2 ^ (2 ^ (r - 1)) :=
            Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
          omega
        have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
        have h32_le : (3 / 2 : ℝ) / (m : ℝ) ≤ 1 / (u : ℝ) := by
          rw [div_le_div_iff₀ hm_pos hu_pos]
          have : 3 * (u : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast hu_eq
          linarith
        by_cases hlo : u < 2 ^ (2 ^ r)
        · -- `u ∈ I_{r - 1}` and `m < 2^(2^r + 1)`!
          have hm_small : m < 2 ^ (2 ^ r + 1) := by rw [pow_succ]; omega
          have hu_mem : u ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ (r - 1))) ((2 : ℕ) ^ (2 ^ r)) :=
            Finset.mem_Ico.mpr ⟨hu_ge, hlo⟩
          have hru : shellIdx u = r - 1 := by
            have := shellIdx_eq_of_mem_Ico (r := r - 1) (n := u)
            rw [show r - 1 + 1 = r by omega] at this
            exact this hu_mem
          have hWu : truncCap u = min (syrDensity k_prev u) L_prev / (u : ℝ) := by
            unfold truncCap
            simp only [show u ≠ 0 by omega, show ¬ u < 16 by omega, ↓reduceIte, hru]
            rw [show r - 1 - 2 = r - 3 by omega]
          rw [hWu]; simp only [hm_small, ↓reduceIte]
          have hdiff : min (syrDensity (k - 1) u) L - min (syrDensity k_prev u) L_prev ≤
              (if L_prev < syrDensity (k - 1) u then L else 0) +
              |syrDensity (k - 1) u - syrDensity k_prev u| := by
            have h1 : min (syrDensity (k - 1) u) L - min (syrDensity (k - 1) u) L_prev ≤
                if L_prev < syrDensity (k - 1) u then L else 0 := by
              by_cases h : L_prev < syrDensity (k - 1) u
              · simp only [h, ↓reduceIte]
                linarith [min_le_right (syrDensity (k - 1) u) L,
                  le_min (syrDensity_nonneg (k - 1) u) (show (0 : ℝ) ≤ L_prev by positivity)]
              · simp only [h, ↓reduceIte]
                have hle : syrDensity (k - 1) u ≤ L_prev := not_lt.mp h
                have hL : L_prev ≤ L := pow_le_pow_right₀ (by norm_num) (by omega)
                rw [min_eq_left (hle.trans hL), min_eq_left hle, sub_self]
            have h2 : min (syrDensity (k - 1) u) L_prev - min (syrDensity k_prev u) L_prev ≤
                |syrDensity (k - 1) u - syrDensity k_prev u| := by
              rcases min_cases (syrDensity (k - 1) u) L_prev with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
              rcases min_cases (syrDensity k_prev u) L_prev with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
              rw [ha, hb] <;> linarith [neg_abs_le (syrDensity (k - 1) u - syrDensity k_prev u),
                le_abs_self (syrDensity (k - 1) u - syrDensity k_prev u)]
            linarith
          have hg3_nn : 0 ≤ g3 m := by dsimp only [g3]; simp only [hm3, ↓reduceIte]; positivity
          have hg56 : g5 m + g6 m =
              (3 / 2 : ℝ) * ((if L_prev < syrDensity (k - 1) u then L else 0) +
                |syrDensity (k - 1) u - syrDensity k_prev u|) := by
            dsimp only [g5, g6, u]; simp only [hm3, true_and, ↓reduceIte]
            split_ifs <;> ring
          have hmin_nn : 0 ≤ min (syrDensity k_prev u) L_prev :=
            le_min (syrDensity_nonneg _ _) (by positivity)
          calc ((3 / 2 : ℝ) * min (syrDensity (k - 1) u) L - g3 m - (g5 m + g6 m)) / (m : ℝ)
              ≤ ((3 / 2 : ℝ) * min (syrDensity k_prev u) L_prev) / (m : ℝ) := by
                refine div_le_div_of_nonneg_right ?_ hm_pos.le
                rw [hg56]; linarith
            _ = ((3 / 2 : ℝ) / (m : ℝ)) * min (syrDensity k_prev u) L_prev := by ring
            _ ≤ (1 / (u : ℝ)) * min (syrDensity k_prev u) L_prev :=
                mul_le_mul_of_nonneg_right h32_le hmin_nn
            _ = min (syrDensity k_prev u) L_prev / (u : ℝ) := by ring
        · -- `u ∈ I_r`!
          have hu_mem : u ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1))) :=
            Finset.mem_Ico.mpr ⟨not_lt.mp hlo, by omega⟩
          have hru : shellIdx u = r := shellIdx_eq_of_mem_Ico hu_mem
          have hWu : truncCap u = min (syrDensity k u) L / (u : ℝ) := by
            unfold truncCap
            simp only [show u ≠ 0 by omega, show ¬ u < 16 by omega, ↓reduceIte, hru]; rfl
          rw [hWu]
          have hdiff : min (syrDensity (k - 1) u) L - min (syrDensity k u) L ≤
              |syrDensity k u - syrDensity (k - 1) u| := by
            rcases min_cases (syrDensity (k - 1) u) L with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
            rcases min_cases (syrDensity k u) L with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
            rw [ha, hb] <;> linarith [neg_abs_le (syrDensity k u - syrDensity (k - 1) u),
              le_abs_self (syrDensity k u - syrDensity (k - 1) u)]
          have hg3_eq : g3 m = (3 / 2 : ℝ) * |syrDensity k u - syrDensity (k - 1) u| := by
            dsimp only [g3, u]; simp [hm3]
          have hg56_nn : 0 ≤ (if m < 2 ^ (2 ^ r + 1) then g5 m + g6 m else 0) := by
            split_ifs
            · dsimp only [g5, g6]; split_ifs <;> positivity
            · exact le_rfl
          have hmin_nn : 0 ≤ min (syrDensity k u) L :=
            le_min (syrDensity_nonneg _ _) (by positivity)
          calc ((3 / 2 : ℝ) * min (syrDensity (k - 1) u) L - g3 m -
                if m < 2 ^ (2 ^ r + 1) then g5 m + g6 m else 0) / (m : ℝ)
              ≤ ((3 / 2 : ℝ) * min (syrDensity k u) L) / (m : ℝ) := by
                refine div_le_div_of_nonneg_right ?_ hm_pos.le
                rw [hg3_eq]; linarith
            _ = ((3 / 2 : ℝ) / (m : ℝ)) * min (syrDensity k u) L := by ring
            _ ≤ (1 / (u : ℝ)) * min (syrDensity k u) L :=
                mul_le_mul_of_nonneg_right h32_le hmin_nn
            _ = min (syrDensity k u) L / (u : ℝ) := by ring
      -- Core truncation inequality `min ((1/2) a + (3/2) b) L - (1/2) min a L - (3/2) min b L ≤ g1 + g2`:
      have htrunc : min (syrDensity k m) L - (1 / 2 : ℝ) * min (syrDensity k (2 * m)) L -
          (if m % 3 = 2 then (3 / 2 : ℝ) * min (syrDensity (k - 1) ((2 * m - 1) / 3)) L else 0) ≤
          g1 m + g2 m := by
        by_cases h1 : L < syrDensity k (2 * m)
        · have hg1 : g1 m = L := by dsimp only [g1]; simp [h1]
          have hg2 : 0 ≤ g2 m := by dsimp only [g2]; split_ifs <;> positivity
          have hmn1 : 0 ≤ min (syrDensity k (2 * m)) L := le_min (syrDensity_nonneg _ _) (by positivity)
          have hmn2 : 0 ≤ (if m % 3 = 2 then (3 / 2 : ℝ) * min (syrDensity (k - 1) ((2 * m - 1) / 3)) L else 0) := by
            split_ifs
            · exact mul_nonneg (by norm_num) (le_min (syrDensity_nonneg _ _) (by positivity))
            · exact le_rfl
          linarith [min_le_right (syrDensity k m) L]
        · by_cases h2 : m % 3 = 2 ∧ L < syrDensity (k - 1) ((2 * m - 1) / 3)
          · have hg2 : g2 m = L := by dsimp only [g2]; simp [h2]
            have hg1 : 0 ≤ g1 m := by dsimp only [g1]; simp only [h1, ↓reduceIte]; exact le_rfl
            have hmn1 : 0 ≤ min (syrDensity k (2 * m)) L := le_min (syrDensity_nonneg _ _) (by positivity)
            have hmn2 : 0 ≤ (if m % 3 = 2 then (3 / 2 : ℝ) * min (syrDensity (k - 1) ((2 * m - 1) / 3)) L else 0) := by
              split_ifs
              · exact mul_nonneg (by norm_num) (le_min (syrDensity_nonneg _ _) (by positivity))
              · exact le_rfl
            linarith [min_le_right (syrDensity k m) L]
          · have hle1 : syrDensity k (2 * m) ≤ L := not_lt.mp h1
            have hg1 : 0 ≤ g1 m := by dsimp only [g1]; simp only [h1, ↓reduceIte]; exact le_rfl
            have hg2 : 0 ≤ g2 m := by dsimp only [g2]; simp only [h2, ↓reduceIte]; exact le_rfl
            rw [min_eq_left hle1]
            by_cases hm3 : m % 3 = 2
            · have hle2 : syrDensity (k - 1) ((2 * m - 1) / 3) ≤ L := by
                by_contra hlt; exact h2 ⟨hm3, not_le.mp hlt⟩
              simp only [hm3, ↓reduceIte] at hshort ⊢
              rw [min_eq_left hle2]
              linarith [min_le_left (syrDensity k m) L]
            · simp only [hm3, ↓reduceIte, add_zero] at hshort ⊢
              linarith [min_le_left (syrDensity k m) L]
      -- Combine `heven`, `hodd`, `htrunc` into `defPlus truncCap m = max (truncCap m - pushT truncCap m) 0 ≤ RHS`!
      have hrhs_nn : 0 ≤ (1 / (m : ℝ)) * (g1 m + g2 m + g3 m) +
          (if 2 ^ (2 ^ (r + 1) - 1) ≤ m then (1 / (m : ℝ)) * g4 m else 0) +
          (if m < 2 ^ (2 ^ r + 1) then (1 / (m : ℝ)) * (g5 m + g6 m) else 0) := by
        have hnn1 : 0 ≤ g1 m := by dsimp only [g1]; split_ifs <;> positivity
        have hnn2 : 0 ≤ g2 m := by dsimp only [g2]; split_ifs <;> positivity
        have hnn3 : 0 ≤ g3 m := by dsimp only [g3]; split_ifs <;> positivity
        have hnn4 : 0 ≤ g4 m := by dsimp only [g4]; positivity
        have hnn5 : 0 ≤ g5 m := by dsimp only [g5]; split_ifs <;> positivity
        have hnn6 : 0 ≤ g6 m := by dsimp only [g6]; split_ifs <;> positivity
        have ha : 0 ≤ (if 2 ^ (2 ^ (r + 1) - 1) ≤ m then (1 / (m : ℝ)) * g4 m else 0) := by
          split_ifs <;> positivity
        have hb : 0 ≤ (if m < 2 ^ (2 ^ r + 1) then (1 / (m : ℝ)) * (g5 m + g6 m) else 0) := by
          split_ifs <;> positivity
        have hc : 0 ≤ (1 / (m : ℝ)) * (g1 m + g2 m + g3 m) := mul_nonneg (by positivity) (by linarith)
        linarith
      unfold defPlus
      refine max_le ?_ hrhs_nn
      unfold pushT
      rw [hWm]
      by_cases hm3 : m % 3 = 2
      · simp only [hm3, ↓reduceIte] at htrunc ⊢
        have ho := hodd hm3
        have hrew : (1 / (m : ℝ)) * (g1 m + g2 m + g3 m) +
            (if 2 ^ (2 ^ (r + 1) - 1) ≤ m then (1 / (m : ℝ)) * g4 m else 0) +
            (if m < 2 ^ (2 ^ r + 1) then (1 / (m : ℝ)) * (g5 m + g6 m) else 0) =
            (g1 m + g2 m + g3 m + (if 2 ^ (2 ^ (r + 1) - 1) ≤ m then g4 m else 0) +
              (if m < 2 ^ (2 ^ r + 1) then g5 m + g6 m else 0)) / (m : ℝ) := by
          split_ifs <;> ring
        rw [hrew]
        have hnum_le : min (syrDensity k m) L -
            ((1 / 2 : ℝ) * min (syrDensity k (2 * m)) L - if 2 ^ (2 ^ (r + 1) - 1) ≤ m then g4 m else 0) -
            ((3 / 2 : ℝ) * min (syrDensity (k - 1) ((2 * m - 1) / 3)) L - g3 m -
              if m < 2 ^ (2 ^ r + 1) then g5 m + g6 m else 0) ≤
            g1 m + g2 m + g3 m + (if 2 ^ (2 ^ (r + 1) - 1) ≤ m then g4 m else 0) +
              (if m < 2 ^ (2 ^ r + 1) then g5 m + g6 m else 0) := by linarith
        have hdiv := div_le_div_of_nonneg_right hnum_le hm_pos.le
        rw [sub_div, sub_div] at hdiv
        linarith
      · simp only [hm3, ↓reduceIte, add_zero, sub_zero] at htrunc ⊢
        have hg3 : g3 m = 0 := by dsimp only [g3]; simp [hm3]
        have hg56 : 0 ≤ (if m < 2 ^ (2 ^ r + 1) then (1 / (m : ℝ)) * (g5 m + g6 m) else 0) := by
          split_ifs
          · dsimp only [g5, g6]; simp [hm3]
          · exact le_rfl
        have hrew : (1 / (m : ℝ)) * (g1 m + g2 m + g3 m) +
            (if 2 ^ (2 ^ (r + 1) - 1) ≤ m then (1 / (m : ℝ)) * g4 m else 0) =
            (g1 m + g2 m + (if 2 ^ (2 ^ (r + 1) - 1) ≤ m then g4 m else 0)) / (m : ℝ) := by
          rw [hg3]; split_ifs <;> ring
        rw [hrew]
        have hnum_le : min (syrDensity k m) L -
            ((1 / 2 : ℝ) * min (syrDensity k (2 * m)) L - if 2 ^ (2 ^ (r + 1) - 1) ≤ m then g4 m else 0) ≤
            g1 m + g2 m + (if 2 ^ (2 ^ (r + 1) - 1) ≤ m then g4 m else 0) := by linarith
        have hdiv := div_le_div_of_nonneg_right hnum_le hm_pos.le
        rw [sub_div] at hdiv
        linarith
    -- Now bound each of the 6 periodic sums over `I_r` (or its boundary dyadic strip)!
    have h3k1_le : 3 ^ (k + 1) ≤ 2 ^ (2 ^ r) := by
      have h1 : 3 ^ (k + 1) ≤ 4 ^ (k + 1) := Nat.pow_le_pow_left (by decide) _
      have h2 : 4 ^ (k + 1) = 2 ^ (2 * k + 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, show 2 * (k + 1) = 2 * k + 2 by omega]
      have h2k : 2 * k + 2 ≤ 2 ^ r := by
        have h2k_eq : 2 * k = 2 ^ (r - 1) := by dsimp only [k]; rw [← pow_succ', show r - 2 + 1 = r - 1 by omega]
        have h2r_eq' : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ', show r - 1 + 1 = r by omega]
        have hge8 : 8 ≤ 2 ^ (r - 1) := by calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact (h1.trans h2.le).trans (Nat.pow_le_pow_right (by decide) h2k)
    have h3k_le : 3 ^ k ≤ 2 ^ (2 ^ r) :=
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)).trans h3k1_le
    have h3_2k_le : 3 ^ (2 * k) ≤ 2 ^ (2 ^ (r + 1) - 1) := by
      have h1 : 3 ^ (2 * k) ≤ 4 ^ (2 * k) := Nat.pow_le_pow_left (by decide) _
      have h2 : 4 ^ (2 * k) = 2 ^ (2 ^ r) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, show 2 * (2 * k) = 2 ^ r by
          dsimp only [k]; rw [show 2 * (2 * 2 ^ (r - 2)) = 2 ^ (r - 2 + 2) by rw [pow_add]; ring,
            show r - 2 + 2 = r by omega]]
      have h3 : 2 ^ r ≤ 2 ^ (r + 1) - 1 := by
        have : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
        rw [pow_succ']; omega
      exact (h1.trans h2.le).trans (Nat.pow_le_pow_right (by decide) h3)
    have h2r_div_L : (2 : ℝ) ^ r / L = (1 / 2 : ℝ) ^ r := by
      dsimp only [L]; rw [pow_mul, show ((2 : ℝ) ^ 2) ^ r = (4 : ℝ) ^ r by norm_num,
        ← div_pow]; norm_num
    have h2r_div_k2 : (2 : ℝ) ^ r / (k : ℝ) ^ 2 = 16 * (1 / 2 : ℝ) ^ r := by
      dsimp only [k]; push_cast
      have h1 : (2 : ℝ) ^ r = 4 * (2 : ℝ) ^ (r - 2) := by
        rw [show (2 : ℝ) ^ r = (2 : ℝ) ^ (r - 2 + 2) by rw [show r - 2 + 2 = r by omega], pow_add]; ring
      have h2 : (2 : ℝ) ^ (r - 2) ≠ 0 := by positivity
      calc (2 : ℝ) ^ r / ((2 : ℝ) ^ (r - 2)) ^ 2 = 4 / (2 : ℝ) ^ (r - 2) := by rw [h1]; field_simp [h2]
        _ = 16 / (2 : ℝ) ^ r := by rw [h1]; field_simp [h2]; ring
        _ = 16 * (1 / 2 : ℝ) ^ r := by rw [one_div_pow]; ring
    -- Sum 1: `∑_{I_r} (1/m) g1 m ≤ 2 * C * (1/2)^r`
    have hS1 : ∑ m ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1))), (1 / (m : ℝ)) * g1 m ≤
        2 * C * (1 / 2 : ℝ) ^ r := by
      rw [h2r_eq]
      have hdy := dyadic_periodic_weighted_sum_le (N := 2 ^ r) (P := 3 ^ k) (g := g1)
        (Nat.one_le_pow _ _ (by decide)) h3k_le
        (fun m => by dsimp only [g1]; split_ifs <;> positivity)
        (fun m => by
          dsimp only [g1]
          rw [show 2 * (m + 3 ^ k) = 2 * m + 2 * 3 ^ k by ring, syrDensity_add_pow_three])
      have havg := avg_even_preimage_mod_pow_three (k := k)
        (H := fun u => if L < syrDensity k u then L else 0)
        (fun u c => by rw [syrDensity_add_pow_three])
      have havg_bd : (1 / ((3 ^ k : ℕ) : ℝ)) * ∑ s ∈ Finset.range (3 ^ k), g1 s ≤ C / L := by
        change (1 / ((3 ^ k : ℕ) : ℝ)) * ∑ s ∈ Finset.range (3 ^ k), (if L < syrDensity k (2 * s) then L else 0) ≤ _
        rw [havg]
        have hsum_filt : ∑ z : ZMod (3 ^ k), (if L < syrDensity k z.val then L else 0) =
            (((Finset.univ : Finset (ZMod (3 ^ k))).filter (fun z => L < syrDensityMod k z)).card : ℝ) * L := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hset : (Finset.univ : Finset (ZMod (3 ^ k))).filter (fun z => L < syrDensity k z.val) =
              (Finset.univ : Finset (ZMod (3 ^ k))).filter (fun z => L < syrDensityMod k z) := by
            ext z; simp [syrDensity]
          rw [hset]
        rw [hsum_filt]
        have ht := hC_tail k (by omega) L (by positivity)
        calc (1 / (3 : ℝ) ^ k) *
              ((((Finset.univ : Finset (ZMod (3 ^ k))).filter (fun z => L < syrDensityMod k z)).card : ℝ) * L)
            = ((1 / (3 : ℝ) ^ k) *
                (((Finset.univ : Finset (ZMod (3 ^ k))).filter (fun z => L < syrDensityMod k z)).card : ℝ)) * L := by ring
          _ ≤ (C / L ^ 2) * L := mul_le_mul_of_nonneg_right ht (by positivity)
          _ = C / L := by
              have hLne : L ≠ 0 := by positivity
              rw [sq]; field_simp [hLne]
      calc _ ≤ 2 * ((2 ^ r : ℕ) : ℝ) * (C / L) :=
            hdy.trans (mul_le_mul_of_nonneg_left havg_bd (by positivity))
        _ = 2 * C * ((2 : ℝ) ^ r / L) := by push_cast; ring
        _ = 2 * C * (1 / 2 : ℝ) ^ r := by rw [h2r_div_L]
    -- Sum 2: `∑_{I_r} (1/m) g2 m ≤ C * (1/2)^r`
    have hS2 : ∑ m ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1))), (1 / (m : ℝ)) * g2 m ≤
        C * (1 / 2 : ℝ) ^ r := by
      rw [h2r_eq]
      have hdy := dyadic_periodic_weighted_sum_le (N := 2 ^ r) (P := 3 ^ k) (g := g2)
        (Nat.one_le_pow _ _ (by decide)) h3k_le
        (fun m => by dsimp only [g2]; split_ifs <;> positivity)
        (fun m => by
          dsimp only [g2]
          have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
          have hmod3 : (m + 3 ^ k) % 3 = m % 3 := by omega
          by_cases hm3 : m % 3 = 2
          · have hm3' : (m + 3 ^ k) % 3 = 2 := by omega
            have hu : (2 * (m + 3 ^ k) - 1) / 3 = (2 * m - 1) / 3 + 2 * 3 ^ (k - 1) := by
              have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by rw [← pow_succ', show k - 1 + 1 = k by omega]
              omega
            simp only [hm3, hm3', true_and, hu, syrDensity_add_pow_three]
          · have hm3' : (m + 3 ^ k) % 3 ≠ 2 := by omega
            simp [hm3, hm3'])
      have havg := avg_odd_preimage_mod_pow_three (k := k - 1)
        (H := fun u => if L < syrDensity (k - 1) u then L else 0)
        (fun u c => by rw [syrDensity_add_pow_three])
      rw [show k - 1 + 1 = k by omega] at havg
      have havg_bd : (1 / ((3 ^ k : ℕ) : ℝ)) * ∑ s ∈ Finset.range (3 ^ k), g2 s ≤ (1 / 3 : ℝ) * (C / L) := by
        have hrew : ∑ s ∈ Finset.range (3 ^ k), g2 s =
            ∑ s ∈ Finset.range (3 ^ k), if s % 3 = 2 then (if L < syrDensity (k - 1) ((2 * s - 1) / 3) then L else 0) else 0 :=
          Finset.sum_congr rfl fun s _ => by dsimp only [g2]; by_cases h1 : s % 3 = 2 <;> simp [h1]
        rw [hrew, havg]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hsum_filt : ∑ z : ZMod (3 ^ (k - 1)), (if L < syrDensity (k - 1) z.val then L else 0) =
            (((Finset.univ : Finset (ZMod (3 ^ (k - 1)))).filter (fun z => L < syrDensityMod (k - 1) z)).card : ℝ) * L := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hset : (Finset.univ : Finset (ZMod (3 ^ (k - 1)))).filter (fun z => L < syrDensity (k - 1) z.val) =
              (Finset.univ : Finset (ZMod (3 ^ (k - 1)))).filter (fun z => L < syrDensityMod (k - 1) z) := by
            ext z; simp [syrDensity]
          rw [hset]
        rw [hsum_filt]
        have ht := hC_tail (k - 1) (by omega) L (by positivity)
        calc (1 / (3 : ℝ) ^ (k - 1)) *
              ((((Finset.univ : Finset (ZMod (3 ^ (k - 1)))).filter (fun z => L < syrDensityMod (k - 1) z)).card : ℝ) * L)
            = ((1 / (3 : ℝ) ^ (k - 1)) *
                (((Finset.univ : Finset (ZMod (3 ^ (k - 1)))).filter (fun z => L < syrDensityMod (k - 1) z)).card : ℝ)) * L := by ring
          _ ≤ (C / L ^ 2) * L := mul_le_mul_of_nonneg_right ht (by positivity)
          _ = C / L := by
              have hLne : L ≠ 0 := by positivity
              rw [sq]; field_simp [hLne]
      calc _ ≤ 2 * ((2 ^ r : ℕ) : ℝ) * ((1 / 3 : ℝ) * (C / L)) :=
            hdy.trans (mul_le_mul_of_nonneg_left havg_bd (by positivity))
        _ = (2 / 3 : ℝ) * C * ((2 : ℝ) ^ r / L) := by push_cast; ring
        _ ≤ C * (1 / 2 : ℝ) ^ r := by rw [h2r_div_L]; nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ r by positivity]
    -- Sum 3: `∑_{I_r} (1/m) g3 m ≤ 64 * C_tao * (1/2)^r`
    have hS3 : ∑ m ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1))), (1 / (m : ℝ)) * g3 m ≤
        64 * C_tao * (1 / 2 : ℝ) ^ r := by
      rw [h2r_eq]
      have hdy := dyadic_periodic_weighted_sum_le (N := 2 ^ r) (P := 3 ^ (k + 1)) (g := g3)
        (Nat.one_le_pow _ _ (by decide)) h3k1_le
        (fun m => by dsimp only [g3]; split_ifs <;> positivity)
        (fun m => by
          dsimp only [g3]
          have h3dvd : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (by omega)
          by_cases hm3 : m % 3 = 2
          · have hm3' : (m + 3 ^ (k + 1)) % 3 = 2 := by omega
            have hu : (2 * (m + 3 ^ (k + 1)) - 1) / 3 = (2 * m - 1) / 3 + 2 * 3 ^ k := by
              rw [pow_succ']; omega
            have hu' : (2 * m - 1) / 3 + 2 * 3 ^ k = (2 * m - 1) / 3 + (2 * 3) * 3 ^ (k - 1) := by
              have : 3 ^ k = 3 * 3 ^ (k - 1) := by rw [← pow_succ', show k - 1 + 1 = k by omega]
              omega
            simp only [hm3, hm3', ↓reduceIte, hu, syrDensity_add_pow_three]
            rw [hu', syrDensity_add_pow_three]
          · have hm3' : (m + 3 ^ (k + 1)) % 3 ≠ 2 := by omega
            simp [hm3, hm3'])
      have havg := avg_odd_preimage_mod_pow_three (k := k)
        (H := fun u => (3 / 2 : ℝ) * |syrDensity k u - syrDensity (k - 1) u|)
        (fun u c => by
          have h1 : u + c * 3 ^ k = u + (c * 3) * 3 ^ (k - 1) := by
            have : 3 ^ k = 3 * 3 ^ (k - 1) := by rw [← pow_succ', show k - 1 + 1 = k by omega]
            ring_nf; rw [this]; ring
          rw [syrDensity_add_pow_three, h1, syrDensity_add_pow_three])
      have havg_bd : (1 / ((3 ^ (k + 1) : ℕ) : ℝ)) * ∑ s ∈ Finset.range (3 ^ (k + 1)), g3 s ≤
          2 * C_tao / (k : ℝ) ^ 2 := by
        change (1 / ((3 ^ (k + 1) : ℕ) : ℝ)) * ∑ s ∈ Finset.range (3 ^ (k + 1)),
          (if s % 3 = 2 then (3 / 2 : ℝ) * |syrDensity k ((2 * s - 1) / 3) - syrDensity (k - 1) ((2 * s - 1) / 3)| else 0) ≤ _
        rw [havg]
        have hpull : (1 / 3 : ℝ) * ((1 / (3 : ℝ) ^ k) *
            ∑ z : ZMod (3 ^ k), (3 / 2 : ℝ) * |syrDensity k z.val - syrDensity (k - 1) z.val|) =
            (1 / 2 : ℝ) * ((1 / (3 : ℝ) ^ k) *
              ∑ z : ZMod (3 ^ k), |syrDensityMod k z - syrDensity (k - 1) z.val|) := by
          rw [← Finset.mul_sum]
          have hcong : ∑ z : ZMod (3 ^ k), |syrDensity k z.val - syrDensity (k - 1) z.val| =
              ∑ z : ZMod (3 ^ k), |syrDensityMod k z - syrDensity (k - 1) z.val| :=
            Finset.sum_congr rfl fun z _ => by simp [syrDensity]
          rw [hcong]; ring
        rw [hpull]
        have ht := htao (k - 1) 1 (by omega)
        rw [show k - 1 + 1 = k by omega] at ht
        have hk2 : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
          have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge4
          linarith
        have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
        have hinv : C_tao / ((k - 1 : ℕ) : ℝ) ^ 2 ≤ 4 * C_tao / (k : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hk1_pos) (by positivity)]
          have hsq : (k : ℝ) ^ 2 ≤ 4 * ((k - 1 : ℕ) : ℝ) ^ 2 := by nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
          nlinarith
        calc (1 / 2 : ℝ) * ((1 / (3 : ℝ) ^ k) * ∑ z : ZMod (3 ^ k), |syrDensityMod k z - syrDensity (k - 1) z.val|)
            ≤ (1 / 2 : ℝ) * (C_tao / ((k - 1 : ℕ) : ℝ) ^ 2) := by linarith
          _ ≤ (1 / 2 : ℝ) * (4 * C_tao / (k : ℝ) ^ 2) := by linarith
          _ = 2 * C_tao / (k : ℝ) ^ 2 := by ring
      calc _ ≤ 2 * ((2 ^ r : ℕ) : ℝ) * (2 * C_tao / (k : ℝ) ^ 2) :=
            hdy.trans (mul_le_mul_of_nonneg_left havg_bd (by positivity))
        _ = 4 * C_tao * ((2 : ℝ) ^ r / (k : ℝ) ^ 2) := by push_cast; ring
        _ = 64 * C_tao * (1 / 2 : ℝ) ^ r := by rw [h2r_div_k2]; ring
    -- Sum 4: upper boundary strip `[2^(2^(r+1)-1), 2^(2^(r+1)))` has `∑ (1/m) g4 m ≤ 16 * C_tao * (1/2)^r`
    have hS4 : ∑ m ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1))),
        (if 2 ^ (2 ^ (r + 1) - 1) ≤ m then (1 / (m : ℝ)) * g4 m else 0) ≤
        16 * C_tao * (1 / 2 : ℝ) ^ r := by
      have hsub : ((Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1)))).filter
          (fun m => 2 ^ (2 ^ (r + 1) - 1) ≤ m)) ⊆
          Finset.Ico ((2 : ℕ) ^ (2 ^ (r + 1) - 1)) ((2 : ℕ) ^ (2 ^ (r + 1) - 1 + 1)) := by
        intro m hm
        rw [Finset.mem_filter, Finset.mem_Ico] at hm
        rw [Finset.mem_Ico, show 2 ^ (r + 1) - 1 + 1 = 2 ^ (r + 1) by
          have : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by decide); omega]
        exact ⟨hm.2, hm.1.2⟩
      rw [← Finset.sum_filter]
      have hle_strip : ∑ m ∈ (Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1)))).filter
            (fun m => 2 ^ (2 ^ (r + 1) - 1) ≤ m), (1 / (m : ℝ)) * g4 m ≤
          ∑ m ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ (r + 1) - 1)) ((2 : ℕ) ^ (2 ^ (r + 1) - 1 + 1)),
            (1 / (m : ℝ)) * g4 m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (by positivity) (by dsimp only [g4]; positivity)
      have hdy := single_dyadic_periodic_weighted_sum_le (t := 2 ^ (r + 1) - 1) (P := 3 ^ (2 * k)) (g := g4)
        (Nat.one_le_pow _ _ (by decide)) h3_2k_le
        (fun m => by dsimp only [g4]; positivity)
        (fun m => by
          dsimp only [g4]
          have h1 : 2 * (m + 3 ^ (2 * k)) = 2 * m + 2 * 3 ^ (2 * k) := by ring
          have h2 : 2 * m + 2 * 3 ^ (2 * k) = 2 * m + (2 * 3 ^ k) * 3 ^ k := by
            rw [show 2 * k = k + k by omega, pow_add]; ring
          rw [h1, syrDensity_add_pow_three, h2, syrDensity_add_pow_three])
      have havg := avg_even_preimage_mod_pow_three (k := 2 * k)
        (H := fun u => (1 / 2 : ℝ) * |syrDensity (2 * k) u - syrDensity k u|)
        (fun u c => by
          have h2 : u + c * 3 ^ (2 * k) = u + (c * 3 ^ k) * 3 ^ k := by
            rw [show 2 * k = k + k by omega, pow_add]; ring
          rw [syrDensity_add_pow_three, h2, syrDensity_add_pow_three])
      have havg_bd : (1 / ((3 ^ (2 * k) : ℕ) : ℝ)) * ∑ s ∈ Finset.range (3 ^ (2 * k)), g4 s ≤
          (1 / 2 : ℝ) * (C_tao / (k : ℝ) ^ 2) := by
        change (1 / ((3 ^ (2 * k) : ℕ) : ℝ)) * ∑ s ∈ Finset.range (3 ^ (2 * k)),
          ((1 / 2 : ℝ) * |syrDensity (2 * k) (2 * s) - syrDensity k (2 * s)|) ≤ _
        rw [havg, ← Finset.mul_sum]
        have ht := htao k k (by omega)
        rw [show k + k = 2 * k by omega] at ht
        have hcong : ∑ z : ZMod (3 ^ (2 * k)), |syrDensity (2 * k) z.val - syrDensity k z.val| =
            ∑ z : ZMod (3 ^ (2 * k)), |syrDensityMod (2 * k) z - syrDensity k z.val| :=
          Finset.sum_congr rfl fun z _ => by simp [syrDensity]
        rw [hcong]; nlinarith
      have h16k : C_tao / (k : ℝ) ^ 2 ≤ 16 * C_tao * (1 / 2 : ℝ) ^ r := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        have h2 : 1 / (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ r / (k : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right h1 (by positivity)
        rw [h2r_div_k2] at h2
        calc C_tao / (k : ℝ) ^ 2 = C_tao * (1 / (k : ℝ) ^ 2) := by ring
          _ ≤ C_tao * (16 * (1 / 2 : ℝ) ^ r) := mul_le_mul_of_nonneg_left h2 hCtao_pos.le
          _ = 16 * C_tao * (1 / 2 : ℝ) ^ r := by ring
      calc _ ≤ 2 * ((1 / 2 : ℝ) * (C_tao / (k : ℝ) ^ 2)) :=
            hle_strip.trans (hdy.trans (mul_le_mul_of_nonneg_left havg_bd (by norm_num)))
        _ = C_tao / (k : ℝ) ^ 2 := by ring
        _ ≤ 16 * C_tao * (1 / 2 : ℝ) ^ r := h16k
    -- Sum 5 & 6: lower boundary strip `[2^(2^r), 2^(2^r + 1))` has `∑ (1/m) (g5 + g6) ≤ (16 * C + 64 * C_tao) * (1/2)^r`!
    have hS56 : ∑ m ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1))),
        (if m < 2 ^ (2 ^ r + 1) then (1 / (m : ℝ)) * (g5 m + g6 m) else 0) ≤
        (16 * C + 64 * C_tao) * (1 / 2 : ℝ) ^ r := by
      have hsub : ((Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1)))).filter
          (fun m => m < 2 ^ (2 ^ r + 1))) ⊆
          Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ r + 1)) := by
        intro m hm; rw [Finset.mem_filter, Finset.mem_Ico] at hm
        exact Finset.mem_Ico.mpr ⟨hm.1.1, hm.2⟩
      rw [← Finset.sum_filter]
      have hle_strip : ∑ m ∈ (Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1)))).filter
            (fun m => m < 2 ^ (2 ^ r + 1)), (1 / (m : ℝ)) * (g5 m + g6 m) ≤
          ∑ m ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ r + 1)),
            (1 / (m : ℝ)) * (g5 m + g6 m) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by
          have h5 : 0 ≤ g5 m := by dsimp only [g5]; split_ifs <;> positivity
          have h6 : 0 ≤ g6 m := by dsimp only [g6]; split_ifs <;> positivity
          exact mul_nonneg (by positivity) (by linarith)
      have hdy := single_dyadic_periodic_weighted_sum_le (t := 2 ^ r) (P := 3 ^ k) (g := fun m => g5 m + g6 m)
        (Nat.one_le_pow _ _ (by decide)) h3k_le
        (fun m => by
          have h5 : 0 ≤ g5 m := by dsimp only [g5]; split_ifs <;> positivity
          have h6 : 0 ≤ g6 m := by dsimp only [g6]; split_ifs <;> positivity
          linarith)
        (fun m => by
          dsimp only [g5, g6]
          have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
          by_cases hm3 : m % 3 = 2
          · have hm3' : (m + 3 ^ k) % 3 = 2 := by omega
            have hu : (2 * (m + 3 ^ k) - 1) / 3 = (2 * m - 1) / 3 + 2 * 3 ^ (k - 1) := by
              have : 3 ^ k = 3 * 3 ^ (k - 1) := by rw [← pow_succ', show k - 1 + 1 = k by omega]
              omega
            have hkp_le : k_prev ≤ k - 1 := by
              have : k = 2 * k_prev := by
                dsimp only [k, k_prev]; rw [← pow_succ', show r - 3 + 1 = r - 2 by omega]
              omega
            have hu' : (2 * m - 1) / 3 + 2 * 3 ^ (k - 1) =
                (2 * m - 1) / 3 + (2 * 3 ^ (k - 1 - k_prev)) * 3 ^ k_prev := by
              rw [mul_assoc, ← pow_add, show k - 1 - k_prev + k_prev = k - 1 by omega]
            simp only [hm3, hm3', true_and, ↓reduceIte, hu, syrDensity_add_pow_three]
            rw [hu', syrDensity_add_pow_three]
          · have hm3' : (m + 3 ^ k) % 3 ≠ 2 := by omega
            simp [hm3, hm3'])
      have havg := avg_odd_preimage_mod_pow_three (k := k - 1)
        (H := fun u => (if L_prev < syrDensity (k - 1) u then (3 / 2 : ℝ) * L else 0) +
          (3 / 2 : ℝ) * |syrDensity (k - 1) u - syrDensity k_prev u|)
        (fun u c => by
          have hkp_le : k_prev ≤ k - 1 := by
            have : k = 2 * k_prev := by
              dsimp only [k, k_prev]; rw [← pow_succ', show r - 3 + 1 = r - 2 by omega]
            omega
          have hu' : u + c * 3 ^ (k - 1) = u + (c * 3 ^ (k - 1 - k_prev)) * 3 ^ k_prev := by
            rw [mul_assoc, ← pow_add, show k - 1 - k_prev + k_prev = k - 1 by omega]
          rw [syrDensity_add_pow_three, hu', syrDensity_add_pow_three])
      rw [show k - 1 + 1 = k by omega] at havg
      have hrew : ∑ s ∈ Finset.range (3 ^ k), (g5 s + g6 s) =
          ∑ s ∈ Finset.range (3 ^ k), if s % 3 = 2 then
            ((if L_prev < syrDensity (k - 1) ((2 * s - 1) / 3) then (3 / 2 : ℝ) * L else 0) +
              (3 / 2 : ℝ) * |syrDensity (k - 1) ((2 * s - 1) / 3) - syrDensity k_prev ((2 * s - 1) / 3)|) else 0 :=
        Finset.sum_congr rfl fun s _ => by dsimp only [g5, g6]; by_cases h1 : s % 3 = 2 <;> simp [h1]
      have havg_bd : (1 / ((3 ^ k : ℕ) : ℝ)) * ∑ s ∈ Finset.range (3 ^ k), (g5 s + g6 s) ≤
          (8 * C + 32 * C_tao) * (1 / 2 : ℝ) ^ r := by
        rw [hrew, havg, Finset.sum_add_distrib, mul_add, mul_add]
        have hpart5 : (1 / 3 : ℝ) * ((1 / (3 : ℝ) ^ (k - 1)) *
            ∑ z : ZMod (3 ^ (k - 1)), if L_prev < syrDensity (k - 1) z.val then (3 / 2 : ℝ) * L else 0) ≤
            8 * C * (1 / 2 : ℝ) ^ r := by
          have hfilt : ∑ z : ZMod (3 ^ (k - 1)), (if L_prev < syrDensity (k - 1) z.val then (3 / 2 : ℝ) * L else 0) =
              (((Finset.univ : Finset (ZMod (3 ^ (k - 1)))).filter (fun z => L_prev < syrDensityMod (k - 1) z)).card : ℝ) *
              ((3 / 2 : ℝ) * L) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hset : (Finset.univ : Finset (ZMod (3 ^ (k - 1)))).filter (fun z => L_prev < syrDensity (k - 1) z.val) =
                (Finset.univ : Finset (ZMod (3 ^ (k - 1)))).filter (fun z => L_prev < syrDensityMod (k - 1) z) := by
              ext z; simp [syrDensity]
            rw [hset]
          rw [hfilt]
          have ht := hC_tail (k - 1) (by omega) L_prev (by positivity)
          have hL_eq : L = 4 * L_prev := by
            dsimp only [L, L_prev]
            rw [show 2 * r = 2 * (r - 1) + 2 by omega, pow_add]; ring
          have hL_ge : (2 : ℝ) ^ r ≤ L := by
            dsimp only [L]; exact pow_le_pow_right₀ (by norm_num) (by omega)
          have h1L : 1 / L ≤ (1 / 2 : ℝ) ^ r := by
            rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity) hL_ge
          calc (1 / 3 : ℝ) * ((1 / (3 : ℝ) ^ (k - 1)) *
                ((((Finset.univ : Finset (ZMod (3 ^ (k - 1)))).filter (fun z => L_prev < syrDensityMod (k - 1) z)).card : ℝ) *
                ((3 / 2 : ℝ) * L)))
              = ((1 / (3 : ℝ) ^ (k - 1)) *
                  (((Finset.univ : Finset (ZMod (3 ^ (k - 1)))).filter (fun z => L_prev < syrDensityMod (k - 1) z)).card : ℝ)) *
                ((1 / 2 : ℝ) * L) := by ring
            _ ≤ (C / L_prev ^ 2) * ((1 / 2 : ℝ) * L) :=
                mul_le_mul_of_nonneg_right ht (by positivity)
            _ = 8 * C * (1 / L) := by
                have hLp_ne : L_prev ≠ 0 := by positivity
                rw [hL_eq]; field_simp [hLp_ne]; ring
            _ ≤ 8 * C * (1 / 2 : ℝ) ^ r := mul_le_mul_of_nonneg_left h1L (by positivity)
        have hpart6 : (1 / 3 : ℝ) * ((1 / (3 : ℝ) ^ (k - 1)) *
            ∑ z : ZMod (3 ^ (k - 1)), (3 / 2 : ℝ) * |syrDensity (k - 1) z.val - syrDensity k_prev z.val|) ≤
            32 * C_tao * (1 / 2 : ℝ) ^ r := by
          rw [← Finset.mul_sum]
          have hkp_le : k_prev ≤ k - 1 := by
            have : k = 2 * k_prev := by
              dsimp only [k, k_prev]; rw [← pow_succ', show r - 3 + 1 = r - 2 by omega]
            omega
          have ht := htao k_prev (k - 1 - k_prev) (by omega)
          rw [show k_prev + (k - 1 - k_prev) = k - 1 by omega] at ht
          have hcong : ∑ z : ZMod (3 ^ (k - 1)), |syrDensity (k - 1) z.val - syrDensity k_prev z.val| =
              ∑ z : ZMod (3 ^ (k - 1)), |syrDensityMod (k - 1) z - syrDensity k_prev z.val| :=
            Finset.sum_congr rfl fun z _ => by simp [syrDensity]
          rw [hcong]
          have hkp_eq : (k_prev : ℝ) ^ 2 = (k : ℝ) ^ 2 / 4 := by
            have : (k : ℝ) = 2 * (k_prev : ℝ) := by
              have : k = 2 * k_prev := by
                dsimp only [k, k_prev]; rw [← pow_succ', show r - 3 + 1 = r - 2 by omega]
              exact_mod_cast this
            rw [this]; ring
          have h1k2 : 1 / (k : ℝ) ^ 2 ≤ 16 * (1 / 2 : ℝ) ^ r := by
            have : 1 / (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ r / (k : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)
            rwa [h2r_div_k2] at this
          calc (1 / 3 : ℝ) * ((1 / (3 : ℝ) ^ (k - 1)) *
                ((3 / 2 : ℝ) * ∑ z : ZMod (3 ^ (k - 1)), |syrDensityMod (k - 1) z - syrDensity k_prev z.val|))
              = (1 / 2 : ℝ) * ((1 / (3 : ℝ) ^ (k - 1)) *
                  ∑ z : ZMod (3 ^ (k - 1)), |syrDensityMod (k - 1) z - syrDensity k_prev z.val|) := by ring
            _ ≤ (1 / 2 : ℝ) * (C_tao / (k_prev : ℝ) ^ 2) := by gcongr
            _ = 2 * C_tao * (1 / (k : ℝ) ^ 2) := by rw [hkp_eq]; ring
            _ ≤ 2 * C_tao * (16 * (1 / 2 : ℝ) ^ r) := by gcongr
            _ = 32 * C_tao * (1 / 2 : ℝ) ^ r := by ring
        linarith
      calc _ ≤ 2 * ((8 * C + 32 * C_tao) * (1 / 2 : ℝ) ^ r) :=
            hle_strip.trans (hdy.trans (mul_le_mul_of_nonneg_left havg_bd (by norm_num)))
        _ = (16 * C + 64 * C_tao) * (1 / 2 : ℝ) ^ r := by ring
    -- Combine all 6 bounds!
    calc ∑ m ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1))), defPlus truncCap m
        ≤ ∑ m ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1))),
            ((1 / (m : ℝ)) * (g1 m + g2 m + g3 m) +
              (if 2 ^ (2 ^ (r + 1) - 1) ≤ m then (1 / (m : ℝ)) * g4 m else 0) +
              (if m < 2 ^ (2 ^ r + 1) then (1 / (m : ℝ)) * (g5 m + g6 m) else 0)) :=
          Finset.sum_le_sum hpt
      _ = (∑ m ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1))), (1 / (m : ℝ)) * g1 m) +
          (∑ m ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1))), (1 / (m : ℝ)) * g2 m) +
          (∑ m ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1))), (1 / (m : ℝ)) * g3 m) +
          (∑ m ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1))),
            if 2 ^ (2 ^ (r + 1) - 1) ≤ m then (1 / (m : ℝ)) * g4 m else 0) +
          (∑ m ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ r)) ((2 : ℕ) ^ (2 ^ (r + 1))),
            if m < 2 ^ (2 ^ r + 1) then (1 / (m : ℝ)) * (g5 m + g6 m) else 0) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ ≤ 2 * C * (1 / 2 : ℝ) ^ r + C * (1 / 2 : ℝ) ^ r + 64 * C_tao * (1 / 2 : ℝ) ^ r +
          16 * C_tao * (1 / 2 : ℝ) ^ r + (16 * C + 64 * C_tao) * (1 / 2 : ℝ) ^ r := by
          linarith [hS1, hS2, hS3, hS4, hS56]
      _ ≤ D₀ * (1 / 2 : ℝ) ^ r := by
          dsimp only [D₀]; nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ r by positivity]
  -- Conclude `Summable (defPlus truncCap)` from uniform partial-sum bound!
  refine summable_of_sum_range_le (c := (∑ m ∈ Finset.range (2 ^ 16), defPlus truncCap m) + 2 * D₀)
    (fun _ => le_max_right _ _) fun M => ?_
  -- Cover `Finset.range M` by `Finset.range (2^16) ∪ ⋃_{i < M} I_{i + 4}`!
  have hsub : Finset.range M ⊆
      Finset.range (2 ^ 16) ∪
        (Finset.range M).biUnion (fun i => Finset.Ico ((2 : ℕ) ^ (2 ^ (i + 4))) ((2 : ℕ) ^ (2 ^ (i + 5)))) := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_biUnion]
    by_cases hlt : m < 2 ^ 16
    · exact Or.inl hlt
    · right
      set r0 := shellIdx m
      have hr0_ge4 : 4 ≤ r0 := by
        have h1 : 16 ≤ Nat.log 2 m := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
        exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h1
      have hr0_lt : r0 - 4 < M := by
        have h1 : r0 < 2 ^ r0 := Nat.lt_two_pow_self
        have h2 : 2 ^ r0 ≤ Nat.log 2 m := Nat.pow_log_le_self 2 (by
          have : 16 ≤ Nat.log 2 m := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
          omega)
        have h3 : Nat.log 2 m ≤ m := Nat.log_le_self 2 m
        omega
      refine ⟨r0 - 4, Finset.mem_range.mpr hr0_lt, ?_⟩
      rw [show r0 - 4 + 4 = r0 by omega, show r0 - 4 + 5 = r0 + 1 by omega, Finset.mem_Ico]
      have hlog_ge : 2 ^ r0 ≤ Nat.log 2 m := Nat.pow_log_le_self 2 (by
        have : 16 ≤ Nat.log 2 m := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
        omega)
      have hlog_lt : Nat.log 2 m < 2 ^ (r0 + 1) := Nat.lt_pow_succ_log_self (by decide) _
      exact ⟨(Nat.le_log_iff_pow_le (by decide) (by omega)).mp hlog_ge,
        (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mp hlog_lt⟩
  have hgeom : ∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ (i + 4) ≤ 2 := by
    calc ∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ (i + 4)
        ≤ ∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ i :=
          Finset.sum_le_sum fun i _ => pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hrew : ((1 / 2 : ℝ) ^ M - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ M := by ring
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M := by positivity
          linarith
  have hun : ∀ s t : Finset ℕ,
      ∑ m ∈ s ∪ t, defPlus truncCap m ≤
        (∑ m ∈ s, defPlus truncCap m) + ∑ m ∈ t, defPlus truncCap m := fun s t => by
    have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := defPlus truncCap)
    have h2 : 0 ≤ ∑ m ∈ s ∩ t, defPlus truncCap m := Finset.sum_nonneg fun _ _ => le_max_right _ _
    linarith
  have hbi : ∀ (s : Finset ℕ) (f : ℕ → Finset ℕ),
      ∑ m ∈ s.biUnion f, defPlus truncCap m ≤ ∑ i ∈ s, ∑ m ∈ f i, defPlus truncCap m := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (hun (f a) (s.biUnion f)).trans (add_le_add le_rfl ih)
  calc ∑ m ∈ Finset.range M, defPlus truncCap m
      ≤ ∑ m ∈ Finset.range (2 ^ 16) ∪
          (Finset.range M).biUnion (fun i => Finset.Ico ((2 : ℕ) ^ (2 ^ (i + 4))) ((2 : ℕ) ^ (2 ^ (i + 5)))),
          defPlus truncCap m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_max_right _ _
    _ ≤ (∑ m ∈ Finset.range (2 ^ 16), defPlus truncCap m) +
        ∑ m ∈ (Finset.range M).biUnion (fun i => Finset.Ico ((2 : ℕ) ^ (2 ^ (i + 4))) ((2 : ℕ) ^ (2 ^ (i + 5)))),
          defPlus truncCap m := hun _ _
    _ ≤ (∑ m ∈ Finset.range (2 ^ 16), defPlus truncCap m) +
        ∑ i ∈ Finset.range M, ∑ m ∈ Finset.Ico ((2 : ℕ) ^ (2 ^ (i + 4))) ((2 : ℕ) ^ (2 ^ (i + 5))),
          defPlus truncCap m := by
        gcongr; exact hbi _ _
    _ ≤ (∑ m ∈ Finset.range (2 ^ 16), defPlus truncCap m) +
        ∑ i ∈ Finset.range M, D₀ * (1 / 2 : ℝ) ^ (i + 4) := by
        gcongr with i _; exact hshell_def (i + 4) (by omega)
    _ = (∑ m ∈ Finset.range (2 ^ 16), defPlus truncCap m) + D₀ * ∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ (i + 4) := by
        rw [Finset.mul_sum]
    _ ≤ (∑ m ∈ Finset.range (2 ^ 16), defPlus truncCap m) + 2 * D₀ := by nlinarith

/-- Uniform Syracuse-layer lower bound for `truncCap` from Wave 34A's `syracuse_density_uniform_unit_floor`
and `syrRecip_step`! -/
private lemma truncCap_syracuse_floor {v : ℕ} (hv_odd : v % 2 = 1) (hv3 : ¬ 3 ∣ v) :
    ∃ η : ℝ, 0 < η ∧ ∀ n : ℕ,
      ENNReal.ofReal η ≤ ∑' x : ℕ,
        if x % 2 = 1 ∧ syrOdd x n = v ∧ ¬ 3 ∣ x then ENNReal.ofReal (truncCap x) else 0 := by
  obtain ⟨β, hβ_pos, hβ⟩ := syracuse_density_uniform_unit_floor
  set β₀ := min β 1
  have hβ₀_pos : 0 < β₀ := lt_min hβ_pos zero_lt_one
  -- Pointwise lower bound `β₀ / x ≤ truncCap x` for ALL `x ≥ 1` with `¬ 3 ∣ x`!
  have hpt_W : ∀ x : ℕ, 1 ≤ x → ¬ 3 ∣ x → β₀ / (x : ℝ) ≤ truncCap x := by
    intro x hx h3x
    unfold truncCap
    simp only [show x ≠ 0 by omega, ↓reduceIte]
    by_cases hlt : x < 16
    · simp only [hlt, h3x, ↓reduceIte]
      exact div_le_div_of_nonneg_right (min_le_right β 1) (Nat.cast_nonneg x)
    · simp only [hlt, ↓reduceIte]
      have hr2 : 2 ≤ shellIdx x := by
        have h1 : 4 ≤ Nat.log 2 x := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
        exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h1
      have hk1 : 1 ≤ 2 ^ (shellIdx x - 2) := Nat.one_le_pow _ _ (by decide)
      have hρ : β ≤ syrDensity (2 ^ (shellIdx x - 2)) x := by
        unfold syrDensity
        refine hβ _ hk1 (x : ZMod (3 ^ (2 ^ (shellIdx x - 2)))) ?_
        rw [ZMod.val_natCast]
        intro hdiv; apply h3x
        have h3dvd : 3 ∣ 3 ^ (2 ^ (shellIdx x - 2)) := dvd_pow_self 3 (by omega)
        have hdm := Nat.div_add_mod x (3 ^ (2 ^ (shellIdx x - 2)))
        have : 3 ∣ 3 ^ (2 ^ (shellIdx x - 2)) * (x / 3 ^ (2 ^ (shellIdx x - 2))) :=
          dvd_mul_of_dvd_left h3dvd _
        rw [← hdm]; exact dvd_add this hdiv
      have hL : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * shellIdx x) := one_le_pow₀ (by norm_num)
      exact div_le_div_of_nonneg_right (le_min ((min_le_left β 1).trans hρ) ((min_le_right β 1).trans hL))
        (Nat.cast_nonneg x)
  -- Induction on `n`: `ENNReal.ofReal (syrRecip (n + 1) y) ≤ 2 * ∑'_{x odd, syrOdd x n = y, ¬ 3 ∣ x} ofReal (1 / x)`!
  have hind : ∀ n y : ℕ,
      ENNReal.ofReal (syrRecip (n + 1) y) ≤
        2 * ∑' x : ℕ, if x % 2 = 1 ∧ syrOdd x n = y ∧ ¬ 3 ∣ x then ENNReal.ofReal (1 / (x : ℝ)) else 0 := by
    intro n
    induction n with
    | zero =>
      intro y
      simp only [syrOdd, Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter]
      by_cases hy : y % 2 = 1
      · by_cases h3 : 3 ∣ y
        · unfold syrRecip
          simp only [hy, ↓reduceIte]
          rw [syrDensity_zero_of_dvd_three le_rfl h3, zero_div, ENNReal.ofReal_zero]
          exact bot_le
        · rw [tsum_eq_single y (fun x hne => by simp [hne])]
          simp only [hy, h3, not_false_eq_true, and_self, ↓reduceIte]
          have hle : syrRecip 1 y ≤ 2 * (1 / (y : ℝ)) := by
            unfold syrRecip; simp only [hy, ↓reduceIte]
            have h2 := syrDensity_le_two_pow 1 y
            have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
            rw [pow_one] at h2
            rw [div_le_iff₀ hy_pos]; field_simp [hy_pos.ne']; linarith
          calc ENNReal.ofReal (syrRecip 1 y) ≤ ENNReal.ofReal (2 * (1 / (y : ℝ))) := ENNReal.ofReal_le_ofReal hle
            _ = 2 * ENNReal.ofReal (1 / (y : ℝ)) := by rw [ENNReal.ofReal_mul (by norm_num)]; simp
      · unfold syrRecip; simp only [hy, ↓reduceIte, ENNReal.ofReal_zero]; exact bot_le
    | succ n ih =>
      intro y
      have hstep := syrRecip_step_hasSum (n + 1) y
      have hnn : ∀ z : ℕ, 0 ≤ (if z % 2 = 1 ∧ syr z = y then rDisc z * syrRecip (n + 1) z else 0) := fun z => by
        by_cases hz : z % 2 = 1 ∧ syr z = y
        · simp only [hz.1, hz.2, and_self, ↓reduceIte]
          exact mul_nonneg (by unfold rDisc; positivity)
            (by unfold syrRecip; simp only [hz.1, ↓reduceIte]; exact div_nonneg (syrDensity_nonneg _ _) (Nat.cast_nonneg _))
        · simp only [hz, ↓reduceIte]; exact le_rfl
      have h1 : ENNReal.ofReal (syrRecip (n + 2) y) =
          ∑' z : ℕ, ENNReal.ofReal (if z % 2 = 1 ∧ syr z = y then rDisc z * syrRecip (n + 1) z else 0) := by
        rw [← hstep.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hstep.summable]
      rw [h1]
      have h2 : (∑' z : ℕ, ENNReal.ofReal (if z % 2 = 1 ∧ syr z = y then rDisc z * syrRecip (n + 1) z else 0)) ≤
          ∑' z : ℕ, if z % 2 = 1 ∧ syr z = y then ENNReal.ofReal (syrRecip (n + 1) z) else 0 := by
        refine tsum_le_tsum fun z => ?_
        by_cases hz : z % 2 = 1 ∧ syr z = y
        · simp only [hz.1, hz.2, and_self, ↓reduceIte]
          refine ENNReal.ofReal_le_ofReal ?_
          have hr1 : rDisc z ≤ 1 := by
            unfold rDisc; rw [div_le_one (by positivity)]; linarith
          have hsr_nn : 0 ≤ syrRecip (n + 1) z := by
            unfold syrRecip; simp only [hz.1, ↓reduceIte]; exact div_nonneg (syrDensity_nonneg _ _) (Nat.cast_nonneg _)
          nlinarith
        · simp only [hz, ↓reduceIte, ENNReal.ofReal_zero]; exact le_rfl
      have h3 : (∑' z : ℕ, if z % 2 = 1 ∧ syr z = y then ENNReal.ofReal (syrRecip (n + 1) z) else 0) ≤
          2 * ∑' z : ℕ, ∑' x : ℕ,
            if z % 2 = 1 ∧ syr z = y ∧ x % 2 = 1 ∧ syrOdd x n = z ∧ ¬ 3 ∣ x then
              ENNReal.ofReal (1 / (x : ℝ)) else 0 := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun z => ?_
        by_cases hz : z % 2 = 1 ∧ syr z = y
        · simp only [hz.1, hz.2, true_and, ↓reduceIte]
          exact ih z
        · simp only [hz, ↓reduceIte]
          have : ∀ x : ℕ, ¬ (z % 2 = 1 ∧ syr z = y ∧ x % 2 = 1 ∧ syrOdd x n = z ∧ ¬ 3 ∣ x) :=
            fun x h => hz ⟨h.1, h.2.1⟩
          simp [this]
      rw [tsum_comm] at h3
      refine h2.trans (h3.trans ?_)
      refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun x => ?_) (by positivity)
      by_cases hx : x % 2 = 1 ∧ syrOdd x (n + 1) = y ∧ ¬ 3 ∣ x
      · simp only [hx.1, hx.2.1, hx.2.2, not_false_eq_true, and_self, ↓reduceIte]
        rw [tsum_eq_single (syrOdd x n) (fun z hne => ite_eq_right fun h => hne h.2.2.2.1.symm)]
        have hodd_z : syrOdd x n % 2 = 1 := by
          cases n with
          | zero => exact hx.1
          | succ k => rw [syrOdd_succ_45b]; exact (syr_spec_45b _).2
        have hsyr_z : syr (syrOdd x n) = y := by rw [← syrOdd_succ_45b]; exact hx.2.1
        split_ifs with hc
        · exact le_rfl
        · exact absurd ⟨hodd_z, hsyr_z, trivial, rfl, trivial⟩ hc
      · simp only [hx, ↓reduceIte]
        have hzero : ∀ z : ℕ, ¬ (z % 2 = 1 ∧ syr z = y ∧ x % 2 = 1 ∧ syrOdd x n = z ∧ ¬ 3 ∣ x) := by
          intro z h; apply hx
          refine ⟨h.2.2.1, ?_, h.2.2.2.2⟩
          rw [syrOdd_succ_45b, h.2.2.2.1, h.2.1]
        simp [hzero]
  -- Combine `hind n v` with `syrRecip (n + 1) v ≥ β / v` and `truncCap x ≥ β₀ / x`!
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
  refine ⟨β₀ * β / (2 * (v : ℝ)), by positivity, fun n => ?_⟩
  have hv_floor : β / (v : ℝ) ≤ syrRecip (n + 1) v := by
    unfold syrRecip; simp only [hv_odd, ↓reduceIte]
    refine div_le_div_of_nonneg_right ?_ hv_pos.le
    unfold syrDensity
    refine hβ (n + 1) (by omega) (v : ZMod (3 ^ (n + 1))) ?_
    rw [ZMod.val_natCast]; intro hd; apply hv3
    have h3d : 3 ∣ 3 ^ (n + 1) := dvd_pow_self 3 (by omega)
    have hdm := Nat.div_add_mod v (3 ^ (n + 1))
    rw [← hdm]; exact dvd_add (dvd_mul_of_dvd_left h3d _) hd
  have h1 : ENNReal.ofReal (β / (v : ℝ)) ≤
      2 * ∑' x : ℕ, if x % 2 = 1 ∧ syrOdd x n = v ∧ ¬ 3 ∣ x then ENNReal.ofReal (1 / (x : ℝ)) else 0 :=
    (ENNReal.ofReal_le_ofReal hv_floor).trans (hind n v)
  have h2 : ENNReal.ofReal (β₀ / 2) * ENNReal.ofReal (β / (v : ℝ)) ≤
      ENNReal.ofReal (β₀ / 2) *
        (2 * ∑' x : ℕ, if x % 2 = 1 ∧ syrOdd x n = v ∧ ¬ 3 ∣ x then ENNReal.ofReal (1 / (x : ℝ)) else 0) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hL : ENNReal.ofReal (β₀ * β / (2 * (v : ℝ))) = ENNReal.ofReal (β₀ / 2) * ENNReal.ofReal (β / (v : ℝ)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hR : ENNReal.ofReal (β₀ / 2) *
        (2 * ∑' x : ℕ, if x % 2 = 1 ∧ syrOdd x n = v ∧ ¬ 3 ∣ x then ENNReal.ofReal (1 / (x : ℝ)) else 0) =
      ∑' x : ℕ, if x % 2 = 1 ∧ syrOdd x n = v ∧ ¬ 3 ∣ x then ENNReal.ofReal (β₀ / (x : ℝ)) else 0 := by
    rw [← mul_assoc, show ENNReal.ofReal (β₀ / 2) * 2 = ENNReal.ofReal β₀ by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    split_ifs
    · rw [← ENNReal.ofReal_mul hβ₀_pos.le]; congr 1; ring
    · simp
  rw [hL]
  refine h2.trans ?_
  rw [hR]
  refine tsum_le_tsum fun x => ?_
  split_ifs with hx
  · exact ENNReal.ofReal_le_ofReal (hpt_W x (by omega) hx.2.2)
  · exact le_rfl

/-- Modular builder for a single cancelled twin current `j_r` supported inside
`InConeT (twinU r) ∪ InConeT (twinW r) ∪ twinBridge r`. -/
private lemma twin_cancelled_current_exists {b : ℝ}
    (hW_nn : ∀ n, 0 ≤ truncCap n)
    (hW_zero3 : ∀ n, 3 ∣ n → truncCap n = 0)
    (hW_pos : ∀ x, 1 ≤ x → ¬ 3 ∣ x → 0 < truncCap x)
    (hdef_sum : Summable (defPlus truncCap))
    (hE_W : energyENN b truncCap < ⊤) (r : ℕ) :
    ∃ j : ℕ → ℝ,
      IsGroundedConserved j ∧
      energyENN b j < ⊤ ∧
      j (twinU r) = 1 ∧
      (∀ n, j n ≠ 0 → InConeT (twinU r) n ∨ InConeT (twinW r) n ∨ n ∈ twinBridge r) := by
  have ht := twin_basin_of_one_properties r
  obtain ⟨hu_odd, hw_odd, hu3, hw3, hTu, hTw, -, -, hu_np, hw_np, -⟩ := ht
  have hpos_cone : ∀ {v : ℕ}, IsNonperiodicShortcut v → ∀ x, InConeT v x → ¬ 3 ∣ x → 0 < truncCap x := by
    intro v hv x ⟨d, hd⟩ h3x
    have hx1 : 1 ≤ x := by
      by_contra h0; have : x = 0 := by omega
      rw [this, T_iter_zero] at hd; have := hv.1; omega
    exact hW_pos x hx1 h3x
  obtain ⟨hCu, f_u, hfu_v, hfu_supp, hfu_bd, hfu_cons⟩ :=
    sustainable_capacity_inverse_flow hW_nn hW_zero3 (Nat.odd_iff.mp hu_odd) hu_np hu3
      (hpos_cone hu_np) hdef_sum (truncCap_syracuse_floor (Nat.odd_iff.mp hu_odd) hu3)
  obtain ⟨hCw, f_w, hfw_v, hfw_supp, hfw_bd, hfw_cons⟩ :=
    sustainable_capacity_inverse_flow hW_nn hW_zero3 (Nat.odd_iff.mp hw_odd) hw_np hw3
      (hpos_cone hw_np) hdef_sum (truncCap_syracuse_floor (Nat.odd_iff.mp hw_odd) hw3)
  set j : ℕ → ℝ := fun n =>
    f_u n - f_w n - if n ∈ twinBridge r then 1 else 0
  have hdisj := twin_cones_pairwise_disjoint
  have hsupp : ∀ n, j n ≠ 0 → InConeT (twinU r) n ∨ InConeT (twinW r) n ∨ n ∈ twinBridge r := by
    intro n hne
    by_contra hnot
    push Not at hnot
    apply hne; dsimp only [j]
    rw [hfu_supp n hnot.1, hfw_supp n hnot.2.1]; simp [hnot.2.2]
  have hju : j (twinU r) = 1 := by
    dsimp only [j]
    have hnot_w : ¬ InConeT (twinW r) (twinU r) := fun h => hdisj.1 r r (twinU r) ⟨0, rfl⟩ h
    have hnot_br : twinU r ∉ twinBridge r := fun h => (hdisj.2.2.2.1 r r (twinU r) h).1 ⟨0, rfl⟩
    rw [hfu_v, hfw_supp _ hnot_w]; simp [hnot_br]
  have hjw : j (twinW r) = -1 := by
    dsimp only [j]
    have hnot_u : ¬ InConeT (twinU r) (twinW r) := fun h => hdisj.1 r r (twinW r) h ⟨0, rfl⟩
    have hnot_br : twinW r ∉ twinBridge r := fun h => (hdisj.2.2.2.1 r r (twinW r) h).2 ⟨0, rfl⟩
    rw [hfu_supp _ hnot_u, hfw_v]; simp [hnot_br]
  have hj_br : ∀ n ∈ twinBridge r, j n = -1 := by
    intro n hbr
    dsimp only [j]
    have hno := hdisj.2.2.2.1 r r n hbr
    rw [hfu_supp _ hno.1, hfw_supp _ hno.2]; simp [hbr]
  have hv_ge8 : 8 ≤ twinV r := by
    unfold twinV; calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (6 * r + 3) := Nat.pow_le_pow_right (by decide) (by omega)
  have hv9 : twinV r % 9 = 8 := two_pow_six_mul_add_three_mod_nine r
  have hnot_01 : ∀ c : ℕ, c ≤ 1 → ¬ InConeT (twinU r) c ∧ ¬ InConeT (twinW r) c ∧ c ∉ twinBridge r := by
    intro c hc
    have hc_not_u : ¬ InConeT (twinU r) c := by
      rintro ⟨k, hk⟩
      cases c with
      | zero => rw [T_iter_zero] at hk; have := hu_np.1; omega
      | succ c' =>
        have : c' = 0 := by omega
        subst this
        obtain ⟨e, he⟩ := T_two_pow_is_two_pow k 0
        have hu_ge : 3 ≤ twinU r := by unfold twinU; omega
        exact not_two_pow_of_odd_ge_three (Nat.odd_iff.mp hu_odd) hu_ge e (hk.symm.trans he)
    have hc_not_w : ¬ InConeT (twinW r) c := by
      rintro ⟨k, hk⟩
      cases c with
      | zero => rw [T_iter_zero] at hk; have := hw_np.1; omega
      | succ c' =>
        have : c' = 0 := by omega
        subst this
        obtain ⟨e, he⟩ := T_two_pow_is_two_pow k 0
        have hw_ge : 3 ≤ twinW r := by unfold twinW; omega
        exact not_two_pow_of_odd_ge_three (Nat.odd_iff.mp hw_odd) hw_ge e (hk.symm.trans he)
    have hc_not_br : c ∉ twinBridge r := by
      unfold twinBridge; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    exact ⟨hc_not_u, hc_not_w, hc_not_br⟩
  have hj0 : j 0 = 0 := by
    have h := hnot_01 0 (by omega)
    by_contra hne
    rcases hsupp 0 hne with a | a | a
    · exact h.1 a
    · exact h.2.1 a
    · exact h.2.2 a
  have hj1 : j 1 = 0 := by
    have h := hnot_01 1 le_rfl
    by_contra hne
    rcases hsupp 1 hne with a | a | a
    · exact h.1 a
    · exact h.2.1 a
    · exact h.2.2 a
  have hcons : ∀ m ≥ 1, currOp j m = 0 := by
    intro m hm
    have hchild_cone : ∀ {v c : ℕ}, InConeT v m → T c = m → InConeT v c := by
      intro v c ⟨d, hd⟩ hTc; exact ⟨d + 1, by rw [Function.iterate_succ_apply, hTc, hd]⟩
    have hj_of_u : ∀ x, InConeT (twinU r) x → j x = f_u x := fun x hx => by
      have hnw : ¬ InConeT (twinW r) x := fun h => hdisj.1 r r x hx h
      have hnbr : x ∉ twinBridge r := fun h => (hdisj.2.2.2.1 r r x h).1 hx
      dsimp only [j]; rw [hfw_supp x hnw]; simp [hnbr]
    have hj_of_w : ∀ x, InConeT (twinW r) x → j x = -f_w x := fun x hx => by
      have hnu : ¬ InConeT (twinU r) x := fun h => hdisj.1 r r x h hx
      have hnbr : x ∉ twinBridge r := fun h => (hdisj.2.2.2.1 r r x h).2 hx
      dsimp only [j]; rw [hfu_supp x hnu]; simp [hnbr]
    by_cases hmu : InConeT (twinU r) m
    · have h2m_u := hchild_cone hmu ((T_preimages_iff hm).mpr (Or.inl rfl))
      have hcons_u := hfu_cons m hmu
      unfold currOp at hcons_u ⊢
      rw [hj_of_u m hmu, hj_of_u (2 * m) h2m_u]
      by_cases h3 : m % 3 = 2
      · have hu_u := hchild_cone hmu ((T_preimages_iff hm).mpr (Or.inr ⟨h3, rfl⟩))
        simp only [h3, ↓reduceIte] at hcons_u ⊢
        rw [hj_of_u _ hu_u]; exact hcons_u
      · simp only [h3, ↓reduceIte, sub_zero] at hcons_u ⊢; exact hcons_u
    · by_cases hmw : InConeT (twinW r) m
      · have h2m_w := hchild_cone hmw ((T_preimages_iff hm).mpr (Or.inl rfl))
        have hcons_w := hfw_cons m hmw
        unfold currOp at hcons_w ⊢
        rw [hj_of_w m hmw, hj_of_w (2 * m) h2m_w]
        by_cases h3 : m % 3 = 2
        · have hu_w := hchild_cone hmw ((T_preimages_iff hm).mpr (Or.inr ⟨h3, rfl⟩))
          simp only [h3, ↓reduceIte] at hcons_w ⊢
          rw [hj_of_w _ hu_w]; linarith
        · simp only [h3, ↓reduceIte, sub_zero] at hcons_w ⊢; linarith
      · have hchild_eq : ∀ {c : ℕ}, T c = m →
            (InConeT (twinU r) c → c = twinU r ∧ m = twinV r) ∧
            (InConeT (twinW r) c → c = twinW r ∧ m = 16 * twinV r) := by
          intro c hTc
          constructor
          · rintro ⟨d, hd⟩
            cases d with
            | zero => simp only [Function.iterate_zero_apply] at hd; exact ⟨hd, by rw [← hTc, hd, hTu]⟩
            | succ d => exfalso; exact hmu ⟨d, by rw [Function.iterate_succ_apply, hTc] at hd; exact hd⟩
          · rintro ⟨d, hd⟩
            cases d with
            | zero => simp only [Function.iterate_zero_apply] at hd; exact ⟨hd, by rw [← hTc, hd, hTw]⟩
            | succ d => exfalso; exact hmw ⟨d, by rw [Function.iterate_succ_apply, hTc] at hd; exact hd⟩
        have h2m_not_u : ¬ InConeT (twinU r) (2 * m) := fun h => by
          have := (hchild_eq ((T_preimages_iff hm).mpr (Or.inl rfl))).1 h
          have hodd := Nat.odd_iff.mp hu_odd; omega
        have h2m_not_w : ¬ InConeT (twinW r) (2 * m) := fun h => by
          have := (hchild_eq ((T_preimages_iff hm).mpr (Or.inl rfl))).2 h
          have hodd := Nat.odd_iff.mp hw_odd; omega
        by_cases hmV : m = twinV r
        · subst hmV
          have hnot_br : twinV r ∉ twinBridge r := by
            unfold twinBridge; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          have h2V_br : 2 * twinV r ∈ twinBridge r := by unfold twinBridge; simp
          have hV3 : twinV r % 3 = 2 := by omega
          unfold currOp; simp only [hV3, ↓reduceIte]
          have hjm : j (twinV r) = 0 := by
            dsimp only [j]; rw [hfu_supp _ hmu, hfw_supp _ hmw]; simp [hnot_br]
          have hj2m : j (2 * twinV r) = -1 := hj_br _ h2V_br
          change j (twinV r) - j (2 * twinV r) - j (twinU r) = 0
          rw [hjm, hj2m, hju]; ring
        · by_cases hm16V : m = 16 * twinV r
          · subst hm16V
            have hbr : 16 * twinV r ∈ twinBridge r := by unfold twinBridge; simp
            have h32_not_br : 2 * (16 * twinV r) ∉ twinBridge r := by
              unfold twinBridge; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
            have h16_3 : (16 * twinV r) % 3 = 2 := by omega
            unfold currOp; simp only [h16_3, ↓reduceIte]
            have hjm : j (16 * twinV r) = -1 := hj_br _ hbr
            have hj32 : j (2 * (16 * twinV r)) = 0 := by
              dsimp only [j]; rw [hfu_supp _ h2m_not_u, hfw_supp _ h2m_not_w]; simp [h32_not_br]
            have hu_eq : (2 * (16 * twinV r) - 1) / 3 = twinW r := by unfold twinW; omega
            rw [hu_eq, hjm, hj32, hjw]; ring
          · have hodd_j0 : m % 3 = 2 → j ((2 * m - 1) / 3) = 0 := by
              intro h3
              have hTc : T ((2 * m - 1) / 3) = m := (T_preimages_iff hm).mpr (Or.inr ⟨h3, rfl⟩)
              have hcu : ¬ InConeT (twinU r) ((2 * m - 1) / 3) := fun h => hmV ((hchild_eq hTc).1 h).2
              have hcw : ¬ InConeT (twinW r) ((2 * m - 1) / 3) := fun h => hm16V ((hchild_eq hTc).2 h).2
              have hcbr : (2 * m - 1) / 3 ∉ twinBridge r := by
                unfold twinBridge; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
              dsimp only [j]; rw [hfu_supp _ hcu, hfw_supp _ hcw]; simp [hcbr]
            by_cases hmbr : m ∈ twinBridge r
            · have h2mbr : 2 * m ∈ twinBridge r := by
                unfold twinBridge at hmbr ⊢
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmbr ⊢; omega
              unfold currOp; rw [hj_br m hmbr, hj_br (2 * m) h2mbr]
              split_ifs with h3
              · rw [hodd_j0 h3]; ring
              · ring
            · have h2m_not_br : 2 * m ∉ twinBridge r := by
                unfold twinBridge at hmbr ⊢
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmbr ⊢; omega
              have hjm : j m = 0 := by
                dsimp only [j]; rw [hfu_supp _ hmu, hfw_supp _ hmw]; simp [hmbr]
              have hj2m : j (2 * m) = 0 := by
                dsimp only [j]; rw [hfu_supp _ h2m_not_u, hfw_supp _ h2m_not_w]; simp [h2m_not_br]
              unfold currOp; rw [hjm, hj2m]
              split_ifs with h3
              · rw [hodd_j0 h3]; ring
              · ring
  have hE_j : energyENN b j < ⊤ := by
    set M_r : ℝ := max (1 / capLim truncCap (twinU r)) (1 / capLim truncCap (twinW r))
    have hpt_E : ∀ n : ℕ, energyTerm b j n ≤
        ENNReal.ofReal (M_r ^ 2) * energyTerm b truncCap n +
        if n ∈ twinBridge r then energyTerm b j n else 0 := by
      intro n
      by_cases hbr : n ∈ twinBridge r
      · simp [hbr]
      · simp only [hbr, ↓reduceIte, add_zero]
        have hj_le : |j n| ≤ M_r * truncCap n := by
          dsimp only [j]; simp only [hbr, ↓reduceIte, sub_zero]
          by_cases hnu : InConeT (twinU r) n
          · have hnw : ¬ InConeT (twinW r) n := fun h => hdisj.1 r r n hnu h
            rw [hfw_supp n hnw, sub_zero, abs_of_nonneg (hfu_bd n).1]
            calc f_u n ≤ truncCap n / capLim truncCap (twinU r) := (hfu_bd n).2
              _ = (1 / capLim truncCap (twinU r)) * truncCap n := by ring
              _ ≤ M_r * truncCap n := mul_le_mul_of_nonneg_right (le_max_left _ _) (hW_nn n)
          · rw [hfu_supp n hnu, zero_sub, abs_neg, abs_of_nonneg (hfw_bd n).1]
            calc f_w n ≤ truncCap n / capLim truncCap (twinW r) := (hfw_bd n).2
              _ = (1 / capLim truncCap (twinW r)) * truncCap n := by ring
              _ ≤ M_r * truncCap n := mul_le_mul_of_nonneg_right (le_max_right _ _) (hW_nn n)
        unfold energyTerm
        split_ifs with h16
        · rw [← ENNReal.ofReal_mul (sq_nonneg M_r)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsq : |j n| ^ 2 ≤ M_r ^ 2 * |truncCap n| ^ 2 := by
            rw [abs_of_nonneg (hW_nn n), ← mul_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) hj_le 2
          have hden_pos : 0 < Real.log (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ b := by
            have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h16
            have hlogn : 1 < Real.log (n : ℝ) := by
              have h1 := Real.log_le_log (by positivity) (show (2 : ℝ) ^ 4 ≤ (n : ℝ) by norm_num; linarith)
              rw [Real.log_pow] at h1; push_cast at h1
              have := Real.log_two_gt_d9; linarith
            exact mul_pos (by linarith) (Real.rpow_pos_of_pos (Real.log_pos hlogn) b)
          calc (n : ℝ) * |j n| ^ 2 / (Real.log (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ b)
              ≤ (n : ℝ) * (M_r ^ 2 * |truncCap n| ^ 2) / (Real.log (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ b) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg n)) hden_pos.le
            _ = M_r ^ 2 * ((n : ℝ) * |truncCap n| ^ 2 / (Real.log (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ b)) := by ring
        · simp
    have htot : energyENN b j ≤
        ENNReal.ofReal (M_r ^ 2) * energyENN b truncCap +
        ∑ n ∈ twinBridge r, energyTerm b j n := by
      unfold energyENN
      calc ∑' n : ℕ, energyTerm b j n
          ≤ ∑' n : ℕ, (ENNReal.ofReal (M_r ^ 2) * energyTerm b truncCap n +
              if n ∈ twinBridge r then energyTerm b j n else 0) := tsum_le_tsum hpt_E
        _ = ENNReal.ofReal (M_r ^ 2) * (∑' n : ℕ, energyTerm b truncCap n) +
              ∑' n : ℕ, if n ∈ twinBridge r then energyTerm b j n else 0 := by
            rw [tsum_add, ENNReal.tsum_mul_left]
        _ = ENNReal.ofReal (M_r ^ 2) * (∑' n : ℕ, energyTerm b truncCap n) +
              ∑ n ∈ twinBridge r, energyTerm b j n := by
            congr 1
            rw [tsum_eq_sum (s := twinBridge r) (fun n hn => by simp [hn])]
            exact Finset.sum_congr rfl fun n hn => by simp [hn]
    have h1_lt : ENNReal.ofReal (M_r ^ 2) * energyENN b truncCap < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE_W
    have h2_lt : (∑ n ∈ twinBridge r, energyTerm b j n) < ⊤ :=
      ENNReal.sum_lt_top.mpr fun n _ => by unfold energyTerm; split_ifs <;> simp
    exact lt_of_le_of_lt htot (ENNReal.add_lt_top.mpr ⟨h1_lt, h2_lt⟩)
  exact ⟨j, ⟨hj0, hj1, hcons⟩, hE_j, hju, hsupp⟩

/-- **Pillar 3 Main Theorem (Test 31 Barrier for ALL `b > 2` — Infinite-Dimensional Exact Spurious Conserved Currents Inside `Basin(1)`):**
Under the explicit zero-axiom weak-`L^2` tail hypothesis `HasTernaryWeakL2Tail`, for EVERY real exponent `b > 2`
there exists an infinite `ℝ`-linearly independent family `J : ℕ → (ℕ → ℝ)` of nonzero grounded conserved
currents supported **entirely inside the known basin of `1`** on frozen `Collatz.iter`, each having finite
`E_b`-energy `energyENN b (J r) < ⊤`! -/
theorem test31_supercritical_infinite_dim_basin_currents (htail : HasTernaryWeakL2Tail)
    (b : ℝ) (hb : 2 < b) :
    ∃ J : ℕ → (ℕ → ℝ),
      LinearIndependent ℝ J ∧
      ∀ r : ℕ,
        IsGroundedConserved (J r) ∧
        energyENN b (J r) < ⊤ ∧
        J r ≠ 0 ∧
        (∀ n, J r n ≠ 0 → InBasinOfOne n) := by
  have hW_nn : ∀ n, 0 ≤ truncCap n := fun n => by
    unfold truncCap
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      by_cases h16 : n < 16
      · simp only [h16, ↓reduceIte]; split_ifs <;> positivity
      · simp only [h16, ↓reduceIte]
        exact div_nonneg (le_min (syrDensity_nonneg _ _) (by positivity)) (Nat.cast_nonneg n)
  have hW_zero3 : ∀ n, 3 ∣ n → truncCap n = 0 := fun n h3 => by
    unfold truncCap
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      by_cases h16 : n < 16
      · simp [h16, h3]
      · simp only [h16, ↓reduceIte]
        have hρ0 : syrDensity (2 ^ (shellIdx n - 2)) n = 0 :=
          syrDensity_zero_of_dvd_three (Nat.one_le_pow _ _ (by decide)) h3
        rw [hρ0, min_eq_left (by positivity), zero_div]
  have hW_pos : ∀ x, 1 ≤ x → ¬ 3 ∣ x → 0 < truncCap x := by
    obtain ⟨β, hβ_pos, hβ⟩ := syracuse_density_uniform_unit_floor
    intro x hx h3x
    unfold truncCap
    simp only [show x ≠ 0 by omega, ↓reduceIte]
    by_cases h16 : x < 16
    · simp only [h16, h3x, ↓reduceIte]
      exact div_pos zero_lt_one (by exact_mod_cast (show 0 < x by omega))
    · simp only [h16, ↓reduceIte]
      have hρ : β ≤ syrDensity (2 ^ (shellIdx x - 2)) x := by
        unfold syrDensity
        refine hβ _ (Nat.one_le_pow _ _ (by decide)) _ ?_
        rw [ZMod.val_natCast]; intro hd; apply h3x
        have h3d : 3 ∣ 3 ^ (2 ^ (shellIdx x - 2)) :=
          dvd_pow_self 3 (Nat.ne_of_gt (Nat.one_le_pow _ _ (by decide)))
        have hdm := Nat.div_add_mod x (3 ^ (2 ^ (shellIdx x - 2)))
        rw [← hdm]; exact dvd_add (dvd_mul_of_dvd_left h3d _) hd
      exact div_pos (lt_min (lt_of_lt_of_le hβ_pos hρ) (by positivity)) (by exact_mod_cast (show 0 < x by omega))
  have hdef_sum : Summable (defPlus truncCap) := truncCap_defPlus_summable htail
  have hE_W : energyENN b truncCap < ⊤ := truncCap_energy_lt_top htail hb
  have hbuild : ∀ r : ℕ, ∃ j : ℕ → ℝ,
      IsGroundedConserved j ∧
      energyENN b j < ⊤ ∧
      j (twinU r) = 1 ∧
      (∀ n, j n ≠ 0 → InConeT (twinU r) n ∨ InConeT (twinW r) n ∨ n ∈ twinBridge r) :=
    twin_cancelled_current_exists hW_nn hW_zero3 hW_pos hdef_sum hE_W
  -- Choose `J r` via `Classical.choose` and prove `LinearIndependent ℝ J` via evaluation at `twinU r`!
  let J : ℕ → (ℕ → ℝ) := fun r => (hbuild r).choose
  have hJ_spec : ∀ r, IsGroundedConserved (J r) ∧ energyENN b (J r) < ⊤ ∧
      J r (twinU r) = 1 ∧
      (∀ n, J r n ≠ 0 → InConeT (twinU r) n ∨ InConeT (twinW r) n ∨ n ∈ twinBridge r) :=
    fun r => (hbuild r).choose_spec
  have hJ_diag : ∀ r s, r ≠ s → J s (twinU r) = 0 := by
    intro r s hne
    by_contra hne0
    have hdisj := twin_cones_pairwise_disjoint
    rcases (hJ_spec s).2.2.2 (twinU r) hne0 with h1 | h2 | h3
    · exact hdisj.2.1 r s (twinU r) hne ⟨0, rfl⟩ h1
    · exact hdisj.1 r s (twinU r) ⟨0, rfl⟩ h2
    · exact (hdisj.2.2.2.1 r s (twinU r) h3).1 ⟨0, rfl⟩
  have hlin : LinearIndependent ℝ J := by
    rw [linearIndependent_iff']
    intro s g hg r hr
    have h := congrFun hg (twinU r)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [Finset.sum_eq_single r (fun i _ hne => by rw [hJ_diag r i hne.symm, mul_zero])
      (fun hnot => absurd hr hnot), (hJ_spec r).2.2.1, mul_one] at h
    exact h
  refine ⟨J, hlin, fun r => ?_⟩
  refine ⟨(hJ_spec r).1, (hJ_spec r).2.1, ?_, fun n hn => ?_⟩
  · intro h0; have := (hJ_spec r).2.2.1; rw [h0] at this; norm_num at this
  · exact (twin_basin_of_one_properties r).2.2.2.2.2.2.2.2.2.2 n ((hJ_spec r).2.2.2 n hn)

end Pillar3Test31Barrier

/-! ## Wave 45B Master Summary Theorem -/

/-- **Wave 45B Master Theorem:** Unites all three unconditional pillars (with Pillar 3 taking
the explicit zero-axiom weak-`L²` tail hypothesis `HasTernaryWeakL2Tail`):
1. Exponential-modulus covering for `log₂ m ≤ (2/3 (log₂ 3 - 1) - η) K` + `K=41, S=65, b=29` witness;
2. Test 31 positive threshold `b ≤ 2`: trivial finite-`E_b`-energy kernel `↔ NoNontrivialCollatzCycles`
   directly on frozen `Collatz.iter`, powered by linear ternary second moment `M_k ≥ 1 + c₁ k`;
3. Test 31 barrier `b > 2`: infinite linearly independent family of nonzero finite-`E_b`-energy
   grounded conserved currents supported strictly inside `Basin(1)` on frozen `Collatz.iter`. -/
theorem wave45b_master :
    (∀ η : ℝ, 0 < η →
      ∃ K₀ : ℕ, ∃ c_η : ℝ, 0 < c_η ∧
        ∀ K : ℕ, K₀ ≤ K → ∀ (m : ℕ) [NeZero m], Nat.Coprime m 6 →
          Real.logb 2 (m : ℝ) ≤ ((2 / 3 : ℝ) * (Real.logb 2 3 - 1) - η) * (K : ℝ) →
          ∀ r : ZMod m, ∃ a : List ℕ,
            IsCorridorWord K a ∧ IsStrictRaney a ∧ IsPrimitiveWord a ∧
            IsDispersed c_η a ∧ (cycQ 3 a : ZMod m) = r) ∧
    (redDenom 3 witness41 = 29 ∧ (29 : ℤ) ^ 12 < cycD 3 witness41 ∧
      ∀ r, 1 ≤ r → r < 41 → 17 ≤ cyclicLagExceptions witness41 r) ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ k : ℕ, 1 + c₁ * (k : ℝ) ≤ ternarySecondMoment k) ∧
    (∀ b : ℝ, b ≤ 2 →
      ((∀ j : ℕ → ℝ, IsGroundedConserved j → energyENN b j < ⊤ → j = 0) ↔
        NoNontrivialCollatzCycles)) ∧
    (HasTernaryWeakL2Tail → ∀ b : ℝ, 2 < b →
      ∃ J : ℕ → (ℕ → ℝ), LinearIndependent ℝ J ∧
        ∀ r : ℕ, IsGroundedConserved (J r) ∧ energyENN b (J r) < ⊤ ∧
          J r ≠ 0 ∧ (∀ n, J r n ≠ 0 → InBasinOfOne n)) := by
  refine ⟨exponential_modulus_covering_theorem, ?_, ternary_second_moment_linear_lower,
    test31_critical_weighted_current_iff_no_nontrivial_cycles,
    test31_supercritical_infinite_dim_basin_currents⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hred, hlt12, -, hlag17, -⟩ :=
    dispersed_coprime_witness_41_65_29
  exact ⟨hred, hlt12, hlag17⟩

end Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31

/-! ## Axiom Verification (all public theorems and lemmas) -/

#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.comp_cycQ_injective
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.hypergeom_moment_le
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.stage1ExpConst_bounds
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.expected_sqrt_cycQ_le
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.choose_two_k_pred_ge
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.expected_bigPartCount_le
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.goodBlockSet_card_ge
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.blockFourier_norm_le_one
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.block_fourier_l2_le
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.isPrimitive_of_isDispersed
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.exists_dispersed_binary_pattern
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.high_conductor_spacer_injective
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.high_conductor_avg_bound
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.switchPhase_le_cos_pi_div_17
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.low_conductor_run_escape
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.low_conductor_switch_prod_le
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.exponential_modulus_covering_theorem
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.almost_primality_of_dispersed_height_lower
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.dispersed_coprime_witness_41_65_29
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.syrDensity_shortcut_step
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.ternary_second_moment_increment
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.ternary_second_moment_exact_values
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.ternary_second_moment_linear_lower
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.quinticDensity_shortcut_step
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.quintic_second_moment_supercritical
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.critical_off_cycle_shell_energy_lower
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.test31_critical_weighted_current_iff_no_nontrivial_cycles
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.twin_basin_of_one_properties
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.twin_cones_pairwise_disjoint
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.sustainable_capacity_inverse_flow
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.test31_supercritical_infinite_dim_basin_currents
#print axioms Collatz.Wave45.ExponentialModulusCoveringAndCriticalCurrentTest31.wave45b_master
