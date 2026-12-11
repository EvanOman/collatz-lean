import Collatz.Statement
import Collatz.Wave19.KrasikovLagariasLPAndReachOne81
import Collatz.Wave21.KrasikovBeyond84AndPrimalWall
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Wave 22C — Monks (2006) Universal AP Sufficiency, `N^{17/20}` AP Basin Density, Farkas (2005) Inverse Semigroups & Multi-Basin AP Mixing Barrier

This module formalizes four pillars directly on top of frozen `Collatz.Statement` (`Collatz.iter`),
Wave 19F (`Collatz.Wave19.KrasikovLagariasLPAndReachOne81`), and Wave 21A
(`Collatz.Wave21.KrasikovBeyond84AndPrimalWall`), using strictly targeted imports (zero monolithic
`import Mathlib`), zero `sorry` / `admit` / `native_decide` / custom `axiom`, and zero warnings:

## Pillar 1 — Full Universal Monks (2006) Arithmetic-Progression Sufficiency on Frozen `Collatz.iter`
- **`collatz_ap_infinitely_many_ancestors`:** For every `m ≥ 1` with `3 ∤ m`, every `A ≥ 1`, and
  every `B : ℕ`, there exist infinitely many `x ≡ B [MOD A]` reaching `m` (`∃ t, Collatz.iter t x = m`).
- **`collatz_ap_infinitely_many_coalesce`:** For every `m ≥ 1` (including `3 ∣ m`), every `A ≥ 1`,
  and every `B : ℕ`, there exist infinitely many `x ≡ B [MOD A]` coalescing with the orbit of `m`.
- **`monks_every_ap_sufficient` & `monks_cofinite_ap_sufficient`:** For every `A ≥ 1` and `B : ℕ`,
  if all (or all sufficiently large) positive integers in `A * n + B` reach `1` under frozen
  `Collatz.iter`, then `Collatz.Conjecture` holds.

## Pillar 2 — Quantitative `Basin(1) ∩ (A ℕ + B)` Power-Law Density (`≥ c_{A,B} · N^{17/20}` = `N^{0.85}`)
- **`collatz_ap_uniform_affine_lift`:** Uniform linear backward-lifting family on `Finset.range Q`
  mapping every residue class `m % Q = r` (`3 ∤ r`) injectively into `A ℕ + B` while preserving
  `ReachesOne` with a bounded linear multiplier `D(A, B)`.
- **`collatz_ap_reach_one_lower_bound_85`, `collatz_ap_reach_one_nat_power_85`,
  `collatz_ap_index_reach_one_lower_bound_85`, `collatz_ap_basin_one_beyond_84`:**
  Wires the uniform lift to Wave 21A's `krasikov_lagarias_nonMult3_lower_85`, proving that EVERY
  arithmetic progression `A ℕ + B` contains `≥ c_{A,B} · N^{17/20}` (`N^{0.85}`, strictly past
  `0.84 = 21/25`) reach-1 integers up to `N` (for all `N ≥ N₀(A, B)`), both by value and by index.

## Pillar 3 — Inverse Collatz Semigroup & Farkas (2005) Solvable Twins
- **`InvCollatzSet`, `invCollatzSet_iff_reachesOne`, `collatz_iff_invCollatzSet_univ`:**
  Exact inductive characterization of `Basin(1)` via `1`, `n ↦ 2n`, and `(3n + 1) ↦ n` (`n` odd).
- **`Farkas2m1Set` (`farkas2m1Set_eq_pos`) & `Farkas3m1Set` (`farkas3m1Set_eq_pos`):**
  Adding ONLY a single extra backward generator (`2n - 1 ↦ n` or `3n - 1 ↦ n`) collapses the
  entire generated set to `ℕ⁺` in four lines of strong induction — pinpointing the exact algebraic
  deficit separating Farkas's solved twins from `Collatz.Conjecture`.
- **`MultClosure` (`invCollatzSet_mem_collatzMultSemigroup`,
  `farkas2m1_multSemigroup_contains_all_pos`, `farkas3m1_multSemigroup_contains_all_pos`):**
  Multiplicative semigroup formulation over `ℚ` (Applegate–Lagarias / Farkas).

## Pillar 4 — Productive Tension / Red-Team Control (`3n - 1` & `5n + 1` Universal AP Basin-Mixing Barrier)
- **`three_n_minus_one_ap_hits_all_three_basins` & `three_n_minus_one_no_ap_in_basin_one`:**
  Under `3n - 1`, EVERY arithmetic progression `A ℕ + B` hits all three disjoint cycle basins
  `BasinMinus(1)`, `BasinMinus(5)`, and `BasinMinus(17)` infinitely often; hence NO AP lies inside
  `BasinMinus(1)`.
- **`five_n_plus_one_ap_hits_all_three_basins` & `five_n_plus_one_no_ap_in_basin_one`:**
  Under `5n + 1`, EVERY arithmetic progression `A ℕ + B` hits all three disjoint cycle basins
  `BasinFive(1)`, `BasinFive(13)`, and `BasinFive(17)` infinitely often; hence NO AP lies inside
  `BasinFive(1)`.
- **`ap_sufficiency_basin_mixing_barrier`:**
  Backward-tree AP transitivity and Monks sufficiency hold identically for `3n - 1` (for the
  3-cycle union `{1, 5, 17}`) and `5n + 1` (for `{1, 13, 17}`), proving that AP transitivity alone
  cannot exclude nontrivial cycles or divergent dynamics.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option quotPrecheck false

namespace Collatz.Wave22.MonksAPSufficiencyAndInverseSemigroup

open Collatz
open Collatz.Wave19.KrasikovLagariasLPAndReachOne81
open Collatz.Wave21.KrasikovBeyond84AndPrimalWall

/-! ## Section 1: Unified Parametric `(p, ±1)` Collatz Dynamics & Exact Backward Algebra -/

section ParametricDynamics

/-- Unified Collatz-type step `n ↦ n / 2` (even) or `n ↦ p * n + 1` (`plus = true`) /
`p * n - 1` (`plus = false`) on odd `n`. -/
def stepGen (p : ℕ) (plus : Bool) (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else if plus then p * n + 1 else p * n - 1

/-- `k`-fold iteration of `stepGen p plus`. -/
def iterGen (p : ℕ) (plus : Bool) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => iterGen p plus k (stepGen p plus n)

/-- The `3n - 1` step map on `ℕ`. -/
def stepMinus (n : ℕ) : ℕ := stepGen 3 false n

/-- `k`-fold iteration of `3n - 1`. -/
def iterMinus (k n : ℕ) : ℕ := iterGen 3 false k n

/-- The `5n + 1` step map on `ℕ`. -/
def stepFive (n : ℕ) : ℕ := stepGen 5 true n

/-- `k`-fold iteration of `5n + 1`. -/
def iterFive (k n : ℕ) : ℕ := iterGen 5 true k n

/-- Weighted backward sum `∑_{j=0}^{K-1} p^j * 2^{f j}`. -/
def backSum (p : ℕ) (K : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range K, p ^ j * 2 ^ (f j)

theorem stepGen_three_true_eq : stepGen 3 true = Collatz.step := by
  funext n
  simp [stepGen, Collatz.step]

theorem iterGen_three_true_eq : iterGen 3 true = Collatz.iter := by
  funext k n
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [iterGen, Collatz.iter, stepGen_three_true_eq]
    exact ih _

theorem iterGen_add (p : ℕ) (plus : Bool) (a b n : ℕ) :
    iterGen p plus (a + b) n = iterGen p plus b (iterGen p plus a n) := by
  induction a generalizing n with
  | zero => simp [iterGen]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [iterGen]
    exact ih (stepGen p plus n)

theorem iterGen_one (p : ℕ) (plus : Bool) (n : ℕ) :
    iterGen p plus 1 n = stepGen p plus n := rfl

theorem stepGen_pos {p : ℕ} (hp_ge : 3 ≤ p) (plus : Bool) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ stepGen p plus n := by
  unfold stepGen
  split_ifs with h1 h2
  · omega
  · omega
  · have : 3 * 1 ≤ p * n := Nat.mul_le_mul hp_ge hn
    omega

theorem iterGen_pos {p : ℕ} (hp_ge : 3 ≤ p) (plus : Bool) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ iterGen p plus k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih => exact ih (stepGen_pos hp_ge plus hn)

theorem iterGen_two_pow_mul (p : ℕ) (plus : Bool) (s m : ℕ) :
    iterGen p plus s (2 ^ s * m) = m := by
  induction s generalizing m with
  | zero => simp [iterGen]
  | succ s ih =>
    simp only [iterGen]
    have hev : (2 ^ (s + 1) * m) % 2 = 0 := by
      rw [pow_succ', mul_assoc]; omega
    have hdiv : 2 ^ (s + 1) * m / 2 = 2 ^ s * m := by
      rw [pow_succ', mul_assoc]; omega
    simp only [stepGen, hev, ↓reduceIte, hdiv]
    exact ih m

private theorem odd_pow_mod_two {p : ℕ} (hp_odd : p % 2 = 1) (k : ℕ) : p ^ k % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih, hp_odd]

private theorem coprime_two_pow_odd_pow {p : ℕ} (hp_odd : p % 2 = 1) (s k : ℕ) :
    Nat.Coprime (2 ^ s) (p ^ k) := by
  apply Nat.Coprime.pow
  rw [Nat.coprime_two_left]
  exact Nat.odd_iff.mpr hp_odd

private theorem backSum_succ (p K : ℕ) (f : ℕ → ℕ) :
    backSum p (K + 1) f = backSum p K f + p ^ K * 2 ^ (f K) := by
  unfold backSum
  exact Finset.sum_range_succ _ K

private theorem backSum_factor_two_pow (p K s : ℕ) (f : ℕ → ℕ)
    (hs : ∀ j < K, s ≤ f j) :
    backSum p K f = 2 ^ s * backSum p K (fun j => f j - s) := by
  unfold backSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hle : s ≤ f j := hs j (Finset.mem_range.mp hj)
  have hpow : 2 ^ (f j) = 2 ^ s * 2 ^ (f j - s) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hpow]
  ring

private theorem backSum_even_of_pos (p K : ℕ) (f : ℕ → ℕ) (hf : ∀ j < K, 1 ≤ f j) :
    backSum p K f % 2 = 0 := by
  have h := backSum_factor_two_pow p K 1 f hf
  rw [h, pow_one]
  omega

/-- **Exact Backward Characterization for `iterGen p plus`:**
any exact weighted power-of-`2` / power-of-`p` relation with strictly decreasing exponents
`L > f 0 > f 1 > ... > f (K - 1) ≥ 0` certifies `iterGen p plus (L + K) y = m`. -/
theorem iterGen_exact_backward_eq {p : ℕ} (hp_odd : p % 2 = 1) (hp_ge : 3 ≤ p)
    (plus : Bool) (K : ℕ) :
    ∀ (f : ℕ → ℕ) (L y m : ℕ),
      (∀ j, j + 1 < K → f (j + 1) < f j) →
      (K = 0 ∨ f 0 < L) →
      1 ≤ y → 1 ≤ m →
      (if plus then p ^ K * y + backSum p K f = 2 ^ L * m
       else p ^ K * y = 2 ^ L * m + backSum p K f) →
      iterGen p plus (L + K) y = m := by
  induction K with
  | zero =>
    intro f L y m _ _ _ _ heq
    simp only [pow_zero, one_mul, backSum, Finset.range_zero, Finset.sum_empty, add_zero,
      ite_self] at heq
    rw [add_zero, heq]
    exact iterGen_two_pow_mul p plus L m
  | succ K ih =>
    intro f L y m hdec hL hy hm heq
    have hf0L : f 0 < L := by
      rcases hL with h0 | hlt
      · omega
      · exact hlt
    have hf_gt : ∀ j < K, f K < f j := by
      intro j hj
      have hmono : ∀ a b, a < b → b ≤ K → f b < f a := by
        intro a b hab hb
        induction b with
        | zero => omega
        | succ b ihb =>
          by_cases hEq : a = b
          · subst hEq; exact hdec a (by omega)
          · exact lt_trans (hdec b (by omega)) (ihb (by omega) (by omega))
      exact hmono j K hj (le_refl K)
    set s := f K
    have hs_lt_L : s < L := by
      by_cases hK0 : K = 0
      · subst hK0; exact hf0L
      · exact lt_trans (hf_gt 0 (by omega)) hf0L
    set f' : ℕ → ℕ := fun j => f j - s
    set L' := L - s
    have hL'_pos : 1 ≤ L' := by omega
    have hf'_pos : ∀ j < K, 1 ≤ f' j := fun j hj => by
      have := hf_gt j hj; dsimp only [f']; omega
    have hsum_split : backSum p (K + 1) f = 2 ^ s * backSum p K f' + 2 ^ s * p ^ K := by
      rw [backSum_succ, backSum_factor_two_pow p K s f (fun j hj => le_of_lt (hf_gt j hj))]
      ring
    have h2L_split : 2 ^ L * m = 2 ^ s * (2 ^ L' * m) := by
      have : 2 ^ L = 2 ^ s * 2 ^ L' := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hs_lt_L)]
      rw [this]; ring
    have h2s_pos : 0 < 2 ^ s := by positivity
    have hcop : Nat.Coprime (2 ^ s) (p ^ (K + 1)) := coprime_two_pow_odd_pow hp_odd s (K + 1)
    have h2s_dvd_py : 2 ^ s ∣ p ^ (K + 1) * y := by
      cases plus
      · simp only [Bool.false_eq_true, ↓reduceIte] at heq
        rw [heq, h2L_split, hsum_split]
        exact ⟨2 ^ L' * m + backSum p K f' + p ^ K, by ring⟩
      · simp only [↓reduceIte] at heq
        rw [hsum_split, h2L_split] at heq
        refine ⟨2 ^ L' * m - (backSum p K f' + p ^ K), ?_⟩
        have hle : 2 ^ s * (backSum p K f' + p ^ K) ≤ 2 ^ s * (2 ^ L' * m) := by
          rw [mul_add]; omega
        rw [Nat.mul_sub_left_distrib, mul_add]
        omega
    have h2s_dvd_y : 2 ^ s ∣ y := hcop.dvd_of_dvd_mul_left h2s_dvd_py
    rcases h2s_dvd_y with ⟨u, hu⟩
    have hu_pos : 1 ≤ u := by
      by_contra h0
      have : u = 0 := by omega
      subst this; simp at hu; omega
    have hback_ev : backSum p K f' % 2 = 0 := backSum_even_of_pos p K f' hf'_pos
    have h2L'_ev : (2 ^ L' * m) % 2 = 0 := by
      have : 2 ^ L' = 2 * 2 ^ (L' - 1) := by
        conv_lhs => rw [show L' = (L' - 1) + 1 by omega, pow_succ']
      rw [this, mul_assoc]; omega
    have hpK_odd : p ^ K % 2 = 1 := odd_pow_mod_two hp_odd K
    have hpK1_odd : p ^ (K + 1) % 2 = 1 := odd_pow_mod_two hp_odd (K + 1)
    have hf'_dec : ∀ j, j + 1 < K → f' (j + 1) < f' j := by
      intro j hj
      have h1 := hdec j (by omega)
      have h2 := hf_gt (j + 1) hj
      dsimp only [f']; omega
    have hL'_ok : K = 0 ∨ f' 0 < L' := by
      by_cases hK0 : K = 0
      · exact Or.inl hK0
      · right
        have := hf_gt 0 (by omega)
        dsimp only [f', L']; omega
    cases plus
    · simp only [Bool.false_eq_true, ↓reduceIte] at heq
      rw [hu, hsum_split, h2L_split] at heq
      have hdiv_eq : p ^ (K + 1) * u = 2 ^ L' * m + backSum p K f' + p ^ K := by
        apply Nat.eq_of_mul_eq_mul_left h2s_pos
        linarith
      have hu_odd : u % 2 = 1 := by
        have h1 : (p ^ (K + 1) * u) % 2 = (2 ^ L' * m + backSum p K f' + p ^ K) % 2 :=
          congrArg (· % 2) hdiv_eq
        rw [Nat.mul_mod, hpK1_odd] at h1
        omega
      have hstep : stepGen p false u = p * u - 1 := by
        simp [stepGen, hu_odd]
      have hpu_ge : 1 ≤ p * u - 1 := by
        have : 3 * 1 ≤ p * u := Nat.mul_le_mul hp_ge hu_pos
        omega
      have hnext_eq : p ^ K * (p * u - 1) = 2 ^ L' * m + backSum p K f' := by
        have h1 : p ^ K * (p * u - 1) + p ^ K = p ^ (K + 1) * u := by
          have hpu1 : 1 ≤ p * u := by
            have := Nat.mul_le_mul hp_ge hu_pos; omega
          rw [Nat.mul_sub_left_distrib, mul_one, pow_succ, mul_assoc]
          have hle : p ^ K ≤ p ^ K * (p * u) := Nat.le_mul_of_pos_right _ (by omega)
          omega
        omega
      have hrec := ih f' L' (p * u - 1) m hf'_dec hL'_ok hpu_ge hm (by simpa using hnext_eq)
      have htot : L + (K + 1) = (s + 1) + (L' + K) := by omega
      rw [htot, iterGen_add, iterGen_add p false s 1, hu, iterGen_two_pow_mul, iterGen_one, hstep]
      exact hrec
    · simp only [↓reduceIte] at heq
      rw [hu, hsum_split, h2L_split] at heq
      have hdiv_eq : p ^ (K + 1) * u + backSum p K f' + p ^ K = 2 ^ L' * m := by
        apply Nat.eq_of_mul_eq_mul_left h2s_pos
        linarith
      have hu_odd : u % 2 = 1 := by
        have h1 : (p ^ (K + 1) * u + backSum p K f' + p ^ K) % 2 = (2 ^ L' * m) % 2 :=
          congrArg (· % 2) hdiv_eq
        rw [Nat.add_mod, Nat.add_mod (p ^ (K + 1) * u), Nat.mul_mod, hpK1_odd, hback_ev,
          hpK_odd, h2L'_ev] at h1
        omega
      have hstep : stepGen p true u = p * u + 1 := by
        simp [stepGen, hu_odd]
      have hpu_ge : 1 ≤ p * u + 1 := by omega
      have hnext_eq : p ^ K * (p * u + 1) + backSum p K f' = 2 ^ L' * m := by
        have h1 : p ^ K * (p * u + 1) = p ^ (K + 1) * u + p ^ K := by
          rw [pow_succ]; ring
        omega
      have hrec := ih f' L' (p * u + 1) m hf'_dec hL'_ok hpu_ge hm (by simpa using hnext_eq)
      have htot : L + (K + 1) = (s + 1) + (L' + K) := by omega
      rw [htot, iterGen_add, iterGen_add p true s 1, hu, iterGen_two_pow_mul, iterGen_one, hstep]
      exact hrec

/-- **Forward `2 ^ a` Elimination:** for any `a`, `B' ≥ 1`, and `d`, after `L` steps of
`iterGen p plus`, the progression `B' + 2 ^ a * d * q` maps affinely onto `B₁ + p ^ K₀ * d * q`. -/
theorem iterGen_forward_two_pow_elim {p : ℕ} (hp_odd : p % 2 = 1) (hp_ge : 3 ≤ p)
    (plus : Bool) (a : ℕ) :
    ∀ (B' d : ℕ), 1 ≤ B' →
      ∃ L K₀ B₁ : ℕ, 1 ≤ B₁ ∧
        ∀ q : ℕ, iterGen p plus L (B' + 2 ^ a * d * q) = B₁ + p ^ K₀ * d * q := by
  induction a with
  | zero =>
    intro B' d hB'
    refine ⟨0, 0, B', hB', fun q => ?_⟩
    simp [iterGen]
  | succ a ih =>
    intro B' d hB'
    by_cases hev : B' % 2 = 0
    · have hhalf_pos : 1 ≤ B' / 2 := by omega
      rcases ih (B' / 2) d hhalf_pos with ⟨L', K₀, B₁, hB₁, hiter⟩
      refine ⟨L' + 1, K₀, B₁, hB₁, fun q => ?_⟩
      rw [show L' + 1 = 1 + L' by omega, iterGen_add, iterGen_one]
      have hmod : (B' + 2 ^ (a + 1) * d * q) % 2 = 0 := by
        rw [pow_succ', mul_assoc, mul_assoc]; omega
      have hdiv : (B' + 2 ^ (a + 1) * d * q) / 2 = B' / 2 + 2 ^ a * d * q := by
        rw [show B' + 2 ^ (a + 1) * d * q = B' + 2 * (2 ^ a * d * q) by rw [pow_succ']; ring,
          Nat.add_mul_div_left _ _ (by decide)]
      simp only [stepGen, hmod, ↓reduceIte, hdiv]
      exact hiter q
    · have hodd : B' % 2 = 1 := by omega
      cases plus
      · set Bnext := (p * B' - 1) / 2
        have hpB_ge : 3 ≤ p * B' := by
          have := Nat.mul_le_mul hp_ge hB'; omega
        have hpB_ev : (p * B' - 1) % 2 = 0 := by
          have : (p * B') % 2 = 1 := by rw [Nat.mul_mod, hp_odd, hodd]
          omega
        have hBnext_pos : 1 ≤ Bnext := by dsimp only [Bnext]; omega
        rcases ih Bnext (p * d) hBnext_pos with ⟨L', K', B₁, hB₁, hiter⟩
        refine ⟨L' + 2, K' + 1, B₁, hB₁, fun q => ?_⟩
        rw [show L' + 2 = 2 + L' by omega, iterGen_add]
        have hstep2 : iterGen p false 2 (B' + 2 ^ (a + 1) * d * q) =
            Bnext + 2 ^ a * (p * d) * q := by
          simp only [iterGen]
          have hm1 : (B' + 2 ^ (a + 1) * d * q) % 2 = 1 := by
            rw [pow_succ', mul_assoc, mul_assoc]; omega
          have hs1 : stepGen p false (B' + 2 ^ (a + 1) * d * q) =
              (p * B' - 1) + 2 ^ (a + 1) * (p * d) * q := by
            simp only [stepGen, hm1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Bool.false_eq_true]
            have hmul : p * (B' + 2 ^ (a + 1) * d * q) = p * B' + 2 ^ (a + 1) * (p * d) * q := by
              ring
            rw [hmul]
            omega
          rw [hs1]
          have hm2 : ((p * B' - 1) + 2 ^ (a + 1) * (p * d) * q) % 2 = 0 := by
            rw [pow_succ', mul_assoc, mul_assoc]; omega
          simp only [stepGen, hm2, ↓reduceIte]
          dsimp only [Bnext]
          rw [show p * B' - 1 + 2 ^ (a + 1) * (p * d) * q =
              (p * B' - 1) + 2 * (2 ^ a * (p * d) * q) by rw [pow_succ']; ring,
            Nat.add_mul_div_left _ _ (by decide)]
        rw [hstep2, hiter q]
        have hpow : p ^ K' * (p * d) * q = p ^ (K' + 1) * d * q := by
          rw [pow_succ]; ring
        rw [hpow]
      · set Bnext := (p * B' + 1) / 2
        have hpB_ge : 3 ≤ p * B' := by
          have := Nat.mul_le_mul hp_ge hB'; omega
        have hpB_ev : (p * B' + 1) % 2 = 0 := by
          have : (p * B') % 2 = 1 := by rw [Nat.mul_mod, hp_odd, hodd]
          omega
        have hBnext_pos : 1 ≤ Bnext := by dsimp only [Bnext]; omega
        rcases ih Bnext (p * d) hBnext_pos with ⟨L', K', B₁, hB₁, hiter⟩
        refine ⟨L' + 2, K' + 1, B₁, hB₁, fun q => ?_⟩
        rw [show L' + 2 = 2 + L' by omega, iterGen_add]
        have hstep2 : iterGen p true 2 (B' + 2 ^ (a + 1) * d * q) =
            Bnext + 2 ^ a * (p * d) * q := by
          simp only [iterGen]
          have hm1 : (B' + 2 ^ (a + 1) * d * q) % 2 = 1 := by
            rw [pow_succ', mul_assoc, mul_assoc]; omega
          have hs1 : stepGen p true (B' + 2 ^ (a + 1) * d * q) =
              (p * B' + 1) + 2 ^ (a + 1) * (p * d) * q := by
            simp only [stepGen, hm1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
            ring
          rw [hs1]
          have hm2 : ((p * B' + 1) + 2 ^ (a + 1) * (p * d) * q) % 2 = 0 := by
            rw [pow_succ', mul_assoc, mul_assoc]; omega
          simp only [stepGen, hm2, ↓reduceIte]
          dsimp only [Bnext]
          rw [show p * B' + 1 + 2 ^ (a + 1) * (p * d) * q =
              (p * B' + 1) + 2 * (2 ^ a * (p * d) * q) by rw [pow_succ']; ring,
            Nat.add_mul_div_left _ _ (by decide)]
        rw [hstep2, hiter q]
        have hpow : p ^ K' * (p * d) * q = p ^ (K' + 1) * d * q := by
          rw [pow_succ]; ring
        rw [hpow]

private theorem iterGen_reach_odd {p : ℕ} (plus : Bool) (m : ℕ) (hm : 1 ≤ m) :
    ∃ s : ℕ, 1 ≤ iterGen p plus s m ∧ iterGen p plus s m % 2 = 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hev : m % 2 = 0
    · have hhalf_lt : m / 2 < m := by omega
      have hhalf_pos : 1 ≤ m / 2 := by omega
      rcases ih (m / 2) hhalf_lt hhalf_pos with ⟨s, hs1, hsodd⟩
      refine ⟨s + 1, ?_, ?_⟩
      · rw [show s + 1 = 1 + s by omega, iterGen_add, iterGen_one]
        simpa [stepGen, hev] using hs1
      · rw [show s + 1 = 1 + s by omega, iterGen_add, iterGen_one]
        simpa [stepGen, hev] using hsodd
    · exact ⟨0, hm, by simpa [iterGen] using (show m % 2 = 1 by omega)⟩

/-- **Prime-Stripping Lemma:** every `m ≥ 1` reaches an iterate `m₁` with `p ∤ m₁`. -/
theorem iterGen_strip_prime {p : ℕ} (hp_ge : 3 ≤ p) (plus : Bool) (m : ℕ) (hm : 1 ≤ m) :
    ∃ s : ℕ, 1 ≤ iterGen p plus s m ∧ ¬ (p ∣ iterGen p plus s m) := by
  rcases iterGen_reach_odd (p := p) plus m hm with ⟨s, hs1, hsodd⟩
  set m₀ := iterGen p plus s m
  by_cases hd : p ∣ m₀
  · refine ⟨s + 1, ?_, ?_⟩
    · rw [iterGen_add, iterGen_one]
      exact stepGen_pos hp_ge plus hs1
    · rw [iterGen_add, iterGen_one]
      change ¬ (p ∣ stepGen p plus m₀)
      have hst : stepGen p plus m₀ = if plus then p * m₀ + 1 else p * m₀ - 1 := by
        simp [stepGen, hsodd]
      rw [hst]
      cases plus
      · simp only [Bool.false_eq_true, ↓reduceIte]
        intro hd'
        have hpm : p ∣ p * m₀ := dvd_mul_right p m₀
        have h1 : p ∣ p * m₀ - (p * m₀ - 1) := Nat.dvd_sub hpm hd'
        have hge : 1 ≤ p * m₀ := by
          have := Nat.mul_le_mul hp_ge hs1; omega
        rw [show p * m₀ - (p * m₀ - 1) = 1 by omega] at h1
        have := Nat.le_of_dvd (by decide) h1
        omega
      · simp only [↓reduceIte]
        intro hd'
        have hpm : p ∣ p * m₀ := dvd_mul_right p m₀
        have h1 : p ∣ 1 := (Nat.dvd_add_right hpm).mp hd'
        have := Nat.le_of_dvd (by decide) h1
        omega
  · exact ⟨s, hs1, hd⟩

end ParametricDynamics

/-! ## Section 2: Lifting the Exponent & Primitive Root `2` Modulo `p ^ e` (`p ∈ {3, 5}`) -/

section PrimRoot2Engine

/-- Bundled arithmetic conditions certifying that `2` is a primitive root modulo `p ^ e` for all `e ≥ 1`. -/
structure IsPrimRoot2Prime (p : ℕ) : Prop where
  prime : Nat.Prime p
  odd : p % 2 = 1
  ge_three : 3 ≤ p
  surj_mod_p : ∀ u : ℕ, ¬ (p ∣ u) → ∃ r < p - 1, 2 ^ r ≡ u [MOD p]
  ord_mod_p : ∀ r < p - 1, 2 ^ r ≡ 1 [MOD p] → r = 0
  flt : p ∣ 2 ^ (p - 1) - 1
  lte_base : ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)

theorem isPrimRoot2Prime_three : IsPrimRoot2Prime 3 where
  prime := by decide
  odd := by decide
  ge_three := by decide
  surj_mod_p := by
    intro u hu
    have hrem : u % 3 = 1 ∨ u % 3 = 2 := by
      have h0 : u % 3 ≠ 0 := fun h => hu (Nat.dvd_of_mod_eq_zero h)
      omega
    rcases hrem with h1 | h2
    · exact ⟨0, by decide, by change 2 ^ 0 % 3 = u % 3; omega⟩
    · exact ⟨1, by decide, by change 2 ^ 1 % 3 = u % 3; omega⟩
  ord_mod_p := by
    intro r hr hmod
    interval_cases r
    · rfl
    · simp [Nat.ModEq] at hmod
  flt := by decide
  lte_base := by decide

theorem isPrimRoot2Prime_five : IsPrimRoot2Prime 5 where
  prime := by decide
  odd := by decide
  ge_three := by decide
  surj_mod_p := by
    intro u hu
    have h0 : u % 5 ≠ 0 := fun h => hu (Nat.dvd_of_mod_eq_zero h)
    have hrem : u % 5 = 1 ∨ u % 5 = 2 ∨ u % 5 = 3 ∨ u % 5 = 4 := by omega
    rcases hrem with h1 | h2 | h3 | h4
    · exact ⟨0, by decide, by change 2 ^ 0 % 5 = u % 5; omega⟩
    · exact ⟨1, by decide, by change 2 ^ 1 % 5 = u % 5; omega⟩
    · exact ⟨3, by decide, by change 2 ^ 3 % 5 = u % 5; omega⟩
    · exact ⟨2, by decide, by change 2 ^ 2 % 5 = u % 5; omega⟩
  ord_mod_p := by
    intro r hr hmod
    interval_cases r <;> simp [Nat.ModEq] at hmod ⊢
  flt := by decide
  lte_base := by decide

private theorem one_add_mul_pow_mod {p e q : ℕ} (he : 1 ≤ e) (m : ℕ) :
    (1 + p ^ e * q) ^ m ≡ 1 + m * (p ^ e * q) [MOD p ^ (e + 1)] := by
  induction m with
  | zero => simp [Nat.ModEq]
  | succ m ih =>
    rw [pow_succ]
    have hmul : (1 + p ^ e * q) ^ m * (1 + p ^ e * q) ≡
        (1 + m * (p ^ e * q)) * (1 + p ^ e * q) [MOD p ^ (e + 1)] :=
      ih.mul_right _
    have hexp : (1 + m * (p ^ e * q)) * (1 + p ^ e * q) =
        1 + (m + 1) * (p ^ e * q) + p ^ (2 * e) * (m * q * q) := by
      rw [show 2 * e = e + e by omega, pow_add]; ring
    have hdvd : p ^ (e + 1) ∣ p ^ (2 * e) * (m * q * q) := by
      have h1 : p ^ (e + 1) ∣ p ^ (2 * e) := Nat.pow_dvd_pow p (by omega)
      exact dvd_mul_of_dvd_left h1 _
    have hdrop : 1 + (m + 1) * (p ^ e * q) + p ^ (2 * e) * (m * q * q) ≡
        1 + (m + 1) * (p ^ e * q) [MOD p ^ (e + 1)] := by
      rcases hdvd with ⟨t, ht⟩
      rw [ht]
      change (1 + (m + 1) * (p ^ e * q) + p ^ (e + 1) * t) % p ^ (e + 1) =
        (1 + (m + 1) * (p ^ e * q)) % p ^ (e + 1)
      rw [Nat.add_mul_mod_self_left]
    rw [hexp] at hmul
    exact hmul.trans hdrop

private theorem one_add_mul_pow_prime_exact {p e q : ℕ} (hp : Nat.Prime p) (hp_ge : 3 ≤ p)
    (he : 1 ≤ e) :
    (1 + p ^ e * q) ^ p ≡ 1 + p ^ (e + 1) * q [MOD p ^ (e + 2)] := by
  rw [add_pow]
  simp only [Nat.cast_id]
  have hp2 : 2 ≤ p := by omega
  have hsum_split :
      ∑ i ∈ Finset.range (p + 1), 1 ^ i * (p ^ e * q) ^ (p - i) * p.choose i =
        (∑ i ∈ Finset.range (p - 1), 1 ^ i * (p ^ e * q) ^ (p - i) * p.choose i) +
        (1 ^ (p - 1) * (p ^ e * q) ^ (p - (p - 1)) * p.choose (p - 1)) +
        (1 ^ p * (p ^ e * q) ^ (p - p) * p.choose p) := by
    rw [Finset.sum_range_succ, show p = (p - 1) + 1 by omega, Finset.sum_range_succ]
    simp
  rw [hsum_split]
  have hlast : 1 ^ p * (p ^ e * q) ^ (p - p) * p.choose p = 1 := by
    simp
  have hpenult : 1 ^ (p - 1) * (p ^ e * q) ^ (p - (p - 1)) * p.choose (p - 1) = p ^ (e + 1) * q := by
    rw [one_pow, one_mul, show p - (p - 1) = 1 by omega, pow_one,
      Nat.choose_symm_of_eq_add (show p = (p - 1) + 1 by omega), Nat.choose_one_right, pow_succ]
    ring
  have hhead_dvd : p ^ (e + 2) ∣
      ∑ i ∈ Finset.range (p - 1), 1 ^ i * (p ^ e * q) ^ (p - i) * p.choose i := by
    apply Finset.dvd_sum
    intro i hi
    have hi_lt : i < p - 1 := Finset.mem_range.mp hi
    rw [one_pow, one_mul, mul_pow, ← pow_mul]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Nat.sub_zero, Nat.choose_zero_right, mul_one]
      have hpe : e + 2 ≤ e * p := by nlinarith
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hpe) _
    · have hchoose : p ∣ p.choose i := hp.dvd_choose_self hi0 (by omega)
      have hexp : 2 ≤ p - i := by omega
      have hpe1 : p ^ (e + 1) ∣ p ^ (e * (p - i)) := Nat.pow_dvd_pow p (by nlinarith)
      have hmul_dvd : p ^ (e + 1) * p ∣ p ^ (e * (p - i)) * q ^ (p - i) * p.choose i := by
        have h1 : p ^ (e + 1) ∣ p ^ (e * (p - i)) * q ^ (p - i) := dvd_mul_of_dvd_left hpe1 _
        exact mul_dvd_mul h1 hchoose
      simpa [pow_succ] using hmul_dvd
  rw [hlast, hpenult]
  rcases hhead_dvd with ⟨t, ht⟩
  rw [ht]
  change (p ^ (e + 2) * t + p ^ (e + 1) * q + 1) % p ^ (e + 2) =
    (1 + p ^ (e + 1) * q) % p ^ (e + 2)
  rw [show p ^ (e + 2) * t + p ^ (e + 1) * q + 1 =
      (1 + p ^ (e + 1) * q) + p ^ (e + 2) * t by ring, Nat.add_mul_mod_self_left]

/-- **Lifting the Exponent for `2` modulo `p ^ e`:**
for every `e ≥ 1`, `p ^ e ∣ 2 ^ ((p - 1) * p ^ (e - 1)) - 1` and
`p ^ (e + 1) ∤ 2 ^ ((p - 1) * p ^ (e - 1)) - 1`. -/
theorem two_pow_phi_pow_exact {p : ℕ} (hp : IsPrimRoot2Prime p) :
    ∀ e : ℕ, 1 ≤ e →
      p ^ e ∣ (2 ^ ((p - 1) * p ^ (e - 1)) - 1) ∧
      ¬ (p ^ (e + 1) ∣ (2 ^ ((p - 1) * p ^ (e - 1)) - 1)) := by
  intro e he
  induction e with
  | zero => omega
  | succ e ih =>
    cases e with
    | zero =>
      simp only [zero_add, Nat.sub_self, pow_zero, mul_one, pow_one]
      exact ⟨hp.flt, hp.lte_base⟩
    | succ e =>
      have he1 : 1 ≤ e + 1 := by omega
      rcases ih he1 with ⟨hdvd, hndvd⟩
      simp only [Nat.add_sub_cancel] at hdvd hndvd ⊢
      rcases hdvd with ⟨q, hq⟩
      have hq_ndvd : ¬ (p ∣ q) := by
        intro hq'
        rcases hq' with ⟨r, rfl⟩
        apply hndvd
        refine ⟨r, ?_⟩
        rw [hq, pow_succ]; ring
      have hpow_ge : 1 ≤ 2 ^ ((p - 1) * p ^ e) := Nat.one_le_pow _ _ (by decide)
      have hval : 2 ^ ((p - 1) * p ^ e) = 1 + p ^ (e + 1) * q := by omega
      have hnext_pow : 2 ^ ((p - 1) * p ^ (e + 1)) = (1 + p ^ (e + 1) * q) ^ p := by
        rw [← hval, ← pow_mul, pow_succ]; ring_nf
      have hmod := one_add_mul_pow_prime_exact hp.prime hp.ge_three he1 (q := q)
      rw [← hnext_pow] at hmod
      have hge1 : 1 ≤ 2 ^ ((p - 1) * p ^ (e + 1)) := Nat.one_le_pow _ _ (by decide)
      have hsub_mod : 2 ^ ((p - 1) * p ^ (e + 1)) - 1 ≡ p ^ (e + 2) * q [MOD p ^ (e + 3)] := by
        have h1 : (2 ^ ((p - 1) * p ^ (e + 1)) - 1) + 1 = 2 ^ ((p - 1) * p ^ (e + 1)) := by omega
        have h2 : p ^ (e + 2) * q + 1 = 1 + p ^ (e + 2) * q := by ring
        rw [← h1, ← h2] at hmod
        exact Nat.ModEq.add_right_cancel' 1 hmod
      refine ⟨?_, ?_⟩
      · have hmod2 : 2 ^ ((p - 1) * p ^ (e + 1)) - 1 ≡ p ^ (e + 2) * q [MOD p ^ (e + 2)] :=
          hsub_mod.of_dvd (Nat.pow_dvd_pow p (by omega))
        have hzero : (p ^ (e + 2) * q) % p ^ (e + 2) = 0 := Nat.mul_mod_right _ _
        exact Nat.dvd_of_mod_eq_zero (by rw [hmod2, hzero])
      · intro hbad
        have hrem0 : (2 ^ ((p - 1) * p ^ (e + 1)) - 1) % p ^ (e + 3) = 0 :=
          Nat.mod_eq_zero_of_dvd hbad
        have hq0 : (p ^ (e + 2) * q) % p ^ (e + 3) = 0 := by
          rw [← hsub_mod]; exact hrem0
        have hd3 : p ^ (e + 3) ∣ p ^ (e + 2) * q := Nat.dvd_of_mod_eq_zero hq0
        rw [pow_succ] at hd3
        have hp_pos : 0 < p ^ (e + 2) := Nat.pow_pos hp.prime.pos
        exact hq_ndvd ((mul_dvd_mul_iff_left (ne_of_gt hp_pos)).mp hd3)

/-- Surjectivity of `r ↦ 2 ^ r` onto `(ℤ / p ^ e ℤ)^×` for every `e ≥ 1`. -/
theorem two_pow_surj_mod_pow {p : ℕ} (hp : IsPrimRoot2Prime p) :
    ∀ e : ℕ, 1 ≤ e → ∀ u : ℕ, ¬ (p ∣ u) →
      ∃ r < (p - 1) * p ^ (e - 1), 2 ^ r ≡ u [MOD p ^ e] := by
  intro e he
  induction e with
  | zero => omega
  | succ e ih =>
    cases e with
    | zero =>
      intro u hu
      simpa using hp.surj_mod_p u hu
    | succ e =>
      intro u hu
      have he1 : 1 ≤ e + 1 := by omega
      rcases ih he1 u hu with ⟨r, hr_lt, hr_mod⟩
      simp only [Nat.add_sub_cancel] at hr_lt ⊢
      set E := (p - 1) * p ^ e
      rcases two_pow_phi_pow_exact hp (e + 1) he1 with ⟨hdvd, hndvd⟩
      simp only [Nat.add_sub_cancel] at hdvd hndvd
      rcases hdvd with ⟨q, hq⟩
      have hq_ndvd : ¬ (p ∣ q) := by
        intro hq'
        rcases hq' with ⟨t, rfl⟩
        apply hndvd
        exact ⟨t, by rw [hq, pow_succ]; ring⟩
      have h2E_ge : 1 ≤ 2 ^ E := Nat.one_le_pow _ _ (by decide)
      have h2E : 2 ^ E = 1 + p ^ (e + 1) * q := by dsimp only [E] at h2E_ge ⊢; omega
      -- Write u + p^(e+2) * 2^r = 2^r + p^(e+1) * d
      have hbig_ge : 2 ^ r ≤ u + p ^ (e + 2) * 2 ^ r := by
        have hp1 : 1 ≤ p ^ (e + 2) := Nat.one_le_pow _ _ hp.prime.pos
        have : 1 * 2 ^ r ≤ p ^ (e + 2) * 2 ^ r := Nat.mul_le_mul_right _ hp1
        omega
      have hdiff_dvd : p ^ (e + 1) ∣ (u + p ^ (e + 2) * 2 ^ r) - 2 ^ r := by
        have hmod1 : u + p ^ (e + 2) * 2 ^ r ≡ 2 ^ r [MOD p ^ (e + 1)] := by
          have hd : p ^ (e + 1) ∣ p ^ (e + 2) * 2 ^ r :=
            dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by omega)) _
          rcases hd with ⟨t, ht⟩
          have hadd : u + p ^ (e + 2) * 2 ^ r ≡ u [MOD p ^ (e + 1)] := by
            rw [ht]; change (u + p ^ (e + 1) * t) % _ = u % _; rw [Nat.add_mul_mod_self_left]
          exact hadd.trans hr_mod.symm
        exact (Nat.modEq_iff_dvd' hbig_ge).mp hmod1.symm
      rcases hdiff_dvd with ⟨d, hd⟩
      have h2rq_ndvd : ¬ (p ∣ 2 ^ r * q) := by
        intro hmul
        rcases hp.prime.dvd_mul.mp hmul with h2 | hq'
        · have h2p : p ∣ 2 := hp.prime.dvd_of_dvd_pow h2
          have := Nat.le_of_dvd (by decide) h2p
          have := hp.ge_three; omega
        · exact hq_ndvd hq'
      have hcop : Nat.Coprime (2 ^ r * q) p := (hp.prime.coprime_iff_not_dvd.mpr h2rq_ndvd).symm
      -- Find j < p such that j * (2^r * q) ≡ d [MOD p]
      have hj_ex : ∃ j < p, j * (2 ^ r * q) ≡ d [MOD p] := by
        set inv := Nat.gcdA (2 ^ r * q) p
        -- Elementary existence via Finset or Nat.ModEq.exists_mul: use modular inverse (2^r * q)^(p-2) or Nat.coprime
        have htot : (2 ^ r * q) ^ Nat.totient p ≡ 1 [MOD p] := Nat.ModEq.pow_totient hcop
        have htp : Nat.totient p = p - 1 := Nat.totient_prime hp.prime
        rw [htp] at htot
        have hp2 : 2 ≤ p := by have := hp.ge_three; omega
        set inv_nat := (2 ^ r * q) ^ (p - 2)
        have hinv : inv_nat * (2 ^ r * q) ≡ 1 [MOD p] := by
          dsimp only [inv_nat]
          rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
          exact htot
        refine ⟨(d * inv_nat) % p, Nat.mod_lt _ hp.prime.pos, ?_⟩
        calc
          ((d * inv_nat) % p) * (2 ^ r * q) ≡ (d * inv_nat) * (2 ^ r * q) [MOD p] :=
            (Nat.mod_modEq _ _).mul_right _
          _ = d * (inv_nat * (2 ^ r * q)) := by ring
          _ ≡ d * 1 [MOD p] := hinv.mul_left d
          _ = d := mul_one d
      rcases hj_ex with ⟨j, hj_lt, hj_mod⟩
      refine ⟨r + j * E, ?_, ?_⟩
      · have hE_eq : (p - 1) * p ^ (e + 1) = p * E := by dsimp only [E]; rw [pow_succ]; ring
        rw [hE_eq]
        have : j + 1 ≤ p := hj_lt
        nlinarith
      · have hpow_j : 2 ^ (j * E) ≡ 1 + j * (p ^ (e + 1) * q) [MOD p ^ (e + 2)] := by
          rw [mul_comm j E, pow_mul, h2E]
          exact one_add_mul_pow_mod he1 j
        have h1 : 2 ^ (r + j * E) ≡ 2 ^ r + p ^ (e + 1) * (j * (2 ^ r * q)) [MOD p ^ (e + 2)] := by
          rw [pow_add 2 r (j * E)]
          have hm := hpow_j.mul_left (2 ^ r)
          have hrhs : 2 ^ r * (1 + j * (p ^ (e + 1) * q)) = 2 ^ r + p ^ (e + 1) * (j * (2 ^ r * q)) := by
            ring
          rwa [hrhs] at hm
        have h2 : p ^ (e + 1) * (j * (2 ^ r * q)) ≡ p ^ (e + 1) * d [MOD p ^ (e + 2)] := by
          rw [show p ^ (e + 2) = p ^ (e + 1) * p by rw [pow_succ]]
          exact hj_mod.mul_left' (p ^ (e + 1))
        have h3 : 2 ^ r + p ^ (e + 1) * d = u + p ^ (e + 2) * 2 ^ r := by omega
        have h4 : u + p ^ (e + 2) * 2 ^ r ≡ u [MOD p ^ (e + 2)] := by
          change (u + p ^ (e + 2) * 2 ^ r) % p ^ (e + 2) = u % p ^ (e + 2)
          rw [Nat.add_mul_mod_self_left]
        exact (h1.trans (h2.add_left (2 ^ r))).trans (by rw [h3]; exact h4)

/-- Exact multiplicative order of `2` modulo `p ^ e`: `2 ^ r ≡ 1 [MOD p ^ e] → (p - 1) * p ^ (e - 1) ∣ r`. -/
theorem two_pow_eq_one_mod_pow_dvd {p : ℕ} (hp : IsPrimRoot2Prime p) :
    ∀ e : ℕ, 1 ≤ e → ∀ r : ℕ, 2 ^ r ≡ 1 [MOD p ^ e] → (p - 1) * p ^ (e - 1) ∣ r := by
  intro e he
  induction e with
  | zero => omega
  | succ e ih =>
    cases e with
    | zero =>
      intro r hr
      simp only [zero_add, Nat.sub_self, pow_zero, mul_one, pow_one] at hr ⊢
      have hp1_pos : 0 < p - 1 := by have := hp.ge_three; omega
      have hdiv := Nat.div_add_mod r (p - 1)
      have h2p1 : 2 ^ (p - 1) ≡ 1 [MOD p] := by
        rcases hp.flt with ⟨k, hk⟩
        have hge : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
        have : 2 ^ (p - 1) = 1 + p * k := by omega
        rw [this]; change (1 + p * k) % p = 1 % p; rw [Nat.add_mul_mod_self_left]
      have hrem_mod : 2 ^ (r % (p - 1)) ≡ 1 [MOD p] := by
        have h1 : 2 ^ r = (2 ^ (p - 1)) ^ (r / (p - 1)) * 2 ^ (r % (p - 1)) := by
          rw [← pow_mul, ← pow_add, hdiv]
        have h2 : (2 ^ (p - 1)) ^ (r / (p - 1)) * 2 ^ (r % (p - 1)) ≡
            1 ^ (r / (p - 1)) * 2 ^ (r % (p - 1)) [MOD p] :=
          (h2p1.pow _).mul_right _
        rw [one_pow, one_mul, ← h1] at h2
        exact h2.symm.trans hr
      have hrem0 : r % (p - 1) = 0 := hp.ord_mod_p (r % (p - 1)) (Nat.mod_lt r hp1_pos) hrem_mod
      exact Nat.dvd_of_mod_eq_zero hrem0
    | succ e =>
      intro r hr
      simp only [Nat.add_sub_cancel]
      have he1 : 1 ≤ e + 1 := by omega
      have hr_prev : 2 ^ r ≡ 1 [MOD p ^ (e + 1)] := hr.of_dvd (Nat.pow_dvd_pow p (by omega))
      have hdvd_prev : (p - 1) * p ^ e ∣ r := by
        simpa [Nat.add_sub_cancel] using ih he1 r hr_prev
      set E := (p - 1) * p ^ e
      rcases hdvd_prev with ⟨m, rfl⟩
      rcases two_pow_phi_pow_exact hp (e + 1) he1 with ⟨hdvd, hndvd⟩
      simp only [Nat.add_sub_cancel] at hdvd hndvd
      rcases hdvd with ⟨q, hq⟩
      have hq_ndvd : ¬ (p ∣ q) := by
        intro hq'
        rcases hq' with ⟨t, rfl⟩
        apply hndvd
        exact ⟨t, by rw [hq, pow_succ]; ring⟩
      have h2E_ge : 1 ≤ 2 ^ E := Nat.one_le_pow _ _ (by decide)
      have h2E : 2 ^ E = 1 + p ^ (e + 1) * q := by dsimp only [E] at h2E_ge ⊢; omega
      have hmod : 1 + m * (p ^ (e + 1) * q) ≡ 1 [MOD p ^ (e + 2)] := by
        have h1 := one_add_mul_pow_mod he1 (p := p) (q := q) m
        rw [← h2E, ← pow_mul] at h1
        exact h1.symm.trans hr
      have hmul_zero : m * (p ^ (e + 1) * q) ≡ 0 [MOD p ^ (e + 2)] := by
        have h1 : 1 + m * (p ^ (e + 1) * q) ≡ 1 + 0 [MOD p ^ (e + 2)] := by simpa using hmod
        exact Nat.ModEq.add_left_cancel' 1 h1
      have hdvd2 : p ^ (e + 2) ∣ p ^ (e + 1) * (m * q) := by
        have : m * (p ^ (e + 1) * q) = p ^ (e + 1) * (m * q) := by ring
        rw [← this]
        exact Nat.dvd_of_mod_eq_zero hmul_zero
      rw [pow_succ] at hdvd2
      have hp_pos : 0 < p ^ (e + 1) := Nat.pow_pos hp.prime.pos
      have hpmq : p ∣ m * q := (mul_dvd_mul_iff_left (ne_of_gt hp_pos)).mp hdvd2
      have hpm : p ∣ m := (hp.prime.dvd_mul.mp hpmq).resolve_right hq_ndvd
      rcases hpm with ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      dsimp only [E]
      rw [pow_succ]; ring

/-- **Step 3 `p`-adic Lifting Lemma:** if `U ≡ V [MOD p ^ (v + 1)]`, `p ∤ V`, and
`P = (p - 1) * p ^ v * p_cop` with `p ∤ p_cop`, then `2 ^ (t * P) * V ≡ U [MOD p ^ n]`
for every `t ≡ t₀ [MOD p ^ (n - (v + 1))]`. -/
theorem two_pow_lift_mod_pow {p : ℕ} (hp : IsPrimRoot2Prime p)
    {v n P p_cop U V : ℕ} (hvn : v + 1 ≤ n)
    (hP : P = (p - 1) * p ^ v * p_cop) (hcop_p : ¬ (p ∣ p_cop))
    (hV_ndvd : ¬ (p ∣ V)) (hUV : U ≡ V [MOD p ^ (v + 1)]) :
    ∃ t₀ < p ^ (n - (v + 1)), ∀ s : ℕ,
      2 ^ ((t₀ + s * p ^ (n - (v + 1))) * P) * V ≡ U [MOD p ^ n] := by
  have hn1 : 1 ≤ n := by omega
  have hU_ndvd : ¬ (p ∣ U) := by
    intro hU
    have hmodp : U ≡ V [MOD p] := hUV.of_dvd (dvd_pow_self p (by omega))
    exact hV_ndvd (Nat.dvd_of_mod_eq_zero (by rw [← hmodp]; exact Nat.mod_eq_zero_of_dvd hU))
  rcases two_pow_surj_mod_pow hp n hn1 U hU_ndvd with ⟨rU, _, hrU⟩
  rcases two_pow_surj_mod_pow hp n hn1 V hV_ndvd with ⟨rV, _, hrV⟩
  set En := (p - 1) * p ^ (n - 1)
  have h2En : 2 ^ En ≡ 1 [MOD p ^ n] := by
    rcases (two_pow_phi_pow_exact hp n hn1).1 with ⟨k, hk⟩
    have hge : 1 ≤ 2 ^ En := Nat.one_le_pow _ _ (by decide)
    have : 2 ^ En = 1 + p ^ n * k := by dsimp only [En] at hge ⊢; omega
    rw [this]; change (1 + p ^ n * k) % p ^ n = 1 % p ^ n; rw [Nat.add_mul_mod_self_left]
  -- Ensure rV ≤ rU' by adding En * rV
  set rU' := rU + En * rV
  have hle_r : rV ≤ rU' := by
    have hEn_pos : 1 ≤ En := by
      have hp1 : 1 ≤ p - 1 := by have := hp.ge_three; omega
      have hpn : 1 ≤ p ^ (n - 1) := Nat.one_le_pow _ _ hp.prime.pos
      exact Nat.mul_le_mul hp1 hpn
    have : 1 * rV ≤ En * rV := Nat.mul_le_mul_right rV hEn_pos
    dsimp only [rU']; omega
  have hrU' : 2 ^ rU' ≡ U [MOD p ^ n] := by
    dsimp only [rU']
    rw [pow_add, pow_mul]
    calc
      2 ^ rU * (2 ^ En) ^ rV ≡ U * 1 ^ rV [MOD p ^ n] := hrU.mul (h2En.pow rV)
      _ = U := by simp
  have hdiff_mod : 2 ^ (rU' - rV) ≡ 1 [MOD p ^ (v + 1)] := by
    have h1 : 2 ^ rV * 2 ^ (rU' - rV) ≡ 2 ^ rV * 1 [MOD p ^ (v + 1)] := by
      rw [← pow_add, Nat.add_sub_of_le hle_r, mul_one]
      exact (hrU'.of_dvd (Nat.pow_dvd_pow p hvn)).trans
        (hUV.trans (hrV.of_dvd (Nat.pow_dvd_pow p hvn)).symm)
    have hcop2 : Nat.Coprime (2 ^ rV) (p ^ (v + 1)) := coprime_two_pow_odd_pow hp.odd rV (v + 1)
    exact Nat.ModEq.cancel_left_of_coprime hcop2.symm h1
  have hdvd_diff : (p - 1) * p ^ v ∣ (rU' - rV) := by
    simpa using two_pow_eq_one_mod_pow_dvd hp (v + 1) (by omega) (rU' - rV) hdiff_mod
  rcases hdvd_diff with ⟨D, hD⟩
  set Mlift := p ^ (n - (v + 1))
  have hMlift_pos : 0 < Mlift := Nat.pow_pos hp.prime.pos
  have hcop_lift : Nat.Coprime p_cop Mlift :=
    (hp.prime.coprime_iff_not_dvd.mpr hcop_p).symm.pow_right _
  -- Solve t₀ * p_cop ≡ D [MOD Mlift] via Euler's theorem
  have htot : p_cop ^ Nat.totient Mlift ≡ 1 [MOD Mlift] := Nat.ModEq.pow_totient hcop_lift
  have ht_pos : 1 ≤ Nat.totient Mlift := Nat.totient_pos.mpr hMlift_pos
  set inv_cop := p_cop ^ (Nat.totient Mlift - 1)
  have hinv_cop : inv_cop * p_cop ≡ 1 [MOD Mlift] := by
    dsimp only [inv_cop]
    rw [← pow_succ, Nat.sub_add_cancel ht_pos]
    exact htot
  set t₀ := (D * inv_cop) % Mlift
  refine ⟨t₀, Nat.mod_lt _ hMlift_pos, fun s => ?_⟩
  have ht_mod : (t₀ + s * Mlift) * p_cop ≡ D [MOD Mlift] := by
    calc
      (t₀ + s * Mlift) * p_cop = t₀ * p_cop + Mlift * (s * p_cop) := by ring
      _ ≡ t₀ * p_cop [MOD Mlift] := by
        change (t₀ * p_cop + Mlift * (s * p_cop)) % Mlift = (t₀ * p_cop) % Mlift
        rw [Nat.add_mul_mod_self_left]
      _ ≡ (D * inv_cop) * p_cop [MOD Mlift] := (Nat.mod_modEq _ _).mul_right _
      _ = D * (inv_cop * p_cop) := by ring
      _ ≡ D * 1 [MOD Mlift] := hinv_cop.mul_left D
      _ = D := mul_one D
  have hexp_mod : (t₀ + s * Mlift) * P ≡ rU' - rV [MOD En] := by
    have hEn_eq : En = (p - 1) * p ^ v * Mlift := by
      dsimp only [En, Mlift]
      rw [mul_assoc, ← pow_add, show v + (n - (v + 1)) = n - 1 by omega]
    rw [hP, hD, hEn_eq]
    have h1 : (t₀ + s * Mlift) * ((p - 1) * p ^ v * p_cop) =
        (p - 1) * p ^ v * ((t₀ + s * Mlift) * p_cop) := by ring
    rw [h1]
    exact ht_mod.mul_left' ((p - 1) * p ^ v)
  have hpow_eq : 2 ^ ((t₀ + s * Mlift) * P) ≡ 2 ^ (rU' - rV) [MOD p ^ n] := by
    have hpow_mod_En : ∀ a : ℕ, 2 ^ a ≡ 2 ^ (a % En) [MOD p ^ n] := fun a => by
      have hdiv := Nat.div_add_mod a En
      conv_lhs => rw [← hdiv, pow_add, pow_mul]
      calc
        (2 ^ En) ^ (a / En) * 2 ^ (a % En) ≡ 1 ^ (a / En) * 2 ^ (a % En) [MOD p ^ n] :=
          (h2En.pow _).mul_right _
        _ = 2 ^ (a % En) := by simp
    exact (hpow_mod_En _).trans (by rw [hexp_mod]; exact (hpow_mod_En _).symm)
  calc
    2 ^ ((t₀ + s * Mlift) * P) * V ≡ 2 ^ (rU' - rV) * 2 ^ rV [MOD p ^ n] :=
      hpow_eq.mul hrV.symm
    _ = 2 ^ rU' := by rw [← pow_add, Nat.sub_add_cancel hle_r]
    _ ≡ U [MOD p ^ n] := hrU'

end PrimRoot2Engine

/-! ## Section 3: Unified 3-Step Constructive Backward Lift for Odd `M` and Arbitrary AP `A ℕ + B` -/

section UnifiedBackwardLift

/-- Elementary `p`-adic splitting of `n ≥ 1` as `p ^ v * c` with `¬ (p ∣ c)`. -/
private theorem split_prime_pow {p : ℕ} (hp : 2 ≤ p) :
    ∀ n : ℕ, 1 ≤ n → ∃ v c : ℕ, 1 ≤ c ∧ ¬ (p ∣ c) ∧ n = p ^ v * c := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hd : p ∣ n
    · rcases hd with ⟨k, rfl⟩
      have hk_pos : 1 ≤ k := by
        by_contra h0; have : k = 0 := by omega
        subst this; simp at hn
      have hk_lt : k < p * k := by nlinarith
      rcases ih k hk_lt hk_pos with ⟨v, c, hc1, hnd, hk_eq⟩
      refine ⟨v + 1, c, hc1, hnd, ?_⟩
      rw [hk_eq, pow_succ']; ring
    · exact ⟨0, n, hn, hd, by simp⟩

/-- **Core Uniform Backward-Lift Theorem (Odd `M`):**
Given `IsPrimRoot2Prime p`, `plus : Bool`, odd `M ≥ 1`, and `B : ℕ`, there exist FIXED `K ≥ 1`
and `Q_mod ≥ 1` (depending ONLY on `p` and `M`) such that `p ∣ Q_mod`, `M ∣ Q_mod`, and for EVERY
residue class `r < Q_mod` with `¬ (p ∣ r)` and EVERY floor `Nfloor : ℕ`, there exist `L, C : ℕ`
such that for EVERY `m ≥ 1` with `m % Q_mod = r`, setting
`y(m) := if plus then (2 ^ L * m - C) / p ^ K else (2 ^ L * m + C) / p ^ K` satisfies:
1. `Nfloor ≤ y(m)` and `B ≤ y(m)` and `1 ≤ y(m)`,
2. `y(m) ≡ B [MOD M]`,
3. `iterGen p plus (L + K) (y(m)) = m`,
4. Exact linear divisibility equation (`p ^ K * y(m) + C = 2 ^ L * m` or `p ^ K * y(m) = 2 ^ L * m + C`). -/
theorem iterGen_uniform_odd_mod_lift {p : ℕ} (hp : IsPrimRoot2Prime p) (plus : Bool)
    {M : ℕ} (hM_pos : 1 ≤ M) (hM_odd : M % 2 = 1) (B : ℕ) :
    ∃ K Q_mod : ℕ, 1 ≤ K ∧ 1 ≤ Q_mod ∧ p ∣ Q_mod ∧ M ∣ Q_mod ∧
      ∀ r < Q_mod, ¬ (p ∣ r) → ∀ Nfloor : ℕ,
        ∃ L C : ℕ,
          ∀ m : ℕ, 1 ≤ m → m % Q_mod = r →
            let y := if plus then (2 ^ L * m - C) / p ^ K else (2 ^ L * m + C) / p ^ K
            Nfloor ≤ y ∧ B ≤ y ∧ 1 ≤ y ∧ y ≡ B [MOD M] ∧
            iterGen p plus (L + K) y = m ∧
            (if plus then p ^ K * y + C = 2 ^ L * m else p ^ K * y = 2 ^ L * m + C) := by
  -- Factor M = p^b * c with p ∤ c and c odd
  rcases split_prime_pow (show 2 ≤ p by have := hp.ge_three; omega) M hM_pos with
    ⟨b, c, hc_pos, hc_ndvd_p, hM_eq⟩
  have hc_odd : c % 2 = 1 := by
    have h1 := congrArg (· % 2) hM_eq
    rw [hM_odd, Nat.mul_mod, odd_pow_mod_two hp.odd b] at h1
    omega
  have hc_cop_2 : Nat.Coprime 2 c := by
    rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr hc_odd
  have hc_cop_p : Nat.Coprime p c := hp.prime.coprime_iff_not_dvd.mpr hc_ndvd_p
  set phi_c := Nat.totient c
  have hphi_pos : 1 ≤ phi_c := Nat.totient_pos.mpr hc_pos
  have hp1_pos : 1 ≤ p - 1 := by have := hp.ge_three; omega
  set P := (p - 1) * phi_c
  have hP_ge2 : 2 ≤ P := by
    have h1 : 2 ≤ p - 1 := by have := hp.ge_three; omega
    have h2 : 2 * 1 ≤ (p - 1) * phi_c := Nat.mul_le_mul h1 hphi_pos
    dsimp only [P]; omega
  -- Split phi_c = p^v * phi_cop with p ∤ phi_cop
  rcases split_prime_pow (show 2 ≤ p by have := hp.ge_three; omega) phi_c hphi_pos with
    ⟨v, p_cop, hp_cop_pos, hp_cop_ndvd, hphi_split⟩
  have hP_split : P = (p - 1) * p ^ v * p_cop := by
    dsimp only [P]; rw [hphi_split]; ring
  set K := (v + 1) + c * phi_c
  have hK_ge : v + 1 ≤ K := by omega
  have hK_pos : 1 ≤ K := by omega
  set n_exp := K + b
  have hn_ge : v + 1 ≤ n_exp := by omega
  set Q_mod := p ^ n_exp * c
  have hQ_pos : 1 ≤ Q_mod := Nat.mul_pos (Nat.pow_pos hp.prime.pos) hc_pos
  have hp_dvd_Q : p ∣ Q_mod :=
    dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) c
  have hM_dvd_Q : M ∣ Q_mod := by
    rw [hM_eq]
    exact mul_dvd_mul_right (Nat.pow_dvd_pow p (by omega)) c
  refine ⟨K, Q_mod, hK_pos, hQ_pos, hp_dvd_Q, hM_dvd_Q, ?_⟩
  intro r hr_lt hr_ndvd Nfloor
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have : r = 0 := by omega
    subst this
    exact hr_ndvd (dvd_zero p)
  -- Base exponents f_base j = (K - j) * P
  set f_base : ℕ → ℕ := fun j => (K - j) * P
  -- C0 = backSum p (v + 1) f_base
  set C0 := backSum p (v + 1) f_base
  have hC0_ndvd : ¬ (p ∣ C0) := by
    unfold C0 backSum
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul]
    have hrest : p ∣ ∑ k ∈ Finset.range v, p ^ (k + 1) * 2 ^ f_base (k + 1) := by
      apply Finset.dvd_sum
      intro k _
      rw [pow_succ']
      exact dvd_mul_of_dvd_left (dvd_mul_right p _) _
    intro hd
    have h2 : p ∣ 2 ^ f_base 0 := (Nat.dvd_add_right hrest).mp hd
    have h2' : p ∣ 2 := hp.prime.dvd_of_dvd_pow h2
    have := Nat.le_of_dvd (by decide) h2'
    have := hp.ge_three; omega
  -- Step 1: Choose L0 so 2^L0 * r ≡ C0 (plus=true) or 2^L0 * r + C0 ≡ 0 (plus=false) [MOD p^(v+1)]
  set mod_v1 := p ^ (v + 1)
  have hmod_v1_pos : 0 < mod_v1 := Nat.pow_pos hp.prime.pos
  set rhs_v1 := if plus then C0 else (mod_v1 - C0 % mod_v1) % mod_v1
  have hrhs_v1_ndvd : ¬ (p ∣ rhs_v1) := by
    dsimp only [rhs_v1]
    cases plus
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro hd
      have h1 : p ∣ mod_v1 := dvd_pow_self p (by omega)
      have hlt : C0 % mod_v1 < mod_v1 := Nat.mod_lt _ hmod_v1_pos
      have h2 : (mod_v1 - C0 % mod_v1) % mod_v1 = mod_v1 - C0 % mod_v1 := by
        by_cases hz : C0 % mod_v1 = 0
        · exfalso; exact hC0_ndvd (dvd_trans h1 (Nat.dvd_of_mod_eq_zero hz))
        · exact Nat.mod_eq_of_lt (by omega)
      rw [h2] at hd
      have h3 : p ∣ C0 % mod_v1 := by
        have hsub := Nat.dvd_sub h1 hd
        rwa [show mod_v1 - (mod_v1 - C0 % mod_v1) = C0 % mod_v1 by omega] at hsub
      have h4 : p ∣ C0 := by
        have hdiv := Nat.div_add_mod C0 mod_v1
        rw [← hdiv]
        exact dvd_add (dvd_mul_of_dvd_left h1 _) h3
      exact hC0_ndvd h4
    · simpa using hC0_ndvd
  -- Solve 2^L0 * r ≡ rhs_v1 [MOD p^(v+1)] using surjectivity of 2^k
  rcases two_pow_surj_mod_pow hp (v + 1) (by omega) r hr_ndvd with ⟨e_r, _, he_r⟩
  rcases two_pow_surj_mod_pow hp (v + 1) (by omega) rhs_v1 hrhs_v1_ndvd with ⟨e_rhs, _, he_rhs⟩
  set Ev1 := (p - 1) * p ^ v
  have h2Ev1 : 2 ^ Ev1 ≡ 1 [MOD mod_v1] := by
    rcases (two_pow_phi_pow_exact hp (v + 1) (by omega)).1 with ⟨k, hk⟩
    simp only [Nat.add_sub_cancel] at hk
    have hge : 1 ≤ 2 ^ Ev1 := Nat.one_le_pow _ _ (by decide)
    have : 2 ^ Ev1 = 1 + mod_v1 * k := by dsimp only [Ev1, mod_v1] at hge ⊢; omega
    rw [this]; change (1 + mod_v1 * k) % mod_v1 = 1 % mod_v1; rw [Nat.add_mul_mod_self_left]
  set L0 := e_rhs + Ev1 * e_r - e_r
  have hL0_add : L0 + e_r = e_rhs + Ev1 * e_r := by
    have hEv1_pos : 1 ≤ Ev1 := Nat.mul_pos hp1_pos (Nat.pow_pos hp.prime.pos)
    have hle : 1 * e_r ≤ Ev1 * e_r := Nat.mul_le_mul_right e_r hEv1_pos
    dsimp only [L0]; omega
  have hL0_mod_v1 : 2 ^ L0 * r ≡ rhs_v1 [MOD mod_v1] := by
    calc
      2 ^ L0 * r ≡ 2 ^ L0 * 2 ^ e_r [MOD mod_v1] := he_r.symm.mul_left _
      _ = 2 ^ (L0 + e_r) := (pow_add 2 L0 e_r).symm
      _ = 2 ^ e_rhs * (2 ^ Ev1) ^ e_r := by rw [hL0_add, pow_add, pow_mul]
      _ ≡ rhs_v1 * 1 ^ e_r [MOD mod_v1] := he_rhs.mul (h2Ev1.pow e_r)
      _ = rhs_v1 := by simp
  -- Step 2: Choose R < c to match mod c without touching mod p^(v+1)
  have h2P_mod_c : 2 ^ P ≡ 1 [MOD c] := by
    dsimp only [P]
    rw [mul_comm (p - 1) phi_c, pow_mul]
    have h1 : 2 ^ phi_c ≡ 1 [MOD c] := Nat.ModEq.pow_totient hc_cop_2
    simpa using h1.pow (p - 1)
  have hp_phi_mod_c : p ^ phi_c ≡ 1 [MOD c] := Nat.ModEq.pow_totient hc_cop_p
  set Cbase := backSum p K f_base
  -- We want R < c such that:
  -- if plus:  Cbase + R * p^(v+1) + p^K * B ≡ 2^L0 * r [MOD c]
  -- if !plus: Cbase + R * p^(v+1) + 2^L0 * r ≡ p^K * B [MOD c]
  have hR_ex : ∃ R < c,
      if plus then Cbase + R * p ^ (v + 1) + p ^ K * B ≡ 2 ^ L0 * r [MOD c]
      else Cbase + R * p ^ (v + 1) + 2 ^ L0 * r ≡ p ^ K * B [MOD c] := by
    have hcop_pv1 : Nat.Coprime (p ^ (v + 1)) c := hc_cop_p.pow_left (v + 1)
    have htot_pv1 : (p ^ (v + 1)) ^ phi_c ≡ 1 [MOD c] := Nat.ModEq.pow_totient hcop_pv1
    set inv_pv1 := (p ^ (v + 1)) ^ (phi_c - 1)
    have hinv_pv1 : inv_pv1 * p ^ (v + 1) ≡ 1 [MOD c] := by
      dsimp only [inv_pv1]
      rw [← pow_succ, Nat.sub_add_cancel hphi_pos]
      exact htot_pv1
    -- Solve A0 + R * p^(v+1) ≡ T0 [MOD c]
    set A0 := if plus then Cbase + p ^ K * B else Cbase + 2 ^ L0 * r
    set T0 := if plus then 2 ^ L0 * r else p ^ K * B
    set diff_c := (T0 + c * A0 - A0) % c
    have hdiff_add : A0 + diff_c ≡ T0 [MOD c] := by
      have hge : A0 ≤ T0 + c * A0 := by
        have : 1 * A0 ≤ c * A0 := Nat.mul_le_mul_right A0 hc_pos
        omega
      calc
        A0 + diff_c ≡ A0 + (T0 + c * A0 - A0) [MOD c] := (Nat.mod_modEq _ _).add_left A0
        _ = T0 + c * A0 := by omega
        _ ≡ T0 [MOD c] := by
          change (T0 + c * A0) % c = T0 % c; rw [Nat.add_mul_mod_self_left]
    set R := (diff_c * inv_pv1) % c
    refine ⟨R, Nat.mod_lt _ hc_pos, ?_⟩
    have hR_mod : A0 + R * p ^ (v + 1) ≡ T0 [MOD c] := by
      calc
        A0 + R * p ^ (v + 1) ≡ A0 + (diff_c * inv_pv1) * p ^ (v + 1) [MOD c] :=
          ((Nat.mod_modEq _ _).mul_right _).add_left A0
        _ = A0 + diff_c * (inv_pv1 * p ^ (v + 1)) := by ring
        _ ≡ A0 + diff_c * 1 [MOD c] := (hinv_pv1.mul_left diff_c).add_left A0
        _ = A0 + diff_c := by ring
        _ ≡ T0 [MOD c] := hdiff_add
    cases plus
    · simp only [Bool.false_eq_true, ↓reduceIte] at hR_mod ⊢
      simpa [A0, T0, add_assoc, add_comm, add_left_comm] using hR_mod
    · simp only [↓reduceIte] at hR_mod ⊢
      simpa [A0, T0, add_assoc, add_comm, add_left_comm] using hR_mod
  rcases hR_ex with ⟨R, hR_lt, hR_mod⟩
  -- Define modified exponent function f : ℕ → ℕ
  set isShifted : ℕ → Bool := fun j =>
    decide (v + 1 ≤ j ∧ (j - (v + 1)) % phi_c = 0 ∧ (j - (v + 1)) / phi_c < R)
  set f : ℕ → ℕ := fun j => f_base j + if isShifted j then 1 else 0
  have hf_dec : ∀ j, j + 1 < K → f (j + 1) < f j := by
    intro j hj
    dsimp only [f, f_base]
    have h1 : K - j = (K - (j + 1)) + 1 := by omega
    rw [h1, add_mul, one_mul]
    cases isShifted j <;> cases isShifted (j + 1) <;> simp <;> omega
  set C := backSum p K f
  -- Show C ≡ C0 [MOD p^(v+1)]
  have hC_mod_v1 : C ≡ C0 [MOD mod_v1] := by
    unfold C C0 backSum
    have hsplit : Finset.range K = Finset.range (v + 1) ∪ Finset.Ico (v + 1) K := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (v + 1)) (Finset.Ico (v + 1) K) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hlow : ∑ j ∈ Finset.range (v + 1), p ^ j * 2 ^ f j =
        ∑ j ∈ Finset.range (v + 1), p ^ j * 2 ^ f_base j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj_lt : j < v + 1 := Finset.mem_range.mp hj
      have hsh : isShifted j = false := by
        dsimp only [isShifted]
        rw [decide_eq_false_iff_not]; omega
      simp [f, hsh]
    have hhi_dvd : mod_v1 ∣ ∑ j ∈ Finset.Ico (v + 1) K, p ^ j * 2 ^ f j := by
      apply Finset.dvd_sum
      intro j hj
      have hj_ge : v + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hj_ge) _
    rw [hlow]
    rcases hhi_dvd with ⟨t, ht⟩
    rw [ht]
    change (_ + mod_v1 * t) % mod_v1 = _ % mod_v1
    rw [Nat.add_mul_mod_self_left]
  -- Show C ≡ Cbase + R * p^(v+1) [MOD c]
  have hC_mod_c : C ≡ Cbase + R * p ^ (v + 1) [MOD c] := by
    unfold C Cbase backSum
    have hterm_eq : ∀ j ∈ Finset.range K,
        p ^ j * 2 ^ f j = p ^ j * 2 ^ f_base j + if isShifted j then p ^ j * 2 ^ f_base j else 0 := by
      intro j _
      dsimp only [f]
      cases isShifted j
      · simp
      · simp [pow_succ]; ring
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib]
    apply Nat.ModEq.add_left
    -- Evaluate the sum of shifted terms mod c
    set S_sh := (Finset.range K).filter (fun j => isShifted j = true)
    have hsum_filter :
        (∑ j ∈ Finset.range K, if isShifted j = true then p ^ j * 2 ^ f_base j else 0) =
        ∑ j ∈ S_sh, p ^ j * 2 ^ f_base j := by
      rw [Finset.sum_filter]
    rw [hsum_filter]
    have hS_eq : S_sh = (Finset.range R).image (fun i => (v + 1) + i * phi_c) := by
      ext j
      simp only [S_sh, Finset.mem_filter, Finset.mem_range, Finset.mem_image, isShifted,
        decide_eq_true_eq]
      constructor
      · rintro ⟨_, hge, hmod0, hdiv⟩
        refine ⟨(j - (v + 1)) / phi_c, hdiv, ?_⟩
        have hdm := Nat.div_add_mod (j - (v + 1)) phi_c
        rw [hmod0, add_zero, mul_comm] at hdm
        omega
      · rintro ⟨i, hi, rfl⟩
        refine ⟨?_, by omega, ?_, ?_⟩
        · have hle_c : i + 1 ≤ c := by omega
          have hmul_le : (i + 1) * phi_c ≤ c * phi_c := Nat.mul_le_mul_right phi_c hle_c
          have hlt_i : i * phi_c < c * phi_c := by rw [add_mul, one_mul] at hmul_le; omega
          dsimp only [K]; omega
        · simp [Nat.mul_mod_left]
        · simp [Nat.mul_div_cancel _ hphi_pos, hi]
    have hinj : Set.InjOn (fun i => (v + 1) + i * phi_c) (Finset.range R) := by
      intro a _ b _ hab
      dsimp only at hab
      have h1 : a * phi_c = b * phi_c := by omega
      exact Nat.eq_of_mul_eq_mul_right hphi_pos h1
    rw [hS_eq, Finset.sum_image hinj]
    have hconst : ∑ i ∈ Finset.range R, p ^ ((v + 1) + i * phi_c) * 2 ^ f_base ((v + 1) + i * phi_c) ≡
        ∑ _i ∈ Finset.range R, p ^ (v + 1) [MOD c] := by
      have hpoint : ∀ i : ℕ,
          p ^ ((v + 1) + i * phi_c) * 2 ^ f_base ((v + 1) + i * phi_c) ≡ p ^ (v + 1) [MOD c] := by
        intro i
        have h1 : p ^ ((v + 1) + i * phi_c) ≡ p ^ (v + 1) [MOD c] := by
          rw [pow_add, mul_comm i phi_c, pow_mul]
          simpa using (hp_phi_mod_c.pow i).mul_left (p ^ (v + 1))
        have h2 : 2 ^ f_base ((v + 1) + i * phi_c) ≡ 1 [MOD c] := by
          dsimp only [f_base]
          rw [mul_comm _ P, pow_mul]
          simpa using h2P_mod_c.pow _
        simpa using h1.mul h2
      have hsum_mod : ∀ (n : ℕ) (g : ℕ → ℕ) (a : ℕ),
          (∀ i, g i ≡ a [MOD c]) → ∑ i ∈ Finset.range n, g i ≡ ∑ _i ∈ Finset.range n, a [MOD c] := by
        intro n g a hg
        induction n with
        | zero => simp [Nat.ModEq]
        | succ n ihn =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          exact ihn.add (hg n)
      exact hsum_mod R _ _ hpoint
    simpa [Finset.sum_const, Finset.card_range, smul_eq_mul] using hconst
  -- Step 3: Lift mod p^(v+1) to mod p^(K+b) using two_pow_lift_mod_pow!
  set mod_n := p ^ n_exp
  have hmod_n_pos : 0 < mod_n := Nat.pow_pos hp.prime.pos
  set U := if plus then C + p ^ K * B else (mod_n * (C + 1) + p ^ K * B - C)
  have hU_sub_ge : C ≤ mod_n * (C + 1) + p ^ K * B := by
    have : 1 * (C + 1) ≤ mod_n * (C + 1) := Nat.mul_le_mul_right _ hmod_n_pos
    omega
  set V := 2 ^ L0 * r
  have hV_ndvd : ¬ (p ∣ V) := by
    intro hd
    rcases hp.prime.dvd_mul.mp hd with h2 | hr'
    · have h2' : p ∣ 2 := hp.prime.dvd_of_dvd_pow h2
      have := Nat.le_of_dvd (by decide) h2'
      have := hp.ge_three; omega
    · exact hr_ndvd hr'
  have hUV_v1 : U ≡ V [MOD mod_v1] := by
    have hv1_dvd_K : mod_v1 ∣ p ^ K := Nat.pow_dvd_pow p hK_ge
    have hv1_dvd_n : mod_v1 ∣ mod_n := Nat.pow_dvd_pow p hn_ge
    cases plus
    · have hU_eq : U = mod_n * (C + 1) + p ^ K * B - C := rfl
      have hrhs_eq : rhs_v1 = (mod_v1 - C0 % mod_v1) % mod_v1 := rfl
      have hUC : U + C ≡ 0 [MOD mod_v1] := by
        have h1 : U + C = mod_n * (C + 1) + p ^ K * B := by rw [hU_eq]; omega
        rw [h1]
        exact Nat.modEq_zero_iff_dvd.mpr
          (dvd_add (dvd_mul_of_dvd_left hv1_dvd_n _) (dvd_mul_of_dvd_left hv1_dvd_K _))
      have hVC : V + C ≡ 0 [MOD mod_v1] := by
        have h1 : V + C ≡ rhs_v1 + C0 [MOD mod_v1] := hL0_mod_v1.add hC_mod_v1
        have h2 : rhs_v1 + C0 ≡ 0 [MOD mod_v1] := by
          rw [hrhs_eq]
          have hlt : C0 % mod_v1 < mod_v1 := Nat.mod_lt _ hmod_v1_pos
          calc
            (mod_v1 - C0 % mod_v1) % mod_v1 + C0 ≡ (mod_v1 - C0 % mod_v1) + C0 % mod_v1 [MOD mod_v1] :=
              (Nat.mod_modEq _ _).add (Nat.mod_modEq _ _).symm
            _ = mod_v1 := by omega
            _ ≡ 0 [MOD mod_v1] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
        exact h1.trans h2
      exact Nat.ModEq.add_right_cancel' C (hUC.trans hVC.symm)
    · have hU_eq : U = C + p ^ K * B := rfl
      have hrhs_eq : rhs_v1 = C0 := rfl
      rw [hU_eq]
      rw [hrhs_eq] at hL0_mod_v1
      have hKB0 : p ^ K * B ≡ 0 [MOD mod_v1] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hv1_dvd_K B)
      calc
        C + p ^ K * B ≡ C0 + 0 [MOD mod_v1] := hC_mod_v1.add hKB0
        _ = C0 := add_zero C0
        _ ≡ 2 ^ L0 * r [MOD mod_v1] := hL0_mod_v1.symm
  rcases two_pow_lift_mod_pow hp hn_ge hP_split hp_cop_ndvd hV_ndvd hUV_v1 with ⟨t₀, _, ht₀⟩
  -- Pick s large enough so L > f 0 and (for plus=true) 2^L ≥ C + p^K * (max Nfloor B + 1)
  set Mlift := p ^ (n_exp - (v + 1))
  have hMlift_pos : 1 ≤ Mlift := Nat.pow_pos hp.prime.pos
  set need := max (f 0 + 1) (C + p ^ K * (max Nfloor B + 1) + 1)
  set s := need
  set L := L0 + (t₀ + s * Mlift) * P
  have hL_ge_need : need ≤ L := by
    dsimp only [L, s]
    have h1 : 1 ≤ Mlift * P := Nat.mul_pos hMlift_pos (by omega)
    have h2 : need * 1 ≤ need * (Mlift * P) := Nat.mul_le_mul_left need h1
    have h3 : (t₀ + need * Mlift) * P = t₀ * P + need * (Mlift * P) := by ring
    omega
  have hf0_lt_L : f 0 < L := by
    have : f 0 + 1 ≤ need := le_max_left _ _
    omega
  have h2L_ge : C + p ^ K * (max Nfloor B + 1) < 2 ^ L := by
    have hlt : L < 2 ^ L := Nat.lt_two_pow_self
    have : C + p ^ K * (max Nfloor B + 1) + 1 ≤ need := le_max_right _ _
    omega
  refine ⟨L, C, ?_⟩
  intro m hm_pos hm_mod
  have hm_mod_n : m ≡ r [MOD mod_n] := by
    have : m ≡ r [MOD Q_mod] := by change m % Q_mod = r % Q_mod; rw [hm_mod, Nat.mod_eq_of_lt hr_lt]
    exact this.of_dvd (dvd_mul_right mod_n c)
  have hm_mod_c : m ≡ r [MOD c] := by
    have : m ≡ r [MOD Q_mod] := by change m % Q_mod = r % Q_mod; rw [hm_mod, Nat.mod_eq_of_lt hr_lt]
    exact this.of_dvd (dvd_mul_left c mod_n)
  -- Check 2^L * m congruence mod mod_n and mod c!
  have h2L_mod_n : 2 ^ L * m ≡ U [MOD mod_n] := by
    calc
      2 ^ L * m ≡ 2 ^ L * r [MOD mod_n] := hm_mod_n.mul_left _
      _ = 2 ^ ((t₀ + s * Mlift) * P) * (2 ^ L0 * r) := by
        dsimp only [L]; rw [pow_add]; ring
      _ ≡ U [MOD mod_n] := ht₀ s
  have h2L_mod_c : 2 ^ L * m ≡ 2 ^ L0 * r [MOD c] := by
    have hstep_c : 2 ^ ((t₀ + s * Mlift) * P) ≡ 1 [MOD c] := by
      rw [mul_comm _ P, pow_mul]; simpa using h2P_mod_c.pow _
    calc
      2 ^ L * m ≡ 2 ^ L * r [MOD c] := hm_mod_c.mul_left _
      _ = 2 ^ ((t₀ + s * Mlift) * P) * (2 ^ L0 * r) := by
        dsimp only [L]; rw [pow_add]; ring
      _ ≡ 1 * (2 ^ L0 * r) [MOD c] := hstep_c.mul_right _
      _ = 2 ^ L0 * r := one_mul _
  have hcop_nc : Nat.Coprime mod_n c := hc_cop_p.pow_left n_exp
  have hpK_pos : 0 < p ^ K := Nat.pow_pos hp.prime.pos
  cases plus
  · -- Case plus = false: p^K * y = 2^L * m + C
    have hU_eq : U = mod_n * (C + 1) + p ^ K * B - C := rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at hR_mod ⊢
    have hsum_mod_n : 2 ^ L * m + C ≡ p ^ K * B [MOD mod_n] := by
      calc
        2 ^ L * m + C ≡ U + C [MOD mod_n] := h2L_mod_n.add_right C
        _ = p ^ K * B + mod_n * (C + 1) := by rw [hU_eq]; omega
        _ ≡ p ^ K * B [MOD mod_n] := by
          change (p ^ K * B + mod_n * (C + 1)) % mod_n = (p ^ K * B) % mod_n
          rw [Nat.add_mul_mod_self_left]
    have hsum_mod_c : 2 ^ L * m + C ≡ p ^ K * B [MOD c] := by
      calc
        2 ^ L * m + C ≡ 2 ^ L0 * r + (Cbase + R * p ^ (v + 1)) [MOD c] :=
          h2L_mod_c.add hC_mod_c
        _ = Cbase + R * p ^ (v + 1) + 2 ^ L0 * r := by ring
        _ ≡ p ^ K * B [MOD c] := hR_mod
    have hsum_mod_Q : 2 ^ L * m + C ≡ p ^ K * B [MOD Q_mod] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop_nc).mp ⟨hsum_mod_n, hsum_mod_c⟩
    have hdvd_pK : p ^ K ∣ (2 ^ L * m + C) := by
      have h1 : 2 ^ L * m + C ≡ p ^ K * B [MOD p ^ K] :=
        hsum_mod_Q.of_dvd (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by omega)) c)
      exact Nat.dvd_of_mod_eq_zero (by rw [h1, Nat.mul_mod_right])
    set y := (2 ^ L * m + C) / p ^ K
    have hy_eq : p ^ K * y = 2 ^ L * m + C := Nat.mul_div_cancel' hdvd_pK
    have hy_big : max Nfloor B + 1 ≤ y := by
      have h1 : p ^ K * (max Nfloor B + 1) < p ^ K * y := by
        rw [hy_eq]
        have : 2 ^ L ≤ 2 ^ L * m := Nat.le_mul_of_pos_right _ hm_pos
        omega
      exact le_of_lt (Nat.lt_of_mul_lt_mul_left h1)
    have hy_mod_M : y ≡ B [MOD M] := by
      have hQ_eq : Q_mod = p ^ K * M := by
        dsimp only [Q_mod, mod_n, n_exp]
        rw [hM_eq, pow_add]; ring
      rw [hQ_eq, ← hy_eq] at hsum_mod_Q
      exact Nat.ModEq.mul_left_cancel' (ne_of_gt hpK_pos) hsum_mod_Q
    have hiter := iterGen_exact_backward_eq hp.odd hp.ge_three false K f L y m
      hf_dec (Or.inr hf0_lt_L) (by omega) hm_pos (by simpa [C] using hy_eq)
    exact ⟨by omega, by omega, by omega, hy_mod_M, hiter, hy_eq⟩
  · -- Case plus = true: p^K * y + C = 2^L * m
    have hU_eq : U = C + p ^ K * B := rfl
    rw [hU_eq] at h2L_mod_n
    simp only [↓reduceIte] at hR_mod ⊢
    have h2L_mod_c' : 2 ^ L * m ≡ C + p ^ K * B [MOD c] := by
      calc
        2 ^ L * m ≡ 2 ^ L0 * r [MOD c] := h2L_mod_c
        _ ≡ Cbase + R * p ^ (v + 1) + p ^ K * B [MOD c] := hR_mod.symm
        _ ≡ C + p ^ K * B [MOD c] := hC_mod_c.symm.add_right _
    have h2L_mod_Q : 2 ^ L * m ≡ C + p ^ K * B [MOD Q_mod] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop_nc).mp ⟨h2L_mod_n, h2L_mod_c'⟩
    have hge_C : C + p ^ K * (max Nfloor B + 1) < 2 ^ L * m := by
      have : 2 ^ L ≤ 2 ^ L * m := Nat.le_mul_of_pos_right _ hm_pos
      omega
    have hsub_mod_Q : 2 ^ L * m - C ≡ p ^ K * B [MOD Q_mod] := by
      apply Nat.ModEq.add_right_cancel' C
      rw [Nat.sub_add_cancel (by omega)]
      simpa [add_comm] using h2L_mod_Q
    have hdvd_pK : p ^ K ∣ (2 ^ L * m - C) := by
      have h1 : 2 ^ L * m - C ≡ p ^ K * B [MOD p ^ K] :=
        hsub_mod_Q.of_dvd (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by omega)) c)
      exact Nat.dvd_of_mod_eq_zero (by rw [h1, Nat.mul_mod_right])
    set y := (2 ^ L * m - C) / p ^ K
    have hy_eq : p ^ K * y + C = 2 ^ L * m := by
      rw [Nat.mul_div_cancel' hdvd_pK, Nat.sub_add_cancel (by omega)]
    have hy_big : max Nfloor B + 1 ≤ y := by
      have h1 : p ^ K * (max Nfloor B + 1) < p ^ K * y := by omega
      exact le_of_lt (Nat.lt_of_mul_lt_mul_left h1)
    have hy_mod_M : y ≡ B [MOD M] := by
      have hQ_eq : Q_mod = p ^ K * M := by
        dsimp only [Q_mod, mod_n, n_exp]
        rw [hM_eq, pow_add]; ring
      rw [hQ_eq, ← Nat.mul_div_cancel' hdvd_pK] at hsub_mod_Q
      exact Nat.ModEq.mul_left_cancel' (ne_of_gt hpK_pos) hsub_mod_Q
    have hiter := iterGen_exact_backward_eq hp.odd hp.ge_three true K f L y m
      hf_dec (Or.inr hf0_lt_L) (by omega) hm_pos (by simpa [C] using hy_eq)
    exact ⟨by omega, by omega, by omega, hy_mod_M, hiter, hy_eq⟩

/-- **Universal AP Infinitely-Many-Ancestors Theorem for `iterGen p plus`:**
for every `m ≥ 1` with `p ∤ m`, every `A ≥ 1`, and every `B : ℕ`, there exist arbitrarily large
`x ≡ B [MOD A]` reaching `m` under `iterGen p plus`. -/
theorem iterGen_ap_infinitely_many_ancestors {p : ℕ} (hp : IsPrimRoot2Prime p) (plus : Bool)
    {m A : ℕ} (hm : 1 ≤ m) (hnd : ¬ (p ∣ m)) (hA : 1 ≤ A) (B N : ℕ) :
    ∃ x : ℕ, N ≤ x ∧ 1 ≤ x ∧ x ≡ B [MOD A] ∧ ∃ t : ℕ, iterGen p plus t x = m := by
  -- Split A = 2^a * d with d odd
  rcases split_prime_pow (p := 2) (by decide) A hA with ⟨a, d, hd_pos, hd_ndvd2, hA_eq⟩
  have hd_odd : d % 2 = 1 := by
    have : d % 2 ≠ 0 := fun h => hd_ndvd2 (Nat.dvd_of_mod_eq_zero h)
    omega
  set B' := B + A
  have hB'_pos : 1 ≤ B' := by omega
  rcases iterGen_forward_two_pow_elim hp.odd hp.ge_three plus a B' d hB'_pos with
    ⟨Lfwd, Kfwd, B₁, hB₁_pos, hfwd⟩
  set M := p ^ Kfwd * d
  have hM_pos : 1 ≤ M := Nat.mul_pos (Nat.pow_pos hp.prime.pos) hd_pos
  have hM_odd : M % 2 = 1 := by
    dsimp only [M]; rw [Nat.mul_mod, odd_pow_mod_two hp.odd Kfwd, hd_odd]
  rcases iterGen_uniform_odd_mod_lift hp plus hM_pos hM_odd B₁ with
    ⟨K, Q_mod, _, hQ_pos, hp_dvd_Q, _, hlift⟩
  have hmr_ndvd : ¬ (p ∣ m % Q_mod) := by
    intro h
    apply hnd
    have hdiv := Nat.div_add_mod m Q_mod
    rw [← hdiv]
    exact dvd_add (dvd_mul_of_dvd_left hp_dvd_Q _) h
  set Nfloor := B₁ + M * N
  rcases hlift (m % Q_mod) (Nat.mod_lt m hQ_pos) hmr_ndvd Nfloor with ⟨L, C, hspec⟩
  rcases hspec m hm rfl with ⟨hy_floor, hy_ge_B1, _, hy_mod_M, hy_iter, _⟩
  have hdvd_M : M ∣ (if plus then (2 ^ L * m - C) / p ^ K else (2 ^ L * m + C) / p ^ K) - B₁ :=
    (Nat.modEq_iff_dvd' hy_ge_B1).mp hy_mod_M.symm
  rcases hdvd_M with ⟨q, hq⟩
  set y := if plus then (2 ^ L * m - C) / p ^ K else (2 ^ L * m + C) / p ^ K
  have hy_decomp : B₁ + M * q = y := by omega
  set x := B' + A * q
  refine ⟨x, ?_, ?_, ?_, Lfwd + (L + K), ?_⟩
  · have hq_ge_N : N ≤ q := by
      have : M * N ≤ M * q := by omega
      exact Nat.le_of_mul_le_mul_left this hM_pos
    have : 1 * N ≤ A * q := Nat.mul_le_mul hA hq_ge_N
    dsimp only [x]; omega
  · dsimp only [x]; omega
  · dsimp only [x, B']
    rw [show B + A + A * q = B + A * (q + 1) by ring]
    change (B + A * (q + 1)) % A = B % A
    rw [Nat.add_mul_mod_self_left]
  · rw [iterGen_add]
    dsimp only [x]
    rw [hA_eq, hfwd q, hy_decomp]
    exact hy_iter

/-- **Universal AP Infinitely-Many-Coalescing-Orbits Theorem for `iterGen p plus`:**
for EVERY `m ≥ 1` (even when `p ∣ m`), every `A ≥ 1`, and every `B : ℕ`, there exist arbitrarily
large `x ≡ B [MOD A]` coalescing with the orbit of `m`. -/
theorem iterGen_ap_infinitely_many_coalesce {p : ℕ} (hp : IsPrimRoot2Prime p) (plus : Bool)
    {m A : ℕ} (hm : 1 ≤ m) (hA : 1 ≤ A) (B N : ℕ) :
    ∃ x : ℕ, N ≤ x ∧ 1 ≤ x ∧ x ≡ B [MOD A] ∧
      ∃ t₁ t₂ : ℕ, iterGen p plus t₁ x = iterGen p plus t₂ m := by
  rcases iterGen_strip_prime hp.ge_three plus m hm with ⟨s, hs1, hs_ndvd⟩
  rcases iterGen_ap_infinitely_many_ancestors hp plus hs1 hs_ndvd hA B N with
    ⟨x, hxN, hx1, hxmod, t, ht⟩
  exact ⟨x, hxN, hx1, hxmod, t, s, ht⟩

/-- **General Transfer Along Coalescence to Any Cycle-Closed Target Set:**
if every element of `T` returns to `T` under `stepGen` (i.e., `∀ z ∈ T, ∃ d ≥ 1, iterGen p plus d z ∈ T`,
or `∀ z ∈ T, ∀ k, ∃ r, iterGen p plus r (iterGen p plus k z) ∈ T`), then coalescence preserves
eventual entry into `T`. -/
theorem iterGen_coalesce_reaches_target {p : ℕ} (plus : Bool) (T : ℕ → Prop)
    (hT_return : ∀ z, T z → ∀ k, ∃ r, T (iterGen p plus r (iterGen p plus k z)))
    {x y : ℕ} (hcoal : ∃ t₁ t₂, iterGen p plus t₁ x = iterGen p plus t₂ y)
    (hx : ∃ s, T (iterGen p plus s x)) :
    ∃ s', T (iterGen p plus s' y) := by
  rcases hcoal with ⟨t₁, t₂, heq⟩
  rcases hx with ⟨s, hs⟩
  by_cases hle : t₁ ≤ s
  · refine ⟨t₂ + (s - t₁), ?_⟩
    rw [iterGen_add, ← heq, ← iterGen_add, Nat.add_sub_cancel' hle]
    exact hs
  · have hlt : s ≤ t₁ := by omega
    rcases hT_return (iterGen p plus s x) hs (t₁ - s) with ⟨r, hr⟩
    refine ⟨t₂ + r, ?_⟩
    rw [iterGen_add, ← heq]
    have : iterGen p plus t₁ x = iterGen p plus (t₁ - s) (iterGen p plus s x) := by
      rw [← iterGen_add, Nat.add_sub_cancel' hlt]
    rw [this]
    exact hr

/-- **General Monks Sufficiency for Any Cycle-Closed Target Set `T`:**
if all sufficiently large positive integers in `A ℕ + B` eventually enter `T`, then EVERY
positive integer eventually enters `T`. -/
theorem iterGen_cofinite_ap_sufficient {p : ℕ} (hp : IsPrimRoot2Prime p) (plus : Bool)
    (T : ℕ → Prop)
    (hT_return : ∀ z, T z → ∀ k, ∃ r, T (iterGen p plus r (iterGen p plus k z)))
    {A : ℕ} (hA : 1 ≤ A) (B X₀ : ℕ)
    (hap : ∀ x : ℕ, X₀ ≤ x → 1 ≤ x → x ≡ B [MOD A] → ∃ t, T (iterGen p plus t x)) :
    ∀ m : ℕ, 1 ≤ m → ∃ t : ℕ, T (iterGen p plus t m) := by
  intro m hm
  rcases iterGen_ap_infinitely_many_coalesce hp plus hm hA B X₀ with
    ⟨x, hxN, hx1, hxmod, hcoal⟩
  exact iterGen_coalesce_reaches_target plus T hT_return hcoal (hap x hxN hx1 hxmod)

end UnifiedBackwardLift

/-! ## Section 4: Pillar 1 — Full Universal Monks (2006) AP Sufficiency on Frozen `Collatz.iter` -/

section Pillar1Monks

private theorem collatz_one_cycle_return (k : ℕ) :
    ∃ r : ℕ, Collatz.iter r (Collatz.iter k 1) = 1 := by
  have h3 : Collatz.iter 3 1 = 1 := by decide
  have hmul : ∀ q : ℕ, Collatz.iter (3 * q) 1 = 1 := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [show 3 * (q + 1) = 3 * q + 3 by ring, ← iterGen_three_true_eq, iterGen_add,
        iterGen_three_true_eq, ih, h3]
  refine ⟨3 * (k + 1) - k, ?_⟩
  rw [← iterGen_three_true_eq, ← iterGen_add, iterGen_three_true_eq,
    Nat.add_sub_cancel' (by omega)]
  exact hmul (k + 1)

/-- **Universal Collatz AP Ancestor Theorem (for `3 ∤ m`):**
for every `m ≥ 1` with `3 ∤ m`, every `A ≥ 1`, and every `B : ℕ`, there exist arbitrarily large
`x ≡ B [MOD A]` with `∃ t, Collatz.iter t x = m`. -/
theorem collatz_ap_infinitely_many_ancestors {m A : ℕ} (hm : 1 ≤ m) (hnd : ¬ (3 ∣ m))
    (hA : 1 ≤ A) (B N : ℕ) :
    ∃ x : ℕ, N ≤ x ∧ 1 ≤ x ∧ x ≡ B [MOD A] ∧ ∃ t : ℕ, Collatz.iter t x = m := by
  simpa only [iterGen_three_true_eq] using
    iterGen_ap_infinitely_many_ancestors isPrimRoot2Prime_three true hm hnd hA B N

/-- **Universal Collatz AP Coalescence Theorem (for ALL `m ≥ 1`):**
for every `m ≥ 1`, every `A ≥ 1`, and every `B : ℕ`, there exist arbitrarily large `x ≡ B [MOD A]`
whose Collatz orbit coalesces with the orbit of `m`. -/
theorem collatz_ap_infinitely_many_coalesce {m A : ℕ} (hm : 1 ≤ m) (hA : 1 ≤ A) (B N : ℕ) :
    ∃ x : ℕ, N ≤ x ∧ 1 ≤ x ∧ x ≡ B [MOD A] ∧
      ∃ t₁ t₂ : ℕ, Collatz.iter t₁ x = Collatz.iter t₂ m := by
  simpa only [iterGen_three_true_eq] using
    iterGen_ap_infinitely_many_coalesce isPrimRoot2Prime_three true hm hA B N

/-- Coalescing Collatz orbits share `ReachesOne`. -/
theorem collatz_coalesce_reachesOne_iff {x y : ℕ}
    (hcoal : ∃ t₁ t₂ : ℕ, Collatz.iter t₁ x = Collatz.iter t₂ y) :
    ReachesOne x ↔ ReachesOne y := by
  have hret : ∀ z, z = 1 → ∀ k, ∃ r, iterGen 3 true r (iterGen 3 true k z) = 1 := by
    intro z hz k; subst hz
    simpa only [iterGen_three_true_eq] using collatz_one_cycle_return k
  have hcoal' : ∃ t₁ t₂, iterGen 3 true t₁ x = iterGen 3 true t₂ y := by
    simpa only [iterGen_three_true_eq] using hcoal
  have hcoal_sym : ∃ t₁ t₂, iterGen 3 true t₁ y = iterGen 3 true t₂ x := by
    rcases hcoal' with ⟨t₁, t₂, heq⟩; exact ⟨t₂, t₁, heq.symm⟩
  constructor
  · intro hx
    simpa only [ReachesOne, iterGen_three_true_eq] using
      iterGen_coalesce_reaches_target true (· = 1) hret hcoal'
        (by simpa only [ReachesOne, iterGen_three_true_eq] using hx)
  · intro hy
    simpa only [ReachesOne, iterGen_three_true_eq] using
      iterGen_coalesce_reaches_target true (· = 1) hret hcoal_sym
        (by simpa only [ReachesOne, iterGen_three_true_eq] using hy)

/-- **Cofinite Monks (2006) Sufficiency Theorem on Frozen `Collatz.iter`:**
for every `A ≥ 1`, `B : ℕ`, and threshold `X₀ : ℕ`, if every `x ≥ X₀` with `x ≥ 1` and
`x ≡ B [MOD A]` reaches `1`, then `Collatz.Conjecture` holds. -/
theorem monks_cofinite_ap_sufficient {A : ℕ} (hA : 1 ≤ A) (B X₀ : ℕ)
    (hap : ∀ x : ℕ, X₀ ≤ x → 1 ≤ x → x ≡ B [MOD A] → ∃ t : ℕ, Collatz.iter t x = 1) :
    Collatz.Conjecture := by
  intro m hm
  have hret : ∀ z, z = 1 → ∀ k, ∃ r, iterGen 3 true r (iterGen 3 true k z) = 1 := by
    intro z hz k; subst hz
    simpa only [iterGen_three_true_eq] using collatz_one_cycle_return k
  have hap' : ∀ x, X₀ ≤ x → 1 ≤ x → x ≡ B [MOD A] → ∃ t, iterGen 3 true t x = 1 := by
    simpa only [iterGen_three_true_eq] using hap
  simpa only [iterGen_three_true_eq] using
    iterGen_cofinite_ap_sufficient isPrimRoot2Prime_three true (· = 1) hret hA B X₀ hap' m hm

/-- **Monks (2006) Universal AP Sufficiency Theorem (Congruence Form) on Frozen `Collatz.iter`:**
for every `A ≥ 1` and `B : ℕ`, if every positive `x ≡ B [MOD A]` reaches `1`, then
`Collatz.Conjecture` holds. -/
theorem monks_every_ap_sufficient_mod {A : ℕ} (hA : 1 ≤ A) (B : ℕ)
    (hap : ∀ x : ℕ, 1 ≤ x → x ≡ B [MOD A] → ∃ t : ℕ, Collatz.iter t x = 1) :
    Collatz.Conjecture :=
  monks_cofinite_ap_sufficient hA B 0 (fun x _ hx1 hxm => hap x hx1 hxm)

/-- **Full Universal Monks (2006) Arithmetic-Progression Sufficiency Theorem on Frozen `Collatz.iter`:**
for EVERY `A ≥ 1` and EVERY `B : ℕ`, if every positive integer in the arithmetic progression
`A * n + B` (`n : ℕ`) reaches `1` under frozen `Collatz.iter`, then `Collatz.Conjecture` holds. -/
theorem monks_every_ap_sufficient {A : ℕ} (hA : 1 ≤ A) (B : ℕ)
    (hap : ∀ n : ℕ, 1 ≤ A * n + B → ∃ t : ℕ, Collatz.iter t (A * n + B) = 1) :
    Collatz.Conjecture := by
  apply monks_cofinite_ap_sufficient hA B B
  intro x hxB hx1 hxmod
  have hdvd : A ∣ x - B := (Nat.modEq_iff_dvd' hxB).mp hxmod.symm
  rcases hdvd with ⟨n, hn⟩
  have hx_eq : x = A * n + B := by omega
  rw [hx_eq] at hx1 ⊢
  exact hap n hx1

end Pillar1Monks

/-! ## Section 5: Pillar 2 — Quantitative `Basin(1) ∩ (A ℕ + B)` Power-Law Density (`N^{17/20} = N^{0.85}`) -/

section Pillar2APDensity85

/-- Count of integers `x ∈ [1, N]` with `x ≡ B [MOD A]` reaching `1` under frozen `Collatz.iter`. -/
noncomputable def apReachOneCount (A B N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun x => x ≡ B [MOD A] ∧ ReachesOne x)).card

/-- Count of indices `n ∈ [1, N]` such that `A * n + B` reaches `1` under frozen `Collatz.iter`. -/
noncomputable def apIndexReachOneCount (A B N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n => ReachesOne (A * n + B))).card

/-- **Uniform Affine Backward-Lifting Family into `A ℕ + B` on Frozen `Collatz.iter`:**
for every `A ≥ 1` and `B : ℕ`, there exist a modulus `Q ≥ 1` (`3 ∣ Q`), a linear multiplier
`D ≥ 1`, and a family of functions `lift : ℕ → ℕ → ℕ` (indexed by `r < Q`) such that on every
residue class `r < Q` with `3 ∤ r`:
1. `lift r` is strictly increasing (hence injective) on `{m ≥ 1 | m % Q = r}`,
2. `1 ≤ lift r m ≤ D * m` and `B ≤ lift r m`,
3. `lift r m ≡ B [MOD A]`,
4. `ReachesOne m → ReachesOne (lift r m)`. -/
theorem collatz_ap_uniform_affine_lift {A : ℕ} (hA : 1 ≤ A) (B : ℕ) :
    ∃ Q D : ℕ, 1 ≤ Q ∧ 3 ∣ Q ∧ 1 ≤ D ∧
      ∃ lift : ℕ → ℕ → ℕ,
        ∀ r < Q, ¬ (3 ∣ r) →
          (∀ m₁ m₂, 1 ≤ m₁ → 1 ≤ m₂ → m₁ % Q = r → m₂ % Q = r →
            m₁ < m₂ → lift r m₁ < lift r m₂) ∧
          (∀ m, 1 ≤ m → m % Q = r →
            1 ≤ lift r m ∧ B ≤ lift r m ∧ lift r m ≤ D * m ∧
            lift r m ≡ B [MOD A] ∧ (ReachesOne m → ReachesOne (lift r m))) := by
  classical
  rcases split_prime_pow (p := 2) (by decide) A hA with ⟨a, d, hd_pos, hd_ndvd2, hA_eq⟩
  have hd_odd : d % 2 = 1 := by
    have : d % 2 ≠ 0 := fun h => hd_ndvd2 (Nat.dvd_of_mod_eq_zero h)
    omega
  set B' := B + A
  have hB'_pos : 1 ≤ B' := by omega
  rcases iterGen_forward_two_pow_elim isPrimRoot2Prime_three.odd
      isPrimRoot2Prime_three.ge_three true a B' d hB'_pos with
    ⟨Lfwd, Kfwd, B₁, hB₁_pos, hfwd⟩
  set M := 3 ^ Kfwd * d
  have hM_pos : 1 ≤ M := Nat.mul_pos (by positivity) hd_pos
  have hM_odd : M % 2 = 1 := by
    dsimp only [M]; rw [Nat.mul_mod, odd_pow_mod_two isPrimRoot2Prime_three.odd Kfwd, hd_odd]
  rcases iterGen_uniform_odd_mod_lift isPrimRoot2Prime_three true hM_pos hM_odd B₁ with
    ⟨K, Q, hK_pos, hQ_pos, h3_dvd_Q, _, hlift⟩
  -- Extract (L r, C r) for each r < Q with ¬ 3 ∣ r using Classical.choose
  have hchoice : ∀ r : ℕ, ∃ pLC : ℕ × ℕ,
      (r < Q ∧ ¬ (3 ∣ r)) →
        ∀ m : ℕ, 1 ≤ m → m % Q = r →
          let y := (2 ^ pLC.1 * m - pLC.2) / 3 ^ K
          B₁ ≤ y ∧ 1 ≤ y ∧ y ≡ B₁ [MOD M] ∧
          iterGen 3 true (pLC.1 + K) y = m ∧
          3 ^ K * y + pLC.2 = 2 ^ pLC.1 * m := by
    intro r
    by_cases hr : r < Q ∧ ¬ (3 ∣ r)
    · rcases hlift r hr.1 hr.2 B₁ with ⟨L, C, hspec⟩
      refine ⟨(L, C), fun _ m hm1 hmr => ?_⟩
      rcases hspec m hm1 hmr with ⟨_, hB1, h1, hmod, hiter, heq⟩
      exact ⟨hB1, h1, hmod, hiter, heq⟩
    · exact ⟨(0, 0), fun h => absurd h hr⟩
  choose pLC hpLC using hchoice
  set Lfn : ℕ → ℕ := fun r => (pLC r).1
  set Cfn : ℕ → ℕ := fun r => (pLC r).2
  set yfn : ℕ → ℕ → ℕ := fun r m => (2 ^ Lfn r * m - Cfn r) / 3 ^ K
  set lift : ℕ → ℕ → ℕ := fun r m => B' + A * ((yfn r m - B₁) / M)
  set D : ℕ := max 1 ((Finset.range Q).sup (fun r => B' + A * 2 ^ Lfn r))
  refine ⟨Q, D, hQ_pos, h3_dvd_Q, le_max_left _ _, lift, ?_⟩
  intro r hr_lt hr_ndvd
  have hspec := hpLC r ⟨hr_lt, hr_ndvd⟩
  constructor
  · intro m₁ m₂ hm1 hm2 hmr1 hmr2 hlt
    rcases hspec m₁ hm1 hmr1 with ⟨hy1_B1, _, hy1_mod, _, hy1_eq⟩
    rcases hspec m₂ hm2 hmr2 with ⟨hy2_B1, _, hy2_mod, _, hy2_eq⟩
    have hy_lt : yfn r m₁ < yfn r m₂ := by
      have h1 : 3 ^ K * yfn r m₁ + Cfn r < 3 ^ K * yfn r m₂ + Cfn r := by
        rw [hy1_eq, hy2_eq]
        exact Nat.mul_lt_mul_of_pos_left hlt (by positivity)
      have h2 : 3 ^ K * yfn r m₁ < 3 ^ K * yfn r m₂ := by omega
      exact Nat.lt_of_mul_lt_mul_left h2
    have hd1 : M ∣ yfn r m₁ - B₁ := (Nat.modEq_iff_dvd' hy1_B1).mp hy1_mod.symm
    have hd2 : M ∣ yfn r m₂ - B₁ := (Nat.modEq_iff_dvd' hy2_B1).mp hy2_mod.symm
    have hq_lt : (yfn r m₁ - B₁) / M < (yfn r m₂ - B₁) / M := by
      have hsub_lt : yfn r m₁ - B₁ < yfn r m₂ - B₁ := by
        dsimp only [yfn, Lfn, Cfn] at hy_lt hy1_B1 hy2_B1 ⊢; omega
      have h1 : M * ((yfn r m₁ - B₁) / M) < M * ((yfn r m₂ - B₁) / M) := by
        rw [Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]; exact hsub_lt
      exact Nat.lt_of_mul_lt_mul_left h1
    dsimp only [lift]
    have : A * ((yfn r m₁ - B₁) / M) < A * ((yfn r m₂ - B₁) / M) :=
      Nat.mul_lt_mul_of_pos_left hq_lt hA
    omega
  · intro m hm1 hmr
    rcases hspec m hm1 hmr with ⟨hy_B1, _, hy_mod, hy_iter, hy_eq⟩
    have hdM : M ∣ yfn r m - B₁ := (Nat.modEq_iff_dvd' hy_B1).mp hy_mod.symm
    have hD_ge : B' + A * 2 ^ Lfn r ≤ D :=
      le_trans (Finset.le_sup (f := fun r => B' + A * 2 ^ Lfn r) (Finset.mem_range.mpr hr_lt))
        (le_max_right _ _)
    have hy_le : yfn r m ≤ 2 ^ Lfn r * m := by
      have h1 : 1 * yfn r m ≤ 3 ^ K * yfn r m :=
        Nat.mul_le_mul_right _ (Nat.one_le_pow K 3 (by decide))
      dsimp only [yfn, Lfn, Cfn] at h1 hy_eq ⊢
      omega
    have hq_le : (yfn r m - B₁) / M ≤ 2 ^ Lfn r * m :=
      le_trans (Nat.div_le_self _ _) (le_trans (Nat.sub_le _ _) hy_le)
    have hlift_le : lift r m ≤ D * m := by
      dsimp only [lift]
      calc
        B' + A * ((yfn r m - B₁) / M) ≤ B' + A * (2 ^ Lfn r * m) := by
          exact Nat.add_le_add_left (Nat.mul_le_mul_left A hq_le) B'
        _ ≤ B' * m + A * 2 ^ Lfn r * m := by
          have : B' * 1 ≤ B' * m := Nat.mul_le_mul_left B' hm1
          have : A * (2 ^ Lfn r * m) = A * 2 ^ Lfn r * m := by ring
          omega
        _ = (B' + A * 2 ^ Lfn r) * m := by ring
        _ ≤ D * m := Nat.mul_le_mul_right m hD_ge
    have hlift_mod : lift r m ≡ B [MOD A] := by
      dsimp only [lift, B']
      rw [show B + A + A * ((yfn r m - B₁) / M) = B + A * (((yfn r m - B₁) / M) + 1) by ring]
      change (B + A * (((yfn r m - B₁) / M) + 1)) % A = B % A
      rw [Nat.add_mul_mod_self_left]
    have hlift_iter : Collatz.iter (Lfwd + (Lfn r + K)) (lift r m) = m := by
      rw [← iterGen_three_true_eq, iterGen_add]
      dsimp only [lift]
      rw [hA_eq, hfwd, Nat.mul_div_cancel' hdM, Nat.add_sub_of_le hy_B1]
      exact hy_iter
    refine ⟨by dsimp only [lift, B']; omega, by dsimp only [lift, B']; omega,
      hlift_le, hlift_mod, ?_⟩
    rintro ⟨t, ht⟩
    exact ⟨Lfwd + (Lfn r + K) + t, by
      rw [← iterGen_three_true_eq, iterGen_add, iterGen_three_true_eq, hlift_iter]
      exact ht⟩

private theorem nat_power_lower_from_real {p q N₀ : ℕ} (hq : 0 < q) {f : ℕ → ℕ}
    (h : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N₀ ≤ N → c * (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (f N : ℝ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, N₀ ≤ N → N ^ p ≤ C * (f N) ^ q := by
  rcases h with ⟨c, hc, hf⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  set C : ℕ := Nat.ceil (c⁻¹ ^ q) + 1
  refine ⟨C, Nat.succ_pos _, ?_⟩
  intro N hN
  have h1 : c * (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (f N : ℝ) := hf N hN
  have h2 : (c * (N : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q ≤ (f N : ℝ) ^ q :=
    pow_le_pow_left₀ (by positivity) h1 q
  have hNpow : ((N : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q = (N : ℝ) ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N),
      div_mul_cancel₀ _ (ne_of_gt hqR), Real.rpow_natCast]
  rw [mul_pow, hNpow] at h2
  have hC : c⁻¹ ^ q ≤ (C : ℝ) := by
    have hceil : c⁻¹ ^ q ≤ (Nat.ceil (c⁻¹ ^ q) : ℝ) := Nat.le_ceil _
    dsimp only [C]; push_cast; linarith
  have hCmul : (1 : ℝ) ≤ (C : ℝ) * c ^ q := by
    have hinv : c⁻¹ ^ q * c ^ q = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hc), one_pow]
    calc
      (1 : ℝ) = c⁻¹ ^ q * c ^ q := hinv.symm
      _ ≤ (C : ℝ) * c ^ q := mul_le_mul_of_nonneg_right hC (by positivity)
  have hreal : ((N ^ p : ℕ) : ℝ) ≤ ((C * (f N) ^ q : ℕ) : ℝ) := by
    push_cast
    calc
      (N : ℝ) ^ p = 1 * (N : ℝ) ^ p := (one_mul _).symm
      _ ≤ ((C : ℝ) * c ^ q) * (N : ℝ) ^ p := mul_le_mul_of_nonneg_right hCmul (by positivity)
      _ = (C : ℝ) * (c ^ q * (N : ℝ) ^ p) := by ring
      _ ≤ (C : ℝ) * (f N : ℝ) ^ q := mul_le_mul_of_nonneg_left h2 (by positivity)
  exact_mod_cast hreal

/-- **Quantitative `Basin(1) ∩ (A ℕ + B)` Power-Law Density (`α = 17 / 20 = 0.85`):**
for EVERY `A ≥ 1` and EVERY `B : ℕ`, there exist `N₀ ≥ 1` and `c > 0` such that for all `N ≥ N₀`,
`#{x ∈ [1, N] | x ≡ B [MOD A] ∧ ReachesOne x} ≥ c · N ^ (17 / 20)`. -/
theorem collatz_ap_reach_one_lower_bound_85 {A : ℕ} (hA : 1 ≤ A) (B : ℕ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ N : ℕ, N₀ ≤ N → c * (N : ℝ) ^ ((17 : ℝ) / 20) ≤ (apReachOneCount A B N : ℝ) := by
  classical
  rcases collatz_ap_uniform_affine_lift hA B with ⟨Q, D, hQ_pos, h3_dvd_Q, hD_pos, lift, hlift⟩
  set N₀ : ℕ := 2 * D
  have hN₀_pos : 1 ≤ N₀ := by omega
  set α : ℝ := (17 : ℝ) / 20
  have hα_pos : 0 < α := by positivity
  have hcKL_pos : 0 < cKL85 := by unfold cKL85; positivity
  set c : ℝ := cKL85 / ((Q : ℝ) * ((2 * D : ℕ) : ℝ) ^ α)
  have hc_pos : 0 < c := by positivity
  refine ⟨N₀, hN₀_pos, c, hc_pos, ?_⟩
  intro N hN
  set M₀ := N / D
  have hM₀_ge2 : 2 ≤ M₀ := by
    dsimp only [M₀]
    exact (Nat.le_div_iff_mul_le hD_pos).mpr (by dsimp only [N₀] at hN; omega)
  have hKL := krasikov_lagarias_nonMult3_lower_85 M₀ hM₀_ge2
  -- Partition S := {m ∈ [1, M₀] | 3 ∤ m ∧ ReachesOne m} by m % Q
  set S := (Finset.Icc 1 M₀).filter (fun m => ¬ (3 ∣ m) ∧ ReachesOne m)
  set fiber : ℕ → Finset ℕ := fun r => S.filter (fun m => m % Q = r)
  have hsum_fibers : S.card = ∑ r ∈ Finset.range Q, (fiber r).card := by
    have hpw : (Finset.range Q : Set ℕ).PairwiseDisjoint fiber := by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro m hm₁ hm₂
      simp only [fiber, Finset.mem_filter] at hm₁ hm₂
      exact hne (by omega)
    rw [← Finset.card_biUnion hpw]
    congr 1
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_range, fiber, Finset.mem_filter]
    constructor
    · intro hm; exact ⟨m % Q, Nat.mod_lt m hQ_pos, hm, rfl⟩
    · rintro ⟨_, _, hm, _⟩; exact hm
  -- Pigeonhole: ∃ r₀ < Q, S.card ≤ Q * (fiber r₀).card
  have hpig : ∃ r₀ ∈ Finset.range Q, S.card ≤ Q * (fiber r₀).card := by
    by_contra hall
    push Not at hall
    have hlt_sum : ∑ r ∈ Finset.range Q, Q * (fiber r).card < ∑ _r ∈ Finset.range Q, S.card :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hall
    rw [← Finset.mul_sum, ← hsum_fibers, Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt_sum
    exact lt_irrefl _ hlt_sum
  rcases hpig with ⟨r₀, hr₀_mem, hr₀_card⟩
  have hr₀_lt : r₀ < Q := Finset.mem_range.mp hr₀_mem
  have hS_pos : 0 < S.card := by
    have h1 : 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_refl 1, by omega⟩, by decide, ⟨0, rfl⟩⟩
    exact Finset.card_pos.mpr ⟨1, h1⟩
  have hfib_pos : 0 < (fiber r₀).card := by
    by_contra h0
    have hz : (fiber r₀).card = 0 := by omega
    rw [hz, mul_zero] at hr₀_card
    omega
  rcases Finset.card_pos.mp hfib_pos with ⟨m_wit, hm_wit⟩
  simp only [fiber, S, Finset.mem_filter] at hm_wit
  have hr₀_ndvd : ¬ (3 ∣ r₀) := by
    intro h3r
    apply hm_wit.1.2.1
    have hdiv := Nat.div_add_mod m_wit Q
    rw [← hdiv, hm_wit.2]
    exact dvd_add (dvd_mul_of_dvd_left h3_dvd_Q _) h3r
  rcases hlift r₀ hr₀_lt hr₀_ndvd with ⟨hinj_strict, hprop⟩
  set T := (Finset.Icc 1 N).filter (fun x => x ≡ B [MOD A] ∧ ReachesOne x)
  have hcard_le : (fiber r₀).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (lift r₀)
    · intro m hm
      simp only [fiber, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
      rcases hprop m hm.1.1.1 hm.2 with ⟨h1, _, hleD, hmod, hR⟩
      simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      have hDM : D * m ≤ N := by
        calc
          D * m ≤ D * M₀ := Nat.mul_le_mul_left D hm.1.1.2
          _ ≤ N := Nat.mul_div_le N D
      exact ⟨⟨h1, le_trans hleD hDM⟩, hmod, hR hm.1.2.2⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [fiber, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
      rcases lt_trichotomy m₁ m₂ with hlt | he | hgt
      · exact absurd heq (ne_of_lt (hinj_strict m₁ m₂ hm₁.1.1.1 hm₂.1.1.1 hm₁.2 hm₂.2 hlt))
      · exact he
      · exact absurd heq.symm (ne_of_lt (hinj_strict m₂ m₁ hm₂.1.1.1 hm₁.1.1.1 hm₂.2 hm₁.2 hgt))
  have hnm3_eq_S : nonMult3ReachCount 12 M₀ = S.card := by
    have hgen : ∀ k : ℕ, 1 ≤ k → nonMult3ReachCount k M₀ = S.card := by
      intro k hk
      unfold nonMult3ReachCount
      simp_rw [allReach_eq_card]
      set Scls : ℕ → Finset ℕ := fun a => allReachSet (3 ^ k) a M₀
      have hpw : (nonMult3Set k : Set ℕ).PairwiseDisjoint Scls := by
        intro a₁ _ a₂ _ hne
        dsimp only [Function.onFun, Scls, allReachSet]
        rw [Finset.disjoint_left]
        intro n hn₁ hn₂
        simp only [Finset.mem_filter] at hn₁ hn₂
        exact hne (by omega)
      have hcard_bi : (∑ a ∈ nonMult3Set k, (Scls a).card) = ((nonMult3Set k).biUnion Scls).card :=
        (Finset.card_biUnion hpw).symm
      rw [hcard_bi]
      congr 1
      ext n
      simp only [Finset.mem_biUnion, nonMult3Set, Scls, allReachSet, S, Finset.mem_filter,
        Finset.mem_range]
      have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hmod3 : (n % 3 ^ k) % 3 = n % 3 := by
        rw [hpow]; exact Nat.mod_mul_right_mod n 3 (3 ^ (k - 1))
      constructor
      · rintro ⟨a, ⟨_, ha3⟩, hI, hma, hR⟩
        refine ⟨hI, ?_, hR⟩
        intro hd
        have : n % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
        omega
      · rintro ⟨hI, hnd, hR⟩
        refine ⟨n % 3 ^ k, ⟨Nat.mod_lt n (by positivity), ?_⟩, hI, rfl, hR⟩
        rw [hmod3]
        exact fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
    exact hgen 12 (by decide)
  have hS_le_QT : nonMult3ReachCount 12 M₀ ≤ Q * apReachOneCount A B N := by
    rw [hnm3_eq_S]
    change S.card ≤ Q * T.card
    exact le_trans hr₀_card (Nat.mul_le_mul_left Q hcard_le)
  have hM₀_ge_div : (N : ℝ) / ((2 * D : ℕ) : ℝ) ≤ (M₀ : ℝ) := by
    have hnat : N ≤ (2 * D) * M₀ := by
      have hrem : N = D * M₀ + N % D := (Nat.div_add_mod N D).symm
      have hlt : N % D < D := Nat.mod_lt N hD_pos
      have h1 : D ≤ D * M₀ := Nat.le_mul_of_pos_right D (by omega)
      have h2 : (2 * D) * M₀ = D * M₀ + D * M₀ := by ring
      omega
    have hreal : (N : ℝ) ≤ ((2 * D : ℕ) : ℝ) * (M₀ : ℝ) := by exact_mod_cast hnat
    have h2D_pos : (0 : ℝ) < ((2 * D : ℕ) : ℝ) := by positivity
    exact (div_le_iff₀ h2D_pos).mpr (by linarith)
  have hpow_le : ((N : ℝ) / ((2 * D : ℕ) : ℝ)) ^ α ≤ (M₀ : ℝ) ^ α :=
    Real.rpow_le_rpow (by positivity) hM₀_ge_div (le_of_lt hα_pos)
  rw [Real.div_rpow (Nat.cast_nonneg N) (by positivity) α] at hpow_le
  have hreal_bound : cKL85 * ((N : ℝ) ^ α / ((2 * D : ℕ) : ℝ) ^ α) ≤
      (Q : ℝ) * (apReachOneCount A B N : ℝ) := by
    calc
      cKL85 * ((N : ℝ) ^ α / ((2 * D : ℕ) : ℝ) ^ α)
          ≤ cKL85 * (M₀ : ℝ) ^ α := mul_le_mul_of_nonneg_left hpow_le (le_of_lt hcKL_pos)
      _ ≤ (nonMult3ReachCount 12 M₀ : ℝ) := hKL
      _ ≤ ((Q * apReachOneCount A B N : ℕ) : ℝ) := by exact_mod_cast hS_le_QT
      _ = (Q : ℝ) * (apReachOneCount A B N : ℝ) := by push_cast; rfl
  have hQ_posR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have h2D_pow_pos : (0 : ℝ) < ((2 * D : ℕ) : ℝ) ^ α := by positivity
  have hrew : c * (N : ℝ) ^ α =
      (cKL85 * ((N : ℝ) ^ α / ((2 * D : ℕ) : ℝ) ^ α)) / (Q : ℝ) := by
    dsimp only [c]
    field_simp
  rw [hrew]
  exact (div_le_iff₀ hQ_posR).mpr (by linarith)

/-- Exact-integer `N ^ 17 ≤ C · (apReachOneCount A B N) ^ 20` power-law density in EVERY AP. -/
theorem collatz_ap_reach_one_nat_power_85 {A : ℕ} (hA : 1 ≤ A) (B : ℕ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C : ℕ, 0 < C ∧
      ∀ N : ℕ, N₀ ≤ N → N ^ 17 ≤ C * (apReachOneCount A B N) ^ 20 := by
  rcases collatz_ap_reach_one_lower_bound_85 hA B with ⟨N₀, hN₀, hreal⟩
  rcases nat_power_lower_from_real (p := 17) (q := 20) (by decide) hreal with ⟨C, hC, hbound⟩
  exact ⟨N₀, hN₀, C, hC, hbound⟩

/-- **Index-Count `N^{17/20}` Density in EVERY AP `A * n + B`:**
for every `A ≥ 1` and `B : ℕ`, the count of indices `n ∈ [1, N]` with `ReachesOne (A * n + B)`
grows at least as `c · N ^ (17 / 20)`. -/
theorem collatz_ap_index_reach_one_lower_bound_85 {A : ℕ} (hA : 1 ≤ A) (B : ℕ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ N : ℕ, N₀ ≤ N → c * (N : ℝ) ^ ((17 : ℝ) / 20) ≤ (apIndexReachOneCount A B N : ℝ) := by
  classical
  rcases collatz_ap_reach_one_lower_bound_85 hA B with ⟨M₀, hM₀, c₁, hc₁, hbound⟩
  -- For N ≥ max M₀ (B + A), compare apReachOneCount A B (A * N + B) with apIndexReachOneCount A B N:
  -- every x ∈ [1, A * N + B] with x ≡ B [MOD A] is either ≤ B + A - 1 (at most B + A values) or
  -- equals A * n + B for a unique n ∈ [1, N]!
  set α : ℝ := (17 : ℝ) / 20
  have hα_pos : 0 < α := by positivity
  -- Choose N₁ large enough that (c₁ / 2) * (A * N + B)^α ≥ B + A
  set c₂ : ℝ := c₁ * (A : ℝ) ^ α / 2
  have hc₂_pos : 0 < c₂ := by positivity
  set Kthr : ℕ := Nat.ceil (((B + A : ℕ) : ℝ) / c₂) + 1
  set N₀ : ℕ := max (max M₀ 1) (Kthr ^ 2)
  have hN₀_pos : 1 ≤ N₀ := le_trans (le_max_right M₀ 1) (le_max_left _ _)
  refine ⟨N₀, hN₀_pos, c₂, hc₂_pos, ?_⟩
  intro N hN
  have hN_ge_M0 : M₀ ≤ A * N + B := by
    have : M₀ ≤ N := le_trans (le_max_left M₀ 1) (le_trans (le_max_left _ _) hN)
    have : 1 * N ≤ A * N := Nat.mul_le_mul_right N hA
    omega
  have hval := hbound (A * N + B) hN_ge_M0
  -- Split apReachOneCount A B (A*N + B) into x ≤ B and x > B
  set Sval := (Finset.Icc 1 (A * N + B)).filter (fun x => x ≡ B [MOD A] ∧ ReachesOne x)
  set Ssmall := Sval.filter (fun x => x ≤ B)
  set Sbig := Sval.filter (fun x => B < x)
  have hsplit : Sval.card = Ssmall.card + Sbig.card := by
    have hdisj : Disjoint Ssmall Sbig := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Ssmall, Sbig, Finset.mem_filter] at h1 h2; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext x
    simp only [Finset.mem_union, Ssmall, Sbig, Finset.mem_filter]
    constructor
    · intro hx; by_cases h : x ≤ B; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hsmall_le : Ssmall.card ≤ B := by
    have hsub : Ssmall ⊆ Finset.Icc 1 B := by
      intro x hx
      simp only [Ssmall, Sval, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      exact ⟨hx.1.1.1, hx.2⟩
    exact le_trans (Finset.card_le_card hsub) (by simp)
  set Sidx := (Finset.Icc 1 N).filter (fun n => ReachesOne (A * n + B))
  have hbig_le : Sbig.card ≤ Sidx.card := by
    apply Finset.card_le_card_of_injOn (fun x => (x - B) / A)
    · intro x hx
      simp only [Sbig, Sval, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx
      have hdvd : A ∣ x - B := (Nat.modEq_iff_dvd' (le_of_lt hx.2)).mp hx.1.2.1.symm
      have heq : A * ((x - B) / A) + B = x := by
        rw [Nat.mul_div_cancel' hdvd, Nat.sub_add_cancel (le_of_lt hx.2)]
      have hn_pos : 1 ≤ (x - B) / A := by
        by_contra h0
        have hz : (x - B) / A = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
        rw [hz, mul_zero, zero_add] at heq; omega
      have hn_le : (x - B) / A ≤ N := by
        have : A * ((x - B) / A) ≤ A * N := by omega
        exact Nat.le_of_mul_le_mul_left this hA
      simp only [Sidx, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hn_pos, hn_le⟩, by rw [heq]; exact hx.1.2.2⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Sbig, Sval, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx₁ hx₂
      dsimp only at heq
      have hd1 : A ∣ x₁ - B := (Nat.modEq_iff_dvd' (le_of_lt hx₁.2)).mp hx₁.1.2.1.symm
      have hd2 : A ∣ x₂ - B := (Nat.modEq_iff_dvd' (le_of_lt hx₂.2)).mp hx₂.1.2.1.symm
      have h1 : A * ((x₁ - B) / A) + B = x₁ := by
        rw [Nat.mul_div_cancel' hd1, Nat.sub_add_cancel (le_of_lt hx₁.2)]
      have h2 : A * ((x₂ - B) / A) + B = x₂ := by
        rw [Nat.mul_div_cancel' hd2, Nat.sub_add_cancel (le_of_lt hx₂.2)]
      rw [← h1, ← h2, heq]
  have hcount_le : (apReachOneCount A B (A * N + B) : ℝ) ≤ (B : ℝ) + (apIndexReachOneCount A B N : ℝ) := by
    have hnat : Sval.card ≤ B + Sidx.card := by omega
    exact_mod_cast hnat
  have hAN_ge : ((A : ℝ) * (N : ℝ)) ^ α ≤ ((A * N + B : ℕ) : ℝ) ^ α := by
    apply Real.rpow_le_rpow (by positivity) _ (le_of_lt hα_pos)
    push_cast; linarith
  rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg N)] at hAN_ge
  have h2c2 : 2 * c₂ * (N : ℝ) ^ α ≤ (B : ℝ) + (apIndexReachOneCount A B N : ℝ) := by
    have h1 : 2 * c₂ * (N : ℝ) ^ α = c₁ * ((A : ℝ) ^ α * (N : ℝ) ^ α) := by
      dsimp only [c₂]; ring
    rw [h1]
    exact le_trans (mul_le_mul_of_nonneg_left hAN_ge (le_of_lt hc₁)) (le_trans hval hcount_le)
  -- Show B ≤ c₂ * N^α (since N ≥ Kthr^2 ⇒ N^(17/20) ≥ N^(1/2) ≥ Kthr ≥ (B + A)/c₂ ≥ B/c₂)
  have hB_le : (B : ℝ) ≤ c₂ * (N : ℝ) ^ α := by
    have hN_ge_K2 : (Kthr : ℝ) ^ 2 ≤ (N : ℝ) := by
      have : Kthr ^ 2 ≤ N := le_trans (le_max_right _ _) hN
      exact_mod_cast this
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ N := le_trans hN₀_pos hN
      exact_mod_cast this
    have hhalf_le_α : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp only [α]; norm_num)
    have hK_le_half : (Kthr : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : ((Kthr : ℝ) ^ 2) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) hN_ge_K2 (by norm_num)
      have h2 : ((Kthr : ℝ) ^ 2) ^ ((1 : ℝ) / 2) = (Kthr : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg Kthr)]
        norm_num
      rwa [h2] at h1
    have hB_div : ((B + A : ℕ) : ℝ) / c₂ ≤ (Kthr : ℝ) := by
      have hceil := Nat.le_ceil (((B + A : ℕ) : ℝ) / c₂)
      dsimp only [Kthr]
      push_cast at hceil ⊢
      linarith
    have hBA : (B : ℝ) ≤ ((B + A : ℕ) : ℝ) := by push_cast; linarith
    have h1 : (B : ℝ) / c₂ ≤ (N : ℝ) ^ α :=
      le_trans (div_le_div_of_nonneg_right hBA (le_of_lt hc₂_pos))
        (le_trans hB_div (le_trans hK_le_half hhalf_le_α))
    exact (div_le_iff₀ hc₂_pos).mp h1 |> fun h => by linarith
  linarith

/-- **Packaged `Basin(1) ∩ (A ℕ + B)` Beyond-`0.84` Theorem:**
strictly surpasses `0.84 = 21 / 25` to `17 / 20 = 0.85` inside EVERY arithmetic progression
`A ℕ + B`, by value, by exact integer powers, and by progression index. -/
theorem collatz_ap_basin_one_beyond_84 {A : ℕ} (hA : 1 ≤ A) (B : ℕ) :
    ((21 : ℝ) / 25 < (17 : ℝ) / 20) ∧
    (∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ N : ℕ, N₀ ≤ N → c * (N : ℝ) ^ ((17 : ℝ) / 20) ≤ (apReachOneCount A B N : ℝ)) ∧
    (∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C : ℕ, 0 < C ∧
      ∀ N : ℕ, N₀ ≤ N → N ^ 17 ≤ C * (apReachOneCount A B N) ^ 20) ∧
    (∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ N : ℕ, N₀ ≤ N → c * (N : ℝ) ^ ((17 : ℝ) / 20) ≤ (apIndexReachOneCount A B N : ℝ)) :=
  ⟨by norm_num, collatz_ap_reach_one_lower_bound_85 hA B,
   collatz_ap_reach_one_nat_power_85 hA B, collatz_ap_index_reach_one_lower_bound_85 hA B⟩

end Pillar2APDensity85

/-! ## Section 6: Pillar 3 — Inverse Collatz Semigroup & Farkas (2005) Exact Solvable Twins -/

section Pillar3InverseSemigroup

/-- **Inverse Collatz Set (`InvCollatzSet`):** smallest subset of `ℕ` containing `1` and closed
under the two backward Collatz operations `n ↦ 2 * n` and `(3 * n + 1) ↦ n` (`n` odd). -/
inductive InvCollatzSet : ℕ → Prop where
  | one : InvCollatzSet 1
  | double {n : ℕ} : InvCollatzSet n → InvCollatzSet (2 * n)
  | invOdd {n : ℕ} : n % 2 = 1 → InvCollatzSet (3 * n + 1) → InvCollatzSet n

theorem invCollatzSet_pos {n : ℕ} (h : InvCollatzSet n) : 1 ≤ n := by
  induction h with
  | one => exact le_refl 1
  | double _ ih => omega
  | invOdd hodd _ _ => omega

/-- Exact equivalence between inductive membership in `InvCollatzSet` and `ReachesOne` on frozen `Collatz.iter`. -/
theorem invCollatzSet_iff_reachesOne (n : ℕ) : InvCollatzSet n ↔ ReachesOne n := by
  constructor
  · intro h
    induction h with
    | one => exact ⟨0, rfl⟩
    | @double m _ ih =>
      rcases ih with ⟨t, ht⟩
      refine ⟨t + 1, ?_⟩
      have h2mod : (2 * m) % 2 = 0 := by omega
      have h2div : 2 * m / 2 = m := by omega
      simp only [Collatz.iter, Collatz.step, h2mod, ↓reduceIte, h2div]
      exact ht
    | invOdd hodd _ ih =>
      rcases ih with ⟨t, ht⟩
      refine ⟨t + 1, ?_⟩
      simp only [Collatz.iter, Collatz.step, hodd, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      exact ht
  · rintro ⟨t, ht⟩
    induction t generalizing n with
    | zero =>
      simp only [Collatz.iter] at ht
      subst ht
      exact InvCollatzSet.one
    | succ t ih =>
      simp only [Collatz.iter] at ht
      have hst := ih (Collatz.step n) ht
      by_cases hev : n % 2 = 0
      · have hstep : Collatz.step n = n / 2 := by simp [Collatz.step, hev]
        rw [hstep] at hst
        have h2 : 2 * (n / 2) = n := by omega
        rw [← h2]
        exact InvCollatzSet.double hst
      · have hodd : n % 2 = 1 := by omega
        have hstep : Collatz.step n = 3 * n + 1 := by simp [Collatz.step, hodd]
        rw [hstep] at hst
        exact InvCollatzSet.invOdd hodd hst

/-- `Collatz.Conjecture` holds iff `InvCollatzSet` contains every positive integer. -/
theorem collatz_iff_invCollatzSet_univ :
    Collatz.Conjecture ↔ ∀ n : ℕ, 1 ≤ n → InvCollatzSet n := by
  constructor
  · intro h n hn
    exact (invCollatzSet_iff_reachesOne n).mpr (h n hn)
  · intro h n hn
    exact (invCollatzSet_iff_reachesOne n).mp (h n hn)

/-- Monks AP Sufficiency in `InvCollatzSet` language: containing ANY single arithmetic progression
forces `InvCollatzSet = ℕ⁺` (equivalent to `Collatz.Conjecture`). -/
theorem monks_ap_subset_invCollatzSet_iff {A : ℕ} (hA : 1 ≤ A) (B : ℕ) :
    (∀ x : ℕ, 1 ≤ x → x ≡ B [MOD A] → InvCollatzSet x) ↔ Collatz.Conjecture := by
  constructor
  · intro hap
    exact monks_every_ap_sufficient_mod hA B
      (fun x hx1 hxm => (invCollatzSet_iff_reachesOne x).mp (hap x hx1 hxm))
  · intro hc x hx1 _
    exact (invCollatzSet_iff_reachesOne x).mpr (hc x hx1)

/-- **Farkas (2005) Solvable Twin I (`Farkas2m1Set`):**
exact `InvCollatzSet` generators PLUS a single extra backward rule `(2 * n - 1) ↦ n` (`n ≥ 1`). -/
inductive Farkas2m1Set : ℕ → Prop where
  | one : Farkas2m1Set 1
  | double {n : ℕ} : Farkas2m1Set n → Farkas2m1Set (2 * n)
  | invOdd {n : ℕ} : n % 2 = 1 → Farkas2m1Set (3 * n + 1) → Farkas2m1Set n
  | invTwoSubOne {n : ℕ} : 1 ≤ n → Farkas2m1Set (2 * n - 1) → Farkas2m1Set n

theorem invCollatzSet_subset_farkas2m1Set {n : ℕ} (h : InvCollatzSet n) : Farkas2m1Set n := by
  induction h with
  | one => exact Farkas2m1Set.one
  | double _ ih => exact Farkas2m1Set.double ih
  | invOdd hodd _ ih => exact Farkas2m1Set.invOdd hodd ih

/-- **Farkas (2005) Exact Collapse Theorem I:** adding ONLY `(2n - 1) ↦ n` immediately generates
ALL positive integers in 4 elementary strong-induction cases (resolving `n ≡ 3 [MOD 4]` via
`8 * (3k + 2) = 3 * (2n - 1) + 1`). -/
theorem farkas2m1Set_eq_pos : ∀ n : ℕ, 1 ≤ n → Farkas2m1Set n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1; exact Farkas2m1Set.one
    · by_cases hev : n % 2 = 0
      · have hk : Farkas2m1Set (n / 2) := ih (n / 2) (by omega) (by omega)
        rw [show n = 2 * (n / 2) by omega]
        exact Farkas2m1Set.double hk
      · by_cases hm4 : n % 4 = 1
        · set k := n / 4
          have h3k1 : Farkas2m1Set (3 * k + 1) := ih (3 * k + 1) (by omega) (by omega)
          have h4 : Farkas2m1Set (2 * (2 * (3 * k + 1))) :=
            Farkas2m1Set.double (Farkas2m1Set.double h3k1)
          rw [show 2 * (2 * (3 * k + 1)) = 3 * n + 1 by omega] at h4
          exact Farkas2m1Set.invOdd (by omega) h4
        · -- n ≡ 3 (mod 4): 2n - 1 = 8k + 5, 3(2n - 1) + 1 = 8(3k + 2)
          set k := n / 4
          have h3k2 : Farkas2m1Set (3 * k + 2) := ih (3 * k + 2) (by omega) (by omega)
          have h8 : Farkas2m1Set (2 * (2 * (2 * (3 * k + 2)))) :=
            Farkas2m1Set.double (Farkas2m1Set.double (Farkas2m1Set.double h3k2))
          rw [show 2 * (2 * (2 * (3 * k + 2))) = 3 * (2 * n - 1) + 1 by omega] at h8
          have h2n1 : Farkas2m1Set (2 * n - 1) := Farkas2m1Set.invOdd (by omega) h8
          exact Farkas2m1Set.invTwoSubOne hn h2n1

/-- **Farkas Solvable Twin II (`Farkas3m1Set`):**
exact `InvCollatzSet` generators PLUS a single extra backward rule `(3 * n - 1) ↦ n` (`n` odd). -/
inductive Farkas3m1Set : ℕ → Prop where
  | one : Farkas3m1Set 1
  | double {n : ℕ} : Farkas3m1Set n → Farkas3m1Set (2 * n)
  | invOdd {n : ℕ} : n % 2 = 1 → Farkas3m1Set (3 * n + 1) → Farkas3m1Set n
  | invThreeSubOne {n : ℕ} : n % 2 = 1 → Farkas3m1Set (3 * n - 1) → Farkas3m1Set n

theorem invCollatzSet_subset_farkas3m1Set {n : ℕ} (h : InvCollatzSet n) : Farkas3m1Set n := by
  induction h with
  | one => exact Farkas3m1Set.one
  | double _ ih => exact Farkas3m1Set.double ih
  | invOdd hodd _ ih => exact Farkas3m1Set.invOdd hodd ih

/-- **Farkas Exact Collapse Theorem II:** combining `3n + 1` and `3n - 1` (each open or
multi-cycle on its own!) immediately collapses to ALL of `ℕ⁺` via `4 * (3k + 2) = 3 * (4k + 3) - 1`. -/
theorem farkas3m1Set_eq_pos : ∀ n : ℕ, 1 ≤ n → Farkas3m1Set n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1; exact Farkas3m1Set.one
    · by_cases hev : n % 2 = 0
      · have hk : Farkas3m1Set (n / 2) := ih (n / 2) (by omega) (by omega)
        rw [show n = 2 * (n / 2) by omega]
        exact Farkas3m1Set.double hk
      · by_cases hm4 : n % 4 = 1
        · set k := n / 4
          have h3k1 : Farkas3m1Set (3 * k + 1) := ih (3 * k + 1) (by omega) (by omega)
          have h4 : Farkas3m1Set (2 * (2 * (3 * k + 1))) :=
            Farkas3m1Set.double (Farkas3m1Set.double h3k1)
          rw [show 2 * (2 * (3 * k + 1)) = 3 * n + 1 by omega] at h4
          exact Farkas3m1Set.invOdd (by omega) h4
        · set k := n / 4
          have h3k2 : Farkas3m1Set (3 * k + 2) := ih (3 * k + 2) (by omega) (by omega)
          have h4 : Farkas3m1Set (2 * (2 * (3 * k + 2))) :=
            Farkas3m1Set.double (Farkas3m1Set.double h3k2)
          rw [show 2 * (2 * (3 * k + 2)) = 3 * n - 1 by omega] at h4
          exact Farkas3m1Set.invThreeSubOne (by omega) h4

/-- Multiplicative submonoid closure of a generator family `G : ℚ → Prop` inside `ℚ`. -/
inductive MultClosure (G : ℚ → Prop) : ℚ → Prop where
  | one : MultClosure G 1
  | gen {q : ℚ} : G q → MultClosure G q
  | mul {a b : ℚ} : MultClosure G a → MultClosure G b → MultClosure G (a * b)

/-- Applegate–Lagarias / Farkas multiplicative Collatz generators: `{2} ∪ {n / (3n + 1) | n odd}`. -/
def CollatzMultGen (q : ℚ) : Prop :=
  q = 2 ∨ ∃ n : ℕ, n % 2 = 1 ∧ q = (n : ℚ) / ((3 * n + 1 : ℕ) : ℚ)

/-- Farkas multiplicative generators I: `CollatzMultGen ∪ {n / (2n - 1) | n ≥ 1}`. -/
def Farkas2m1MultGen (q : ℚ) : Prop :=
  CollatzMultGen q ∨ ∃ n : ℕ, 1 ≤ n ∧ q = (n : ℚ) / ((2 * n - 1 : ℕ) : ℚ)

/-- Farkas multiplicative generators II: `CollatzMultGen ∪ {n / (3n - 1) | n odd}`. -/
def Farkas3m1MultGen (q : ℚ) : Prop :=
  CollatzMultGen q ∨ ∃ n : ℕ, n % 2 = 1 ∧ q = (n : ℚ) / ((3 * n - 1 : ℕ) : ℚ)

theorem invCollatzSet_mem_collatzMultSemigroup {n : ℕ} (h : InvCollatzSet n) :
    MultClosure CollatzMultGen (n : ℚ) := by
  induction h with
  | one => simpa using MultClosure.one (G := CollatzMultGen)
  | double _ ih =>
    have h2 : MultClosure CollatzMultGen (2 : ℚ) := MultClosure.gen (Or.inl rfl)
    simpa [Nat.cast_mul] using MultClosure.mul h2 ih
  | @invOdd m hodd _ ih =>
    have hgen : MultClosure CollatzMultGen ((m : ℚ) / ((3 * m + 1 : ℕ) : ℚ)) :=
      MultClosure.gen (Or.inr ⟨m, hodd, rfl⟩)
    have hne : (((3 * m + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
    have hmul := MultClosure.mul hgen ih
    rwa [div_mul_cancel₀ _ hne] at hmul

theorem farkas2m1_multSemigroup_contains_all_pos :
    ∀ n : ℕ, 1 ≤ n → MultClosure Farkas2m1MultGen (n : ℚ) := by
  intro n hn
  have hf := farkas2m1Set_eq_pos n hn
  clear hn
  induction hf with
  | one => simpa using MultClosure.one (G := Farkas2m1MultGen)
  | double _ ih =>
    have h2 : MultClosure Farkas2m1MultGen (2 : ℚ) := MultClosure.gen (Or.inl (Or.inl rfl))
    simpa [Nat.cast_mul] using MultClosure.mul h2 ih
  | @invOdd m hodd _ ih =>
    have hgen : MultClosure Farkas2m1MultGen ((m : ℚ) / ((3 * m + 1 : ℕ) : ℚ)) :=
      MultClosure.gen (Or.inl (Or.inr ⟨m, hodd, rfl⟩))
    have hne : (((3 * m + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
    have hmul := MultClosure.mul hgen ih
    rwa [div_mul_cancel₀ _ hne] at hmul
  | @invTwoSubOne m hm' _ ih =>
    have hgen : MultClosure Farkas2m1MultGen ((m : ℚ) / ((2 * m - 1 : ℕ) : ℚ)) :=
      MultClosure.gen (Or.inr ⟨m, hm', rfl⟩)
    have hne : (((2 * m - 1 : ℕ) : ℚ)) ≠ 0 := by exact_mod_cast (show 2 * m - 1 ≠ 0 by omega)
    have hmul := MultClosure.mul hgen ih
    rwa [div_mul_cancel₀ _ hne] at hmul

theorem farkas3m1_multSemigroup_contains_all_pos :
    ∀ n : ℕ, 1 ≤ n → MultClosure Farkas3m1MultGen (n : ℚ) := by
  intro n hn
  have hf := farkas3m1Set_eq_pos n hn
  clear hn
  induction hf with
  | one => simpa using MultClosure.one (G := Farkas3m1MultGen)
  | double _ ih =>
    have h2 : MultClosure Farkas3m1MultGen (2 : ℚ) := MultClosure.gen (Or.inl (Or.inl rfl))
    simpa [Nat.cast_mul] using MultClosure.mul h2 ih
  | @invOdd m hodd _ ih =>
    have hgen : MultClosure Farkas3m1MultGen ((m : ℚ) / ((3 * m + 1 : ℕ) : ℚ)) :=
      MultClosure.gen (Or.inl (Or.inr ⟨m, hodd, rfl⟩))
    have hne : (((3 * m + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
    have hmul := MultClosure.mul hgen ih
    rwa [div_mul_cancel₀ _ hne] at hmul
  | @invThreeSubOne m hodd _ ih =>
    have hgen : MultClosure Farkas3m1MultGen ((m : ℚ) / ((3 * m - 1 : ℕ) : ℚ)) :=
      MultClosure.gen (Or.inr ⟨m, hodd, rfl⟩)
    have hne : (((3 * m - 1 : ℕ) : ℚ)) ≠ 0 := by exact_mod_cast (show 3 * m - 1 ≠ 0 by omega)
    have hmul := MultClosure.mul hgen ih
    rwa [div_mul_cancel₀ _ hne] at hmul

end Pillar3InverseSemigroup

/-! ## Section 7: Pillar 4 — Productive Tension / Red-Team Control (`3n - 1` & `5n + 1` Universal AP Basin-Mixing Barrier) -/

section Pillar4BasinMixingBarrier

/-- Reachability predicate for `3n - 1`: `n` reaches `target` under `iterMinus`. -/
def ReachesMinus (target n : ℕ) : Prop :=
  ∃ t : ℕ, iterMinus t n = target

/-- Reachability predicate for `5n + 1`: `n` reaches `target` under `iterFive`. -/
def ReachesFive (target n : ℕ) : Prop :=
  ∃ t : ℕ, iterFive t n = target

-- Generic finite-cycle invariance and basin disjointness helper
private theorem iterGen_mem_of_step_closed {p : ℕ} (plus : Bool) (C : Finset ℕ)
    (hclosed : ∀ x ∈ C, stepGen p plus x ∈ C) :
    ∀ k x, x ∈ C → iterGen p plus k x ∈ C := by
  intro k
  induction k with
  | zero => intro x hx; exact hx
  | succ k ih => intro x hx; exact ih _ (hclosed x hx)

private theorem iterGen_periodic_return {p : ℕ} (plus : Bool) {c P : ℕ} (hP : 1 ≤ P)
    (hper : iterGen p plus P c = c) (k : ℕ) :
    ∃ r : ℕ, iterGen p plus r (iterGen p plus k c) = c := by
  have hmul : ∀ q : ℕ, iterGen p plus (P * q) c = c := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [show P * (q + 1) = P * q + P by ring, iterGen_add, ih, hper]
  refine ⟨P * (k + 1) - k, ?_⟩
  rw [← iterGen_add, Nat.add_sub_cancel' (by nlinarith)]
  exact hmul (k + 1)

private theorem iterGen_disjoint_basins {p : ℕ} (plus : Bool) (C₁ C₂ : Finset ℕ)
    (hdisj : Disjoint C₁ C₂)
    (hclosed₁ : ∀ x ∈ C₁, stepGen p plus x ∈ C₁)
    (hclosed₂ : ∀ x ∈ C₂, stepGen p plus x ∈ C₂)
    {c₁ c₂ n : ℕ} (hc₁ : c₁ ∈ C₁) (hc₂ : c₂ ∈ C₂)
    (h₁ : ∃ t₁, iterGen p plus t₁ n = c₁) (h₂ : ∃ t₂, iterGen p plus t₂ n = c₂) : False := by
  rcases h₁ with ⟨t₁, ht₁⟩
  rcases h₂ with ⟨t₂, ht₂⟩
  by_cases hle : t₁ ≤ t₂
  · have hmem1 : iterGen p plus t₂ n ∈ C₁ := by
      rw [show t₂ = t₁ + (t₂ - t₁) by omega, iterGen_add, ht₁]
      exact iterGen_mem_of_step_closed plus C₁ hclosed₁ (t₂ - t₁) c₁ hc₁
    rw [ht₂] at hmem1
    exact Finset.disjoint_left.mp hdisj hmem1 hc₂
  · have hmem2 : iterGen p plus t₁ n ∈ C₂ := by
      rw [show t₁ = t₂ + (t₁ - t₂) by omega, iterGen_add, ht₂]
      exact iterGen_mem_of_step_closed plus C₂ hclosed₂ (t₁ - t₂) c₂ hc₂
    rw [ht₁] at hmem2
    exact Finset.disjoint_left.mp hdisj hc₁ hmem2

-- Concrete cycle finsets for 3n - 1
private def cycleMinus1 : Finset ℕ := {1, 2}
private def cycleMinus5 : Finset ℕ := {5, 14, 7, 20, 10}
private def cycleMinus17 : Finset ℕ :=
  {17, 50, 25, 74, 37, 110, 55, 164, 82, 41, 122, 61, 182, 91, 272, 136, 68, 34}

private theorem cycleMinus1_closed : ∀ x ∈ cycleMinus1, stepGen 3 false x ∈ cycleMinus1 := by decide
private theorem cycleMinus5_closed : ∀ x ∈ cycleMinus5, stepGen 3 false x ∈ cycleMinus5 := by decide
private theorem cycleMinus17_closed : ∀ x ∈ cycleMinus17, stepGen 3 false x ∈ cycleMinus17 := by decide

-- Concrete cycle finsets for 5n + 1
private def cycleFive1 : Finset ℕ := {1, 6, 3, 16, 8, 4, 2}
private def cycleFive13 : Finset ℕ := {13, 66, 33, 166, 83, 416, 208, 104, 52, 26}
private def cycleFive17 : Finset ℕ := {17, 86, 43, 216, 108, 54, 27, 136, 68, 34}

private theorem cycleFive1_closed : ∀ x ∈ cycleFive1, stepGen 5 true x ∈ cycleFive1 := by decide
private theorem cycleFive13_closed : ∀ x ∈ cycleFive13, stepGen 5 true x ∈ cycleFive13 := by decide
private theorem cycleFive17_closed : ∀ x ∈ cycleFive17, stepGen 5 true x ∈ cycleFive17 := by decide

/-- **Disjointness of the Three `3n - 1` Basins (`1`, `5`, `17`):**
no integer can reach two distinct cycles among `{1, 2}`, `{5, ..., 10}`, and `{17, ..., 34}`. -/
theorem three_n_minus_one_cycles_disjoint (n : ℕ) :
    (ReachesMinus 1 n → ¬ ReachesMinus 5 n ∧ ¬ ReachesMinus 17 n) ∧
    (ReachesMinus 5 n → ¬ ReachesMinus 1 n ∧ ¬ ReachesMinus 17 n) ∧
    (ReachesMinus 17 n → ¬ ReachesMinus 1 n ∧ ¬ ReachesMinus 5 n) := by
  have hd15 : Disjoint cycleMinus1 cycleMinus5 := by decide
  have hd117 : Disjoint cycleMinus1 cycleMinus17 := by decide
  have hd517 : Disjoint cycleMinus5 cycleMinus17 := by decide
  refine ⟨fun h1 => ⟨fun h5 => ?_, fun h17 => ?_⟩,
          fun h5 => ⟨fun h1 => ?_, fun h17 => ?_⟩,
          fun h17 => ⟨fun h1 => ?_, fun h5 => ?_⟩⟩
  · exact iterGen_disjoint_basins false cycleMinus1 cycleMinus5 hd15
      cycleMinus1_closed cycleMinus5_closed (by decide) (by decide) h1 h5
  · exact iterGen_disjoint_basins false cycleMinus1 cycleMinus17 hd117
      cycleMinus1_closed cycleMinus17_closed (by decide) (by decide) h1 h17
  · exact iterGen_disjoint_basins false cycleMinus1 cycleMinus5 hd15
      cycleMinus1_closed cycleMinus5_closed (by decide) (by decide) h1 h5
  · exact iterGen_disjoint_basins false cycleMinus5 cycleMinus17 hd517
      cycleMinus5_closed cycleMinus17_closed (by decide) (by decide) h5 h17
  · exact iterGen_disjoint_basins false cycleMinus1 cycleMinus17 hd117
      cycleMinus1_closed cycleMinus17_closed (by decide) (by decide) h1 h17
  · exact iterGen_disjoint_basins false cycleMinus5 cycleMinus17 hd517
      cycleMinus5_closed cycleMinus17_closed (by decide) (by decide) h5 h17

/-- **Disjointness of the Three `5n + 1` Basins (`1`, `13`, `17`):**
no integer can reach two distinct cycles among `{1, ..., 2}`, `{13, ..., 26}`, and `{17, ..., 34}`. -/
theorem five_n_plus_one_cycles_disjoint (n : ℕ) :
    (ReachesFive 1 n → ¬ ReachesFive 13 n ∧ ¬ ReachesFive 17 n) ∧
    (ReachesFive 13 n → ¬ ReachesFive 1 n ∧ ¬ ReachesFive 17 n) ∧
    (ReachesFive 17 n → ¬ ReachesFive 1 n ∧ ¬ ReachesFive 13 n) := by
  have hd113 : Disjoint cycleFive1 cycleFive13 := by decide
  have hd117 : Disjoint cycleFive1 cycleFive17 := by decide
  have hd1317 : Disjoint cycleFive13 cycleFive17 := by decide
  refine ⟨fun h1 => ⟨fun h13 => ?_, fun h17 => ?_⟩,
          fun h13 => ⟨fun h1 => ?_, fun h17 => ?_⟩,
          fun h17 => ⟨fun h1 => ?_, fun h13 => ?_⟩⟩
  · exact iterGen_disjoint_basins true cycleFive1 cycleFive13 hd113
      cycleFive1_closed cycleFive13_closed (by decide) (by decide) h1 h13
  · exact iterGen_disjoint_basins true cycleFive1 cycleFive17 hd117
      cycleFive1_closed cycleFive17_closed (by decide) (by decide) h1 h17
  · exact iterGen_disjoint_basins true cycleFive1 cycleFive13 hd113
      cycleFive1_closed cycleFive13_closed (by decide) (by decide) h1 h13
  · exact iterGen_disjoint_basins true cycleFive13 cycleFive17 hd1317
      cycleFive13_closed cycleFive17_closed (by decide) (by decide) h13 h17
  · exact iterGen_disjoint_basins true cycleFive1 cycleFive17 hd117
      cycleFive1_closed cycleFive17_closed (by decide) (by decide) h1 h17
  · exact iterGen_disjoint_basins true cycleFive13 cycleFive17 hd1317
      cycleFive13_closed cycleFive17_closed (by decide) (by decide) h13 h17

/-- **Universal 3-Basin AP Mixing for `3n - 1`:**
for EVERY `A ≥ 1`, `B : ℕ`, and `N : ℕ`, the progression `A ℕ + B` contains integers `≥ N`
exclusively in `BasinMinus(1)`, exclusively in `BasinMinus(5)`, AND exclusively in `BasinMinus(17)`. -/
theorem three_n_minus_one_ap_hits_all_three_basins {A : ℕ} (hA : 1 ≤ A) (B N : ℕ) :
    (∃ x ≥ N, 1 ≤ x ∧ x ≡ B [MOD A] ∧
      ReachesMinus 1 x ∧ ¬ ReachesMinus 5 x ∧ ¬ ReachesMinus 17 x) ∧
    (∃ x ≥ N, 1 ≤ x ∧ x ≡ B [MOD A] ∧
      ReachesMinus 5 x ∧ ¬ ReachesMinus 1 x ∧ ¬ ReachesMinus 17 x) ∧
    (∃ x ≥ N, 1 ≤ x ∧ x ≡ B [MOD A] ∧
      ReachesMinus 17 x ∧ ¬ ReachesMinus 1 x ∧ ¬ ReachesMinus 5 x) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases iterGen_ap_infinitely_many_ancestors isPrimRoot2Prime_three false
        (by decide : 1 ≤ 1) (by decide : ¬ (3 ∣ 1)) hA B N with ⟨x, hxN, hx1, hxmod, ht⟩
    have hdisj := (three_n_minus_one_cycles_disjoint x).1 ht
    exact ⟨x, hxN, hx1, hxmod, ht, hdisj.1, hdisj.2⟩
  · rcases iterGen_ap_infinitely_many_ancestors isPrimRoot2Prime_three false
        (by decide : 1 ≤ 5) (by decide : ¬ (3 ∣ 5)) hA B N with ⟨x, hxN, hx1, hxmod, ht⟩
    have hdisj := (three_n_minus_one_cycles_disjoint x).2.1 ht
    exact ⟨x, hxN, hx1, hxmod, ht, hdisj.1, hdisj.2⟩
  · rcases iterGen_ap_infinitely_many_ancestors isPrimRoot2Prime_three false
        (by decide : 1 ≤ 17) (by decide : ¬ (3 ∣ 17)) hA B N with ⟨x, hxN, hx1, hxmod, ht⟩
    have hdisj := (three_n_minus_one_cycles_disjoint x).2.2 ht
    exact ⟨x, hxN, hx1, hxmod, ht, hdisj.1, hdisj.2⟩

/-- NO arithmetic progression is contained in `BasinMinus(1)` under `3n - 1`. -/
theorem three_n_minus_one_no_ap_in_basin_one {A : ℕ} (hA : 1 ≤ A) (B : ℕ) :
    ¬ (∀ n : ℕ, 1 ≤ A * n + B → ReachesMinus 1 (A * n + B)) := by
  intro hall
  rcases (three_n_minus_one_ap_hits_all_three_basins hA B B).2.1 with
    ⟨x, hxB, hx1, hxmod, _, hnot1, _⟩
  have hdvd : A ∣ x - B := (Nat.modEq_iff_dvd' hxB).mp hxmod.symm
  rcases hdvd with ⟨n, hn⟩
  have hx_eq : x = A * n + B := by omega
  rw [hx_eq] at hx1 hnot1
  exact hnot1 (hall n hx1)

/-- **Monks AP Sufficiency Still Holds for `3n - 1` (for the 3-Cycle Union `{1, 5, 17}`):**
if every positive integer in `A * n + B` enters `{1, 5, 17}` under `3n - 1`, then EVERY positive
integer enters `{1, 5, 17}` under `3n - 1`. -/
theorem three_n_minus_one_ap_sufficient_for_three_basins {A : ℕ} (hA : 1 ≤ A) (B : ℕ)
    (hap : ∀ n : ℕ, 1 ≤ A * n + B →
      ReachesMinus 1 (A * n + B) ∨ ReachesMinus 5 (A * n + B) ∨ ReachesMinus 17 (A * n + B)) :
    ∀ m : ℕ, 1 ≤ m → ReachesMinus 1 m ∨ ReachesMinus 5 m ∨ ReachesMinus 17 m := by
  set T : ℕ → Prop := fun z => z = 1 ∨ z = 5 ∨ z = 17
  have hret : ∀ z, T z → ∀ k, ∃ r, T (iterGen 3 false r (iterGen 3 false k z)) := by
    intro z hz k
    rcases hz with rfl | rfl | rfl
    · rcases iterGen_periodic_return (p := 3) false (c := 1) (P := 2) (by decide) (by decide) k with
        ⟨r, hr⟩
      exact ⟨r, Or.inl hr⟩
    · rcases iterGen_periodic_return (p := 3) false (c := 5) (P := 5) (by decide) (by decide) k with
        ⟨r, hr⟩
      exact ⟨r, Or.inr (Or.inl hr)⟩
    · rcases iterGen_periodic_return (p := 3) false (c := 17) (P := 18) (by decide) (by decide) k with
        ⟨r, hr⟩
      exact ⟨r, Or.inr (Or.inr hr)⟩
  have hap' : ∀ x, B ≤ x → 1 ≤ x → x ≡ B [MOD A] → ∃ t, T (iterGen 3 false t x) := by
    intro x hxB hx1 hxmod
    have hdvd : A ∣ x - B := (Nat.modEq_iff_dvd' hxB).mp hxmod.symm
    rcases hdvd with ⟨n, hn⟩
    have hx_eq : x = A * n + B := by omega
    rw [hx_eq] at hx1 ⊢
    rcases hap n hx1 with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t, Or.inl ht⟩
    · exact ⟨t, Or.inr (Or.inl ht)⟩
    · exact ⟨t, Or.inr (Or.inr ht)⟩
  intro m hm
  rcases iterGen_cofinite_ap_sufficient isPrimRoot2Prime_three false T hret hA B B hap' m hm with
    ⟨t, h1 | h5 | h17⟩
  · exact Or.inl ⟨t, h1⟩
  · exact Or.inr (Or.inl ⟨t, h5⟩)
  · exact Or.inr (Or.inr ⟨t, h17⟩)

/-- **Universal 3-Basin AP Mixing for `5n + 1`:**
for EVERY `A ≥ 1`, `B : ℕ`, and `N : ℕ`, the progression `A ℕ + B` contains integers `≥ N`
exclusively in `BasinFive(1)`, exclusively in `BasinFive(13)`, AND exclusively in `BasinFive(17)`. -/
theorem five_n_plus_one_ap_hits_all_three_basins {A : ℕ} (hA : 1 ≤ A) (B N : ℕ) :
    (∃ x ≥ N, 1 ≤ x ∧ x ≡ B [MOD A] ∧
      ReachesFive 1 x ∧ ¬ ReachesFive 13 x ∧ ¬ ReachesFive 17 x) ∧
    (∃ x ≥ N, 1 ≤ x ∧ x ≡ B [MOD A] ∧
      ReachesFive 13 x ∧ ¬ ReachesFive 1 x ∧ ¬ ReachesFive 17 x) ∧
    (∃ x ≥ N, 1 ≤ x ∧ x ≡ B [MOD A] ∧
      ReachesFive 17 x ∧ ¬ ReachesFive 1 x ∧ ¬ ReachesFive 13 x) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases iterGen_ap_infinitely_many_ancestors isPrimRoot2Prime_five true
        (by decide : 1 ≤ 1) (by decide : ¬ (5 ∣ 1)) hA B N with ⟨x, hxN, hx1, hxmod, ht⟩
    have hdisj := (five_n_plus_one_cycles_disjoint x).1 ht
    exact ⟨x, hxN, hx1, hxmod, ht, hdisj.1, hdisj.2⟩
  · rcases iterGen_ap_infinitely_many_ancestors isPrimRoot2Prime_five true
        (by decide : 1 ≤ 13) (by decide : ¬ (5 ∣ 13)) hA B N with ⟨x, hxN, hx1, hxmod, ht⟩
    have hdisj := (five_n_plus_one_cycles_disjoint x).2.1 ht
    exact ⟨x, hxN, hx1, hxmod, ht, hdisj.1, hdisj.2⟩
  · rcases iterGen_ap_infinitely_many_ancestors isPrimRoot2Prime_five true
        (by decide : 1 ≤ 17) (by decide : ¬ (5 ∣ 17)) hA B N with ⟨x, hxN, hx1, hxmod, ht⟩
    have hdisj := (five_n_plus_one_cycles_disjoint x).2.2 ht
    exact ⟨x, hxN, hx1, hxmod, ht, hdisj.1, hdisj.2⟩

/-- NO arithmetic progression is contained in `BasinFive(1)` under `5n + 1`. -/
theorem five_n_plus_one_no_ap_in_basin_one {A : ℕ} (hA : 1 ≤ A) (B : ℕ) :
    ¬ (∀ n : ℕ, 1 ≤ A * n + B → ReachesFive 1 (A * n + B)) := by
  intro hall
  rcases (five_n_plus_one_ap_hits_all_three_basins hA B B).2.1 with
    ⟨x, hxB, hx1, hxmod, _, hnot1, _⟩
  have hdvd : A ∣ x - B := (Nat.modEq_iff_dvd' hxB).mp hxmod.symm
  rcases hdvd with ⟨n, hn⟩
  have hx_eq : x = A * n + B := by omega
  rw [hx_eq] at hx1 hnot1
  exact hnot1 (hall n hx1)

/-- **Monks AP Sufficiency Still Holds for `5n + 1` (for the 3-Cycle Union `{1, 13, 17}`):**
despite `5n + 1` having multiple disjoint cycles and empirically divergent trajectories. -/
theorem five_n_plus_one_ap_sufficient_for_three_basins {A : ℕ} (hA : 1 ≤ A) (B : ℕ)
    (hap : ∀ n : ℕ, 1 ≤ A * n + B →
      ReachesFive 1 (A * n + B) ∨ ReachesFive 13 (A * n + B) ∨ ReachesFive 17 (A * n + B)) :
    ∀ m : ℕ, 1 ≤ m → ReachesFive 1 m ∨ ReachesFive 13 m ∨ ReachesFive 17 m := by
  set T : ℕ → Prop := fun z => z = 1 ∨ z = 13 ∨ z = 17
  have hret : ∀ z, T z → ∀ k, ∃ r, T (iterGen 5 true r (iterGen 5 true k z)) := by
    intro z hz k
    rcases hz with rfl | rfl | rfl
    · rcases iterGen_periodic_return (p := 5) true (c := 1) (P := 7) (by decide) (by decide) k with
        ⟨r, hr⟩
      exact ⟨r, Or.inl hr⟩
    · rcases iterGen_periodic_return (p := 5) true (c := 13) (P := 10) (by decide) (by decide) k with
        ⟨r, hr⟩
      exact ⟨r, Or.inr (Or.inl hr)⟩
    · rcases iterGen_periodic_return (p := 5) true (c := 17) (P := 10) (by decide) (by decide) k with
        ⟨r, hr⟩
      exact ⟨r, Or.inr (Or.inr hr)⟩
  have hap' : ∀ x, B ≤ x → 1 ≤ x → x ≡ B [MOD A] → ∃ t, T (iterGen 5 true t x) := by
    intro x hxB hx1 hxmod
    have hdvd : A ∣ x - B := (Nat.modEq_iff_dvd' hxB).mp hxmod.symm
    rcases hdvd with ⟨n, hn⟩
    have hx_eq : x = A * n + B := by omega
    rw [hx_eq] at hx1 ⊢
    rcases hap n hx1 with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t, Or.inl ht⟩
    · exact ⟨t, Or.inr (Or.inl ht)⟩
    · exact ⟨t, Or.inr (Or.inr ht)⟩
  intro m hm
  rcases iterGen_cofinite_ap_sufficient isPrimRoot2Prime_five true T hret hA B B hap' m hm with
    ⟨t, h1 | h13 | h17⟩
  · exact Or.inl ⟨t, h1⟩
  · exact Or.inr (Or.inl ⟨t, h13⟩)
  · exact Or.inr (Or.inr ⟨t, h17⟩)

/-- **AP Sufficiency & Multi-Basin Mixing Barrier (Red-Team Control Package):**
unifies the positive Monks AP sufficiency for `3n + 1` with the negative control results for
`3n - 1` and `5n + 1`, demonstrating that backward-tree AP transitivity and Monks sufficiency hold
identically in multi-cycle systems where every AP mixes all basins infinitely often and NO AP is
contained in the basin of `1`. -/
theorem ap_sufficiency_basin_mixing_barrier :
    (∀ A ≥ 1, ∀ B, (∀ n, 1 ≤ A * n + B → ∃ t, Collatz.iter t (A * n + B) = 1) →
      Collatz.Conjecture) ∧
    (∀ A ≥ 1, ∀ B,
      (∀ n, 1 ≤ A * n + B →
        ReachesMinus 1 (A * n + B) ∨ ReachesMinus 5 (A * n + B) ∨ ReachesMinus 17 (A * n + B)) →
      ∀ m ≥ 1, ReachesMinus 1 m ∨ ReachesMinus 5 m ∨ ReachesMinus 17 m) ∧
    (∀ A ≥ 1, ∀ B N,
      (∃ x ≥ N, 1 ≤ x ∧ x ≡ B [MOD A] ∧
        ReachesMinus 1 x ∧ ¬ ReachesMinus 5 x ∧ ¬ ReachesMinus 17 x) ∧
      (∃ x ≥ N, 1 ≤ x ∧ x ≡ B [MOD A] ∧
        ReachesMinus 5 x ∧ ¬ ReachesMinus 1 x ∧ ¬ ReachesMinus 17 x) ∧
      (∃ x ≥ N, 1 ≤ x ∧ x ≡ B [MOD A] ∧
        ReachesMinus 17 x ∧ ¬ ReachesMinus 1 x ∧ ¬ ReachesMinus 5 x)) ∧
    (∀ A ≥ 1, ∀ B, ¬ (∀ n, 1 ≤ A * n + B → ReachesMinus 1 (A * n + B))) ∧
    (∀ A ≥ 1, ∀ B,
      (∀ n, 1 ≤ A * n + B →
        ReachesFive 1 (A * n + B) ∨ ReachesFive 13 (A * n + B) ∨ ReachesFive 17 (A * n + B)) →
      ∀ m ≥ 1, ReachesFive 1 m ∨ ReachesFive 13 m ∨ ReachesFive 17 m) ∧
    (∀ A ≥ 1, ∀ B N,
      (∃ x ≥ N, 1 ≤ x ∧ x ≡ B [MOD A] ∧
        ReachesFive 1 x ∧ ¬ ReachesFive 13 x ∧ ¬ ReachesFive 17 x) ∧
      (∃ x ≥ N, 1 ≤ x ∧ x ≡ B [MOD A] ∧
        ReachesFive 13 x ∧ ¬ ReachesFive 1 x ∧ ¬ ReachesFive 17 x) ∧
      (∃ x ≥ N, 1 ≤ x ∧ x ≡ B [MOD A] ∧
        ReachesFive 17 x ∧ ¬ ReachesFive 1 x ∧ ¬ ReachesFive 13 x)) ∧
    (∀ A ≥ 1, ∀ B, ¬ (∀ n, 1 ≤ A * n + B → ReachesFive 1 (A * n + B))) :=
  ⟨fun _ hA B hap => monks_every_ap_sufficient hA B hap,
   fun _ hA B hap => three_n_minus_one_ap_sufficient_for_three_basins hA B hap,
   fun _ hA B N => three_n_minus_one_ap_hits_all_three_basins hA B N,
   fun _ hA B => three_n_minus_one_no_ap_in_basin_one hA B,
   fun _ hA B hap => five_n_plus_one_ap_sufficient_for_three_basins hA B hap,
   fun _ hA B N => five_n_plus_one_ap_hits_all_three_basins hA B N,
   fun _ hA B => five_n_plus_one_no_ap_in_basin_one hA B⟩

end Pillar4BasinMixingBarrier

/-! ## Section 8: Axiom Audit of Every Public Theorem -/

#print axioms stepGen_three_true_eq
#print axioms iterGen_three_true_eq
#print axioms iterGen_add
#print axioms iterGen_one
#print axioms stepGen_pos
#print axioms iterGen_pos
#print axioms iterGen_two_pow_mul
#print axioms iterGen_exact_backward_eq
#print axioms iterGen_forward_two_pow_elim
#print axioms iterGen_strip_prime
#print axioms isPrimRoot2Prime_three
#print axioms isPrimRoot2Prime_five
#print axioms two_pow_phi_pow_exact
#print axioms two_pow_surj_mod_pow
#print axioms two_pow_eq_one_mod_pow_dvd
#print axioms two_pow_lift_mod_pow
#print axioms iterGen_uniform_odd_mod_lift
#print axioms iterGen_ap_infinitely_many_ancestors
#print axioms iterGen_ap_infinitely_many_coalesce
#print axioms iterGen_coalesce_reaches_target
#print axioms iterGen_cofinite_ap_sufficient
#print axioms collatz_ap_infinitely_many_ancestors
#print axioms collatz_ap_infinitely_many_coalesce
#print axioms collatz_coalesce_reachesOne_iff
#print axioms monks_cofinite_ap_sufficient
#print axioms monks_every_ap_sufficient_mod
#print axioms monks_every_ap_sufficient
#print axioms collatz_ap_uniform_affine_lift
#print axioms collatz_ap_reach_one_lower_bound_85
#print axioms collatz_ap_reach_one_nat_power_85
#print axioms collatz_ap_index_reach_one_lower_bound_85
#print axioms collatz_ap_basin_one_beyond_84
#print axioms invCollatzSet_pos
#print axioms invCollatzSet_iff_reachesOne
#print axioms collatz_iff_invCollatzSet_univ
#print axioms monks_ap_subset_invCollatzSet_iff
#print axioms invCollatzSet_subset_farkas2m1Set
#print axioms farkas2m1Set_eq_pos
#print axioms invCollatzSet_subset_farkas3m1Set
#print axioms farkas3m1Set_eq_pos
#print axioms invCollatzSet_mem_collatzMultSemigroup
#print axioms farkas2m1_multSemigroup_contains_all_pos
#print axioms farkas3m1_multSemigroup_contains_all_pos
#print axioms three_n_minus_one_cycles_disjoint
#print axioms five_n_plus_one_cycles_disjoint
#print axioms three_n_minus_one_ap_hits_all_three_basins
#print axioms three_n_minus_one_no_ap_in_basin_one
#print axioms three_n_minus_one_ap_sufficient_for_three_basins
#print axioms five_n_plus_one_ap_hits_all_three_basins
#print axioms five_n_plus_one_no_ap_in_basin_one
#print axioms five_n_plus_one_ap_sufficient_for_three_basins
#print axioms ap_sufficiency_basin_mixing_barrier

end Collatz.Wave22.MonksAPSufficiencyAndInverseSemigroup
