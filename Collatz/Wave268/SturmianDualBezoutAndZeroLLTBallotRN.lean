import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Int.GCD

/-!
# Wave 268 — Sturmian Dual Bézout Integrality, Zero-LLT Ballot Radon–Nikodym & Geometric K-Tail,
# and Sharp Finite SOL Identities

This standalone module (`Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN`) formalizes
12 top-level public theorems across three pillars, 100% unconditionally (zero `sorry`, zero
`admit`, zero `native_decide`, zero custom axioms, zero floating-point grid bins, standard Lean
axioms `propext`, `Classical.choice`, `Quot.sound` only):

1. **Pillar 1 — Zero-Baker Sturmian Dual Bézout Integrality (Exact Dual of Steiner 1977):**
   - `theorem_sturmian_prefix_rotation_and_monomial_gap`
   - `theorem_sturmian_exact_max_span_and_dual_bezout`
   - `theorem_sturmian_universal_gcd_one_and_no_nontrivial_cycle`
   - `theorem_universal_shift_difference_and_5x_r1_counterexamples`

2. **Pillar 2 — 100% Elementary Zero-LLT Finite-`Finset` Ballot Radon–Nikodym & Geometric K-Tail:**
   - `theorem_binomial_mode_point_bound`
   - `theorem_finset_optional_stopping_and_triangle_bootstrap`
   - `theorem_bernoulli_3way_split_EKL_upper`
   - `theorem_skip_free_cycle_lemma_EKL_lower`
   - `theorem_explicit_ballot_RN_and_geom_K_tail`

3. **Pillar 3 — Sharp Finite SOL Identities:**
   - `theorem_sol_half_exact_antipeak_identity`
   - `theorem_sol_3pow_shift_and_loewner_Yplus_clipping`
   - `theorem_sol_nonneg_fourier_domination_and_fkg_counterexample`
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

namespace Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN

open scoped BigOperators
open Classical
open MeasureTheory Filter Topology

/-! ============================================================================================
## PILLAR 1 — ZERO-BAKER STURMIAN DUAL BÉZOUT INTEGRALITY (EXACT DUAL OF STEINER 1977)
============================================================================================ -/

section Pillar1SturmianBezout

/-- Lower Christoffel / Sturmian prefix sum `A_j^(0) = ⌊j * S / K⌋`. -/
def sturmPrefix (K S j : ℕ) : ℕ := (j * S) / K

/-- Lower Christoffel / Sturmian valuation word `a_j^(0) = A_{j+1}^(0) - A_j^(0)`. -/
def sturmWord (K S : ℕ) (j : Fin K) : ℕ :=
  sturmPrefix K S (j.val + 1) - sturmPrefix K S j.val

/-- Prefix sum `A_i(w) = ∑_{j < i} w_j` for a word `w : Fin K → ℕ`. -/
def prefSum {K : ℕ} (w : Fin K → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < i), w j

/-- Carry polynomial `Q_q(w) = ∑_{j < K} q^(K - 1 - j) * 2^(A_j(w))`. -/
def Q_carry (q K : ℕ) (w : Fin K → ℕ) : ℕ :=
  ∑ j : Fin K, q ^ (K - 1 - j.val) * 2 ^ (prefSum w j.val)

/-- Cyclic left rotation `(rotWord r w)_j = w_{(j + r) mod K}`. -/
def rotWord {K : ℕ} (r : ℕ) (w : Fin K → ℕ) : Fin K → ℕ :=
  fun j => w ⟨(j.val + r) % K, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩

/-- Length-`r` prefix subword of `w : Fin K → ℕ`. -/
def prefixWord {K : ℕ} (r : ℕ) (hr : r ≤ K) (w : Fin K → ℕ) : Fin r → ℕ :=
  fun j => w ⟨j.val, lt_of_lt_of_le j.isLt hr⟩

/-- Length-`(K - r)` suffix subword of `w : Fin K → ℕ`. -/
def suffixWord {K : ℕ} (r : ℕ) (w : Fin K → ℕ) : Fin (K - r) → ℕ :=
  fun j => w ⟨r + j.val, by omega⟩

private lemma prefSum_zero {K : ℕ} (w : Fin K → ℕ) : prefSum w 0 = 0 := by
  unfold prefSum
  have h : (Finset.univ.filter (fun j : Fin K => j.val < 0)) = ∅ := by ext j; simp
  rw [h, Finset.sum_empty]

private lemma prefSum_succ {K : ℕ} (w : Fin K → ℕ) (i : ℕ) (hi : i < K) :
    prefSum w (i + 1) = prefSum w i + w ⟨i, hi⟩ := by
  unfold prefSum
  have hsplit : Finset.univ.filter (fun j : Fin K => j.val < i + 1) =
      insert ⟨i, hi⟩ (Finset.univ.filter (fun j : Fin K => j.val < i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨i, hi⟩ : Fin K) ∉ Finset.univ.filter (fun j : Fin K => j.val < i) := by
    simp
  rw [hsplit, Finset.sum_insert hnotmem, add_comm]

private lemma prefSum_mono {K : ℕ} (w : Fin K → ℕ) {i j : ℕ} (hij : i ≤ j) :
    prefSum w i ≤ prefSum w j := by
  unfold prefSum
  apply Finset.sum_le_sum_of_subset
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  omega

private lemma prefSum_prefixWord {K : ℕ} (r : ℕ) (hr : r ≤ K) (w : Fin K → ℕ)
    (i : ℕ) (hi : i ≤ r) :
    prefSum (prefixWord r hr w) i = prefSum w i := by
  induction i with
  | zero => simp [prefSum_zero]
  | succ m ih =>
    rw [prefSum_succ _ m (by omega), prefSum_succ _ m (by omega), ih (by omega)]
    rfl

private lemma prefSum_suffixWord {K : ℕ} (r : ℕ) (hr : r ≤ K) (w : Fin K → ℕ)
    (i : ℕ) (hi : i ≤ K - r) :
    prefSum w r + prefSum (suffixWord r w) i = prefSum w (r + i) := by
  induction i with
  | zero => simp [prefSum_zero]
  | succ m ih =>
    rw [prefSum_succ _ m (by omega), ← add_assoc, ih (by omega),
        show r + (m + 1) = (r + m) + 1 by omega, prefSum_succ _ (r + m) (by omega)]
    rfl

private lemma prefSum_rotWord_le {K : ℕ} (r : ℕ) (hr : r ≤ K) (w : Fin K → ℕ)
    (i : ℕ) (hi : i ≤ K - r) :
    prefSum w r + prefSum (rotWord r w) i = prefSum w (r + i) := by
  induction i with
  | zero => simp [prefSum_zero]
  | succ m ih =>
    rw [prefSum_succ _ m (by omega), ← add_assoc, ih (by omega),
        show r + (m + 1) = (r + m) + 1 by omega, prefSum_succ _ (r + m) (by omega)]
    unfold rotWord
    congr 1
    apply congrArg w
    ext
    simp only [Nat.mod_eq_of_lt (by omega : m + r < K)]
    omega

private lemma prefSum_rotWord_gt {K : ℕ} (r : ℕ) (hr : r ≤ K) (w : Fin K → ℕ)
    (i : ℕ) (hi1 : K - r ≤ i) (hi2 : i ≤ K) :
    prefSum w r + prefSum (rotWord r w) i = prefSum w K + prefSum w (i - (K - r)) := by
  obtain ⟨l, rfl⟩ : ∃ l, i = K - r + l := ⟨i - (K - r), by omega⟩
  rw [Nat.add_sub_cancel_left]
  induction l with
  | zero =>
    rw [add_zero, prefSum_zero, add_zero]
    have h := prefSum_rotWord_le r hr w (K - r) le_rfl
    rwa [show r + (K - r) = K by omega] at h
  | succ m ih =>
    rw [show K - r + (m + 1) = (K - r + m) + 1 by omega,
        prefSum_succ _ (K - r + m) (by omega), ← add_assoc, ih (by omega) (by omega),
        prefSum_succ _ m (by omega), add_assoc]
    unfold rotWord
    congr 2
    apply congrArg w
    ext
    have hmod : (K - r + m + r) % K = m := by
      have h1 : K - r + m + r = m + K := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact hmod

private lemma prefSum_sturmWord (K S : ℕ) (_hK : 1 ≤ K) (i : ℕ) (hi : i ≤ K) :
    prefSum (sturmWord K S) i = sturmPrefix K S i := by
  induction i with
  | zero => simp [prefSum_zero, sturmPrefix]
  | succ m ih =>
    rw [prefSum_succ _ m (by omega), ih (by omega)]
    unfold sturmWord sturmPrefix
    dsimp only
    have hle : (m * S) / K ≤ ((m + 1) * S) / K :=
      Nat.div_le_div_right (Nat.mul_le_mul_right S (Nat.le_succ m))
    omega

private lemma Q_carry_split {K : ℕ} (q r : ℕ) (hr : r ≤ K) (w : Fin K → ℕ) :
    Q_carry q K w =
      q ^ (K - r) * Q_carry q r (prefixWord r hr w) +
      2 ^ (prefSum w r) * Q_carry q (K - r) (suffixWord r w) := by
  unfold Q_carry
  have hpart : (Finset.univ : Finset (Fin K)) =
      Finset.univ.filter (fun j : Fin K => j.val < r) ∪
      Finset.univ.filter (fun j : Fin K => r ≤ j.val) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
    exact ⟨fun _ => lt_or_ge j.val r, fun _ => trivial⟩
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin K => j.val < r))
      (Finset.univ.filter (fun j : Fin K => r ≤ j.val)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin r))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
      (fun b _ => ⟨⟨b.val, lt_of_lt_of_le b.isLt hr⟩, by simp [b.isLt], rfl⟩)
      (fun j hj => ?_)
    have hjr : j.val < r := (Finset.mem_filter.mp hj).2
    dsimp only
    rw [prefSum_prefixWord r hr w j.val (le_of_lt hjr), ← mul_assoc, ← pow_add]
    congr 2; omega
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j hj => (⟨j.val - r, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (K - r)))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb hab => by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hv : a.val - r = b.val - r := congrArg Fin.val hab
        exact Fin.ext (by omega))
      (fun b _ => ⟨⟨r + b.val, by omega⟩, by simp, Fin.ext (by simp)⟩)
      (fun j hj => ?_)
    have hjr : r ≤ j.val := (Finset.mem_filter.mp hj).2
    have hps := prefSum_suffixWord r hr w (j.val - r) (by omega)
    rw [show r + (j.val - r) = j.val by omega] at hps
    rw [← hps, pow_add]
    have hexp : K - 1 - j.val = K - r - 1 - (j.val - r) := by omega
    rw [hexp]; ring

private lemma Q_carry_rotWord_split {K : ℕ} (q r : ℕ) (hr : r ≤ K) (w : Fin K → ℕ) :
    2 ^ (prefSum w r) * Q_carry q K (rotWord r w) =
      2 ^ (prefSum w r) * q ^ r * Q_carry q (K - r) (suffixWord r w) +
      2 ^ (prefSum w K) * Q_carry q r (prefixWord r hr w) := by
  unfold Q_carry
  have hpart : (Finset.univ : Finset (Fin K)) =
      Finset.univ.filter (fun j : Fin K => j.val < K - r) ∪
      Finset.univ.filter (fun j : Fin K => K - r ≤ j.val) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
    exact ⟨fun _ => lt_or_ge j.val (K - r), fun _ => trivial⟩
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin K => j.val < K - r))
      (Finset.univ.filter (fun j : Fin K => K - r ≤ j.val)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  rw [hpart, Finset.sum_union hdisj, mul_add]
  congr 1
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin (K - r)))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
      (fun b _ => ⟨⟨b.val, by omega⟩, by simp [b.isLt], rfl⟩)
      (fun j hj => ?_)
    have hjk : j.val < K - r := (Finset.mem_filter.mp hj).2
    have h1 := prefSum_rotWord_le r hr w j.val (le_of_lt hjk)
    have h2 := prefSum_suffixWord r hr w j.val (le_of_lt hjk)
    have hpow : 2 ^ prefSum w r * 2 ^ prefSum (rotWord r w) j.val =
        2 ^ prefSum w r * 2 ^ prefSum (suffixWord r w) j.val := by
      rw [← pow_add, ← pow_add, h1, h2]
    have hexp : K - 1 - j.val = r + (K - r - 1 - j.val) := by omega
    calc
      2 ^ prefSum w r * (q ^ (K - 1 - j.val) * 2 ^ prefSum (rotWord r w) j.val)
          = q ^ (K - 1 - j.val) * (2 ^ prefSum w r * 2 ^ prefSum (rotWord r w) j.val) := by ring
      _ = q ^ (r + (K - r - 1 - j.val)) * (2 ^ prefSum w r * 2 ^ prefSum (suffixWord r w) j.val) := by
          rw [hexp, hpow]
      _ = 2 ^ prefSum w r * q ^ r * (q ^ (K - r - 1 - j.val) * 2 ^ prefSum (suffixWord r w) j.val) := by
          rw [pow_add]; ring
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_bij
      (fun j hj => (⟨j.val - (K - r), by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin r))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb hab => by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hv : a.val - (K - r) = b.val - (K - r) := congrArg Fin.val hab
        exact Fin.ext (by omega))
      (fun b _ => ⟨⟨K - r + b.val, by have := b.isLt; omega⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
        Fin.ext (by simp)⟩)
      (fun j hj => ?_)
    have hjk : K - r ≤ j.val := (Finset.mem_filter.mp hj).2
    have h1 := prefSum_rotWord_gt r hr w j.val hjk (le_of_lt j.isLt)
    have h2 := prefSum_prefixWord r hr w (j.val - (K - r)) (by omega)
    have hpow : 2 ^ prefSum w r * 2 ^ prefSum (rotWord r w) j.val =
        2 ^ prefSum w K * 2 ^ prefSum (prefixWord r hr w) (j.val - (K - r)) := by
      rw [← pow_add, ← pow_add, h1, h2]
    have hexp : K - 1 - j.val = r - 1 - (j.val - (K - r)) := by omega
    calc
      2 ^ prefSum w r * (q ^ (K - 1 - j.val) * 2 ^ prefSum (rotWord r w) j.val)
          = q ^ (K - 1 - j.val) * (2 ^ prefSum w r * 2 ^ prefSum (rotWord r w) j.val) := by ring
      _ = q ^ (r - 1 - (j.val - (K - r))) *
            (2 ^ prefSum w K * 2 ^ prefSum (prefixWord r hr w) (j.val - (K - r))) := by
          rw [hexp, hpow]
      _ = 2 ^ prefSum w K *
            (q ^ (r - 1 - (j.val - (K - r))) * 2 ^ prefSum (prefixWord r hr w) (j.val - (K - r))) := by
          ring

/-- Universal cyclic rotation identity in `ℤ` for EVERY word `w : Fin K → ℕ` and EVERY `r ≤ K`. -/
private lemma universal_rotation_identity_int {K : ℕ} (q r : ℕ) (hr : r ≤ K) (w : Fin K → ℕ) :
    (2 : ℤ) ^ (prefSum w r) * (Q_carry q K (rotWord r w) : ℤ) -
      (q : ℤ) ^ r * (Q_carry q K w : ℤ) =
    ((2 : ℤ) ^ (prefSum w K) - (q : ℤ) ^ K) * (Q_carry q r (prefixWord r hr w) : ℤ) := by
  have h1 := Q_carry_split q r hr w
  have h2 := Q_carry_rotWord_split q r hr w
  have hnat :
      2 ^ prefSum w r * Q_carry q K (rotWord r w) + q ^ K * Q_carry q r (prefixWord r hr w) =
      q ^ r * Q_carry q K w + 2 ^ prefSum w K * Q_carry q r (prefixWord r hr w) := by
    rw [h2, h1, mul_add]
    have hpow : q ^ r * q ^ (K - r) = q ^ K := by rw [← pow_add, Nat.add_sub_of_le hr]
    calc
      2 ^ prefSum w r * q ^ r * Q_carry q (K - r) (suffixWord r w) +
          2 ^ prefSum w K * Q_carry q r (prefixWord r hr w) +
          q ^ K * Q_carry q r (prefixWord r hr w)
        = q ^ K * Q_carry q r (prefixWord r hr w) +
          q ^ r * (2 ^ prefSum w r * Q_carry q (K - r) (suffixWord r w)) +
          2 ^ prefSum w K * Q_carry q r (prefixWord r hr w) := by ring
      _ = q ^ r * (q ^ (K - r) * Q_carry q r (prefixWord r hr w)) +
          q ^ r * (2 ^ prefSum w r * Q_carry q (K - r) (suffixWord r w)) +
          2 ^ prefSum w K * Q_carry q r (prefixWord r hr w) := by
            rw [← mul_assoc (q ^ r) (q ^ (K - r)), hpow]
  have hint :
      ((2 ^ prefSum w r * Q_carry q K (rotWord r w) +
          q ^ K * Q_carry q r (prefixWord r hr w) : ℕ) : ℤ) =
      ((q ^ r * Q_carry q K w +
          2 ^ prefSum w K * Q_carry q r (prefixWord r hr w) : ℕ) : ℤ) := by
    exact_mod_cast hnat
  push_cast at hint
  linarith

/-- **Theorem 1 (Wave 267D — Sturmian Exact Rotated Prefix Sums & Single-Monomial Gap Law).**
For `K ≥ 2`, `S ≥ K + 1`, `Nat.Coprime K S`, and `K_u` with `(K_u * S) % K = 1`:
(a) `prefSum (rotWord ((t * K_u) % K) (sturmWord K S)) i = (i * S + t) / K` for all `t < K, i ≤ K`;
(b) for every `t < K - 1`, there is a unique `i_t ∈ {1, ..., K - 1}` with `(i_t * S + t + 1) % K = 0`
    such that `Q_carry q K (rotWord (((t + 1) * K_u) % K) w₀) =
    Q_carry q K (rotWord ((t * K_u) % K) w₀) + q^(K - 1 - i_t) * 2^((i_t * S + t) / K)`. -/
theorem theorem_sturmian_prefix_rotation_and_monomial_gap
    (K S K_u q : ℕ) (hK : 2 ≤ K) (_hS : K + 1 ≤ S) (hcop : Nat.Coprime K S)
    (hKu_inv : (K_u * S) % K = 1) :
    let w₀ := sturmWord K S
    (∀ t < K, ∀ i ≤ K,
      prefSum (rotWord ((t * K_u) % K) w₀) i = (i * S + t) / K) ∧
    (∀ t < K - 1, ∃! i_t : ℕ, 1 ≤ i_t ∧ i_t < K ∧ (i_t * S + t + 1) % K = 0 ∧
      Q_carry q K (rotWord (((t + 1) * K_u) % K) w₀) =
        Q_carry q K (rotWord ((t * K_u) % K) w₀) +
          q ^ (K - 1 - i_t) * 2 ^ ((i_t * S + t) / K)) := by
  intro w₀
  have hKpos : 0 < K := by omega
  have hpartA : ∀ t < K, ∀ i ≤ K,
      prefSum (rotWord ((t * K_u) % K) w₀) i = (i * S + t) / K := by
    intro t ht i hi
    set j_t := (t * K_u) % K
    have hj_lt : j_t < K := Nat.mod_lt _ hKpos
    have hj_mod : (j_t * S) % K = t := by
      calc (j_t * S) % K = ((t * K_u) % K * S) % K := rfl
        _ = (t * K_u * S) % K := by rw [Nat.mod_mul_mod]
        _ = (t * (K_u * S)) % K := by rw [mul_assoc]
        _ = (t * ((K_u * S) % K)) % K := by rw [Nat.mul_mod_mod]
        _ = (t * 1) % K := by rw [hKu_inv]
        _ = t := by rw [mul_one, Nat.mod_eq_of_lt ht]
    set M_t := (j_t * S) / K
    have hdiv : j_t * S = K * M_t + t := by
      have h := Nat.div_add_mod (j_t * S) K
      rw [hj_mod] at h
      exact h.symm
    have hps_jt : prefSum w₀ j_t = M_t := by
      rw [prefSum_sturmWord K S (by omega) j_t (le_of_lt hj_lt)]; rfl
    by_cases hle : i ≤ K - j_t
    · have h1 := prefSum_rotWord_le j_t (le_of_lt hj_lt) w₀ i hle
      rw [hps_jt, prefSum_sturmWord K S (by omega) (j_t + i) (by omega)] at h1
      unfold sturmPrefix at h1
      have hnum : (j_t + i) * S = i * S + t + K * M_t := by
        calc (j_t + i) * S = j_t * S + i * S := by ring
          _ = (K * M_t + t) + i * S := by rw [hdiv]
          _ = i * S + t + K * M_t := by ring
      rw [hnum, Nat.add_mul_div_left _ _ hKpos] at h1
      omega
    · have hgt : K - j_t ≤ i := by omega
      have h1 := prefSum_rotWord_gt j_t (le_of_lt hj_lt) w₀ i hgt hi
      rw [hps_jt, prefSum_sturmWord K S (by omega) K le_rfl,
          prefSum_sturmWord K S (by omega) (i - (K - j_t)) (by omega)] at h1
      unfold sturmPrefix at h1
      rw [Nat.mul_div_cancel_left S hKpos] at h1
      have hnum : (i - (K - j_t)) * S + K * S = i * S + t + K * M_t := by
        have hsub : (i - (K - j_t)) + K = i + j_t := by omega
        calc (i - (K - j_t)) * S + K * S = ((i - (K - j_t)) + K) * S := by ring
          _ = (i + j_t) * S := by rw [hsub]
          _ = i * S + j_t * S := by ring
          _ = i * S + (K * M_t + t) := by rw [hdiv]
          _ = i * S + t + K * M_t := by ring
      have hq := congrArg (· / K) hnum
      rw [Nat.add_mul_div_left _ _ hKpos, Nat.add_mul_div_left _ _ hKpos] at hq
      omega
  refine ⟨hpartA, ?_⟩
  intro t ht
  set i_t := ((K - (t + 1)) * K_u) % K
  have hi_lt : i_t < K := Nat.mod_lt _ hKpos
  have hi_mod : (i_t * S + t + 1) % K = 0 := by
    have h1 : (i_t * S) % K = K - (t + 1) := by
      calc (i_t * S) % K = (((K - (t + 1)) * K_u) % K * S) % K := rfl
        _ = ((K - (t + 1)) * (K_u * S)) % K := by rw [Nat.mod_mul_mod, mul_assoc]
        _ = ((K - (t + 1)) * ((K_u * S) % K)) % K := by rw [Nat.mul_mod_mod]
        _ = (K - (t + 1)) % K := by rw [hKu_inv, mul_one]
        _ = K - (t + 1) := Nat.mod_eq_of_lt (by omega)
    calc (i_t * S + t + 1) % K = ((i_t * S) % K + (t + 1)) % K := by
          rw [add_assoc, Nat.mod_add_mod]
      _ = (K - (t + 1) + (t + 1)) % K := by rw [h1]
      _ = K % K := by rw [Nat.sub_add_cancel (by omega)]
      _ = 0 := Nat.mod_self K
  have hi_pos : 1 ≤ i_t := by
    by_contra h0
    have hiz : i_t = 0 := by omega
    rw [hiz, zero_mul, zero_add, Nat.mod_eq_of_lt (by omega)] at hi_mod
    omega
  -- Helper: uniqueness of `i` mod `K` satisfying `(i * S + t + 1) % K = 0`.
  have huniq : ∀ i < K, (i * S + t + 1) % K = 0 → i = i_t := by
    intro i hi_k hmod
    have hdvd : K ∣ Int.natAbs ((i : ℤ) - (i_t : ℤ)) * S := by
      have h1 : ((i * S + t + 1 : ℕ) : ℤ) % (K : ℤ) = 0 := by exact_mod_cast hmod
      have h2 : ((i_t * S + t + 1 : ℕ) : ℤ) % (K : ℤ) = 0 := by exact_mod_cast hi_mod
      have hkdvd : (K : ℤ) ∣ ((i : ℤ) - (i_t : ℤ)) * (S : ℤ) := by
        have hdiff : ((i : ℤ) - (i_t : ℤ)) * (S : ℤ) =
            ((i * S + t + 1 : ℕ) : ℤ) - ((i_t * S + t + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hdiff]
        exact Int.dvd_sub (Int.dvd_of_emod_eq_zero h1) (Int.dvd_of_emod_eq_zero h2)
      have hnat_dvd : K ∣ Int.natAbs (((i : ℤ) - (i_t : ℤ)) * (S : ℤ)) :=
        Int.natCast_dvd.mp hkdvd
      simpa [Int.natAbs_mul] using hnat_dvd
    have hkdvd_diff : K ∣ Int.natAbs ((i : ℤ) - (i_t : ℤ)) := hcop.dvd_of_dvd_mul_right hdvd
    have hlt : Int.natAbs ((i : ℤ) - (i_t : ℤ)) < K := by omega
    have hzero : Int.natAbs ((i : ℤ) - (i_t : ℤ)) = 0 := Nat.eq_zero_of_dvd_of_lt hkdvd_diff hlt
    omega
  -- Prove the single-monomial Q_carry gap.
  have hgap : Q_carry q K (rotWord (((t + 1) * K_u) % K) w₀) =
      Q_carry q K (rotWord ((t * K_u) % K) w₀) +
        q ^ (K - 1 - i_t) * 2 ^ ((i_t * S + t) / K) := by
    unfold Q_carry
    have hterm : ∀ j : Fin K,
        q ^ (K - 1 - j.val) * 2 ^ prefSum (rotWord (((t + 1) * K_u) % K) w₀) j.val =
        q ^ (K - 1 - j.val) * 2 ^ prefSum (rotWord ((t * K_u) % K) w₀) j.val +
          if j = ⟨i_t, hi_lt⟩ then q ^ (K - 1 - i_t) * 2 ^ ((i_t * S + t) / K) else 0 := by
      intro j
      rw [hpartA (t + 1) (by omega) j.val (le_of_lt j.isLt),
          hpartA t (by omega) j.val (le_of_lt j.isLt)]
      by_cases hj : j = ⟨i_t, hi_lt⟩
      · subst hj
        simp only [↓reduceIte]
        have hstep : (i_t * S + (t + 1)) / K = (i_t * S + t) / K + 1 := by
          have hmod_lt := Nat.mod_lt (i_t * S + t) hKpos
          have hmod_add : ((i_t * S + t) % K + 1) % K = 0 := by
            rw [Nat.mod_add_mod]; exact hi_mod
          have hm : (i_t * S + t) % K = K - 1 := by
            by_contra hne
            have hlt : (i_t * S + t) % K + 1 < K := by omega
            rw [Nat.mod_eq_of_lt hlt] at hmod_add
            omega
          have h1 := Nat.div_add_mod (i_t * S + t) K
          have h2 : i_t * S + (t + 1) = K * ((i_t * S + t) / K + 1) := by
            rw [mul_add, mul_one]; omega
          rw [h2, Nat.mul_div_cancel_left _ hKpos]
        rw [hstep, pow_succ]; ring
      · simp only [hj, ↓reduceIte, add_zero]
        have hne : (j.val * S + t + 1) % K ≠ 0 := by
          intro hzero
          exact hj (Fin.ext (huniq j.val j.isLt hzero))
        have hstep : (j.val * S + (t + 1)) / K = (j.val * S + t) / K := by
          have hmod_lt := Nat.mod_lt (j.val * S + t) hKpos
          have hm : (j.val * S + t) % K + 1 < K := by
            by_contra hge
            have heq : (j.val * S + t) % K + 1 = K := by omega
            have : (j.val * S + t + 1) % K = 0 := by
              calc (j.val * S + t + 1) % K = ((j.val * S + t) % K + 1) % K := by rw [Nat.mod_add_mod]
                _ = K % K := by rw [heq]
                _ = 0 := Nat.mod_self K
            exact hne this
          have h1 := Nat.div_add_mod (j.val * S + t) K
          have h2 : j.val * S + (t + 1) = K * ((j.val * S + t) / K) + ((j.val * S + t) % K + 1) := by
            omega
          rw [h2, Nat.mul_add_div hKpos, Nat.div_eq_of_lt hm, add_zero]
        rw [hstep]
    calc
      ∑ j : Fin K, q ^ (K - 1 - j.val) * 2 ^ prefSum (rotWord (((t + 1) * K_u) % K) w₀) j.val
        = ∑ j : Fin K, (q ^ (K - 1 - j.val) * 2 ^ prefSum (rotWord ((t * K_u) % K) w₀) j.val +
            if j = ⟨i_t, hi_lt⟩ then q ^ (K - 1 - i_t) * 2 ^ ((i_t * S + t) / K) else 0) :=
            Finset.sum_congr rfl (fun j _ => hterm j)
      _ = (∑ j : Fin K, q ^ (K - 1 - j.val) * 2 ^ prefSum (rotWord ((t * K_u) % K) w₀) j.val) +
            q ^ (K - 1 - i_t) * 2 ^ ((i_t * S + t) / K) := by
            rw [Finset.sum_add_distrib]
            simp
  exact ⟨i_t, ⟨hi_pos, hi_lt, hi_mod, hgap⟩, fun i ⟨_, hi1, hi2, _⟩ => huniq i hi1 hi2⟩

/-- **Theorem 2 (Wave 267D — Sturmian Exact Max Span & Dual Bézout Identities).**
For `K ≥ 2`, `S ≥ K + 1`, `Nat.Coprime K S`, `K_u * S = K * S_u + 1` (`1 ≤ K_u < K`),
`K_v = K - K_u`, `S_v = S - S_u`, and EVERY `q ≥ 2`:
(a) `Q_carry q K (rotWord K_v w₀) + q^(K - 1) = 2 * Q_carry q K w₀`;
(b) BOTH exact dual Bézout identities in `ℤ`:
    `((2:ℤ)^S - q^K) * Q(u) - ((2:ℤ)^S_u - q^K_u) * Q(w₀) = 2^(S - 1) * q^(K_u - 1)` AND
    `((2:ℤ)^S_v - q^K_v) * Q(w₀) - ((2:ℤ)^S - q^K) * Q(v') = 2^(S_v - 1) * q^(K - 1)`. -/
theorem theorem_sturmian_exact_max_span_and_dual_bezout
    (K S K_u S_u q : ℕ) (hK : 2 ≤ K) (hS : K + 1 ≤ S) (hcop : Nat.Coprime K S)
    (hKu_pos : 1 ≤ K_u) (hKu_lt : K_u < K) (hBez : K_u * S = K * S_u + 1) (_hq : 2 ≤ q) :
    let K_v := K - K_u
    let S_v := S - S_u
    let w₀ := sturmWord K S
    let u := prefixWord K_u (le_of_lt hKu_lt) w₀
    let v' := prefixWord K_v (Nat.sub_le K K_u) w₀
    (Q_carry q K (rotWord K_v w₀) + q ^ (K - 1) = 2 * Q_carry q K w₀) ∧
    (((2 : ℤ) ^ S - (q : ℤ) ^ K) * (Q_carry q K_u u : ℤ) -
        ((2 : ℤ) ^ S_u - (q : ℤ) ^ K_u) * (Q_carry q K w₀ : ℤ) =
      (2 : ℤ) ^ (S - 1) * (q : ℤ) ^ (K_u - 1)) ∧
    (((2 : ℤ) ^ S_v - (q : ℤ) ^ K_v) * (Q_carry q K w₀ : ℤ) -
        ((2 : ℤ) ^ S - (q : ℤ) ^ K) * (Q_carry q K_v v' : ℤ) =
      (2 : ℤ) ^ (S_v - 1) * (q : ℤ) ^ (K - 1)) := by
  intro K_v S_v w₀ u v'
  have hKpos : 0 < K := by omega
  have hKu_inv : (K_u * S) % K = 1 := by
    rw [hBez, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hSu_ge1 : 1 ≤ S_u := by
    have : K ≤ K * S_u := by nlinarith
    nlinarith
  have hSu_lt : S_u + 1 < S := by
    have h1 : (K_u + 1) * S ≤ K * S := Nat.mul_le_mul_right S (by omega)
    have h2 : K * S_u + 1 + S ≤ K * S := by linarith
    have h3 : K * (S_u + 1) < K * S := by linarith
    exact (Nat.mul_lt_mul_left hKpos).mp h3
  have hSv_ge2 : 2 ≤ S_v := by omega
  have hKv_pos : 1 ≤ K_v := by omega
  have hKv_bez : K_v * S + 1 = K * S_v := by
    have h1 : (K_v + K_u) * S = K * (S_v + S_u) := by
      rw [show K_v + K_u = K by omega, show S_v + S_u = S by omega]
    nlinarith
  have hthm1 := theorem_sturmian_prefix_rotation_and_monomial_gap K S K_u q hK hS hcop hKu_inv
  have hpref_rot := hthm1.1
  -- (a) Exact max span at t = K - 1, where ((K - 1) * K_u) % K = K_v.
  have hKv_rot : ((K - 1) * K_u) % K = K_v := by
    have h1 : (K - 1) * K_u = K * (K_u - 1) + K_v := by
      dsimp only [K_v]
      zify [hKu_pos, (by omega : 1 ≤ K), (by omega : K_u ≤ K)]
      ring
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hmax_span : Q_carry q K (rotWord K_v w₀) + q ^ (K - 1) = 2 * Q_carry q K w₀ := by
    unfold Q_carry
    rw [Finset.mul_sum]
    have hsplit : ∀ j : Fin K,
        q ^ (K - 1 - j.val) * 2 ^ prefSum (rotWord K_v w₀) j.val +
          (if j = ⟨0, hKpos⟩ then q ^ (K - 1) else 0) =
        2 * (q ^ (K - 1 - j.val) * 2 ^ prefSum w₀ j.val) := by
      intro j
      rw [← hKv_rot, hpref_rot (K - 1) (by omega) j.val (le_of_lt j.isLt),
          prefSum_sturmWord K S (by omega) j.val (le_of_lt j.isLt)]
      unfold sturmPrefix
      by_cases hj0 : j = ⟨0, hKpos⟩
      · subst hj0
        simp only [zero_mul, zero_add, Nat.div_eq_of_lt (by omega : K - 1 < K),
          Nat.zero_div, pow_zero, mul_one, Nat.sub_zero, ↓reduceIte]
        ring
      · simp only [hj0, ↓reduceIte, add_zero]
        have hjpos : 1 ≤ j.val := by
          have : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
          omega
        have hndvd : (j.val * S) % K ≠ 0 := by
          intro h0
          have hdvd : K ∣ j.val * S := Nat.dvd_of_mod_eq_zero h0
          have hdj : K ∣ j.val := hcop.dvd_of_dvd_mul_right hdvd
          have : j.val = 0 := Nat.eq_zero_of_dvd_of_lt hdj j.isLt
          omega
        have hinc : (j.val * S + (K - 1)) / K = (j.val * S) / K + 1 := by
          have hmod_lt := Nat.mod_lt (j.val * S) hKpos
          have hm : 1 ≤ (j.val * S) % K := by omega
          have h1 := Nat.div_add_mod (j.val * S) K
          have h2 : j.val * S + (K - 1) = K * ((j.val * S) / K + 1) + ((j.val * S) % K - 1) := by
            rw [mul_add, mul_one]; omega
          have hsub_lt : (j.val * S) % K - 1 < K := by omega
          rw [h2, Nat.mul_add_div hKpos, Nat.div_eq_of_lt hsub_lt, add_zero]
        rw [hinc, pow_succ]; ring
    calc
      (∑ j : Fin K, q ^ (K - 1 - j.val) * 2 ^ prefSum (rotWord K_v w₀) j.val) + q ^ (K - 1)
        = ∑ j : Fin K, (q ^ (K - 1 - j.val) * 2 ^ prefSum (rotWord K_v w₀) j.val +
            if j = ⟨0, hKpos⟩ then q ^ (K - 1) else 0) := by
          rw [Finset.sum_add_distrib]
          simp
      _ = ∑ j : Fin K, 2 * (q ^ (K - 1 - j.val) * 2 ^ prefSum w₀ j.val) :=
          Finset.sum_congr rfl (fun j _ => hsplit j)
  -- (b1) First dual Bézout identity via universal rotation identity at `r = K_u` and `t = 0`.
  have hbez1 :
      ((2 : ℤ) ^ S - (q : ℤ) ^ K) * (Q_carry q K_u u : ℤ) -
        ((2 : ℤ) ^ S_u - (q : ℤ) ^ K_u) * (Q_carry q K w₀ : ℤ) =
      (2 : ℤ) ^ (S - 1) * (q : ℤ) ^ (K_u - 1) := by
    have hrot := universal_rotation_identity_int q K_u (le_of_lt hKu_lt) w₀
    have hps_K : prefSum w₀ K = S := by
      rw [prefSum_sturmWord K S (by omega) K le_rfl]
      unfold sturmPrefix; exact Nat.mul_div_cancel_left S hKpos
    have hps_Ku : prefSum w₀ K_u = S_u := by
      rw [prefSum_sturmWord K S (by omega) K_u (le_of_lt hKu_lt)]
      unfold sturmPrefix
      rw [hBez, Nat.mul_add_div hKpos, Nat.div_eq_of_lt (by omega), add_zero]
    rw [hps_K, hps_Ku] at hrot
    -- Use Theorem 1(b) at `t = 0`: `i_0 = K_v` from `(i_0 * S + 1) % K = 0` and `K_v * S + 1 = K * S_v`.
    obtain ⟨i₀, ⟨_, hi0_lt, hi0_mod, hgap0⟩, _⟩ := hthm1.2 0 (by omega)
    have hi0_eq : i₀ = K_v := by
      have hkdvd : (K : ℤ) ∣ ((i₀ : ℤ) - (K_v : ℤ)) * (S : ℤ) := by
        have h1 : ((i₀ * S + 0 + 1 : ℕ) : ℤ) % (K : ℤ) = 0 := by exact_mod_cast hi0_mod
        have h2 : ((K_v * S + 1 : ℕ) : ℤ) % (K : ℤ) = 0 := by
          have : (K_v * S + 1) % K = 0 := by rw [hKv_bez, Nat.mul_mod_right]
          exact_mod_cast this
        have hdiff : ((i₀ : ℤ) - (K_v : ℤ)) * (S : ℤ) =
            ((i₀ * S + 0 + 1 : ℕ) : ℤ) - ((K_v * S + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hdiff]
        exact Int.dvd_sub (Int.dvd_of_emod_eq_zero h1) (Int.dvd_of_emod_eq_zero h2)
      have hnat_dvd : K ∣ Int.natAbs ((i₀ : ℤ) - (K_v : ℤ)) * S := by
        have := Int.natCast_dvd.mp hkdvd
        simpa [Int.natAbs_mul] using this
      have hdj : K ∣ Int.natAbs ((i₀ : ℤ) - (K_v : ℤ)) := hcop.dvd_of_dvd_mul_right hnat_dvd
      have hzero : Int.natAbs ((i₀ : ℤ) - (K_v : ℤ)) = 0 := Nat.eq_zero_of_dvd_of_lt hdj (by omega)
      omega
    rw [hi0_eq] at hgap0
    have hrot1 : rotWord (((0 + 1) * K_u) % K) w₀ = rotWord K_u w₀ := by
      simp [Nat.mod_eq_of_lt hKu_lt]
    have hrot0 : rotWord ((0 * K_u) % K) w₀ = w₀ := by
      ext j; unfold rotWord; simp [Nat.mod_eq_of_lt j.isLt]
    rw [hrot1, hrot0] at hgap0
    have hdiv_Kv : (K_v * S + 0) / K = S_v - 1 := by
      rw [add_zero]
      have h1 : K_v * S = K * (S_v - 1) + (K - 1) := by
        have : K * S_v = K * (S_v - 1) + K := by
          have : S_v = (S_v - 1) + 1 := by omega
          conv_lhs => rw [this]
          ring
        omega
      rw [h1, Nat.mul_add_div hKpos, Nat.div_eq_of_lt (by omega), add_zero]
    rw [hdiv_Kv, show K - 1 - K_v = K_u - 1 by omega] at hgap0
    have hgap0_int : (Q_carry q K (rotWord K_u w₀) : ℤ) =
        (Q_carry q K w₀ : ℤ) + (q : ℤ) ^ (K_u - 1) * (2 : ℤ) ^ (S_v - 1) := by
      exact_mod_cast hgap0
    rw [hgap0_int] at hrot
    have hpow2 : (2 : ℤ) ^ S_u * (2 : ℤ) ^ (S_v - 1) = (2 : ℤ) ^ (S - 1) := by
      rw [← pow_add]; congr 1; omega
    calc
      ((2 : ℤ) ^ S - (q : ℤ) ^ K) * (Q_carry q K_u u : ℤ) -
          ((2 : ℤ) ^ S_u - (q : ℤ) ^ K_u) * (Q_carry q K w₀ : ℤ)
        = (2 : ℤ) ^ S_u * ((Q_carry q K w₀ : ℤ) + (q : ℤ) ^ (K_u - 1) * (2 : ℤ) ^ (S_v - 1)) -
          (q : ℤ) ^ K_u * (Q_carry q K w₀ : ℤ) -
          ((2 : ℤ) ^ S_u - (q : ℤ) ^ K_u) * (Q_carry q K w₀ : ℤ) := by rw [← hrot]
      _ = ((2 : ℤ) ^ S_u * (2 : ℤ) ^ (S_v - 1)) * (q : ℤ) ^ (K_u - 1) := by ring
      _ = (2 : ℤ) ^ (S - 1) * (q : ℤ) ^ (K_u - 1) := by rw [hpow2]
  -- (b2) Second dual Bézout identity via universal rotation identity at `r = K_v` and `hmax_span`.
  have hbez2 :
      ((2 : ℤ) ^ S_v - (q : ℤ) ^ K_v) * (Q_carry q K w₀ : ℤ) -
        ((2 : ℤ) ^ S - (q : ℤ) ^ K) * (Q_carry q K_v v' : ℤ) =
      (2 : ℤ) ^ (S_v - 1) * (q : ℤ) ^ (K - 1) := by
    have hrot := universal_rotation_identity_int q K_v (Nat.sub_le K K_u) w₀
    have hps_K : prefSum w₀ K = S := by
      rw [prefSum_sturmWord K S (by omega) K le_rfl]
      unfold sturmPrefix; exact Nat.mul_div_cancel_left S hKpos
    have hps_Kv : prefSum w₀ K_v = S_v - 1 := by
      rw [prefSum_sturmWord K S (by omega) K_v (Nat.sub_le K K_u)]
      unfold sturmPrefix
      have h1 : K_v * S = K * (S_v - 1) + (K - 1) := by
        have : K * S_v = K * (S_v - 1) + K := by
          have : S_v = (S_v - 1) + 1 := by omega
          conv_lhs => rw [this]
          ring
        omega
      rw [h1, Nat.mul_add_div hKpos, Nat.div_eq_of_lt (by omega), add_zero]
    rw [hps_K, hps_Kv] at hrot
    have hspan_int : (Q_carry q K (rotWord K_v w₀) : ℤ) =
        2 * (Q_carry q K w₀ : ℤ) - (q : ℤ) ^ (K - 1) := by
      have : ((Q_carry q K (rotWord K_v w₀) + q ^ (K - 1) : ℕ) : ℤ) =
          ((2 * Q_carry q K w₀ : ℕ) : ℤ) := by exact_mod_cast hmax_span
      push_cast at this; linarith
    rw [hspan_int] at hrot
    have hpow2 : (2 : ℤ) ^ (S_v - 1) * 2 = (2 : ℤ) ^ S_v := by
      rw [← pow_succ]; congr 1; omega
    calc
      ((2 : ℤ) ^ S_v - (q : ℤ) ^ K_v) * (Q_carry q K w₀ : ℤ) -
          ((2 : ℤ) ^ S - (q : ℤ) ^ K) * (Q_carry q K_v v' : ℤ)
        = ((2 : ℤ) ^ S_v - (q : ℤ) ^ K_v) * (Q_carry q K w₀ : ℤ) -
          ((2 : ℤ) ^ (S_v - 1) * (2 * (Q_carry q K w₀ : ℤ) - (q : ℤ) ^ (K - 1)) -
            (q : ℤ) ^ K_v * (Q_carry q K w₀ : ℤ)) := by rw [← hrot]
      _ = ((2 : ℤ) ^ S_v - (2 : ℤ) ^ (S_v - 1) * 2) * (Q_carry q K w₀ : ℤ) +
          (2 : ℤ) ^ (S_v - 1) * (q : ℤ) ^ (K - 1) := by ring
      _ = (2 : ℤ) ^ (S_v - 1) * (q : ℤ) ^ (K - 1) := by rw [hpow2]; ring
  exact ⟨hmax_span, hbez1, hbez2⟩

/-- Helper: `Int.natAbs ((2 : ℤ)^S - (q : ℤ)^K)` is coprime to `2` and `q` when `Odd q` and `1 ≤ K, S`. -/
private lemma coprime_diff_two_pow_odd_pow (q K S : ℕ) (hq : Odd q) (hK : 1 ≤ K) (hS : 1 ≤ S) :
    Nat.Coprime (Int.natAbs ((2 : ℤ) ^ S - (q : ℤ) ^ K)) 2 ∧
    Nat.Coprime (Int.natAbs ((2 : ℤ) ^ S - (q : ℤ) ^ K)) q := by
  constructor
  · -- `2^S - q^K` is odd since `2^S` is even and `q^K` is odd.
    have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ S := dvd_pow_self 2 (by omega)
    have hqodd : Odd ((q : ℤ) ^ K) := by
      rcases hq with ⟨m, rfl⟩
      have h1 : Odd ((2 * m + 1 : ℕ) : ℤ) := ⟨(m : ℤ), by push_cast; ring⟩
      exact h1.pow
    have hodd_diff : Odd ((2 : ℤ) ^ S - (q : ℤ) ^ K) := by
      rcases h2dvd with ⟨a, ha⟩
      rcases hqodd with ⟨b, hb⟩
      refine ⟨a - b - 1, ?_⟩
      linarith
    have hodd_abs : Odd (Int.natAbs ((2 : ℤ) ^ S - (q : ℤ) ^ K)) := by
      rcases hodd_diff with ⟨t, ht⟩
      have hmod2 : Int.natAbs ((2 : ℤ) ^ S - (q : ℤ) ^ K) % 2 = 1 := by
        have : ((2 : ℤ) ^ S - (q : ℤ) ^ K) % 2 = 1 := by omega
        omega
      exact ⟨Int.natAbs ((2 : ℤ) ^ S - (q : ℤ) ^ K) / 2, by omega⟩
    exact Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      rcases hodd_abs with ⟨t, ht⟩; omega))
  · -- Any common divisor `d` of `|2^S - q^K|` and `q` divides `2^S`, hence `d = 1` since `Odd q`.
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd (Int.natAbs ((2 : ℤ) ^ S - (q : ℤ) ^ K)) q
    have hd1 : d ∣ Int.natAbs ((2 : ℤ) ^ S - (q : ℤ) ^ K) := Nat.gcd_dvd_left _ _
    have hd2 : d ∣ q := Nat.gcd_dvd_right _ _
    have hd1z : (d : ℤ) ∣ (2 : ℤ) ^ S - (q : ℤ) ^ K := Int.natCast_dvd.mpr hd1
    have hdqz : (d : ℤ) ∣ (q : ℤ) ^ K := dvd_trans (Int.natCast_dvd_natCast.mpr hd2) (dvd_pow_self _ (by omega))
    have hd2S : (d : ℤ) ∣ (2 : ℤ) ^ S := by
      have : (2 : ℤ) ^ S = ((2 : ℤ) ^ S - (q : ℤ) ^ K) + (q : ℤ) ^ K := by ring
      rw [this]; exact dvd_add hd1z hdqz
    have hd2Sn : d ∣ 2 ^ S := by exact_mod_cast hd2S
    have hcop_2q : Nat.Coprime (2 ^ S) q := by
      have h2q : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr (by
        rcases hq with ⟨m, rfl⟩; omega)
      exact h2q.pow_left S
    exact Nat.dvd_one.mp (hcop_2q.gcd_eq_one ▸ Nat.dvd_gcd hd2Sn hd2)

/-- Helper: Levi ben Gerson's 4-line theorem on `|2^S - 3^K| = 1`. -/
private lemma levi_ben_gerson (K S : ℕ) (hK : 1 ≤ K) (hS : 1 ≤ S) :
    Int.natAbs ((2 : ℤ) ^ S - (3 : ℤ) ^ K) = 1 ↔
      (K = 1 ∧ S = 1) ∨ (K = 1 ∧ S = 2) ∨ (K = 2 ∧ S = 3) := by
  constructor
  · intro h
    by_cases hsign : (3 : ℤ) ^ K ≤ (2 : ℤ) ^ S
    · -- Case 1: `2^S - 3^K = 1`, so `2^S = 3^K + 1`.
      have heq : 2 ^ S = 3 ^ K + 1 := by
        have h1 : (2 : ℤ) ^ S - (3 : ℤ) ^ K = 1 := by omega
        have h2 : ((2 ^ S : ℕ) : ℤ) = ((3 ^ K + 1 : ℕ) : ℤ) := by push_cast; linarith
        exact_mod_cast h2
      -- `S` must be even since `2^S ≡ 1 (mod 3)`.
      have hS_even : Even S := by
        by_contra hodd
        rw [Nat.not_even_iff_odd] at hodd
        rcases hodd with ⟨m, rfl⟩
        have hmod : 2 ^ (2 * m + 1) % 3 = 2 := by
          have h4 : 2 ^ (2 * m + 1) = 4 ^ m * 2 := by rw [pow_succ, pow_mul]; norm_num
          rw [h4, Nat.mul_mod, Nat.pow_mod]; norm_num
        have hmod3 : (3 ^ K + 1) % 3 = 1 := by
          have : 3 ∣ 3 ^ K := dvd_pow_self 3 (by omega)
          rcases this with ⟨t, ht⟩
          rw [ht]; omega
        rw [heq] at hmod
        omega
      rcases hS_even with ⟨m, rfl⟩
      have hm_pos : 1 ≤ m := by omega
      have hfac : (2 ^ m - 1) * (2 ^ m + 1) = 3 ^ K := by
        have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        have hsq : 2 ^ (m + m) = 2 ^ m * 2 ^ m := by rw [← pow_add]
        zify [h2m] at heq ⊢
        nlinarith
      -- Both factors divide `3^K` and are coprime (their difference is `2`), so `2^m - 1 = 1`.
      have hcop_fac : Nat.Coprime (2 ^ m - 1) (2 ^ m + 1) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        set g := Nat.gcd (2 ^ m - 1) (2 ^ m + 1)
        have hg1 : g ∣ 2 ^ m - 1 := Nat.gcd_dvd_left _ _
        have hg2 : g ∣ 2 ^ m + 1 := Nat.gcd_dvd_right _ _
        have hg_diff : g ∣ 2 := by
          have hsub : (2 ^ m + 1) - (2 ^ m - 1) = 2 := by
            have := Nat.one_le_pow m 2 (by norm_num); omega
          rw [← hsub]; exact Nat.dvd_sub hg2 hg1
        have hg_pow3 : g ∣ 3 ^ K := dvd_trans hg1 (by rw [← hfac]; exact dvd_mul_right _ _)
        have hcop23 : Nat.Coprime 2 (3 ^ K) :=
          (by decide : Nat.Coprime 2 3).pow_right K
        exact Nat.dvd_one.mp (hcop23.gcd_eq_one ▸ Nat.dvd_gcd hg_diff hg_pow3)
      have h1_eq : 2 ^ m - 1 = 1 := by
        by_contra hne
        have hge2 : 2 ≤ 2 ^ m - 1 := by
          have hge1 : 1 ≤ 2 ^ m - 1 := by
            have : 2 ≤ 2 ^ m := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm_pos
            omega
          omega
        -- Since `2^m - 1 ≥ 2` divides `3^K`, `3` divides `2^m - 1`.
        have hd1 : 2 ^ m - 1 ∣ 3 ^ K := by rw [← hfac]; exact dvd_mul_right _ _
        have hd2 : 2 ^ m + 1 ∣ 3 ^ K := by rw [← hfac]; exact dvd_mul_left _ _
        have h3_dvd1 : 3 ∣ 2 ^ m - 1 := by
          rcases (Nat.dvd_prime_pow Nat.prime_three).mp hd1 with ⟨a, _, ha⟩
          rw [ha]
          have ha_pos : 1 ≤ a := by
            by_contra ha0
            have : a = 0 := by omega
            rw [this, pow_zero] at ha; omega
          exact dvd_pow_self 3 (by omega)
        have h3_dvd2 : 3 ∣ 2 ^ m + 1 := by
          rcases (Nat.dvd_prime_pow Nat.prime_three).mp hd2 with ⟨b, _, hb⟩
          rw [hb]
          have hb_pos : 1 ≤ b := by
            by_contra hb0
            have : b = 0 := by omega
            rw [this, pow_zero] at hb
            have := Nat.one_le_pow m 2 (by norm_num); omega
          exact dvd_pow_self 3 (by omega)
        have : 3 ∣ 1 := hcop_fac.gcd_eq_one ▸ Nat.dvd_gcd h3_dvd1 h3_dvd2
        omega
      have hm1 : m = 1 := by
        have h2m2 : 2 ^ m = 2 := by
          have := Nat.one_le_pow m 2 (by norm_num); omega
        by_contra hne
        have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      subst hm1
      have hK1 : K = 1 := by
        have h3K : 3 ^ K = 3 := by omega
        by_contra hne
        have : 3 ^ 2 ≤ 3 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact Or.inr (Or.inl ⟨hK1, by omega⟩)
    · -- Case 2: `3^K - 2^S = 1`, so `3^K = 2^S + 1`.
      have heq : 3 ^ K = 2 ^ S + 1 := by
        have h1 : (3 : ℤ) ^ K - (2 : ℤ) ^ S = 1 := by omega
        have h2 : ((3 ^ K : ℕ) : ℤ) = ((2 ^ S + 1 : ℕ) : ℤ) := by push_cast; linarith
        exact_mod_cast h2
      by_cases hS1 : S = 1
      · subst hS1
        have hK1 : K = 1 := by
          have h3K : 3 ^ K = 3 := by omega
          by_contra hne
          have : 3 ^ 2 ≤ 3 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        exact Or.inl ⟨hK1, rfl⟩
      · have hS2 : 2 ≤ S := by omega
        -- `K` must be even since `3^K = 2^S + 1 ≡ 1 (mod 4)`.
        have hK_even : Even K := by
          by_contra hodd
          rw [Nat.not_even_iff_odd] at hodd
          rcases hodd with ⟨n, rfl⟩
          have hmod : 3 ^ (2 * n + 1) % 4 = 3 := by
            have h9 : 3 ^ (2 * n + 1) = 9 ^ n * 3 := by rw [pow_succ, pow_mul]; norm_num
            rw [h9, Nat.mul_mod, Nat.pow_mod]; norm_num
          have h4dvd : 4 ∣ 2 ^ S := by
            have : 2 ^ 2 ∣ 2 ^ S := Nat.pow_dvd_pow 2 hS2
            simpa using this
          rcases h4dvd with ⟨t, ht⟩
          rw [heq, ht] at hmod
          omega
        rcases hK_even with ⟨n, rfl⟩
        have hn_pos : 1 ≤ n := by omega
        have hfac : (3 ^ n - 1) * (3 ^ n + 1) = 2 ^ S := by
          have h3n : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num)
          have hsq : 3 ^ (n + n) = 3 ^ n * 3 ^ n := by rw [← pow_add]
          zify [h3n] at heq ⊢
          nlinarith
        have hd1 : 3 ^ n - 1 ∣ 2 ^ S := by rw [← hfac]; exact dvd_mul_right _ _
        have hd2 : 3 ^ n + 1 ∣ 2 ^ S := by rw [← hfac]; exact dvd_mul_left _ _
        rcases (Nat.dvd_prime_pow Nat.prime_two).mp hd1 with ⟨a, _, ha⟩
        rcases (Nat.dvd_prime_pow Nat.prime_two).mp hd2 with ⟨b, _, hb⟩
        have hdiff2 : 2 ^ b - 2 ^ a = 2 := by
          have := Nat.one_le_pow n 3 (by norm_num); omega
        have hab : a < b := by
          by_contra hle
          have : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have ha_eq : a = 1 := by
          have hge1 : 1 ≤ a := by
            by_contra h0
            have : a = 0 := by omega
            rw [this, pow_zero] at ha
            have : 3 ^ 1 ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn_pos
            omega
          by_contra hne
          have ha2 : 2 ≤ a := by omega
          have h4a : 4 ∣ 2 ^ a := by simpa using Nat.pow_dvd_pow 2 ha2
          have h4b : 4 ∣ 2 ^ b := by simpa using Nat.pow_dvd_pow 2 (by omega : 2 ≤ b)
          have : 4 ∣ 2 := by rw [← hdiff2]; exact Nat.dvd_sub h4b h4a
          omega
        have hn1 : n = 1 := by
          rw [ha_eq] at ha
          have h3n3 : 3 ^ n = 3 := by
            have := Nat.one_le_pow n 3 (by norm_num); omega
          by_contra hne
          have : 3 ^ 2 ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        subst hn1
        have hS3 : S = 3 := by
          have h2S8 : 2 ^ S = 8 := by norm_num at heq; omega
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : 2 ^ S ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          · have : 2 ^ 4 ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
        exact Or.inr (Or.inr ⟨by omega, hS3⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- **Theorem 3 (Wave 267D — ALL-TIME CROWN JEWEL: Universal `gcd = 1`, Levi ben Gerson,
and Zero-Baker Exact Dual of Steiner 1977!).**
(a) For EVERY odd `q ≥ 3`, EVERY `K ≥ 1`, `S ≥ K` with `Nat.Coprime K S`, and EVERY rotation `r`,
    `Nat.Coprime (Int.natAbs ((2 : ℤ)^S - (q : ℤ)^K)) (Q_carry q K (rotWord r (sturmWord K S)))`.
(b) Levi ben Gerson's 4-line theorem: for `K ≥ 1, S ≥ 1`,
    `Int.natAbs ((2 : ℤ)^S - (3 : ℤ)^K) = 1 ↔ (K = 1 ∧ S = 1) ∨ (K = 1 ∧ S = 2) ∨ (K = 2 ∧ S = 3)`.
(c) **Zero-Baker Exact Dual of Steiner 1977 + `3x + c` Classification:**
    - For EVERY `K ≥ 2`, `S ≥ K` with `Nat.Coprime K S` and `3^K < 2^S`, and EVERY rotation `r`,
      `¬ ((2^S - 3^K) ∣ Q_carry 3 K (rotWord r (sturmWord K S)))`.
    - For EVERY `K ≥ 1`, `S ≥ K` with `Nat.Coprime K S`, EVERY `c : ℤ`, and EVERY rotation `r`,
      `((2 : ℤ)^S - (3 : ℤ)^K) ∣ (c * (Q_carry 3 K (rotWord r (sturmWord K S)) : ℤ)) ↔
        ((2 : ℤ)^S - (3 : ℤ)^K) ∣ c`. -/
theorem theorem_sturmian_universal_gcd_one_and_no_nontrivial_cycle :
    (∀ q K S r : ℕ, Odd q → 3 ≤ q → 1 ≤ K → K ≤ S → Nat.Coprime K S →
      Nat.Coprime (Int.natAbs ((2 : ℤ) ^ S - (q : ℤ) ^ K))
        (Q_carry q K (rotWord r (sturmWord K S)))) ∧
    (∀ K S : ℕ, 1 ≤ K → 1 ≤ S →
      (Int.natAbs ((2 : ℤ) ^ S - (3 : ℤ) ^ K) = 1 ↔
        (K = 1 ∧ S = 1) ∨ (K = 1 ∧ S = 2) ∨ (K = 2 ∧ S = 3))) ∧
    (∀ K S r : ℕ, 2 ≤ K → K ≤ S → Nat.Coprime K S → 3 ^ K < 2 ^ S →
      ¬ ((2 ^ S - 3 ^ K) ∣ Q_carry 3 K (rotWord r (sturmWord K S)))) ∧
    (∀ K S r : ℕ, ∀ c : ℤ, 1 ≤ K → K ≤ S → Nat.Coprime K S →
      (((2 : ℤ) ^ S - (3 : ℤ) ^ K) ∣
        (c * (Q_carry 3 K (rotWord r (sturmWord K S)) : ℤ)) ↔
        ((2 : ℤ) ^ S - (3 : ℤ) ^ K) ∣ c)) := by
  have hpartA : ∀ q K S r : ℕ, Odd q → 3 ≤ q → 1 ≤ K → K ≤ S → Nat.Coprime K S →
      Nat.Coprime (Int.natAbs ((2 : ℤ) ^ S - (q : ℤ) ^ K))
        (Q_carry q K (rotWord r (sturmWord K S))) := by
    intro q K S r hq_odd hq3 hK1 hKS hcop
    by_cases hK_eq1 : K = 1
    · subst hK_eq1
      have hQ1 : Q_carry q 1 (rotWord r (sturmWord 1 S)) = 1 := by
        unfold Q_carry
        simp [prefSum_zero]
      rw [hQ1]
      exact Nat.coprime_one_right _
    · have hK2 : 2 ≤ K := by omega
      have hS_gt : K + 1 ≤ S := by
        by_contra hle
        have hSK : S = K := by omega
        subst hSK
        rw [Nat.coprime_self] at hcop
        omega
      -- Obtain modular inverse `K_u ∈ {1, ..., K - 1}` with `K_u * S = K * S_u + 1`.
      have hBez_ex : ∃ K_u S_u : ℕ, 1 ≤ K_u ∧ K_u < K ∧ K_u * S = K * S_u + 1 := by
        have hg : (Nat.gcd S K : ℤ) = 1 := by exact_mod_cast hcop.symm.gcd_eq_one
        have hbez := Nat.gcd_eq_gcd_ab S K
        set a := Nat.gcdA S K
        set K_u_int := a % (K : ℤ)
        have hKu_nn : 0 ≤ K_u_int := Int.emod_nonneg a (by omega)
        have hKu_lt_int : K_u_int < (K : ℤ) := Int.emod_lt_of_pos a (by omega)
        set K_u := Int.toNat K_u_int
        have hKu_cast : (K_u : ℤ) = K_u_int := Int.toNat_of_nonneg hKu_nn
        have hKu_lt : K_u < K := by omega
        have hmod1 : ((K_u : ℤ) * (S : ℤ)) % (K : ℤ) = 1 := by
          have h1 : (K : ℤ) ∣ (S : ℤ) * a - 1 := by
            refine ⟨-(Nat.gcdB S K), ?_⟩
            linarith [hg, hbez]
          have h2 : (K : ℤ) ∣ (K_u : ℤ) * (S : ℤ) - (S : ℤ) * a := by
            have hsub : (K_u : ℤ) - a = -((K : ℤ) * (a / (K : ℤ))) := by
              have := Int.mul_ediv_add_emod a (K : ℤ)
              linarith [hKu_cast]
            refine ⟨-((a / (K : ℤ)) * (S : ℤ)), ?_⟩
            calc (K_u : ℤ) * (S : ℤ) - (S : ℤ) * a = ((K_u : ℤ) - a) * (S : ℤ) := by ring
              _ = -((K : ℤ) * (a / (K : ℤ))) * (S : ℤ) := by rw [hsub]
              _ = (K : ℤ) * -((a / (K : ℤ)) * (S : ℤ)) := by ring
          have h3 : (K : ℤ) ∣ (K_u : ℤ) * (S : ℤ) - 1 := by
            have : (K_u : ℤ) * (S : ℤ) - 1 =
                ((K_u : ℤ) * (S : ℤ) - (S : ℤ) * a) + ((S : ℤ) * a - 1) := by ring
            rw [this]; exact dvd_add h2 h1
          rcases h3 with ⟨t, ht⟩
          have : (K_u : ℤ) * (S : ℤ) = 1 + (K : ℤ) * t := by linarith
          rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by norm_num) (by omega)]
        have hmod1_nat : (K_u * S) % K = 1 := by exact_mod_cast hmod1
        have hKu_pos : 1 ≤ K_u := by
          by_contra h0
          have : K_u = 0 := by omega
          rw [this, zero_mul, Nat.zero_mod] at hmod1_nat; omega
        refine ⟨K_u, (K_u * S) / K, hKu_pos, hKu_lt, ?_⟩
        have := Nat.div_add_mod (K_u * S) K
        omega
      rcases hBez_ex with ⟨K_u, S_u, hKu_pos, hKu_lt, hBez⟩
      have hthm2 := theorem_sturmian_exact_max_span_and_dual_bezout K S K_u S_u q
        hK2 hS_gt hcop hKu_pos hKu_lt hBez (by omega)
      have hbez1 := hthm2.2.1
      set D := Int.natAbs ((2 : ℤ) ^ S - (q : ℤ) ^ K)
      have hcop2q := coprime_diff_two_pow_odd_pow q K S hq_odd (by omega) (by omega)
      -- First prove `Nat.Coprime D (Q_carry q K (sturmWord K S))`.
      have hcop_w0 : Nat.Coprime D (Q_carry q K (sturmWord K S)) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        set d := Nat.gcd D (Q_carry q K (sturmWord K S))
        have hdD : d ∣ D := Nat.gcd_dvd_left _ _
        have hdQ : d ∣ Q_carry q K (sturmWord K S) := Nat.gcd_dvd_right _ _
        have hdDz : (d : ℤ) ∣ (2 : ℤ) ^ S - (q : ℤ) ^ K := Int.natCast_dvd.mpr hdD
        have hdQz : (d : ℤ) ∣ (Q_carry q K (sturmWord K S) : ℤ) := Int.natCast_dvd_natCast.mpr hdQ
        have hdRHS : (d : ℤ) ∣ (2 : ℤ) ^ (S - 1) * (q : ℤ) ^ (K_u - 1) := by
          rw [← hbez1]
          exact dvd_sub (dvd_mul_of_dvd_left hdDz _) (dvd_mul_of_dvd_right hdQz _)
        have hdRHSn : d ∣ 2 ^ (S - 1) * q ^ (K_u - 1) := by exact_mod_cast hdRHS
        have hcop_rhs : Nat.Coprime D (2 ^ (S - 1) * q ^ (K_u - 1)) :=
          (hcop2q.1.pow_right (S - 1)).mul_right (hcop2q.2.pow_right (K_u - 1))
        exact Nat.dvd_one.mp (hcop_rhs.gcd_eq_one ▸ Nat.dvd_gcd hdD hdRHSn)
      -- Transfer coprimality from `w₀` to ANY rotation `rotWord r w₀` via the universal rotation identity!
      set r' := r % K
      have hr'_lt : r' < K := Nat.mod_lt r (by omega)
      have hrot_eq : rotWord r (sturmWord K S) = rotWord r' (sturmWord K S) := by
        ext j; unfold rotWord
        congr 1; ext; simp [r', Nat.add_mod]
      rw [hrot_eq]
      have hrot_id := universal_rotation_identity_int q r' (le_of_lt hr'_lt) (sturmWord K S)
      have hpsK : prefSum (sturmWord K S) K = S := by
        rw [prefSum_sturmWord K S (by omega) K le_rfl]
        unfold sturmPrefix; exact Nat.mul_div_cancel_left S (by omega)
      rw [hpsK] at hrot_id
      rw [Nat.coprime_iff_gcd_eq_one]
      set d := Nat.gcd D (Q_carry q K (rotWord r' (sturmWord K S)))
      have hdD : d ∣ D := Nat.gcd_dvd_left _ _
      have hdQr : d ∣ Q_carry q K (rotWord r' (sturmWord K S)) := Nat.gcd_dvd_right _ _
      have hdDz : (d : ℤ) ∣ (2 : ℤ) ^ S - (q : ℤ) ^ K := Int.natCast_dvd.mpr hdD
      have hdQrz : (d : ℤ) ∣ (Q_carry q K (rotWord r' (sturmWord K S)) : ℤ) :=
        Int.natCast_dvd_natCast.mpr hdQr
      have hd_qQ : (d : ℤ) ∣ (q : ℤ) ^ r' * (Q_carry q K (sturmWord K S) : ℤ) := by
        have heq : (q : ℤ) ^ r' * (Q_carry q K (sturmWord K S) : ℤ) =
            (2 : ℤ) ^ prefSum (sturmWord K S) r' * (Q_carry q K (rotWord r' (sturmWord K S)) : ℤ) -
            ((2 : ℤ) ^ S - (q : ℤ) ^ K) * (Q_carry q r' (prefixWord r' (le_of_lt hr'_lt) (sturmWord K S)) : ℤ) := by
          linarith
        rw [heq]
        exact dvd_sub (dvd_mul_of_dvd_right hdQrz _) (dvd_mul_of_dvd_left hdDz _)
      have hd_qQn : d ∣ q ^ r' * Q_carry q K (sturmWord K S) := by exact_mod_cast hd_qQ
      have hd_cop_q : Nat.Coprime d (q ^ r') :=
        (Nat.Coprime.coprime_dvd_left hdD hcop2q.2).pow_right r'
      have hd_Q0 : d ∣ Q_carry q K (sturmWord K S) := hd_cop_q.dvd_of_dvd_mul_left hd_qQn
      exact Nat.dvd_one.mp (hcop_w0.gcd_eq_one ▸ Nat.dvd_gcd hdD hd_Q0)
  refine ⟨hpartA, levi_ben_gerson, ?_, ?_⟩
  · -- Part (c1): No nontrivial positive Sturmian cycle of `3x + 1`.
    intro K S r hK2 hKS hcop hpos hdvd
    have hcop_Q := hpartA 3 K S r ⟨1, by norm_num⟩ (by norm_num) (by omega) hKS hcop
    have habs_eq : Int.natAbs ((2 : ℤ) ^ S - (3 : ℤ) ^ K) = 2 ^ S - 3 ^ K := by
      have : ((2 ^ S - 3 ^ K : ℕ) : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ K := by
        rw [Nat.cast_sub (le_of_lt hpos)]; push_cast; rfl
      rw [← this, Int.natAbs_natCast]
    have hcop_Q' : Nat.Coprime (2 ^ S - 3 ^ K) (Q_carry 3 K (rotWord r (sturmWord K S))) := by
      simpa [habs_eq] using hcop_Q
    have hD1 : 2 ^ S - 3 ^ K = 1 :=
      Nat.dvd_one.mp (hcop_Q'.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
    have hlg := (levi_ben_gerson K S (by omega) (by omega)).mp (by rw [habs_eq, hD1])
    rcases hlg with ⟨hK1, _⟩ | ⟨hK1, _⟩ | ⟨rfl, rfl⟩
    · omega
    · omega
    · norm_num at hpos
  · -- Part (c2): Exact `3x + c` classification.
    intro K S r c hK1 hKS hcop
    constructor
    · intro hdvd
      have hcop_Q := hpartA 3 K S r ⟨1, by norm_num⟩ (by norm_num) hK1 hKS hcop
      have hcop_int : IsCoprime ((2 : ℤ) ^ S - (3 : ℤ) ^ K)
          (Q_carry 3 K (rotWord r (sturmWord K S)) : ℤ) := by
        have h1 : IsCoprime ((Int.natAbs ((2 : ℤ) ^ S - (3 : ℤ) ^ K) : ℕ) : ℤ)
            ((Q_carry 3 K (rotWord r (sturmWord K S)) : ℕ) : ℤ) := hcop_Q.isCoprime
        rcases Int.natAbs_eq ((2 : ℤ) ^ S - (3 : ℤ) ^ K) with hpos | hneg
        · rwa [← hpos] at h1
        · have : ((2 : ℤ) ^ S - (3 : ℤ) ^ K) = -(Int.natAbs ((2 : ℤ) ^ S - (3 : ℤ) ^ K) : ℤ) := hneg
          rw [this]; exact h1.neg_left
      exact hcop_int.dvd_of_dvd_mul_right hdvd
    · intro hdc
      exact dvd_mul_of_dvd_left hdc _

/-- **Theorem 4 (Wave 267D — Universal Shift-Difference Identity & Constructive `5x + 1` `r = 1`
Perturbation Counterexamples).**
(a) For EVERY word `w : Fin K → ℕ`, EVERY `r < K`, and EVERY `q : ℕ`, with `S = prefSum w K`
    and `A_r = prefSum w r`:
    `((2:ℤ)^S - q^K) * Q(prefix r w) - ((2:ℤ)^A_r - q^r) * Q(w) = 2^A_r * (Q(rot r w) - Q(w))`.
(b) Explicit verification of the two `5x + 1` `r = 1` perturbation integer-cycle witnesses:
    `w₁ = ![1, 4]` (`K = 2, S = 5, D_5 = 7, Q_5 = 7 = 1 * D_5`, cycle `{1, 3}`) and
    `w₂ = ![1, 3, 3]` (`K = 3, S = 7, D_5 = 3, Q_5 = 51 = 17 * D_5`, cycle `{17, 43, 27}`). -/
theorem theorem_universal_shift_difference_and_5x_r1_counterexamples :
    (∀ (K r q : ℕ) (hr : r < K) (w : Fin K → ℕ),
      let S := prefSum w K
      let A_r := prefSum w r
      ((2 : ℤ) ^ S - (q : ℤ) ^ K) * (Q_carry q r (prefixWord r (le_of_lt hr) w) : ℤ) -
        ((2 : ℤ) ^ A_r - (q : ℤ) ^ r) * (Q_carry q K w : ℤ) =
      (2 : ℤ) ^ A_r * ((Q_carry q K (rotWord r w) : ℤ) - (Q_carry q K w : ℤ))) ∧
    (let w₁ : Fin 2 → ℕ := ![1, 4];
      prefSum w₁ 2 = 5 ∧ 2 ^ 5 - 5 ^ 2 = 7 ∧
      Q_carry 5 2 w₁ = 1 * 7 ∧ Q_carry 5 2 (rotWord 1 w₁) = 3 * 7 ∧
      (5 * 1 + 1 = 2 ^ 1 * 3 ∧ 5 * 3 + 1 = 2 ^ 4 * 1) ∧
      (∑ j : Fin 2, Int.natAbs ((prefSum w₁ j.val : ℤ) - (prefSum (sturmWord 2 5) j.val : ℤ))) = 1) ∧
    (let w₂ : Fin 3 → ℕ := ![1, 3, 3];
      prefSum w₂ 3 = 7 ∧ 2 ^ 7 - 5 ^ 3 = 3 ∧
      Q_carry 5 3 w₂ = 17 * 3 ∧ Q_carry 5 3 (rotWord 1 w₂) = 43 * 3 ∧
      Q_carry 5 3 (rotWord 2 w₂) = 27 * 3 ∧
      (5 * 17 + 1 = 2 ^ 1 * 43 ∧ 5 * 43 + 1 = 2 ^ 3 * 27 ∧ 5 * 27 + 1 = 2 ^ 3 * 17) ∧
      (∑ j : Fin 3, Int.natAbs ((prefSum w₂ j.val : ℤ) - (prefSum (sturmWord 3 7) j.val : ℤ))) = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K r q hr w
    have hrot := universal_rotation_identity_int q r (le_of_lt hr) w
    dsimp only
    linarith
  · decide
  · decide

end Pillar1SturmianBezout

/-! ============================================================================================
## PILLAR 2 — 100% ELEMENTARY ZERO-LLT FINITE-`Finset` BALLOT RADON–NIKODYM & GEOMETRIC `K`-TAIL
============================================================================================ -/

section Pillar2ZeroLLTBallotRN

/-- Collatz slope `θ_c = log 3 / log 2`. -/
noncomputable def θ_c : ℝ := Real.log 3 / Real.log 2

/-- Critical Bernoulli parameter `p_c = log 2 / log 3 = 1 / θ_c`. -/
noncomputable def p_c : ℝ := Real.log 2 / Real.log 3

/-- Complementary Bernoulli parameter `q_c = 1 - p_c`. -/
noncomputable def q_c : ℝ := 1 - p_c

/-- Hamming weight (number of `true` entries) of a Boolean vector `Z : Fin n → Bool`. -/
def countTrue {n : ℕ} (Z : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => Z i = true)).card

/-- Prefix Hamming weight `∑_{i < t} 1_{Z_i = true}`. -/
def countTruePrefix {n : ℕ} (Z : Fin n → Bool) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => i.val < t ∧ Z i = true)).card

/-- Finite Bernoulli product weight `p^(#true) * (1 - p)^(#false)` on `Fin n → Bool`. -/
def bernWeight {n : ℕ} (p : ℝ) (Z : Fin n → Bool) : ℝ :=
  p ^ countTrue Z * (1 - p) ^ (n - countTrue Z)

/-- Lower survival event: `∀ t ∈ {1, ..., n}, N_t(Z) > p_c * t`. -/
def survMinus (n : ℕ) (Z : Fin n → Bool) : Prop :=
  ∀ t : Fin n, (countTruePrefix Z (t.val + 1) : ℝ) > p_c * ((t.val : ℝ) + 1)

/-- Upper survival event: `∀ t ∈ {1, ..., n}, N_t(Z) - p_c * t < p_c * h`. -/
def survPlus (h : ℝ) (n : ℕ) (Z : Fin n → Bool) : Prop :=
  ∀ t : Fin n, (countTruePrefix Z (t.val + 1) : ℝ) - p_c * ((t.val : ℝ) + 1) < p_c * h

/-- Finite-cube survival probability `Q^-(0, n)`. -/
noncomputable def Q_minus (n : ℕ) : ℝ :=
  ∑ Z ∈ (Finset.univ : Finset (Fin n → Bool)).filter (survMinus n), bernWeight p_c Z

/-- Finite-cube survival probability `Q^+(p_c * h, n)`. -/
noncomputable def Q_plus (h : ℝ) (n : ℕ) : ℝ :=
  ∑ Z ∈ (Finset.univ : Finset (Fin n → Bool)).filter (survPlus h n), bernWeight p_c Z

/-- Admissible `E_K(L)` bitstring set `{Z : Fin S → Bool | #true = m ∧ ∀ t, N_t > p_c t}`. -/
noncomputable def EKL_set (S m : ℕ) : Finset (Fin S → Bool) :=
  (Finset.univ : Finset (Fin S → Bool)).filter
    (fun Z => countTrue Z = m ∧
      ∀ t : Fin S, (countTruePrefix Z (t.val + 1) : ℝ) > p_c * ((t.val : ℝ) + 1))

/-- Bernoulli(`p_c`) probability of `E_m(S)`. -/
noncomputable def EKL_prob (S m : ℕ) : ℝ :=
  ∑ Z ∈ EKL_set S m, bernWeight p_c Z

/-- Minimal admissible odd-step count `K^*(L) = ⌈L / θ_c⌉₊`. -/
noncomputable def K_star (L : ℕ) : ℕ := ⌈(L : ℝ) / θ_c⌉₊

/-! ### Exact Rational Brackets for `p_c`, `q_c`, `θ_c` and Robbins–Stirling Upper Bound -/

private lemma p_c_bounds : (41 / 65 : ℝ) < p_c ∧ p_c < 53 / 84 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  constructor
  · have hpow : (3 : ℝ) ^ 41 < (2 : ℝ) ^ 65 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    unfold p_c
    rw [div_lt_div_iff₀ (by norm_num) hlog3_pos]
    push_cast at hlog; linarith
  · have hpow : (2 : ℝ) ^ 84 < (3 : ℝ) ^ 53 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    unfold p_c
    rw [div_lt_div_iff₀ hlog3_pos (by norm_num)]
    push_cast at hlog; linarith

private lemma q_c_bounds : (31 / 84 : ℝ) < q_c ∧ q_c < 24 / 65 := by
  have ⟨h1, h2⟩ := p_c_bounds
  unfold q_c
  constructor <;> linarith

private lemma p_c_mul_θ_c : p_c * θ_c = 1 := by
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlog3_ne : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold p_c θ_c
  field_simp [hlog2_ne, hlog3_ne]

private lemma θ_c_eq_inv_p_c : θ_c = 1 / p_c := by
  have hp : 0 < p_c := lt_trans (by norm_num) p_c_bounds.1
  rw [eq_div_iff hp.ne', mul_comm, p_c_mul_θ_c]

private lemma θ_c_bounds : (84 / 53 : ℝ) < θ_c ∧ θ_c < 65 / 41 := by
  have ⟨h1, h2⟩ := p_c_bounds
  have hp : 0 < p_c := lt_trans (by norm_num) h1
  rw [θ_c_eq_inv_p_c]
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hp]; linarith
  · rw [div_lt_div_iff₀ hp (by norm_num)]; linarith

private lemma q_c_div_p_c : q_c / p_c = θ_c - 1 := by
  have hp : 0 < p_c := lt_trans (by norm_num) p_c_bounds.1
  unfold q_c
  rw [sub_div, div_self hp.ne', ← θ_c_eq_inv_p_c]

/-- Robbins' elementary upper bound for `n!`, derived in 20 lines from Mathlib's
`Stirling.log_stirlingSeq_sdiff_le` and `Stirling.tendsto_stirlingSeq_sqrt_pi`. -/
private lemma factorial_le_stirling_robbins (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤
      Real.exp (1 / (12 * (n : ℝ))) * Real.sqrt (2 * Real.pi * (n : ℝ)) *
        ((n : ℝ) / Real.exp 1) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- Step 1: Telescope `log (stirlingSeq n) - log (stirlingSeq (n + m)) ≤ 1 / (12 * n)`.
  have htele : ∀ m : ℕ,
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + m)) ≤
        1 / (12 * (n : ℝ)) := by
    intro m
    let f : ℕ → ℝ := fun k => Real.log (Stirling.stirlingSeq (n + k))
    let g : ℕ → ℝ := fun k => 1 / (12 * ((n + k : ℕ) : ℝ))
    have hstep : ∀ k ∈ Finset.range m, f k - f (k + 1) ≤ g k - g (k + 1) := by
      intro k _
      have h1 := Stirling.log_stirlingSeq_sdiff_le (n + k)
      have hpos1 : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((n + k : ℕ) : ℝ) + 1 := by positivity
      have hdiff : g k - g (k + 1) =
          1 / (12 * ((n + k : ℕ) : ℝ) * (((n + k : ℕ) : ℝ) + 1)) := by
        dsimp only [g]
        push_cast
        field_simp [hpos1.ne', hpos2.ne']
        ring
      rw [hdiff]
      simpa [f, Nat.add_assoc] using h1
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_range_sub', Finset.sum_range_sub'] at hsum
    have hgm : 0 ≤ g m := by dsimp only [g]; positivity
    dsimp only [f, g] at hsum
    simp only [add_zero] at hsum
    linarith
  -- Step 2: Take `m → ∞` using `Stirling.tendsto_stirlingSeq_sqrt_pi`.
  have htend : Tendsto (fun m : ℕ => Real.log (Stirling.stirlingSeq n) -
        Real.log (Stirling.stirlingSeq (n + m))) atTop
      (𝓝 (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))) := by
    have h1 : Tendsto (fun m : ℕ => Stirling.stirlingSeq (n + m)) atTop (𝓝 (Real.sqrt Real.pi)) := by
      have hcomp := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat n)
      refine hcomp.congr (fun m => ?_)
      simp [Nat.add_comm]
    have h2 : Tendsto (fun m : ℕ => Real.log (Stirling.stirlingSeq (n + m))) atTop
        (𝓝 (Real.log (Real.sqrt Real.pi))) :=
      (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp h1
    exact tendsto_const_nhds.sub h2
  have hlim : Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) ≤
      1 / (12 * (n : ℝ)) :=
    le_of_tendsto htend (Eventually.of_forall htele)
  -- Step 3: Exponentiate to recover `stirlingSeq n ≤ √π * exp (1 / (12 * n))`.
  have hs_pos : 0 < Stirling.stirlingSeq n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact Stirling.stirlingSeq'_pos m
  have hlog_le : Real.log (Stirling.stirlingSeq n) ≤
      Real.log (Real.sqrt Real.pi * Real.exp (1 / (12 * (n : ℝ)))) := by
    rw [Real.log_mul (Real.sqrt_pos.mpr Real.pi_pos).ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith
  have hs_le : Stirling.stirlingSeq n ≤
      Real.sqrt Real.pi * Real.exp (1 / (12 * (n : ℝ))) :=
    (Real.log_le_log_iff hs_pos (by positivity)).mp hlog_le
  -- Step 4: Multiply by `√(2 * n) * (n / exp 1)^n`.
  have hden_pos : 0 < Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hdef : (n.factorial : ℝ) =
      Stirling.stirlingSeq n * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
    unfold Stirling.stirlingSeq
    field_simp [hden_pos.ne']
  rw [hdef]
  have hsqrt : Real.sqrt Real.pi * Real.sqrt (2 * (n : ℝ)) = Real.sqrt (2 * Real.pi * (n : ℝ)) := by
    rw [← Real.sqrt_mul Real.pi_pos.le]; congr 1; ring
  calc
    Stirling.stirlingSeq n * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n)
      ≤ (Real.sqrt Real.pi * Real.exp (1 / (12 * (n : ℝ)))) *
          (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) :=
        mul_le_mul_of_nonneg_right hs_le hden_pos.le
    _ = Real.exp (1 / (12 * (n : ℝ))) * (Real.sqrt Real.pi * Real.sqrt (2 * (n : ℝ))) *
          ((n : ℝ) / Real.exp 1) ^ n := by ring
    _ = Real.exp (1 / (12 * (n : ℝ))) * Real.sqrt (2 * Real.pi * (n : ℝ)) *
          ((n : ℝ) / Real.exp 1) ^ n := by rw [hsqrt]

/-- Helper: Unimodality of `k.choose j * p_c^j * q_c^(k - j)` with peak at `⌊(k + 1) * p_c⌋₊`. -/
private lemma binom_le_mode (k j : ℕ) (hj : j ≤ k) :
    (k.choose j : ℝ) * p_c ^ j * q_c ^ (k - j) ≤
      (k.choose ⌊((k : ℝ) + 1) * p_c⌋₊ : ℝ) *
        p_c ^ ⌊((k : ℝ) + 1) * p_c⌋₊ * q_c ^ (k - ⌊((k : ℝ) + 1) * p_c⌋₊) := by
  have hp_pos : 0 < p_c := lt_trans (by norm_num) p_c_bounds.1
  have hq_pos : 0 < q_c := lt_trans (by norm_num) q_c_bounds.1
  have hp_lt1 : p_c < 1 := lt_trans p_c_bounds.2 (by norm_num)
  set jstar := ⌊((k : ℝ) + 1) * p_c⌋₊
  have hjstar_le : jstar ≤ k := by
    have hlt : ((k : ℝ) + 1) * p_c < (k : ℝ) + 1 := by nlinarith
    have hlt_nat : jstar < k + 1 := (Nat.floor_lt (by positivity)).mpr (by exact_mod_cast hlt)
    omega
  -- Adjacent ratio helper: `P(m + 1) ≥ P(m)` iff `m + 1 ≤ (k + 1) * p_c`.
  have hstep_up : ∀ m, m < jstar →
      (k.choose m : ℝ) * p_c ^ m * q_c ^ (k - m) ≤
        (k.choose (m + 1) : ℝ) * p_c ^ (m + 1) * q_c ^ (k - (m + 1)) := by
    intro m hm
    have hmk : m < k := lt_of_lt_of_le hm hjstar_le
    have hchoose : ((k.choose (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) =
        ((k.choose m : ℕ) : ℝ) * ((k : ℝ) - (m : ℝ)) := by
      have hnat := Nat.choose_succ_right_eq k m
      have hcast : ((k.choose (m + 1) * (m + 1) : ℕ) : ℝ) = ((k.choose m * (k - m) : ℕ) : ℝ) := by
        exact_mod_cast (by linarith : k.choose (m + 1) * (m + 1) = k.choose m * (k - m))
      push_cast [Nat.cast_sub (le_of_lt hmk)] at hcast
      linarith
    have hm1_le : (m : ℝ) + 1 ≤ ((k : ℝ) + 1) * p_c := by
      have h1 : m + 1 ≤ jstar := hm
      calc ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (jstar : ℝ) := by exact_mod_cast h1
        _ ≤ ((k : ℝ) + 1) * p_c := Nat.floor_le (by positivity)
    have hrat : ((m : ℝ) + 1) * q_c ≤ ((k : ℝ) - (m : ℝ)) * p_c := by
      unfold q_c; nlinarith
    have hpowq : q_c ^ (k - m) = q_c ^ (k - (m + 1)) * q_c := by
      rw [← pow_succ]; congr 1; omega
    have hpowp : p_c ^ (m + 1) = p_c ^ m * p_c := pow_succ p_c m
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [hpowq, hpowp]
    have hgoal : ((k.choose m : ℝ) * p_c ^ m * (q_c ^ (k - (m + 1)) * q_c)) * ((m : ℝ) + 1) ≤
        ((k.choose (m + 1) : ℝ) * (p_c ^ m * p_c) * q_c ^ (k - (m + 1))) * ((m : ℝ) + 1) := by
      calc
        ((k.choose m : ℝ) * p_c ^ m * (q_c ^ (k - (m + 1)) * q_c)) * ((m : ℝ) + 1)
          = (k.choose m : ℝ) * p_c ^ m * q_c ^ (k - (m + 1)) * (((m : ℝ) + 1) * q_c) := by ring
        _ ≤ (k.choose m : ℝ) * p_c ^ m * q_c ^ (k - (m + 1)) * (((k : ℝ) - (m : ℝ)) * p_c) := by
            apply mul_le_mul_of_nonneg_left hrat; positivity
        _ = ((k.choose m : ℝ) * ((k : ℝ) - (m : ℝ))) * p_c ^ m * p_c * q_c ^ (k - (m + 1)) := by ring
        _ = ((k.choose (m + 1) : ℝ) * ((m : ℝ) + 1)) * p_c ^ m * p_c * q_c ^ (k - (m + 1)) := by
            rw [← hchoose]
        _ = ((k.choose (m + 1) : ℝ) * (p_c ^ m * p_c) * q_c ^ (k - (m + 1))) * ((m : ℝ) + 1) := by ring
    exact le_of_mul_le_mul_right hgoal hm1_pos
  have hstep_down : ∀ m, jstar ≤ m → m < k →
      (k.choose (m + 1) : ℝ) * p_c ^ (m + 1) * q_c ^ (k - (m + 1)) ≤
        (k.choose m : ℝ) * p_c ^ m * q_c ^ (k - m) := by
    intro m hm hmk
    have hchoose : ((k.choose (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) =
        ((k.choose m : ℕ) : ℝ) * ((k : ℝ) - (m : ℝ)) := by
      have hnat := Nat.choose_succ_right_eq k m
      have hcast : ((k.choose (m + 1) * (m + 1) : ℕ) : ℝ) = ((k.choose m * (k - m) : ℕ) : ℝ) := by
        exact_mod_cast (by linarith : k.choose (m + 1) * (m + 1) = k.choose m * (k - m))
      push_cast [Nat.cast_sub (le_of_lt hmk)] at hcast
      linarith
    have hm1_gt : ((k : ℝ) + 1) * p_c < (m : ℝ) + 1 := by
      calc ((k : ℝ) + 1) * p_c < (jstar : ℝ) + 1 := Nat.lt_floor_add_one _
        _ ≤ (m : ℝ) + 1 := by exact_mod_cast (Nat.add_le_add_right hm 1)
    have hrat : ((k : ℝ) - (m : ℝ)) * p_c ≤ ((m : ℝ) + 1) * q_c := by
      unfold q_c; nlinarith
    have hpowq : q_c ^ (k - m) = q_c ^ (k - (m + 1)) * q_c := by
      rw [← pow_succ]; congr 1; omega
    have hpowp : p_c ^ (m + 1) = p_c ^ m * p_c := pow_succ p_c m
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [hpowq, hpowp]
    have hgoal : ((k.choose (m + 1) : ℝ) * (p_c ^ m * p_c) * q_c ^ (k - (m + 1))) * ((m : ℝ) + 1) ≤
        ((k.choose m : ℝ) * p_c ^ m * (q_c ^ (k - (m + 1)) * q_c)) * ((m : ℝ) + 1) := by
      calc
        ((k.choose (m + 1) : ℝ) * (p_c ^ m * p_c) * q_c ^ (k - (m + 1))) * ((m : ℝ) + 1)
          = ((k.choose (m + 1) : ℝ) * ((m : ℝ) + 1)) * p_c ^ m * p_c * q_c ^ (k - (m + 1)) := by ring
        _ = ((k.choose m : ℝ) * ((k : ℝ) - (m : ℝ))) * p_c ^ m * p_c * q_c ^ (k - (m + 1)) := by
            rw [hchoose]
        _ = (k.choose m : ℝ) * p_c ^ m * q_c ^ (k - (m + 1)) * (((k : ℝ) - (m : ℝ)) * p_c) := by ring
        _ ≤ (k.choose m : ℝ) * p_c ^ m * q_c ^ (k - (m + 1)) * (((m : ℝ) + 1) * q_c) := by
            apply mul_le_mul_of_nonneg_left hrat; positivity
        _ = ((k.choose m : ℝ) * p_c ^ m * (q_c ^ (k - (m + 1)) * q_c)) * ((m : ℝ) + 1) := by ring
    exact le_of_mul_le_mul_right hgoal hm1_pos
  rcases le_total j jstar with hle | hge
  · have hup : ∀ d : ℕ, j + d ≤ jstar →
        (k.choose j : ℝ) * p_c ^ j * q_c ^ (k - j) ≤
          (k.choose (j + d) : ℝ) * p_c ^ (j + d) * q_c ^ (k - (j + d)) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        exact le_trans (ih (by omega)) (hstep_up (j + d) (by omega))
    have := hup (jstar - j) (by omega)
    rwa [Nat.add_sub_of_le hle] at this
  · have hdn : ∀ d : ℕ, jstar + d ≤ k →
        (k.choose (jstar + d) : ℝ) * p_c ^ (jstar + d) * q_c ^ (k - (jstar + d)) ≤
          (k.choose jstar : ℝ) * p_c ^ jstar * q_c ^ (k - jstar) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        exact le_trans (hstep_down (jstar + d) (by omega) (by omega)) (ih (by omega))
    have := hdn (j - jstar) (by omega)
    rwa [Nat.add_sub_of_le hge] at this

/-- Certifier helper for small `k ∈ {1, ..., 19}` in Theorem 5. -/
private lemma binom_small_k_cert (k j c : ℕ) (hk : 1 ≤ k) (hc : k.choose j = c)
    (hj1 : (j : ℝ) ≤ ((k : ℝ) + 1) * (41 / 65 : ℝ))
    (hj2 : ((k : ℝ) + 1) * (53 / 84 : ℝ) < (j : ℝ) + 1)
    (hsq : ((c : ℝ) * (53 / 84 : ℝ) ^ j * (24 / 65 : ℝ) ^ (k - j)) ^ 2 * (k : ℝ) ≤
      (17 / 20 : ℝ) ^ 2) :
    ∀ m ≤ k, (k.choose m : ℝ) * p_c ^ m * q_c ^ (k - m) ≤ (17 / 20 : ℝ) / Real.sqrt (k : ℝ) := by
  intro m hm
  have hp_pos : 0 < p_c := lt_trans (by norm_num) p_c_bounds.1
  have hq_pos : 0 < q_c := lt_trans (by norm_num) q_c_bounds.1
  have hjstar_eq : ⌊((k : ℝ) + 1) * p_c⌋₊ = j := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · calc (j : ℝ) ≤ ((k : ℝ) + 1) * (41 / 65 : ℝ) := hj1
        _ ≤ ((k : ℝ) + 1) * p_c := by nlinarith [p_c_bounds.1]
    · calc ((k : ℝ) + 1) * p_c ≤ ((k : ℝ) + 1) * (53 / 84 : ℝ) := by nlinarith [p_c_bounds.2]
        _ < (j : ℝ) + 1 := hj2
  have hmode := binom_le_mode k m hm
  rw [hjstar_eq] at hmode
  have hub : (k.choose j : ℝ) * p_c ^ j * q_c ^ (k - j) ≤
      (c : ℝ) * (53 / 84 : ℝ) ^ j * (24 / 65 : ℝ) ^ (k - j) := by
    rw [hc]
    have hp_pow : p_c ^ j ≤ (53 / 84 : ℝ) ^ j :=
      pow_le_pow_left₀ hp_pos.le p_c_bounds.2.le j
    have hq_pow : q_c ^ (k - j) ≤ (24 / 65 : ℝ) ^ (k - j) :=
      pow_le_pow_left₀ hq_pos.le q_c_bounds.2.le (k - j)
    have h1 : (c : ℝ) * p_c ^ j ≤ (c : ℝ) * (53 / 84 : ℝ) ^ j :=
      mul_le_mul_of_nonneg_left hp_pow (by positivity)
    exact mul_le_mul h1 hq_pow (by positivity) (by positivity)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hle_rhs : (c : ℝ) * (53 / 84 : ℝ) ^ j * (24 / 65 : ℝ) ^ (k - j) ≤
      (17 / 20 : ℝ) / Real.sqrt (k : ℝ) := by
    rw [le_div_iff₀ hrt_pos]
    have hnn : 0 ≤ (c : ℝ) * (53 / 84 : ℝ) ^ j * (24 / 65 : ℝ) ^ (k - j) *
        Real.sqrt (k : ℝ) := by positivity
    have hsq' : ((c : ℝ) * (53 / 84 : ℝ) ^ j * (24 / 65 : ℝ) ^ (k - j) *
        Real.sqrt (k : ℝ)) ^ 2 ≤ (17 / 20 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hk_pos.le]
      exact hsq
    have h := sq_le_sq.mp hsq'
    rw [abs_of_nonneg hnn, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 20)] at h
    exact h
  exact le_trans hmode (le_trans hub hle_rhs)

/-- **Theorem 5 (Wave 267C — Elementary Robbins–Stirling + Gibbs Binomial Mode Point Bound).**
For EVERY `k ≥ 1` and EVERY `j ≤ k`,
`(k.choose j : ℝ) * p_c^j * q_c^(k - j) ≤ (17 / 20) / Real.sqrt k`. -/
theorem theorem_binomial_mode_point_bound (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k) :
    (k.choose j : ℝ) * p_c ^ j * q_c ^ (k - j) ≤ (17 / 20 : ℝ) / Real.sqrt (k : ℝ) := by
  by_cases hsmall : k ≤ 19
  · interval_cases k
    · exact binom_small_k_cert 1 1 1 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) j hj
    · exact binom_small_k_cert 2 1 2 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) j hj
    · exact binom_small_k_cert 3 2 3 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) j hj
    · exact binom_small_k_cert 4 3 4 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) j hj
    · exact binom_small_k_cert 5 3 10 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) j hj
    · exact binom_small_k_cert 6 4 15 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) j hj
    · exact binom_small_k_cert 7 5 21 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) j hj
    · exact binom_small_k_cert 8 5 56 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) j hj
    · exact binom_small_k_cert 9 6 84 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) j hj
    · exact binom_small_k_cert 10 6 210 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) j hj
    · exact binom_small_k_cert 11 7 330 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) j hj
    · exact binom_small_k_cert 12 8 495 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) j hj
    · exact binom_small_k_cert 13 8 1287 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) j hj
    · exact binom_small_k_cert 14 9 2002 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) j hj
    · exact binom_small_k_cert 15 10 3003 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) j hj
    · exact binom_small_k_cert 16 10 8008 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) j hj
    · exact binom_small_k_cert 17 11 12376 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) j hj
    · exact binom_small_k_cert 18 11 31824 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) j hj
    · exact binom_small_k_cert 19 12 50388 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) j hj
  · -- Analytic Robbins–Stirling + Gibbs bound for `k ≥ 20`.
    have hk20 : 20 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk20_r : (20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk20
    have hp_pos : 0 < p_c := lt_trans (by norm_num) p_c_bounds.1
    have hq_pos : 0 < q_c := lt_trans (by norm_num) q_c_bounds.1
    set m := ⌊((k : ℝ) + 1) * p_c⌋₊
    have hm_le_r : (m : ℝ) ≤ ((k : ℝ) + 1) * p_c := Nat.floor_le (by positivity)
    have hm_gt_r : ((k : ℝ) + 1) * p_c - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one (((k : ℝ) + 1) * p_c)]
    have hm_ge1 : 1 ≤ m := by
      have : (1 : ℝ) < (m : ℝ) := by nlinarith [p_c_bounds.1]
      exact_mod_cast (by linarith : (1 : ℝ) ≤ (m : ℝ))
    have hm_lt_k : m < k := by
      have : (m : ℝ) < (k : ℝ) := by nlinarith [p_c_bounds.2]
      exact_mod_cast this
    have hkm_ge1 : 1 ≤ k - m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge1
    have hkm_pos : (0 : ℝ) < ((k - m : ℕ) : ℝ) := by exact_mod_cast hkm_ge1
    have hkm_eq : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub (le_of_lt hm_lt_k)
    -- Bound by mode `m`.
    refine le_trans (binom_le_mode k j hj) ?_
    -- Robbins upper bound on `k!`, Stirling lower bounds on `m!` and `(k - m)!`.
    have hk_ub := factorial_le_stirling_robbins k (by omega)
    have hm_lb := Stirling.le_factorial_stirling m
    have hkm_lb := Stirling.le_factorial_stirling (k - m)
    have hchoose_eq : (k.choose m : ℝ) = (k.factorial : ℝ) / ((m.factorial : ℝ) * ((k - m).factorial : ℝ)) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (le_of_lt hm_lt_k)
      have hcast : ((k.choose m : ℕ) : ℝ) * ((m.factorial : ℕ) : ℝ) * (((k - m).factorial : ℕ) : ℝ) =
          (k.factorial : ℝ) := by exact_mod_cast hnat
      have hden_ne : (m.factorial : ℝ) * ((k - m).factorial : ℝ) ≠ 0 := by positivity
      rw [eq_div_iff hden_ne]; linarith
    -- Gibbs inequality: `(k * p_c / m)^m * (k * q_c / (k - m))^(k - m) ≤ 1`.
    have hgibbs : ((k : ℝ) * p_c / (m : ℝ)) ^ m * ((k : ℝ) * q_c / ((k - m : ℕ) : ℝ)) ^ (k - m) ≤ 1 := by
      have hlog1 := Real.log_le_sub_one_of_pos (show 0 < (k : ℝ) * p_c / (m : ℝ) by positivity)
      have hlog2 := Real.log_le_sub_one_of_pos (show 0 < (k : ℝ) * q_c / ((k - m : ℕ) : ℝ) by positivity)
      have hsum_le :
          (m : ℝ) * Real.log ((k : ℝ) * p_c / (m : ℝ)) +
          ((k - m : ℕ) : ℝ) * Real.log ((k : ℝ) * q_c / ((k - m : ℕ) : ℝ)) ≤ 0 := by
        have h1 : (m : ℝ) * ((k : ℝ) * p_c / (m : ℝ) - 1) = (k : ℝ) * p_c - (m : ℝ) := by
          field_simp [hm_pos.ne']
        have h2 : ((k - m : ℕ) : ℝ) * ((k : ℝ) * q_c / ((k - m : ℕ) : ℝ) - 1) =
            (k : ℝ) * q_c - ((k - m : ℕ) : ℝ) := by
          field_simp [hkm_pos.ne']
        have h3 : (m : ℝ) * Real.log ((k : ℝ) * p_c / (m : ℝ)) ≤ (k : ℝ) * p_c - (m : ℝ) := by
          rw [← h1]; exact mul_le_mul_of_nonneg_left hlog1 hm_pos.le
        have h4 : ((k - m : ℕ) : ℝ) * Real.log ((k : ℝ) * q_c / ((k - m : ℕ) : ℝ)) ≤
            (k : ℝ) * q_c - ((k - m : ℕ) : ℝ) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left hlog2 hkm_pos.le
        have hsum_rhs : ((k : ℝ) * p_c - (m : ℝ)) + ((k : ℝ) * q_c - ((k - m : ℕ) : ℝ)) = 0 := by
          rw [hkm_eq]; unfold q_c; ring
        linarith
      have hlog_prod : Real.log (((k : ℝ) * p_c / (m : ℝ)) ^ m *
            ((k : ℝ) * q_c / ((k - m : ℕ) : ℝ)) ^ (k - m)) ≤ Real.log 1 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_one]
        exact hsum_le
      exact (Real.log_le_log_iff (by positivity) (by norm_num)).mp hlog_prod
    -- Combine Stirling + Gibbs to bound `choose k m * p_c^m * q_c^(k - m)`.
    have hstirl :
        (k.choose m : ℝ) * p_c ^ m * q_c ^ (k - m) ≤
          Real.exp (1 / (12 * (k : ℝ))) * Real.sqrt (2 * Real.pi * (k : ℝ)) /
            (Real.sqrt (2 * Real.pi * (m : ℝ)) * Real.sqrt (2 * Real.pi * ((k - m : ℕ) : ℝ))) := by
      have he_pow : ((k : ℝ) / Real.exp 1) ^ k * p_c ^ m * q_c ^ (k - m) /
          (((m : ℝ) / Real.exp 1) ^ m * (((k - m : ℕ) : ℝ) / Real.exp 1) ^ (k - m)) =
          ((k : ℝ) * p_c / (m : ℝ)) ^ m * ((k : ℝ) * q_c / ((k - m : ℕ) : ℝ)) ^ (k - m) := by
        have hk_split : ((k : ℝ) / Real.exp 1) ^ k =
            ((k : ℝ) / Real.exp 1) ^ m * ((k : ℝ) / Real.exp 1) ^ (k - m) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hm_lt_k)]
        rw [hk_split]
        have hA : ((k : ℝ) / Real.exp 1) ^ m * p_c ^ m / ((m : ℝ) / Real.exp 1) ^ m =
            ((k : ℝ) * p_c / (m : ℝ)) ^ m := by
          rw [← mul_pow, ← div_pow]
          congr 1; field_simp [(Real.exp_pos 1).ne', hm_pos.ne']
        have hB : ((k : ℝ) / Real.exp 1) ^ (k - m) * q_c ^ (k - m) /
            (((k - m : ℕ) : ℝ) / Real.exp 1) ^ (k - m) =
            ((k : ℝ) * q_c / ((k - m : ℕ) : ℝ)) ^ (k - m) := by
          rw [← mul_pow, ← div_pow]
          congr 1; field_simp [(Real.exp_pos 1).ne', hkm_pos.ne']
        calc
          ((k : ℝ) / Real.exp 1) ^ m * ((k : ℝ) / Real.exp 1) ^ (k - m) * p_c ^ m * q_c ^ (k - m) /
              (((m : ℝ) / Real.exp 1) ^ m * (((k - m : ℕ) : ℝ) / Real.exp 1) ^ (k - m))
            = (((k : ℝ) / Real.exp 1) ^ m * p_c ^ m / ((m : ℝ) / Real.exp 1) ^ m) *
              (((k : ℝ) / Real.exp 1) ^ (k - m) * q_c ^ (k - m) /
                (((k - m : ℕ) : ℝ) / Real.exp 1) ^ (k - m)) := by ring
          _ = ((k : ℝ) * p_c / (m : ℝ)) ^ m * ((k : ℝ) * q_c / ((k - m : ℕ) : ℝ)) ^ (k - m) := by
              rw [hA, hB]
      have hden_lb :
          (Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) *
          (Real.sqrt (2 * Real.pi * ((k - m : ℕ) : ℝ)) * (((k - m : ℕ) : ℝ) / Real.exp 1) ^ (k - m)) ≤
          (m.factorial : ℝ) * ((k - m).factorial : ℝ) :=
        mul_le_mul hm_lb hkm_lb (by positivity) (by positivity)
      rw [hchoose_eq]
      calc
        (k.factorial : ℝ) / ((m.factorial : ℝ) * ((k - m).factorial : ℝ)) * p_c ^ m * q_c ^ (k - m)
          ≤ (Real.exp (1 / (12 * (k : ℝ))) * Real.sqrt (2 * Real.pi * (k : ℝ)) *
                ((k : ℝ) / Real.exp 1) ^ k) /
              ((Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) *
                (Real.sqrt (2 * Real.pi * ((k - m : ℕ) : ℝ)) *
                  (((k - m : ℕ) : ℝ) / Real.exp 1) ^ (k - m))) * p_c ^ m * q_c ^ (k - m) := by
            apply mul_le_mul_of_nonneg_right
            · apply mul_le_mul_of_nonneg_right
              · exact div_le_div₀ (by positivity) hk_ub (by positivity) hden_lb
              · positivity
            · positivity
        _ = (Real.exp (1 / (12 * (k : ℝ))) * Real.sqrt (2 * Real.pi * (k : ℝ)) /
              (Real.sqrt (2 * Real.pi * (m : ℝ)) * Real.sqrt (2 * Real.pi * ((k - m : ℕ) : ℝ)))) *
            (((k : ℝ) / Real.exp 1) ^ k * p_c ^ m * q_c ^ (k - m) /
              (((m : ℝ) / Real.exp 1) ^ m * (((k - m : ℕ) : ℝ) / Real.exp 1) ^ (k - m))) := by
            ring
        _ = (Real.exp (1 / (12 * (k : ℝ))) * Real.sqrt (2 * Real.pi * (k : ℝ)) /
              (Real.sqrt (2 * Real.pi * (m : ℝ)) * Real.sqrt (2 * Real.pi * ((k - m : ℕ) : ℝ)))) *
            (((k : ℝ) * p_c / (m : ℝ)) ^ m * ((k : ℝ) * q_c / ((k - m : ℕ) : ℝ)) ^ (k - m)) := by
            rw [he_pow]
        _ ≤ (Real.exp (1 / (12 * (k : ℝ))) * Real.sqrt (2 * Real.pi * (k : ℝ)) /
              (Real.sqrt (2 * Real.pi * (m : ℝ)) * Real.sqrt (2 * Real.pi * ((k - m : ℕ) : ℝ)))) * 1 := by
            apply mul_le_mul_of_nonneg_left hgibbs; positivity
        _ = _ := mul_one _
    -- Numeric bound on the Stirling prefactor for `k ≥ 20`.
    refine le_trans hstirl ?_
    have hexp_ub : Real.exp (1 / (12 * (k : ℝ))) ≤ (240 / 239 : ℝ) := by
      have h1 : (1 : ℝ) / (12 * (k : ℝ)) ≤ 1 / 240 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h2 : Real.exp (1 / (12 * (k : ℝ))) ≤ Real.exp (1 / 240) := Real.exp_le_exp.mpr h1
      have h3 : (239 / 240 : ℝ) ≤ Real.exp (-(1 / 240 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 240 : ℝ)); linarith
      have h4 : Real.exp (1 / 240) ≤ (240 / 239 : ℝ) := by
        rw [show (1 / 240 : ℝ) = -(-(1 / 240 : ℝ)) by ring, Real.exp_neg]
        rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith
      exact le_trans h2 h4
    -- Lower bound `m * (k - m) ≥ c * k^2` since `m ∈ [k*p_c - q_c, k*p_c + p_c]`.
    have hmk_lb : (223 / 1000 : ℝ) * (k : ℝ) ^ 2 ≤ (m : ℝ) * ((k - m : ℕ) : ℝ) := by
      rw [hkm_eq]
      -- Quadratic `(m)(k - m)` is concave, bounded below by the min at endpoints `k*p_c - q_c` and `k*p_c + p_c`.
      have hlo : (k : ℝ) * p_c - q_c ≤ (m : ℝ) := by unfold q_c; linarith
      have hhi : (m : ℝ) ≤ (k : ℝ) * p_c + p_c := by linarith
      have hprod_ge : min (((k : ℝ) * p_c - q_c) * ((k : ℝ) - ((k : ℝ) * p_c - q_c)))
          (((k : ℝ) * p_c + p_c) * ((k : ℝ) - ((k : ℝ) * p_c + p_c))) ≤ (m : ℝ) * ((k : ℝ) - (m : ℝ)) := by
        -- For any `a ≤ x ≤ b`, `(x - a)(b - x) ≥ 0`, and `x*(k - x)` is concave!
        have h1 : 0 ≤ ((m : ℝ) - ((k : ℝ) * p_c - q_c)) * (((k : ℝ) * p_c + p_c) - (m : ℝ)) :=
          mul_nonneg (by linarith) (by linarith)
        -- Express `m*(k - m)` as convex combination of endpoints plus `(m - a)(b - m)`.
        have hlen : ((k : ℝ) * p_c + p_c) - ((k : ℝ) * p_c - q_c) = 1 := by unfold q_c; ring
        have hlin : (m : ℝ) * ((k : ℝ) - (m : ℝ)) =
            (((k : ℝ) * p_c + p_c) - (m : ℝ)) * (((k : ℝ) * p_c - q_c) * ((k : ℝ) - ((k : ℝ) * p_c - q_c))) +
            ((m : ℝ) - ((k : ℝ) * p_c - q_c)) * (((k : ℝ) * p_c + p_c) * ((k : ℝ) - ((k : ℝ) * p_c + p_c))) +
            ((m : ℝ) - ((k : ℝ) * p_c - q_c)) * (((k : ℝ) * p_c + p_c) - (m : ℝ)) := by
          unfold q_c; ring
        have hcoef1 : 0 ≤ ((k : ℝ) * p_c + p_c) - (m : ℝ) := by linarith
        have hcoef2 : 0 ≤ (m : ℝ) - ((k : ℝ) * p_c - q_c) := by linarith
        have hmin1 := min_le_left (((k : ℝ) * p_c - q_c) * ((k : ℝ) - ((k : ℝ) * p_c - q_c)))
            (((k : ℝ) * p_c + p_c) * ((k : ℝ) - ((k : ℝ) * p_c + p_c)))
        have hmin2 := min_le_right (((k : ℝ) * p_c - q_c) * ((k : ℝ) - ((k : ℝ) * p_c - q_c)))
            (((k : ℝ) * p_c + p_c) * ((k : ℝ) - ((k : ℝ) * p_c + p_c)))
        have hsum_c : (((k : ℝ) * p_c + p_c) - (m : ℝ)) + ((m : ℝ) - ((k : ℝ) * p_c - q_c)) = 1 := by
          unfold q_c; ring
        nlinarith
      refine le_trans ?_ hprod_ge
      apply le_min
      · have ⟨hp1, hp2⟩ := p_c_bounds
        have ⟨hq1, hq2⟩ := q_c_bounds
        have hpq : (232 / 1000 : ℝ) ≤ p_c * q_c := by
          unfold q_c; nlinarith
        have hdiff_ge : (0 : ℝ) ≤ p_c - q_c := by linarith
        have h1 : ((k : ℝ) * p_c - q_c) * ((k : ℝ) - ((k : ℝ) * p_c - q_c)) =
            (k : ℝ) ^ 2 * (p_c * q_c) + (k : ℝ) * (q_c * (p_c - q_c)) - q_c ^ 2 := by
          unfold q_c; ring
        have hkq : 0 ≤ (k : ℝ) * (q_c * (p_c - q_c)) := by positivity
        have hqsq : q_c ^ 2 ≤ 1 := by nlinarith
        rw [h1]; nlinarith
      · have ⟨hp1, hp2⟩ := p_c_bounds
        have ⟨hq1, hq2⟩ := q_c_bounds
        have hpq : (2328 / 10000 : ℝ) ≤ p_c * q_c := by
          unfold q_c; nlinarith
        have h1 : ((k : ℝ) * p_c + p_c) * ((k : ℝ) - ((k : ℝ) * p_c + p_c)) =
            (k : ℝ) ^ 2 * (p_c * q_c) - (k : ℝ) * (p_c * (p_c - q_c)) - p_c ^ 2 := by
          unfold q_c; ring
        rw [h1]
        have hp_pq : p_c * (p_c - q_c) ≤ (53 / 84 : ℝ) * (53 / 84 - 31 / 84) := by
          nlinarith
        have hp_sq : p_c ^ 2 ≤ (53 / 84 : ℝ) ^ 2 := by nlinarith
        nlinarith
    -- Simplify the ratio of square roots and finish by squaring!
    have hden_pos : 0 < Real.sqrt (2 * Real.pi * (m : ℝ)) * Real.sqrt (2 * Real.pi * ((k - m : ℕ) : ℝ)) := by
      positivity
    have hsqrt_k_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    rw [div_le_div_iff₀ hden_pos hsqrt_k_pos]
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hlhs_nn : 0 ≤ Real.exp (1 / (12 * (k : ℝ))) * Real.sqrt (2 * Real.pi * (k : ℝ)) * Real.sqrt (k : ℝ) := by
      positivity
    have hrhs_nn : 0 ≤ (17 / 20 : ℝ) * (Real.sqrt (2 * Real.pi * (m : ℝ)) * Real.sqrt (2 * Real.pi * ((k - m : ℕ) : ℝ))) := by
      positivity
    have hsq_ineq :
        (Real.exp (1 / (12 * (k : ℝ))) * Real.sqrt (2 * Real.pi * (k : ℝ)) * Real.sqrt (k : ℝ)) ^ 2 ≤
        ((17 / 20 : ℝ) * (Real.sqrt (2 * Real.pi * (m : ℝ)) * Real.sqrt (2 * Real.pi * ((k - m : ℕ) : ℝ)))) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (by positivity), Real.sq_sqrt hk_pos.le,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hexp_sq : Real.exp (1 / (12 * (k : ℝ))) ^ 2 ≤ (240 / 239 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hexp_ub 2
      have hL : Real.exp (1 / (12 * (k : ℝ))) ^ 2 * (2 * Real.pi * (k : ℝ)) * (k : ℝ) ≤
          (240 / 239 : ℝ) ^ 2 * (2 * Real.pi) * (k : ℝ) ^ 2 := by
        have h1 : Real.exp (1 / (12 * (k : ℝ))) ^ 2 * (2 * Real.pi * (k : ℝ)) * (k : ℝ) =
            Real.exp (1 / (12 * (k : ℝ))) ^ 2 * ((2 * Real.pi) * (k : ℝ) ^ 2) := by ring
        have h2 : (240 / 239 : ℝ) ^ 2 * (2 * Real.pi) * (k : ℝ) ^ 2 =
            (240 / 239 : ℝ) ^ 2 * ((2 * Real.pi) * (k : ℝ) ^ 2) := by ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_right hexp_sq (by positivity)
      have hR : (17 / 20 : ℝ) ^ 2 * (2 * Real.pi * (m : ℝ) * (2 * Real.pi * ((k - m : ℕ) : ℝ))) ≥
          (17 / 20 : ℝ) ^ 2 * (2 * Real.pi) * (2 * 3.1415) * ((223 / 1000 : ℝ) * (k : ℝ) ^ 2) := by
        have h1 : 2 * Real.pi * (m : ℝ) * (2 * Real.pi * ((k - m : ℕ) : ℝ)) =
            (2 * Real.pi) * (2 * Real.pi) * ((m : ℝ) * ((k - m : ℕ) : ℝ)) := by ring
        rw [h1]
        have h2 : (2 * Real.pi) * (2 * 3.1415) ≤ (2 * Real.pi) * (2 * Real.pi) := by
          nlinarith [Real.pi_pos]
        nlinarith [Real.pi_pos, hmk_lb]
      have hconst : (240 / 239 : ℝ) ^ 2 ≤ (17 / 20 : ℝ) ^ 2 * (2 * 3.1415) * (223 / 1000 : ℝ) := by
        norm_num
      have hM : (240 / 239 : ℝ) ^ 2 * (2 * Real.pi) * (k : ℝ) ^ 2 ≤
          (17 / 20 : ℝ) ^ 2 * (2 * Real.pi) * (2 * 3.1415) * ((223 / 1000 : ℝ) * (k : ℝ) ^ 2) := by
        have hpos_fac : 0 ≤ (2 * Real.pi) * (k : ℝ) ^ 2 := by positivity
        calc
          (240 / 239 : ℝ) ^ 2 * (2 * Real.pi) * (k : ℝ) ^ 2
            = (240 / 239 : ℝ) ^ 2 * ((2 * Real.pi) * (k : ℝ) ^ 2) := by ring
          _ ≤ ((17 / 20 : ℝ) ^ 2 * (2 * 3.1415) * (223 / 1000 : ℝ)) * ((2 * Real.pi) * (k : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hconst hpos_fac
          _ = (17 / 20 : ℝ) ^ 2 * (2 * Real.pi) * (2 * 3.1415) * ((223 / 1000 : ℝ) * (k : ℝ) ^ 2) := by
              ring
      linarith
    have habs := sq_le_sq.mp hsq_ineq
    rw [abs_of_nonneg hlhs_nn, abs_of_nonneg hrhs_nn] at habs
    exact habs

/-! ### Finite-Cube Bernoulli Helpers & Theorem 6 (Optional Stopping + Triangle Bootstrap) -/

private lemma countTrue_le {n : ℕ} (Z : Fin n → Bool) : countTrue Z ≤ n := by
  unfold countTrue
  exact le_trans (Finset.card_filter_le _ _) (by simp)

private lemma countTruePrefix_eq_countTrue {n : ℕ} (Z : Fin n → Bool) :
    countTruePrefix Z n = countTrue Z := by
  unfold countTruePrefix countTrue
  congr 1; ext i; simp

private lemma bernWeight_nonneg {n : ℕ} (Z : Fin n → Bool) : 0 ≤ bernWeight p_c Z := by
  have hp : 0 < p_c := lt_trans (by norm_num) p_c_bounds.1
  have hq : 0 < 1 - p_c := lt_trans (by norm_num) q_c_bounds.1
  unfold bernWeight; positivity

/-- Equivalence splitting `Fin (n + 1) → Bool` into `(Fin n → Bool) × Bool` via `Fin.snoc`. -/
private def finSuccBoolEquiv (n : ℕ) : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun Z := (Fin.init Z, Z (Fin.last n))
  left_inv p := by
    ext i
    · simp [Fin.init, Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  right_inv Z := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last]
    · intro j; simp [Fin.init, Fin.snoc_castSucc]

private lemma countTrue_snoc {n : ℕ} (Z : Fin n → Bool) (b : Bool) :
    countTrue (Fin.snoc (α := fun _ => Bool) Z b) = countTrue Z + if b then 1 else 0 := by
  unfold countTrue
  have hsplit : Finset.univ.filter (fun i : Fin (n + 1) => Fin.snoc (α := fun _ => Bool) Z b i = true) =
      (Finset.univ.filter (fun j : Fin n => Z j = true)).image Fin.castSucc ∪
      (if b then {Fin.last n} else ∅) := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · cases b <;> simp [Fin.snoc_last, Fin.castSucc_ne_last]
    · intro j
      cases b <;> simp [Fin.snoc_castSucc, Fin.castSucc_ne_last]
  have hdisj : Disjoint ((Finset.univ.filter (fun j : Fin n => Z j = true)).image Fin.castSucc)
      (if b then ({Fin.last n} : Finset (Fin (n + 1))) else ∅) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rcases Finset.mem_image.mp hi1 with ⟨j, _, rfl⟩
    cases b
    · simp at hi2
    · exact Fin.castSucc_ne_last j (Finset.mem_singleton.mp hi2)
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
  cases b <;> simp

private lemma countTruePrefix_snoc_le {n : ℕ} (Z : Fin n → Bool) (b : Bool) (t : ℕ) (ht : t ≤ n) :
    countTruePrefix (Fin.snoc (α := fun _ => Bool) Z b) t = countTruePrefix Z t := by
  unfold countTruePrefix
  have hmap : Finset.univ.filter (fun i : Fin (n + 1) => i.val < t ∧ Fin.snoc (α := fun _ => Bool) Z b i = true) =
      (Finset.univ.filter (fun j : Fin n => j.val < t ∧ Z j = true)).image Fin.castSucc := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and, Finset.mem_image,
        Fin.castSucc_ne_last, and_false, exists_false, iff_false, not_and]
      intro hlt; omega
    · intro j
      simp [Fin.snoc_castSucc]
  rw [hmap, Finset.card_image_of_injective _ (Fin.castSucc_injective n)]

private lemma bernWeight_snoc {n : ℕ} (p : ℝ) (Z : Fin n → Bool) (b : Bool) :
    bernWeight p (Fin.snoc (α := fun _ => Bool) Z b) = bernWeight p Z * (if b then p else 1 - p) := by
  unfold bernWeight
  rw [countTrue_snoc]
  have hle := countTrue_le Z
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [show n + 1 - countTrue Z = (n - countTrue Z) + 1 by omega, pow_succ]; ring
  · simp only [↓reduceIte, show n + 1 - (countTrue Z + 1) = n - countTrue Z by omega, pow_succ]; ring

private lemma sum_bernWeight_eq_one (n : ℕ) (p : ℝ) :
    ∑ Z : Fin n → Bool, bernWeight p Z = 1 := by
  induction n with
  | zero =>
    unfold bernWeight countTrue
    simp
  | succ m ih =>
    rw [← Equiv.sum_comp (finSuccBoolEquiv m)]
    simp only [finSuccBoolEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool]
    have hpair : ∀ Z : Fin m → Bool,
        bernWeight p (Fin.snoc Z true) + bernWeight p (Fin.snoc Z false) = bernWeight p Z := by
      intro Z
      rw [bernWeight_snoc, bernWeight_snoc]
      simp; ring
    simp_rw [hpair]
    exact ih

private lemma sum_bernWeight_filter_countTrue (n j : ℕ) (_hj : j ≤ n) (p : ℝ) :
    ∑ Z ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun Z => countTrue Z = j),
      bernWeight p Z = (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
  have hconst : ∀ Z ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun Z => countTrue Z = j),
      bernWeight p Z = p ^ j * (1 - p) ^ (n - j) := by
    intro Z hZ
    unfold bernWeight
    rw [(Finset.mem_filter.mp hZ).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  congr 1
  -- Bijection between `{Z : Fin n → Bool | countTrue Z = j}` and `Finset.powersetCard j Finset.univ`.
  have hcard : ((Finset.univ : Finset (Fin n → Bool)).filter (fun Z => countTrue Z = j)).card =
      n.choose j := by
    have hbij : ((Finset.univ : Finset (Fin n → Bool)).filter (fun Z => countTrue Z = j)).card =
        (Finset.powersetCard j (Finset.univ : Finset (Fin n))).card := by
      refine Finset.card_bij (fun Z _ => Finset.univ.filter (fun i : Fin n => Z i = true))
        (fun Z hZ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hZ).2⟩)
        (fun Z₁ _ Z₂ _ heq => by
          ext i
          have hmem : i ∈ Finset.univ.filter (fun k : Fin n => Z₁ k = true) ↔
              i ∈ Finset.univ.filter (fun k : Fin n => Z₂ k = true) := by rw [heq]
          simpa using hmem)
        (fun S hS => ⟨fun i => decide (i ∈ S), ?_, ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have : Finset.univ.filter (fun i : Fin n => decide (i ∈ S) = true) = S := by
          ext i; simp
        unfold countTrue; rw [this]
        exact (Finset.mem_powersetCard.mp hS).2
      · ext i; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast hcard

/-- Stopped martingale process for `survMinus`, defined recursively via `Fin.init`. -/
private noncomputable def stoppedU_minus : ∀ n : ℕ, (Fin n → Bool) → ℝ
  | 0, _ => 0
  | n + 1, Z =>
    if survMinus n (Fin.init Z) then
      (countTrue Z : ℝ) - p_c * ((n : ℝ) + 1)
    else
      stoppedU_minus n (Fin.init Z)

/-- Stopped martingale process for `survPlus h`, defined recursively via `Fin.init`. -/
private noncomputable def stoppedU_plus (h : ℝ) : ∀ n : ℕ, (Fin n → Bool) → ℝ
  | 0, _ => p_c * h
  | n + 1, Z =>
    if survPlus h n (Fin.init Z) then
      p_c * h - ((countTrue Z : ℝ) - p_c * ((n : ℝ) + 1))
    else
      stoppedU_plus h n (Fin.init Z)

private lemma stoppedU_minus_eq_of_surv (n : ℕ) (Z : Fin n → Bool) (hsurv : survMinus n Z) :
    stoppedU_minus n Z = (countTrue Z : ℝ) - p_c * (n : ℝ) := by
  cases n with
  | zero =>
    unfold stoppedU_minus countTrue; simp
  | succ m =>
    have hinit : survMinus m (Fin.init Z) := by
      intro t
      have ht := hsurv t.castSucc
      have hpre : countTruePrefix (Fin.init Z) (t.val + 1) = countTruePrefix Z (t.val + 1) := by
        have hsnoc : Fin.snoc (Fin.init Z) (Z (Fin.last m)) = Z := by
          ext i; refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j => by simp [Fin.init, Fin.snoc_castSucc]) i
        conv_rhs => rw [← hsnoc]
        rw [countTruePrefix_snoc_le _ _ _ (by omega)]
      simpa [hpre] using ht
    simp [stoppedU_minus, hinit]

private lemma stoppedU_minus_ge_neg_pc (n : ℕ) (Z : Fin n → Bool) :
    -p_c ≤ stoppedU_minus n Z := by
  induction n with
  | zero =>
    unfold stoppedU_minus
    linarith [p_c_bounds.1]
  | succ m ih =>
    unfold stoppedU_minus
    split_ifs with hinit
    · have hU_ge0 : (0 : ℝ) ≤ (countTrue (Fin.init Z) : ℝ) - p_c * (m : ℝ) := by
        cases m with
        | zero => unfold countTrue; simp
        | succ m' =>
          have ht := hinit (Fin.last m')
          have hpre : countTruePrefix (Fin.init Z) (m' + 1) = countTrue (Fin.init Z) :=
            countTruePrefix_eq_countTrue (Fin.init Z)
          simp only [Fin.val_last, hpre] at ht
          push_cast; linarith
      have hsnoc : Fin.snoc (Fin.init Z) (Z (Fin.last m)) = Z := by
        ext i; refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j => by simp [Fin.init, Fin.snoc_castSucc]) i
      have hcnt : countTrue Z = countTrue (Fin.init Z) + if Z (Fin.last m) then 1 else 0 := by
        conv_lhs => rw [← hsnoc]
        exact countTrue_snoc (Fin.init Z) (Z (Fin.last m))
      rw [hcnt]
      cases Z (Fin.last m) <;> simp <;> linarith
    · exact ih (Fin.init Z)

private lemma sum_stoppedU_minus_eq_zero (n : ℕ) :
    ∑ Z : Fin n → Bool, stoppedU_minus n Z * bernWeight p_c Z = 0 := by
  induction n with
  | zero => simp [stoppedU_minus]
  | succ m ih =>
    rw [← Equiv.sum_comp (finSuccBoolEquiv m)]
    simp only [finSuccBoolEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool]
    have hpair : ∀ Z : Fin m → Bool,
        stoppedU_minus (m + 1) (Fin.snoc Z true) * bernWeight p_c (Fin.snoc Z true) +
        stoppedU_minus (m + 1) (Fin.snoc Z false) * bernWeight p_c (Fin.snoc Z false) =
        stoppedU_minus m Z * bernWeight p_c Z := by
      intro Z
      have hinit_t : Fin.init (Fin.snoc (α := fun _ => Bool) Z true) = Z := by ext i; simp [Fin.init, Fin.snoc_castSucc]
      have hinit_f : Fin.init (Fin.snoc (α := fun _ => Bool) Z false) = Z := by ext i; simp [Fin.init, Fin.snoc_castSucc]
      conv_lhs => unfold stoppedU_minus
      rw [hinit_t, hinit_f, bernWeight_snoc, bernWeight_snoc, countTrue_snoc, countTrue_snoc]
      simp only [↓reduceIte, Bool.false_eq_true, add_zero]
      split_ifs with hsurv
      · rw [stoppedU_minus_eq_of_surv m Z hsurv]
        push_cast; ring
      · ring
    simp_rw [hpair]
    exact ih

private lemma stoppedU_plus_eq_of_surv (h : ℝ) (n : ℕ) (Z : Fin n → Bool) (hsurv : survPlus h n Z) :
    stoppedU_plus h n Z = p_c * h - ((countTrue Z : ℝ) - p_c * (n : ℝ)) := by
  cases n with
  | zero =>
    unfold stoppedU_plus countTrue; simp
  | succ m =>
    have hinit : survPlus h m (Fin.init Z) := by
      intro t
      have ht := hsurv t.castSucc
      have hpre : countTruePrefix (Fin.init Z) (t.val + 1) = countTruePrefix Z (t.val + 1) := by
        have hsnoc : Fin.snoc (Fin.init Z) (Z (Fin.last m)) = Z := by
          ext i; refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j => by simp [Fin.init, Fin.snoc_castSucc]) i
        conv_rhs => rw [← hsnoc]
        rw [countTruePrefix_snoc_le _ _ _ (by omega)]
      simpa [hpre] using ht
    simp [stoppedU_plus, hinit]

private lemma stoppedU_plus_ge_neg_qc (h : ℝ) (hh : 0 ≤ h) (n : ℕ) (Z : Fin n → Bool) :
    -q_c ≤ stoppedU_plus h n Z := by
  induction n with
  | zero =>
    unfold stoppedU_plus
    have hp : 0 < p_c := lt_trans (by norm_num) p_c_bounds.1
    have hq : 0 < q_c := lt_trans (by norm_num) q_c_bounds.1
    nlinarith
  | succ m ih =>
    unfold stoppedU_plus
    split_ifs with hinit
    · have hY_ge0 : (0 : ℝ) ≤ p_c * h - ((countTrue (Fin.init Z) : ℝ) - p_c * (m : ℝ)) := by
        cases m with
        | zero =>
          unfold countTrue; simp
          have hp : 0 < p_c := lt_trans (by norm_num) p_c_bounds.1
          nlinarith
        | succ m' =>
          have ht := hinit (Fin.last m')
          have hpre : countTruePrefix (Fin.init Z) (m' + 1) = countTrue (Fin.init Z) :=
            countTruePrefix_eq_countTrue (Fin.init Z)
          simp only [Fin.val_last, hpre] at ht
          push_cast; linarith
      have hsnoc : Fin.snoc (Fin.init Z) (Z (Fin.last m)) = Z := by
        ext i; refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j => by simp [Fin.init, Fin.snoc_castSucc]) i
      have hcnt : countTrue Z = countTrue (Fin.init Z) + if Z (Fin.last m) then 1 else 0 := by
        conv_lhs => rw [← hsnoc]
        exact countTrue_snoc (Fin.init Z) (Z (Fin.last m))
      rw [hcnt]
      unfold q_c
      cases Z (Fin.last m) <;> simp <;> linarith [p_c_bounds.1, q_c_bounds.1]
    · exact ih (Fin.init Z)

private lemma sum_stoppedU_plus_eq (h : ℝ) (n : ℕ) :
    ∑ Z : Fin n → Bool, stoppedU_plus h n Z * bernWeight p_c Z = p_c * h := by
  induction n with
  | zero =>
    simp [stoppedU_plus, bernWeight, countTrue]
  | succ m ih =>
    rw [← Equiv.sum_comp (finSuccBoolEquiv m)]
    simp only [finSuccBoolEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool]
    have hpair : ∀ Z : Fin m → Bool,
        stoppedU_plus h (m + 1) (Fin.snoc Z true) * bernWeight p_c (Fin.snoc Z true) +
        stoppedU_plus h (m + 1) (Fin.snoc Z false) * bernWeight p_c (Fin.snoc Z false) =
        stoppedU_plus h m Z * bernWeight p_c Z := by
      intro Z
      have hinit_t : Fin.init (Fin.snoc (α := fun _ => Bool) Z true) = Z := by ext i; simp [Fin.init, Fin.snoc_castSucc]
      have hinit_f : Fin.init (Fin.snoc (α := fun _ => Bool) Z false) = Z := by ext i; simp [Fin.init, Fin.snoc_castSucc]
      conv_lhs => unfold stoppedU_plus
      rw [hinit_t, hinit_f, bernWeight_snoc, bernWeight_snoc, countTrue_snoc, countTrue_snoc]
      simp only [↓reduceIte, Bool.false_eq_true, add_zero]
      split_ifs with hsurv
      · rw [stoppedU_plus_eq_of_surv h m Z hsurv]
        push_cast; ring
      · ring
    simp_rw [hpair]
    exact ih

/-- Split equivalence `(Fin m → Bool) × (Fin r → Bool) ≃ (Fin (m + r) → Bool)`. -/
private def finAddBoolEquiv (m r : ℕ) : (Fin m → Bool) × (Fin r → Bool) ≃ (Fin (m + r) → Bool) where
  toFun p := Fin.append p.1 p.2
  invFun Z := (fun i => Z (Fin.castAdd r i), fun j => Z (Fin.natAdd m j))
  left_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv Z := by
    ext i
    refine Fin.addCases ?_ ?_ i
    · intro a; simp [Fin.append_left]
    · intro b; simp [Fin.append_right]

private lemma countTrue_append {m r : ℕ} (Z₁ : Fin m → Bool) (Z₂ : Fin r → Bool) :
    countTrue (Fin.append Z₁ Z₂) = countTrue Z₁ + countTrue Z₂ := by
  unfold countTrue
  have hsplit : Finset.univ.filter (fun i : Fin (m + r) => Fin.append Z₁ Z₂ i = true) =
      (Finset.univ.filter (fun a : Fin m => Z₁ a = true)).image (Fin.castAdd r) ∪
      (Finset.univ.filter (fun b : Fin r => Z₂ b = true)).image (Fin.natAdd m) := by
    ext i
    refine Fin.addCases ?_ ?_ i
    · intro a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
        Fin.append_left]
      constructor
      · intro h; exact Or.inl ⟨a, h, rfl⟩
      · rintro (⟨a', ha', heq⟩ | ⟨b', _, heq⟩)
        · have : a' = a := Fin.castAdd_injective m r heq; rwa [← this]
        · have := congrArg Fin.val heq; simp at this; omega
    · intro b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
        Fin.append_right]
      constructor
      · intro h; exact Or.inr ⟨b, h, rfl⟩
      · rintro (⟨a', _, heq⟩ | ⟨b', hb', heq⟩)
        · have := congrArg Fin.val heq; simp at this; omega
        · have : b' = b := Fin.natAdd_injective r m heq; rwa [← this]
  have hdisj : Disjoint
      ((Finset.univ.filter (fun a : Fin m => Z₁ a = true)).image (Fin.castAdd r))
      ((Finset.univ.filter (fun b : Fin r => Z₂ b = true)).image (Fin.natAdd m)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rcases Finset.mem_image.mp hi1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hi2 with ⟨b, _, heq⟩
    have := congrArg Fin.val heq; simp at this; omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (Fin.castAdd_injective m r),
      Finset.card_image_of_injective _ (Fin.natAdd_injective r m)]

private lemma countTruePrefix_append_le {m r : ℕ} (Z₁ : Fin m → Bool) (Z₂ : Fin r → Bool)
    (t : ℕ) (ht : t ≤ m) :
    countTruePrefix (Fin.append Z₁ Z₂) t = countTruePrefix Z₁ t := by
  unfold countTruePrefix
  have hmap : Finset.univ.filter (fun i : Fin (m + r) => i.val < t ∧ Fin.append Z₁ Z₂ i = true) =
      (Finset.univ.filter (fun a : Fin m => a.val < t ∧ Z₁ a = true)).image (Fin.castAdd r) := by
    ext i
    refine Fin.addCases ?_ ?_ i
    · intro a; simp [Fin.append_left]
    · intro b
      simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_natAdd, true_and, Finset.mem_image]
      constructor
      · intro hlt; omega
      · rintro ⟨a, _, heq⟩; have := congrArg Fin.val heq; simp at this; omega
  rw [hmap, Finset.card_image_of_injective _ (Fin.castAdd_injective m r)]

private lemma bernWeight_append {m r : ℕ} (p : ℝ) (Z₁ : Fin m → Bool) (Z₂ : Fin r → Bool) :
    bernWeight p (Fin.append Z₁ Z₂) = bernWeight p Z₁ * bernWeight p Z₂ := by
  unfold bernWeight
  rw [countTrue_append]
  have h1 := countTrue_le Z₁
  have h2 := countTrue_le Z₂
  rw [show m + r - (countTrue Z₁ + countTrue Z₂) = (m - countTrue Z₁) + (r - countTrue Z₂) by omega,
      pow_add, pow_add]
  ring

/-- Helper: Triangle-weight discrete sum bound `(1.5)`. -/
private lemma triangle_weight_sum_bound (a α : ℝ) (hα : 0 < α) (S : Finset ℤ)
    (hS : ∀ k ∈ S, 0 < a + (k : ℝ)) :
    ∑ k ∈ S, max (0 : ℝ) (1 - α * (a + (k : ℝ))) ≤ 1 / (2 * α) + 1 / 2 + α / 8 := by
  set k₀ : ℤ := ⌊-a⌋ + 1
  set t₀ : ℝ := a + (k₀ : ℝ)
  have ht₀_pos : 0 < t₀ := by
    dsimp only [t₀, k₀]; push_cast; linarith [Int.lt_floor_add_one (-a)]
  have ht₀_le1 : t₀ ≤ 1 := by
    dsimp only [t₀, k₀]; push_cast; linarith [Int.floor_le (-a)]
  set u : ℝ := 1 / α - t₀
  by_cases hu : u ≤ 0
  · have hzero : ∀ k ∈ S, max (0 : ℝ) (1 - α * (a + (k : ℝ))) = 0 := by
      intro k hk
      have hk_ge : k₀ ≤ k := by
        have hlt : -a < (k : ℝ) := by linarith [hS k hk]
        have : ⌊-a⌋ < k := Int.floor_lt.mpr hlt
        omega
      have hge_t₀ : t₀ ≤ a + (k : ℝ) := by
        have : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
        linarith
      have hle0 : 1 - α * (a + (k : ℝ)) ≤ 0 := by
        have : 1 / α ≤ a + (k : ℝ) := by linarith
        have : 1 ≤ α * (a + (k : ℝ)) := by rwa [div_le_iff₀ hα, mul_comm] at this
        linarith
      exact max_eq_left hle0
    rw [Finset.sum_eq_zero hzero]
    positivity
  · have hu : 0 < u := lt_of_not_ge hu
    set J : ℕ := ⌈u⌉₊
    set η : ℝ := (J : ℝ) - u
    have hη_nn : 0 ≤ η := sub_nonneg.mpr (Nat.le_ceil u)
    have hη_lt1 : η < 1 := by
      have := Nat.ceil_lt_add_one hu.le
      linarith
    -- Every `k ∈ S` with `1 - α*(a + k) > 0` lies in `{k₀ + j | j ∈ Finset.range J}`.
    set T : Finset ℤ := (Finset.range J).image (fun j : ℕ => k₀ + (j : ℤ))
    have hsum_le : ∑ k ∈ S, max (0 : ℝ) (1 - α * (a + (k : ℝ))) ≤
        ∑ k ∈ T, max (0 : ℝ) (1 - α * (a + (k : ℝ))) := by
      have h1 : ∑ k ∈ S, max (0 : ℝ) (1 - α * (a + (k : ℝ))) =
          ∑ k ∈ S.filter (fun k : ℤ => 0 < 1 - α * (a + (k : ℝ))),
            max (0 : ℝ) (1 - α * (a + (k : ℝ))) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro k _ hnot
        simp only [Finset.mem_filter, not_and, not_lt] at hnot
        exact max_eq_left (hnot ‹_›)
      rw [h1]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkS, hpos⟩
        have hk_ge : k₀ ≤ k := by
          have : ⌊-a⌋ < k := Int.floor_lt.mpr (by linarith [hS k hkS])
          omega
        set j : ℕ := Int.toNat (k - k₀)
        have hj_eq : (j : ℤ) = k - k₀ := Int.toNat_of_nonneg (by omega)
        have hj_lt_u : (j : ℝ) < u := by
          have h1 : a + (k : ℝ) < 1 / α := by
            rw [lt_div_iff₀ hα]; linarith
          have h2 : (k : ℝ) - (k₀ : ℝ) = (j : ℝ) := by exact_mod_cast hj_eq.symm
          linarith
        have hj_lt_J : j < J := by
          have : (j : ℝ) < (J : ℝ) := lt_of_lt_of_le hj_lt_u (Nat.le_ceil u)
          exact_mod_cast this
        exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt_J, by omega⟩
      · intro _ _ _; exact le_max_left _ _
    -- Evaluate the sum over `T` explicitly.
    have hinj : Set.InjOn (fun j : ℕ => k₀ + (j : ℤ)) (Finset.range J : Set ℕ) := by
      intro x _ y _ hxy
      have : (x : ℤ) = (y : ℤ) := by linarith
      exact Int.ofNat.inj this
    have hT_eval : ∑ k ∈ T, max (0 : ℝ) (1 - α * (a + (k : ℝ))) =
        α * ((u ^ 2 + u + η * (1 - η)) / 2) := by
      rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
      have hterm : ∀ j ∈ Finset.range J,
          max (0 : ℝ) (1 - α * (a + ((k₀ + (j : ℤ) : ℤ) : ℝ))) = α * (u - (j : ℝ)) := by
        intro j hj
        have hj_lt : j < J := Finset.mem_range.mp hj
        have hj_le : (j : ℝ) ≤ (J : ℝ) - 1 := by
          have : j + 1 ≤ J := hj_lt
          have : (j : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast this
          linarith
        have hval : 1 - α * (a + ((k₀ + (j : ℤ) : ℤ) : ℝ)) = α * (u - (j : ℝ)) := by
          push_cast
          dsimp only [u, t₀]
          field_simp [hα.ne']; ring
        rw [hval, max_eq_right]
        have : 0 ≤ u - (j : ℝ) := by linarith
        exact mul_nonneg hα.le this
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hsum_j : ∑ j ∈ Finset.range J, (j : ℝ) = (J : ℝ) * ((J : ℝ) - 1) / 2 := by
        induction J with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]; push_cast; ring
      rw [hsum_j]
      have hJ : (J : ℝ) = u + η := by dsimp only [η]; ring
      rw [hJ]
      congr 1; ring
    rw [hT_eval] at hsum_le
    refine le_trans hsum_le ?_
    have hη_bound : η * (1 - η) ≤ 1 / 4 := by nlinarith [sq_nonneg (η - 1 / 2)]
    have hu_le : u ≤ 1 / α := by linarith
    have hu_sq : u ^ 2 ≤ (1 / α) ^ 2 := by nlinarith
    have h1 : (u ^ 2 + u + η * (1 - η)) / 2 ≤ ((1 / α) ^ 2 + 1 / α + 1 / 4) / 2 := by linarith
    have h2 : α * ((u ^ 2 + u + η * (1 - η)) / 2) ≤ α * (((1 / α) ^ 2 + 1 / α + 1 / 4) / 2) :=
      mul_le_mul_of_nonneg_left h1 hα.le
    have h3 : α * (((1 / α) ^ 2 + 1 / α + 1 / 4) / 2) = 1 / (2 * α) + 1 / 2 + α / 8 := by
      field_simp [hα.ne']; ring
    linarith

/-- Helper: Sum of `bernWeight p_c` over `{Z : Fin n → Bool | Z ⟨0, _⟩ = true ∧ Z ⟨1, _⟩ = true}` is `p_c^2`. -/
private lemma sum_bernWeight_first_two_true (n : ℕ) (hn2 : 2 ≤ n) :
    ∑ Z ∈ (Finset.univ : Finset (Fin n → Bool)).filter
        (fun Z => Z ⟨0, by omega⟩ = true ∧ Z ⟨1, by omega⟩ = true), bernWeight p_c Z = p_c ^ 2 := by
  obtain ⟨r, rfl⟩ : ∃ r, n = 2 + r := ⟨n - 2, by omega⟩
  have hbij :
      ∑ Z ∈ (Finset.univ : Finset (Fin (2 + r) → Bool)).filter
          (fun Z => Z ⟨0, by omega⟩ = true ∧ Z ⟨1, by omega⟩ = true), bernWeight p_c Z =
      ∑ p ∈ (Finset.univ : Finset ((Fin 2 → Bool) × (Fin r → Bool))).filter
          (fun p => finAddBoolEquiv 2 r p ⟨0, by omega⟩ = true ∧
            finAddBoolEquiv 2 r p ⟨1, by omega⟩ = true),
        bernWeight p_c (finAddBoolEquiv 2 r p) := by
    symm
    exact Finset.sum_bij (fun p _ => finAddBoolEquiv 2 r p)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun a _ b _ hab => (finAddBoolEquiv 2 r).injective hab)
      (fun Z hZ => ⟨(finAddBoolEquiv 2 r).symm Z,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hZ).2⟩,
        Equiv.apply_symm_apply _ _⟩)
      (fun _ _ => rfl)
  rw [hbij]
  have hfilt :
      (Finset.univ : Finset ((Fin 2 → Bool) × (Fin r → Bool))).filter
        (fun p => finAddBoolEquiv 2 r p ⟨0, by omega⟩ = true ∧
          finAddBoolEquiv 2 r p ⟨1, by omega⟩ = true) =
      Finset.image (fun Z₂ : Fin r → Bool => ((fun _ : Fin 2 => true), Z₂)) Finset.univ := by
    ext ⟨Z₁, Z₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq,
      exists_eq_right]
    constructor
    · rintro ⟨h0, h1⟩
      have h0' : Z₁ ⟨0, by omega⟩ = true := by
        have hi : (⟨0, by omega⟩ : Fin (2 + r)) = Fin.castAdd r ⟨0, by omega⟩ := rfl
        change Fin.append Z₁ Z₂ ⟨0, by omega⟩ = true at h0
        rw [hi, Fin.append_left] at h0; exact h0
      have h1' : Z₁ ⟨1, by omega⟩ = true := by
        have hi : (⟨1, by omega⟩ : Fin (2 + r)) = Fin.castAdd r ⟨1, by omega⟩ := rfl
        change Fin.append Z₁ Z₂ ⟨1, by omega⟩ = true at h1
        rw [hi, Fin.append_left] at h1; exact h1
      ext i
      have hi := i.isLt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi0, h0']
      · have hi1 : i = ⟨1, by omega⟩ := Fin.ext heq
        rw [hi1, h1']
    · intro hZ1; subst hZ1
      constructor
      · have hi : (⟨0, by omega⟩ : Fin (2 + r)) = Fin.castAdd r ⟨0, by omega⟩ := rfl
        change Fin.append (fun _ : Fin 2 => true) Z₂ ⟨0, by omega⟩ = true
        rw [hi, Fin.append_left]
      · have hi : (⟨1, by omega⟩ : Fin (2 + r)) = Fin.castAdd r ⟨1, by omega⟩ := rfl
        change Fin.append (fun _ : Fin 2 => true) Z₂ ⟨1, by omega⟩ = true
        rw [hi, Fin.append_left]
  rw [hfilt, Finset.sum_image (fun a _ b _ h => by simpa using h)]
  have hterm : ∀ Z₂ : Fin r → Bool,
      bernWeight p_c (finAddBoolEquiv 2 r (fun _ => true, Z₂)) = p_c ^ 2 * bernWeight p_c Z₂ := by
    intro Z₂
    change bernWeight p_c (Fin.append (fun _ : Fin 2 => true) Z₂) = _
    rw [bernWeight_append]; congr 1
    unfold bernWeight countTrue; simp
  simp_rw [hterm, ← Finset.mul_sum, sum_bernWeight_eq_one, mul_one]

/-- Helper: Sum of `bernWeight p_c` over `{Z : Fin n → Bool | Z ⟨0, _⟩ = false}` is `q_c`. -/
private lemma sum_bernWeight_first_false (n : ℕ) (hn1 : 1 ≤ n) :
    ∑ Z ∈ (Finset.univ : Finset (Fin n → Bool)).filter
        (fun Z => Z ⟨0, by omega⟩ = false), bernWeight p_c Z = q_c := by
  obtain ⟨r, rfl⟩ : ∃ r, n = 1 + r := ⟨n - 1, by omega⟩
  have hbij :
      ∑ Z ∈ (Finset.univ : Finset (Fin (1 + r) → Bool)).filter
          (fun Z => Z ⟨0, by omega⟩ = false), bernWeight p_c Z =
      ∑ p ∈ (Finset.univ : Finset ((Fin 1 → Bool) × (Fin r → Bool))).filter
          (fun p => finAddBoolEquiv 1 r p ⟨0, by omega⟩ = false),
        bernWeight p_c (finAddBoolEquiv 1 r p) := by
    symm
    exact Finset.sum_bij (fun p _ => finAddBoolEquiv 1 r p)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun a _ b _ hab => (finAddBoolEquiv 1 r).injective hab)
      (fun Z hZ => ⟨(finAddBoolEquiv 1 r).symm Z,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hZ).2⟩,
        Equiv.apply_symm_apply _ _⟩)
      (fun _ _ => rfl)
  rw [hbij]
  have hfilt :
      (Finset.univ : Finset ((Fin 1 → Bool) × (Fin r → Bool))).filter
        (fun p => finAddBoolEquiv 1 r p ⟨0, by omega⟩ = false) =
      Finset.image (fun Z₂ : Fin r → Bool => ((fun _ : Fin 1 => false), Z₂)) Finset.univ := by
    ext ⟨Z₁, Z₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq,
      exists_eq_right]
    constructor
    · intro h0
      have h0' : Z₁ ⟨0, by omega⟩ = false := by
        have hi : (⟨0, by omega⟩ : Fin (1 + r)) = Fin.castAdd r ⟨0, by omega⟩ := rfl
        change Fin.append Z₁ Z₂ ⟨0, by omega⟩ = false at h0
        rw [hi, Fin.append_left] at h0; exact h0
      ext i
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
      rw [hi0, h0']
    · intro hZ1; subst hZ1
      have hi : (⟨0, by omega⟩ : Fin (1 + r)) = Fin.castAdd r ⟨0, by omega⟩ := rfl
      change Fin.append (fun _ : Fin 1 => false) Z₂ ⟨0, by omega⟩ = false
      rw [hi, Fin.append_left]
  rw [hfilt, Finset.sum_image (fun a _ b _ h => by simpa using h)]
  have hterm : ∀ Z₂ : Fin r → Bool,
      bernWeight p_c (finAddBoolEquiv 1 r (fun _ => false, Z₂)) = q_c * bernWeight p_c Z₂ := by
    intro Z₂
    change bernWeight p_c (Fin.append (fun _ : Fin 1 => false) Z₂) = _
    rw [bernWeight_append]; congr 1
    unfold bernWeight countTrue q_c; simp
  simp_rw [hterm, ← Finset.mul_sum, sum_bernWeight_eq_one, mul_one]

/-- Helper: 2-step analytic base case for `Q_minus n` when `1 ≤ n < 42`. -/
private lemma Q_minus_small_bound (n : ℕ) (hn1 : 1 ≤ n) (hn42 : n < 42) :
    Q_minus n ≤ 3 / Real.sqrt (n : ℝ) := by
  have hp_pos : 0 < p_c := lt_trans (by norm_num) p_c_bounds.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  by_cases hn_eq1 : n = 1
  · subst hn_eq1
    have hle1 : Q_minus 1 ≤ 1 := by
      unfold Q_minus
      calc ∑ Z ∈ Finset.univ.filter (survMinus 1), bernWeight p_c Z
          ≤ ∑ Z : Fin 1 → Bool, bernWeight p_c Z :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun Z _ _ => bernWeight_nonneg Z)
        _ = 1 := sum_bernWeight_eq_one 1 p_c
    simp only [Nat.cast_one, Real.sqrt_one, div_one]
    linarith
  · have hn2 : 2 ≤ n := by omega
    have hsub : (Finset.univ : Finset (Fin n → Bool)).filter (survMinus n) ⊆
        (Finset.univ : Finset (Fin n → Bool)).filter
          (fun Z => Z ⟨0, by omega⟩ = true ∧ Z ⟨1, by omega⟩ = true) := by
      intro Z hZ
      have hsurv := (Finset.mem_filter.mp hZ).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h0 : Z ⟨0, by omega⟩ = true := by
        have ht0 := hsurv ⟨0, by omega⟩
        by_contra hf
        have hzf : Z ⟨0, by omega⟩ = false := Bool.eq_false_iff.mpr hf
        have hc0 : countTruePrefix Z 1 = 0 := by
          unfold countTruePrefix
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _ ⟨hilt, htrue⟩
          have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi0, hzf] at htrue; contradiction
        simp only [zero_add, hc0, Nat.cast_zero] at ht0
        linarith [p_c_bounds.1]
      have h1 : Z ⟨1, by omega⟩ = true := by
        have ht1 := hsurv ⟨1, by omega⟩
        by_contra hf
        have hzf : Z ⟨1, by omega⟩ = false := Bool.eq_false_iff.mpr hf
        have hc1 : countTruePrefix Z 2 ≤ 1 := by
          unfold countTruePrefix
          have hsub1 : Finset.univ.filter (fun i : Fin n => i.val < 2 ∧ Z i = true) ⊆ {⟨0, by omega⟩} := by
            intro i hi
            rcases (Finset.mem_filter.mp hi).2 with ⟨hilt, htrue⟩
            have hi0 : i.val = 0 := by
              by_contra hne
              have hi1 : i = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hi1, hzf] at htrue; contradiction
            exact Finset.mem_singleton.mpr (Fin.ext hi0)
          exact le_trans (Finset.card_le_card hsub1) (by simp)
        have hc1_r : (countTruePrefix Z 2 : ℝ) ≤ 1 := by exact_mod_cast hc1
        simp only [Nat.cast_one] at ht1
        linarith [p_c_bounds.1]
      exact ⟨h0, h1⟩
    have hQm_le : Q_minus n ≤ p_c ^ 2 := by
      unfold Q_minus
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun Z _ _ => bernWeight_nonneg Z)) ?_
      rw [sum_bernWeight_first_two_true n hn2]
    refine le_trans hQm_le ?_
    rw [le_div_iff₀ hrt_pos]
    have hsq : (p_c ^ 2 * Real.sqrt (n : ℝ)) ^ 2 ≤ 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      have hn41 : (n : ℝ) ≤ 41 := by exact_mod_cast (by omega : n ≤ 41)
      have hp_ub : p_c ^ 4 ≤ (53 / 84 : ℝ) ^ 4 := pow_le_pow_left₀ hp_pos.le p_c_bounds.2.le 4
      have h1 : (p_c ^ 2) ^ 2 = p_c ^ 4 := by ring
      rw [h1]
      nlinarith
    have habs := sq_le_sq.mp hsq
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at habs
    exact habs

/-- Helper: 2-step analytic base case for `Q_plus h n` when `1 ≤ n < 42` and `0 ≤ h`. -/
private lemma Q_plus_small_bound (n : ℕ) (hn1 : 1 ≤ n) (hn42 : n < 42) (h : ℝ) (hh : 0 ≤ h) :
    Q_plus h n ≤ 3 * (h + 1) / Real.sqrt (n : ℝ) := by
  have hp_pos : 0 < p_c := lt_trans (by norm_num) p_c_bounds.1
  have hq_pos : 0 < q_c := lt_trans (by norm_num) q_c_bounds.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hn41 : (n : ℝ) ≤ 41 := by exact_mod_cast (by omega : n ≤ 41)
  have hQ_le1 : Q_plus h n ≤ 1 := by
    unfold Q_plus
    calc ∑ Z ∈ Finset.univ.filter (survPlus h n), bernWeight p_c Z
        ≤ ∑ Z : Fin n → Bool, bernWeight p_c Z :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun Z _ _ => bernWeight_nonneg Z)
      _ = 1 := sum_bernWeight_eq_one n p_c
  by_cases hc1 : p_c * h ≤ q_c
  · have hsub : (Finset.univ : Finset (Fin n → Bool)).filter (survPlus h n) ⊆
        (Finset.univ : Finset (Fin n → Bool)).filter (fun Z => Z ⟨0, by omega⟩ = false) := by
      intro Z hZ
      have hsurv := (Finset.mem_filter.mp hZ).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hne
      have hzt : Z ⟨0, by omega⟩ = true := Bool.eq_true_of_not_eq_false hne
      have ht0 := hsurv ⟨0, by omega⟩
      have hc0 : countTruePrefix Z 1 = 1 := by
        unfold countTruePrefix
        have : Finset.univ.filter (fun i : Fin n => i.val < 1 ∧ Z i = true) = {⟨0, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hlt, _⟩; exact Fin.ext (by dsimp; omega)
          · rintro rfl; exact ⟨by dsimp; omega, hzt⟩
        rw [this, Finset.card_singleton]
      simp only [zero_add, hc0, Nat.cast_one, Nat.cast_zero] at ht0
      unfold q_c at hc1; linarith
    have hQp_le : Q_plus h n ≤ q_c := by
      unfold Q_plus
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun Z _ _ => bernWeight_nonneg Z)) ?_
      rw [sum_bernWeight_first_false n hn1]
    refine le_trans hQp_le ?_
    rw [le_div_iff₀ hrt_pos]
    have hsq : (q_c * Real.sqrt (n : ℝ)) ^ 2 ≤ 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      have hq_sq : q_c ^ 2 ≤ (24 / 65 : ℝ) ^ 2 := pow_le_pow_left₀ hq_pos.le q_c_bounds.2.le 2
      nlinarith
    have hq3 : q_c * Real.sqrt (n : ℝ) ≤ 3 := by
      have habs := sq_le_sq.mp hsq
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at habs
      exact habs
    nlinarith
  · by_cases hc2 : p_c * h ≤ 2 * q_c
    · have hh_gt : θ_c - 1 < h := by
        have h1 : q_c / p_c < h := (div_lt_iff₀ hp_pos).mpr (by linarith)
        rwa [q_c_div_p_c] at h1
      by_cases hn_eq1 : n = 1
      · subst hn_eq1
        simp only [Nat.cast_one, Real.sqrt_one, div_one]
        linarith
      · have hn2 : 2 ≤ n := by omega
        have hdisj : Disjoint
            ((Finset.univ : Finset (Fin n → Bool)).filter (survPlus h n))
            ((Finset.univ : Finset (Fin n → Bool)).filter
              (fun Z => Z ⟨0, by omega⟩ = true ∧ Z ⟨1, by omega⟩ = true)) := by
          rw [Finset.disjoint_left]
          intro Z hZ1 hZ2
          have hsurv := (Finset.mem_filter.mp hZ1).2
          rcases (Finset.mem_filter.mp hZ2).2 with ⟨h0, h1⟩
          have ht1 := hsurv ⟨1, by omega⟩
          have hc2_eq : countTruePrefix Z 2 = 2 := by
            unfold countTruePrefix
            have : Finset.univ.filter (fun i : Fin n => i.val < 2 ∧ Z i = true) =
                {⟨0, by omega⟩, ⟨1, by omega⟩} := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · rintro ⟨hlt, _⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
                · exact Or.inl (Fin.ext (by dsimp; omega))
                · exact Or.inr (Fin.ext heq)
              · rintro (rfl | rfl)
                · exact ⟨by dsimp; omega, h0⟩
                · exact ⟨by dsimp; omega, h1⟩
            rw [this, Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this)]
          simp only [hc2_eq, Nat.cast_ofNat, Nat.cast_one] at ht1
          unfold q_c at hc2; linarith
        have hQp_le : Q_plus h n ≤ 1 - p_c ^ 2 := by
          unfold Q_plus
          have hunion :
              ∑ Z ∈ (Finset.univ.filter (survPlus h n) ∪
                  Finset.univ.filter (fun Z : Fin n → Bool => Z ⟨0, by omega⟩ = true ∧ Z ⟨1, by omega⟩ = true)),
                bernWeight p_c Z ≤ 1 := by
            calc _ ≤ ∑ Z : Fin n → Bool, bernWeight p_c Z :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    (fun Z _ _ => bernWeight_nonneg Z)
              _ = 1 := sum_bernWeight_eq_one n p_c
          rw [Finset.sum_union hdisj, sum_bernWeight_first_two_true n hn2] at hunion
          linarith
        refine le_trans hQp_le ?_
        rw [le_div_iff₀ hrt_pos]
        have hp_lb : (41 / 65 : ℝ) ^ 2 ≤ p_c ^ 2 := by nlinarith [p_c_bounds.1]
        have hth_lb : (84 / 53 : ℝ) < h + 1 := by linarith [θ_c_bounds.1]
        have h1m_nn : 0 ≤ 1 - p_c ^ 2 := by nlinarith [p_c_bounds.2]
        have h1m_ub : 1 - p_c ^ 2 ≤ 1 - (41 / 65 : ℝ) ^ 2 := by linarith
        have h1m_sq : (1 - p_c ^ 2) ^ 2 ≤ (1 - (41 / 65 : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ h1m_nn h1m_ub 2
        have hsq : ((1 - p_c ^ 2) * Real.sqrt (n : ℝ)) ^ 2 ≤ (3 * (84 / 53 : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hn_pos.le]
          nlinarith
        have habs := sq_le_sq.mp hsq
        rw [abs_of_nonneg (mul_nonneg h1m_nn hrt_pos.le),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 * (84 / 53))] at habs
        linarith
    · have hh_gt : 2 * (θ_c - 1) < h := by
        have h1 : 2 * (q_c / p_c) < h := by
          rw [mul_div_assoc', div_lt_iff₀ hp_pos]; linarith
        rwa [q_c_div_p_c] at h1
      refine le_trans hQ_le1 ?_
      rw [le_div_iff₀ hrt_pos, one_mul]
      have h3h : 3 * (115 / 53 : ℝ) ≤ 3 * (h + 1) := by linarith [θ_c_bounds.1]
      have hsq : (Real.sqrt (n : ℝ)) ^ 2 ≤ (3 * (115 / 53 : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt hn_pos.le]
        nlinarith
      have habs := sq_le_sq.mp hsq
      rw [abs_of_nonneg hrt_pos.le,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 * (115 / 53))] at habs
      linarith

/-- Helper: Split bound on the triangle-weight remainder for `Q_minus (m + r)`. -/
private lemma Q_minus_split_bound (m r : ℕ) (hr : 1 ≤ r) (α : ℝ) (hα : 0 < α) :
    ∑ Z ∈ (Finset.univ : Finset (Fin (m + r) → Bool)).filter (survMinus (m + r)),
      max (0 : ℝ) (1 - α * ((countTrue Z : ℝ) - p_c * ((m + r : ℕ) : ℝ))) * bernWeight p_c Z ≤
    ((17 / 20 : ℝ) / Real.sqrt (r : ℝ)) * (1 / (2 * α) + 1 / 2 + α / 8) * Q_minus m := by
  have hbij :
      ∑ Z ∈ (Finset.univ : Finset (Fin (m + r) → Bool)).filter (survMinus (m + r)),
        max (0 : ℝ) (1 - α * ((countTrue Z : ℝ) - p_c * ((m + r : ℕ) : ℝ))) * bernWeight p_c Z ≤
      ∑ Z₁ ∈ (Finset.univ : Finset (Fin m → Bool)).filter (survMinus m),
        bernWeight p_c Z₁ *
        ∑ Z₂ ∈ (Finset.univ : Finset (Fin r → Bool)).filter
            (fun Z₂ => 0 < ((countTrue Z₁ : ℝ) - p_c * ((m + r : ℕ) : ℝ)) + (countTrue Z₂ : ℝ)),
          max (0 : ℝ) (1 - α * (((countTrue Z₁ : ℝ) - p_c * ((m + r : ℕ) : ℝ)) + (countTrue Z₂ : ℝ))) *
            bernWeight p_c Z₂ := by
    have hreidx :
        ∑ Z ∈ (Finset.univ : Finset (Fin (m + r) → Bool)).filter (survMinus (m + r)),
          max (0 : ℝ) (1 - α * ((countTrue Z : ℝ) - p_c * ((m + r : ℕ) : ℝ))) * bernWeight p_c Z =
        ∑ p ∈ (Finset.univ : Finset ((Fin m → Bool) × (Fin r → Bool))).filter
            (fun p => survMinus (m + r) (finAddBoolEquiv m r p)),
          max (0 : ℝ) (1 - α * ((countTrue (finAddBoolEquiv m r p) : ℝ) - p_c * ((m + r : ℕ) : ℝ))) *
            bernWeight p_c (finAddBoolEquiv m r p) := by
      symm
      exact Finset.sum_bij (fun p _ => finAddBoolEquiv m r p)
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun a _ b _ hab => (finAddBoolEquiv m r).injective hab)
        (fun Z hZ => ⟨(finAddBoolEquiv m r).symm Z,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hZ).2⟩,
          Equiv.apply_symm_apply _ _⟩)
        (fun _ _ => rfl)
    rw [hreidx]
    have hsub :
        (Finset.univ : Finset ((Fin m → Bool) × (Fin r → Bool))).filter
          (fun p => survMinus (m + r) (finAddBoolEquiv m r p)) ⊆
        (Finset.univ : Finset ((Fin m → Bool) × (Fin r → Bool))).filter
          (fun p => survMinus m p.1 ∧
            0 < ((countTrue p.1 : ℝ) - p_c * ((m + r : ℕ) : ℝ)) + (countTrue p.2 : ℝ)) := by
      intro ⟨Z₁, Z₂⟩ hp
      have hsurv := (Finset.mem_filter.mp hp).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro t
        have ht := hsurv (Fin.castAdd r t)
        change (countTruePrefix (Fin.append Z₁ Z₂) (t.val + 1) : ℝ) > _ at ht
        rw [countTruePrefix_append_le Z₁ Z₂ (t.val + 1) (by omega)] at ht
        exact ht
      · have hlast := hsurv ⟨m + r - 1, by omega⟩
        have hpre : countTruePrefix (Fin.append Z₁ Z₂) (m + r) = countTrue Z₁ + countTrue Z₂ := by
          rw [countTruePrefix_eq_countTrue, countTrue_append]
        have hval : (m + r - 1 : ℕ) + 1 = m + r := by omega
        change (countTruePrefix (Fin.append Z₁ Z₂) ((m + r - 1) + 1) : ℝ) >
            p_c * (((m + r - 1 : ℕ) : ℝ) + 1) at hlast
        rw [hval, hpre] at hlast
        have hcast : (((m + r - 1 : ℕ) : ℝ) + 1) = ((m + r : ℕ) : ℝ) := by
          exact_mod_cast hval
        rw [hcast] at hlast
        push_cast at hlast ⊢
        linarith
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => mul_nonneg (le_max_left _ _) (bernWeight_nonneg _))) ?_
    have hprod :
        ∑ p ∈ (Finset.univ : Finset ((Fin m → Bool) × (Fin r → Bool))).filter
            (fun p => survMinus m p.1 ∧
              0 < ((countTrue p.1 : ℝ) - p_c * ((m + r : ℕ) : ℝ)) + (countTrue p.2 : ℝ)),
          max (0 : ℝ) (1 - α * ((countTrue (finAddBoolEquiv m r p) : ℝ) - p_c * ((m + r : ℕ) : ℝ))) *
            bernWeight p_c (finAddBoolEquiv m r p) =
        ∑ Z₁ ∈ (Finset.univ : Finset (Fin m → Bool)).filter (survMinus m),
          bernWeight p_c Z₁ *
          ∑ Z₂ ∈ (Finset.univ : Finset (Fin r → Bool)).filter
              (fun Z₂ => 0 < ((countTrue Z₁ : ℝ) - p_c * ((m + r : ℕ) : ℝ)) + (countTrue Z₂ : ℝ)),
            max (0 : ℝ) (1 - α * (((countTrue Z₁ : ℝ) - p_c * ((m + r : ℕ) : ℝ)) + (countTrue Z₂ : ℝ))) *
              bernWeight p_c Z₂ := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun Z₁ _ => ?_)
      by_cases hs1 : survMinus m Z₁
      · simp only [hs1, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun Z₂ _ => ?_)
        split_ifs
        · change max (0 : ℝ) (1 - α * ((countTrue (Fin.append Z₁ Z₂) : ℝ) - p_c * ((m + r : ℕ) : ℝ))) *
              bernWeight p_c (Fin.append Z₁ Z₂) = _
          rw [countTrue_append, bernWeight_append]
          push_cast; ring
        · ring
      · simp [hs1]
    exact hprod.le
  refine le_trans hbij ?_
  have hinner : ∀ Z₁ : Fin m → Bool,
      ∑ Z₂ ∈ (Finset.univ : Finset (Fin r → Bool)).filter
          (fun Z₂ => 0 < ((countTrue Z₁ : ℝ) - p_c * ((m + r : ℕ) : ℝ)) + (countTrue Z₂ : ℝ)),
        max (0 : ℝ) (1 - α * (((countTrue Z₁ : ℝ) - p_c * ((m + r : ℕ) : ℝ)) + (countTrue Z₂ : ℝ))) *
          bernWeight p_c Z₂ ≤
      ((17 / 20 : ℝ) / Real.sqrt (r : ℝ)) * (1 / (2 * α) + 1 / 2 + α / 8) := by
    intro Z₁
    set a := (countTrue Z₁ : ℝ) - p_c * ((m + r : ℕ) : ℝ)
    have hpart :
        ∑ Z₂ ∈ (Finset.univ : Finset (Fin r → Bool)).filter (fun Z₂ => 0 < a + (countTrue Z₂ : ℝ)),
          max (0 : ℝ) (1 - α * (a + (countTrue Z₂ : ℝ))) * bernWeight p_c Z₂ =
        ∑ j ∈ (Finset.range (r + 1)).filter (fun j : ℕ => 0 < a + (j : ℝ)),
          max (0 : ℝ) (1 - α * (a + (j : ℝ))) *
            ((r.choose j : ℝ) * p_c ^ j * q_c ^ (r - j)) := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin r → Bool)).filter (fun Z₂ => 0 < a + (countTrue Z₂ : ℝ)))
        (t := (Finset.range (r + 1)).filter (fun j : ℕ => 0 < a + (j : ℝ)))
        (g := fun Z₂ : Fin r → Bool => countTrue Z₂)
        (f := fun Z₂ : Fin r → Bool => max (0 : ℝ) (1 - α * (a + (countTrue Z₂ : ℝ))) * bernWeight p_c Z₂)
        (fun Z₂ hZ₂ => Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (countTrue_le Z₂)), (Finset.mem_filter.mp hZ₂).2⟩)
      rw [← hfib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      have hfilt_eq :
          ((Finset.univ : Finset (Fin r → Bool)).filter (fun Z₂ => 0 < a + (countTrue Z₂ : ℝ))).filter
            (fun Z₂ => countTrue Z₂ = j) =
          (Finset.univ : Finset (Fin r → Bool)).filter (fun Z₂ => countTrue Z₂ = j) := by
        ext Z₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨by rw [h]; exact (Finset.mem_filter.mp hj).2, h⟩
      rw [hfilt_eq]
      have hcongr : ∑ Z₂ ∈ Finset.univ.filter (fun Z₂ : Fin r → Bool => countTrue Z₂ = j),
          max (0 : ℝ) (1 - α * (a + (countTrue Z₂ : ℝ))) * bernWeight p_c Z₂ =
          max (0 : ℝ) (1 - α * (a + (j : ℝ))) *
            ∑ Z₂ ∈ Finset.univ.filter (fun Z₂ : Fin r → Bool => countTrue Z₂ = j),
              bernWeight p_c Z₂ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun Z₂ hZ₂ => ?_)
        rw [(Finset.mem_filter.mp hZ₂).2]
      rw [hcongr, sum_bernWeight_filter_countTrue r j hjr p_c]
      rfl
    rw [hpart]
    have hle_mode :
        ∑ j ∈ (Finset.range (r + 1)).filter (fun j : ℕ => 0 < a + (j : ℝ)),
          max (0 : ℝ) (1 - α * (a + (j : ℝ))) * ((r.choose j : ℝ) * p_c ^ j * q_c ^ (r - j)) ≤
        ((17 / 20 : ℝ) / Real.sqrt (r : ℝ)) *
          ∑ j ∈ (Finset.range (r + 1)).filter (fun j : ℕ => 0 < a + (j : ℝ)),
            max (0 : ℝ) (1 - α * (a + (j : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (theorem_binomial_mode_point_bound r hr j hjr) (le_max_left _ _)
    refine le_trans hle_mode ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    set S_int : Finset ℤ := ((Finset.range (r + 1)).filter (fun j : ℕ => 0 < a + (j : ℝ))).image (fun j : ℕ => (j : ℤ))
    have hS_eq :
        ∑ j ∈ (Finset.range (r + 1)).filter (fun j : ℕ => 0 < a + (j : ℝ)),
          max (0 : ℝ) (1 - α * (a + (j : ℝ))) =
        ∑ k ∈ S_int, max (0 : ℝ) (1 - α * (a + (k : ℝ))) := by
      refine Finset.sum_bij (fun j _ => (j : ℤ))
        (fun j hj => Finset.mem_image.mpr ⟨j, hj, rfl⟩)
        (fun x _ y _ hxy => Int.ofNat.inj hxy)
        (fun k hk => by rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩)
        (fun j _ => by simp)
    rw [hS_eq]
    refine triangle_weight_sum_bound a α hα S_int (fun k hk => ?_)
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    simpa using (Finset.mem_filter.mp hj).2
  calc
    ∑ Z₁ ∈ (Finset.univ : Finset (Fin m → Bool)).filter (survMinus m),
      bernWeight p_c Z₁ *
        ∑ Z₂ ∈ (Finset.univ : Finset (Fin r → Bool)).filter
            (fun Z₂ => 0 < ((countTrue Z₁ : ℝ) - p_c * ((m + r : ℕ) : ℝ)) + (countTrue Z₂ : ℝ)),
          max (0 : ℝ) (1 - α * (((countTrue Z₁ : ℝ) - p_c * ((m + r : ℕ) : ℝ)) + (countTrue Z₂ : ℝ))) *
            bernWeight p_c Z₂
      ≤ ∑ Z₁ ∈ (Finset.univ : Finset (Fin m → Bool)).filter (survMinus m),
          bernWeight p_c Z₁ * (((17 / 20 : ℝ) / Real.sqrt (r : ℝ)) * (1 / (2 * α) + 1 / 2 + α / 8)) :=
        Finset.sum_le_sum (fun Z₁ _ => mul_le_mul_of_nonneg_left (hinner Z₁) (bernWeight_nonneg Z₁))
    _ = ((17 / 20 : ℝ) / Real.sqrt (r : ℝ)) * (1 / (2 * α) + 1 / 2 + α / 8) * Q_minus m := by
        rw [← Finset.sum_mul, mul_comm]; rfl

/-- Helper: Split bound on the triangle-weight remainder for `Q_plus h (m + r)`. -/
private lemma Q_plus_split_bound (m r : ℕ) (hr : 1 ≤ r) (h α : ℝ) (hα : 0 < α) :
    ∑ Z ∈ (Finset.univ : Finset (Fin (m + r) → Bool)).filter (survPlus h (m + r)),
      max (0 : ℝ) (1 - α * (p_c * h - ((countTrue Z : ℝ) - p_c * ((m + r : ℕ) : ℝ)))) * bernWeight p_c Z ≤
    ((17 / 20 : ℝ) / Real.sqrt (r : ℝ)) * (1 / (2 * α) + 1 / 2 + α / 8) * Q_plus h m := by
  have hbij :
      ∑ Z ∈ (Finset.univ : Finset (Fin (m + r) → Bool)).filter (survPlus h (m + r)),
        max (0 : ℝ) (1 - α * (p_c * h - ((countTrue Z : ℝ) - p_c * ((m + r : ℕ) : ℝ)))) * bernWeight p_c Z ≤
      ∑ Z₁ ∈ (Finset.univ : Finset (Fin m → Bool)).filter (survPlus h m),
        bernWeight p_c Z₁ *
        ∑ Z₂ ∈ (Finset.univ : Finset (Fin r → Bool)).filter
            (fun Z₂ => 0 < (p_c * h - (countTrue Z₁ : ℝ) + p_c * ((m + r : ℕ) : ℝ) - (r : ℝ)) +
              ((r - countTrue Z₂ : ℕ) : ℝ)),
          max (0 : ℝ) (1 - α * ((p_c * h - (countTrue Z₁ : ℝ) + p_c * ((m + r : ℕ) : ℝ) - (r : ℝ)) +
              ((r - countTrue Z₂ : ℕ) : ℝ))) * bernWeight p_c Z₂ := by
    have hreidx :
        ∑ Z ∈ (Finset.univ : Finset (Fin (m + r) → Bool)).filter (survPlus h (m + r)),
          max (0 : ℝ) (1 - α * (p_c * h - ((countTrue Z : ℝ) - p_c * ((m + r : ℕ) : ℝ)))) * bernWeight p_c Z =
        ∑ p ∈ (Finset.univ : Finset ((Fin m → Bool) × (Fin r → Bool))).filter
            (fun p => survPlus h (m + r) (finAddBoolEquiv m r p)),
          max (0 : ℝ) (1 - α * (p_c * h - ((countTrue (finAddBoolEquiv m r p) : ℝ) - p_c * ((m + r : ℕ) : ℝ)))) *
            bernWeight p_c (finAddBoolEquiv m r p) := by
      symm
      exact Finset.sum_bij (fun p _ => finAddBoolEquiv m r p)
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun a _ b _ hab => (finAddBoolEquiv m r).injective hab)
        (fun Z hZ => ⟨(finAddBoolEquiv m r).symm Z,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hZ).2⟩,
          Equiv.apply_symm_apply _ _⟩)
        (fun _ _ => rfl)
    rw [hreidx]
    have hsub :
        (Finset.univ : Finset ((Fin m → Bool) × (Fin r → Bool))).filter
          (fun p => survPlus h (m + r) (finAddBoolEquiv m r p)) ⊆
        (Finset.univ : Finset ((Fin m → Bool) × (Fin r → Bool))).filter
          (fun p => survPlus h m p.1 ∧
            0 < (p_c * h - (countTrue p.1 : ℝ) + p_c * ((m + r : ℕ) : ℝ) - (r : ℝ)) +
              ((r - countTrue p.2 : ℕ) : ℝ)) := by
      intro ⟨Z₁, Z₂⟩ hp
      have hsurv := (Finset.mem_filter.mp hp).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro t
        have ht := hsurv (Fin.castAdd r t)
        change (countTruePrefix (Fin.append Z₁ Z₂) (t.val + 1) : ℝ) - _ < _ at ht
        rw [countTruePrefix_append_le Z₁ Z₂ (t.val + 1) (by omega)] at ht
        exact ht
      · have hlast := hsurv ⟨m + r - 1, by omega⟩
        have hpre : countTruePrefix (Fin.append Z₁ Z₂) (m + r) = countTrue Z₁ + countTrue Z₂ := by
          rw [countTruePrefix_eq_countTrue, countTrue_append]
        have hval : (m + r - 1 : ℕ) + 1 = m + r := by omega
        change (countTruePrefix (Fin.append Z₁ Z₂) ((m + r - 1) + 1) : ℝ) -
            p_c * (((m + r - 1 : ℕ) : ℝ) + 1) < p_c * h at hlast
        rw [hval, hpre] at hlast
        have hcast : (((m + r - 1 : ℕ) : ℝ) + 1) = ((m + r : ℕ) : ℝ) := by
          exact_mod_cast hval
        rw [hcast] at hlast
        rw [Nat.cast_sub (countTrue_le Z₂)]
        push_cast at hlast ⊢
        linarith
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => mul_nonneg (le_max_left _ _) (bernWeight_nonneg _))) ?_
    have hprod :
        ∑ p ∈ (Finset.univ : Finset ((Fin m → Bool) × (Fin r → Bool))).filter
            (fun p => survPlus h m p.1 ∧
              0 < (p_c * h - (countTrue p.1 : ℝ) + p_c * ((m + r : ℕ) : ℝ) - (r : ℝ)) +
                ((r - countTrue p.2 : ℕ) : ℝ)),
          max (0 : ℝ) (1 - α * (p_c * h - ((countTrue (finAddBoolEquiv m r p) : ℝ) - p_c * ((m + r : ℕ) : ℝ)))) *
            bernWeight p_c (finAddBoolEquiv m r p) =
        ∑ Z₁ ∈ (Finset.univ : Finset (Fin m → Bool)).filter (survPlus h m),
          bernWeight p_c Z₁ *
          ∑ Z₂ ∈ (Finset.univ : Finset (Fin r → Bool)).filter
              (fun Z₂ => 0 < (p_c * h - (countTrue Z₁ : ℝ) + p_c * ((m + r : ℕ) : ℝ) - (r : ℝ)) +
                ((r - countTrue Z₂ : ℕ) : ℝ)),
            max (0 : ℝ) (1 - α * ((p_c * h - (countTrue Z₁ : ℝ) + p_c * ((m + r : ℕ) : ℝ) - (r : ℝ)) +
                ((r - countTrue Z₂ : ℕ) : ℝ))) * bernWeight p_c Z₂ := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun Z₁ _ => ?_)
      by_cases hs1 : survPlus h m Z₁
      · simp only [hs1, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun Z₂ _ => ?_)
        split_ifs
        · change max (0 : ℝ) (1 - α * (p_c * h - ((countTrue (Fin.append Z₁ Z₂) : ℝ) - p_c * ((m + r : ℕ) : ℝ)))) *
              bernWeight p_c (Fin.append Z₁ Z₂) = _
          rw [countTrue_append, bernWeight_append, Nat.cast_sub (countTrue_le Z₂)]
          push_cast; ring
        · ring
      · simp [hs1]
    exact hprod.le
  refine le_trans hbij ?_
  have hinner : ∀ Z₁ : Fin m → Bool,
      ∑ Z₂ ∈ (Finset.univ : Finset (Fin r → Bool)).filter
          (fun Z₂ => 0 < (p_c * h - (countTrue Z₁ : ℝ) + p_c * ((m + r : ℕ) : ℝ) - (r : ℝ)) +
            ((r - countTrue Z₂ : ℕ) : ℝ)),
        max (0 : ℝ) (1 - α * ((p_c * h - (countTrue Z₁ : ℝ) + p_c * ((m + r : ℕ) : ℝ) - (r : ℝ)) +
            ((r - countTrue Z₂ : ℕ) : ℝ))) * bernWeight p_c Z₂ ≤
      ((17 / 20 : ℝ) / Real.sqrt (r : ℝ)) * (1 / (2 * α) + 1 / 2 + α / 8) := by
    intro Z₁
    set a := p_c * h - (countTrue Z₁ : ℝ) + p_c * ((m + r : ℕ) : ℝ) - (r : ℝ)
    have hpart :
        ∑ Z₂ ∈ (Finset.univ : Finset (Fin r → Bool)).filter
            (fun Z₂ => 0 < a + ((r - countTrue Z₂ : ℕ) : ℝ)),
          max (0 : ℝ) (1 - α * (a + ((r - countTrue Z₂ : ℕ) : ℝ))) * bernWeight p_c Z₂ =
        ∑ k ∈ (Finset.range (r + 1)).filter (fun k : ℕ => 0 < a + (k : ℝ)),
          max (0 : ℝ) (1 - α * (a + (k : ℝ))) *
            ((r.choose (r - k) : ℝ) * p_c ^ (r - k) * q_c ^ k) := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin r → Bool)).filter
          (fun Z₂ => 0 < a + ((r - countTrue Z₂ : ℕ) : ℝ)))
        (t := (Finset.range (r + 1)).filter (fun k : ℕ => 0 < a + (k : ℝ)))
        (g := fun Z₂ : Fin r → Bool => r - countTrue Z₂)
        (f := fun Z₂ : Fin r → Bool =>
          max (0 : ℝ) (1 - α * (a + ((r - countTrue Z₂ : ℕ) : ℝ))) * bernWeight p_c Z₂)
        (fun Z₂ hZ₂ => Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := countTrue_le Z₂; omega), (Finset.mem_filter.mp hZ₂).2⟩)
      rw [← hfib]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
      have hfilt_eq :
          ((Finset.univ : Finset (Fin r → Bool)).filter
            (fun Z₂ => 0 < a + ((r - countTrue Z₂ : ℕ) : ℝ))).filter
            (fun Z₂ => r - countTrue Z₂ = k) =
          (Finset.univ : Finset (Fin r → Bool)).filter (fun Z₂ => countTrue Z₂ = r - k) := by
        ext Z₂
        have hle := countTrue_le Z₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; omega
        · intro h; exact ⟨by rw [show r - countTrue Z₂ = k by omega]; exact (Finset.mem_filter.mp hk).2, by omega⟩
      rw [hfilt_eq]
      have hcongr :
          ∑ Z₂ ∈ Finset.univ.filter (fun Z₂ : Fin r → Bool => countTrue Z₂ = r - k),
            max (0 : ℝ) (1 - α * (a + ((r - countTrue Z₂ : ℕ) : ℝ))) * bernWeight p_c Z₂ =
          max (0 : ℝ) (1 - α * (a + (k : ℝ))) *
            ∑ Z₂ ∈ Finset.univ.filter (fun Z₂ : Fin r → Bool => countTrue Z₂ = r - k),
              bernWeight p_c Z₂ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun Z₂ hZ₂ => ?_)
        have hc := (Finset.mem_filter.mp hZ₂).2
        rw [show r - countTrue Z₂ = k by omega]
      rw [hcongr, sum_bernWeight_filter_countTrue r (r - k) (Nat.sub_le r k) p_c,
          Nat.sub_sub_self hkr]
      rfl
    rw [hpart]
    have hle_mode :
        ∑ k ∈ (Finset.range (r + 1)).filter (fun k : ℕ => 0 < a + (k : ℝ)),
          max (0 : ℝ) (1 - α * (a + (k : ℝ))) *
            ((r.choose (r - k) : ℝ) * p_c ^ (r - k) * q_c ^ k) ≤
        ((17 / 20 : ℝ) / Real.sqrt (r : ℝ)) *
          ∑ k ∈ (Finset.range (r + 1)).filter (fun k : ℕ => 0 < a + (k : ℝ)),
            max (0 : ℝ) (1 - α * (a + (k : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
      have hmode := theorem_binomial_mode_point_bound r hr (r - k) (Nat.sub_le r k)
      rw [Nat.sub_sub_self hkr] at hmode
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hmode (le_max_left _ _)
    refine le_trans hle_mode ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    set S_int : Finset ℤ := ((Finset.range (r + 1)).filter (fun k : ℕ => 0 < a + (k : ℝ))).image (fun k : ℕ => (k : ℤ))
    have hS_eq :
        ∑ k ∈ (Finset.range (r + 1)).filter (fun k : ℕ => 0 < a + (k : ℝ)),
          max (0 : ℝ) (1 - α * (a + (k : ℝ))) =
        ∑ k ∈ S_int, max (0 : ℝ) (1 - α * (a + (k : ℝ))) := by
      refine Finset.sum_bij (fun k _ => (k : ℤ))
        (fun k hk => Finset.mem_image.mpr ⟨k, hk, rfl⟩)
        (fun x _ y _ hxy => Int.ofNat.inj hxy)
        (fun k hk => by rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩)
        (fun k _ => by simp)
    rw [hS_eq]
    refine triangle_weight_sum_bound a α hα S_int (fun k hk => ?_)
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    simpa using (Finset.mem_filter.mp hj).2
  calc
    ∑ Z₁ ∈ (Finset.univ : Finset (Fin m → Bool)).filter (survPlus h m),
      bernWeight p_c Z₁ *
        ∑ Z₂ ∈ (Finset.univ : Finset (Fin r → Bool)).filter
            (fun Z₂ => 0 < (p_c * h - (countTrue Z₁ : ℝ) + p_c * ((m + r : ℕ) : ℝ) - (r : ℝ)) +
              ((r - countTrue Z₂ : ℕ) : ℝ)),
          max (0 : ℝ) (1 - α * ((p_c * h - (countTrue Z₁ : ℝ) + p_c * ((m + r : ℕ) : ℝ) - (r : ℝ)) +
              ((r - countTrue Z₂ : ℕ) : ℝ))) * bernWeight p_c Z₂
      ≤ ∑ Z₁ ∈ (Finset.univ : Finset (Fin m → Bool)).filter (survPlus h m),
          bernWeight p_c Z₁ * (((17 / 20 : ℝ) / Real.sqrt (r : ℝ)) * (1 / (2 * α) + 1 / 2 + α / 8)) :=
        Finset.sum_le_sum (fun Z₁ _ => mul_le_mul_of_nonneg_left (hinner Z₁) (bernWeight_nonneg Z₁))
    _ = ((17 / 20 : ℝ) / Real.sqrt (r : ℝ)) * (1 / (2 * α) + 1 / 2 + α / 8) * Q_plus h m := by
        rw [← Finset.sum_mul, mul_comm]; rfl

/-- **Theorem 6 (Wave 267C — Finite-`Finset` Optional Stopping, Triangle-Weight Sum, &
Strong-Induction Survival Bootstrap).**
Over the finite cube `Fin n → Bool` weighted by `bernWeight p_c` (ZERO measure theory!):
(a) Finite optional stopping:
    `∑_{survMinus n} U_n * bernWeight ≤ p_c` and `∑_{survPlus h n} (p_c * h - U_n) * bernWeight ≤ p_c * (h + 1)`;
(b) Discrete triangle-weight sum: for `α > 0` and any `S : Finset ℤ` with `a + k > 0` on `S`,
    `∑ k ∈ S, max 0 (1 - α * (a + k)) ≤ 1 / (2 * α) + 1 / 2 + α / 8`;
(c) Strong induction (`n₀ = 42`, 2-step analytic base, `C₀ = 17/20`): for EVERY `n ≥ 1` and `h ≥ 0`,
    `Q_minus n ≤ 3 / Real.sqrt n` AND `Q_plus h n ≤ 3 * (h + 1) / Real.sqrt n`. -/
theorem theorem_finset_optional_stopping_and_triangle_bootstrap :
    (∀ (n : ℕ) (h : ℝ), 0 ≤ h →
      (∑ Z ∈ (Finset.univ : Finset (Fin n → Bool)).filter (survMinus n),
        ((countTrue Z : ℝ) - p_c * (n : ℝ)) * bernWeight p_c Z ≤ p_c) ∧
      (∑ Z ∈ (Finset.univ : Finset (Fin n → Bool)).filter (survPlus h n),
        (p_c * h - ((countTrue Z : ℝ) - p_c * (n : ℝ))) * bernWeight p_c Z ≤ p_c * (h + 1))) ∧
    (∀ (a α : ℝ), 0 < α → ∀ (S : Finset ℤ), (∀ k ∈ S, 0 < a + (k : ℝ)) →
      ∑ k ∈ S, max (0 : ℝ) (1 - α * (a + (k : ℝ))) ≤ 1 / (2 * α) + 1 / 2 + α / 8) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (h : ℝ), 0 ≤ h →
      Q_minus n ≤ 3 / Real.sqrt (n : ℝ) ∧ Q_plus h n ≤ 3 * (h + 1) / Real.sqrt (n : ℝ)) := by
  -- Part (a): Exact finite optional stopping via `stoppedU_minus` and `stoppedU_plus`.
  have hpartA : ∀ (n : ℕ) (h : ℝ), 0 ≤ h →
      (∑ Z ∈ (Finset.univ : Finset (Fin n → Bool)).filter (survMinus n),
        ((countTrue Z : ℝ) - p_c * (n : ℝ)) * bernWeight p_c Z ≤ p_c) ∧
      (∑ Z ∈ (Finset.univ : Finset (Fin n → Bool)).filter (survPlus h n),
        (p_c * h - ((countTrue Z : ℝ) - p_c * (n : ℝ))) * bernWeight p_c Z ≤ p_c * (h + 1)) := by
    intro n h hh
    constructor
    · have hzero := sum_stoppedU_minus_eq_zero n
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (survMinus n)] at hzero
      have h1 : ∑ Z ∈ Finset.univ.filter (survMinus n), stoppedU_minus n Z * bernWeight p_c Z =
          ∑ Z ∈ Finset.univ.filter (survMinus n),
            ((countTrue Z : ℝ) - p_c * (n : ℝ)) * bernWeight p_c Z := by
        refine Finset.sum_congr rfl (fun Z hZ => ?_)
        rw [stoppedU_minus_eq_of_surv n Z (Finset.mem_filter.mp hZ).2]
      have h2 : (-p_c) ≤ ∑ Z ∈ Finset.univ.filter (fun Z => ¬ survMinus n Z),
          stoppedU_minus n Z * bernWeight p_c Z := by
        calc (-p_c) = (-p_c) * 1 := by ring
          _ = (-p_c) * ∑ Z : Fin n → Bool, bernWeight p_c Z := by rw [sum_bernWeight_eq_one]
          _ ≤ (-p_c) * ∑ Z ∈ Finset.univ.filter (fun Z => ¬ survMinus n Z), bernWeight p_c Z := by
              have hp : 0 < p_c := lt_trans (by norm_num) p_c_bounds.1
              have hle : ∑ Z ∈ Finset.univ.filter (fun Z => ¬ survMinus n Z), bernWeight p_c Z ≤
                  ∑ Z : Fin n → Bool, bernWeight p_c Z :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun Z _ _ => bernWeight_nonneg Z)
              nlinarith
          _ = ∑ Z ∈ Finset.univ.filter (fun Z => ¬ survMinus n Z), (-p_c) * bernWeight p_c Z := by
              rw [Finset.mul_sum]
          _ ≤ ∑ Z ∈ Finset.univ.filter (fun Z => ¬ survMinus n Z),
                stoppedU_minus n Z * bernWeight p_c Z :=
              Finset.sum_le_sum (fun Z _ =>
                mul_le_mul_of_nonneg_right (stoppedU_minus_ge_neg_pc n Z) (bernWeight_nonneg Z))
      linarith
    · have hsum := sum_stoppedU_plus_eq h n
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (survPlus h n)] at hsum
      have h1 : ∑ Z ∈ Finset.univ.filter (survPlus h n), stoppedU_plus h n Z * bernWeight p_c Z =
          ∑ Z ∈ Finset.univ.filter (survPlus h n),
            (p_c * h - ((countTrue Z : ℝ) - p_c * (n : ℝ))) * bernWeight p_c Z := by
        refine Finset.sum_congr rfl (fun Z hZ => ?_)
        rw [stoppedU_plus_eq_of_surv h n Z (Finset.mem_filter.mp hZ).2]
      have h2 : (-q_c) ≤ ∑ Z ∈ Finset.univ.filter (fun Z => ¬ survPlus h n Z),
          stoppedU_plus h n Z * bernWeight p_c Z := by
        calc (-q_c) = (-q_c) * 1 := by ring
          _ = (-q_c) * ∑ Z : Fin n → Bool, bernWeight p_c Z := by rw [sum_bernWeight_eq_one]
          _ ≤ (-q_c) * ∑ Z ∈ Finset.univ.filter (fun Z => ¬ survPlus h n Z), bernWeight p_c Z := by
              have hq : 0 < q_c := lt_trans (by norm_num) q_c_bounds.1
              have hle : ∑ Z ∈ Finset.univ.filter (fun Z => ¬ survPlus h n Z), bernWeight p_c Z ≤
                  ∑ Z : Fin n → Bool, bernWeight p_c Z :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun Z _ _ => bernWeight_nonneg Z)
              nlinarith
          _ = ∑ Z ∈ Finset.univ.filter (fun Z => ¬ survPlus h n Z), (-q_c) * bernWeight p_c Z := by
              rw [Finset.mul_sum]
          _ ≤ ∑ Z ∈ Finset.univ.filter (fun Z => ¬ survPlus h n Z),
                stoppedU_plus h n Z * bernWeight p_c Z :=
              Finset.sum_le_sum (fun Z _ =>
                mul_le_mul_of_nonneg_right (stoppedU_plus_ge_neg_qc h hh n Z) (bernWeight_nonneg Z))
      have hqp : q_c < p_c := lt_trans q_c_bounds.2 (lt_trans (by norm_num) p_c_bounds.1)
      linarith
  -- Part (c): Strong induction on `n` for BOTH `Q_minus` and `Q_plus` using shared inductive contraction!
  have hind_const : ∀ n : ℕ, 42 ≤ n →
      let m := n / 2
      let r := n - m
      let ε : ℝ := 52 / 100
      let α : ℝ := 1 / (ε * Real.sqrt (n : ℝ))
      α * p_c + ((17 / 20 : ℝ) / Real.sqrt (r : ℝ)) * (1 / (2 * α) + 1 / 2 + α / 8) *
        (3 / Real.sqrt (m : ℝ)) ≤ 3 / Real.sqrt (n : ℝ) := by
    intro n hn42 m r ε α
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn42_r : (42 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn42
    have hm_ge21 : 21 ≤ m := by omega
    have hr_ge21 : 21 ≤ r := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hrt_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hrt_r_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
    -- `m * r ≥ (n^2 - 1) / 4 ≥ (42^2 - 1) / (4 * 42^2) * n^2 = (1763 / 7056) * n^2`.
    have hmr_lb : (1763 / 7056 : ℝ) * (n : ℝ) ^ 2 ≤ (m : ℝ) * (r : ℝ) := by
      have hmr_nat : 4 * (m * r) + 1 ≥ n * n := by
        have h1 : m + r = n := by omega
        have h2 : r = m ∨ r = m + 1 := by omega
        rcases h2 with h2 | h2
        · nlinarith
        · nlinarith
      have hmr_r : (n : ℝ) ^ 2 - 1 ≤ 4 * ((m : ℝ) * (r : ℝ)) := by
        have : (n : ℝ) * (n : ℝ) ≤ 4 * ((m : ℝ) * (r : ℝ)) + 1 := by exact_mod_cast hmr_nat
        nlinarith
      nlinarith
    -- So `√n / √(m * r) ≤ 2 / √(1763 / 1764)`, in fact `√n / (√m * √r) ≤ 2001 / 1000 / √n`!
    -- Even cleaner: `n / (√m * √r) ≤ 2001 / 1000` (since `4004001 / 1000000 * (1763 / 7056) = 1.00043 > 1`!).
    have hn_div_mr : (n : ℝ) / (Real.sqrt (r : ℝ) * Real.sqrt (m : ℝ)) ≤ 2001 / 1000 := by
      rw [div_le_iff₀ (mul_pos hrt_r_pos hrt_m_pos)]
      have hsq : (n : ℝ) ^ 2 ≤ ((2001 / 1000 : ℝ) * (Real.sqrt (r : ℝ) * Real.sqrt (m : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hr_pos.le, Real.sq_sqrt hm_pos.le]
        nlinarith
      have habs := sq_le_sq.mp hsq
      rw [abs_of_nonneg hn_pos.le, abs_of_nonneg (by positivity)] at habs
      exact habs
    -- Bound `1 / (2 * α) + 1 / 2 + α / 8` in terms of `√n` (using `√n ≥ √42 > 648 / 100`):
    have hrt_n_ge : (648 / 100 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have : ((648 / 100 : ℝ)) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt hn_pos.le]; linarith
      nlinarith
    have htri_ub : 1 / (2 * α) + 1 / 2 + α / 8 ≤ (343 / 1000 : ℝ) * Real.sqrt (n : ℝ) := by
      have h1 : 1 / (2 * α) = (ε / 2) * Real.sqrt (n : ℝ) := by
        dsimp only [α, ε]; field_simp [hrt_n_pos.ne']
      have h2 : (1 / 2 : ℝ) ≤ (1 / (2 * (648 / 100 : ℝ))) * Real.sqrt (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hrt_n_ge (by positivity : (0 : ℝ) ≤ 1 / (2 * (648 / 100 : ℝ)))
        linarith
      have h3 : α / 8 ≤ (1 / (8 * ε * 42)) * Real.sqrt (n : ℝ) := by
        dsimp only [α, ε]
        rw [div_div, div_le_iff₀ (by positivity)]
        have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        have : 1 / (8 * (52 / 100 : ℝ) * 42) * Real.sqrt (n : ℝ) * ((52 / 100 : ℝ) * Real.sqrt (n : ℝ) * 8) =
            (n : ℝ) / 42 := by
          calc _ = (n : ℝ) / 42 * ((Real.sqrt (n : ℝ)) ^ 2 / (n : ℝ)) := by
                field_simp [hn_pos.ne']
            _ = (n : ℝ) / 42 := by rw [hsq, div_self hn_pos.ne', mul_one]
        linarith
      dsimp only [ε] at h1 h3
      have hcoef : (52 / 100 : ℝ) / 2 + 1 / (2 * (648 / 100)) + 1 / (8 * (52 / 100) * 42) ≤ 343 / 1000 := by
        norm_num
      have hmul := mul_le_mul_of_nonneg_right hcoef hrt_n_pos.le
      linarith
    -- Multiply by `√n`:
    rw [le_div_iff₀ hrt_n_pos, add_mul]
    have hT1 : α * p_c * Real.sqrt (n : ℝ) = p_c / ε := by
      dsimp only [α, ε]; field_simp [hrt_n_pos.ne']
    have hT2 : ((17 / 20 : ℝ) / Real.sqrt (r : ℝ)) * (1 / (2 * α) + 1 / 2 + α / 8) *
        (3 / Real.sqrt (m : ℝ)) * Real.sqrt (n : ℝ) ≤
        (17 / 20 : ℝ) * 3 * (343 / 1000 : ℝ) * (2001 / 1000 : ℝ) := by
      have hA : ((17 / 20 : ℝ) / Real.sqrt (r : ℝ)) * (1 / (2 * α) + 1 / 2 + α / 8) *
          (3 / Real.sqrt (m : ℝ)) * Real.sqrt (n : ℝ) ≤
          ((17 / 20 : ℝ) / Real.sqrt (r : ℝ)) * ((343 / 1000 : ℝ) * Real.sqrt (n : ℝ)) *
          (3 / Real.sqrt (m : ℝ)) * Real.sqrt (n : ℝ) := by
        apply mul_le_mul_of_nonneg_right
        · apply mul_le_mul_of_nonneg_right
          · apply mul_le_mul_of_nonneg_left htri_ub; positivity
          · positivity
        · positivity
      have hB : ((17 / 20 : ℝ) / Real.sqrt (r : ℝ)) * ((343 / 1000 : ℝ) * Real.sqrt (n : ℝ)) *
          (3 / Real.sqrt (m : ℝ)) * Real.sqrt (n : ℝ) =
          ((17 / 20 : ℝ) * 3 * (343 / 1000 : ℝ)) * ((n : ℝ) / (Real.sqrt (r : ℝ) * Real.sqrt (m : ℝ))) := by
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        calc _ = ((17 / 20 : ℝ) * 3 * (343 / 1000 : ℝ)) *
              ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / (Real.sqrt (r : ℝ) * Real.sqrt (m : ℝ))) := by
              ring
          _ = _ := by rw [hsq]
      rw [hB] at hA
      exact le_trans hA (mul_le_mul_of_nonneg_left hn_div_mr (by norm_num))
    rw [hT1]
    have hp_div : p_c / ε ≤ (53 / 84 : ℝ) / (52 / 100 : ℝ) := by
      dsimp only [ε]; linarith [p_c_bounds.2]
    linarith
  have hpartC : ∀ (n : ℕ), 1 ≤ n → ∀ (h : ℝ), 0 ≤ h →
      Q_minus n ≤ 3 / Real.sqrt (n : ℝ) ∧ Q_plus h n ≤ 3 * (h + 1) / Real.sqrt (n : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn1 h hh
      by_cases hsmall : n < 42
      · exact ⟨Q_minus_small_bound n hn1 hsmall, Q_plus_small_bound n hn1 hsmall h hh⟩
      · have hn42 : 42 ≤ n := by omega
        set m := n / 2
        set r := n - m
        have hmr_eq : m + r = n := by omega
        have hm_pos : 1 ≤ m := by omega
        have hr_pos : 1 ≤ r := by omega
        have hm_lt : m < n := by omega
        have hih := ih m hm_lt hm_pos h hh
        set ε : ℝ := 52 / 100
        set α : ℝ := 1 / (ε * Real.sqrt (n : ℝ))
        have hα_pos : 0 < α := by
          dsimp only [α, ε]; positivity
        have hstep_c := hind_const n hn42
        constructor
        · -- Inductive step for `Q_minus n`.
          have hstep1 : Q_minus n ≤
              α * (∑ Z ∈ Finset.univ.filter (survMinus n),
                ((countTrue Z : ℝ) - p_c * (n : ℝ)) * bernWeight p_c Z) +
              ∑ Z ∈ Finset.univ.filter (survMinus n),
                max (0 : ℝ) (1 - α * ((countTrue Z : ℝ) - p_c * (n : ℝ))) * bernWeight p_c Z := by
            unfold Q_minus
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_le_sum
            intro Z _
            have h1 : (1 : ℝ) ≤ α * ((countTrue Z : ℝ) - p_c * (n : ℝ)) +
                max (0 : ℝ) (1 - α * ((countTrue Z : ℝ) - p_c * (n : ℝ))) := by
              have := le_max_right (0 : ℝ) (1 - α * ((countTrue Z : ℝ) - p_c * (n : ℝ)))
              linarith
            calc bernWeight p_c Z = 1 * bernWeight p_c Z := (one_mul _).symm
              _ ≤ (α * ((countTrue Z : ℝ) - p_c * (n : ℝ)) +
                    max (0 : ℝ) (1 - α * ((countTrue Z : ℝ) - p_c * (n : ℝ)))) * bernWeight p_c Z :=
                  mul_le_mul_of_nonneg_right h1 (bernWeight_nonneg Z)
              _ = _ := by ring
          have hopt : α * (∑ Z ∈ Finset.univ.filter (survMinus n),
              ((countTrue Z : ℝ) - p_c * (n : ℝ)) * bernWeight p_c Z) ≤ α * p_c :=
            mul_le_mul_of_nonneg_left (hpartA n h hh).1 hα_pos.le
          have hterm2 :
              ∑ Z ∈ (Finset.univ : Finset (Fin n → Bool)).filter (survMinus n),
                max (0 : ℝ) (1 - α * ((countTrue Z : ℝ) - p_c * (n : ℝ))) * bernWeight p_c Z ≤
              ((17 / 20 : ℝ) / Real.sqrt (r : ℝ)) * (1 / (2 * α) + 1 / 2 + α / 8) * Q_minus m := by
            have := Q_minus_split_bound m r hr_pos α hα_pos
            rwa [hmr_eq] at this
          have hcomb : Q_minus n ≤
              α * p_c + ((17 / 20 : ℝ) / Real.sqrt (r : ℝ)) * (1 / (2 * α) + 1 / 2 + α / 8) *
                (3 / Real.sqrt (m : ℝ)) := by
            have hfac_nn : 0 ≤ ((17 / 20 : ℝ) / Real.sqrt (r : ℝ)) * (1 / (2 * α) + 1 / 2 + α / 8) := by
              positivity
            have h2 := mul_le_mul_of_nonneg_left hih.1 hfac_nn
            linarith
          exact le_trans hcomb hstep_c
        · -- Inductive step for `Q_plus h n` (identical structure using `k = r - countTrue Z₂`!).
          have hstep1 : Q_plus h n ≤
              α * (∑ Z ∈ Finset.univ.filter (survPlus h n),
                (p_c * h - ((countTrue Z : ℝ) - p_c * (n : ℝ))) * bernWeight p_c Z) +
              ∑ Z ∈ Finset.univ.filter (survPlus h n),
                max (0 : ℝ) (1 - α * (p_c * h - ((countTrue Z : ℝ) - p_c * (n : ℝ)))) * bernWeight p_c Z := by
            unfold Q_plus
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_le_sum
            intro Z _
            have h1 : (1 : ℝ) ≤ α * (p_c * h - ((countTrue Z : ℝ) - p_c * (n : ℝ))) +
                max (0 : ℝ) (1 - α * (p_c * h - ((countTrue Z : ℝ) - p_c * (n : ℝ)))) := by
              have := le_max_right (0 : ℝ) (1 - α * (p_c * h - ((countTrue Z : ℝ) - p_c * (n : ℝ))))
              linarith
            calc bernWeight p_c Z = 1 * bernWeight p_c Z := (one_mul _).symm
              _ ≤ (α * (p_c * h - ((countTrue Z : ℝ) - p_c * (n : ℝ))) +
                    max (0 : ℝ) (1 - α * (p_c * h - ((countTrue Z : ℝ) - p_c * (n : ℝ))))) *
                    bernWeight p_c Z :=
                  mul_le_mul_of_nonneg_right h1 (bernWeight_nonneg Z)
              _ = _ := by ring
          have hopt : α * (∑ Z ∈ Finset.univ.filter (survPlus h n),
              (p_c * h - ((countTrue Z : ℝ) - p_c * (n : ℝ))) * bernWeight p_c Z) ≤ α * (p_c * (h + 1)) :=
            mul_le_mul_of_nonneg_left (hpartA n h hh).2 hα_pos.le
          have hterm2 :
              ∑ Z ∈ (Finset.univ : Finset (Fin n → Bool)).filter (survPlus h n),
                max (0 : ℝ) (1 - α * (p_c * h - ((countTrue Z : ℝ) - p_c * (n : ℝ)))) * bernWeight p_c Z ≤
              ((17 / 20 : ℝ) / Real.sqrt (r : ℝ)) * (1 / (2 * α) + 1 / 2 + α / 8) * Q_plus h m := by
            have := Q_plus_split_bound m r hr_pos h α hα_pos
            rwa [hmr_eq] at this
          have hcomb : Q_plus h n ≤
              (h + 1) * (α * p_c + ((17 / 20 : ℝ) / Real.sqrt (r : ℝ)) * (1 / (2 * α) + 1 / 2 + α / 8) *
                (3 / Real.sqrt (m : ℝ))) := by
            have hfac_nn : 0 ≤ ((17 / 20 : ℝ) / Real.sqrt (r : ℝ)) * (1 / (2 * α) + 1 / 2 + α / 8) := by
              positivity
            have h2 := mul_le_mul_of_nonneg_left hih.2 hfac_nn
            have hrew : α * (p_c * (h + 1)) +
                ((17 / 20 : ℝ) / Real.sqrt (r : ℝ)) * (1 / (2 * α) + 1 / 2 + α / 8) *
                  (3 * (h + 1) / Real.sqrt (m : ℝ)) =
                (h + 1) * (α * p_c + ((17 / 20 : ℝ) / Real.sqrt (r : ℝ)) * (1 / (2 * α) + 1 / 2 + α / 8) *
                  (3 / Real.sqrt (m : ℝ))) := by ring
            linarith
          have hscale :
              (h + 1) * (α * p_c + ((17 / 20 : ℝ) / Real.sqrt (r : ℝ)) * (1 / (2 * α) + 1 / 2 + α / 8) *
                (3 / Real.sqrt (m : ℝ))) ≤ (h + 1) * (3 / Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hstep_c (by linarith)
          have hrew2 : (h + 1) * (3 / Real.sqrt (n : ℝ)) = 3 * (h + 1) / Real.sqrt (n : ℝ) := by ring
          linarith
  exact ⟨hpartA, triangle_weight_sum_bound, hpartC⟩

/-! ### Theorem 7 (3-Way Bernoulli Split Upper Bound on `EKL_prob S m`) -/

/-- Equivalence reversing `Fin s → Bool`: `revBool Z r = Z (s - 1 - r)`. -/
private def revBoolEquiv (s : ℕ) : (Fin s → Bool) ≃ (Fin s → Bool) where
  toFun Z r := Z ⟨s - 1 - r.val, by omega⟩
  invFun Z r := Z ⟨s - 1 - r.val, by omega⟩
  left_inv Z := by
    funext r
    exact congrArg Z (Fin.ext (by dsimp; omega))
  right_inv Z := by
    funext r
    exact congrArg Z (Fin.ext (by dsimp; omega))

private lemma countTrue_revBool {s : ℕ} (Z : Fin s → Bool) :
    countTrue (revBoolEquiv s Z) = countTrue Z := by
  unfold countTrue
  refine Finset.card_bij (fun i _ => (⟨s - 1 - i.val, by omega⟩ : Fin s))
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun a _ b _ hab => by have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega))
    (fun j hj => ⟨⟨s - 1 - j.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change Z ⟨s - 1 - (s - 1 - j.val), _⟩ = true
        have heq : (⟨s - 1 - (s - 1 - j.val), by omega⟩ : Fin s) = j := Fin.ext (by dsimp; omega)
        rw [heq]; exact (Finset.mem_filter.mp hj).2⟩,
      Fin.ext (by dsimp; omega)⟩)

private lemma bernWeight_revBool {s : ℕ} (p : ℝ) (Z : Fin s → Bool) :
    bernWeight p (revBoolEquiv s Z) = bernWeight p Z := by
  unfold bernWeight; rw [countTrue_revBool]

/-- **Theorem 7 (Wave 267C — Elementary 3-Way Bernoulli Split Upper Bound on `EKL_prob`).**
For EVERY `S ≥ 12` and EVERY `1 ≤ m ≤ S` with `h := m * θ_c - S > 0`:
`EKL_prob S m ≤ 41 * (h + 1) / S ^ (3 / 2 : ℝ)`. -/
theorem theorem_bernoulli_3way_split_EKL_upper
    (S m : ℕ) (hS : 12 ≤ S) (_hm1 : 1 ≤ m) (_hmS : m ≤ S)
    (hh : 0 < (m : ℝ) * θ_c - (S : ℝ)) :
    let h := (m : ℝ) * θ_c - (S : ℝ)
    EKL_prob S m ≤ 41 * (h + 1) / (S : ℝ) ^ ((3 : ℝ) / 2) := by
  intro h
  set s₁ := S / 3
  set s₃ := S / 3
  set s₂ := S - s₁ - s₃
  have hs_sum : s₁ + s₂ + s₃ = S := by omega
  have hs1_pos : 1 ≤ s₁ := by omega
  have hs2_pos : 1 ≤ s₂ := by omega
  have hs3_pos : 1 ≤ s₃ := by omega
  -- 3-way split equivalence `(Fin s₁ → Bool) × (Fin s₂ → Bool) × (Fin s₃ → Bool) ≃ (Fin S → Bool)`
  -- with Block 3 reversed so suffix survival becomes `survPlus h s₃ Z₃`!
  let eq3 : (Fin s₁ → Bool) × (Fin s₂ → Bool) × (Fin s₃ → Bool) ≃ (Fin (s₁ + s₂ + s₃) → Bool) :=
    ((Equiv.prodAssoc (Fin s₁ → Bool) (Fin s₂ → Bool) (Fin s₃ → Bool)).symm.trans
      (((finAddBoolEquiv s₁ s₂).prodCongr (revBoolEquiv s₃)).trans (finAddBoolEquiv (s₁ + s₂) s₃)))
  have hEKL_bound : EKL_prob (s₁ + s₂ + s₃) m ≤
      Q_minus s₁ * ((17 / 20 : ℝ) / Real.sqrt (s₂ : ℝ)) * Q_plus h s₃ := by
    unfold EKL_prob
    -- Reindex via `eq3`.
    have hreidx :
        ∑ Z ∈ EKL_set (s₁ + s₂ + s₃) m, bernWeight p_c Z =
        ∑ p ∈ (Finset.univ : Finset ((Fin s₁ → Bool) × (Fin s₂ → Bool) × (Fin s₃ → Bool))).filter
            (fun p => eq3 p ∈ EKL_set (s₁ + s₂ + s₃) m),
          bernWeight p_c (eq3 p) := by
      symm
      exact Finset.sum_bij (fun p _ => eq3 p)
        (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun a _ b _ hab => eq3.injective hab)
        (fun Z hZ => ⟨eq3.symm Z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hZ⟩, by simp⟩)
        (fun _ _ => rfl)
    rw [hreidx]
    -- Show every `p = (Z₁, Z₂, Z₃)` with `eq3 p ∈ EKL_set` satisfies `survMinus s₁ Z₁`, `survPlus h s₃ Z₃`,
    -- and `countTrue Z₁ + countTrue Z₂ + countTrue Z₃ = m`!
    have hsub :
        (Finset.univ : Finset ((Fin s₁ → Bool) × (Fin s₂ → Bool) × (Fin s₃ → Bool))).filter
          (fun p => eq3 p ∈ EKL_set (s₁ + s₂ + s₃) m) ⊆
        (Finset.univ : Finset ((Fin s₁ → Bool) × (Fin s₂ → Bool) × (Fin s₃ → Bool))).filter
          (fun p => survMinus s₁ p.1 ∧ survPlus h s₃ p.2.2 ∧
            countTrue p.1 + countTrue p.2.1 + countTrue p.2.2 = m) := by
      intro ⟨Z₁, Z₂, Z₃⟩ hp
      have hmem := (Finset.mem_filter.mp hp).2
      unfold EKL_set at hmem
      rcases (Finset.mem_filter.mp hmem).2 with ⟨hcnt_tot, hballot⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have heq_app : eq3 (Z₁, Z₂, Z₃) = Fin.append (Fin.append Z₁ Z₂) (revBoolEquiv s₃ Z₃) := rfl
      have hcnt_eq : countTrue (eq3 (Z₁, Z₂, Z₃)) = countTrue Z₁ + countTrue Z₂ + countTrue Z₃ := by
        rw [heq_app, countTrue_append, countTrue_append, countTrue_revBool]
      refine ⟨?_, ?_, by omega⟩
      · -- Block 1: `survMinus s₁ Z₁`.
        intro t
        have ht := hballot (Fin.castAdd s₃ (Fin.castAdd s₂ t))
        have hpre : countTruePrefix (eq3 (Z₁, Z₂, Z₃)) (t.val + 1) = countTruePrefix Z₁ (t.val + 1) := by
          rw [heq_app, countTruePrefix_append_le _ _ (t.val + 1) (by omega),
              countTruePrefix_append_le _ _ (t.val + 1) (by omega)]
        simpa [hpre] using ht
      · -- Block 3 (reversed): `survPlus h s₃ Z₃`.
        intro r
        -- `countTruePrefix Z (S - (r + 1)) + countTruePrefix Z₃ (r + 1) = m`.
        have hsplit_r : countTruePrefix (eq3 (Z₁, Z₂, Z₃)) (s₁ + s₂ + s₃ - (r.val + 1)) +
            countTruePrefix Z₃ (r.val + 1) = m := by
          rw [← hcnt_tot]
          unfold countTrue countTruePrefix
          set cut := s₁ + s₂ + s₃ - (r.val + 1)
          have hpart : Finset.univ.filter (fun i : Fin (s₁ + s₂ + s₃) => eq3 (Z₁, Z₂, Z₃) i = true) =
              Finset.univ.filter (fun i : Fin (s₁ + s₂ + s₃) => i.val < cut ∧ eq3 (Z₁, Z₂, Z₃) i = true) ∪
              Finset.univ.filter (fun i : Fin (s₁ + s₂ + s₃) => cut ≤ i.val ∧ eq3 (Z₁, Z₂, Z₃) i = true) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            constructor
            · intro hi; rcases lt_or_ge i.val cut with hlt | hge
              · exact Or.inl ⟨hlt, hi⟩
              · exact Or.inr ⟨hge, hi⟩
            · rintro (⟨_, hi⟩ | ⟨_, hi⟩) <;> exact hi
          have hdisj : Disjoint
              (Finset.univ.filter (fun i : Fin (s₁ + s₂ + s₃) => i.val < cut ∧ eq3 (Z₁, Z₂, Z₃) i = true))
              (Finset.univ.filter (fun i : Fin (s₁ + s₂ + s₃) => cut ≤ i.val ∧ eq3 (Z₁, Z₂, Z₃) i = true)) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            have := (Finset.mem_filter.mp h1).2.1
            have := (Finset.mem_filter.mp h2).2.1; omega
          rw [hpart, Finset.card_union_of_disjoint hdisj]
          congr 1
          -- Bijection between `{i ≥ cut | eq3 i = true}` and `{j < r + 1 | Z₃ j = true}`.
          refine Finset.card_bij
            (fun j hj => (⟨s₁ + s₂ + (s₃ - 1 - j.val), by omega⟩ : Fin (s₁ + s₂ + s₃)))
            (fun j hj => ?_)
            (fun a _ b _ hab => by have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega))
            (fun i hi => ?_)
          · rcases (Finset.mem_filter.mp hj).2 with ⟨hjlt, hjtrue⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by omega, ?_⟩
            have hidx : (⟨s₁ + s₂ + (s₃ - 1 - j.val), by omega⟩ : Fin (s₁ + s₂ + s₃)) =
                Fin.natAdd (s₁ + s₂) ⟨s₃ - 1 - j.val, by omega⟩ := rfl
            rw [heq_app, hidx, Fin.append_right]
            dsimp [revBoolEquiv]
            have heq_j : (⟨s₃ - 1 - (s₃ - 1 - j.val), by omega⟩ : Fin s₃) = j := Fin.ext (by dsimp; omega)
            rwa [heq_j]
          · rcases (Finset.mem_filter.mp hi).2 with ⟨hige, hitrue⟩
            set j : Fin s₃ := ⟨s₁ + s₂ + s₃ - 1 - i.val, by have := i.isLt; omega⟩
            refine ⟨j, ?_, Fin.ext (by dsimp [j]; have := i.isLt; omega)⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by dsimp [j]; omega, ?_⟩
            have hidx : i = Fin.natAdd (s₁ + s₂) ⟨s₃ - 1 - j.val, by dsimp [j]; have := i.isLt; omega⟩ := by
              ext; dsimp [j]; have := i.isLt; omega
            rw [heq_app, hidx, Fin.append_right] at hitrue
            dsimp [revBoolEquiv] at hitrue
            have heq_j : (⟨s₃ - 1 - (s₃ - 1 - j.val), by omega⟩ : Fin s₃) = j := Fin.ext (by dsimp; omega)
            rwa [heq_j] at hitrue
        -- Apply `hballot` at index `s₁ + s₂ + s₃ - (r.val + 1) - 1`.
        have hpos_cut : 1 ≤ s₁ + s₂ + s₃ - (r.val + 1) := by have := r.isLt; omega
        have ht := hballot ⟨s₁ + s₂ + s₃ - (r.val + 1) - 1, by omega⟩
        have hcut_val : (s₁ + s₂ + s₃ - (r.val + 1) - 1) + 1 = s₁ + s₂ + s₃ - (r.val + 1) := by omega
        have hcut_r : (((s₁ + s₂ + s₃ - (r.val + 1) - 1 : ℕ) : ℝ) + 1) =
            (S : ℝ) - ((r.val : ℝ) + 1) := by
          have : s₁ + s₂ + s₃ - (r.val + 1) + (r.val + 1) = S := by omega
          have h1 : ((s₁ + s₂ + s₃ - (r.val + 1) : ℕ) : ℝ) + ((r.val : ℝ) + 1) = (S : ℝ) := by
            exact_mod_cast this
          have h2 : (((s₁ + s₂ + s₃ - (r.val + 1) - 1 : ℕ) : ℝ) + 1) =
              ((s₁ + s₂ + s₃ - (r.val + 1) : ℕ) : ℝ) := by exact_mod_cast hcut_val
          linarith
        dsimp only at ht
        rw [hcut_val, hcut_r] at ht
        have hpc_h : p_c * h = (m : ℝ) - p_c * (S : ℝ) := by
          dsimp only [h]
          calc p_c * ((m : ℝ) * θ_c - (S : ℝ)) = (m : ℝ) * (p_c * θ_c) - p_c * (S : ℝ) := by ring
            _ = (m : ℝ) - p_c * (S : ℝ) := by rw [p_c_mul_θ_c, mul_one]
        have hsplit_r' : (countTruePrefix (eq3 (Z₁, Z₂, Z₃)) (s₁ + s₂ + s₃ - (r.val + 1)) : ℝ) +
            (countTruePrefix Z₃ (r.val + 1) : ℝ) = (m : ℝ) := by exact_mod_cast hsplit_r
        linarith
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => bernWeight_nonneg _)) ?_
    -- Factor weight as `bernWeight p_c Z₁ * bernWeight p_c Z₂ * bernWeight p_c Z₃` and sum!
    have hwt : ∀ p : (Fin s₁ → Bool) × (Fin s₂ → Bool) × (Fin s₃ → Bool),
        bernWeight p_c (eq3 p) = bernWeight p_c p.1 * bernWeight p_c p.2.1 * bernWeight p_c p.2.2 := by
      rintro ⟨Z₁, Z₂, Z₃⟩
      change bernWeight p_c (Fin.append (Fin.append Z₁ Z₂) (revBoolEquiv s₃ Z₃)) = _
      rw [bernWeight_append, bernWeight_append, bernWeight_revBool]
    simp_rw [hwt]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hfactor :
        ∑ Z₁ : Fin s₁ → Bool, ∑ p₂₃ : (Fin s₂ → Bool) × (Fin s₃ → Bool),
          (if survMinus s₁ Z₁ ∧ survPlus h s₃ p₂₃.2 ∧ countTrue Z₁ + countTrue p₂₃.1 + countTrue p₂₃.2 = m
            then bernWeight p_c Z₁ * bernWeight p_c p₂₃.1 * bernWeight p_c p₂₃.2 else 0) ≤
        ∑ Z₁ ∈ (Finset.univ : Finset (Fin s₁ → Bool)).filter (survMinus s₁),
          bernWeight p_c Z₁ *
          ∑ Z₃ ∈ (Finset.univ : Finset (Fin s₃ → Bool)).filter (survPlus h s₃),
            (((17 / 20 : ℝ) / Real.sqrt (s₂ : ℝ)) * bernWeight p_c Z₃) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum (fun Z₁ _ => ?_)
      by_cases hs1 : survMinus s₁ Z₁
      · simp only [hs1, true_and, ↓reduceIte, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum (fun Z₃ _ => ?_)
        by_cases hs3 : survPlus h s₃ Z₃
        · simp only [hs3, true_and, ↓reduceIte]
          have hpull :
              ∑ Z₂ : Fin s₂ → Bool,
                (if countTrue Z₁ + countTrue Z₂ + countTrue Z₃ = m
                  then bernWeight p_c Z₁ * bernWeight p_c Z₂ * bernWeight p_c Z₃ else 0) =
              bernWeight p_c Z₁ *
                (∑ Z₂ ∈ (Finset.univ : Finset (Fin s₂ → Bool)).filter
                    (fun Z₂ => countTrue Z₁ + countTrue Z₂ + countTrue Z₃ = m), bernWeight p_c Z₂) *
                bernWeight p_c Z₃ := by
            rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun Z₂ _ => ?_)
            split_ifs <;> ring
          rw [hpull]
          have hmid :
              ∑ Z₂ ∈ (Finset.univ : Finset (Fin s₂ → Bool)).filter
                  (fun Z₂ => countTrue Z₁ + countTrue Z₂ + countTrue Z₃ = m), bernWeight p_c Z₂ ≤
                (17 / 20 : ℝ) / Real.sqrt (s₂ : ℝ) := by
            by_cases hvalid : countTrue Z₁ + countTrue Z₃ ≤ m ∧ m - (countTrue Z₁ + countTrue Z₃) ≤ s₂
            · set j := m - (countTrue Z₁ + countTrue Z₃)
              have hfeq :
                  (Finset.univ : Finset (Fin s₂ → Bool)).filter
                    (fun Z₂ => countTrue Z₁ + countTrue Z₂ + countTrue Z₃ = m) =
                  (Finset.univ : Finset (Fin s₂ → Bool)).filter (fun Z₂ => countTrue Z₂ = j) := by
                ext Z₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
              rw [hfeq, sum_bernWeight_filter_countTrue s₂ j hvalid.2 p_c]
              exact theorem_binomial_mode_point_bound s₂ hs2_pos j hvalid.2
            · have hempty :
                  (Finset.univ : Finset (Fin s₂ → Bool)).filter
                    (fun Z₂ => countTrue Z₁ + countTrue Z₂ + countTrue Z₃ = m) = ∅ := by
                ext Z₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                have := countTrue_le Z₂; omega
              rw [hempty, Finset.sum_empty]; positivity
          have hnn1 := bernWeight_nonneg Z₁
          have hnn3 := bernWeight_nonneg Z₃
          calc bernWeight p_c Z₁ *
                (∑ Z₂ ∈ Finset.univ.filter (fun Z₂ : Fin s₂ → Bool => countTrue Z₁ + countTrue Z₂ + countTrue Z₃ = m),
                  bernWeight p_c Z₂) * bernWeight p_c Z₃
              ≤ bernWeight p_c Z₁ * ((17 / 20 : ℝ) / Real.sqrt (s₂ : ℝ)) * bernWeight p_c Z₃ := by
                apply mul_le_mul_of_nonneg_right _ hnn3
                exact mul_le_mul_of_nonneg_left hmid hnn1
            _ = bernWeight p_c Z₁ * (((17 / 20 : ℝ) / Real.sqrt (s₂ : ℝ)) * bernWeight p_c Z₃) := by ring
        · simp [hs3]
      · simp [hs1]
    refine le_trans hfactor ?_
    have hpull_out :
        ∑ Z₁ ∈ (Finset.univ : Finset (Fin s₁ → Bool)).filter (survMinus s₁),
          bernWeight p_c Z₁ *
            ∑ Z₃ ∈ (Finset.univ : Finset (Fin s₃ → Bool)).filter (survPlus h s₃),
              (((17 / 20 : ℝ) / Real.sqrt (s₂ : ℝ)) * bernWeight p_c Z₃) =
        Q_minus s₁ * ((17 / 20 : ℝ) / Real.sqrt (s₂ : ℝ)) * Q_plus h s₃ := by
      unfold Q_minus Q_plus
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hpull_out]
  rw [← hs_sum]
  refine le_trans hEKL_bound ?_
  -- Apply Theorem 6(c) to `Q_minus s₁` and `Q_plus h s₃`.
  have hQ1 := (theorem_finset_optional_stopping_and_triangle_bootstrap.2.2 s₁ hs1_pos h hh.le).1
  have hQ3 := (theorem_finset_optional_stopping_and_triangle_bootstrap.2.2 s₃ hs3_pos h hh.le).2
  have hQ1_nn : 0 ≤ Q_minus s₁ := Finset.sum_nonneg (fun Z _ => bernWeight_nonneg Z)
  have hQ3_nn : 0 ≤ Q_plus h s₃ := Finset.sum_nonneg (fun Z _ => bernWeight_nonneg Z)
  have hstep_Q : Q_minus s₁ * ((17 / 20 : ℝ) / Real.sqrt (s₂ : ℝ)) * Q_plus h s₃ ≤
      (3 / Real.sqrt (s₁ : ℝ)) * ((17 / 20 : ℝ) / Real.sqrt (s₂ : ℝ)) * (3 * (h + 1) / Real.sqrt (s₃ : ℝ)) := by
    apply mul_le_mul _ hQ3 hQ3_nn (by positivity)
    exact mul_le_mul_of_nonneg_right hQ1 (by positivity)
  refine le_trans hstep_Q ?_
  rw [hs_sum]
  -- Algebraic bound: `96 * S^3 ≤ 14^3 * (s₁ * s₂ * s₃)` for ALL `S ≥ 12`!
  have hcube : 96 * S ^ 3 ≤ 14 ^ 3 * (s₁ * s₂ * s₃) := by
    have hmod : S = 3 * s₁ ∨ S = 3 * s₁ + 1 ∨ S = 3 * s₁ + 2 := by omega
    have hs1_ge4 : 4 ≤ s₁ := by omega
    rcases hmod with h0 | h1 | h2
    · have hs2 : s₂ = s₁ := by omega
      have hs3 : s₃ = s₁ := rfl
      rw [h0, hs2, hs3]; nlinarith
    · have hs2 : s₂ = s₁ + 1 := by omega
      have hs3 : s₃ = s₁ := rfl
      rw [h1, hs2, hs3]
      have hdiff : (14 ^ 3 * (s₁ * (s₁ + 1) * s₁) : ℤ) - 96 * (3 * (s₁ : ℤ) + 1) ^ 3 =
          152 * (s₁ : ℤ) ^ 3 + 152 * (s₁ : ℤ) ^ 2 - 864 * (s₁ : ℤ) - 96 := by ring
      have hs1_z : (4 : ℤ) ≤ (s₁ : ℤ) := by exact_mod_cast hs1_ge4
      have hge0 : (0 : ℤ) ≤ 152 * (s₁ : ℤ) ^ 3 + 152 * (s₁ : ℤ) ^ 2 - 864 * (s₁ : ℤ) - 96 := by
        nlinarith [sq_nonneg ((s₁ : ℤ) - 4)]
      have hge_z : (96 * (3 * (s₁ : ℤ) + 1) ^ 3 : ℤ) ≤ 14 ^ 3 * ((s₁ : ℤ) * ((s₁ : ℤ) + 1) * (s₁ : ℤ)) := by
        linarith
      exact_mod_cast hge_z
    · have hs2 : s₂ = s₁ + 2 := by omega
      have hs3 : s₃ = s₁ := rfl
      rw [h2, hs2, hs3]
      have hdiff : (14 ^ 3 * (s₁ * (s₁ + 2) * s₁) : ℤ) - 96 * (3 * (s₁ : ℤ) + 2) ^ 3 =
          ((s₁ : ℤ) - 4) * (152 * (s₁ : ℤ) ^ 2 + 912 * (s₁ : ℤ) + 192) := by ring
      have hge0 : (0 : ℤ) ≤ ((s₁ : ℤ) - 4) * (152 * (s₁ : ℤ) ^ 2 + 912 * (s₁ : ℤ) + 192) := by
        have hs1_z : (4 : ℤ) ≤ (s₁ : ℤ) := by exact_mod_cast hs1_ge4
        nlinarith
      have hge_z : (96 * (3 * (s₁ : ℤ) + 2) ^ 3 : ℤ) ≤ 14 ^ 3 * ((s₁ : ℤ) * ((s₁ : ℤ) + 2) * (s₁ : ℤ)) := by
        linarith
      exact_mod_cast hge_z
  -- Convert `S ^ (3 / 2 : ℝ) = Real.sqrt (S ^ 3)`.
  have hS_pos : (0 : ℝ) < (S : ℝ) := by positivity
  have hrpow : (S : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt ((S : ℝ) ^ 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (S : ℝ) 3, ← Real.rpow_mul hS_pos.le]
    norm_num
  rw [hrpow]
  have hden_pos : 0 < Real.sqrt (s₁ : ℝ) * Real.sqrt (s₂ : ℝ) * Real.sqrt (s₃ : ℝ) := by positivity
  have hrew : (3 / Real.sqrt (s₁ : ℝ)) * ((17 / 20 : ℝ) / Real.sqrt (s₂ : ℝ)) * (3 * (h + 1) / Real.sqrt (s₃ : ℝ)) =
      ((9 * 17 / 20 : ℝ) * (h + 1)) / (Real.sqrt (s₁ : ℝ) * Real.sqrt (s₂ : ℝ) * Real.sqrt (s₃ : ℝ)) := by
    ring
  rw [hrew, div_le_div_iff₀ hden_pos (Real.sqrt_pos.mpr (by positivity))]
  have hnum_le : (9 * 17 / 20 : ℝ) * Real.sqrt ((S : ℝ) ^ 3) ≤
      41 * (Real.sqrt (s₁ : ℝ) * Real.sqrt (s₂ : ℝ) * Real.sqrt (s₃ : ℝ)) := by
    have hsq : ((9 * 17 / 20 : ℝ) * Real.sqrt ((S : ℝ) ^ 3)) ^ 2 ≤
        (41 * (Real.sqrt (s₁ : ℝ) * Real.sqrt (s₂ : ℝ) * Real.sqrt (s₃ : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
      have hcube_r : 96 * (S : ℝ) ^ 3 ≤ 14 ^ 3 * ((s₁ : ℝ) * (s₂ : ℝ) * (s₁ : ℝ)) := by
        exact_mod_cast hcube
      have hconst : (9 * 17 / 20 : ℝ) ^ 2 * 14 ^ 3 ≤ 41 ^ 2 * 96 := by norm_num
      have hpos_p : (0 : ℝ) ≤ (s₁ : ℝ) * (s₂ : ℝ) * (s₁ : ℝ) := by positivity
      nlinarith
    have habs := sq_le_sq.mp hsq
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at habs
    exact habs
  have hh1 : 0 ≤ h + 1 := by linarith
  calc (9 * 17 / 20 : ℝ) * (h + 1) * Real.sqrt ((S : ℝ) ^ 3)
      = (h + 1) * ((9 * 17 / 20 : ℝ) * Real.sqrt ((S : ℝ) ^ 3)) := by ring
    _ ≤ (h + 1) * (41 * (Real.sqrt (s₁ : ℝ) * Real.sqrt (s₂ : ℝ) * Real.sqrt (s₃ : ℝ))) :=
        mul_le_mul_of_nonneg_left hnum_le hh1
    _ = 41 * (h + 1) * (Real.sqrt (s₁ : ℝ) * Real.sqrt (s₂ : ℝ) * Real.sqrt (s₃ : ℝ)) := by ring

/-! ### Theorem 8 (Skip-Free Cycle Lemma + Robbins–KL Lower Bound on `EKL_prob L K`) -/

/-- Cyclic rotation of a Boolean word `Z : Fin L → Bool` by shift `r : Fin L`. -/
private def rotBool {L : ℕ} (r : Fin L) (Z : Fin L → Bool) : Fin L → Bool :=
  fun i => Z ⟨(r.val + i.val) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩

private lemma countTrue_rotBool {L : ℕ} (r : Fin L) (Z : Fin L → Bool) :
    countTrue (rotBool r Z) = countTrue Z := by
  have hLpos : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  unfold countTrue
  refine Finset.card_bij (fun i _ => (⟨(r.val + i.val) % L, Nat.mod_lt _ hLpos⟩ : Fin L))
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun a _ b _ hab => by
      have hmod : (r.val + a.val) % L = (r.val + b.val) % L := congrArg Fin.val hab
      have ha := a.isLt; have hb := b.isLt; have hr := r.isLt
      have hsub : a.val = b.val := by
        have h1 : r.val + a.val = L * ((r.val + a.val) / L) + (r.val + a.val) % L :=
          (Nat.div_add_mod _ _).symm
        have h2 : r.val + b.val = L * ((r.val + b.val) / L) + (r.val + b.val) % L :=
          (Nat.div_add_mod _ _).symm
        have hq1 : (r.val + a.val) / L ≤ 1 := by
          have : r.val + a.val < 2 * L := by omega
          exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hLpos).mpr (by omega))
        have hq2 : (r.val + b.val) / L ≤ 1 := by
          have : r.val + b.val < 2 * L := by omega
          exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hLpos).mpr (by omega))
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq1 with hqa | hqa <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq2 with hqb | hqb
        · rw [hqa] at h1; rw [hqb] at h2; simp at h1 h2; omega
        · rw [hqa] at h1; rw [hqb] at h2; simp at h1 h2; omega
        · rw [hqa] at h1; rw [hqb] at h2; simp at h1 h2; omega
        · rw [hqa] at h1; rw [hqb] at h2; simp at h1 h2; omega
      exact Fin.ext hsub)
    (fun j hj => by
      set i : Fin L := ⟨(L - r.val + j.val) % L, Nat.mod_lt _ hLpos⟩
      have hback : (r.val + i.val) % L = j.val := by
        dsimp only [i]
        rw [Nat.add_mod_mod]
        have hsum : r.val + (L - r.val + j.val) = j.val + L := by have := r.isLt; omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext hback⟩
      unfold rotBool
      have hfin : (⟨(r.val + i.val) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = j := Fin.ext hback
      rw [hfin]
      exact (Finset.mem_filter.mp hj).2)

/-- `rotBool r` is a bijection on `Fin L → Bool` with inverse `rotBool ⟨(L - r) % L, _⟩`. -/
private def rotBoolEquiv {L : ℕ} (r : Fin L) : (Fin L → Bool) ≃ (Fin L → Bool) where
  toFun := rotBool r
  invFun := rotBool ⟨(L - r.val) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩
  left_inv Z := by
    have hLpos : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
    funext i
    unfold rotBool
    apply congrArg Z
    apply Fin.ext
    dsimp only
    rw [Nat.add_mod_mod]
    have h1 : (r.val + ((L - r.val) % L + i.val)) % L = (r.val + (L - r.val) + i.val) % L := by
      simp only [Nat.add_mod, Nat.mod_mod, add_assoc]
    rw [h1, show r.val + (L - r.val) + i.val = i.val + L by have := r.isLt; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv Z := by
    have hLpos : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
    funext i
    unfold rotBool
    apply congrArg Z
    apply Fin.ext
    dsimp only
    rw [Nat.add_mod_mod, Nat.mod_add_mod]
    rw [← add_assoc, show L - r.val + r.val + i.val = i.val + L by have := r.isLt; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Existence of the largest minimizer of `f : ℕ → ℝ` on a nonempty interval `Finset.Icc a b`. -/
private lemma exists_largest_min_on_Icc (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∃ r ∈ Finset.Icc a b,
      (∀ s ∈ Finset.Icc a b, f r ≤ f s) ∧
      (∀ s ∈ Finset.Icc a b, r < s → f r < f s) := by
  have hne : (Finset.Icc a b).Nonempty := Finset.nonempty_Icc.mpr hab
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := Finset.exists_min_image (Finset.Icc a b) f hne
  set M := (Finset.Icc a b).filter (fun s => f s = f r₀)
  have hM_ne : M.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨hr₀_mem, rfl⟩⟩
  set r := M.max' hM_ne
  have hr_M : r ∈ M := Finset.max'_mem M hM_ne
  have hr_Icc : r ∈ Finset.Icc a b := (Finset.mem_filter.mp hr_M).1
  have hr_eq : f r = f r₀ := (Finset.mem_filter.mp hr_M).2
  refine ⟨r, hr_Icc, fun s hs => by rw [hr_eq]; exact hr₀_min s hs, fun s hs hlt => ?_⟩
  have hle : f r ≤ f s := by rw [hr_eq]; exact hr₀_min s hs
  have hne_val : f s ≠ f r₀ := by
    intro heq
    have hs_M : s ∈ M := Finset.mem_filter.mpr ⟨hs, heq⟩
    have : s ≤ r := Finset.le_max' M s hs_M
    omega
  exact lt_of_le_of_ne hle (by rw [hr_eq]; exact Ne.symm hne_val)

/-- Exact Generalized Raney / Skip-Free Cycle Lemma cardinality lower bound:
for every `L ≥ 1`, `K ≤ L` with `d₀ := K * θ_c - L > 0`,
`(EKL_set L K).card * L ≥ ⌈d₀ / (θ_c - 1)⌉₊ * (L.choose K)`. -/
private lemma skip_free_cycle_lemma_ceil (L K : ℕ) (hL : 1 ≤ L) (hKL : K ≤ L)
    (hd : 0 < (K : ℝ) * θ_c - (L : ℝ)) :
    let d₀ := (K : ℝ) * θ_c - (L : ℝ)
    (⌈d₀ / (θ_c - 1)⌉₊ : ℝ) * (L.choose K : ℝ) ≤ ((EKL_set L K).card : ℝ) * (L : ℝ) := by
  intro d₀
  have hLpos : 0 < L := by omega
  have hp_pos : 0 < p_c := lt_trans (by norm_num) p_c_bounds.1
  have hq_pos : 0 < q_c := lt_trans (by norm_num) q_c_bounds.1
  have hpc_d0_eq : p_c * d₀ = (K : ℝ) - p_c * (L : ℝ) := by
    dsimp only [d₀]
    calc p_c * ((K : ℝ) * θ_c - (L : ℝ)) = (K : ℝ) * (p_c * θ_c) - p_c * (L : ℝ) := by ring
      _ = (K : ℝ) - p_c * (L : ℝ) := by rw [p_c_mul_θ_c, mul_one]
  have hpc_d0_pos : 0 < p_c * d₀ := mul_pos hp_pos hd
  -- Step 1: Every `Z : Fin L → Bool` with `countTrue Z = K` has at least `⌈d₀ / (θ_c - 1)⌉₊`
  -- admissible cyclic shifts `r : Fin L` such that `rotBool r Z ∈ EKL_set L K`.
  have hper_Z : ∀ Z : Fin L → Bool, countTrue Z = K →
      ⌈d₀ / (θ_c - 1)⌉₊ ≤ (Finset.univ.filter (fun r : Fin L => rotBool r Z ∈ EKL_set L K)).card := by
    intro Z hZK
    let Zper : ℕ → Bool := fun t => Z ⟨t % L, Nat.mod_lt t hLpos⟩
    let U : ℕ → ℝ := fun t => (∑ s ∈ Finset.range t, if Zper s then (1 : ℝ) else 0) - p_c * (t : ℝ)
    have hU_succ : ∀ t : ℕ, U (t + 1) = U t + if Zper t then q_c else -p_c := by
      intro t
      dsimp only [U]
      rw [Finset.sum_range_succ]
      push_cast; unfold q_c
      cases Zper t <;> simp <;> ring
    have hsum_period : ∀ t : ℕ, (∑ s ∈ Finset.range L, if Zper (t + s) then (1 : ℝ) else 0) = (K : ℝ) := by
      intro t
      have h1 : (∑ s ∈ Finset.range L, if Zper (t + s) then (1 : ℝ) else 0) =
          (countTrue (rotBool ⟨t % L, Nat.mod_lt t hLpos⟩ Z) : ℝ) := by
        unfold countTrue
        rw [Finset.card_filter, Nat.cast_sum]
        symm
        refine Finset.sum_bij (fun i _ => i.val)
          (fun i _ => Finset.mem_range.mpr i.isLt)
          (fun a _ b _ hab => Fin.ext hab)
          (fun s hs => ⟨⟨s, Finset.mem_range.mp hs⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ => ?_)
        simp only [rotBool, Zper, Nat.mod_add_mod, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [h1, countTrue_rotBool, hZK]
    have hU_per : ∀ t : ℕ, U (t + L) = U t + p_c * d₀ := by
      intro t
      dsimp only [U]
      rw [Finset.sum_range_add, hsum_period t, hpc_d0_eq]
      push_cast; ring
    have hU_per_mul : ∀ q t : ℕ, U (q * L + t) = U t + (q : ℝ) * (p_c * d₀) := by
      intro q
      induction q with
      | zero => intro t; simp
      | succ q ih =>
        intro t
        rw [show (q + 1) * L + t = (q * L + t) + L by ring, hU_per, ih]
        push_cast; ring
    -- Strict post-minima yield admissible cyclic shifts in `EKL_set L K`.
    have hpost_mem : ∀ t : ℕ, (∀ s, t < s → U t < U s) →
        rotBool ⟨t % L, Nat.mod_lt t hLpos⟩ Z ∈ EKL_set L K := by
      intro t hpost
      unfold EKL_set
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, by rw [countTrue_rotBool, hZK], ?_⟩
      intro i
      have hgt := hpost (t + (i.val + 1)) (by omega)
      have hpre_eq : (countTruePrefix (rotBool ⟨t % L, Nat.mod_lt t hLpos⟩ Z) (i.val + 1) : ℝ) =
          ∑ s ∈ Finset.range (i.val + 1), if Zper (t + s) then (1 : ℝ) else 0 := by
        unfold countTruePrefix
        rw [Finset.card_filter, Nat.cast_sum]
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        have hfilt : ∑ x : Fin L, (if x.val < i.val + 1 ∧ rotBool ⟨t % L, Nat.mod_lt t hLpos⟩ Z x = true
              then (1 : ℝ) else 0) =
            ∑ x ∈ Finset.univ.filter (fun x : Fin L => x.val < i.val + 1),
              (if rotBool ⟨t % L, Nat.mod_lt t hLpos⟩ Z x = true then (1 : ℝ) else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          by_cases hx : x.val < i.val + 1 <;> simp [hx]
        rw [hfilt]
        refine Finset.sum_bij (fun x _ => x.val)
          (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
          (fun a _ b _ hab => Fin.ext hab)
          (fun s hs => ⟨⟨s, by have := Finset.mem_range.mp hs; have := i.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hs⟩, rfl⟩)
          (fun x _ => ?_)
        simp only [rotBool, Zper, Nat.mod_add_mod]
      have hdiff : U (t + (i.val + 1)) - U t =
          (∑ s ∈ Finset.range (i.val + 1), if Zper (t + s) then (1 : ℝ) else 0) -
            p_c * ((i.val : ℝ) + 1) := by
        dsimp only [U]
        rw [Finset.sum_range_add]
        push_cast; ring
      linarith
    -- Pick `r₀`, the largest minimizer of `U` on `Icc 0 (L - 1)`.
    obtain ⟨r₀, hr₀_Icc, hr₀_min, hr₀_strict⟩ := exists_largest_min_on_Icc U 0 (L - 1) (by omega)
    have hr₀_lt : r₀ < L := by have := (Finset.mem_Icc.mp hr₀_Icc).2; omega
    have hr₀_post : ∀ s, r₀ < s → U r₀ < U s := by
      intro s hs
      by_cases hslt : s < L
      · exact hr₀_strict s (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩) hs
      · have hq_pos_n : 1 ≤ s / L := Nat.div_pos (by omega) hLpos
        have hm_Icc : s % L ∈ Finset.Icc 0 (L - 1) :=
          Finset.mem_Icc.mpr ⟨Nat.zero_le _, by have := Nat.mod_lt s hLpos; omega⟩
        have hdecomp : s = (s / L) * L + s % L := by
          have := Nat.div_add_mod s L; linarith [mul_comm L (s / L)]
        rw [hdecomp, hU_per_mul]
        have hmin := hr₀_min (s % L) hm_Icc
        have hq_r : (1 : ℝ) ≤ ((s / L : ℕ) : ℝ) := by exact_mod_cast hq_pos_n
        nlinarith
    -- Downward induction on `d = r₀ + L - r`: every strict post-minimum `r ∈ [r₀, r₀ + L]`
    -- satisfies `U (r₀ + L) - U r ≤ q_c * #{t ∈ Ico r (r₀ + L) | strict post-min}`.
    have hladder : ∀ d : ℕ, ∀ r : ℕ, r₀ + L - r = d → r₀ ≤ r → r ≤ r₀ + L →
        (∀ s, r < s → U r < U s) →
        U (r₀ + L) - U r ≤
          q_c * (((Finset.Ico r (r₀ + L)).filter (fun t => ∀ s, t < s → U t < U s)).card : ℝ) := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro r hd_eq hr_ge hr_le hr_post
        by_cases heq : r = r₀ + L
        · subst heq; simp
        · have hr_lt : r < r₀ + L := by omega
          obtain ⟨r', hr'_Icc, hr'_min, hr'_strict⟩ :=
            exists_largest_min_on_Icc U (r + 1) (r₀ + L) (by omega)
          have hr'_ge : r + 1 ≤ r' := (Finset.mem_Icc.mp hr'_Icc).1
          have hr'_le : r' ≤ r₀ + L := (Finset.mem_Icc.mp hr'_Icc).2
          have hr'_post : ∀ s, r' < s → U r' < U s := by
            intro s hs
            by_cases hsle : s ≤ r₀ + L
            · exact hr'_strict s (Finset.mem_Icc.mpr ⟨by omega, hsle⟩) hs
            · have hs_gt : r₀ + L < s := by omega
              set k := s - (r₀ + L)
              have hk_pos : 1 ≤ k := by omega
              have hs_eq : s = (r₀ + k) + L := by omega
              rw [hs_eq, hU_per]
              have h1 : U r₀ < U (r₀ + k) := hr₀_post (r₀ + k) (by omega)
              have h2 : U r' ≤ U (r₀ + L) := hr'_min (r₀ + L) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
              rw [hU_per] at h2
              linarith
          -- Since `r` is a strict post-minimum, `Zper r = true` and `U r' ≤ U (r + 1) = U r + q_c`.
          have hZr : Zper r = true := by
            have h1 := hr_post (r + 1) (by omega)
            rw [hU_succ] at h1
            cases hzb : Zper r
            · rw [hzb] at h1; simp at h1; linarith
            · rfl
          have hstep_U : U r' ≤ U r + q_c := by
            have h1 := hr'_min (r + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
            rw [hU_succ, hZr] at h1; simpa using h1
          have hih := ih (r₀ + L - r') (by omega) r' rfl (by omega) hr'_le hr'_post
          have hcard_ge :
              1 + ((Finset.Ico r' (r₀ + L)).filter (fun t => ∀ s, t < s → U t < U s)).card ≤
              ((Finset.Ico r (r₀ + L)).filter (fun t => ∀ s, t < s → U t < U s)).card := by
            have hsub : insert r ((Finset.Ico r' (r₀ + L)).filter (fun t => ∀ s, t < s → U t < U s)) ⊆
                (Finset.Ico r (r₀ + L)).filter (fun t => ∀ s, t < s → U t < U s) := by
              intro t ht
              rcases Finset.mem_insert.mp ht with rfl | ht'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hr_lt⟩, hr_post⟩
              · rcases Finset.mem_filter.mp ht' with ⟨htI, htP⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp htI).1; omega,
                  (Finset.mem_Ico.mp htI).2⟩, htP⟩
            have hnotmem : r ∉ (Finset.Ico r' (r₀ + L)).filter (fun t => ∀ s, t < s → U t < U s) := by
              intro hm
              have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1; omega
            have hle := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hnotmem] at hle
            omega
          have hcard_r : (1 : ℝ) +
              (((Finset.Ico r' (r₀ + L)).filter (fun t => ∀ s, t < s → U t < U s)).card : ℝ) ≤
              (((Finset.Ico r (r₀ + L)).filter (fun t => ∀ s, t < s → U t < U s)).card : ℝ) := by
            exact_mod_cast hcard_ge
          nlinarith
    have hbase := hladder L r₀ (by omega) le_rfl (by omega) hr₀_post
    rw [hU_per, add_sub_cancel_left] at hbase
    -- Map `Ico r₀ (r₀ + L)` injectively into `Fin L` via `t ↦ ⟨t % L, _⟩`.
    have hcard_map :
        ((Finset.Ico r₀ (r₀ + L)).filter (fun t => ∀ s, t < s → U t < U s)).card ≤
        (Finset.univ.filter (fun r : Fin L => rotBool r Z ∈ EKL_set L K)).card := by
      refine Finset.card_le_card_of_injOn (fun t => (⟨t % L, Nat.mod_lt t hLpos⟩ : Fin L))
        (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpost_mem t (Finset.mem_filter.mp ht).2⟩)
        (fun a ha b hb hab => ?_)
      have hmod : a % L = b % L := congrArg Fin.val hab
      have haI := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
      have hbI := Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1
      have hda := (Nat.div_add_mod a L).symm
      have hdb := (Nat.div_add_mod b L).symm
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hq : a / L < b / L := by
          by_contra hle; have : a / L ≥ b / L := by omega
          have : L * (a / L) ≥ L * (b / L) := Nat.mul_le_mul_left L this
          omega
        have : L * (a / L) + L ≤ L * (b / L) := by
          have : a / L + 1 ≤ b / L := hq
          nlinarith
        omega
      · have hq : b / L < a / L := by
          by_contra hle; have : b / L ≥ a / L := by omega
          have : L * (b / L) ≥ L * (a / L) := Nat.mul_le_mul_left L this
          omega
        have : L * (b / L) + L ≤ L * (a / L) := by
          have : b / L + 1 ≤ a / L := hq
          nlinarith
        omega
    have hcard_r : (((Finset.Ico r₀ (r₀ + L)).filter (fun t => ∀ s, t < s → U t < U s)).card : ℝ) ≤
        ((Finset.univ.filter (fun r : Fin L => rotBool r Z ∈ EKL_set L K)).card : ℝ) := by
      exact_mod_cast hcard_map
    have hdiv_le : d₀ / (θ_c - 1) ≤
        ((Finset.univ.filter (fun r : Fin L => rotBool r Z ∈ EKL_set L K)).card : ℝ) := by
      rw [← q_c_div_p_c, div_div_eq_mul_div, mul_comm d₀ p_c, div_le_iff₀ hq_pos]
      nlinarith
    exact Nat.ceil_le.mpr hdiv_le
  -- Step 2: Double counting over `(Z, r)` with `countTrue Z = K`.
  have hdouble :
      ∑ Z ∈ (Finset.univ : Finset (Fin L → Bool)).filter (fun Z => countTrue Z = K),
        (Finset.univ.filter (fun r : Fin L => rotBool r Z ∈ EKL_set L K)).card =
      L * (EKL_set L K).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ r : Fin L,
        ∑ Z ∈ (Finset.univ : Finset (Fin L → Bool)).filter (fun Z => countTrue Z = K),
          (if rotBool r Z ∈ EKL_set L K then 1 else 0) = (EKL_set L K).card := by
      intro r
      rw [← Finset.card_filter]
      refine Finset.card_bij (fun Z _ => rotBool r Z)
        (fun Z hZ => (Finset.mem_filter.mp hZ).2)
        (fun a _ b _ hab => (rotBoolEquiv r).injective hab)
        (fun W hW => ⟨(rotBoolEquiv r).symm W, ?_, (rotBoolEquiv r).apply_symm_apply W⟩)
      have hcntW : countTrue W = K := by
        unfold EKL_set at hW; exact (Finset.mem_filter.mp hW).2.1
      have hcnt_inv : countTrue ((rotBoolEquiv r).symm W) = K := by
        change countTrue (rotBool _ W) = K
        rw [countTrue_rotBool, hcntW]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcnt_inv⟩, ?_⟩
      change (rotBoolEquiv r) ((rotBoolEquiv r).symm W) ∈ EKL_set L K
      rwa [(rotBoolEquiv r).apply_symm_apply]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- Step 3: Combine Steps 1 & 2 with `#{Z | countTrue Z = K} = L.choose K`.
  have hcard_choose :
      ((Finset.univ : Finset (Fin L → Bool)).filter (fun Z => countTrue Z = K)).card = L.choose K := by
    have h1 := sum_bernWeight_filter_countTrue L K hKL (1 / 2 : ℝ)
    -- Direct powersetCard bijection:
    have hbij : ((Finset.univ : Finset (Fin L → Bool)).filter (fun Z => countTrue Z = K)).card =
        (Finset.powersetCard K (Finset.univ : Finset (Fin L))).card := by
      refine Finset.card_bij (fun Z _ => Finset.univ.filter (fun i : Fin L => Z i = true))
        (fun Z hZ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hZ).2⟩)
        (fun Z₁ _ Z₂ _ heq => by
          ext i
          have hmem : i ∈ Finset.univ.filter (fun k : Fin L => Z₁ k = true) ↔
              i ∈ Finset.univ.filter (fun k : Fin L => Z₂ k = true) := by rw [heq]
          simpa using hmem)
        (fun S hS => ⟨fun i => decide (i ∈ S), ?_, by ext i; simp⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : Finset.univ.filter (fun i : Fin L => decide (i ∈ S) = true) = S := by ext i; simp
      unfold countTrue; rw [this]; exact (Finset.mem_powersetCard.mp hS).2
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hnat_ineq : ⌈d₀ / (θ_c - 1)⌉₊ * L.choose K ≤ L * (EKL_set L K).card := by
    rw [← hdouble, ← hcard_choose, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun Z hZ => hper_Z Z (Finset.mem_filter.mp hZ).2)
  have hcast : ((⌈d₀ / (θ_c - 1)⌉₊ * L.choose K : ℕ) : ℝ) ≤ ((L * (EKL_set L K).card : ℕ) : ℝ) := by
    exact_mod_cast hnat_ineq
  push_cast at hcast
  linarith

/-- Reusable Robbins–Stirling + KL lower bound for binomial point mass at `K > p_c * L` (`1 ≤ K < L`):
`(L.choose K) * p_c^K * q_c^(L - K) ≥
  exp(-(1/(12K) + 1/(12(L-K)))) / √(2π p_c q_c L) * exp(-p_c d₀^2 / (q_c L))`. -/
private lemma binom_prob_lower_robbins_kl (L K : ℕ) (hK1 : 1 ≤ K) (hKL : K < L)
    (hd : 0 < (K : ℝ) * θ_c - (L : ℝ)) :
    let d₀ := (K : ℝ) * θ_c - (L : ℝ)
    (Real.exp (-(1 / (12 * (K : ℝ)) + 1 / (12 * ((L - K : ℕ) : ℝ)))) /
      Real.sqrt (2 * Real.pi * p_c * q_c * (L : ℝ))) *
      Real.exp (-(p_c * d₀ ^ 2) / (q_c * (L : ℝ))) ≤
    (L.choose K : ℝ) * p_c ^ K * q_c ^ (L - K) := by
  intro d₀
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hLK_ge1 : 1 ≤ L - K := by omega
  have hLKpos : (0 : ℝ) < ((L - K : ℕ) : ℝ) := by exact_mod_cast hLK_ge1
  have hLK_eq : ((L - K : ℕ) : ℝ) = (L : ℝ) - (K : ℝ) := Nat.cast_sub (le_of_lt hKL)
  have hp_pos : 0 < p_c := lt_trans (by norm_num) p_c_bounds.1
  have hq_pos : 0 < q_c := lt_trans (by norm_num) q_c_bounds.1
  have hL_lb := Stirling.le_factorial_stirling L
  have hK_ub := factorial_le_stirling_robbins K hK1
  have hLK_ub := factorial_le_stirling_robbins (L - K) hLK_ge1
  have hchoose_eq : (L.choose K : ℝ) =
      (L.factorial : ℝ) / ((K.factorial : ℝ) * ((L - K).factorial : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (le_of_lt hKL)
    have hcast : ((L.choose K : ℕ) : ℝ) * ((K.factorial : ℕ) : ℝ) * (((L - K).factorial : ℕ) : ℝ) =
        (L.factorial : ℝ) := by exact_mod_cast hnat
    have hden_ne : (K.factorial : ℝ) * ((L - K).factorial : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hden_ne]; linarith
  -- Step 1: KL divergence upper bound `D_KL(K/L ‖ p_c) * L ≤ p_c * d₀^2 / (q_c * L)`.
  have hkl : Real.exp (-(p_c * d₀ ^ 2) / (q_c * (L : ℝ))) ≤
      ((L : ℝ) * p_c / (K : ℝ)) ^ K * ((L : ℝ) * q_c / ((L - K : ℕ) : ℝ)) ^ (L - K) := by
    have hlog1 := Real.log_le_sub_one_of_pos (show 0 < (K : ℝ) / ((L : ℝ) * p_c) by positivity)
    have hlog2 := Real.log_le_sub_one_of_pos (show 0 < ((L - K : ℕ) : ℝ) / ((L : ℝ) * q_c) by positivity)
    have hD_le :
        (K : ℝ) * Real.log ((K : ℝ) / ((L : ℝ) * p_c)) +
        ((L - K : ℕ) : ℝ) * Real.log (((L - K : ℕ) : ℝ) / ((L : ℝ) * q_c)) ≤
        p_c * d₀ ^ 2 / (q_c * (L : ℝ)) := by
      have h1 : (K : ℝ) * Real.log ((K : ℝ) / ((L : ℝ) * p_c)) ≤
          (K : ℝ) * ((K : ℝ) / ((L : ℝ) * p_c) - 1) :=
        mul_le_mul_of_nonneg_left hlog1 hKpos.le
      have h2 : ((L - K : ℕ) : ℝ) * Real.log (((L - K : ℕ) : ℝ) / ((L : ℝ) * q_c)) ≤
          ((L - K : ℕ) : ℝ) * (((L - K : ℕ) : ℝ) / ((L : ℝ) * q_c) - 1) :=
        mul_le_mul_of_nonneg_left hlog2 hLKpos.le
      have halg :
          (K : ℝ) * ((K : ℝ) / ((L : ℝ) * p_c) - 1) +
          ((L - K : ℕ) : ℝ) * (((L - K : ℕ) : ℝ) / ((L : ℝ) * q_c) - 1) =
          p_c * d₀ ^ 2 / (q_c * (L : ℝ)) := by
        have hpc_d0 : p_c * d₀ = (K : ℝ) - p_c * (L : ℝ) := by
          dsimp only [d₀]
          calc p_c * ((K : ℝ) * θ_c - (L : ℝ)) = (K : ℝ) * (p_c * θ_c) - p_c * (L : ℝ) := by ring
            _ = (K : ℝ) - p_c * (L : ℝ) := by rw [p_c_mul_θ_c, mul_one]
        have hsq : p_c * d₀ ^ 2 = ((K : ℝ) - p_c * (L : ℝ)) ^ 2 / p_c := by
          rw [eq_div_iff hp_pos.ne']
          calc p_c * d₀ ^ 2 * p_c = (p_c * d₀) ^ 2 := by ring
            _ = ((K : ℝ) - p_c * (L : ℝ)) ^ 2 := by rw [hpc_d0]
        rw [hsq, hLK_eq]
        have hq_def : q_c = 1 - p_c := rfl
        field_simp [hLpos.ne', hp_pos.ne', hq_pos.ne']
        rw [hq_def]; ring
      linarith
    have hlog_rhs :
        Real.log (((L : ℝ) * p_c / (K : ℝ)) ^ K * ((L : ℝ) * q_c / ((L - K : ℕ) : ℝ)) ^ (L - K)) =
        -((K : ℝ) * Real.log ((K : ℝ) / ((L : ℝ) * p_c)) +
          ((L - K : ℕ) : ℝ) * Real.log (((L - K : ℕ) : ℝ) / ((L : ℝ) * q_c))) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
          Real.log_div (by positivity) hKpos.ne', Real.log_div (by positivity) hLKpos.ne',
          Real.log_div hKpos.ne' (by positivity), Real.log_div hLKpos.ne' (by positivity)]
      ring
    have hlog_le : Real.log (Real.exp (-(p_c * d₀ ^ 2) / (q_c * (L : ℝ)))) ≤
        Real.log (((L : ℝ) * p_c / (K : ℝ)) ^ K * ((L : ℝ) * q_c / ((L - K : ℕ) : ℝ)) ^ (L - K)) := by
      rw [Real.log_exp, hlog_rhs]
      have : -(p_c * d₀ ^ 2) / (q_c * (L : ℝ)) = -(p_c * d₀ ^ 2 / (q_c * (L : ℝ))) := by ring
      linarith
    exact (Real.log_le_log_iff (Real.exp_pos _) (by positivity)).mp hlog_le
  -- Step 2: `K * (L - K) < L^2 * p_c * q_c` because `K / L > p_c > 1 / 2`.
  have hKL_pq : (K : ℝ) * ((L - K : ℕ) : ℝ) ≤ (L : ℝ) ^ 2 * p_c * q_c := by
    rw [hLK_eq]
    have hK_gt : (L : ℝ) * p_c < (K : ℝ) := by
      have : p_c * d₀ = (K : ℝ) - p_c * (L : ℝ) := by
        dsimp only [d₀]
        calc p_c * ((K : ℝ) * θ_c - (L : ℝ)) = (K : ℝ) * (p_c * θ_c) - p_c * (L : ℝ) := by ring
          _ = (K : ℝ) - p_c * (L : ℝ) := by rw [p_c_mul_θ_c, mul_one]
      linarith [mul_pos hp_pos hd]
    have hp_half : (1 / 2 : ℝ) < p_c := lt_trans (by norm_num) p_c_bounds.1
    have hdiff : (L : ℝ) ^ 2 * p_c * q_c - (K : ℝ) * ((L : ℝ) - (K : ℝ)) =
        ((K : ℝ) - (L : ℝ) * p_c) * ((K : ℝ) + (L : ℝ) * p_c - (L : ℝ)) := by
      unfold q_c; ring
    have hf1 : 0 < (K : ℝ) - (L : ℝ) * p_c := by linarith
    have hf2 : 0 < (K : ℝ) + (L : ℝ) * p_c - (L : ℝ) := by nlinarith
    nlinarith
  -- Step 3: Combine Stirling bounds, `hKL_pq`, and `hkl`.
  have he_pow : ((L : ℝ) / Real.exp 1) ^ L * p_c ^ K * q_c ^ (L - K) /
      (((K : ℝ) / Real.exp 1) ^ K * (((L - K : ℕ) : ℝ) / Real.exp 1) ^ (L - K)) =
      ((L : ℝ) * p_c / (K : ℝ)) ^ K * ((L : ℝ) * q_c / ((L - K : ℕ) : ℝ)) ^ (L - K) := by
    have hL_split : ((L : ℝ) / Real.exp 1) ^ L =
        ((L : ℝ) / Real.exp 1) ^ K * ((L : ℝ) / Real.exp 1) ^ (L - K) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hKL)]
    rw [hL_split]
    have hA : ((L : ℝ) / Real.exp 1) ^ K * p_c ^ K / ((K : ℝ) / Real.exp 1) ^ K =
        ((L : ℝ) * p_c / (K : ℝ)) ^ K := by
      rw [← mul_pow, ← div_pow]; congr 1; field_simp [(Real.exp_pos 1).ne', hKpos.ne']
    have hB : ((L : ℝ) / Real.exp 1) ^ (L - K) * q_c ^ (L - K) /
        (((L - K : ℕ) : ℝ) / Real.exp 1) ^ (L - K) =
        ((L : ℝ) * q_c / ((L - K : ℕ) : ℝ)) ^ (L - K) := by
      rw [← mul_pow, ← div_pow]; congr 1; field_simp [(Real.exp_pos 1).ne', hLKpos.ne']
    calc
      ((L : ℝ) / Real.exp 1) ^ K * ((L : ℝ) / Real.exp 1) ^ (L - K) * p_c ^ K * q_c ^ (L - K) /
          (((K : ℝ) / Real.exp 1) ^ K * (((L - K : ℕ) : ℝ) / Real.exp 1) ^ (L - K))
        = (((L : ℝ) / Real.exp 1) ^ K * p_c ^ K / ((K : ℝ) / Real.exp 1) ^ K) *
          (((L : ℝ) / Real.exp 1) ^ (L - K) * q_c ^ (L - K) /
            (((L - K : ℕ) : ℝ) / Real.exp 1) ^ (L - K)) := by ring
      _ = _ := by rw [hA, hB]
  have hden_ub :
      (K.factorial : ℝ) * ((L - K).factorial : ℝ) ≤
      (Real.exp (1 / (12 * (K : ℝ))) * Real.sqrt (2 * Real.pi * (K : ℝ)) * ((K : ℝ) / Real.exp 1) ^ K) *
      (Real.exp (1 / (12 * ((L - K : ℕ) : ℝ))) * Real.sqrt (2 * Real.pi * ((L - K : ℕ) : ℝ)) *
        (((L - K : ℕ) : ℝ) / Real.exp 1) ^ (L - K)) :=
    mul_le_mul hK_ub hLK_ub (by positivity) (by positivity)
  have hsqrt_le :
      Real.sqrt (2 * Real.pi * (K : ℝ)) * Real.sqrt (2 * Real.pi * ((L - K : ℕ) : ℝ)) ≤
      Real.sqrt (2 * Real.pi * (L : ℝ)) * Real.sqrt (2 * Real.pi * p_c * q_c * (L : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have h1 : 2 * Real.pi * (K : ℝ) * (2 * Real.pi * ((L - K : ℕ) : ℝ)) =
        (2 * Real.pi) ^ 2 * ((K : ℝ) * ((L - K : ℕ) : ℝ)) := by ring
    have h2 : 2 * Real.pi * (L : ℝ) * (2 * Real.pi * p_c * q_c * (L : ℝ)) =
        (2 * Real.pi) ^ 2 * ((L : ℝ) ^ 2 * p_c * q_c) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hKL_pq (by positivity)
  have hsqrt_ratio :
      1 / Real.sqrt (2 * Real.pi * p_c * q_c * (L : ℝ)) ≤
      Real.sqrt (2 * Real.pi * (L : ℝ)) /
        (Real.sqrt (2 * Real.pi * (K : ℝ)) * Real.sqrt (2 * Real.pi * ((L - K : ℕ) : ℝ))) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact hsqrt_le
  have hexp_inv :
      Real.exp (-(1 / (12 * (K : ℝ)) + 1 / (12 * ((L - K : ℕ) : ℝ)))) =
      1 / (Real.exp (1 / (12 * (K : ℝ))) * Real.exp (1 / (12 * ((L - K : ℕ) : ℝ)))) := by
    rw [← Real.exp_add, Real.exp_neg, ← one_div]
  rw [hchoose_eq]
  calc
    (Real.exp (-(1 / (12 * (K : ℝ)) + 1 / (12 * ((L - K : ℕ) : ℝ)))) /
        Real.sqrt (2 * Real.pi * p_c * q_c * (L : ℝ))) *
      Real.exp (-(p_c * d₀ ^ 2) / (q_c * (L : ℝ)))
      = Real.exp (-(1 / (12 * (K : ℝ)) + 1 / (12 * ((L - K : ℕ) : ℝ)))) *
        (1 / Real.sqrt (2 * Real.pi * p_c * q_c * (L : ℝ))) *
        Real.exp (-(p_c * d₀ ^ 2) / (q_c * (L : ℝ))) := by ring
    _ ≤ Real.exp (-(1 / (12 * (K : ℝ)) + 1 / (12 * ((L - K : ℕ) : ℝ)))) *
        (Real.sqrt (2 * Real.pi * (L : ℝ)) /
          (Real.sqrt (2 * Real.pi * (K : ℝ)) * Real.sqrt (2 * Real.pi * ((L - K : ℕ) : ℝ)))) *
        (((L : ℝ) * p_c / (K : ℝ)) ^ K * ((L : ℝ) * q_c / ((L - K : ℕ) : ℝ)) ^ (L - K)) := by
      apply mul_le_mul _ hkl (Real.exp_pos _).le (by positivity)
      exact mul_le_mul_of_nonneg_left hsqrt_ratio (Real.exp_pos _).le
    _ = (Real.sqrt (2 * Real.pi * (L : ℝ)) * ((L : ℝ) / Real.exp 1) ^ L) /
        ((Real.exp (1 / (12 * (K : ℝ))) * Real.sqrt (2 * Real.pi * (K : ℝ)) * ((K : ℝ) / Real.exp 1) ^ K) *
          (Real.exp (1 / (12 * ((L - K : ℕ) : ℝ))) * Real.sqrt (2 * Real.pi * ((L - K : ℕ) : ℝ)) *
            (((L - K : ℕ) : ℝ) / Real.exp 1) ^ (L - K))) * p_c ^ K * q_c ^ (L - K) := by
      rw [← he_pow, hexp_inv]
      ring
    _ ≤ (L.factorial : ℝ) / ((K.factorial : ℝ) * ((L - K).factorial : ℝ)) * p_c ^ K * q_c ^ (L - K) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact div_le_div₀ (by positivity) hL_lb (by positivity) hden_ub

/-- **Theorem 8 (Wave 267C — Generalized Raney / Skip-Free Cycle Lemma & Robbins–KL Lower Bound).**
For EVERY `L ≥ 12` and `K < L` with `d₀ := K * θ_c - L > 0`:
(a) `((EKL_set L K).card : ℝ) ≥ ((d₀ + 1) / (θ_c * L)) * (L.choose K : ℝ)`;
(b) `EKL_prob L K ≥ (47 / 100) * ((d₀ + 1) / L ^ (3 / 2 : ℝ)) * Real.exp (-(p_c * d₀^2) / (q_c * L))`. -/
theorem theorem_skip_free_cycle_lemma_EKL_lower
    (L K : ℕ) (hL : 12 ≤ L) (hKL : K < L) (hd : 0 < (K : ℝ) * θ_c - (L : ℝ)) :
    let d₀ := (K : ℝ) * θ_c - (L : ℝ)
    ((d₀ + 1) / (θ_c * (L : ℝ))) * (L.choose K : ℝ) ≤ ((EKL_set L K).card : ℝ) ∧
    (47 / 100 : ℝ) * ((d₀ + 1) / (L : ℝ) ^ ((3 : ℝ) / 2)) *
      Real.exp (-(p_c * d₀ ^ 2) / (q_c * (L : ℝ))) ≤ EKL_prob L K := by
  intro d₀
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hth_pos : 0 < θ_c := lt_trans (by norm_num) θ_c_bounds.1
  have hth_gt1 : 1 < θ_c := lt_trans (by norm_num) θ_c_bounds.1
  have hp_pos : 0 < p_c := lt_trans (by norm_num) p_c_bounds.1
  have hq_pos : 0 < q_c := lt_trans (by norm_num) q_c_bounds.1
  -- (a) Deduce `(d₀ + 1) / θ_c ≤ ⌈d₀ / (θ_c - 1)⌉₊` and combine with `skip_free_cycle_lemma_ceil`.
  have hceil_ge : (d₀ + 1) / θ_c ≤ (⌈d₀ / (θ_c - 1)⌉₊ : ℝ) := by
    set c := ⌈d₀ / (θ_c - 1)⌉₊
    have hc_ge1 : (1 : ℝ) ≤ (c : ℝ) := by
      have : 0 < d₀ / (θ_c - 1) := div_pos hd (by linarith)
      have : 1 ≤ c := Nat.ceil_pos.mpr this
      exact_mod_cast this
    have hc_ge_x : d₀ / (θ_c - 1) ≤ (c : ℝ) := Nat.le_ceil _
    have hmul : d₀ ≤ (θ_c - 1) * (c : ℝ) := by
      have h := (div_le_iff₀ (by linarith)).mp hc_ge_x; linarith
    rw [div_le_iff₀ hth_pos]
    linarith
  have hcyc := skip_free_cycle_lemma_ceil L K (by omega) (le_of_lt hKL) hd
  have hpartA : ((d₀ + 1) / (θ_c * (L : ℝ))) * (L.choose K : ℝ) ≤ ((EKL_set L K).card : ℝ) := by
    have h1 : ((d₀ + 1) / θ_c) * (L.choose K : ℝ) ≤ ((EKL_set L K).card : ℝ) * (L : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hceil_ge (by positivity)) hcyc
    have h2 : ((d₀ + 1) / (θ_c * (L : ℝ))) * (L.choose K : ℝ) * (L : ℝ) =
        ((d₀ + 1) / θ_c) * (L.choose K : ℝ) := by
      field_simp [hLpos.ne', hth_pos.ne']
    exact le_of_mul_le_mul_right (by linarith) hLpos
  refine ⟨hpartA, ?_⟩
  -- (b) Convert `EKL_prob L K = (EKL_set L K).card * p_c^K * q_c^(L - K)` and apply `binom_prob_lower_robbins_kl`.
  have hEKL_eq : EKL_prob L K = ((EKL_set L K).card : ℝ) * p_c ^ K * q_c ^ (L - K) := by
    unfold EKL_prob
    have hconst : ∀ Z ∈ EKL_set L K, bernWeight p_c Z = p_c ^ K * q_c ^ (L - K) := by
      intro Z hZ
      unfold bernWeight q_c
      have hcnt : countTrue Z = K := by unfold EKL_set at hZ; exact (Finset.mem_filter.mp hZ).2.1
      rw [hcnt]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [hEKL_eq]
  have hK8 : 8 ≤ K := by
    have hL12 : (12 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hK_gt : (7 : ℝ) < (K : ℝ) := by nlinarith [θ_c_bounds.2]
    have : 7 < K := by exact_mod_cast hK_gt
    omega
  have hbin := binom_prob_lower_robbins_kl L K (by omega) hKL hd
  have h1 : ((d₀ + 1) / (θ_c * (L : ℝ))) * ((L.choose K : ℝ) * p_c ^ K * q_c ^ (L - K)) ≤
      ((EKL_set L K).card : ℝ) * p_c ^ K * q_c ^ (L - K) := by
    calc ((d₀ + 1) / (θ_c * (L : ℝ))) * ((L.choose K : ℝ) * p_c ^ K * q_c ^ (L - K))
        = (((d₀ + 1) / (θ_c * (L : ℝ))) * (L.choose K : ℝ)) * (p_c ^ K * q_c ^ (L - K)) := by ring
      _ ≤ ((EKL_set L K).card : ℝ) * (p_c ^ K * q_c ^ (L - K)) :=
          mul_le_mul_of_nonneg_right hpartA (by positivity)
      _ = _ := by ring
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hbin (by positivity)) h1)
  -- Constant comparison: `exp(-(1/(12K) + 1/(12(L-K)))) / (θ_c * √(2π p_c q_c)) ≥ 47 / 100`.
  have hexp_ge : (29 / 32 : ℝ) ≤ Real.exp (-(1 / (12 * (K : ℝ)) + 1 / (12 * ((L - K : ℕ) : ℝ)))) := by
    have hK8_r : (8 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK8
    have hLK1_r : (1 : ℝ) ≤ ((L - K : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ L - K)
    have hsum_le : 1 / (12 * (K : ℝ)) + 1 / (12 * ((L - K : ℕ) : ℝ)) ≤ 3 / 32 := by
      have ha : 1 / (12 * (K : ℝ)) ≤ 1 / 96 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hb : 1 / (12 * ((L - K : ℕ) : ℝ)) ≤ 1 / 12 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have h1 := Real.add_one_le_exp (-(3 / 32 : ℝ))
    have h2 : Real.exp (-(3 / 32 : ℝ)) ≤
        Real.exp (-(1 / (12 * (K : ℝ)) + 1 / (12 * ((L - K : ℕ) : ℝ)))) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hconst_ge : (47 / 100 : ℝ) ≤
      Real.exp (-(1 / (12 * (K : ℝ)) + 1 / (12 * ((L - K : ℕ) : ℝ)))) /
        (θ_c * Real.sqrt (2 * Real.pi * p_c * q_c)) := by
    rw [le_div_iff₀ (by positivity)]
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    have hpq_ub : p_c * q_c ≤ (41 / 65 : ℝ) * (24 / 65 : ℝ) := by
      -- Since `p_c > 41/65 > 1/2`, `p*(1 - p)` is decreasing!
      have hdiff : (41 / 65 : ℝ) * (24 / 65 : ℝ) - p_c * q_c =
          (p_c - 41 / 65) * (p_c + 41 / 65 - 1) := by unfold q_c; ring
      have := p_c_bounds.1
      nlinarith
    have hsq : ((47 / 100 : ℝ) * (θ_c * Real.sqrt (2 * Real.pi * p_c * q_c))) ^ 2 ≤ (29 / 32 : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hth_sq : θ_c ^ 2 ≤ (65 / 41 : ℝ) ^ 2 := pow_le_pow_left₀ hth_pos.le θ_c_bounds.2.le 2
      have hprod_ub : 2 * Real.pi * p_c * q_c ≤ 2 * 3.1416 * ((41 / 65 : ℝ) * (24 / 65 : ℝ)) := by
        have h1 : 2 * Real.pi * p_c * q_c = (2 * Real.pi) * (p_c * q_c) := by ring
        rw [h1]
        exact mul_le_mul (by linarith) hpq_ub (by positivity) (by norm_num)
      have hprod2 : θ_c ^ 2 * (2 * Real.pi * p_c * q_c) ≤
          (65 / 41 : ℝ) ^ 2 * (2 * 3.1416 * ((41 / 65 : ℝ) * (24 / 65 : ℝ))) :=
        mul_le_mul hth_sq hprod_ub (by positivity) (by positivity)
      nlinarith
    have habs := sq_le_sq.mp hsq
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 29 / 32)] at habs
    linarith
  have hrpow : (L : ℝ) ^ ((3 : ℝ) / 2) = (L : ℝ) * Real.sqrt (L : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (L : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 2) =
        (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 2) by simp, ← Real.rpow_add hLpos]
    norm_num
  have hsqrt_split : Real.sqrt (2 * Real.pi * p_c * q_c * (L : ℝ)) =
      Real.sqrt (2 * Real.pi * p_c * q_c) * Real.sqrt (L : ℝ) :=
    Real.sqrt_mul (by positivity) (L : ℝ)
  rw [hrpow, hsqrt_split]
  have hrew :
      ((d₀ + 1) / (θ_c * (L : ℝ))) *
        ((Real.exp (-(1 / (12 * (K : ℝ)) + 1 / (12 * ((L - K : ℕ) : ℝ)))) /
          (Real.sqrt (2 * Real.pi * p_c * q_c) * Real.sqrt (L : ℝ))) *
        Real.exp (-(p_c * d₀ ^ 2) / (q_c * (L : ℝ)))) =
      (Real.exp (-(1 / (12 * (K : ℝ)) + 1 / (12 * ((L - K : ℕ) : ℝ)))) /
        (θ_c * Real.sqrt (2 * Real.pi * p_c * q_c))) *
      ((d₀ + 1) / ((L : ℝ) * Real.sqrt (L : ℝ))) *
      Real.exp (-(p_c * d₀ ^ 2) / (q_c * (L : ℝ))) := by
    ring
  rw [hrew]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right hconst_ge (by positivity)

/-! ### Theorem 9 (Explicit Ballot Radon–Nikodym Bound & Geometric `K`-Tail `C_K ≤ 24`) -/

/-- Helper: Irrationality of `θ_c` implies `K_star L * θ_c > L` for every `L ≥ 1`. -/
private lemma K_star_mul_θ_gt (L : ℕ) (hL : 1 ≤ L) : (L : ℝ) < (K_star L : ℝ) * θ_c := by
  have hth_pos : 0 < θ_c := lt_trans (by norm_num) θ_c_bounds.1
  have hle : (L : ℝ) ≤ (K_star L : ℝ) * θ_c := (div_le_iff₀ hth_pos).mp (Nat.le_ceil ((L : ℝ) / θ_c))
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_eq : (L : ℝ) * Real.log 2 = (K_star L : ℝ) * Real.log 3 := by
    unfold θ_c at heq
    have := congrArg (· * Real.log 2) heq
    rw [mul_assoc, div_mul_cancel₀ _ hlog2_pos.ne'] at this
    exact this
  have hpow_eq : (2 : ℝ) ^ L = (3 : ℝ) ^ (K_star L) := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_pow, Real.log_pow, hlog_eq]
  have hnat_eq : 2 ^ L = 3 ^ (K_star L) := by exact_mod_cast hpow_eq
  have h2dvd : 2 ∣ 3 ^ (K_star L) := by rw [← hnat_eq]; exact dvd_pow_self 2 (by omega)
  have hodd3 : Odd 3 := ⟨1, by norm_num⟩
  have hodd : Odd (3 ^ (K_star L)) := hodd3.pow
  rcases h2dvd with ⟨a, ha⟩
  rcases hodd with ⟨b, hb⟩
  omega

/-- Helper: Elementary exponential lower bound `(1 - x / 12) ^ 12 ≤ exp (-x)` for `0 ≤ x ≤ 12`. -/
private lemma one_sub_div12_pow12_le_exp_neg (x : ℝ) (hx : x ≤ 12) :
    (1 - x / 12) ^ 12 ≤ Real.exp (-x) := by
  have h1 : 0 ≤ 1 - x / 12 := by linarith
  have h2 : 1 - x / 12 ≤ Real.exp (-(x / 12)) := by
    have := Real.add_one_le_exp (-(x / 12)); linarith
  have h3 := pow_le_pow_left₀ h1 h2 12
  rw [← Real.exp_nat_mul] at h3
  have hexp : (12 : ℕ) * -(x / 12) = -x := by push_cast; ring
  rwa [hexp] at h3

/-- Helper: Single-term `v`-slice lower bound in the denominator of the geometric `K`-tail (`L ≥ 100`, `v ≤ 8`). -/
private lemma geom_tail_denom_term_lb (L v cv : ℕ) (hL : 100 ≤ L) (hv : v ≤ 8)
    (hcv : (cv : ℝ) ≤ (v : ℝ) * (84 / 53 : ℝ) / (65 / 41 - 1 : ℝ) + 1) :
    let K := K_star L + v
    let ex_hi : ℝ := (53 / 84 : ℝ) * (((v : ℝ) + 1) * (65 / 41 : ℝ)) ^ 2 / ((31 / 84 : ℝ) * 100)
    (cv : ℝ) * (822 / 1000 : ℝ) * (1 - ex_hi / 12) ^ 12 * (84 / 53 - 1 : ℝ) ^ v /
      (L : ℝ) ^ ((3 : ℝ) / 2) ≤
    (θ_c - 1) ^ v * EKL_prob L K := by
  intro K ex_hi
  have hL100 : (100 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hp_pos : 0 < p_c := lt_trans (by norm_num) p_c_bounds.1
  have hq_pos : 0 < q_c := lt_trans (by norm_num) q_c_bounds.1
  have hth_pos : 0 < θ_c := lt_trans (by norm_num) θ_c_bounds.1
  -- Bounds on `K_star L`: `63 ≤ K_star L` and `K_star L + 8 ≤ L - 27`.
  have hKstar_lt : (K_star L : ℝ) < (L : ℝ) / θ_c + 1 := Nat.ceil_lt_add_one (by positivity)
  have hKstar_ge63 : 63 ≤ K_star L := by
    have h1 : (L : ℝ) / θ_c ≤ (K_star L : ℝ) := Nat.le_ceil _
    have h2 : (62 : ℝ) < (L : ℝ) / θ_c := by
      rw [lt_div_iff₀ hth_pos]; nlinarith [θ_c_bounds.2]
    have : 62 < K_star L := by exact_mod_cast (lt_of_lt_of_le h2 h1)
    omega
  have hLK_ge27 : 27 ≤ L - K := by
    have h1 : (L : ℝ) / θ_c < (L : ℝ) * (53 / 84 : ℝ) := by
      rw [div_lt_iff₀ hth_pos]; nlinarith [θ_c_bounds.1]
    have hv_r : (v : ℝ) ≤ 8 := by exact_mod_cast hv
    have hK_ub : (K : ℝ) < (L : ℝ) * (53 / 84 : ℝ) + 9 := by
      dsimp only [K]; push_cast; linarith
    have h2 : (K : ℝ) + 27 ≤ (L : ℝ) := by nlinarith
    have h3 : K + 27 ≤ L := by exact_mod_cast h2
    omega
  have hKL : K < L := by omega
  have hK63 : 63 ≤ K := by omega
  set d_v := (K : ℝ) * θ_c - (L : ℝ)
  have hd_gt : (v : ℝ) * θ_c < d_v := by
    have h0 := K_star_mul_θ_gt L (by omega)
    dsimp only [d_v, K]; push_cast; linarith
  have hd_pos : 0 < d_v := lt_of_le_of_lt (by positivity) hd_gt
  have hd_lt : d_v < ((v : ℝ) + 1) * θ_c := by
    have h1 : (K_star L : ℝ) * θ_c < (L : ℝ) + θ_c := by
      have := mul_lt_mul_of_pos_right hKstar_lt hth_pos
      rw [add_mul, div_mul_cancel₀ _ hth_pos.ne', one_mul] at this
      exact this
    dsimp only [d_v, K]; push_cast; linarith
  -- Lower bound `⌈d_v / (θ_c - 1)⌉₊ ≥ cv`.
  have hceil_ge_cv : (cv : ℝ) ≤ (⌈d_v / (θ_c - 1)⌉₊ : ℝ) := by
    have hcv_lt : (cv : ℝ) - 1 < d_v / (θ_c - 1) := by
      have hth1 := θ_c_bounds.1
      have hth2 := θ_c_bounds.2
      have h1 : (v : ℝ) * (84 / 53 : ℝ) ≤ (v : ℝ) * θ_c := by
        exact mul_le_mul_of_nonneg_left hth1.le (Nat.cast_nonneg v)
      have h2 : (v : ℝ) * (84 / 53 : ℝ) / (65 / 41 - 1 : ℝ) < d_v / (θ_c - 1) := by
        calc (v : ℝ) * (84 / 53 : ℝ) / (65 / 41 - 1 : ℝ)
            ≤ (v : ℝ) * (84 / 53 : ℝ) / (θ_c - 1) := by
              apply div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
          _ ≤ (v : ℝ) * θ_c / (θ_c - 1) := by
              exact div_le_div_of_nonneg_right h1 (by linarith)
          _ < d_v / (θ_c - 1) := div_lt_div_of_pos_right hd_gt (by linarith)
      linarith
    have hnat : cv ≤ ⌈d_v / (θ_c - 1)⌉₊ := by
      by_contra hlt
      have hge : ⌈d_v / (θ_c - 1)⌉₊ + 1 ≤ cv := by omega
      have hr : (⌈d_v / (θ_c - 1)⌉₊ : ℝ) ≤ (cv : ℝ) - 1 := by
        have : ((⌈d_v / (θ_c - 1)⌉₊ : ℝ) + 1) ≤ (cv : ℝ) := by exact_mod_cast hge
        linarith
      linarith [Nat.le_ceil (d_v / (θ_c - 1))]
    exact_mod_cast hnat
  -- Combine `skip_free_cycle_lemma_ceil` and `binom_prob_lower_robbins_kl`.
  have hcyc := skip_free_cycle_lemma_ceil L K (by omega) (le_of_lt hKL) hd_pos
  have hbin := binom_prob_lower_robbins_kl L K (by omega) hKL hd_pos
  have hEKL_eq : EKL_prob L K = ((EKL_set L K).card : ℝ) * p_c ^ K * q_c ^ (L - K) := by
    unfold EKL_prob
    have hconst : ∀ Z ∈ EKL_set L K, bernWeight p_c Z = p_c ^ K * q_c ^ (L - K) := by
      intro Z hZ
      unfold bernWeight q_c
      have hcnt : countTrue Z = K := by unfold EKL_set at hZ; exact (Finset.mem_filter.mp hZ).2.1
      rw [hcnt]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hcard_ge : ((cv : ℝ) / (L : ℝ)) * (L.choose K : ℝ) ≤ ((EKL_set L K).card : ℝ) := by
    have h1 : (cv : ℝ) * (L.choose K : ℝ) ≤ ((EKL_set L K).card : ℝ) * (L : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hceil_ge_cv (by positivity)) hcyc
    rw [div_mul_eq_mul_div, div_le_iff₀ hLpos]
    exact h1
  have hEKL_ge : ((cv : ℝ) / (L : ℝ)) *
      ((Real.exp (-(1 / (12 * (K : ℝ)) + 1 / (12 * ((L - K : ℕ) : ℝ)))) /
        Real.sqrt (2 * Real.pi * p_c * q_c * (L : ℝ))) *
      Real.exp (-(p_c * d_v ^ 2) / (q_c * (L : ℝ)))) ≤ EKL_prob L K := by
    rw [hEKL_eq]
    calc ((cv : ℝ) / (L : ℝ)) * _
        ≤ ((cv : ℝ) / (L : ℝ)) * ((L.choose K : ℝ) * p_c ^ K * q_c ^ (L - K)) :=
          mul_le_mul_of_nonneg_left hbin (by positivity)
      _ = (((cv : ℝ) / (L : ℝ)) * (L.choose K : ℝ)) * (p_c ^ K * q_c ^ (L - K)) := by ring
      _ ≤ ((EKL_set L K).card : ℝ) * (p_c ^ K * q_c ^ (L - K)) :=
          mul_le_mul_of_nonneg_right hcard_ge (by positivity)
      _ = _ := by ring
  -- Bound the Stirling factor `exp(-(1/(12K) + 1/(12(L-K)))) / √(2π p_c q_c) ≥ 822 / 1000`.
  have hconst_ge : (822 / 1000 : ℝ) ≤
      Real.exp (-(1 / (12 * (K : ℝ)) + 1 / (12 * ((L - K : ℕ) : ℝ)))) /
        Real.sqrt (2 * Real.pi * p_c * q_c) := by
    have hexp_ge : (219 / 220 : ℝ) ≤ Real.exp (-(1 / (12 * (K : ℝ)) + 1 / (12 * ((L - K : ℕ) : ℝ)))) := by
      have hK63_r : (63 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK63
      have hLK27_r : (27 : ℝ) ≤ ((L - K : ℕ) : ℝ) := by exact_mod_cast hLK_ge27
      have ha : 1 / (12 * (K : ℝ)) ≤ 1 / (12 * 63) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hb : 1 / (12 * ((L - K : ℕ) : ℝ)) ≤ 1 / (12 * 27) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hsum_le : 1 / (12 * (K : ℝ)) + 1 / (12 * ((L - K : ℕ) : ℝ)) ≤ 1 / 220 := by linarith
      have h1 := Real.add_one_le_exp (-(1 / 220 : ℝ))
      have h2 := Real.exp_le_exp.mpr (show -(1 / 220 : ℝ) ≤ -(1 / (12 * (K : ℝ)) + 1 / (12 * ((L - K : ℕ) : ℝ))) by linarith)
      linarith
    rw [le_div_iff₀ (by positivity)]
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    have hpq_ub : p_c * q_c ≤ (41 / 65 : ℝ) * (24 / 65 : ℝ) := by
      have hdiff : (41 / 65 : ℝ) * (24 / 65 : ℝ) - p_c * q_c =
          (p_c - 41 / 65) * (p_c + 41 / 65 - 1) := by unfold q_c; ring
      have := p_c_bounds.1; nlinarith
    have hsq : ((822 / 1000 : ℝ) * Real.sqrt (2 * Real.pi * p_c * q_c)) ^ 2 ≤ (219 / 220 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hprod_ub : 2 * Real.pi * p_c * q_c ≤ 2 * 3.1416 * ((41 / 65 : ℝ) * (24 / 65 : ℝ)) := by
        have h1 : 2 * Real.pi * p_c * q_c = (2 * Real.pi) * (p_c * q_c) := by ring
        rw [h1]; exact mul_le_mul (by linarith) hpq_ub (by positivity) (by norm_num)
      nlinarith
    have habs := sq_le_sq.mp hsq
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 219 / 220)] at habs
    linarith
  -- Bound the Gaussian factor `Real.exp (-(p_c * d_v^2) / (q_c * L)) ≥ (1 - ex_hi / 12)^12`.
  have hgauss_ge : (1 - ex_hi / 12) ^ 12 ≤ Real.exp (-(p_c * d_v ^ 2) / (q_c * (L : ℝ))) := by
    have hv_r : (v : ℝ) ≤ 8 := by exact_mod_cast hv
    have hex_le12 : ex_hi ≤ 12 := by
      dsimp only [ex_hi]
      rw [div_le_iff₀ (by norm_num)]
      have : ((v : ℝ) + 1) ^ 2 ≤ 9 ^ 2 := by nlinarith
      nlinarith
    have hnum_le : p_c * d_v ^ 2 ≤ (53 / 84 : ℝ) * (((v : ℝ) + 1) * (65 / 41 : ℝ)) ^ 2 := by
      have hd_ub : d_v ≤ ((v : ℝ) + 1) * (65 / 41 : ℝ) := by
        have : ((v : ℝ) + 1) * θ_c ≤ ((v : ℝ) + 1) * (65 / 41 : ℝ) :=
          mul_le_mul_of_nonneg_left θ_c_bounds.2.le (by positivity)
        linarith
      have hdsq : d_v ^ 2 ≤ (((v : ℝ) + 1) * (65 / 41 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hd_pos.le hd_ub 2
      exact mul_le_mul p_c_bounds.2.le hdsq (by positivity) (by norm_num)
    have hden_ge : (31 / 84 : ℝ) * 100 ≤ q_c * (L : ℝ) :=
      mul_le_mul q_c_bounds.1.le hL100 (by norm_num) hq_pos.le
    have harg_le : p_c * d_v ^ 2 / (q_c * (L : ℝ)) ≤ ex_hi :=
      div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
    refine le_trans (one_sub_div12_pow12_le_exp_neg ex_hi hex_le12) ?_
    apply Real.exp_le_exp.mpr
    have : -(p_c * d_v ^ 2) / (q_c * (L : ℝ)) = -(p_c * d_v ^ 2 / (q_c * (L : ℝ))) := by ring
    linarith
  have hpow_th : (84 / 53 - 1 : ℝ) ^ v ≤ (θ_c - 1) ^ v :=
    pow_le_pow_left₀ (by norm_num) (by linarith [θ_c_bounds.1]) v
  have hrpow : (L : ℝ) ^ ((3 : ℝ) / 2) = (L : ℝ) * Real.sqrt (L : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (L : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 2) =
        (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 2) by simp, ← Real.rpow_add hLpos]
    norm_num
  have hsqrt_split : Real.sqrt (2 * Real.pi * p_c * q_c * (L : ℝ)) =
      Real.sqrt (2 * Real.pi * p_c * q_c) * Real.sqrt (L : ℝ) :=
    Real.sqrt_mul (by positivity) (L : ℝ)
  have hex_le12 : ex_hi ≤ 12 := by
    have hv_r : (v : ℝ) ≤ 8 := by exact_mod_cast hv
    dsimp only [ex_hi]; rw [div_le_iff₀ (by norm_num)]; nlinarith
  have h1m_nn : 0 ≤ (1 - ex_hi / 12) ^ 12 := pow_nonneg (by linarith) 12
  rw [hrpow]
  have hth_sub_nn : 0 ≤ θ_c - 1 := by linarith [θ_c_bounds.1]
  have hEKL_nn : 0 ≤ EKL_prob L K := Finset.sum_nonneg (fun Z _ => bernWeight_nonneg Z)
  refine le_trans ?_ (mul_le_mul hpow_th hEKL_ge (by positivity) (pow_nonneg hth_sub_nn v))
  rw [hsqrt_split]
  have hrew :
      (cv : ℝ) * (822 / 1000 : ℝ) * (1 - ex_hi / 12) ^ 12 * (84 / 53 - 1 : ℝ) ^ v /
        ((L : ℝ) * Real.sqrt (L : ℝ)) =
      (84 / 53 - 1 : ℝ) ^ v * (((cv : ℝ) / (L : ℝ)) *
        (((822 / 1000 : ℝ) / Real.sqrt (L : ℝ)) * (1 - ex_hi / 12) ^ 12)) := by ring
  have hrew2 :
      (84 / 53 - 1 : ℝ) ^ v * (((cv : ℝ) / (L : ℝ)) *
        ((Real.exp (-(1 / (12 * (K : ℝ)) + 1 / (12 * ((L - K : ℕ) : ℝ)))) /
          (Real.sqrt (2 * Real.pi * p_c * q_c) * Real.sqrt (L : ℝ))) *
        Real.exp (-(p_c * d_v ^ 2) / (q_c * (L : ℝ))))) =
      (84 / 53 - 1 : ℝ) ^ v * (((cv : ℝ) / (L : ℝ)) *
        (((Real.exp (-(1 / (12 * (K : ℝ)) + 1 / (12 * ((L - K : ℕ) : ℝ)))) /
          Real.sqrt (2 * Real.pi * p_c * q_c)) / Real.sqrt (L : ℝ)) *
        Real.exp (-(p_c * d_v ^ 2) / (q_c * (L : ℝ))))) := by ring
  rw [hrew, hrew2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul (div_le_div_of_nonneg_right hconst_ge (Real.sqrt_nonneg _)) hgauss_ge h1m_nn (by positivity)

/-- **Theorem 9 (Wave 267C — Explicit Zero-LLT Ballot Radon–Nikodym Bound & Geometric `K`-Tail).**
(a) Universal explicit Ballot Radon–Nikodym bound: for EVERY `L ≥ 36`, `K < L` (`d₀ = K * θ_c - L > 0`),
    `S_suf ≥ 12`, `1 ≤ m ≤ S_suf` (`h = m * θ_c - S_suf > 0`):
    `EKL_prob S_suf m / EKL_prob L K ≤ (41 / (47 / 100)) * (L / S_suf)^(3/2) * exp(p_c d₀^2 / (q_c L)) * ((h + 1) / (d₀ + 1))`.
(b) Explicit geometric `K`-tail: for EVERY `L ≥ 100` and EVERY `0 ≤ u ≤ L - K_star L`:
    `((EKL_set L (K_star L + u)).card : ℝ) / (∑ K ∈ Finset.Icc (K_star L) L, ((EKL_set L K).card : ℝ)) ≤
      24 * ((u : ℝ) + 1) * (θ_c - 1) ^ u`. -/
theorem theorem_explicit_ballot_RN_and_geom_K_tail :
    (∀ (L K S_suf m : ℕ), 36 ≤ L → K < L → 0 < (K : ℝ) * θ_c - (L : ℝ) →
      12 ≤ S_suf → 1 ≤ m → m ≤ S_suf → 0 < (m : ℝ) * θ_c - (S_suf : ℝ) →
      let d₀ := (K : ℝ) * θ_c - (L : ℝ)
      let h := (m : ℝ) * θ_c - (S_suf : ℝ)
      EKL_prob S_suf m / EKL_prob L K ≤
        (41 / (47 / 100 : ℝ)) * ((L : ℝ) / (S_suf : ℝ)) ^ ((3 : ℝ) / 2) *
          Real.exp (p_c * d₀ ^ 2 / (q_c * (L : ℝ))) * ((h + 1) / (d₀ + 1))) ∧
    (∀ (L u : ℕ), 100 ≤ L → u ≤ L - K_star L →
      ((EKL_set L (K_star L + u)).card : ℝ) /
        (∑ K ∈ Finset.Icc (K_star L) L, ((EKL_set L K).card : ℝ)) ≤
      24 * ((u : ℝ) + 1) * (θ_c - 1) ^ u) := by
  constructor
  · -- Part (a): Direct quotient of Theorem 7 by Theorem 8.
    intro L K S_suf m hL hKL hd hSsuf hm1 hmS hh d₀ h
    have hup := theorem_bernoulli_3way_split_EKL_upper S_suf m hSsuf hm1 hmS hh
    have hlo := (theorem_skip_free_cycle_lemma_EKL_lower L K (by omega) hKL hd).2
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hSpos : (0 : ℝ) < (S_suf : ℝ) := by positivity
    have hlo_pos : 0 < (47 / 100 : ℝ) * ((d₀ + 1) / (L : ℝ) ^ ((3 : ℝ) / 2)) *
        Real.exp (-(p_c * d₀ ^ 2) / (q_c * (L : ℝ))) := by positivity
    have hEKL_pos : 0 < EKL_prob L K := lt_of_lt_of_le hlo_pos hlo
    have hquot : EKL_prob S_suf m / EKL_prob L K ≤
        (41 * (h + 1) / (S_suf : ℝ) ^ ((3 : ℝ) / 2)) /
        ((47 / 100 : ℝ) * ((d₀ + 1) / (L : ℝ) ^ ((3 : ℝ) / 2)) *
          Real.exp (-(p_c * d₀ ^ 2) / (q_c * (L : ℝ)))) :=
      div_le_div₀ (by positivity) hup hlo_pos hlo
    refine le_trans hquot (le_of_eq ?_)
    have hrpow_div : ((L : ℝ) / (S_suf : ℝ)) ^ ((3 : ℝ) / 2) =
        (L : ℝ) ^ ((3 : ℝ) / 2) / (S_suf : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.div_rpow hLpos.le hSpos.le _
    have hexp_inv : (Real.exp (-(p_c * d₀ ^ 2) / (q_c * (L : ℝ))))⁻¹ =
        Real.exp (p_c * d₀ ^ 2 / (q_c * (L : ℝ))) := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hrpow_div]
    have hden1 : (L : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
    have hden2 : (S_suf : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hSpos _).ne'
    have hden3 : d₀ + 1 ≠ 0 := by linarith
    have hden4 : Real.exp (-(p_c * d₀ ^ 2) / (q_c * (L : ℝ))) ≠ 0 := (Real.exp_pos _).ne'
    rw [div_eq_mul_inv (41 * (h + 1) / (S_suf : ℝ) ^ ((3 : ℝ) / 2))]
    rw [mul_inv, mul_inv, hexp_inv]
    field_simp [hden1, hden2, hden3]
  · -- Part (b): Geometric `K`-tail `C_K ≤ 24` for `L ≥ 100`.
    intro L u hL hu
    have hL100 : (100 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hp_pos : 0 < p_c := lt_trans (by norm_num) p_c_bounds.1
    have hq_pos : 0 < q_c := lt_trans (by norm_num) q_c_bounds.1
    have hth_pos : 0 < θ_c := lt_trans (by norm_num) θ_c_bounds.1
    -- Convert `|EKL_set L K| = p_c^(-K) * q_c^(-(L - K)) * EKL_prob L K`.
    have hscale_eq : ∀ K, K_star L ≤ K → K ≤ L →
        ((EKL_set L K).card : ℝ) * (p_c ^ K_star L * q_c ^ (L - K_star L)) =
          (θ_c - 1) ^ (K - K_star L) * EKL_prob L K := by
      intro K hK1 hK2
      have hEKL_eq : EKL_prob L K = ((EKL_set L K).card : ℝ) * p_c ^ K * q_c ^ (L - K) := by
        unfold EKL_prob
        have hconst : ∀ Z ∈ EKL_set L K, bernWeight p_c Z = p_c ^ K * q_c ^ (L - K) := by
          intro Z hZ; unfold bernWeight q_c
          have hcnt : countTrue Z = K := by unfold EKL_set at hZ; exact (Finset.mem_filter.mp hZ).2.1
          rw [hcnt]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      rw [hEKL_eq, ← q_c_div_p_c, div_pow]
      set d := K - K_star L
      have hK_eq : K_star L + d = K := by omega
      have hLK_eq : (L - K) + d = L - K_star L := by omega
      have hp_split : p_c ^ K = p_c ^ K_star L * p_c ^ d := by rw [← pow_add, hK_eq]
      have hq_split : q_c ^ (L - K_star L) = q_c ^ (L - K) * q_c ^ d := by rw [← pow_add, hLK_eq]
      rw [hp_split, hq_split]
      field_simp [hp_pos.ne', hq_pos.ne']
    -- Establish `K_star L + 8 ≤ L`.
    have hKstar_lt : (K_star L : ℝ) < (L : ℝ) / θ_c + 1 := Nat.ceil_lt_add_one (by positivity)
    have hKstar8_le : K_star L + 8 ≤ L := by
      have h1 : (L : ℝ) / θ_c < (L : ℝ) * (53 / 84 : ℝ) := by
        rw [div_lt_iff₀ hth_pos]; nlinarith [θ_c_bounds.1]
      have h2 : (K_star L : ℝ) + 8 ≤ (L : ℝ) := by nlinarith
      exact_mod_cast h2
    -- Denominator lower bound: keep only `v ∈ Finset.range 9` (`K = K_star L + v`)!
    set W : ℝ := p_c ^ K_star L * q_c ^ (L - K_star L)
    have hW_pos : 0 < W := by dsimp only [W]; positivity
    have hden_scaled :
        (∑ K ∈ Finset.Icc (K_star L) L, ((EKL_set L K).card : ℝ)) * W ≥
        ∑ v ∈ Finset.range 9, (θ_c - 1) ^ v * EKL_prob L (K_star L + v) := by
      rw [Finset.sum_mul]
      have hsub : (Finset.range 9).image (fun v => K_star L + v) ⊆ Finset.Icc (K_star L) L := by
        intro K hK
        rcases Finset.mem_image.mp hK with ⟨v, hv, rfl⟩
        have hv9 := Finset.mem_range.mp hv
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc ∑ v ∈ Finset.range 9, (θ_c - 1) ^ v * EKL_prob L (K_star L + v)
          = ∑ K ∈ (Finset.range 9).image (fun v => K_star L + v),
              ((EKL_set L K).card : ℝ) * W := by
            rw [Finset.sum_image (fun a _ b _ h => by omega)]
            refine Finset.sum_congr rfl (fun v hv => ?_)
            have hv9 := Finset.mem_range.mp hv
            have hsc := hscale_eq (K_star L + v) (by omega) (by omega)
            simpa [W] using hsc.symm
        _ ≤ ∑ K ∈ Finset.Icc (K_star L) L, ((EKL_set L K).card : ℝ) * W :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    -- Sum the 9 certified lower bounds from `geom_tail_denom_term_lb`!
    let cv_fn : ℕ → ℕ := fun v =>
      match v with
      | 0 => 1 | 1 => 3 | 2 => 6 | 3 => 9 | 4 => 11 | 5 => 14 | 6 => 17 | 7 => 19 | _ => 22
    let term_lb : ℕ → ℝ := fun v =>
      let ex_hi : ℝ := (53 / 84 : ℝ) * (((v : ℝ) + 1) * (65 / 41 : ℝ)) ^ 2 / ((31 / 84 : ℝ) * 100)
      (cv_fn v : ℝ) * (822 / 1000 : ℝ) * (1 - ex_hi / 12) ^ 12 * (84 / 53 - 1 : ℝ) ^ v
    have hsum9_ge : (∑ v ∈ Finset.range 9, term_lb v) / (L : ℝ) ^ ((3 : ℝ) / 2) ≤
        ∑ v ∈ Finset.range 9, (θ_c - 1) ^ v * EKL_prob L (K_star L + v) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum (fun v hv => ?_)
      have hv9 : v < 9 := Finset.mem_range.mp hv
      interval_cases v
      · exact geom_tail_denom_term_lb L 0 1 hL (by omega) (by norm_num)
      · exact geom_tail_denom_term_lb L 1 3 hL (by omega) (by norm_num)
      · exact geom_tail_denom_term_lb L 2 6 hL (by omega) (by norm_num)
      · exact geom_tail_denom_term_lb L 3 9 hL (by omega) (by norm_num)
      · exact geom_tail_denom_term_lb L 4 11 hL (by omega) (by norm_num)
      · exact geom_tail_denom_term_lb L 5 14 hL (by omega) (by norm_num)
      · exact geom_tail_denom_term_lb L 6 17 hL (by omega) (by norm_num)
      · exact geom_tail_denom_term_lb L 7 19 hL (by omega) (by norm_num)
      · exact geom_tail_denom_term_lb L 8 22 hL (by omega) (by norm_num)
    -- Pure rational check: `443 / 100 ≤ ∑_{v=0}^8 term_lb v` via 4-digit rounded bases (fast `norm_num`!).
    have hterm_ge : ∀ (v : ℕ) (b t : ℝ),
        0 ≤ b →
        b ≤ 1 - ((53 / 84 : ℝ) * (((v : ℝ) + 1) * (65 / 41 : ℝ)) ^ 2 / ((31 / 84 : ℝ) * 100)) / 12 →
        t ≤ (cv_fn v : ℝ) * (822 / 1000 : ℝ) * b ^ 12 * (84 / 53 - 1 : ℝ) ^ v →
        t ≤ term_lb v := by
      intro v b t hb0 hb ht
      refine le_trans ht ?_
      dsimp only [term_lb]
      have hpow : b ^ 12 ≤ (1 - ((53 / 84 : ℝ) * (((v : ℝ) + 1) * (65 / 41 : ℝ)) ^ 2 / ((31 / 84 : ℝ) * 100)) / 12) ^ 12 :=
        pow_le_pow_left₀ hb0 hb 12
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
    have hsum9_num : (443 / 100 : ℝ) ≤ ∑ v ∈ Finset.range 9, term_lb v := by
      have h0 : (787 / 1000 : ℝ) ≤ term_lb 0 :=
        hterm_ge 0 (9964 / 10000) (787 / 1000) (by norm_num) (by norm_num) (by dsimp [cv_fn]; norm_num)
      have h1 : (1211 / 1000 : ℝ) ≤ term_lb 1 :=
        hterm_ge 1 (9856 / 10000) (1211 / 1000) (by norm_num) (by norm_num) (by dsimp [cv_fn]; norm_num)
      have h2 : (1137 / 1000 : ℝ) ≤ term_lb 2 :=
        hterm_ge 2 (9677 / 10000) (1137 / 1000) (by norm_num) (by norm_num) (by dsimp [cv_fn]; norm_num)
      have h3 : (729 / 1000 : ℝ) ≤ term_lb 3 :=
        hterm_ge 3 (9427 / 10000) (729 / 1000) (by norm_num) (by norm_num) (by dsimp [cv_fn]; norm_num)
      have h4 : (343 / 1000 : ℝ) ≤ term_lb 4 :=
        hterm_ge 4 (9104 / 10000) (343 / 1000) (by norm_num) (by norm_num) (by dsimp [cv_fn]; norm_num)
      have h5 : (150 / 1000 : ℝ) ≤ term_lb 5 :=
        hterm_ge 5 (8710 / 10000) (150 / 1000) (by norm_num) (by norm_num) (by dsimp [cv_fn]; norm_num)
      have h6 : (55 / 1000 : ℝ) ≤ term_lb 6 :=
        hterm_ge 6 (8245 / 10000) (55 / 1000) (by norm_num) (by norm_num) (by dsimp [cv_fn]; norm_num)
      have h7 : (16 / 1000 : ℝ) ≤ term_lb 7 :=
        hterm_ge 7 (7708 / 10000) (16 / 1000) (by norm_num) (by norm_num) (by dsimp [cv_fn]; norm_num)
      have h8 : (4 / 1000 : ℝ) ≤ term_lb 8 :=
        hterm_ge 8 (7099 / 10000) (4 / 1000) (by norm_num) (by norm_num) (by dsimp [cv_fn]; norm_num)
      have hexp : ∑ v ∈ Finset.range 9, term_lb v =
          term_lb 0 + term_lb 1 + term_lb 2 + term_lb 3 + term_lb 4 +
          term_lb 5 + term_lb 6 + term_lb 7 + term_lb 8 := by
        simp [Finset.sum_range_succ]
      linarith
    have hden_lb : (443 / 100 : ℝ) / (L : ℝ) ^ ((3 : ℝ) / 2) ≤
        (∑ K ∈ Finset.Icc (K_star L) L, ((EKL_set L K).card : ℝ)) * W :=
      le_trans (div_le_div_of_nonneg_right hsum9_num (Real.rpow_pos_of_pos hLpos _).le)
        (le_trans hsum9_ge hden_scaled)
    -- Numerator upper bound via Theorem 7:
    have hK_le_L : K_star L + u ≤ L := by omega
    have hK_pos : 1 ≤ K_star L + u := by
      have h0 := K_star_mul_θ_gt L (by omega)
      have : (0 : ℝ) < (K_star L : ℝ) := by nlinarith [θ_c_bounds.1]
      have : 0 < K_star L := by exact_mod_cast this
      omega
    have hd_u_pos : 0 < ((K_star L + u : ℕ) : ℝ) * θ_c - (L : ℝ) := by
      have h0 := K_star_mul_θ_gt L (by omega)
      push_cast; nlinarith [θ_c_bounds.1]
    have hnum_up := theorem_bernoulli_3way_split_EKL_upper L (K_star L + u) (by omega) hK_pos hK_le_L hd_u_pos
    have hd_u_ub : (((K_star L + u : ℕ) : ℝ) * θ_c - (L : ℝ)) + 1 ≤ (65 / 41 + 1 : ℝ) * ((u : ℝ) + 1) := by
      have h1 : (K_star L : ℝ) * θ_c < (L : ℝ) + θ_c := by
        have := mul_lt_mul_of_pos_right hKstar_lt hth_pos
        rw [add_mul, div_mul_cancel₀ _ hth_pos.ne', one_mul] at this
        exact this
      push_cast
      have hth2 := θ_c_bounds.2
      have hu_nn : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
      nlinarith
    have hth_sub_nn : 0 ≤ θ_c - 1 := by linarith [θ_c_bounds.1]
    have hnum_scaled :
        ((EKL_set L (K_star L + u)).card : ℝ) * W ≤
        (θ_c - 1) ^ u * (41 * ((65 / 41 + 1 : ℝ) * ((u : ℝ) + 1)) / (L : ℝ) ^ ((3 : ℝ) / 2)) := by
      have hsc := hscale_eq (K_star L + u) (by omega) hK_le_L
      rw [Nat.add_sub_cancel_left] at hsc
      rw [hsc]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hth_sub_nn u)
      refine le_trans hnum_up ?_
      apply div_le_div_of_nonneg_right _ (Real.rpow_pos_of_pos hLpos _).le
      exact mul_le_mul_of_nonneg_left hd_u_ub (by norm_num)
    -- Divide numerator by denominator (multiplying both by `W > 0` cancels `W`!).
    have hquot_W :
        ((EKL_set L (K_star L + u)).card : ℝ) / (∑ K ∈ Finset.Icc (K_star L) L, ((EKL_set L K).card : ℝ)) =
        (((EKL_set L (K_star L + u)).card : ℝ) * W) /
          ((∑ K ∈ Finset.Icc (K_star L) L, ((EKL_set L K).card : ℝ)) * W) := by
      rw [mul_div_mul_right _ _ hW_pos.ne']
    rw [hquot_W]
    have hrhs_num_nn : 0 ≤ (θ_c - 1) ^ u * (41 * ((65 / 41 + 1 : ℝ) * ((u : ℝ) + 1)) / (L : ℝ) ^ ((3 : ℝ) / 2)) :=
      mul_nonneg (pow_nonneg hth_sub_nn u) (div_nonneg (by positivity) (Real.rpow_pos_of_pos hLpos _).le)
    have hdiv := div_le_div₀ hrhs_num_nn hnum_scaled (by positivity) hden_lb
    refine le_trans hdiv ?_
    have hrpow_ne : (L : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
    have hsimp :
        ((θ_c - 1) ^ u * (41 * ((65 / 41 + 1 : ℝ) * ((u : ℝ) + 1)) / (L : ℝ) ^ ((3 : ℝ) / 2))) /
          ((443 / 100 : ℝ) / (L : ℝ) ^ ((3 : ℝ) / 2)) =
        (41 * (65 / 41 + 1 : ℝ) / (443 / 100 : ℝ)) * (((u : ℝ) + 1) * (θ_c - 1) ^ u) := by
      field_simp [hrpow_ne]
    rw [hsimp]
    have hconst24 : (41 * (65 / 41 + 1 : ℝ) / (443 / 100 : ℝ)) ≤ 24 := by norm_num
    have hpos_rhs : 0 ≤ ((u : ℝ) + 1) * (θ_c - 1) ^ u := by
      have : 0 ≤ θ_c - 1 := by linarith [θ_c_bounds.1]
      positivity
    calc (41 * (65 / 41 + 1 : ℝ) / (443 / 100 : ℝ)) * (((u : ℝ) + 1) * (θ_c - 1) ^ u)
        ≤ 24 * (((u : ℝ) + 1) * (θ_c - 1) ^ u) := mul_le_mul_of_nonneg_right hconst24 hpos_rhs
      _ = 24 * ((u : ℝ) + 1) * (θ_c - 1) ^ u := by ring

end Pillar2ZeroLLTBallotRN

/-! ============================================================================================
## PILLAR 3 — SHARP FINITE `SOL` IDENTITIES (WAVE 267B)
============================================================================================ -/

section Pillar3SharpSOLIdentities

/-- Exact word-collision energy `E_tilde L w = ∑_{k < L, w k = true} 2^(L - 1 - k) * 3^(#_{i < k} w i)`. -/
def wordEnergy (L : ℕ) (w : Fin L → Bool) : ℕ :=
  ∑ k : Fin L,
    if w k then
      2 ^ (L - 1 - k.val) * 3 ^ ((Finset.univ.filter (fun i : Fin L => i < k ∧ w i = true)).card)
    else 0

/-- Additive character `e(x) = exp(2π i x)`. -/
noncomputable def eUnit (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

/-- Exact `L`-step SOL spectral density `f_L^(1)(φ) = 2^(-L) ∑_{s=0}^L |∑_{|w|=s} e(-E_tilde(w) φ)|^2`. -/
noncomputable def f_sol (L : ℕ) (φ : ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ L) *
    ∑ s ∈ Finset.range (L + 1),
      ‖∑ w ∈ (Finset.univ : Finset (Fin L → Bool)).filter (fun w => countTrue w = s),
        eUnit (-(wordEnergy L w : ℝ) * φ)‖ ^ 2

/-- Single-step SOL transfer operator `(U_1(φ) x)_s = 2^(-1/2) (x_s + e(-3^(s-1) φ) x_{s-1})`. -/
noncomputable def U_step (φ : ℝ) (x : ℕ → ℂ) (s : ℕ) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) *
    (x s + if s = 0 then 0 else eUnit (-(3 : ℝ) ^ (s - 1) * φ) * x (s - 1))

/-- `L`-step SOL transfer operator `U_1^(L)(φ) = U_1(φ) U_1(2φ) ⋯ U_1(2^(L-1) φ)`. -/
noncomputable def U_sol : ℕ → ℝ → (ℕ → ℂ) → (ℕ → ℂ)
  | 0, _, x => x
  | L + 1, φ, x => U_step φ (U_sol L (2 * φ) x)

/-- Hermitian quadratic form `Re ⟨x, M x⟩ = Re (∑_{i,j} conj(x_i) M_{ij} x_j)`. -/
noncomputable def quadForm {n : ℕ} (M : Fin n → Fin n → ℂ) (x : Fin n → ℂ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, star (x i) * M i j * x j).re

/-- Exact Fourier coefficient `hat{f}_L(m) = 2^(-L) #{(w, w') : |w|=|w'| ∧ E(w') - E(w) = m}`. -/
noncomputable def fourierCoeff_sol (L : ℕ) (m : ℤ) : ℝ :=
  (((Finset.univ : Finset ((Fin L → Bool) × (Fin L → Bool))).filter
      (fun p => countTrue p.1 = countTrue p.2 ∧
        (wordEnergy L p.2 : ℤ) - (wordEnergy L p.1 : ℤ) = m)).card : ℝ) / (2 : ℝ) ^ L

/-- Expectation with respect to the probability measure `dμ_L(φ) = f_L^(1)(φ) dφ` on `[0, 1]`. -/
noncomputable def muExp_sol (L : ℕ) (g : ℝ → ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..1, g φ * f_sol L φ

/-- Covariance with respect to `dμ_L(φ) = f_L^(1)(φ) dφ` on `[0, 1]`. -/
noncomputable def muCov_sol (L : ℕ) (X₁ X₂ : ℝ → ℝ) : ℝ :=
  muExp_sol L (fun φ => X₁ φ * X₂ φ) - muExp_sol L X₁ * muExp_sol L X₂

/-! ### Core `wordEnergy` Tail-Bit Recurrence & `eUnit` Algebra -/

private lemma wordEnergy_snoc (L : ℕ) (w : Fin L → Bool) (b : Bool) :
    wordEnergy (L + 1) (Fin.snoc (α := fun _ => Bool) w b) =
      2 * wordEnergy L w + if b then 3 ^ countTrue w else 0 := by
  unfold wordEnergy
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_last, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
  -- Evaluate the last term: prefix popcount before `Fin.last L` is `countTrue w`.
  have hlast_card :
      (Finset.univ.filter (fun i : Fin (L + 1) =>
        i < Fin.last L ∧ Fin.snoc (α := fun _ => Bool) w b i = true)).card = countTrue w := by
    unfold countTrue
    refine Finset.card_bij (fun i hi => ⟨i.val, by
        have hlt := (Finset.mem_filter.mp hi).2.1
        exact Fin.lt_def.mp hlt⟩)
      (fun i hi => by
        rcases (Finset.mem_filter.mp hi).2 with ⟨hlt, htrue⟩
        have hlt' : i.val < L := Fin.lt_def.mp hlt
        have hi_eq : i = Fin.castSucc ⟨i.val, hlt'⟩ := Fin.ext rfl
        rw [hi_eq, Fin.snoc_castSucc] at htrue
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩)
      (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
      (fun j hj => ⟨Fin.castSucc j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Fin.castSucc_lt_last j, by
          rw [Fin.snoc_castSucc]; exact (Finset.mem_filter.mp hj).2⟩⟩,
        Fin.ext rfl⟩)
  rw [hlast_card]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Fin.snoc_castSucc, Fin.val_castSucc]
  have hpref_card :
      (Finset.univ.filter (fun i : Fin (L + 1) =>
        i < Fin.castSucc k ∧ Fin.snoc (α := fun _ => Bool) w b i = true)).card =
      (Finset.univ.filter (fun j : Fin L => j < k ∧ w j = true)).card := by
    refine Finset.card_bij (fun i hi => ⟨i.val, by
        have hlt := Fin.lt_def.mp (Finset.mem_filter.mp hi).2.1
        exact lt_trans hlt k.isLt⟩)
      (fun i hi => by
        rcases (Finset.mem_filter.mp hi).2 with ⟨hlt, htrue⟩
        have hlt' : i.val < k.val := Fin.lt_def.mp hlt
        have hi_eq : i = Fin.castSucc ⟨i.val, lt_trans hlt' k.isLt⟩ := Fin.ext rfl
        rw [hi_eq, Fin.snoc_castSucc] at htrue
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Fin.lt_def.mpr hlt', htrue⟩⟩)
      (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
      (fun j hj => ⟨Fin.castSucc j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_filter.mp hj).2.1,
          by rw [Fin.snoc_castSucc]; exact (Finset.mem_filter.mp hj).2.2⟩⟩,
        Fin.ext rfl⟩)
  rw [hpref_card]
  cases w k
  · simp
  · simp only [↓reduceIte]
    have hexp : L - k.val = (L - 1 - k.val) + 1 := by have := k.isLt; omega
    rw [hexp, pow_succ]; ring

private lemma wordEnergy_lt_three_pow (L : ℕ) (w : Fin L → Bool) :
    wordEnergy L w < 3 ^ L := by
  induction L with
  | zero => unfold wordEnergy; simp
  | succ m ih =>
    have hsnoc : Fin.snoc (α := fun _ => Bool) (Fin.init w) (w (Fin.last m)) = w := by
      ext i
      refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j => by simp [Fin.init, Fin.snoc_castSucc]) i
    rw [← hsnoc, wordEnergy_snoc]
    have hih := ih (Fin.init w)
    have hcnt : countTrue (Fin.init w) ≤ m := countTrue_le (Fin.init w)
    have h3 : 3 ^ countTrue (Fin.init w) ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hcnt
    have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ]; ring
    cases w (Fin.last m) <;> simp <;> omega

private lemma eUnit_add (x y : ℝ) : eUnit (x + y) = eUnit x * eUnit y := by
  unfold eUnit
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma eUnit_zero : eUnit 0 = 1 := by
  unfold eUnit; simp

private lemma eUnit_conj (x : ℝ) : star (eUnit x) = eUnit (-x) := by
  unfold eUnit
  change starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))) = _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

private lemma eUnit_re (x : ℝ) : (eUnit x).re = Real.cos (2 * Real.pi * x) := by
  unfold eUnit
  have h : (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma eUnit_neg_half_nat (m : ℕ) :
    eUnit (-(m : ℝ) * (1 / 2 : ℝ)) = (-1 : ℂ) ^ m := by
  unfold eUnit
  have h : (2 : ℂ) * Real.pi * Complex.I * ((-(m : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) =
      (m : ℕ) * (-(Real.pi * Complex.I)) := by
    push_cast; ring
  rw [h, Complex.exp_nat_mul]
  congr 1
  rw [Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-! ### Theorem 10 (`f_L^(1)(1/2) = 2 / (L * 2^L) * C(2L - 2, L - 1)`) -/

/-- **Theorem 10 (Wave 267B — Exact Closed-Form `φ = 1/2` Anti-Peak Identity).**
For EVERY `L ≥ 1`:
`f_sol L (1 / 2) = (2 : ℝ) / ((L : ℝ) * 2 ^ L) * (Nat.choose (2 * L - 2) (L - 1) : ℝ)`. -/
theorem theorem_sol_half_exact_antipeak_identity (L : ℕ) (hL : 1 ≤ L) :
    f_sol L (1 / 2 : ℝ) = (2 : ℝ) / ((L : ℝ) * (2 : ℝ) ^ L) * (Nat.choose (2 * L - 2) (L - 1) : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  have hchoose_card : ∀ (k s : ℕ),
      ((Finset.univ : Finset (Fin k → Bool)).filter (fun w => countTrue w = s)).card = k.choose s := by
    intro k s
    have hbij : ((Finset.univ : Finset (Fin k → Bool)).filter (fun w => countTrue w = s)).card =
        (Finset.powersetCard s (Finset.univ : Finset (Fin k))).card := by
      refine Finset.card_bij (fun w _ => Finset.univ.filter (fun i : Fin k => w i = true))
        (fun w hw => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hw).2⟩)
        (fun w₁ _ w₂ _ heq => by
          ext i
          have hmem : i ∈ Finset.univ.filter (fun j : Fin k => w₁ j = true) ↔
              i ∈ Finset.univ.filter (fun j : Fin k => w₂ j = true) := by rw [heq]
          simpa using hmem)
        (fun S hS => ⟨fun i => decide (i ∈ S), ?_, by ext i; simp⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : Finset.univ.filter (fun i : Fin k => decide (i ∈ S) = true) = S := by ext i; simp
      unfold countTrue; rw [this]; exact (Finset.mem_powersetCard.mp hS).2
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  -- Evaluate each weight-`s` character sum at `φ = 1/2`.
  have hsum_s : ∀ s : ℕ,
      ∑ w ∈ (Finset.univ : Finset (Fin (n + 1) → Bool)).filter (fun w => countTrue w = s),
        eUnit (-(wordEnergy (n + 1) w : ℝ) * (1 / 2 : ℝ)) =
      Complex.ofReal ((n.choose s : ℝ) - (if s = 0 then 0 else (n.choose (s - 1) : ℝ))) := by
    intro s
    have hreidx :
        ∑ w ∈ (Finset.univ : Finset (Fin (n + 1) → Bool)).filter (fun w => countTrue w = s),
          eUnit (-(wordEnergy (n + 1) w : ℝ) * (1 / 2 : ℝ)) =
        ∑ p ∈ (Finset.univ : Finset ((Fin n → Bool) × Bool)).filter
            (fun p => countTrue (finSuccBoolEquiv n p) = s),
          eUnit (-(wordEnergy (n + 1) (finSuccBoolEquiv n p) : ℝ) * (1 / 2 : ℝ)) := by
      symm
      exact Finset.sum_bij (fun p _ => finSuccBoolEquiv n p)
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun a _ b _ hab => (finSuccBoolEquiv n).injective hab)
        (fun w hw => ⟨(finSuccBoolEquiv n).symm w,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hw).2⟩,
          Equiv.apply_symm_apply _ _⟩)
        (fun _ _ => rfl)
    rw [hreidx, Finset.sum_filter, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    have hterm : ∀ (w : Fin n → Bool) (b : Bool),
        eUnit (-(wordEnergy (n + 1) (finSuccBoolEquiv n (w, b)) : ℝ) * (1 / 2 : ℝ)) =
          if b then (-1 : ℂ) else (1 : ℂ) := by
      intro w b
      rw [eUnit_neg_half_nat]
      change (-1 : ℂ) ^ wordEnergy (n + 1) (Fin.snoc (α := fun _ => Bool) w b) = _
      rw [wordEnergy_snoc]
      cases b
      · simp [pow_mul]
      · simp only [↓reduceIte, pow_add]
        have hodd3 : Odd 3 := ⟨1, by norm_num⟩
        rcases hodd3.pow (n := countTrue w) with ⟨k, hk⟩
        rw [hk, pow_succ, pow_mul, pow_mul]
        norm_num
    simp_rw [hterm]
    simp only [↓reduceIte, Bool.false_eq_true]
    -- Split sum into `b = true` (`countTrue w + 1 = s`) and `b = false` (`countTrue w = s`).
    have hsplit_sum :
        ∑ w : Fin n → Bool,
          ((if countTrue (finSuccBoolEquiv n (w, true)) = s then (-1 : ℂ) else 0) +
           (if countTrue (finSuccBoolEquiv n (w, false)) = s then (1 : ℂ) else 0)) =
        (∑ w : Fin n → Bool, if countTrue w = s then (1 : ℂ) else 0) -
        (∑ w : Fin n → Bool, if countTrue w + 1 = s then (1 : ℂ) else 0) := by
      rw [Finset.sum_add_distrib, sub_eq_add_neg, add_comm]
      congr 1
      · refine Finset.sum_congr rfl (fun w _ => ?_)
        change (if countTrue (Fin.snoc (α := fun _ => Bool) w false) = s then (1 : ℂ) else 0) = _
        rw [countTrue_snoc]; simp
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        change (if countTrue (Fin.snoc (α := fun _ => Bool) w true) = s then (-1 : ℂ) else 0) = _
        rw [countTrue_snoc]; simp
        split_ifs <;> ring
    rw [hsplit_sum]
    have hA : (∑ w : Fin n → Bool, if countTrue w = s then (1 : ℂ) else 0) = (n.choose s : ℂ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hchoose_card n s]
    have hB : (∑ w : Fin n → Bool, if countTrue w + 1 = s then (1 : ℂ) else 0) =
        if s = 0 then 0 else (n.choose (s - 1) : ℂ) := by
      cases s with
      | zero => simp
      | succ s' =>
        have hfeq : (Finset.univ : Finset (Fin n → Bool)).filter (fun w => countTrue w + 1 = s' + 1) =
            (Finset.univ : Finset (Fin n → Bool)).filter (fun w => countTrue w = s') := by
          ext w; simp
        rw [← Finset.sum_filter, hfeq, Finset.sum_const, nsmul_eq_mul, mul_one, hchoose_card n s']
        simp
    rw [hA, hB]
    cases s with
    | zero => simp
    | succ s' => simp
  -- Substitute into `f_sol (n + 1) (1 / 2)` and evaluate the Vandermonde–Catalan sum!
  unfold f_sol
  simp_rw [hsum_s, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  -- Prove `((n + 1) : ℝ) * ∑_{s=0}^{n+1} (C(n, s) - C(n, s - 1))^2 = 2 * C(2n, n)`.
  have hsum_catalan :
      ((n + 1 : ℕ) : ℝ) *
        ∑ s ∈ Finset.range (n + 2),
          ((n.choose s : ℝ) - if s = 0 then 0 else (n.choose (s - 1) : ℝ)) ^ 2 =
      2 * ((2 * n).choose n : ℝ) := by
    have hsplit_sq :
        ∑ s ∈ Finset.range (n + 2),
          ((n.choose s : ℝ) - if s = 0 then 0 else (n.choose (s - 1) : ℝ)) ^ 2 =
        (∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) ^ 2) +
        (∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) ^ 2) -
        2 * (∑ s ∈ Finset.range n, (n.choose (s + 1) : ℝ) * (n.choose s : ℝ)) := by
      have hexp : ∀ s ∈ Finset.range (n + 2),
          ((n.choose s : ℝ) - if s = 0 then 0 else (n.choose (s - 1) : ℝ)) ^ 2 =
          (n.choose s : ℝ) ^ 2 + (if s = 0 then (0 : ℝ) else (n.choose (s - 1) : ℝ) ^ 2) -
          2 * ((n.choose s : ℝ) * (if s = 0 then 0 else (n.choose (s - 1) : ℝ))) := by
        intro s _
        cases s <;> simp
        ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : ∑ s ∈ Finset.range (n + 2), (n.choose s : ℝ) ^ 2 =
          ∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) ^ 2 := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega)]; simp
      have h2 : ∑ s ∈ Finset.range (n + 2), (if s = 0 then (0 : ℝ) else (n.choose (s - 1) : ℝ) ^ 2) =
          ∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) ^ 2 := by
        rw [Finset.sum_range_succ']; simp
      have h3 : ∑ s ∈ Finset.range (n + 2),
            (n.choose s : ℝ) * (if s = 0 then 0 else (n.choose (s - 1) : ℝ)) =
          ∑ s ∈ Finset.range n, (n.choose (s + 1) : ℝ) * (n.choose s : ℝ) := by
        rw [Finset.sum_range_succ']; simp only [↓reduceIte, mul_zero, add_zero, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, Nat.add_sub_cancel]
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega)]; simp
      rw [h1, h2, h3]
    rw [hsplit_sq]
    have hvand1 : ∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) ^ 2 = ((2 * n).choose n : ℝ) := by
      have hnat := Nat.sum_range_choose_sq n
      have hcast : ((∑ s ∈ Finset.range (n + 1), n.choose s ^ 2 : ℕ) : ℝ) = ((2 * n).choose n : ℝ) := by
        exact_mod_cast hnat
      simpa using hcast
    rw [hvand1]
    cases n with
    | zero => norm_num
    | succ m =>
      have hvand2 : ∑ s ∈ Finset.range (m + 1), ((m + 1).choose (s + 1) : ℝ) * ((m + 1).choose s : ℝ) =
          ((2 * (m + 1)).choose m : ℝ) := by
        have hnat : ∑ s ∈ Finset.range (m + 1), (m + 1).choose (s + 1) * (m + 1).choose s =
            (2 * (m + 1)).choose m := by
          have hv := Nat.add_choose_eq (m + 1) (m + 1) m
          rw [show (m + 1) + (m + 1) = 2 * (m + 1) by omega, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
          rw [hv]
          refine Finset.sum_congr rfl (fun s hs => ?_)
          have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          rw [mul_comm]
          congr 1
          have hsym := Nat.choose_symm (show m - s ≤ m + 1 by omega)
          rw [show m + 1 - (m - s) = s + 1 by omega] at hsym
          exact hsym
        have hcast : ((∑ s ∈ Finset.range (m + 1), (m + 1).choose (s + 1) * (m + 1).choose s : ℕ) : ℝ) =
            ((2 * (m + 1)).choose m : ℝ) := by exact_mod_cast hnat
        simpa using hcast
      rw [hvand2]
      have hcat : ((m + 1 + 1 : ℕ) : ℝ) * ((2 * (m + 1)).choose m : ℝ) =
          ((m + 1 : ℕ) : ℝ) * ((2 * (m + 1)).choose (m + 1) : ℝ) := by
        have hnat := Nat.choose_succ_right_eq (2 * (m + 1)) m
        have hsub : 2 * (m + 1) - m = m + 1 + 1 := by omega
        rw [hsub] at hnat
        have hcast : (((2 * (m + 1)).choose (m + 1) * (m + 1) : ℕ) : ℝ) =
            (((2 * (m + 1)).choose m * (m + 1 + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast ⊢; linarith
      push_cast at hcat ⊢
      linarith
  have hLne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2ne : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  have hsub1 : 2 * (n + 1) - 2 = 2 * n := by omega
  have hsub2 : n + 1 - 1 = n := by omega
  rw [hsub1, hsub2]
  have hdiv : ∑ s ∈ Finset.range (n + 1 + 1),
      ((n.choose s : ℝ) - if s = 0 then 0 else (n.choose (s - 1) : ℝ)) ^ 2 =
      2 * ((2 * n).choose n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    rw [eq_div_iff hLne, mul_comm]; exact hsum_catalan
  rw [hdiv]
  field_simp [hLne, h2ne]

/-! ### Theorem 11 (Exact `3^a`-Shift Identity & Exact Loewner `Y_+/Y_-` Clipping Inequality) -/

/-- Exact coordinate formula for `U_sol L φ e_a`. -/
private lemma U_sol_basis_coord (L a : ℕ) (φ : ℝ) (j : ℕ) :
    U_sol L φ (fun k => if k = a then (1 : ℂ) else 0) j =
    if a ≤ j ∧ j ≤ a + L then
      ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ L *
        ∑ w ∈ (Finset.univ : Finset (Fin L → Bool)).filter (fun w => countTrue w = j - a),
          eUnit (-(3 : ℝ) ^ a * (wordEnergy L w : ℝ) * φ)
    else 0 := by
  induction L generalizing φ j with
  | zero =>
    unfold U_sol
    dsimp only
    by_cases hja : j = a
    · subst j
      have hfilt : (Finset.univ : Finset (Fin 0 → Bool)).filter (fun w => countTrue w = 0) =
          Finset.univ := by
        ext w; simp [countTrue]
      have hcond : a ≤ a ∧ a ≤ a + 0 := by omega
      simp only [hcond, ↓reduceIte, Nat.sub_self, pow_zero, one_mul, hfilt]
      simp [wordEnergy, eUnit_zero]
    · have hnot : ¬ (a ≤ j ∧ j ≤ a + 0) := by omega
      simp only [hja, hnot, ↓reduceIte]
  | succ m ih =>
    unfold U_sol U_step
    rw [ih (2 * φ) j]
    by_cases hrange : a ≤ j ∧ j ≤ a + (m + 1)
    · rw [ite_eq_left hrange]
      set s := j - a
      have hs_le : s ≤ m + 1 := by omega
      -- Split the RHS sum over `{w : Fin (m + 1) → Bool | countTrue w = s}` via `finSuccBoolEquiv m`.
      have hrhs_split :
          ∑ w ∈ (Finset.univ : Finset (Fin (m + 1) → Bool)).filter (fun w => countTrue w = s),
            eUnit (-(3 : ℝ) ^ a * (wordEnergy (m + 1) w : ℝ) * φ) =
          (∑ w ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun w => countTrue w = s),
            eUnit (-(3 : ℝ) ^ a * (wordEnergy m w : ℝ) * (2 * φ))) +
          (if s = 0 then 0 else
            eUnit (-(3 : ℝ) ^ (a + s - 1) * φ) *
            ∑ w ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun w => countTrue w = s - 1),
              eUnit (-(3 : ℝ) ^ a * (wordEnergy m w : ℝ) * (2 * φ))) := by
        have hreidx :
            ∑ w ∈ (Finset.univ : Finset (Fin (m + 1) → Bool)).filter (fun w => countTrue w = s),
              eUnit (-(3 : ℝ) ^ a * (wordEnergy (m + 1) w : ℝ) * φ) =
            ∑ p ∈ (Finset.univ : Finset ((Fin m → Bool) × Bool)).filter
                (fun p => countTrue (finSuccBoolEquiv m p) = s),
              eUnit (-(3 : ℝ) ^ a * (wordEnergy (m + 1) (finSuccBoolEquiv m p) : ℝ) * φ) := by
          symm
          exact Finset.sum_bij (fun p _ => finSuccBoolEquiv m p)
            (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
            (fun x _ y _ hxy => (finSuccBoolEquiv m).injective hxy)
            (fun w hw => ⟨(finSuccBoolEquiv m).symm w,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hw).2⟩,
              Equiv.apply_symm_apply _ _⟩)
            (fun _ _ => rfl)
        rw [hreidx, Finset.sum_filter, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_bool]
        rw [Finset.sum_add_distrib, add_comm]
        congr 1
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          change (if countTrue (Fin.snoc (α := fun _ => Bool) w false) = s then
              eUnit (-(3 : ℝ) ^ a * (wordEnergy (m + 1) (Fin.snoc (α := fun _ => Bool) w false) : ℝ) * φ)
              else 0) = _
          rw [countTrue_snoc, wordEnergy_snoc]
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          split_ifs
          · congr 1; push_cast; ring
          · rfl
        · cases s with
          | zero =>
            simp only [↓reduceIte]
            apply Finset.sum_eq_zero
            intro w _
            change (if countTrue (Fin.snoc (α := fun _ => Bool) w true) = 0 then _ else 0) = 0
            rw [countTrue_snoc]; simp
          | succ s' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
              Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl (fun w _ => ?_)
            change (if countTrue (Fin.snoc (α := fun _ => Bool) w true) = s' + 1 then
                eUnit (-(3 : ℝ) ^ a * (wordEnergy (m + 1) (Fin.snoc (α := fun _ => Bool) w true) : ℝ) * φ)
                else 0) = _
            rw [countTrue_snoc, wordEnergy_snoc]
            simp only [↓reduceIte, Nat.add_right_cancel_iff]
            split_ifs with hcnt
            · rw [← eUnit_add]
              congr 1
              rw [hcnt, show a + (s' + 1) - 1 = a + s' by omega, pow_add]
              push_cast; ring
            · simp
      rw [hrhs_split, pow_succ', mul_assoc, mul_add]
      -- Match the two summands inside `U_step`!
      have hterm1 :
          (if a ≤ j ∧ j ≤ a + m then
            ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ m *
              ∑ w ∈ Finset.univ.filter (fun w : Fin m → Bool => countTrue w = j - a),
                eUnit (-(3 : ℝ) ^ a * (wordEnergy m w : ℝ) * (2 * φ))
           else 0) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ m *
            ∑ w ∈ Finset.univ.filter (fun w : Fin m → Bool => countTrue w = s),
              eUnit (-(3 : ℝ) ^ a * (wordEnergy m w : ℝ) * (2 * φ)) := by
        by_cases hjm : j ≤ a + m
        · have hcond : a ≤ j ∧ j ≤ a + m := ⟨hrange.1, hjm⟩
          rw [ite_eq_left hcond]
        · have hs_gt : s = m + 1 := by omega
          have hempty : (Finset.univ : Finset (Fin m → Bool)).filter (fun w => countTrue w = s) = ∅ := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            have := countTrue_le w; omega
          have hnot : ¬ (a ≤ j ∧ j ≤ a + m) := by omega
          rw [ite_eq_right hnot, hempty, Finset.sum_empty, mul_zero]
      have hterm2 :
          (if j = 0 then 0 else eUnit (-(3 : ℝ) ^ (j - 1) * φ) * U_sol m (2 * φ) (fun k => if k = a then 1 else 0) (j - 1)) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ m *
            (if s = 0 then 0 else
              eUnit (-(3 : ℝ) ^ (a + s - 1) * φ) *
                ∑ w ∈ Finset.univ.filter (fun w : Fin m → Bool => countTrue w = s - 1),
                  eUnit (-(3 : ℝ) ^ a * (wordEnergy m w : ℝ) * (2 * φ))) := by
        by_cases hs0 : s = 0
        · rw [ite_eq_left hs0, mul_zero]
          by_cases hj0 : j = 0
          · rw [ite_eq_left hj0]
          · rw [ite_eq_right hj0, ih (2 * φ) (j - 1)]
            have hnot : ¬ (a ≤ j - 1 ∧ j - 1 ≤ a + m) := by omega
            rw [ite_eq_right hnot, mul_zero]
        · have hj_pos : j ≠ 0 := by omega
          have hjm1 : a ≤ j - 1 ∧ j - 1 ≤ a + m := by omega
          have hja_eq : j - 1 - a = s - 1 := by omega
          have hjeq : a + s - 1 = j - 1 := by omega
          rw [ite_eq_right hj_pos, ite_eq_right hs0, ih (2 * φ) (j - 1), ite_eq_left hjm1, hja_eq, hjeq]
          ring
      rw [hterm1, hterm2]
      ring
    · rw [ite_eq_right hrange]
      have hnot1 : ¬ (a ≤ j ∧ j ≤ a + m) := by omega
      rw [ite_eq_right hnot1, zero_add]
      by_cases hj0 : j = 0
      · rw [ite_eq_left hj0, mul_zero]
      · rw [ite_eq_right hj0, ih (2 * φ) (j - 1)]
        have hnot2 : ¬ (a ≤ j - 1 ∧ j - 1 ≤ a + m) := by omega
        rw [ite_eq_right hnot2, mul_zero, mul_zero]

/-- **Theorem 11 (Wave 267B — Exact `3^a`-Shift Identity & Exact Loewner `Y_+/Y_-` Clipping).**
(a) Exact `3^a`-shift identity: for all `L : ℕ`, `a : ℕ`, `φ : ℝ`,
    `∑ j ∈ Finset.range (a + L + 1), ‖U_sol L φ (fun k => if k = a then 1 else 0) j‖ ^ 2 = f_sol L ((3 : ℝ) ^ a * φ)`
    (and `U_sol L φ e_a j = 0` outside `[a, a + L]`).
(b) Exact Loewner `Y_+/Y_-` clipping inequality: for any finite index set `R`, real weights `Y : R → ℝ`,
    matrices `A, A_tilde : R → Fin n → Fin n → ℂ` with `0 ≤ quadForm (A_tilde r) x ≤ quadForm (A r) x`
    whenever `Y r > 0` and `A_tilde r = A r` whenever `Y r ≤ 0`,
    `∑ r : R, Y r * quadForm (A_tilde r) x ≤ ∑ r : R, Y r * quadForm (A r) x` for ALL `x : Fin n → ℂ`. -/
theorem theorem_sol_3pow_shift_and_loewner_Yplus_clipping :
    (∀ (L a : ℕ) (φ : ℝ),
      (∀ j : ℕ, j < a ∨ a + L < j → U_sol L φ (fun k => if k = a then 1 else 0) j = 0) ∧
      ∑ j ∈ Finset.range (a + L + 1),
        ‖U_sol L φ (fun k => if k = a then 1 else 0) j‖ ^ 2 = f_sol L ((3 : ℝ) ^ a * φ)) ∧
    (∀ {R : Type*} [Fintype R] {n : ℕ} (Y : R → ℝ)
      (A A_tilde : R → Fin n → Fin n → ℂ) (x : Fin n → ℂ),
      (∀ r : R, 0 < Y r → 0 ≤ quadForm (A_tilde r) x ∧ quadForm (A_tilde r) x ≤ quadForm (A r) x) →
      (∀ r : R, Y r ≤ 0 → A_tilde r = A r) →
      ∑ r : R, Y r * quadForm (A_tilde r) x ≤ ∑ r : R, Y r * quadForm (A r) x) := by
  constructor
  · intro L a φ
    constructor
    · intro j hj
      rw [U_sol_basis_coord]
      have hnot : ¬ (a ≤ j ∧ j ≤ a + L) := by omega
      simp [hnot]
    · unfold f_sol
      have hsplit :
          ∑ j ∈ Finset.range (a + L + 1), ‖U_sol L φ (fun k => if k = a then 1 else 0) j‖ ^ 2 =
          ∑ j ∈ Finset.Ico a (a + L + 1), ‖U_sol L φ (fun k => if k = a then 1 else 0) j‖ ^ 2 := by
        symm
        apply Finset.sum_subset
        · intro j hj; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
        · intro j hj hnot
          have hlt : j < a := by
            have := Finset.mem_range.mp hj
            simp only [Finset.mem_Ico, not_and, not_lt] at hnot
            by_contra hge; exact absurd (by omega : j < a + L + 1) (not_lt.mpr (hnot (by omega)))
          rw [U_sol_basis_coord]
          have : ¬ (a ≤ j ∧ j ≤ a + L) := by omega
          simp [this]
      rw [hsplit, Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j - a)
        (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
        (fun x hx y hy hxy => by
          have := Finset.mem_Ico.mp hx; have := Finset.mem_Ico.mp hy; omega)
        (fun s hs => ⟨a + s, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩,
          Nat.add_sub_cancel_left a s⟩)
        (fun j hj => ?_)
      have hj_in : a ≤ j ∧ j ≤ a + L := by have := Finset.mem_Ico.mp hj; omega
      rw [U_sol_basis_coord, ite_eq_left hj_in]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ 1 / Real.sqrt 2 by positivity), mul_pow]
      have hpow_norm : ((1 / Real.sqrt 2) ^ L) ^ 2 = 1 / (2 : ℝ) ^ L := by
        rw [← pow_mul, mul_comm L 2, pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num), one_div_pow]
      have hsum_eq :
          ∑ w ∈ (Finset.univ : Finset (Fin L → Bool)).filter (fun w => countTrue w = j - a),
            eUnit (-(3 : ℝ) ^ a * (wordEnergy L w : ℝ) * φ) =
          ∑ w ∈ (Finset.univ : Finset (Fin L → Bool)).filter (fun w => countTrue w = j - a),
            eUnit (-(wordEnergy L w : ℝ) * ((3 : ℝ) ^ a * φ)) :=
        Finset.sum_congr rfl (fun w _ => by congr 1; ring)
      rw [hpow_norm, hsum_eq]
  · intro R _ n Y A A_tilde x hpos hnonpos
    refine Finset.sum_le_sum (fun r _ => ?_)
    by_cases hY : 0 < Y r
    · exact mul_le_mul_of_nonneg_left (hpos r hY).2 hY.le
    · rw [hnonpos r (le_of_not_gt hY)]

/-! ### Theorem 12 (Fixed-Weight Injectivity, Nonnegative Fourier Expansion, FKG Sign-Reversal & Exact `n = 6` Counterexample) -/

/-- Fixed-weight injectivity of `wordEnergy L` by peeling the rightmost bit via `Fin.snoc`. -/
private lemma wordEnergy_fixed_weight_injective (L : ℕ) (w₁ w₂ : Fin L → Bool)
    (hcnt : countTrue w₁ = countTrue w₂) (hE : wordEnergy L w₁ = wordEnergy L w₂) :
    w₁ = w₂ := by
  induction L with
  | zero => ext i; exact Fin.elim0 i
  | succ m ih =>
    have hsnoc1 : Fin.snoc (α := fun _ => Bool) (Fin.init w₁) (w₁ (Fin.last m)) = w₁ := by
      ext i; refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j => by simp [Fin.init, Fin.snoc_castSucc]) i
    have hsnoc2 : Fin.snoc (α := fun _ => Bool) (Fin.init w₂) (w₂ (Fin.last m)) = w₂ := by
      ext i; refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j => by simp [Fin.init, Fin.snoc_castSucc]) i
    rw [← hsnoc1, ← hsnoc2, wordEnergy_snoc, wordEnergy_snoc] at hE
    rw [← hsnoc1, ← hsnoc2, countTrue_snoc, countTrue_snoc] at hcnt
    -- Mod 2 forces `w₁ (Fin.last m) = w₂ (Fin.last m)`.
    have hlast_eq : w₁ (Fin.last m) = w₂ (Fin.last m) := by
      have hodd3 : Odd 3 := ⟨1, by norm_num⟩
      have hmod1 : (2 * wordEnergy m (Fin.init w₁) + if w₁ (Fin.last m) then 3 ^ countTrue (Fin.init w₁) else 0) % 2 =
          if w₁ (Fin.last m) then 1 else 0 := by
        cases w₁ (Fin.last m)
        · simp
        · simp only [↓reduceIte, Nat.mul_add_mod]
          rcases hodd3.pow (n := countTrue (Fin.init w₁)) with ⟨t, ht⟩
          rw [ht]; omega
      have hmod2 : (2 * wordEnergy m (Fin.init w₂) + if w₂ (Fin.last m) then 3 ^ countTrue (Fin.init w₂) else 0) % 2 =
          if w₂ (Fin.last m) then 1 else 0 := by
        cases w₂ (Fin.last m)
        · simp
        · simp only [↓reduceIte, Nat.mul_add_mod]
          rcases hodd3.pow (n := countTrue (Fin.init w₂)) with ⟨t, ht⟩
          rw [ht]; omega
      have hmeq : (if w₁ (Fin.last m) then 1 else 0) = (if w₂ (Fin.last m) then 1 else 0) := by
        rw [← hmod1, hE, hmod2]
      cases h1 : w₁ (Fin.last m) <;> cases h2 : w₂ (Fin.last m) <;> simp [h1, h2] at hmeq ⊢
    rw [hlast_eq] at hcnt hE
    have hcnt_init : countTrue (Fin.init w₁) = countTrue (Fin.init w₂) := by
      cases w₂ (Fin.last m) <;> simp at hcnt <;> omega
    rw [hcnt_init] at hE
    have hE_init : wordEnergy m (Fin.init w₁) = wordEnergy m (Fin.init w₂) := by omega
    have hinit_eq : Fin.init w₁ = Fin.init w₂ := ih (Fin.init w₁) (Fin.init w₂) hcnt_init hE_init
    rw [← hsnoc1, ← hsnoc2, hinit_eq, hlast_eq]

/-- Exact finite Fourier cosine expansion of `f_sol L φ`. -/
private lemma f_sol_fourier_expansion (L : ℕ) (φ : ℝ) :
    f_sol L φ =
      ∑ m ∈ Finset.Icc (-(3 ^ L : ℤ)) (3 ^ L : ℤ),
        fourierCoeff_sol L m * Real.cos (2 * Real.pi * (m : ℝ) * φ) := by
  unfold f_sol
  -- Step 1: Expand each `‖∑_{|w|=s} eUnit (-E w * φ)‖^2` as double sum of cosines.
  have hnorm_sq : ∀ s : ℕ,
      ‖∑ w ∈ (Finset.univ : Finset (Fin L → Bool)).filter (fun w => countTrue w = s),
          eUnit (-(wordEnergy L w : ℝ) * φ)‖ ^ 2 =
      ∑ w ∈ (Finset.univ : Finset (Fin L → Bool)).filter (fun w => countTrue w = s),
        ∑ w' ∈ (Finset.univ : Finset (Fin L → Bool)).filter (fun w => countTrue w = s),
          Real.cos (2 * Real.pi * (((wordEnergy L w' : ℤ) - (wordEnergy L w : ℤ) : ℤ) : ℝ) * φ) := by
    intro s
    set S := (Finset.univ : Finset (Fin L → Bool)).filter (fun w => countTrue w = s)
    set z : ℂ := ∑ w ∈ S, eUnit (-(wordEnergy L w : ℝ) * φ)
    have hz_sq : ‖z‖ ^ 2 = (z * star z).re := by
      have h1 : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.conj_mul']
        exact_mod_cast (rfl : ((‖z‖ ^ 2 : ℝ) : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ))
      rw [h1, Complex.ofReal_re]
    rw [hz_sq]
    dsimp only [z]
    rw [star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun w' _ => ?_)
    rw [eUnit_conj, ← eUnit_add, eUnit_re]
    congr 1; push_cast; ring
  simp_rw [hnorm_sq]
  -- Step 2: Combine `∑_{s ≤ L} ∑_{|w|=s} ∑_{|w'|=s}` into sum over `{(w, w') | |w| = |w'|}`.
  have hcomb :
      ∑ s ∈ Finset.range (L + 1),
        ∑ w ∈ (Finset.univ : Finset (Fin L → Bool)).filter (fun w => countTrue w = s),
          ∑ w' ∈ (Finset.univ : Finset (Fin L → Bool)).filter (fun w => countTrue w = s),
            Real.cos (2 * Real.pi * (((wordEnergy L w' : ℤ) - (wordEnergy L w : ℤ) : ℤ) : ℝ) * φ) =
      ∑ p ∈ (Finset.univ : Finset ((Fin L → Bool) × (Fin L → Bool))).filter
          (fun p => countTrue p.1 = countTrue p.2),
        Real.cos (2 * Real.pi * (((wordEnergy L p.2 : ℤ) - (wordEnergy L p.1 : ℤ) : ℤ) : ℝ) * φ) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset ((Fin L → Bool) × (Fin L → Bool))).filter
        (fun p => countTrue p.1 = countTrue p.2))
      (t := Finset.range (L + 1))
      (g := fun p : (Fin L → Bool) × (Fin L → Bool) => countTrue p.1)
      (f := fun p : (Fin L → Bool) × (Fin L → Bool) =>
        Real.cos (2 * Real.pi * (((wordEnergy L p.2 : ℤ) - (wordEnergy L p.1 : ℤ) : ℤ) : ℝ) * φ))
      (fun p _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (countTrue_le p.1)))
    rw [← hfib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← Finset.sum_product']
    congr 1
    ext ⟨w, w'⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, h2], h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, by rw [← h1, h2]⟩
  rw [hcomb]
  -- Step 3: Group by `m = E(w') - E(w) ∈ Finset.Icc (-(3^L)) (3^L)`.
  have hfib_m := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset ((Fin L → Bool) × (Fin L → Bool))).filter
      (fun p => countTrue p.1 = countTrue p.2))
    (t := Finset.Icc (-(3 ^ L : ℤ)) (3 ^ L : ℤ))
    (g := fun p : (Fin L → Bool) × (Fin L → Bool) => (wordEnergy L p.2 : ℤ) - (wordEnergy L p.1 : ℤ))
    (f := fun p : (Fin L → Bool) × (Fin L → Bool) =>
      Real.cos (2 * Real.pi * (((wordEnergy L p.2 : ℤ) - (wordEnergy L p.1 : ℤ) : ℤ) : ℝ) * φ))
    (fun p _ => by
      have h1 : (wordEnergy L p.1 : ℤ) < (3 ^ L : ℤ) := by exact_mod_cast wordEnergy_lt_three_pow L p.1
      have h2 : (wordEnergy L p.2 : ℤ) < (3 ^ L : ℤ) := by exact_mod_cast wordEnergy_lt_three_pow L p.2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [← hfib_m, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have hfilt :
      ((Finset.univ : Finset ((Fin L → Bool) × (Fin L → Bool))).filter
        (fun p => countTrue p.1 = countTrue p.2)).filter
        (fun p => (wordEnergy L p.2 : ℤ) - (wordEnergy L p.1 : ℤ) = m) =
      (Finset.univ : Finset ((Fin L → Bool) × (Fin L → Bool))).filter
        (fun p => countTrue p.1 = countTrue p.2 ∧
          (wordEnergy L p.2 : ℤ) - (wordEnergy L p.1 : ℤ) = m) := by
    ext p; simp [Finset.mem_filter]
  rw [hfilt]
  have hconst :
      ∑ p ∈ (Finset.univ : Finset ((Fin L → Bool) × (Fin L → Bool))).filter
          (fun p => countTrue p.1 = countTrue p.2 ∧
            (wordEnergy L p.2 : ℤ) - (wordEnergy L p.1 : ℤ) = m),
        Real.cos (2 * Real.pi * (((wordEnergy L p.2 : ℤ) - (wordEnergy L p.1 : ℤ) : ℤ) : ℝ) * φ) =
      (((Finset.univ : Finset ((Fin L → Bool) × (Fin L → Bool))).filter
          (fun p => countTrue p.1 = countTrue p.2 ∧
            (wordEnergy L p.2 : ℤ) - (wordEnergy L p.1 : ℤ) = m)).card : ℝ) *
        Real.cos (2 * Real.pi * (m : ℝ) * φ) := by
    have hcongr : ∀ p ∈ (Finset.univ : Finset ((Fin L → Bool) × (Fin L → Bool))).filter
        (fun p => countTrue p.1 = countTrue p.2 ∧
          (wordEnergy L p.2 : ℤ) - (wordEnergy L p.1 : ℤ) = m),
        Real.cos (2 * Real.pi * (((wordEnergy L p.2 : ℤ) - (wordEnergy L p.1 : ℤ) : ℤ) : ℝ) * φ) =
        Real.cos (2 * Real.pi * (m : ℝ) * φ) := by
      intro p hp
      rw [(Finset.mem_filter.mp hp).2.2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  unfold fourierCoeff_sol
  ring

private lemma fourierCoeff_sol_neg (L : ℕ) (m : ℤ) :
    fourierCoeff_sol L (-m) = fourierCoeff_sol L m := by
  unfold fourierCoeff_sol
  congr 2
  refine Finset.card_bij (fun p _ => (p.2, p.1))
    (fun p hp => by
      rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h1.symm, by dsimp; omega⟩⟩)
    (fun a _ b _ hab => by cases a; cases b; simp at hab; exact Prod.ext hab.2 hab.1)
    (fun q hq => ⟨(q.2, q.1), by
      rcases (Finset.mem_filter.mp hq).2 with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h1.symm, by dsimp; omega⟩⟩, rfl⟩)

private lemma fourierCoeff_sol_zero (L : ℕ) : fourierCoeff_sol L 0 = 1 := by
  unfold fourierCoeff_sol
  have hcard :
      ((Finset.univ : Finset ((Fin L → Bool) × (Fin L → Bool))).filter
        (fun p => countTrue p.1 = countTrue p.2 ∧
          (wordEnergy L p.2 : ℤ) - (wordEnergy L p.1 : ℤ) = 0)).card = 2 ^ L := by
    have hbij :
        ((Finset.univ : Finset ((Fin L → Bool) × (Fin L → Bool))).filter
          (fun p => countTrue p.1 = countTrue p.2 ∧
            (wordEnergy L p.2 : ℤ) - (wordEnergy L p.1 : ℤ) = 0)).card =
        (Finset.univ : Finset (Fin L → Bool)).card := by
      refine Finset.card_bij (fun p _ => p.1)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb hab => by
          rcases (Finset.mem_filter.mp ha).2 with ⟨ha1, ha2⟩
          rcases (Finset.mem_filter.mp hb).2 with ⟨hb1, hb2⟩
          have ha_eq : a.1 = a.2 := wordEnergy_fixed_weight_injective L a.1 a.2 ha1 (by omega)
          have hb_eq : b.1 = b.2 := wordEnergy_fixed_weight_injective L b.1 b.2 hb1 (by omega)
          exact Prod.ext hab (by rw [← ha_eq, hab, hb_eq]))
        (fun w _ => ⟨(w, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, sub_self _⟩⟩, rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]

/-- Orthogonality integral `∫_0^1 cos(2π k φ) dφ = if k = 0 then 1 else 0` for all `k : ℤ`. -/
private lemma integral_cos_two_pi_int (k : ℤ) :
    ∫ φ in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * φ) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have hc_ne : 2 * Real.pi * (k : ℝ) ≠ 0 := by
      have hk_r : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) hk_r
    let F : ℝ → ℝ := fun φ => Real.sin (2 * Real.pi * (k : ℝ) * φ) / (2 * Real.pi * (k : ℝ))
    have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Real.cos (2 * Real.pi * (k : ℝ) * φ)) φ := by
      intro φ _
      have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * (k : ℝ) * t) (2 * Real.pi * (k : ℝ)) φ := by
        simpa using (hasDerivAt_id φ).const_mul (2 * Real.pi * (k : ℝ))
      have h2 := (Real.hasDerivAt_sin (2 * Real.pi * (k : ℝ) * φ)).comp φ h1
      have h3 := h2.div_const (2 * Real.pi * (k : ℝ))
      refine h3.congr_deriv ?_
      field_simp [hc_ne]
    have hint : IntervalIntegrable (fun φ : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * φ)) volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    have hsin1 : Real.sin (2 * Real.pi * (k : ℝ) * 1) = 0 := by
      rw [mul_one, show 2 * Real.pi * (k : ℝ) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi (2 * k)
    rw [hsin1]; simp

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma intervalIntegrable_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume 0 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma intervalIntegral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    ∫ x in (0 : ℝ)..1, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in (0 : ℝ)..1, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun, intervalIntegral.integral_add (hf a (Finset.mem_insert_self a s))
        (intervalIntegrable_finset_sum_real s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
        Finset.sum_insert ha, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma continuous_f_sol (L : ℕ) : Continuous (f_sol L) := by
  have heq : f_sol L = fun φ => ∑ m ∈ Finset.Icc (-(3 ^ L : ℤ)) (3 ^ L : ℤ),
      fourierCoeff_sol L m * Real.cos (2 * Real.pi * (m : ℝ) * φ) :=
    funext (f_sol_fourier_expansion L)
  rw [heq]
  exact continuous_finset_sum_real _ _ (fun m _ =>
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))

private lemma muExp_sol_one (L : ℕ) : muExp_sol L (fun _ => 1) = 1 := by
  unfold muExp_sol
  simp_rw [one_mul, f_sol_fourier_expansion]
  have hint : ∀ m ∈ Finset.Icc (-(3 ^ L : ℤ)) (3 ^ L : ℤ),
      IntervalIntegrable (fun φ : ℝ => fourierCoeff_sol L m * Real.cos (2 * Real.pi * (m : ℝ) * φ)) volume 0 1 :=
    fun m _ => (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [intervalIntegral_finset_sum_real _ (fun m φ => fourierCoeff_sol L m * Real.cos (2 * Real.pi * (m : ℝ) * φ)) hint]
  simp_rw [intervalIntegral.integral_const_mul, integral_cos_two_pi_int]
  have hmem : (0 : ℤ) ∈ Finset.Icc (-(3 ^ L : ℤ)) (3 ^ L : ℤ) :=
    Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (by positivity), by positivity⟩
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp [fourierCoeff_sol_zero]
  · intro m _ hm0; simp [hm0]
  · intro hnot; exact absurd hmem hnot

private lemma muExp_sol_cos (L : ℕ) (a : ℕ) (ha1 : 1 ≤ a) (ha_le : a ≤ 3 ^ L) :
    muExp_sol L (fun φ => Real.cos (2 * Real.pi * (a : ℝ) * φ)) = fourierCoeff_sol L (a : ℤ) := by
  unfold muExp_sol
  simp_rw [f_sol_fourier_expansion, Finset.mul_sum]
  have hint : ∀ m ∈ Finset.Icc (-(3 ^ L : ℤ)) (3 ^ L : ℤ),
      IntervalIntegrable (fun φ : ℝ =>
        Real.cos (2 * Real.pi * (a : ℝ) * φ) * (fourierCoeff_sol L m * Real.cos (2 * Real.pi * (m : ℝ) * φ))) volume 0 1 :=
    fun m _ => ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
  rw [intervalIntegral_finset_sum_real _
      (fun m φ => Real.cos (2 * Real.pi * (a : ℝ) * φ) * (fourierCoeff_sol L m * Real.cos (2 * Real.pi * (m : ℝ) * φ))) hint]
  have hterm : ∀ m ∈ Finset.Icc (-(3 ^ L : ℤ)) (3 ^ L : ℤ),
      ∫ φ in (0 : ℝ)..1,
        Real.cos (2 * Real.pi * (a : ℝ) * φ) * (fourierCoeff_sol L m * Real.cos (2 * Real.pi * (m : ℝ) * φ)) =
      fourierCoeff_sol L m * ((if (a : ℤ) + m = 0 then (1 : ℝ) else 0) +
        (if (a : ℤ) - m = 0 then (1 : ℝ) else 0)) / 2 := by
    intro m _
    have hprod : ∀ φ : ℝ,
        Real.cos (2 * Real.pi * (a : ℝ) * φ) * (fourierCoeff_sol L m * Real.cos (2 * Real.pi * (m : ℝ) * φ)) =
        (fourierCoeff_sol L m / 2) *
          (Real.cos (2 * Real.pi * (((a : ℤ) + m : ℤ) : ℝ) * φ) +
           Real.cos (2 * Real.pi * (((a : ℤ) - m : ℤ) : ℝ) * φ)) := by
      intro φ
      have hadd := Real.cos_add (2 * Real.pi * (a : ℝ) * φ) (2 * Real.pi * (m : ℝ) * φ)
      have hsub := Real.cos_sub (2 * Real.pi * (a : ℝ) * φ) (2 * Real.pi * (m : ℝ) * φ)
      have hcc : 2 * Real.cos (2 * Real.pi * (a : ℝ) * φ) * Real.cos (2 * Real.pi * (m : ℝ) * φ) =
          Real.cos (2 * Real.pi * (a : ℝ) * φ + 2 * Real.pi * (m : ℝ) * φ) +
          Real.cos (2 * Real.pi * (a : ℝ) * φ - 2 * Real.pi * (m : ℝ) * φ) := by linarith
      have h1 : 2 * Real.pi * (a : ℝ) * φ + 2 * Real.pi * (m : ℝ) * φ =
          2 * Real.pi * (((a : ℤ) + m : ℤ) : ℝ) * φ := by push_cast; ring
      have h2 : 2 * Real.pi * (a : ℝ) * φ - 2 * Real.pi * (m : ℝ) * φ =
          2 * Real.pi * (((a : ℤ) - m : ℤ) : ℝ) * φ := by push_cast; ring
      rw [h1, h2] at hcc
      calc Real.cos (2 * Real.pi * (a : ℝ) * φ) * (fourierCoeff_sol L m * Real.cos (2 * Real.pi * (m : ℝ) * φ))
          = (fourierCoeff_sol L m / 2) *
              (2 * Real.cos (2 * Real.pi * (a : ℝ) * φ) * Real.cos (2 * Real.pi * (m : ℝ) * φ)) := by ring
        _ = _ := by rw [hcc]
    simp_rw [hprod]
    have hint_p : IntervalIntegrable
        (fun φ : ℝ => Real.cos (2 * Real.pi * (((a : ℤ) + m : ℤ) : ℝ) * φ)) volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    have hint_m : IntervalIntegrable
        (fun φ : ℝ => Real.cos (2 * Real.pi * (((a : ℤ) - m : ℤ) : ℝ) * φ)) volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_p hint_m,
        integral_cos_two_pi_int, integral_cos_two_pi_int]
    ring
  rw [Finset.sum_congr rfl hterm]
  have h3L_nonneg : (0 : ℤ) ≤ (3 ^ L : ℤ) := by positivity
  have ha_le_Z : (a : ℤ) ≤ (3 ^ L : ℤ) := by exact_mod_cast ha_le
  have hmem_pos : (a : ℤ) ∈ Finset.Icc (-(3 ^ L : ℤ)) (3 ^ L : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, ha_le_Z⟩
  have hmem_neg : -(a : ℤ) ∈ Finset.Icc (-(3 ^ L : ℤ)) (3 ^ L : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum_split :
      ∑ m ∈ Finset.Icc (-(3 ^ L : ℤ)) (3 ^ L : ℤ),
        fourierCoeff_sol L m * ((if (a : ℤ) + m = 0 then (1 : ℝ) else 0) +
          (if (a : ℤ) - m = 0 then (1 : ℝ) else 0)) / 2 =
      (∑ m ∈ Finset.Icc (-(3 ^ L : ℤ)) (3 ^ L : ℤ),
        if m = -(a : ℤ) then fourierCoeff_sol L m / 2 else 0) +
      (∑ m ∈ Finset.Icc (-(3 ^ L : ℤ)) (3 ^ L : ℤ),
        if m = (a : ℤ) then fourierCoeff_sol L m / 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have h1 : ((a : ℤ) + m = 0) ↔ m = -(a : ℤ) := by omega
    have h2 : ((a : ℤ) - m = 0) ↔ m = (a : ℤ) := by omega
    simp only [h1, h2]
    split_ifs <;> ring
  rw [hsum_split, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [hmem_neg, hmem_pos, ↓reduceIte, fourierCoeff_sol_neg]
  ring

private lemma muExp_sol_cos_mul_cos (L a b : ℕ) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hab : a ≠ b)
    (hsum_le : a + b ≤ 3 ^ L) :
    muExp_sol L (fun φ => Real.cos (2 * Real.pi * (a : ℝ) * φ) * Real.cos (2 * Real.pi * (b : ℝ) * φ)) =
      (fourierCoeff_sol L ((a : ℤ) + (b : ℤ)) + fourierCoeff_sol L ((a : ℤ) - (b : ℤ))) / 2 := by
  have hprod : (fun φ : ℝ => Real.cos (2 * Real.pi * (a : ℝ) * φ) * Real.cos (2 * Real.pi * (b : ℝ) * φ)) =
      fun φ : ℝ => (1 / 2 : ℝ) *
        (Real.cos (2 * Real.pi * ((a + b : ℕ) : ℝ) * φ) +
         Real.cos (2 * Real.pi * ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : ℝ) * φ)) := by
    funext φ
    have hadd := Real.cos_add (2 * Real.pi * (a : ℝ) * φ) (2 * Real.pi * (b : ℝ) * φ)
    have hsub := Real.cos_sub (2 * Real.pi * (a : ℝ) * φ) (2 * Real.pi * (b : ℝ) * φ)
    have hcc : 2 * Real.cos (2 * Real.pi * (a : ℝ) * φ) * Real.cos (2 * Real.pi * (b : ℝ) * φ) =
        Real.cos (2 * Real.pi * (a : ℝ) * φ + 2 * Real.pi * (b : ℝ) * φ) +
        Real.cos (2 * Real.pi * (a : ℝ) * φ - 2 * Real.pi * (b : ℝ) * φ) := by linarith
    have h1 : 2 * Real.pi * (a : ℝ) * φ + 2 * Real.pi * (b : ℝ) * φ =
        2 * Real.pi * ((a + b : ℕ) : ℝ) * φ := by push_cast; ring
    have h2 : Real.cos (2 * Real.pi * (a : ℝ) * φ - 2 * Real.pi * (b : ℝ) * φ) =
        Real.cos (2 * Real.pi * ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : ℝ) * φ) := by
      rcases Int.natAbs_eq ((a : ℤ) - (b : ℤ)) with hpos | hneg
      · congr 1
        have hcast : ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := by
          have : (((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : ℤ) : ℝ) = ((a : ℤ) - (b : ℤ) : ℝ) := by
            exact_mod_cast hpos.symm
          simpa using this
        rw [hcast]; ring
      · rw [← Real.cos_neg]
        congr 1
        have hcast : ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := by
          have : (((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : ℤ) : ℝ) = (-((a : ℤ) - (b : ℤ)) : ℝ) := by
            have : ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : ℤ) = -((a : ℤ) - (b : ℤ)) := by omega
            exact_mod_cast this
          simpa using this
        rw [hcast]; ring
    rw [h1, h2] at hcc
    linarith
  rw [hprod]
  unfold muExp_sol
  have hfun : (fun φ : ℝ => (1 / 2 : ℝ) *
      (Real.cos (2 * Real.pi * ((a + b : ℕ) : ℝ) * φ) +
       Real.cos (2 * Real.pi * ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : ℝ) * φ)) * f_sol L φ) =
      fun φ : ℝ => (1 / 2 : ℝ) *
        (Real.cos (2 * Real.pi * ((a + b : ℕ) : ℝ) * φ) * f_sol L φ +
         Real.cos (2 * Real.pi * ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : ℝ) * φ) * f_sol L φ) := by
    funext φ; ring
  have hint1 : IntervalIntegrable
      (fun φ : ℝ => Real.cos (2 * Real.pi * ((a + b : ℕ) : ℝ) * φ) * f_sol L φ) volume 0 1 :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul (continuous_f_sol L)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun φ : ℝ => Real.cos (2 * Real.pi * ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : ℝ) * φ) * f_sol L φ) volume 0 1 :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul (continuous_f_sol L)).intervalIntegrable 0 1
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint1 hint2]
  change (1 / 2 : ℝ) * (muExp_sol L (fun φ => Real.cos (2 * Real.pi * ((a + b : ℕ) : ℝ) * φ)) +
      muExp_sol L (fun φ => Real.cos (2 * Real.pi * ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : ℝ) * φ))) = _
  have hab_ge1 : 1 ≤ Int.natAbs ((a : ℤ) - (b : ℤ)) := by omega
  have hab_le : Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ 3 ^ L := by omega
  rw [muExp_sol_cos L (a + b) (by omega) hsum_le,
      muExp_sol_cos L (Int.natAbs ((a : ℤ) - (b : ℤ))) hab_ge1 hab_le]
  have hf_abs : fourierCoeff_sol L (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℤ) =
      fourierCoeff_sol L ((a : ℤ) - (b : ℤ)) := by
    rcases Int.natAbs_eq ((a : ℤ) - (b : ℤ)) with hpos | hneg
    · rw [← hpos]
    · have : (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℤ) = -((a : ℤ) - (b : ℤ)) := by omega
      rw [this, fourierCoeff_sol_neg]
  rw [hf_abs]
  push_cast; ring

/-- Fast kernel-verified bitmask representation for `L = 6` (`Fin 64 ≃ (Fin 6 → Bool)`). -/
private def bits6 (mask : ℕ) : Fin 6 → Bool :=
  fun k => ((mask / 2 ^ k.val) % 2 == 1)

private def bits6ToNat (w : Fin 6 → Bool) : ℕ :=
  ∑ k : Fin 6, if w k then 2 ^ k.val else 0

private def energyPair6 (mask : ℕ) : ℕ × ℕ :=
  let b0 := (mask % 2 == 1)
  let b1 := ((mask / 2) % 2 == 1)
  let b2 := ((mask / 4) % 2 == 1)
  let b3 := ((mask / 8) % 2 == 1)
  let b4 := ((mask / 16) % 2 == 1)
  let b5 := ((mask / 32) % 2 == 1)
  let s0 := 0
  let s1 := s0 + if b0 then 1 else 0
  let s2 := s1 + if b1 then 1 else 0
  let s3 := s2 + if b2 then 1 else 0
  let s4 := s3 + if b3 then 1 else 0
  let s5 := s4 + if b4 then 1 else 0
  let s6 := s5 + if b5 then 1 else 0
  let e := (if b0 then 32 * 3 ^ s0 else 0) +
           (if b1 then 16 * 3 ^ s1 else 0) +
           (if b2 then 8 * 3 ^ s2 else 0) +
           (if b3 then 4 * 3 ^ s3 else 0) +
           (if b4 then 2 * 3 ^ s4 else 0) +
           (if b5 then 1 * 3 ^ s5 else 0)
  (s6, e)

private lemma bits6_equiv : ∀ m < 64,
    (countTrue (bits6 m), wordEnergy 6 (bits6 m)) = energyPair6 m := by
  intro m hm
  have hfin : ∀ k : Fin 64, (countTrue (bits6 k.val), wordEnergy 6 (bits6 k.val)) = energyPair6 k.val := by
    decide
  exact hfin ⟨m, hm⟩

private lemma bits6_bijective :
    ∀ w : Fin 6 → Bool, bits6 (bits6ToNat w) = w ∧ bits6ToNat w < 64 := by
  decide

private lemma count_fourier6_eq (target : ℤ) :
    ((Finset.univ : Finset ((Fin 6 → Bool) × (Fin 6 → Bool))).filter
      (fun p => countTrue p.1 = countTrue p.2 ∧
        (wordEnergy 6 p.2 : ℤ) - (wordEnergy 6 p.1 : ℤ) = target)).card =
    ∑ s ∈ Finset.range 7,
      let L : List ℕ := (List.range 64).filterMap (fun m =>
        let pe := energyPair6 m; if pe.1 == s then some pe.2 else none)
      (L.map (fun (e1 : ℕ) => (L.filter (fun (e2 : ℕ) => (e2 : ℤ) - (e1 : ℤ) == target)).length)).sum := by
  -- Step 1: Biject `(Fin 6 → Bool) × (Fin 6 → Bool)` with `Fin 64 × Fin 64` via `bits6`.
  have hcard1 :
      ((Finset.univ : Finset ((Fin 6 → Bool) × (Fin 6 → Bool))).filter
        (fun p => countTrue p.1 = countTrue p.2 ∧
          (wordEnergy 6 p.2 : ℤ) - (wordEnergy 6 p.1 : ℤ) = target)).card =
      ∑ s ∈ Finset.range 7,
        ∑ m1 ∈ (Finset.range 64).filter (fun m => (energyPair6 m).1 = s),
          ((Finset.range 64).filter (fun m2 => (energyPair6 m2).1 = s ∧
            ((energyPair6 m2).2 : ℤ) - ((energyPair6 m1).2 : ℤ) = target)).card := by
    have hbij :
        ((Finset.univ : Finset ((Fin 6 → Bool) × (Fin 6 → Bool))).filter
          (fun p => countTrue p.1 = countTrue p.2 ∧
            (wordEnergy 6 p.2 : ℤ) - (wordEnergy 6 p.1 : ℤ) = target)).card =
        ((Finset.range 64 ×ˢ Finset.range 64).filter
          (fun q => (energyPair6 q.1).1 = (energyPair6 q.2).1 ∧
            ((energyPair6 q.2).2 : ℤ) - ((energyPair6 q.1).2 : ℤ) = target)).card := by
      refine Finset.card_bij (fun p _ => (bits6ToNat p.1, bits6ToNat p.2))
        (fun p hp => ?_)
        (fun a _ b _ hab => by
          have h1 : bits6ToNat a.1 = bits6ToNat b.1 := congrArg Prod.fst hab
          have h2 : bits6ToNat a.2 = bits6ToNat b.2 := congrArg Prod.snd hab
          have ha1 := (bits6_bijective a.1).1; have hb1 := (bits6_bijective b.1).1
          have ha2 := (bits6_bijective a.2).1; have hb2 := (bits6_bijective b.2).1
          exact Prod.ext (by rw [← ha1, h1, hb1]) (by rw [← ha2, h2, hb2]))
        (fun q hq => ?_)
      · rcases (Finset.mem_filter.mp hp).2 with ⟨hc, he⟩
        have hb1 := bits6_bijective p.1; have hb2 := bits6_bijective p.2
        have hp1 := bits6_equiv (bits6ToNat p.1) hb1.2
        have hp2 := bits6_equiv (bits6ToNat p.2) hb2.2
        rw [hb1.1] at hp1; rw [hb2.1] at hp2
        have hc1 : (energyPair6 (bits6ToNat p.1)).1 = countTrue p.1 := (congrArg Prod.fst hp1).symm
        have hc2 : (energyPair6 (bits6ToNat p.2)).1 = countTrue p.2 := (congrArg Prod.fst hp2).symm
        have he1 : (energyPair6 (bits6ToNat p.1)).2 = wordEnergy 6 p.1 := (congrArg Prod.snd hp1).symm
        have he2 : (energyPair6 (bits6ToNat p.2)).2 = wordEnergy 6 p.2 := (congrArg Prod.snd hp2).symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hb1.2,
          Finset.mem_range.mpr hb2.2⟩, ⟨by dsimp; omega, by dsimp; omega⟩⟩
      · rcases Finset.mem_filter.mp hq with ⟨hqmem, hqc, hqe⟩
        rcases Finset.mem_product.mp hqmem with ⟨hq1, hq2⟩
        have hlt1 := Finset.mem_range.mp hq1
        have hlt2 := Finset.mem_range.mp hq2
        have hp1 := bits6_equiv q.1 hlt1
        have hp2 := bits6_equiv q.2 hlt2
        have hc1 : countTrue (bits6 q.1) = (energyPair6 q.1).1 := congrArg Prod.fst hp1
        have hc2 : countTrue (bits6 q.2) = (energyPair6 q.2).1 := congrArg Prod.fst hp2
        have he1 : wordEnergy 6 (bits6 q.1) = (energyPair6 q.1).2 := congrArg Prod.snd hp1
        have he2 : wordEnergy 6 (bits6 q.2) = (energyPair6 q.2).2 := congrArg Prod.snd hp2
        have hinv : ∀ m < 64, bits6ToNat (bits6 m) = m := by
          intro m hm; exact (by decide : ∀ k : Fin 64, bits6ToNat (bits6 k.val) = k.val) ⟨m, hm⟩
        refine ⟨(bits6 q.1, bits6 q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨by dsimp; omega, by dsimp; omega⟩⟩, Prod.ext (hinv q.1 hlt1) (hinv q.2 hlt2)⟩
    rw [hbij]
    -- Partition by `s = (energyPair6 q.1).1 ∈ Finset.range 7`.
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.range 64 ×ˢ Finset.range 64).filter
        (fun q => (energyPair6 q.1).1 = (energyPair6 q.2).1 ∧
          ((energyPair6 q.2).2 : ℤ) - ((energyPair6 q.1).2 : ℤ) = target))
      (t := Finset.range 7)
      (f := fun q : ℕ × ℕ => (energyPair6 q.1).1)
      (fun q hq => by
        have hlt1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
        have hp1 := bits6_equiv q.1 hlt1
        have hc1 : (energyPair6 q.1).1 = countTrue (bits6 q.1) := (congrArg Prod.fst hp1).symm
        have hle := countTrue_le (bits6 q.1)
        exact Finset.mem_range.mpr (by dsimp; omega))
    rw [hfib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have hfib1 := Finset.card_eq_sum_card_fiberwise
      (s := ((Finset.range 64 ×ˢ Finset.range 64).filter
        (fun q => (energyPair6 q.1).1 = (energyPair6 q.2).1 ∧
          ((energyPair6 q.2).2 : ℤ) - ((energyPair6 q.1).2 : ℤ) = target)).filter
        (fun q => (energyPair6 q.1).1 = s))
      (t := (Finset.range 64).filter (fun m => (energyPair6 m).1 = s))
      (f := Prod.fst)
      (fun q hq => by
        rcases Finset.mem_filter.mp hq with ⟨hq1, hs1⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hq1).1).1, hs1⟩)
    rw [hfib1]
    refine Finset.sum_congr rfl (fun m1 hm1 => ?_)
    have hm1_s : (energyPair6 m1).1 = s := (Finset.mem_filter.mp hm1).2
    have hm1_r : m1 ∈ Finset.range 64 := (Finset.mem_filter.mp hm1).1
    refine Finset.card_bij (fun q _ => q.2)
      (fun q hq => by
        rcases Finset.mem_filter.mp hq with ⟨hq1, hfst⟩
        rcases Finset.mem_filter.mp hq1 with ⟨hq2, hs1⟩
        rcases Finset.mem_filter.mp hq2 with ⟨hprod, hceq, heeq⟩
        subst hfst
        exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).2, ⟨by omega, heeq⟩⟩)
      (fun a ha b hb hab => by
        have hfa := (Finset.mem_filter.mp ha).2
        have hfb := (Finset.mem_filter.mp hb).2
        exact Prod.ext (by omega) hab)
      (fun m2 hm2 => by
        rcases Finset.mem_filter.mp hm2 with ⟨hm2_r, hm2_s, hm2_e⟩
        refine ⟨(m1, m2), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm1_r, hm2_r⟩, ⟨by dsimp; omega, hm2_e⟩⟩, hm1_s⟩, rfl⟩)
  rw [hcard1]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  have hlist_len : ∀ (P : ℕ → Bool),
      ((Finset.range 64).filter (fun m => P m = true)).card = ((List.range 64).filter P).length := by
    intro P
    have hnodup : (List.range 64).Nodup := List.nodup_range
    rw [← List.toFinset_card_of_nodup (hnodup.filter P)]
    congr 1; ext m; simp
  have hmap_sum : ∀ (f : ℕ → ℕ),
      ∑ m ∈ (Finset.range 64).filter (fun m => (energyPair6 m).1 = s), f (energyPair6 m).2 =
      (((List.range 64).filterMap (fun m =>
        let pe := energyPair6 m; if pe.1 == s then some pe.2 else none)).map f).sum := by
    intro f
    have hnodup : (List.range 64).Nodup := List.nodup_range
    have hfeq : (Finset.range 64).filter (fun m => (energyPair6 m).1 = s) =
        ((List.range 64).filter (fun m => (energyPair6 m).1 == s)).toFinset := by
      ext m; simp
    rw [hfeq, List.sum_toFinset _ (hnodup.filter _)]
    have hfm : ((List.range 64).filterMap (fun m =>
        let pe := energyPair6 m; if pe.1 == s then some pe.2 else none)).map f =
        ((List.range 64).filter (fun m => (energyPair6 m).1 == s)).map (fun m => f (energyPair6 m).2) := by
      generalize List.range 64 = xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        cases h : (energyPair6 x).1 == s
        · simp only [List.filterMap_cons, List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, ih]
        · simp only [List.filterMap_cons, List.filter_cons, List.map_cons, h, ↓reduceIte, ih]
    rw [hfm]
  dsimp only
  rw [← hmap_sum]
  refine Finset.sum_congr rfl (fun m1 _ => ?_)
  have hfeq2 :
      (Finset.range 64).filter (fun m2 => (energyPair6 m2).1 = s ∧
        ((energyPair6 m2).2 : ℤ) - ((energyPair6 m1).2 : ℤ) = target) =
      (Finset.range 64).filter (fun m2 =>
        (((energyPair6 m2).1 == s) && (((energyPair6 m2).2 : ℤ) - ((energyPair6 m1).2 : ℤ) == target)) = true) := by
    ext m2; simp
  rw [hfeq2, hlist_len]
  have hcomm :
      (((List.range 64).filterMap (fun m =>
          let pe := energyPair6 m; if pe.1 == s then some pe.2 else none)).filter
        (fun (e2 : ℕ) => (e2 : ℤ) - ((energyPair6 m1).2 : ℤ) == target)).length =
      ((List.range 64).filter (fun m2 =>
        ((energyPair6 m2).1 == s) && (((energyPair6 m2).2 : ℤ) - ((energyPair6 m1).2 : ℤ) == target))).length := by
    generalize List.range 64 = xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      cases h1 : (energyPair6 x).1 == s
      · simp only [List.filterMap_cons, List.filter_cons, h1, Bool.false_eq_true, Bool.false_and, ↓reduceIte, ih]
      · cases h2 : ((energyPair6 x).2 : ℤ) - ((energyPair6 m1).2 : ℤ) == target
        · simp only [List.filterMap_cons, List.filter_cons, h1, h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ih]
        · simp only [List.filterMap_cons, List.filter_cons, List.length_cons, h1, h2, Bool.and_self, ↓reduceIte, ih]
  exact hcomm.symm

/-- **Theorem 12 (Wave 267B — Fixed-Weight Injectivity, Nonnegative Fourier Domination,
FKG Sign-Reversal Identity, & Exact `n = 6` Negative-Covariance Counterexample).**
(a) Fixed-weight injectivity of `wordEnergy L`, exact Fourier cosine expansion of `f_sol L`,
    and nonnegativity `0 ≤ fourierCoeff_sol L m` with `fourierCoeff_sol L 0 = 1`;
(b) Exact FKG sign-reversal identity
    `muCov_sol L (fun φ => 1 - 2 * ε * X₁ φ) (fun φ => 1 - 2 * ε * X₂ φ) = 4 * ε ^ 2 * muCov_sol L X₁ X₂`
    for ALL continuous `X₁, X₂ : ℝ → ℝ`, ALL `ε : ℝ`, ALL `L : ℕ`;
(c) Exact `n = 6` negative-covariance counterexample:
    `muCov_sol 6 (fun φ => Real.cos (2 * Real.pi * φ)) (fun φ => Real.cos (2 * Real.pi * 81 * φ)) = -(25 : ℝ) / 4096`
    (which is strictly `< 0`). -/
theorem theorem_sol_nonneg_fourier_domination_and_fkg_counterexample :
    (∀ (L s : ℕ) (w₁ w₂ : Fin L → Bool),
      countTrue w₁ = s → countTrue w₂ = s → wordEnergy L w₁ = wordEnergy L w₂ → w₁ = w₂) ∧
    (∀ (L : ℕ) (m : ℤ), 0 ≤ fourierCoeff_sol L m) ∧
    (∀ (L : ℕ), fourierCoeff_sol L 0 = 1) ∧
    (∀ (L : ℕ) (φ : ℝ),
      f_sol L φ = ∑ m ∈ Finset.Icc (-(3 ^ L : ℤ)) (3 ^ L : ℤ),
        fourierCoeff_sol L m * Real.cos (2 * Real.pi * (m : ℝ) * φ)) ∧
    (∀ (L : ℕ) (ε : ℝ) (X₁ X₂ : ℝ → ℝ), Continuous X₁ → Continuous X₂ →
      muCov_sol L (fun φ => 1 - 2 * ε * X₁ φ) (fun φ => 1 - 2 * ε * X₂ φ) =
        4 * ε ^ 2 * muCov_sol L X₁ X₂) ∧
    (muCov_sol 6 (fun φ => Real.cos (2 * Real.pi * φ)) (fun φ => Real.cos (2 * Real.pi * 81 * φ)) =
      -(25 : ℝ) / 4096 ∧ -(25 : ℝ) / 4096 < 0) := by
  refine ⟨?_, ?_, fourierCoeff_sol_zero, f_sol_fourier_expansion, ?_, ?_⟩
  · intro L s w₁ w₂ h1 h2 hE
    exact wordEnergy_fixed_weight_injective L w₁ w₂ (by rw [h1, h2]) hE
  · intro L m
    unfold fourierCoeff_sol; positivity
  · -- Exact FKG sign-reversal identity via linearity of `muExp_sol` and `muExp_sol L 1 = 1`.
    intro L ε X₁ X₂ hX₁ hX₂
    have hf := continuous_f_sol L
    have hi1 : IntervalIntegrable (fun φ => f_sol L φ) volume 0 1 := hf.intervalIntegrable 0 1
    have hiX1 : IntervalIntegrable (fun φ => X₁ φ * f_sol L φ) volume 0 1 := (hX₁.mul hf).intervalIntegrable 0 1
    have hiX2 : IntervalIntegrable (fun φ => X₂ φ * f_sol L φ) volume 0 1 := (hX₂.mul hf).intervalIntegrable 0 1
    have hiX12 : IntervalIntegrable (fun φ => X₁ φ * X₂ φ * f_sol L φ) volume 0 1 :=
      ((hX₁.mul hX₂).mul hf).intervalIntegrable 0 1
    have hE1 : muExp_sol L (fun φ => 1 - 2 * ε * X₁ φ) = 1 - 2 * ε * muExp_sol L X₁ := by
      unfold muExp_sol
      have hfun : (fun φ => (1 - 2 * ε * X₁ φ) * f_sol L φ) =
          fun φ => f_sol L φ - (2 * ε) * (X₁ φ * f_sol L φ) := by funext φ; ring
      rw [hfun, intervalIntegral.integral_sub hi1 (hiX1.const_mul (2 * ε)),
          intervalIntegral.integral_const_mul]
      have hone := muExp_sol_one L
      unfold muExp_sol at hone
      simp_rw [one_mul] at hone
      rw [hone]
    have hE2 : muExp_sol L (fun φ => 1 - 2 * ε * X₂ φ) = 1 - 2 * ε * muExp_sol L X₂ := by
      unfold muExp_sol
      have hfun : (fun φ => (1 - 2 * ε * X₂ φ) * f_sol L φ) =
          fun φ => f_sol L φ - (2 * ε) * (X₂ φ * f_sol L φ) := by funext φ; ring
      rw [hfun, intervalIntegral.integral_sub hi1 (hiX2.const_mul (2 * ε)),
          intervalIntegral.integral_const_mul]
      have hone := muExp_sol_one L
      unfold muExp_sol at hone
      simp_rw [one_mul] at hone
      rw [hone]
    have hE12 : muExp_sol L (fun φ => (1 - 2 * ε * X₁ φ) * (1 - 2 * ε * X₂ φ)) =
        1 - 2 * ε * muExp_sol L X₁ - 2 * ε * muExp_sol L X₂ + 4 * ε ^ 2 * muExp_sol L (fun φ => X₁ φ * X₂ φ) := by
      unfold muExp_sol
      have hfun : (fun φ => (1 - 2 * ε * X₁ φ) * (1 - 2 * ε * X₂ φ) * f_sol L φ) =
          fun φ => ((f_sol L φ - (2 * ε) * (X₁ φ * f_sol L φ)) - (2 * ε) * (X₂ φ * f_sol L φ)) +
            (4 * ε ^ 2) * (X₁ φ * X₂ φ * f_sol L φ) := by funext φ; ring
      rw [hfun,
          intervalIntegral.integral_add
            ((hi1.sub (hiX1.const_mul _)).sub (hiX2.const_mul _)) (hiX12.const_mul _),
          intervalIntegral.integral_sub (hi1.sub (hiX1.const_mul _)) (hiX2.const_mul _),
          intervalIntegral.integral_sub hi1 (hiX1.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
      have hone := muExp_sol_one L
      unfold muExp_sol at hone
      simp_rw [one_mul] at hone
      rw [hone]
    unfold muCov_sol
    rw [hE12, hE1, hE2]
    ring
  · -- Exact `n = 6` negative-covariance counterexample: `-25 / 4096 < 0`.
    have hc1 : fourierCoeff_sol 6 1 = 5 / 64 := by
      unfold fourierCoeff_sol
      rw [count_fourier6_eq 1]
      have hnat : (∑ s ∈ Finset.range 7,
          let L : List ℕ := (List.range 64).filterMap (fun m =>
            let pe := energyPair6 m; if pe.1 == s then some pe.2 else none)
          (L.map (fun (e1 : ℕ) => (L.filter (fun (e2 : ℕ) => (e2 : ℤ) - (e1 : ℤ) == 1)).length)).sum) = 5 := by
        decide
      rw [hnat]; norm_num
    have hc81 : fourierCoeff_sol 6 81 = 5 / 64 := by
      unfold fourierCoeff_sol
      rw [count_fourier6_eq 81]
      have hnat : (∑ s ∈ Finset.range 7,
          let L : List ℕ := (List.range 64).filterMap (fun m =>
            let pe := energyPair6 m; if pe.1 == s then some pe.2 else none)
          (L.map (fun (e1 : ℕ) => (L.filter (fun (e2 : ℕ) => (e2 : ℤ) - (e1 : ℤ) == 81)).length)).sum) = 5 := by
        decide
      rw [hnat]; norm_num
    have hc80 : fourierCoeff_sol 6 80 = 0 := by
      unfold fourierCoeff_sol
      rw [count_fourier6_eq 80]
      have hnat : (∑ s ∈ Finset.range 7,
          let L : List ℕ := (List.range 64).filterMap (fun m =>
            let pe := energyPair6 m; if pe.1 == s then some pe.2 else none)
          (L.map (fun (e1 : ℕ) => (L.filter (fun (e2 : ℕ) => (e2 : ℤ) - (e1 : ℤ) == 80)).length)).sum) = 0 := by
        decide
      rw [hnat]; norm_num
    have hc82 : fourierCoeff_sol 6 82 = 0 := by
      unfold fourierCoeff_sol
      rw [count_fourier6_eq 82]
      have hnat : (∑ s ∈ Finset.range 7,
          let L : List ℕ := (List.range 64).filterMap (fun m =>
            let pe := energyPair6 m; if pe.1 == s then some pe.2 else none)
          (L.map (fun (e1 : ℕ) => (L.filter (fun (e2 : ℕ) => (e2 : ℤ) - (e1 : ℤ) == 82)).length)).sum) = 0 := by
        decide
      rw [hnat]; norm_num
    have hcov_eq :
        muCov_sol 6 (fun φ => Real.cos (2 * Real.pi * φ)) (fun φ => Real.cos (2 * Real.pi * 81 * φ)) =
        -(25 : ℝ) / 4096 := by
      unfold muCov_sol
      have h1_rew : (fun φ : ℝ => Real.cos (2 * Real.pi * φ)) =
          fun φ : ℝ => Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) * φ) := by
        funext φ; simp
      have h81_rew : (fun φ : ℝ => Real.cos (2 * Real.pi * 81 * φ)) =
          fun φ : ℝ => Real.cos (2 * Real.pi * ((81 : ℕ) : ℝ) * φ) := by
        funext φ; norm_num
      rw [h1_rew, h81_rew,
          muExp_sol_cos_mul_cos 6 1 81 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
          muExp_sol_cos 6 1 (by norm_num) (by norm_num),
          muExp_sol_cos 6 81 (by norm_num) (by norm_num)]
      have hdiff_neg : ((1 : ℕ) : ℤ) - ((81 : ℕ) : ℤ) = -(80 : ℤ) := by norm_num
      have hsum82 : ((1 : ℕ) : ℤ) + ((81 : ℕ) : ℤ) = (82 : ℤ) := by norm_num
      rw [hsum82, hdiff_neg, fourierCoeff_sol_neg, hc82, hc80]
      norm_num [hc1, hc81]
    exact ⟨hcov_eq, by norm_num⟩

end Pillar3SharpSOLIdentities

end Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN

/-! ============================================================================================
## EOF AXIOM VERIFICATION (ALL 12 TOP-LEVEL PUBLIC THEOREMS)
============================================================================================ -/

#print axioms Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN.theorem_sturmian_prefix_rotation_and_monomial_gap
#print axioms Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN.theorem_sturmian_exact_max_span_and_dual_bezout
#print axioms Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN.theorem_sturmian_universal_gcd_one_and_no_nontrivial_cycle
#print axioms Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN.theorem_universal_shift_difference_and_5x_r1_counterexamples
#print axioms Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN.theorem_binomial_mode_point_bound
#print axioms Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN.theorem_finset_optional_stopping_and_triangle_bootstrap
#print axioms Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN.theorem_bernoulli_3way_split_EKL_upper
#print axioms Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN.theorem_skip_free_cycle_lemma_EKL_lower
#print axioms Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN.theorem_explicit_ballot_RN_and_geom_K_tail
#print axioms Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN.theorem_sol_half_exact_antipeak_identity
#print axioms Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN.theorem_sol_3pow_shift_and_loewner_Yplus_clipping
#print axioms Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN.theorem_sol_nonneg_fourier_domination_and_fkg_counterexample

