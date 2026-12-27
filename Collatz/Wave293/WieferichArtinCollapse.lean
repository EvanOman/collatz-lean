import Collatz.Statement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wave 293 (Module 1): Universal `qx + 1` Preimage-Tree Duality & the Wieferich–Artin Collapse Theorem

This standalone zero-axiom module (`Collatz.Wave293.WieferichArtinCollapse`) formalizes the
Comparator Bridge directly onto frozen `Collatz.iter`, the Universal `q`-adic Tree–Walk Duality
`((q / (q + 1)) L_q)^* = M_q` (specializing at `q = 3` to `((3 / 4) L)^* = M` from Wave 292D),
the exact `q`-adic ultrametric Lipschitz contraction `(q^2 + 1) / (q (q + 1))` (at `q = 3`: `5/6`),
the exact Haar-averaged active tree count `((q + 1) / q)^n` and dead-ray ratio
`q / d_q - (q / d_q - 1) (q / (q + 1))^n`, and the **Wieferich–Artin Collapse Theorem**
(`Wave 293-Neon-D` Theorem 2B):

1. `theorem_collatz_iter_preimage_tree_bridge`: Direct bridge on frozen `Collatz.iter` at `q = 3`
   showing that every vertex in `preTreeLevel 3 8 n` is a distinct natural number `≥ 3` reaching `1`
   under `Collatz.iter`, with exponential level growth `(preTreeLevel 3 8 (6 * k)).length ≥ 3 ^ k`.
2. `theorem_universal_q_adic_tree_walk_duality_and_contraction`: Exact adjoint duality
   `((q / (q + 1)) L_q)^* = M_q` for all odd `q ≥ 3` (prime or composite, independent of index `I_q`),
   exact Haar-averaged active tree count `((q + 1) / q)^n`, exact Haar dead-ray ratio
   `q / d_q - (q / d_q - 1) (q / (q + 1))^n`, and exact `q`-adic ultrametric Lipschitz contraction
   with factor `(q^2 + 1) / (q (q + 1))` (specializing to `5/6` at `q = 3`).
3. `theorem_wieferich_artin_collapse`: Exact `iff` dichotomy for every odd `q ≥ 3` between:
   - **Non-Wieferich (`Nat.Coprime c_q q`)**: every `x ∈ A_q` has `actTreeCount q x (k * (q * d_q)) ≥ (1 + d_q)^k`,
   - **Wieferich–Artin Collapse (`¬ Nat.Coprime c_q q`)**: `T_q^{pre}(1)` collapses to an exact linear
     comb `preTreeCount q 1 n = 1 + n / d_q` and `actTreeCount q 1 n = 1` for all `n : ℕ`,
   - **Prime Wieferich `iff` & Certified Instances**: for odd prime `q`,
     `¬ Nat.Coprime c_q q ↔ q^2 ∣ (2^(q - 1) - 1)`, certified unconditionally at composite `q = 21`
     (`d_21 = 6`) and Wieferich primes `q = 1093` (`d_1093 = 364`) and `q = 3511` (`d_3511 = 1755`).

**Honest scope note:** These results establish exact algebraic duality, ultrametric contraction,
exponential backward-tree growth for non-Wieferich odd `q` (including `q = 3` on frozen
`Collatz.iter`), and exact linear-comb collapse for Wieferich moduli (`q = 21, 1093, 3511`).
They do **not** prove `Collatz.Conjecture`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

namespace Collatz.Wave293.WieferichArtinCollapse

open scoped BigOperators Classical

/-! ============================================================================================
## SECTION 1 — COMPARATOR BRIDGE TO FROZEN `Collatz.iter` & ABSTRACT `qx + 1` PREIMAGE TREES
============================================================================================ -/

/-- Compressed `qx + 1` step on `ℕ`: `n / 2` if even, `(q * n + 1) / 2` if odd. -/
def compStepQ (q n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (q * n + 1) / 2

lemma compStepQ_three_iter_even {n : ℕ} (he : n % 2 = 0) :
    Collatz.iter 1 n = compStepQ 3 n := by
  simp [Collatz.iter, Collatz.step, compStepQ, he]

lemma compStepQ_three_iter_odd {n : ℕ} (ho : n % 2 = 1) :
    Collatz.iter 2 n = compStepQ 3 n := by
  have hne : n % 2 ≠ 0 := by omega
  have h3e : (3 * n + 1) % 2 = 0 := by omega
  simp [Collatz.iter, Collatz.step, compStepQ, hne, h3e]

lemma iter_add (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (Collatz.step n)

lemma compStepQ_three_reach_one {m v : ℕ} (hstep : compStepQ 3 m = v)
    (hv : ∃ k, Collatz.iter k v = 1) : ∃ k, Collatz.iter k m = 1 := by
  rcases hv with ⟨k, hk⟩
  by_cases he : m % 2 = 0
  · refine ⟨1 + k, ?_⟩
    rw [iter_add, compStepQ_three_iter_even he, hstep, hk]
  · have ho : m % 2 = 1 := by omega
    refine ⟨2 + k, ?_⟩
    rw [iter_add, compStepQ_three_iter_odd ho, hstep, hk]

/-- Depth-`n` list of natural-number preimages of `x` under `compStepQ q`. -/
def preTreeLevel (q : ℕ) : ℕ → ℕ → List ℕ
  | x, 0 => [x]
  | x, n + 1 =>
    preTreeLevel q (2 * x) n ++
      if q ∣ (2 * x - 1) ∧ 1 ≤ x then preTreeLevel q ((2 * x - 1) / q) n else []

/-- Abstract depth-`n` level count `|L_n(T_q^{pre}(x))|` on `ℤ` for the `qx + 1` preimage tree. -/
def preTreeCount (q : ℕ) (x : ℤ) : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    preTreeCount q (2 * x) n +
      if ((q : ℤ) ∣ (2 * x - 1)) then preTreeCount q ((2 * x - 1) / (q : ℤ)) n else 0

/-- Multiplicative order `d_q = ord_q(2)` in `ZMod q`. -/
noncomputable def ord2 (q : ℕ) : ℕ :=
  orderOf (2 : ZMod q)

/-- Wieferich quotient `c_q = (2^{d_q} - 1) / q`. -/
noncomputable def wieferichQuot (q : ℕ) : ℕ :=
  (2 ^ ord2 q - 1) / q

/-- Active subgroup predicate `x ∈ A_q`, i.e., `x mod q ∈ ⟨2⟩ ⊆ (ℤ/qℤ)ˣ`. -/
def inActiveSubgroup (q : ℕ) (x : ℤ) : Prop :=
  ∃ k : ℕ, (x : ZMod q) = (2 : ZMod q) ^ k

/-- Active core tree count `N_n^{act}(q; x)` on `ℤ`, keeping only odd children in `A_q`. -/
noncomputable def actTreeCount (q : ℕ) (x : ℤ) : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    actTreeCount q (2 * x) n +
      if ((q : ℤ) ∣ (2 * x - 1)) ∧ inActiveSubgroup q ((2 * x - 1) / (q : ℤ)) then
        actTreeCount q ((2 * x - 1) / (q : ℤ)) n
      else 0

private lemma compStepQ_even_child (q v : ℕ) : compStepQ q (2 * v) = v := by
  have he : (2 * v) % 2 = 0 := by omega
  simp [compStepQ, he]

private lemma compStepQ_odd_child {q v : ℕ} (hv : 1 ≤ v) (hdvd : q ∣ (2 * v - 1)) :
    compStepQ q ((2 * v - 1) / q) = v ∧ ((2 * v - 1) / q) % 2 = 1 := by
  have hmul : q * ((2 * v - 1) / q) = 2 * v - 1 := Nat.mul_div_cancel' hdvd
  have hodd : ((2 * v - 1) / q) % 2 = 1 := by
    by_contra h
    have he : ((2 * v - 1) / q) % 2 = 0 := by omega
    have hmul_even : (q * ((2 * v - 1) / q)) % 2 = 0 := by
      rw [Nat.mul_mod, he, mul_zero, Nat.zero_mod]
    omega
  refine ⟨?_, hodd⟩
  have hne : ((2 * v - 1) / q) % 2 ≠ 0 := by omega
  simp only [compStepQ, hne, ↓reduceIte, hmul]
  omega

private lemma odd_child_pos {q x : ℕ} (hx : 1 ≤ x) (hdvd : q ∣ (2 * x - 1)) :
    1 ≤ (2 * x - 1) / q := by
  have hmul := Nat.mul_div_cancel' hdvd
  by_contra h0
  have hzero : (2 * x - 1) / q = 0 := Nat.eq_zero_of_not_pos h0
  rw [hzero, mul_zero] at hmul
  omega

private lemma preTreeLevel_three_ge_three {x n m : ℕ} (hx : 3 ≤ x)
    (hm : m ∈ preTreeLevel 3 x n) : 3 ≤ m := by
  induction n generalizing x m with
  | zero =>
    simp only [preTreeLevel, List.mem_singleton] at hm
    omega
  | succ n ih =>
    simp only [preTreeLevel, List.mem_append] at hm
    rcases hm with hm1 | hm2
    · exact ih (by omega) hm1
    · split_ifs at hm2 with hcond
      · rcases hcond with ⟨hdvd, _⟩
        have hchild : 3 ≤ (2 * x - 1) / 3 := by
          have hmul : 3 * ((2 * x - 1) / 3) = 2 * x - 1 := Nat.mul_div_cancel' hdvd
          have hne3 : x ≠ 3 := by intro h3; subst h3; omega
          have hne4 : x ≠ 4 := by intro h4; subst h4; omega
          omega
        exact ih hchild hm2
      · simp at hm2

private lemma preTreeLevel_compStepQ_iter {q x n m : ℕ} (hx : 1 ≤ x)
    (hm : m ∈ preTreeLevel q x n) : (compStepQ q)^[n] m = x := by
  induction n generalizing x m with
  | zero =>
    simp only [preTreeLevel, List.mem_singleton] at hm
    simp [hm]
  | succ n ih =>
    simp only [preTreeLevel, List.mem_append] at hm
    rw [Function.iterate_succ_apply']
    rcases hm with hm1 | hm2
    · rw [ih (by omega) hm1, compStepQ_even_child]
    · split_ifs at hm2 with hcond
      · rcases hcond with ⟨hdvd, _⟩
        rw [ih (odd_child_pos hx hdvd) hm2, (compStepQ_odd_child hx hdvd).1]
      · simp at hm2

private lemma preTreeLevel_nodup {q x n : ℕ} (hx : 1 ≤ x) :
    (preTreeLevel q x n).Nodup := by
  induction n generalizing x with
  | zero => simp [preTreeLevel]
  | succ n ih =>
    simp only [preTreeLevel]
    split_ifs with hcond
    · rcases hcond with ⟨hdvd, _⟩
      have hpos := odd_child_pos hx hdvd
      rw [List.nodup_append]
      refine ⟨ih (by omega), ih hpos, ?_⟩
      intro a ha b hb hab
      subst hab
      have h1 := preTreeLevel_compStepQ_iter (by omega) ha
      have h2 := preTreeLevel_compStepQ_iter hpos hb
      rw [h1] at h2
      have hodd := (compStepQ_odd_child hx hdvd).2
      omega
    · rw [List.append_nil]
      exact ih (by omega)

private lemma preTreeLevel_length_eq_preTreeCount {q x n : ℕ} (hx : 1 ≤ x) :
    (preTreeLevel q x n).length = preTreeCount q (x : ℤ) n := by
  induction n generalizing x with
  | zero => simp [preTreeLevel, preTreeCount]
  | succ n ih =>
    simp only [preTreeLevel, preTreeCount, List.length_append]
    have hfirst : (preTreeLevel q (2 * x) n).length = preTreeCount q (2 * (x : ℤ)) n := by
      have h2 : (2 * (x : ℤ)) = ((2 * x : ℕ) : ℤ) := by push_cast; ring
      rw [h2]
      exact ih (by omega)
    rw [hfirst]
    congr 1
    have hdvd_iff : (q ∣ (2 * x - 1) ∧ 1 ≤ x) ↔ ((q : ℤ) ∣ (2 * (x : ℤ) - 1)) := by
      have hcast : ((2 * x - 1 : ℕ) : ℤ) = 2 * (x : ℤ) - 1 := by omega
      rw [← hcast, Int.ofNat_dvd]
      exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
    by_cases h1 : q ∣ (2 * x - 1) ∧ 1 ≤ x
    · have h2c : (q : ℤ) ∣ (2 * (x : ℤ) - 1) := hdvd_iff.mp h1
      simp only [h1, h2c, ↓reduceIte]
      have hpos := odd_child_pos hx h1.1
      have hdiv_cast : (((2 * x - 1) / q : ℕ) : ℤ) = (2 * (x : ℤ) - 1) / (q : ℤ) := by
        have hcast : ((2 * x - 1 : ℕ) : ℤ) = 2 * (x : ℤ) - 1 := by omega
        rw [← hcast]
        exact Int.natCast_ediv (2 * x - 1) q
      rw [← hdiv_cast]
      exact ih hpos
    · have h2c : ¬ ((q : ℤ) ∣ (2 * (x : ℤ) - 1)) := fun h => h1 (hdvd_iff.mpr h)
      simp only [h1, h2c, ↓reduceIte, List.length_nil]

private lemma compStepQ_three_iter_reach_one {m x n : ℕ}
    (hcomp : (compStepQ 3)^[n] m = x) (hx : ∃ k, Collatz.iter k x = 1) :
    ∃ k, Collatz.iter k m = 1 := by
  induction n generalizing m with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at hcomp
    rwa [hcomp]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hcomp
    exact compStepQ_three_reach_one rfl (ih hcomp)

private lemma eight_reaches_one : ∃ k, Collatz.iter k 8 = 1 :=
  ⟨3, by decide⟩

/-! ============================================================================================
## SECTION 2 — BASIC ARITHMETIC OF `ord2 q`, `A_q`, AND DEAD-COSET DICHOTOMY
============================================================================================ -/

private lemma coprime_two_of_odd {q : ℕ} (hqodd : q % 2 = 1) : Nat.Coprime 2 q := by
  rw [Nat.coprime_two_left]
  exact Nat.odd_iff.mpr hqodd

private lemma isUnit_two_zmod {q : ℕ} (hqodd : q % 2 = 1) : IsUnit (2 : ZMod q) :=
  (ZMod.isUnit_iff_coprime 2 q).mpr (coprime_two_of_odd hqodd)

private lemma ord2_pos {q : ℕ} (hq : 3 ≤ q) (hqodd : q % 2 = 1) : 0 < ord2 q := by
  have : NeZero q := ⟨by omega⟩
  rcases isUnit_two_zmod hqodd with ⟨u, hu⟩
  have hfin : IsOfFinOrder u := isOfFinOrder_of_finite u
  rw [isOfFinOrder_iff_pow_eq_one] at hfin
  rcases hfin with ⟨k, hkpos, hk⟩
  have hpow : (2 : ZMod q) ^ k = 1 := by
    rw [← hu, ← Units.val_pow_eq_pow_val, hk, Units.val_one]
  rw [ord2, orderOf_pos_iff, isOfFinOrder_iff_pow_eq_one]
  exact ⟨k, hkpos, hpow⟩

private lemma ord2_ge_two {q : ℕ} (hq : 3 ≤ q) (hqodd : q % 2 = 1) : 2 ≤ ord2 q := by
  have hpos := ord2_pos hq hqodd
  have hne1 : ord2 q ≠ 1 := by
    intro h1
    have hpow : (2 : ZMod q) ^ 1 = 1 := by
      have hord := pow_orderOf_eq_one (2 : ZMod q)
      change (2 : ZMod q) ^ ord2 q = 1 at hord
      rwa [h1] at hord
    rw [pow_one] at hpow
    have hsub : (1 : ZMod q) = 0 := by
      have h0 : (2 : ZMod q) - 1 = 0 := sub_eq_zero.mpr hpow
      simpa [show (2 : ZMod q) - 1 = 1 by norm_num] using h0
    have hdvd : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp (by simpa using hsub)
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hdvd
    omega
  omega

private lemma pow_ord2_zmod {q : ℕ} : (2 : ZMod q) ^ ord2 q = 1 :=
  pow_orderOf_eq_one (2 : ZMod q)

private lemma q_dvd_two_pow_ord2_sub_one {q : ℕ} : q ∣ (2 ^ ord2 q - 1) := by
  have hge1 : 1 ≤ 2 ^ ord2 q := Nat.one_le_pow _ _ (by decide)
  have hcast : ((2 ^ ord2 q - 1 : ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pow_ord2_zmod, sub_self]
  exact (ZMod.natCast_eq_zero_iff _ _).mp hcast

private lemma two_pow_ord2_eq {q : ℕ} : 2 ^ ord2 q = 1 + q * wieferichQuot q := by
  have hge1 : 1 ≤ 2 ^ ord2 q := Nat.one_le_pow _ _ (by decide)
  have hmul : q * wieferichQuot q = 2 ^ ord2 q - 1 :=
    Nat.mul_div_cancel' q_dvd_two_pow_ord2_sub_one
  omega

private lemma pow_two_inj_lt_ord2 {q a b : ℕ} (hqodd : q % 2 = 1)
    (ha : a < ord2 q) (hb : b < ord2 q)
    (heq : (2 : ZMod q) ^ a = (2 : ZMod q) ^ b) : a = b := by
  have hu := isUnit_two_zmod hqodd
  wlog hle : a ≤ b generalizing a b
  · exact (this hb ha heq.symm (Nat.le_of_not_le hle)).symm
  have hdiff : (2 : ZMod q) ^ (b - a) = 1 := by
    have hmul : (2 : ZMod q) ^ a * (2 : ZMod q) ^ (b - a) = (2 : ZMod q) ^ a * 1 := by
      rw [← pow_add, Nat.add_sub_of_le hle, mul_one, heq]
    exact (hu.pow a).mul_left_cancel hmul
  have hdvd := orderOf_dvd_of_pow_eq_one hdiff
  have hlt : b - a < ord2 q := by omega
  have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  omega

private lemma ord2_le_q {q : ℕ} (hq : 3 ≤ q) (hqodd : q % 2 = 1) : ord2 q < q := by
  have : NeZero q := ⟨by omega⟩
  have hinj : Function.Injective (fun k : Fin (ord2 q) => (2 : ZMod q) ^ (k : ℕ)) := by
    intro a b hab
    ext
    exact pow_two_inj_lt_ord2 hqodd a.isLt b.isLt hab
  have hzero_not : ∀ k : Fin (ord2 q), (2 : ZMod q) ^ (k : ℕ) ≠ 0 := by
    intro k hk
    have hu : IsUnit ((2 : ZMod q) ^ (k : ℕ)) := (isUnit_two_zmod hqodd).pow _
    rw [hk] at hu
    rcases hu with ⟨u, hu'⟩
    have h01 : (1 : ZMod q) = 0 := by
      have h := congrArg (fun x : ZMod q => x * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) hu'
      simp only [Units.mul_inv, zero_mul] at h
      exact h
    have hdvd : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp (by simpa using h01)
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hdvd
    omega
  have hsub : (Finset.univ.image (fun k : Fin (ord2 q) => (2 : ZMod q) ^ (k : ℕ))) ⊆
      Finset.univ.erase (0 : ZMod q) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨hzero_not k, Finset.mem_univ _⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hcard
  omega

private lemma inActiveSubgroup_iff_lt_ord2 {q : ℕ} (hq : 3 ≤ q) (hqodd : q % 2 = 1) (x : ℤ) :
    inActiveSubgroup q x ↔ ∃ k < ord2 q, (x : ZMod q) = (2 : ZMod q) ^ k := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k % ord2 q, Nat.mod_lt _ (ord2_pos hq hqodd), ?_⟩
    rw [hk, ← pow_mod_orderOf]
    rfl
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩

private lemma inActiveSubgroup_two_mul_iff {q : ℕ} (hq : 3 ≤ q) (hqodd : q % 2 = 1) (x : ℤ) :
    inActiveSubgroup q (2 * x) ↔ inActiveSubgroup q x := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k + (ord2 q - 1), ?_⟩
    have hord : 1 ≤ ord2 q := ord2_pos hq hqodd
    have hmul : (2 : ZMod q) * (2 : ZMod q) ^ (ord2 q - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hord, pow_ord2_zmod]
    have h1 : (2 : ZMod q) * (x : ZMod q) = (2 : ZMod q) ^ k := by simpa using hk
    calc
      (x : ZMod q) = 1 * (x : ZMod q) := (one_mul _).symm
      _ = ((2 : ZMod q) ^ (ord2 q - 1) * (2 : ZMod q)) * (x : ZMod q) := by
        rw [mul_comm _ (2 : ZMod q), hmul]
      _ = (2 : ZMod q) ^ (ord2 q - 1) * ((2 : ZMod q) * (x : ZMod q)) := mul_assoc _ _ _
      _ = (2 : ZMod q) ^ (ord2 q - 1) * (2 : ZMod q) ^ k := by rw [h1]
      _ = (2 : ZMod q) ^ (k + (ord2 q - 1)) := by rw [← pow_add, add_comm]
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    push_cast
    rw [hk, pow_succ']

private lemma inActiveSubgroup_of_two_mul_sub_one_dvd {q : ℕ} (hq : 3 ≤ q) (hqodd : q % 2 = 1)
    {x : ℤ} (hdvd : (q : ℤ) ∣ (2 * x - 1)) : inActiveSubgroup q x := by
  have hz : ((2 * x - 1 : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  have h2x : (2 : ZMod q) * (x : ZMod q) = 1 := by
    push_cast at hz
    exact sub_eq_zero.mp hz
  have h2x_act : inActiveSubgroup q (2 * x) := ⟨0, by push_cast; simp [h2x]⟩
  exact (inActiveSubgroup_two_mul_iff hq hqodd x).mp h2x_act

private lemma actTreeCount_le_preTreeCount (q : ℕ) (x : ℤ) (n : ℕ) :
    actTreeCount q x n ≤ preTreeCount q x n := by
  induction n generalizing x with
  | zero => simp [actTreeCount, preTreeCount]
  | succ n ih =>
    simp only [actTreeCount, preTreeCount]
    have h1 := ih (2 * x)
    split_ifs with h1c h2c
    · exact Nat.add_le_add h1 (ih _)
    · exact absurd h1c.1 h2c
    · omega
    · omega

/-- **Dead-Coset Dichotomy (`Wave 293-Neon-D` Theorem 2A(1)):**
Every `x ∉ A_q` generates an infinite unary ray (`preTreeCount q x n = 1` for all `n`). -/
theorem theorem_dead_coset_dichotomy {q : ℕ} (hq : 3 ≤ q) (hqodd : q % 2 = 1)
    {x : ℤ} (hx : ¬ inActiveSubgroup q x) (n : ℕ) :
    preTreeCount q x n = 1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hnot : ¬ ((q : ℤ) ∣ (2 * x - 1)) := fun hdvd =>
      hx (inActiveSubgroup_of_two_mul_sub_one_dvd hq hqodd hdvd)
    have h2x : ¬ inActiveSubgroup q (2 * x) := fun h =>
      hx ((inActiveSubgroup_two_mul_iff hq hqodd x).mp h)
    simp [preTreeCount, hnot, ih h2x]

/-! ============================================================================================
## SECTION 3 — UNIVERSAL `q`-ADIC TREE–WALK DUALITY `((q/(q+1)) L_q)^* = M_q` & CONTRACTION
============================================================================================ -/

private lemma coprime_two_pow {q k : ℕ} (hqodd : q % 2 = 1) : Nat.Coprime 2 (q ^ k) :=
  (coprime_two_of_odd hqodd).pow_right k

private lemma two_mul_inv_zmod_pow {q k : ℕ} (hq : 3 ≤ q) (hqodd : q % 2 = 1) :
    (2 : ZMod (q ^ k)) * (2 : ZMod (q ^ k))⁻¹ = 1 := by
  have : NeZero (q ^ k) := ⟨by positivity⟩
  rw [ZMod.mul_inv_eq_gcd]
  have hgcd : Nat.gcd 2 (q ^ k) = 1 := coprime_two_pow hqodd
  cases k with
  | zero =>
    have h1 : q ^ 0 = 1 := pow_zero q
    rw [h1]
    exact Subsingleton.elim _ _
  | succ k' =>
    have hge : q ≤ q ^ (k' + 1) := le_self_pow₀ (by omega) (Nat.succ_ne_zero k')
    have hlt : 2 < q ^ (k' + 1) := by omega
    have hv : (2 : ZMod (q ^ (k' + 1))).val = 2 := ZMod.val_natCast_of_lt hlt
    rw [hv, hgcd, Nat.cast_one]

private lemma inv_mul_two_zmod_pow {q k : ℕ} (hq : 3 ≤ q) (hqodd : q % 2 = 1) :
    (2 : ZMod (q ^ k))⁻¹ * (2 : ZMod (q ^ k)) = 1 := by
  rw [mul_comm]
  exact two_mul_inv_zmod_pow hq hqodd

/-- Natural projection `ZMod (q ^ (b + 1)) →+* ZMod q`. -/
def projQ (q b : ℕ) : ZMod (q ^ (b + 1)) →+* ZMod q :=
  ZMod.castHom (dvd_pow_self q (Nat.succ_ne_zero b)) (ZMod q)

/-- One-step projection `ZMod (q ^ (b + 2)) →+* ZMod (q ^ (b + 1))`. -/
def projStep (q b : ℕ) : ZMod (q ^ (b + 2)) →+* ZMod (q ^ (b + 1)) :=
  ZMod.castHom (pow_dvd_pow q (Nat.le_succ (b + 1))) (ZMod (q ^ (b + 1)))

private lemma projQ_comp_projStep (q b : ℕ) (x : ZMod (q ^ (b + 2))) :
    projQ q b (projStep q b x) = projQ q (b + 1) x := by
  have hcomp : (projQ q b).comp (projStep q b) = projQ q (b + 1) := by
    simp only [projQ, projStep]
    exact ZMod.castHom_comp (dvd_pow_self q (Nat.succ_ne_zero b))
      (pow_dvd_pow q (Nat.le_succ (b + 1)))
  exact RingHom.congr_fun hcomp x

/-- Finite-level active set `A_q mod q^{b + 1}` inside `ZMod (q ^ (b + 1))`. -/
noncomputable def activeMod (q b : ℕ) [NeZero q] : Finset (ZMod (q ^ (b + 1))) :=
  Finset.univ.filter fun x => ∃ k < ord2 q, projQ q b x = (2 : ZMod q) ^ k

private lemma mem_activeMod_iff_inActive {q b : ℕ} [NeZero q] (hq : 3 ≤ q) (hqodd : q % 2 = 1)
    (x : ZMod (q ^ (b + 1))) :
    x ∈ activeMod q b ↔ inActiveSubgroup q (x.val : ℤ) := by
  rw [activeMod, Finset.mem_filter, inActiveSubgroup_iff_lt_ord2 hq hqodd]
  have hcast : projQ q b x = ((x.val : ℤ) : ZMod q) := by
    have hx : ((x.val : ℕ) : ZMod (q ^ (b + 1))) = x := ZMod.natCast_zmod_val x
    conv_lhs => rw [← hx]
    simp [projQ]
  simp [hcast]

private lemma activeMod_card {q b : ℕ} [NeZero q] (hq : 3 ≤ q) (hqodd : q % 2 = 1) :
    (activeMod q b).card = ord2 q * q ^ b := by
  symm
  have hcard_prod : ord2 q * q ^ b = (Finset.univ : Finset (Fin (ord2 q) × Fin (q ^ b))).card := by
    simp
  rw [hcard_prod]
  refine Finset.card_bij
    (fun (p : Fin (ord2 q) × Fin (q ^ b)) _ =>
      ((((2 : ZMod q) ^ (p.1 : ℕ)).val + q * (p.2 : ℕ) : ℕ) : ZMod (q ^ (b + 1))))
    ?_ ?_ ?_
  · intro p _
    rw [activeMod, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, p.1, p.1.isLt, ?_⟩
    rw [projQ, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero, ZMod.natCast_zmod_val]
  · intro p₁ _ p₂ _ h
    have hv1 := ZMod.val_lt ((2 : ZMod q) ^ (p₁.1 : ℕ))
    have hv2 := ZMod.val_lt ((2 : ZMod q) ^ (p₂.1 : ℕ))
    have hlt1 : ((2 : ZMod q) ^ (p₁.1 : ℕ)).val + q * (p₁.2 : ℕ) < q ^ (b + 1) := by
      have hp := p₁.2.isLt
      rw [pow_succ']
      nlinarith
    have hlt2 : ((2 : ZMod q) ^ (p₂.1 : ℕ)).val + q * (p₂.2 : ℕ) < q ^ (b + 1) := by
      have hp := p₂.2.isLt
      rw [pow_succ']
      nlinarith
    have hval : ((2 : ZMod q) ^ (p₁.1 : ℕ)).val + q * (p₁.2 : ℕ) =
        ((2 : ZMod q) ^ (p₂.1 : ℕ)).val + q * (p₂.2 : ℕ) := by
      have := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at this
      exact this
    have hmod : ((2 : ZMod q) ^ (p₁.1 : ℕ)).val = ((2 : ZMod q) ^ (p₂.1 : ℕ)).val := by
      have := congrArg (· % q) hval
      simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv1, Nat.mod_eq_of_lt hv2] at this
      exact this
    have h1 : p₁.1 = p₂.1 := by
      ext
      exact pow_two_inj_lt_ord2 hqodd p₁.1.isLt p₂.1.isLt (ZMod.val_injective q hmod)
    have h2 : p₁.2 = p₂.2 := by
      ext
      rw [hmod] at hval
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (Nat.add_left_cancel hval)
    exact Prod.ext h1 h2
  · intro x hx
    rw [activeMod, Finset.mem_filter] at hx
    rcases hx.2 with ⟨k, hk, hproj⟩
    have hxlt : x.val < q ^ (b + 1) := ZMod.val_lt x
    have hdivlt : x.val / q < q ^ b := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < q), mul_comm, ← pow_succ']
      exact hxlt
    refine ⟨(⟨k, hk⟩, ⟨x.val / q, hdivlt⟩), Finset.mem_univ _, ?_⟩
    have hrem : ((2 : ZMod q) ^ k).val = x.val % q := by
      have hcast : ((x.val : ℕ) : ZMod q) = (2 : ZMod q) ^ k := by
        have hx' : ((x.val : ℕ) : ZMod (q ^ (b + 1))) = x := ZMod.natCast_zmod_val x
        calc
          ((x.val : ℕ) : ZMod q) = projQ q b ((x.val : ℕ) : ZMod (q ^ (b + 1))) := by
            rw [projQ, map_natCast]
          _ = projQ q b x := by rw [hx']
          _ = (2 : ZMod q) ^ k := hproj
      rw [← hcast, ZMod.val_natCast]
    have hrecon : x.val % q + q * (x.val / q) = x.val := by
      rw [add_comm]
      exact Nat.div_add_mod x.val q
    rw [hrem, hrecon, ZMod.natCast_zmod_val]

/-- Normalized Haar average on `A_q mod q^{b + 1}`. -/
noncomputable def haarAvg (q b : ℕ) [NeZero q] (f : ZMod (q ^ (b + 1)) → ℝ) : ℝ :=
  ((activeMod q b).sum f) / (((ord2 q * q ^ b : ℕ) : ℝ))

/-- Forward odd map `y ↦ (q * y + 1) / 2` from `ZMod (q ^ (b + 1))` into `ZMod (q ^ (b + 2))`. -/
noncomputable def oddFwdZMod (q b : ℕ) (y : ZMod (q ^ (b + 1))) : ZMod (q ^ (b + 2)) :=
  ((q : ZMod (q ^ (b + 2))) * (y.val : ZMod (q ^ (b + 2))) + 1) * (2 : ZMod (q ^ (b + 2)))⁻¹

/-- Backward odd child `x ↦ (2 * x - 1) / q` from `ZMod (q ^ (b + 2))` to `ZMod (q ^ (b + 1))`. -/
def oddChildZMod (q b : ℕ) (x : ZMod (q ^ (b + 2))) : ZMod (q ^ (b + 1)) :=
  (((2 * (x.val : ℤ) - 1) / (q : ℤ)) : ZMod (q ^ (b + 1)))

private lemma oddChildZMod_oddFwdZMod {q b : ℕ} [NeZero q] (hq : 3 ≤ q) (hqodd : q % 2 = 1)
    (y : ZMod (q ^ (b + 1))) :
    oddChildZMod q b (oddFwdZMod q b y) = y := by
  set x := oddFwdZMod q b y
  have h2x : (2 : ZMod (q ^ (b + 2))) * x =
      (q : ZMod (q ^ (b + 2))) * (y.val : ZMod (q ^ (b + 2))) + 1 := by
    simp only [x, oddFwdZMod]
    calc
      (2 : ZMod (q ^ (b + 2))) * (((q : ZMod (q ^ (b + 2))) * (y.val : ZMod (q ^ (b + 2))) + 1) *
          (2 : ZMod (q ^ (b + 2)))⁻¹)
          = ((q : ZMod (q ^ (b + 2))) * (y.val : ZMod (q ^ (b + 2))) + 1) *
              ((2 : ZMod (q ^ (b + 2))) * (2 : ZMod (q ^ (b + 2)))⁻¹) := by ring
      _ = (q : ZMod (q ^ (b + 2))) * (y.val : ZMod (q ^ (b + 2))) + 1 := by
        rw [two_mul_inv_zmod_pow hq hqodd, mul_one]
  have hsub0 : (((2 * (x.val : ℤ) - 1 - (q : ℤ) * (y.val : ℤ)) : ℤ) : ZMod (q ^ (b + 2))) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, h2x]
    ring
  have hdvd_full : ((q ^ (b + 2) : ℕ) : ℤ) ∣ (2 * (x.val : ℤ) - 1 - (q : ℤ) * (y.val : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub0
  rcases hdvd_full with ⟨t, ht⟩
  have hpow : ((q ^ (b + 2) : ℕ) : ℤ) = (q : ℤ) * ((q ^ (b + 1) : ℕ) : ℤ) := by
    push_cast
    rw [pow_succ']
  have h2x_eq : 2 * (x.val : ℤ) - 1 = (q : ℤ) * ((y.val : ℤ) + ((q ^ (b + 1) : ℕ) : ℤ) * t) := by
    rw [hpow] at ht
    linarith
  have hdiv : (2 * (x.val : ℤ) - 1) / (q : ℤ) = (y.val : ℤ) + ((q ^ (b + 1) : ℕ) : ℤ) * t := by
    rw [h2x_eq, Int.mul_ediv_cancel_left _ (by omega : (q : ℤ) ≠ 0)]
  simp only [oddChildZMod, hdiv, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

private lemma oddFwdZMod_mem_activeMod {q b : ℕ} [NeZero q] (hq : 3 ≤ q) (hqodd : q % 2 = 1)
    (y : ZMod (q ^ (b + 1))) :
    oddFwdZMod q b y ∈ activeMod q (b + 1) ∧ projQ q (b + 1) (2 * oddFwdZMod q b y) = 1 := by
  have h2x : (2 : ZMod (q ^ (b + 2))) * oddFwdZMod q b y =
      (q : ZMod (q ^ (b + 2))) * (y.val : ZMod (q ^ (b + 2))) + 1 := by
    simp only [oddFwdZMod]
    calc
      (2 : ZMod (q ^ (b + 2))) * (((q : ZMod (q ^ (b + 2))) * (y.val : ZMod (q ^ (b + 2))) + 1) *
          (2 : ZMod (q ^ (b + 2)))⁻¹)
          = ((q : ZMod (q ^ (b + 2))) * (y.val : ZMod (q ^ (b + 2))) + 1) *
              ((2 : ZMod (q ^ (b + 2))) * (2 : ZMod (q ^ (b + 2)))⁻¹) := by ring
      _ = (q : ZMod (q ^ (b + 2))) * (y.val : ZMod (q ^ (b + 2))) + 1 := by
        rw [two_mul_inv_zmod_pow hq hqodd, mul_one]
  have hproj2 : projQ q (b + 1) (2 * oddFwdZMod q b y) = 1 := by
    rw [h2x]
    simp [projQ]
  refine ⟨?_, hproj2⟩
  rw [activeMod, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ord2 q - 1, Nat.sub_lt (ord2_pos hq hqodd) (by decide), ?_⟩
  have hord : 1 ≤ ord2 q := ord2_pos hq hqodd
  have h2inv : (2 : ZMod q) * (2 : ZMod q) ^ (ord2 q - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hord, pow_ord2_zmod]
  have hmul : (2 : ZMod q) * projQ q (b + 1) (oddFwdZMod q b y) =
      (2 : ZMod q) * (2 : ZMod q) ^ (ord2 q - 1) := by
    rw [h2inv, ← map_ofNat (projQ q (b + 1)) 2, ← map_mul, hproj2]
  exact (isUnit_two_zmod hqodd).mul_left_cancel hmul

private lemma projQ_two_eq_one_iff_dvd {q b : ℕ} [NeZero q] (x : ZMod (q ^ (b + 2))) :
    projQ q (b + 1) (2 * x) = 1 ↔ ((q : ℤ) ∣ (2 * (x.val : ℤ) - 1)) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcast : ((2 * (x.val : ℤ) - 1 : ℤ) : ZMod q) = projQ q (b + 1) (2 * x) - 1 := by
    have hx' : ((x.val : ℕ) : ZMod (q ^ (b + 2))) = x := ZMod.natCast_zmod_val x
    have hpx : projQ q (b + 1) x = ((x.val : ℕ) : ZMod q) := by
      conv_lhs => rw [← hx']
      simp [projQ]
    rw [map_mul, map_ofNat, hpx]
    push_cast
    rfl
  rw [hcast, sub_eq_zero]

private lemma oddFwdZMod_oddChildZMod {q b : ℕ} [NeZero q] (hq : 3 ≤ q) (hqodd : q % 2 = 1)
    {x : ZMod (q ^ (b + 2))} (hproj : projQ q (b + 1) (2 * x) = 1) :
    oddFwdZMod q b (oddChildZMod q b x) = x := by
  have hdvd : (q : ℤ) ∣ (2 * (x.val : ℤ) - 1) := (projQ_two_eq_one_iff_dvd x).mp hproj
  set y := oddChildZMod q b x
  have hy_congr : ((q ^ (b + 1) : ℕ) : ℤ) ∣ ((y.val : ℤ) - (2 * (x.val : ℤ) - 1) / (q : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [y, oddChildZMod]
  rcases hy_congr with ⟨t, ht⟩
  have hmul_eq : (q : ℤ) * (y.val : ℤ) + 1 - 2 * (x.val : ℤ) =
      ((q ^ (b + 2) : ℕ) : ℤ) * t := by
    have hcancel : (q : ℤ) * ((2 * (x.val : ℤ) - 1) / (q : ℤ)) = 2 * (x.val : ℤ) - 1 :=
      Int.mul_ediv_cancel' hdvd
    have hpow : ((q ^ (b + 2) : ℕ) : ℤ) = (q : ℤ) * ((q ^ (b + 1) : ℕ) : ℤ) := by
      push_cast; rw [pow_succ']
    rw [hpow]
    nlinarith
  have hz : ((((q : ℤ) * (y.val : ℤ) + 1 - 2 * (x.val : ℤ)) : ℤ) : ZMod (q ^ (b + 2))) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨t, hmul_eq⟩
  have heq : (q : ZMod (q ^ (b + 2))) * (y.val : ZMod (q ^ (b + 2))) + 1 =
      (2 : ZMod (q ^ (b + 2))) * x := by
    have hz' : (q : ZMod (q ^ (b + 2))) * (y.val : ZMod (q ^ (b + 2))) + 1 -
        (2 : ZMod (q ^ (b + 2))) * x = 0 := by
      push_cast at hz
      rwa [ZMod.natCast_zmod_val] at hz
    exact sub_eq_zero.mp hz'
  simp only [oddFwdZMod, heq]
  calc
    (2 : ZMod (q ^ (b + 2))) * x * (2 : ZMod (q ^ (b + 2)))⁻¹
        = x * ((2 : ZMod (q ^ (b + 2))) * (2 : ZMod (q ^ (b + 2)))⁻¹) := by ring
    _ = x := by rw [two_mul_inv_zmod_pow hq hqodd, mul_one]

/-- Backward active transfer operator `L_q` mapping functions on `ZMod (q^(b+1))` to `ZMod (q^(b+2))`. -/
noncomputable def Lq (q b : ℕ) [NeZero q] (h : ZMod (q ^ (b + 1)) → ℝ)
    (x : ZMod (q ^ (b + 2))) : ℝ :=
  h (2 * projStep q b x) +
    if projQ q (b + 1) (2 * x) = 1 ∧ oddChildZMod q b x ∈ activeMod q b then
      h (oddChildZMod q b x)
    else 0

/-- Forward `(q/(q+1), 1/(q+1))`-biased Markov operator `M_q` mapping `ZMod (q^(b+2)) → ℝ`
    to `ZMod (q^(b+1)) → ℝ`. -/
noncomputable def Mq (q b : ℕ) [NeZero q] (g : ZMod (q ^ (b + 2)) → ℝ)
    (y : ZMod (q ^ (b + 1))) : ℝ :=
  ((q : ℝ) / ((q : ℝ) + 1)) *
      (((Finset.univ.filter (fun u : ZMod (q ^ (b + 2)) => projStep q b u = y)).sum
        (fun u => g (u * (2 : ZMod (q ^ (b + 2)))⁻¹))) / (q : ℝ)) +
    (1 / ((q : ℝ) + 1)) * g (oddFwdZMod q b y)

/-- Cylinder specialization of `M_q` on functions `g₀ : ZMod (q^(b+1)) → ℝ`:
    `(q / (q + 1)) * g₀(y / 2) + (1 / (q + 1)) * g₀((q * y + 1) / 2)`. -/
noncomputable def MqCyl (q b : ℕ) (g₀ : ZMod (q ^ (b + 1)) → ℝ) (y : ZMod (q ^ (b + 1))) : ℝ :=
  ((q : ℝ) / ((q : ℝ) + 1)) * g₀ (y * (2 : ZMod (q ^ (b + 1)))⁻¹) +
    (1 / ((q : ℝ) + 1)) * g₀ (projStep q b (oddFwdZMod q b y))

private lemma fiber_card_projStep {q b : ℕ} [NeZero q] (hq : 3 ≤ q) (y : ZMod (q ^ (b + 1))) :
    (Finset.univ.filter (fun u : ZMod (q ^ (b + 2)) => projStep q b u = y)).card = q := by
  trans (Finset.univ : Finset (Fin q)).card
  · symm
    refine Finset.card_bij
      (fun (j : Fin q) _ => ((y.val + (j : ℕ) * q ^ (b + 1) : ℕ) : ZMod (q ^ (b + 2))))
      ?_ ?_ ?_
    · intro j _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [projStep, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero,
        add_zero, ZMod.natCast_zmod_val]
    · intro j₁ _ j₂ _ h
      have hylt := ZMod.val_lt y
      have hpow : q ^ (b + 2) = q * q ^ (b + 1) := pow_succ' q (b + 1)
      have hlt1 : y.val + (j₁ : ℕ) * q ^ (b + 1) < q ^ (b + 2) := by
        have hj := j₁.isLt; nlinarith
      have hlt2 : y.val + (j₂ : ℕ) * q ^ (b + 1) < q ^ (b + 2) := by
        have hj := j₂.isLt; nlinarith
      have hval : y.val + (j₁ : ℕ) * q ^ (b + 1) = y.val + (j₂ : ℕ) * q ^ (b + 1) := by
        have := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at this
      ext
      exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < q ^ (b + 1)) (Nat.add_left_cancel hval)
    · intro u hu
      rw [Finset.mem_filter] at hu
      have hult := ZMod.val_lt u
      have hdivlt : u.val / q ^ (b + 1) < q := by
        rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < q ^ (b + 1)), ← pow_succ']
        exact hult
      refine ⟨⟨u.val / q ^ (b + 1), hdivlt⟩, Finset.mem_univ _, ?_⟩
      have hrem : y.val = u.val % q ^ (b + 1) := by
        have hu' : ((u.val : ℕ) : ZMod (q ^ (b + 2))) = u := ZMod.natCast_zmod_val u
        have hcast : ((u.val : ℕ) : ZMod (q ^ (b + 1))) = y := by
          calc
            ((u.val : ℕ) : ZMod (q ^ (b + 1))) = projStep q b ((u.val : ℕ) : ZMod (q ^ (b + 2))) := by
              rw [projStep, map_natCast]
            _ = projStep q b u := by rw [hu']
            _ = y := hu.2
        rw [← hcast, ZMod.val_natCast]
      have hrecon : u.val % q ^ (b + 1) + (u.val / q ^ (b + 1)) * q ^ (b + 1) = u.val := by
        rw [add_comm, mul_comm]
        exact Nat.div_add_mod u.val (q ^ (b + 1))
      rw [hrem, hrecon, ZMod.natCast_zmod_val]
  · simp

private lemma projStep_two_inv {q b : ℕ} (hq : 3 ≤ q) (hqodd : q % 2 = 1) :
    projStep q b (2 : ZMod (q ^ (b + 2)))⁻¹ = (2 : ZMod (q ^ (b + 1)))⁻¹ := by
  have h1 : (2 : ZMod (q ^ (b + 1))) * projStep q b (2 : ZMod (q ^ (b + 2)))⁻¹ = 1 := by
    rw [← map_ofNat (projStep q b) 2, ← map_mul, two_mul_inv_zmod_pow hq hqodd, map_one]
  calc
    projStep q b (2 : ZMod (q ^ (b + 2)))⁻¹
        = (2 : ZMod (q ^ (b + 1)))⁻¹ * ((2 : ZMod (q ^ (b + 1))) *
            projStep q b (2 : ZMod (q ^ (b + 2)))⁻¹) := by
          rw [← mul_assoc, inv_mul_two_zmod_pow hq hqodd, one_mul]
    _ = (2 : ZMod (q ^ (b + 1)))⁻¹ := by rw [h1, mul_one]

private lemma Mq_on_cylinder {q b : ℕ} [NeZero q] (hq : 3 ≤ q) (hqodd : q % 2 = 1)
    (g₀ : ZMod (q ^ (b + 1)) → ℝ) (y : ZMod (q ^ (b + 1))) :
    Mq q b (fun x => g₀ (projStep q b x)) y = MqCyl q b g₀ y := by
  simp only [Mq, MqCyl]
  congr 1
  have hsum : (Finset.univ.filter (fun u : ZMod (q ^ (b + 2)) => projStep q b u = y)).sum
      (fun u => g₀ (projStep q b (u * (2 : ZMod (q ^ (b + 2)))⁻¹))) =
      (q : ℝ) * g₀ (y * (2 : ZMod (q ^ (b + 1)))⁻¹) := by
    have hconst : ∀ u ∈ Finset.univ.filter (fun u : ZMod (q ^ (b + 2)) => projStep q b u = y),
        g₀ (projStep q b (u * (2 : ZMod (q ^ (b + 2)))⁻¹)) =
          g₀ (y * (2 : ZMod (q ^ (b + 1)))⁻¹) := by
      intro u hu
      rw [Finset.mem_filter] at hu
      rw [map_mul, hu.2, projStep_two_inv hq hqodd]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, fiber_card_projStep hq y, nsmul_eq_mul]
  rw [hsum]
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  field_simp [hq0]

private lemma Mq_one {q b : ℕ} [NeZero q] (hq : 3 ≤ q) (y : ZMod (q ^ (b + 1))) :
    Mq q b (fun _ => 1) y = 1 := by
  simp only [Mq, Finset.sum_const, fiber_card_projStep hq y, nsmul_eq_mul, mul_one]
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hq0, hq1]

private lemma two_mul_mem_activeMod_iff {q b : ℕ} [NeZero q] (hq : 3 ≤ q) (hqodd : q % 2 = 1)
    (x : ZMod (q ^ (b + 1))) :
    2 * x ∈ activeMod q b ↔ x ∈ activeMod q b := by
  rw [mem_activeMod_iff_inActive hq hqodd, mem_activeMod_iff_inActive hq hqodd]
  have hcast : (((2 * x).val : ℤ) : ZMod q) = ((2 * (x.val : ℤ) : ℤ) : ZMod q) := by
    have h1 : (((2 * x).val : ℕ) : ZMod (q ^ (b + 1))) = 2 * x := ZMod.natCast_zmod_val (2 * x)
    have h2 : ((x.val : ℕ) : ZMod (q ^ (b + 1))) = x := ZMod.natCast_zmod_val x
    have hp1 : projQ q b (2 * x) = (((2 * x).val : ℕ) : ZMod q) := by
      conv_lhs => rw [← h1]
      simp [projQ]
    have hp2 : projQ q b x = ((x.val : ℕ) : ZMod q) := by
      conv_lhs => rw [← h2]
      simp [projQ]
    rw [map_mul, map_ofNat, hp2] at hp1
    push_cast
    exact hp1.symm
  have hiff : inActiveSubgroup q ((2 * x).val : ℤ) ↔ inActiveSubgroup q (2 * (x.val : ℤ)) := by
    unfold inActiveSubgroup
    rw [hcast]
  rw [hiff, inActiveSubgroup_two_mul_iff hq hqodd]

/-- **Exact Universal `q`-adic Tree–Walk Duality (`Wave 293-Neon-D` Thm 2A(2) & `Wave 292-Neon-D` Thm 2A(1)):**
`((q / (q + 1)) L_q)^* = M_q` identically for every odd `q ≥ 3` (prime or composite) and every level `b`. -/
theorem theorem_universal_q_adic_adjoint_duality {q b : ℕ} [NeZero q]
    (hq : 3 ≤ q) (hqodd : q % 2 = 1)
    (h : ZMod (q ^ (b + 1)) → ℝ) (g : ZMod (q ^ (b + 2)) → ℝ) :
    ((q : ℝ) / ((q : ℝ) + 1)) * haarAvg q (b + 1) (fun x => Lq q b h x * g x) =
      haarAvg q b (fun y => h y * Mq q b g y) := by
  have hsplit : (activeMod q (b + 1)).sum (fun x => Lq q b h x * g x) =
      (activeMod q (b + 1)).sum (fun x => h (2 * projStep q b x) * g x) +
      (activeMod q (b + 1)).sum (fun x =>
        (if projQ q (b + 1) (2 * x) = 1 ∧ oddChildZMod q b x ∈ activeMod q b then
          h (oddChildZMod q b x) else 0) * g x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Lq, add_mul]
  have heven : (activeMod q (b + 1)).sum (fun x => h (2 * projStep q b x) * g x) =
      (activeMod q b).sum (fun y =>
        h y * (Finset.univ.filter (fun u : ZMod (q ^ (b + 2)) => projStep q b u = y)).sum
          (fun u => g (u * (2 : ZMod (q ^ (b + 2)))⁻¹))) := by
    have hbij : (activeMod q (b + 1)).sum (fun x => h (2 * projStep q b x) * g x) =
        (activeMod q (b + 1)).sum (fun u => h (projStep q b u) * g (u * (2 : ZMod (q ^ (b + 2)))⁻¹)) := by
      refine Finset.sum_bij (fun x _ => 2 * x) ?_ ?_ ?_ ?_
      · intro x hx; exact (two_mul_mem_activeMod_iff hq hqodd x).mpr hx
      · intro x₁ _ x₂ _ h12
        calc
          x₁ = (2 : ZMod (q ^ (b + 2)))⁻¹ * (2 * x₁) := by
            rw [← mul_assoc, inv_mul_two_zmod_pow hq hqodd, one_mul]
          _ = (2 : ZMod (q ^ (b + 2)))⁻¹ * (2 * x₂) := by rw [h12]
          _ = x₂ := by rw [← mul_assoc, inv_mul_two_zmod_pow hq hqodd, one_mul]
      · intro u hu
        refine ⟨u * (2 : ZMod (q ^ (b + 2)))⁻¹, ?_, ?_⟩
        · rw [← two_mul_mem_activeMod_iff hq hqodd]
          have h2u : 2 * (u * (2 : ZMod (q ^ (b + 2)))⁻¹) = u := by
            calc
              2 * (u * (2 : ZMod (q ^ (b + 2)))⁻¹)
                  = u * ((2 : ZMod (q ^ (b + 2))) * (2 : ZMod (q ^ (b + 2)))⁻¹) := by ring
              _ = u := by rw [two_mul_inv_zmod_pow hq hqodd, mul_one]
          rwa [h2u]
        · calc
            2 * (u * (2 : ZMod (q ^ (b + 2)))⁻¹)
                = u * ((2 : ZMod (q ^ (b + 2))) * (2 : ZMod (q ^ (b + 2)))⁻¹) := by ring
            _ = u := by rw [two_mul_inv_zmod_pow hq hqodd, mul_one]
      · intro x _
        have hx2 : (2 * x) * (2 : ZMod (q ^ (b + 2)))⁻¹ = x := by
          calc
            (2 * x) * (2 : ZMod (q ^ (b + 2)))⁻¹
                = x * ((2 : ZMod (q ^ (b + 2))) * (2 : ZMod (q ^ (b + 2)))⁻¹) := by ring
            _ = x := by rw [two_mul_inv_zmod_pow hq hqodd, mul_one]
        rw [hx2, map_mul, map_ofNat]
    rw [hbij]
    rw [← Finset.sum_fiberwise_of_maps_to (g := projStep q b) (t := activeMod q b)]
    · refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.mul_sum]
      have hfib : (activeMod q (b + 1)).filter (fun u => projStep q b u = y) =
          Finset.univ.filter (fun u => projStep q b u = y) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hu
        rw [activeMod, Finset.mem_filter] at hy ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← projQ_comp_projStep q b u, hu]
        exact hy.2
      rw [hfib]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [(Finset.mem_filter.mp hu).2]
    · intro u hu
      rw [activeMod, Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [projQ_comp_projStep]
      exact hu.2
  have hodd : (activeMod q (b + 1)).sum (fun x =>
      (if projQ q (b + 1) (2 * x) = 1 ∧ oddChildZMod q b x ∈ activeMod q b then
        h (oddChildZMod q b x) else 0) * g x) =
      (activeMod q b).sum (fun y => h y * g (oddFwdZMod q b y)) := by
    have hfilt : (activeMod q (b + 1)).sum (fun x =>
        (if projQ q (b + 1) (2 * x) = 1 ∧ oddChildZMod q b x ∈ activeMod q b then
          h (oddChildZMod q b x) else 0) * g x) =
        ((activeMod q (b + 1)).filter
          (fun x => projQ q (b + 1) (2 * x) = 1 ∧ oddChildZMod q b x ∈ activeMod q b)).sum
          (fun x => h (oddChildZMod q b x) * g x) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun y _ => oddFwdZMod q b y) ?_ ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter]
      have hmem := oddFwdZMod_mem_activeMod hq hqodd y
      exact ⟨hmem.1, hmem.2, by rwa [oddChildZMod_oddFwdZMod hq hqodd y]⟩
    · intro y₁ _ y₂ _ h12
      have := congrArg (oddChildZMod q b) h12
      rwa [oddChildZMod_oddFwdZMod hq hqodd y₁, oddChildZMod_oddFwdZMod hq hqodd y₂] at this
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact ⟨oddChildZMod q b x, hx.2.2, oddFwdZMod_oddChildZMod hq hqodd hx.2.1⟩
    · intro y _
      rw [oddChildZMod_oddFwdZMod hq hqodd y]
  simp only [haarAvg, hsplit, heven, hodd]
  have hord_pos : (0 : ℝ) < (ord2 q : ℝ) := Nat.cast_pos.mpr (ord2_pos hq hqodd)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hpow_pos : (0 : ℝ) < ((q ^ b : ℕ) : ℝ) := by positivity
  have hcast_b1 : (((ord2 q * q ^ (b + 1) : ℕ) : ℝ)) =
      (((ord2 q * q ^ b : ℕ) : ℝ)) * (q : ℝ) := by
    push_cast
    rw [pow_succ]
    ring
  rw [hcast_b1]
  have hden_ne : (((ord2 q * q ^ b : ℕ) : ℝ)) ≠ 0 := by
    push_cast
    positivity
  have hMq_expand : (activeMod q b).sum (fun y => h y * Mq q b g y) =
      ((q : ℝ) / ((q : ℝ) + 1)) * (1 / (q : ℝ)) *
        (activeMod q b).sum (fun y =>
          h y * (Finset.univ.filter (fun u : ZMod (q ^ (b + 2)) => projStep q b u = y)).sum
            (fun u => g (u * (2 : ZMod (q ^ (b + 2)))⁻¹))) +
      (1 / ((q : ℝ) + 1)) *
        (activeMod q b).sum (fun y => h y * g (oddFwdZMod q b y)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Mq]
    ring
  rw [hMq_expand]
  field_simp [hden_ne, hq_pos.ne', hq1_pos.ne']

private lemma actTreeCount_congr_mod {q n : ℕ} (hq : 3 ≤ q) {x y : ℤ}
    (hxy : ((q ^ (n + 1) : ℕ) : ℤ) ∣ (x - y)) :
    actTreeCount q x n = actTreeCount q y n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [actTreeCount]
    have hpow : ((q ^ (n + 2) : ℕ) : ℤ) = (q : ℤ) * ((q ^ (n + 1) : ℕ) : ℤ) := by
      push_cast; rw [pow_succ']
    have hxy_n1 : ((q ^ (n + 1) : ℕ) : ℤ) ∣ (x - y) := by
      rcases hxy with ⟨t, ht⟩
      exact ⟨(q : ℤ) * t, by rw [hpow] at ht; linarith⟩
    have h2 : ((q ^ (n + 1) : ℕ) : ℤ) ∣ (2 * x - 2 * y) := by
      rcases hxy_n1 with ⟨t, ht⟩
      exact ⟨2 * t, by linarith⟩
    rw [ih h2]
    congr 1
    have hq_dvd_diff : (q : ℤ) ∣ (x - y) := by
      have hdvd1 : (q : ℤ) ∣ ((q ^ (n + 2) : ℕ) : ℤ) := by
        exact_mod_cast dvd_pow_self q (Nat.succ_ne_zero (n + 1))
      exact dvd_trans hdvd1 hxy
    have hdvd_iff : ((q : ℤ) ∣ (2 * x - 1)) ↔ ((q : ℤ) ∣ (2 * y - 1)) := by
      constructor <;> intro h
      · have h2d : (q : ℤ) ∣ (2 * (x - y)) := dvd_mul_of_dvd_right hq_dvd_diff 2
        have := dvd_sub h h2d
        rwa [show (2 * x - 1) - 2 * (x - y) = 2 * y - 1 by ring] at this
      · have h2d : (q : ℤ) ∣ (2 * (x - y)) := dvd_mul_of_dvd_right hq_dvd_diff 2
        have := dvd_add h h2d
        rwa [show (2 * y - 1) + 2 * (x - y) = 2 * x - 1 by ring] at this
    by_cases hx : (q : ℤ) ∣ (2 * x - 1)
    · have hy : (q : ℤ) ∣ (2 * y - 1) := hdvd_iff.mp hx
      have hdiv_diff : ((q ^ (n + 1) : ℕ) : ℤ) ∣
          ((2 * x - 1) / (q : ℤ) - (2 * y - 1) / (q : ℤ)) := by
        rcases hxy with ⟨t, ht⟩
        have hqne : (q : ℤ) ≠ 0 := by omega
        have hmul : (q : ℤ) * ((2 * x - 1) / (q : ℤ) - (2 * y - 1) / (q : ℤ)) =
            (q : ℤ) * (((q ^ (n + 1) : ℕ) : ℤ) * (2 * t)) := by
          rw [mul_sub, Int.mul_ediv_cancel' hx, Int.mul_ediv_cancel' hy]
          rw [hpow] at ht
          linarith
        exact ⟨2 * t, mul_left_cancel₀ hqne hmul⟩
      have hq_div_diff : (q : ℤ) ∣ ((2 * x - 1) / (q : ℤ) - (2 * y - 1) / (q : ℤ)) :=
        dvd_trans (by exact_mod_cast dvd_pow_self q (Nat.succ_ne_zero n)) hdiv_diff
      have hact_iff : inActiveSubgroup q ((2 * x - 1) / (q : ℤ)) ↔
          inActiveSubgroup q ((2 * y - 1) / (q : ℤ)) := by
        have hmod : (((2 * x - 1) / (q : ℤ) : ℤ) : ZMod q) =
            (((2 * y - 1) / (q : ℤ) : ℤ) : ZMod q) := by
          rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact hq_div_diff
        simp [inActiveSubgroup, hmod]
      by_cases hc1 : (q : ℤ) ∣ (2 * x - 1) ∧ inActiveSubgroup q ((2 * x - 1) / (q : ℤ))
      · have hc2 : (q : ℤ) ∣ (2 * y - 1) ∧ inActiveSubgroup q ((2 * y - 1) / (q : ℤ)) :=
          ⟨hy, hact_iff.mp hc1.2⟩
        simp only [hc1, hc2]
        exact ih hdiv_diff
      · have hc2 : ¬ ((q : ℤ) ∣ (2 * y - 1) ∧ inActiveSubgroup q ((2 * y - 1) / (q : ℤ))) :=
          fun h => hc1 ⟨hx, hact_iff.mpr h.2⟩
        simp only [hc1, hc2, ite_false]
    · have hy : ¬ ((q : ℤ) ∣ (2 * y - 1)) := fun h => hx (hdvd_iff.mpr h)
      simp [hx, hy]

private lemma preTreeCount_congr_mod {q n : ℕ} (hq : 3 ≤ q) {x y : ℤ}
    (hxy : ((q ^ (n + 1) : ℕ) : ℤ) ∣ (x - y)) :
    preTreeCount q x n = preTreeCount q y n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [preTreeCount]
    have hpow : ((q ^ (n + 2) : ℕ) : ℤ) = (q : ℤ) * ((q ^ (n + 1) : ℕ) : ℤ) := by
      push_cast; rw [pow_succ']
    have hxy_n1 : ((q ^ (n + 1) : ℕ) : ℤ) ∣ (x - y) := by
      rcases hxy with ⟨t, ht⟩
      exact ⟨(q : ℤ) * t, by rw [hpow] at ht; linarith⟩
    have h2 : ((q ^ (n + 1) : ℕ) : ℤ) ∣ (2 * x - 2 * y) := by
      rcases hxy_n1 with ⟨t, ht⟩
      exact ⟨2 * t, by linarith⟩
    rw [ih h2]
    congr 1
    have hq_dvd_diff : (q : ℤ) ∣ (x - y) :=
      dvd_trans (by exact_mod_cast dvd_pow_self q (Nat.succ_ne_zero (n + 1))) hxy
    have hdvd_iff : ((q : ℤ) ∣ (2 * x - 1)) ↔ ((q : ℤ) ∣ (2 * y - 1)) := by
      constructor <;> intro h
      · have h2d : (q : ℤ) ∣ (2 * (x - y)) := dvd_mul_of_dvd_right hq_dvd_diff 2
        have := dvd_sub h h2d
        rwa [show (2 * x - 1) - 2 * (x - y) = 2 * y - 1 by ring] at this
      · have h2d : (q : ℤ) ∣ (2 * (x - y)) := dvd_mul_of_dvd_right hq_dvd_diff 2
        have := dvd_add h h2d
        rwa [show (2 * y - 1) + 2 * (x - y) = 2 * x - 1 by ring] at this
    by_cases hx : (q : ℤ) ∣ (2 * x - 1)
    · have hy : (q : ℤ) ∣ (2 * y - 1) := hdvd_iff.mp hx
      simp only [hx, hy, ↓reduceIte]
      have hdiv_diff : ((q ^ (n + 1) : ℕ) : ℤ) ∣
          ((2 * x - 1) / (q : ℤ) - (2 * y - 1) / (q : ℤ)) := by
        rcases hxy with ⟨t, ht⟩
        have hqne : (q : ℤ) ≠ 0 := by omega
        have hmul : (q : ℤ) * ((2 * x - 1) / (q : ℤ) - (2 * y - 1) / (q : ℤ)) =
            (q : ℤ) * (((q ^ (n + 1) : ℕ) : ℤ) * (2 * t)) := by
          rw [mul_sub, Int.mul_ediv_cancel' hx, Int.mul_ediv_cancel' hy]
          rw [hpow] at ht
          linarith
        exact ⟨2 * t, mul_left_cancel₀ hqne hmul⟩
      exact ih hdiv_diff
    · have hy : ¬ ((q : ℤ) ∣ (2 * y - 1)) := fun h => hx (hdvd_iff.mpr h)
      simp [hx, hy]

private lemma oddChild_inActive_iff {q n : ℕ} [NeZero q] (hq : 3 ≤ q) (hqodd : q % 2 = 1)
    (x : ZMod (q ^ (n + 2))) :
    inActiveSubgroup q ((2 * (x.val : ℤ) - 1) / (q : ℤ)) ↔ oddChildZMod q n x ∈ activeMod q n := by
  rw [mem_activeMod_iff_inActive hq hqodd]
  have hmod : (((oddChildZMod q n x).val : ℤ) : ZMod q) =
      (((2 * (x.val : ℤ) - 1) / (q : ℤ) : ℤ) : ZMod q) := by
    have h1 : (((oddChildZMod q n x).val : ℕ) : ZMod (q ^ (n + 1))) = oddChildZMod q n x :=
      ZMod.natCast_zmod_val _
    have h2 : projQ q n (oddChildZMod q n x) = (((oddChildZMod q n x).val : ℕ) : ZMod q) := by
      conv_lhs => rw [← h1]
      simp [projQ]
    have h3 : projQ q n (oddChildZMod q n x) =
        (((2 * (x.val : ℤ) - 1) / (q : ℤ) : ℤ) : ZMod q) := by
      simp [projQ, oddChildZMod]
    rw [← h3, h2]
    push_cast
    rfl
  simp only [inActiveSubgroup, hmod]

private lemma two_projStep_diff_dvd {q n : ℕ} [NeZero q] (x : ZMod (q ^ (n + 2))) :
    ((q ^ (n + 1) : ℕ) : ℤ) ∣ (2 * (x.val : ℤ) - (((2 * projStep q n x).val : ℕ) : ℤ)) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hx' : ((x.val : ℕ) : ZMod (q ^ (n + 2))) = x := ZMod.natCast_zmod_val x
  have hps : projStep q n x = ((x.val : ℕ) : ZMod (q ^ (n + 1))) := by
    conv_lhs => rw [← hx']
    simp [projStep]
  push_cast
  rw [ZMod.natCast_zmod_val, hps, sub_self]

private lemma actTreeCount_eq_Lq {q n : ℕ} [NeZero q] (hq : 3 ≤ q) (hqodd : q % 2 = 1)
    (x : ZMod (q ^ (n + 2))) :
    (actTreeCount q (x.val : ℤ) (n + 1) : ℝ) =
      Lq q n (fun y => (actTreeCount q (y.val : ℤ) n : ℝ)) x := by
  simp only [actTreeCount, Lq, Nat.cast_add]
  rw [actTreeCount_congr_mod hq (two_projStep_diff_dvd x)]
  congr 1
  have hcond_iff :
      (((q : ℤ) ∣ (2 * (x.val : ℤ) - 1)) ∧ inActiveSubgroup q ((2 * (x.val : ℤ) - 1) / (q : ℤ))) ↔
      (projQ q (n + 1) (2 * x) = 1 ∧ oddChildZMod q n x ∈ activeMod q n) :=
    and_congr (projQ_two_eq_one_iff_dvd x).symm (oddChild_inActive_iff hq hqodd x)
  by_cases hc1 : (q : ℤ) ∣ (2 * (x.val : ℤ) - 1) ∧ inActiveSubgroup q ((2 * (x.val : ℤ) - 1) / (q : ℤ))
  · have hc2 : projQ q (n + 1) (2 * x) = 1 ∧ oddChildZMod q n x ∈ activeMod q n :=
      hcond_iff.mp hc1
    simp only [hc1, hc2]
    congr 1
    apply actTreeCount_congr_mod hq
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [oddChildZMod]
  · have hc2 : ¬ (projQ q (n + 1) (2 * x) = 1 ∧ oddChildZMod q n x ∈ activeMod q n) :=
      fun h => hc1 (hcond_iff.mpr h)
    simp only [hc1, hc2, ite_false, Nat.cast_zero]

private lemma haarAvg_actTreeCount {q n : ℕ} [NeZero q] (hq : 3 ≤ q) (hqodd : q % 2 = 1) :
    haarAvg q n (fun x => (actTreeCount q (x.val : ℤ) n : ℝ)) =
      (((q : ℝ) + 1) / (q : ℝ)) ^ n := by
  induction n with
  | zero =>
    simp only [actTreeCount, Nat.cast_one, pow_zero, haarAvg, Finset.sum_const,
      activeMod_card hq hqodd, nsmul_eq_mul, mul_one, mul_one]
    have hpos : (0 : ℝ) < (ord2 q : ℝ) := Nat.cast_pos.mpr (ord2_pos hq hqodd)
    exact div_self hpos.ne'
  | succ n ih =>
    have hstep : haarAvg q (n + 1) (fun x => (actTreeCount q (x.val : ℤ) (n + 1) : ℝ)) =
        haarAvg q (n + 1) (fun x => Lq q n (fun y => (actTreeCount q (y.val : ℤ) n : ℝ)) x * 1) := by
      simp only [haarAvg]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_one, actTreeCount_eq_Lq hq hqodd x]
    rw [hstep]
    have hdual := theorem_universal_q_adic_adjoint_duality (q := q) (b := n) hq hqodd
      (fun y => (actTreeCount q (y.val : ℤ) n : ℝ)) (fun _ => 1)
    have hMq1 : haarAvg q n (fun y => (actTreeCount q (y.val : ℤ) n : ℝ) * Mq q n (fun _ => 1) y) =
        haarAvg q n (fun y => (actTreeCount q (y.val : ℤ) n : ℝ)) := by
      simp only [haarAvg]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Mq_one hq y, mul_one]
    rw [hMq1, ih] at hdual
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    calc
      haarAvg q (n + 1) (fun x => Lq q n (fun y => (actTreeCount q (y.val : ℤ) n : ℝ)) x * 1)
          = (((q : ℝ) + 1) / (q : ℝ)) *
              (((q : ℝ) / ((q : ℝ) + 1)) *
                haarAvg q (n + 1) (fun x => Lq q n (fun y => (actTreeCount q (y.val : ℤ) n : ℝ)) x * 1)) := by
            field_simp [hq_pos.ne', hq1_pos.ne']
      _ = (((q : ℝ) + 1) / (q : ℝ)) * (((q : ℝ) + 1) / (q : ℝ)) ^ n := by rw [hdual]
      _ = (((q : ℝ) + 1) / (q : ℝ)) ^ (n + 1) := by rw [pow_succ']

private lemma preTreeCount_eq_Lq_add_dead {q n : ℕ} [NeZero q] (hq : 3 ≤ q) (hqodd : q % 2 = 1)
    (x : ZMod (q ^ (n + 2))) :
    (preTreeCount q (x.val : ℤ) (n + 1) : ℝ) =
      Lq q n (fun y => (preTreeCount q (y.val : ℤ) n : ℝ)) x +
        if projQ q (n + 1) (2 * x) = 1 ∧ oddChildZMod q n x ∉ activeMod q n then 1 else 0 := by
  simp only [preTreeCount, Lq, Nat.cast_add]
  rw [preTreeCount_congr_mod hq (two_projStep_diff_dvd x), add_assoc]
  congr 1
  have hdvd_iff := projQ_two_eq_one_iff_dvd x
  have hact_iff := oddChild_inActive_iff hq hqodd x
  by_cases hp : projQ q (n + 1) (2 * x) = 1
  · have hdvd : (q : ℤ) ∣ (2 * (x.val : ℤ) - 1) := hdvd_iff.mp hp
    by_cases ha : oddChildZMod q n x ∈ activeMod q n
    · simp only [hdvd, hp, ha, and_self, not_true_eq_false, and_false, ↓reduceIte, add_zero]
      congr 1
      apply preTreeCount_congr_mod hq
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [oddChildZMod]
    · have hna : ¬ inActiveSubgroup q ((2 * (x.val : ℤ) - 1) / (q : ℤ)) := fun h => ha (hact_iff.mp h)
      simp only [hdvd, hp, ha, and_false, not_false_eq_true, and_self, ↓reduceIte, zero_add]
      rw [theorem_dead_coset_dichotomy hq hqodd hna n, Nat.cast_one]
  · have hndvd : ¬ ((q : ℤ) ∣ (2 * (x.val : ℤ) - 1)) := fun h => hp (hdvd_iff.mpr h)
    simp only [hp, hndvd, false_and, ↓reduceIte, Nat.cast_zero, add_zero]

private lemma dead_spawn_card {q n : ℕ} [NeZero q] (hq : 3 ≤ q) (hqodd : q % 2 = 1) :
    ((activeMod q (n + 1)).filter
      (fun x => projQ q (n + 1) (2 * x) = 1 ∧ oddChildZMod q n x ∉ activeMod q n)).card =
      (q - ord2 q) * q ^ n := by
  set S_all := (activeMod q (n + 1)).filter (fun x => projQ q (n + 1) (2 * x) = 1)
  set S_act := S_all.filter (fun x => oddChildZMod q n x ∈ activeMod q n)
  set S_dead := S_all.filter (fun x => oddChildZMod q n x ∉ activeMod q n)
  have hS_dead_eq : S_dead = (activeMod q (n + 1)).filter
      (fun x => projQ q (n + 1) (2 * x) = 1 ∧ oddChildZMod q n x ∉ activeMod q n) := by
    ext x; simp [S_dead, S_all, and_assoc]
  rw [← hS_dead_eq]
  have hpart : S_act.card + S_dead.card = S_all.card :=
    Finset.card_filter_add_card_filter_not (s := S_all) (fun x => oddChildZMod q n x ∈ activeMod q n)
  have hS_all_card : S_all.card = q ^ (n + 1) := by
    symm
    rw [← ZMod.card (q ^ (n + 1))]
    refine Finset.card_bij (fun y _ => oddFwdZMod q n y) ?_ ?_ ?_
    · intro y _
      have hmem := oddFwdZMod_mem_activeMod hq hqodd y
      exact Finset.mem_filter.mpr ⟨hmem.1, hmem.2⟩
    · intro y₁ _ y₂ _ h12
      have := congrArg (oddChildZMod q n) h12
      rwa [oddChildZMod_oddFwdZMod hq hqodd y₁, oddChildZMod_oddFwdZMod hq hqodd y₂] at this
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact ⟨oddChildZMod q n x, Finset.mem_univ _, oddFwdZMod_oddChildZMod hq hqodd hx.2⟩
  have hS_act_card : S_act.card = ord2 q * q ^ n := by
    rw [← activeMod_card hq hqodd]
    symm
    refine Finset.card_bij (fun y _ => oddFwdZMod q n y) ?_ ?_ ?_
    · intro y hy
      have hmem := oddFwdZMod_mem_activeMod hq hqodd y
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem.1, hmem.2⟩,
        by rwa [oddChildZMod_oddFwdZMod hq hqodd y]⟩
    · intro y₁ _ y₂ _ h12
      have := congrArg (oddChildZMod q n) h12
      rwa [oddChildZMod_oddFwdZMod hq hqodd y₁, oddChildZMod_oddFwdZMod hq hqodd y₂] at this
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_filter] at hx
      exact ⟨oddChildZMod q n x, hx.2, oddFwdZMod_oddChildZMod hq hqodd hx.1.2⟩
  have hle : ord2 q ≤ q := Nat.le_of_lt (ord2_le_q hq hqodd)
  have hmul : (q - ord2 q) * q ^ n + ord2 q * q ^ n = q ^ (n + 1) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hle, pow_succ']
  omega

private lemma haarAvg_preTreeCount {q n : ℕ} [NeZero q] (hq : 3 ≤ q) (hqodd : q % 2 = 1) :
    haarAvg q n (fun x => (preTreeCount q (x.val : ℤ) n : ℝ)) =
      ((q : ℝ) / (ord2 q : ℝ)) * (((q : ℝ) + 1) / (q : ℝ)) ^ n -
        ((q : ℝ) / (ord2 q : ℝ) - 1) := by
  have hord_pos : (0 : ℝ) < (ord2 q : ℝ) := Nat.cast_pos.mpr (ord2_pos hq hqodd)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  induction n with
  | zero =>
    simp only [preTreeCount, Nat.cast_one, pow_zero, mul_one, haarAvg, Finset.sum_const,
      activeMod_card hq hqodd, nsmul_eq_mul]
    rw [div_self hord_pos.ne']
    ring
  | succ n ih =>
    have hstep : haarAvg q (n + 1) (fun x => (preTreeCount q (x.val : ℤ) (n + 1) : ℝ)) =
        haarAvg q (n + 1) (fun x => Lq q n (fun y => (preTreeCount q (y.val : ℤ) n : ℝ)) x * 1) +
        haarAvg q (n + 1) (fun x =>
          if projQ q (n + 1) (2 * x) = 1 ∧ oddChildZMod q n x ∉ activeMod q n then 1 else 0) := by
      simp only [haarAvg, ← add_div, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_one, preTreeCount_eq_Lq_add_dead hq hqodd x]
    rw [hstep]
    have hdual := theorem_universal_q_adic_adjoint_duality (q := q) (b := n) hq hqodd
      (fun y => (preTreeCount q (y.val : ℤ) n : ℝ)) (fun _ => 1)
    have hMq1 : haarAvg q n (fun y => (preTreeCount q (y.val : ℤ) n : ℝ) * Mq q n (fun _ => 1) y) =
        haarAvg q n (fun y => (preTreeCount q (y.val : ℤ) n : ℝ)) := by
      simp only [haarAvg]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Mq_one hq y, mul_one]
    rw [hMq1, ih] at hdual
    have hterm1 : haarAvg q (n + 1)
        (fun x => Lq q n (fun y => (preTreeCount q (y.val : ℤ) n : ℝ)) x * 1) =
        (((q : ℝ) + 1) / (q : ℝ)) *
          (((q : ℝ) / (ord2 q : ℝ)) * (((q : ℝ) + 1) / (q : ℝ)) ^ n -
            ((q : ℝ) / (ord2 q : ℝ) - 1)) := by
      have hmul : haarAvg q (n + 1)
          (fun x => Lq q n (fun y => (preTreeCount q (y.val : ℤ) n : ℝ)) x * 1) =
          (((q : ℝ) + 1) / (q : ℝ)) *
            (((q : ℝ) / ((q : ℝ) + 1)) *
              haarAvg q (n + 1)
                (fun x => Lq q n (fun y => (preTreeCount q (y.val : ℤ) n : ℝ)) x * 1)) := by
        field_simp [hq_pos.ne', hq1_pos.ne']
      rw [hmul, hdual]
    have hterm2 : haarAvg q (n + 1) (fun x =>
        if projQ q (n + 1) (2 * x) = 1 ∧ oddChildZMod q n x ∉ activeMod q n then 1 else 0) =
        ((q : ℝ) - (ord2 q : ℝ)) / ((q : ℝ) * (ord2 q : ℝ)) := by
      simp only [haarAvg, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        dead_spawn_card hq hqodd]
      have hle : ord2 q ≤ q := Nat.le_of_lt (ord2_le_q hq hqodd)
      have hpow_ne : ((q ^ n : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast [Nat.cast_sub hle]
      rw [pow_succ]
      field_simp [hq_pos.ne', hord_pos.ne', hpow_ne]
    rw [hterm1, hterm2, pow_succ]
    field_simp [hq_pos.ne', hord_pos.ne']
    ring

/-- Bounded `q`-adic valuation on `ZMod (q ^ (b + 1))`: the largest `k ≤ b + 1` with `q^k ∣ z.val`. -/
def qValMod (q b : ℕ) (z : ZMod (q ^ (b + 1))) : ℕ :=
  ((Finset.range (b + 2)).filter (fun k => q ^ k ∣ z.val)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩⟩

/-- Finite-level `q`-adic ultrametric `d_q(x, y) = q^{-v_q(x - y)}` on `ZMod (q ^ (b + 1))`. -/
noncomputable def qDistMod (q b : ℕ) (x y : ZMod (q ^ (b + 1))) : ℝ :=
  if x = y then 0 else ((q : ℝ) ^ (qValMod q b (x - y)))⁻¹

private lemma q_pow_dvd_mul_two_inv {q b k : ℕ} (hq : 3 ≤ q) (hqodd : q % 2 = 1)
    (hk : k ≤ b + 1) (z : ZMod (q ^ (b + 1))) :
    q ^ k ∣ (z * (2 : ZMod (q ^ (b + 1)))⁻¹).val ↔ q ^ k ∣ z.val := by
  have : NeZero (q ^ (b + 1)) := ⟨by positivity⟩
  set w := z * (2 : ZMod (q ^ (b + 1)))⁻¹
  have h2w : (2 : ZMod (q ^ (b + 1))) * w = z := by
    calc
      (2 : ZMod (q ^ (b + 1))) * (z * (2 : ZMod (q ^ (b + 1)))⁻¹)
          = z * ((2 : ZMod (q ^ (b + 1))) * (2 : ZMod (q ^ (b + 1)))⁻¹) := by ring
      _ = z := by rw [two_mul_inv_zmod_pow hq hqodd, mul_one]
  have hqk_dvd : ((q ^ k : ℕ) : ℤ) ∣ (2 * (w.val : ℤ) - (z.val : ℤ)) := by
    have hd1 : ((q ^ k : ℕ) : ℤ) ∣ ((q ^ (b + 1) : ℕ) : ℤ) := by
      exact_mod_cast pow_dvd_pow q hk
    have hd2 : ((q ^ (b + 1) : ℕ) : ℤ) ∣ (2 * (w.val : ℤ) - (z.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h2w, sub_self]
    exact dvd_trans hd1 hd2
  have hcop : Nat.Coprime (q ^ k) 2 := (coprime_two_pow hqodd).symm
  constructor
  · intro hw
    have h2 : ((q ^ k : ℕ) : ℤ) ∣ (2 * (w.val : ℤ)) :=
      dvd_mul_of_dvd_right (by exact_mod_cast hw) 2
    have hz : ((q ^ k : ℕ) : ℤ) ∣ (z.val : ℤ) := by
      have := dvd_sub h2 hqk_dvd
      rwa [show 2 * (w.val : ℤ) - (2 * (w.val : ℤ) - (z.val : ℤ)) = (z.val : ℤ) by ring] at this
    exact_mod_cast hz
  · intro hz
    have h2w_dvd : ((q ^ k : ℕ) : ℤ) ∣ (2 * (w.val : ℤ)) := by
      have := dvd_add hqk_dvd (by exact_mod_cast hz : ((q ^ k : ℕ) : ℤ) ∣ (z.val : ℤ))
      rwa [show 2 * (w.val : ℤ) - (z.val : ℤ) + (z.val : ℤ) = 2 * (w.val : ℤ) by ring] at this
    have hnat : q ^ k ∣ (2 * w.val) := by exact_mod_cast h2w_dvd
    exact hcop.dvd_of_dvd_mul_left hnat

private lemma qValMod_mul_two_inv {q b : ℕ} (hq : 3 ≤ q) (hqodd : q % 2 = 1)
    (z : ZMod (q ^ (b + 1))) :
    qValMod q b (z * (2 : ZMod (q ^ (b + 1)))⁻¹) = qValMod q b z := by
  simp only [qValMod]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro hk
  exact q_pow_dvd_mul_two_inv hq hqodd (by omega) z

private lemma qDistMod_mul_two_inv {q b : ℕ} (hq : 3 ≤ q) (hqodd : q % 2 = 1)
    (x y : ZMod (q ^ (b + 1))) :
    qDistMod q b (x * (2 : ZMod (q ^ (b + 1)))⁻¹) (y * (2 : ZMod (q ^ (b + 1)))⁻¹) =
      qDistMod q b x y := by
  have heq_iff : x * (2 : ZMod (q ^ (b + 1)))⁻¹ = y * (2 : ZMod (q ^ (b + 1)))⁻¹ ↔ x = y := by
    constructor
    · intro h
      have := congrArg (· * (2 : ZMod (q ^ (b + 1)))) h
      simp only [mul_assoc, inv_mul_two_zmod_pow hq hqodd, mul_one] at this
      exact this
    · intro h; rw [h]
  simp only [qDistMod, heq_iff, ← sub_mul, qValMod_mul_two_inv hq hqodd]

private lemma qDistMod_oddFwd_le {q b : ℕ} (hq : 3 ≤ q) (hqodd : q % 2 = 1)
    (x y : ZMod (q ^ (b + 1))) :
    qDistMod q b (projStep q b (oddFwdZMod q b x)) (projStep q b (oddFwdZMod q b y)) ≤
      (1 / (q : ℝ)) * qDistMod q b x y := by
  have : NeZero (q ^ (b + 1)) := ⟨by positivity⟩
  have : NeZero (q ^ (b + 2)) := ⟨by positivity⟩
  by_cases hxy : x = y
  · subst hxy
    simp [qDistMod]
  · set u := projStep q b (oddFwdZMod q b x)
    set v := projStep q b (oddFwdZMod q b y)
    have huv_eq : u - v = (q : ZMod (q ^ (b + 1))) * (x - y) * (2 : ZMod (q ^ (b + 1)))⁻¹ := by
      simp only [u, v, oddFwdZMod, map_mul, map_add, map_natCast, map_one,
        projStep_two_inv hq hqodd, ZMod.natCast_zmod_val]
      ring
    by_cases huv : u = v
    · simp only [qDistMod, huv, ↓reduceIte, hxy]
      positivity
    · simp only [qDistMod, huv, hxy, ↓reduceIte]
      have hk_mem := Finset.max'_mem
        ((Finset.range (b + 2)).filter (fun k => q ^ k ∣ (x - y).val))
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩⟩
      rw [Finset.mem_filter, Finset.mem_range] at hk_mem
      have hk_lt : qValMod q b (x - y) < b + 2 := hk_mem.1
      have hk_dvd : q ^ (qValMod q b (x - y)) ∣ (x - y).val := hk_mem.2
      have hk_le : qValMod q b (x - y) ≤ b := by
        by_contra hgt
        have hkeq : qValMod q b (x - y) = b + 1 := by omega
        have hdvd : q ^ (b + 1) ∣ (x - y).val := by rwa [hkeq] at hk_dvd
        have hlt := ZMod.val_lt (x - y)
        have hz : (x - y).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact hxy (sub_eq_zero.mp ((ZMod.val_eq_zero (x - y)).mp hz))
      have hk1_dvd : q ^ (qValMod q b (x - y) + 1) ∣ (u - v).val := by
        rw [huv_eq, q_pow_dvd_mul_two_inv hq hqodd (by omega)]
        have hdiff : ((q ^ (b + 1) : ℕ) : ℤ) ∣
            (((q : ZMod (q ^ (b + 1))) * (x - y)).val - (q : ℤ) * ((x - y).val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
        have hd1 : ((q ^ (qValMod q b (x - y) + 1) : ℕ) : ℤ) ∣ ((q ^ (b + 1) : ℕ) : ℤ) := by
          exact_mod_cast pow_dvd_pow q (by omega : qValMod q b (x - y) + 1 ≤ b + 1)
        have hd2 : ((q ^ (qValMod q b (x - y) + 1) : ℕ) : ℤ) ∣ ((q : ℤ) * ((x - y).val : ℤ)) := by
          rw [pow_succ']
          push_cast
          exact mul_dvd_mul_left (q : ℤ) (by exact_mod_cast hk_dvd)
        have htot : ((q ^ (qValMod q b (x - y) + 1) : ℕ) : ℤ) ∣
            ((((q : ZMod (q ^ (b + 1))) * (x - y)).val : ℕ) : ℤ) := by
          have := dvd_add (dvd_trans hd1 hdiff) hd2
          rwa [sub_add_cancel] at this
        exact_mod_cast htot
      have hle_val : qValMod q b (x - y) + 1 ≤ qValMod q b (u - v) := by
        apply Finset.le_max'
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hk1_dvd⟩
      have hpow_le : (q : ℝ) ^ (qValMod q b (x - y) + 1) ≤ (q : ℝ) ^ (qValMod q b (u - v)) :=
        pow_le_pow_right₀ (by norm_cast; omega) hle_val
      have hinv_le : ((q : ℝ) ^ (qValMod q b (u - v)))⁻¹ ≤
          ((q : ℝ) ^ (qValMod q b (x - y) + 1))⁻¹ :=
        inv_anti₀ (by positivity) hpow_le
      calc
        ((q : ℝ) ^ (qValMod q b (u - v)))⁻¹ ≤ ((q : ℝ) ^ (qValMod q b (x - y) + 1))⁻¹ := hinv_le
        _ = (1 / (q : ℝ)) * ((q : ℝ) ^ (qValMod q b (x - y)))⁻¹ := by
          rw [pow_succ', mul_inv, one_div]

/-- **Exact `q`-adic Ultrametric Contraction (`Wave 293-Neon-D` Thm 2A(3) & `Wave 292-Neon-D` Thm 2A(3)):**
If `g₀` is `L`-Lipschitz in `qDistMod q b`, then `MqCyl q b g₀` is `((q^2 + 1) / (q (q + 1))) * L`-Lipschitz
(at `q = 3`: exact contraction factor `5 / 6`). -/
theorem theorem_q_adic_lipschitz_contraction {q b : ℕ} (hq : 3 ≤ q) (hqodd : q % 2 = 1)
    {g₀ : ZMod (q ^ (b + 1)) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ x y, |g₀ x - g₀ y| ≤ L * qDistMod q b x y) (x y : ZMod (q ^ (b + 1))) :
    |MqCyl q b g₀ x - MqCyl q b g₀ y| ≤
      ((((q : ℝ) ^ 2 + 1) / ((q : ℝ) * ((q : ℝ) + 1))) * L) * qDistMod q b x y := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hdiff : MqCyl q b g₀ x - MqCyl q b g₀ y =
      ((q : ℝ) / ((q : ℝ) + 1)) *
        (g₀ (x * (2 : ZMod (q ^ (b + 1)))⁻¹) - g₀ (y * (2 : ZMod (q ^ (b + 1)))⁻¹)) +
      (1 / ((q : ℝ) + 1)) *
        (g₀ (projStep q b (oddFwdZMod q b x)) - g₀ (projStep q b (oddFwdZMod q b y))) := by
    simp only [MqCyl]; ring
  rw [hdiff]
  have htri := abs_add_le
    (((q : ℝ) / ((q : ℝ) + 1)) *
      (g₀ (x * (2 : ZMod (q ^ (b + 1)))⁻¹) - g₀ (y * (2 : ZMod (q ^ (b + 1)))⁻¹)))
    ((1 / ((q : ℝ) + 1)) *
      (g₀ (projStep q b (oddFwdZMod q b x)) - g₀ (projStep q b (oddFwdZMod q b y))))
  rw [abs_mul, abs_mul, abs_of_pos (div_pos hq_pos hq1_pos),
      abs_of_pos (div_pos zero_lt_one hq1_pos)] at htri
  have h1 := hg (x * (2 : ZMod (q ^ (b + 1)))⁻¹) (y * (2 : ZMod (q ^ (b + 1)))⁻¹)
  rw [qDistMod_mul_two_inv hq hqodd] at h1
  have h2 := hg (projStep q b (oddFwdZMod q b x)) (projStep q b (oddFwdZMod q b y))
  have h2' : |g₀ (projStep q b (oddFwdZMod q b x)) - g₀ (projStep q b (oddFwdZMod q b y))| ≤
      L * ((1 / (q : ℝ)) * qDistMod q b x y) :=
    le_trans h2 (mul_le_mul_of_nonneg_left (qDistMod_oddFwd_le hq hqodd x y) hL)
  have hsum : ((q : ℝ) / ((q : ℝ) + 1)) *
        |g₀ (x * (2 : ZMod (q ^ (b + 1)))⁻¹) - g₀ (y * (2 : ZMod (q ^ (b + 1)))⁻¹)| +
      (1 / ((q : ℝ) + 1)) *
        |g₀ (projStep q b (oddFwdZMod q b x)) - g₀ (projStep q b (oddFwdZMod q b y))| ≤
      ((q : ℝ) / ((q : ℝ) + 1)) * (L * qDistMod q b x y) +
      (1 / ((q : ℝ) + 1)) * (L * ((1 / (q : ℝ)) * qDistMod q b x y)) :=
    add_le_add (mul_le_mul_of_nonneg_left h1 (div_pos hq_pos hq1_pos).le)
      (mul_le_mul_of_nonneg_left h2' (div_pos zero_lt_one hq1_pos).le)
  have halg : ((q : ℝ) / ((q : ℝ) + 1)) * (L * qDistMod q b x y) +
      (1 / ((q : ℝ) + 1)) * (L * ((1 / (q : ℝ)) * qDistMod q b x y)) =
      ((((q : ℝ) ^ 2 + 1) / ((q : ℝ) * ((q : ℝ) + 1))) * L) * qDistMod q b x y := by
    field_simp [hq_pos.ne', hq1_pos.ne']
  exact le_trans htri (halg ▸ hsum)

/-- **Combined Universal `q`-adic Tree–Walk Duality, Haar Averages, Dead-Ray Ratio, and Contraction:**
Packages `Wave 293-Neon-D` Theorem 2A and `Wave 292-Neon-D` Theorem 2A into a single public theorem. -/
theorem theorem_universal_q_adic_tree_walk_duality_and_contraction {q : ℕ} [NeZero q]
    (hq : 3 ≤ q) (hqodd : q % 2 = 1) :
    (∀ b h g,
      ((q : ℝ) / ((q : ℝ) + 1)) * haarAvg q (b + 1) (fun x => Lq q b h x * g x) =
        haarAvg q b (fun y => h y * Mq q b g y)) ∧
    (∀ b g₀ y, Mq q b (fun x => g₀ (projStep q b x)) y = MqCyl q b g₀ y) ∧
    (∀ n, haarAvg q n (fun x => (actTreeCount q (x.val : ℤ) n : ℝ)) =
      (((q : ℝ) + 1) / (q : ℝ)) ^ n) ∧
    (∀ n, haarAvg q n (fun x => (preTreeCount q (x.val : ℤ) n : ℝ)) /
        (((q : ℝ) + 1) / (q : ℝ)) ^ n =
      (q : ℝ) / (ord2 q : ℝ) -
        ((q : ℝ) / (ord2 q : ℝ) - 1) * ((q : ℝ) / ((q : ℝ) + 1)) ^ n) ∧
    (∀ b (g₀ : ZMod (q ^ (b + 1)) → ℝ) (L : ℝ), 0 ≤ L →
      (∀ x y, |g₀ x - g₀ y| ≤ L * qDistMod q b x y) →
      ∀ x y, |MqCyl q b g₀ x - MqCyl q b g₀ y| ≤
        ((((q : ℝ) ^ 2 + 1) / ((q : ℝ) * ((q : ℝ) + 1))) * L) * qDistMod q b x y) ∧
    (((q : ℝ) ^ 2 + 1) / ((q : ℝ) * ((q : ℝ) + 1)) < 1) := by
  refine ⟨fun b h g => theorem_universal_q_adic_adjoint_duality hq hqodd h g,
    fun b g₀ y => Mq_on_cylinder hq hqodd g₀ y,
    fun n => haarAvg_actTreeCount hq hqodd,
    fun n => ?_,
    fun b g₀ L hL hg x y => theorem_q_adic_lipschitz_contraction hq hqodd hL hg x y,
    ?_⟩
  · rw [haarAvg_preTreeCount hq hqodd]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have hpow_ne : ((((q : ℝ) + 1) / (q : ℝ)) ^ n) ≠ 0 := by positivity
    have hinv : ((((q : ℝ) + 1) / (q : ℝ)) ^ n)⁻¹ = ((q : ℝ) / ((q : ℝ) + 1)) ^ n := by
      rw [← inv_pow, inv_div]
    rw [sub_div, mul_div_cancel_right₀ _ hpow_ne, div_eq_mul_inv ((q : ℝ) / (ord2 q : ℝ) - 1), hinv]
  · have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    rw [div_lt_one (mul_pos hq_pos hq1_pos)]
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith

/-! ============================================================================================
## SECTION 4 — THE WIEFERICH–ARTIN COLLAPSE THEOREM (`Wave 293-Neon-D` Theorem 2B)
============================================================================================ -/

private lemma actTreeCount_ge_doubling (q : ℕ) (x : ℤ) (a M : ℕ) :
    actTreeCount q (2 ^ a * x) M ≤ actTreeCount q x (a + M) := by
  induction a generalizing x with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [actTreeCount]
    have hstep := ih (2 * x)
    have hpow : 2 ^ a * (2 * x) = 2 ^ (a + 1) * x := by ring
    rw [hpow] at hstep
    omega

private lemma actTreeCount_spine_decomp (q : ℕ) (x : ℤ) (L M : ℕ) :
    actTreeCount q x (L + M) =
      actTreeCount q (2 ^ L * x) M +
      (Finset.range L).sum (fun t =>
        if ((q : ℤ) ∣ (2 * (2 ^ t * x) - 1)) ∧ inActiveSubgroup q ((2 * (2 ^ t * x) - 1) / (q : ℤ))
        then actTreeCount q ((2 * (2 ^ t * x) - 1) / (q : ℤ)) (L - 1 - t + M)
        else 0) := by
  induction L generalizing x with
  | zero => simp
  | succ L ih =>
    rw [Nat.succ_add]
    simp only [actTreeCount]
    have h1 := ih (2 * x)
    have hpow : 2 ^ L * (2 * x) = 2 ^ (L + 1) * x := by ring
    rw [hpow] at h1
    rw [h1, Finset.sum_range_succ']
    have hsum_eq : (Finset.range L).sum (fun t =>
        if ((q : ℤ) ∣ (2 * (2 ^ t * (2 * x)) - 1)) ∧
            inActiveSubgroup q ((2 * (2 ^ t * (2 * x)) - 1) / (q : ℤ))
        then actTreeCount q ((2 * (2 ^ t * (2 * x)) - 1) / (q : ℤ)) (L - 1 - t + M)
        else 0) =
      (Finset.range L).sum (fun t =>
        if ((q : ℤ) ∣ (2 * (2 ^ (t + 1) * x) - 1)) ∧
            inActiveSubgroup q ((2 * (2 ^ (t + 1) * x) - 1) / (q : ℤ))
        then actTreeCount q ((2 * (2 ^ (t + 1) * x) - 1) / (q : ℤ)) (L + 1 - 1 - (t + 1) + M)
        else 0) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have ht : 2 ^ t * (2 * x) = 2 ^ (t + 1) * x := by ring
      have hd : L - 1 - t + M = L + 1 - 1 - (t + 1) + M := by omega
      rw [ht, hd]
    rw [hsum_eq]
    simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
    omega

private lemma one_add_mul_pow_mod_sq (q c t : ℕ) :
    ((1 + q * c) ^ t : ℤ) ≡ (1 + (t : ℤ) * (c : ℤ) * (q : ℤ)) [ZMOD ((q ^ 2 : ℕ) : ℤ)] := by
  induction t with
  | zero => simp [Int.ModEq]
  | succ t ih =>
    rw [pow_succ]
    have hmul := ih.mul_right (1 + (q : ℤ) * (c : ℤ))
    have hmod : (1 + (t : ℤ) * (c : ℤ) * (q : ℤ)) * (1 + (q : ℤ) * (c : ℤ)) ≡
        (1 + ((t + 1 : ℕ) : ℤ) * (c : ℤ) * (q : ℤ)) [ZMOD ((q ^ 2 : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-((t : ℤ) * (c : ℤ) ^ 2), ?_⟩
      push_cast
      ring
    exact hmul.trans hmod

/-- **Non-Wieferich Universal Exponential Branching (`Wave 293-Neon-D` Theorem 2B(1)):**
If `Nat.Coprime (wieferichQuot q) q`, then for every `x ∈ A_q` and every `k : ℕ`,
`actTreeCount q x (k * (q * ord2 q)) ≥ (1 + ord2 q) ^ k`. -/
theorem theorem_non_wieferich_exponential_branching {q : ℕ} (hq : 3 ≤ q) (hqodd : q % 2 = 1)
    (hcop : Nat.Coprime (wieferichQuot q) q) :
    ∀ k : ℕ, ∀ x : ℤ, inActiveSubgroup q x →
      (1 + ord2 q) ^ k ≤ actTreeCount q x (k * (q * ord2 q)) := by
  have : NeZero q := ⟨by omega⟩
  intro k
  induction k with
  | zero =>
    intro x _
    simp [actTreeCount]
  | succ k ih =>
    intro x hx
    set d := ord2 q
    set L := q * d
    set M := k * L
    have hd_pos : 0 < d := ord2_pos hq hqodd
    have hrew : (k + 1) * L = L + M := by ring
    rw [hrew, actTreeCount_spine_decomp q x L M]
    have h2L_act : inActiveSubgroup q (2 ^ L * x) := by
      rcases hx with ⟨s, hs⟩
      refine ⟨L + s, ?_⟩
      push_cast
      rw [hs, pow_add]
    have hspine : (1 + d) ^ k ≤ actTreeCount q (2 ^ L * x) M := ih (2 ^ L * x) h2L_act
    rcases (inActiveSubgroup_iff_lt_ord2 hq hqodd x).mp hx with ⟨s, hs_lt, hs_eq⟩
    set r := d - 1 - s
    have hr_lt : r < d := by omega
    have h2rx_dvd : (q : ℤ) ∣ (2 * (2 ^ r * x) - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hs_eq]
      have hexp : 1 + r + s = d := by omega
      calc
        (2 : ZMod q) * ((2 : ZMod q) ^ r * (2 : ZMod q) ^ s) - 1
            = (2 : ZMod q) ^ (1 + r + s) - 1 := by rw [pow_add, pow_add, pow_one]; ring
        _ = (2 : ZMod q) ^ d - 1 := by rw [hexp]
        _ = 0 := by rw [pow_ord2_zmod, sub_self]
    rcases h2rx_dvd with ⟨u, hu⟩
    have h2rx_eq : 2 * (2 ^ r * x) = 1 + (q : ℤ) * u := by linarith
    set c := wieferichQuot q
    have hchild_mod : ∀ j : ℕ,
        ((q : ℤ) ∣ (2 * (2 ^ (r + j * d) * x) - 1)) ∧
        ((((2 * (2 ^ (r + j * d) * x) - 1) / (q : ℤ)) : ℤ) : ZMod q) =
          (u : ZMod q) + (j : ZMod q) * (c : ZMod q) := by
      intro j
      have h2jd : ((2 ^ (j * d) : ℕ) : ℤ) ≡ (1 + (j : ℤ) * (c : ℤ) * (q : ℤ))
          [ZMOD ((q ^ 2 : ℕ) : ℤ)] := by
        have hbase : 2 ^ (j * d) = (1 + q * c) ^ j := by
          rw [mul_comm, pow_mul, two_pow_ord2_eq]
        rw [hbase]
        exact one_add_mul_pow_mod_sq q c j
      have hmul_mod := h2jd.mul_right (1 + (q : ℤ) * u)
      have hprod_eq : ((2 ^ (j * d) : ℕ) : ℤ) * (1 + (q : ℤ) * u) =
          2 * (2 ^ (r + j * d) * x) := by
        rw [← h2rx_eq]
        push_cast
        rw [pow_add]
        ring
      rw [hprod_eq] at hmul_mod
      have hsub_mod := hmul_mod.sub_right 1
      have hrhs_mod : (1 + (j : ℤ) * (c : ℤ) * (q : ℤ)) * (1 + (q : ℤ) * u) - 1 ≡
          (q : ℤ) * (u + (j : ℤ) * (c : ℤ)) [ZMOD ((q ^ 2 : ℕ) : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-((j : ℤ) * (c : ℤ) * u), ?_⟩
        push_cast
        ring
      have hfinal := hsub_mod.trans hrhs_mod
      rw [Int.modEq_iff_dvd] at hfinal
      rcases hfinal with ⟨m, hm⟩
      have hpow2 : ((q ^ 2 : ℕ) : ℤ) = (q : ℤ) * (q : ℤ) := by push_cast; ring
      have heq_num : 2 * (2 ^ (r + j * d) * x) - 1 =
          (q : ℤ) * (u + (j : ℤ) * (c : ℤ) - (q : ℤ) * m) := by
        rw [hpow2] at hm
        linarith
      refine ⟨⟨u + (j : ℤ) * (c : ℤ) - (q : ℤ) * m, heq_num⟩, ?_⟩
      rw [heq_num, Int.mul_ediv_cancel_left _ (by omega : (q : ℤ) ≠ 0)]
      push_cast
      simp
    have hunit_c : IsUnit (c : ZMod q) := (ZMod.isUnit_iff_coprime c q).mpr hcop
    rcases hunit_c with ⟨uc, huc⟩
    let f : Fin d → ℕ := fun i =>
      r + ((((2 : ZMod q) ^ (i : ℕ) - (u : ZMod q)) * ((uc⁻¹ : (ZMod q)ˣ) : ZMod q)).val) * d
    have hf_range : ∀ i : Fin d, f i ∈ Finset.range L := by
      intro i
      rw [Finset.mem_range]
      have hv : (((2 : ZMod q) ^ (i : ℕ) - (u : ZMod q)) *
          ((uc⁻¹ : (ZMod q)ˣ) : ZMod q)).val < q := ZMod.val_lt _
      have hle : (((2 : ZMod q) ^ (i : ℕ) - (u : ZMod q)) *
          ((uc⁻¹ : (ZMod q)ˣ) : ZMod q)).val ≤ q - 1 := by omega
      have hmul_le := Nat.mul_le_mul_right d hle
      have hq1 : 1 ≤ q := by omega
      have htop : r + (q - 1) * d < q * d := by
        have hsum : d + (q - 1) * d = q * d := by
          calc d + (q - 1) * d = 1 * d + (q - 1) * d := by rw [one_mul]
            _ = (1 + (q - 1)) * d := (Nat.add_mul 1 (q - 1) d).symm
            _ = q * d := by rw [add_comm, Nat.sub_add_cancel hq1]
        omega
      exact lt_of_le_of_lt (Nat.add_le_add_left hmul_le r) htop
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ h12
      simp only [f] at h12
      have hmul : (((2 : ZMod q) ^ (i₁ : ℕ) - (u : ZMod q)) *
          ((uc⁻¹ : (ZMod q)ˣ) : ZMod q)).val =
        (((2 : ZMod q) ^ (i₂ : ℕ) - (u : ZMod q)) *
          ((uc⁻¹ : (ZMod q)ˣ) : ZMod q)).val :=
        Nat.eq_of_mul_eq_mul_right hd_pos (Nat.add_left_cancel h12)
      have hz := ZMod.val_injective q hmul
      have hsub : (2 : ZMod q) ^ (i₁ : ℕ) - (u : ZMod q) =
          (2 : ZMod q) ^ (i₂ : ℕ) - (u : ZMod q) := by
        have := congrArg (· * (uc : ZMod q)) hz
        simp only [mul_assoc, Units.inv_mul, mul_one] at this
        exact this
      have hpow_eq : (2 : ZMod q) ^ (i₁ : ℕ) = (2 : ZMod q) ^ (i₂ : ℕ) :=
        sub_left_inj.mp hsub
      ext
      exact pow_two_inj_lt_ord2 hqodd i₁.isLt i₂.isLt hpow_eq
    have hf_good : ∀ i : Fin d,
        ((q : ℤ) ∣ (2 * (2 ^ (f i) * x) - 1)) ∧
        inActiveSubgroup q ((2 * (2 ^ (f i) * x) - 1) / (q : ℤ)) := by
      intro i
      set j := (((2 : ZMod q) ^ (i : ℕ) - (u : ZMod q)) * ((uc⁻¹ : (ZMod q)ˣ) : ZMod q)).val
      have hcm := hchild_mod j
      refine ⟨hcm.1, i.1, ?_⟩
      rw [hcm.2, ZMod.natCast_zmod_val, ← huc]
      calc
        (u : ZMod q) + ((2 : ZMod q) ^ (i : ℕ) - (u : ZMod q)) *
            ((uc⁻¹ : (ZMod q)ˣ) : ZMod q) * (uc : ZMod q)
            = (u : ZMod q) + ((2 : ZMod q) ^ (i : ℕ) - (u : ZMod q)) *
                (((uc⁻¹ : (ZMod q)ˣ) : ZMod q) * (uc : ZMod q)) := by ring
        _ = (u : ZMod q) + ((2 : ZMod q) ^ (i : ℕ) - (u : ZMod q)) * 1 := by
          rw [Units.inv_mul]
        _ = (2 : ZMod q) ^ (i : ℕ) := by ring
    have himg_sub : Finset.univ.image f ⊆ Finset.range L := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩
      exact hf_range i
    have hsum_ge : d * (1 + d) ^ k ≤ (Finset.range L).sum (fun t =>
        if ((q : ℤ) ∣ (2 * (2 ^ t * x) - 1)) ∧
            inActiveSubgroup q ((2 * (2 ^ t * x) - 1) / (q : ℤ))
        then actTreeCount q ((2 * (2 ^ t * x) - 1) / (q : ℤ)) (L - 1 - t + M)
        else 0) := by
      calc
        d * (1 + d) ^ k = (Finset.univ.image f).sum (fun _ => (1 + d) ^ k) := by
          rw [Finset.sum_const, Finset.card_image_of_injective _ hf_inj,
              Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ (Finset.univ.image f).sum (fun t =>
              if ((q : ℤ) ∣ (2 * (2 ^ t * x) - 1)) ∧
                  inActiveSubgroup q ((2 * (2 ^ t * x) - 1) / (q : ℤ))
              then actTreeCount q ((2 * (2 ^ t * x) - 1) / (q : ℤ)) (L - 1 - t + M)
              else 0) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩
          have hg := hf_good i
          simp only [hg, and_self, ↓reduceIte]
          set z := (2 * (2 ^ (f i) * x) - 1) / (q : ℤ)
          have h2z_act : inActiveSubgroup q (2 ^ (L - 1 - f i) * z) := by
            rcases hg.2 with ⟨a, ha⟩
            refine ⟨L - 1 - f i + a, ?_⟩
            push_cast
            rw [ha, pow_add]
          exact le_trans (ih _ h2z_act) (actTreeCount_ge_doubling q z (L - 1 - f i) M)
        _ ≤ (Finset.range L).sum (fun t =>
              if ((q : ℤ) ∣ (2 * (2 ^ t * x) - 1)) ∧
                  inActiveSubgroup q ((2 * (2 ^ t * x) - 1) / (q : ℤ))
              then actTreeCount q ((2 * (2 ^ t * x) - 1) / (q : ℤ)) (L - 1 - t + M)
              else 0) := Finset.sum_le_sum_of_subset himg_sub
    have hpow_succ : (1 + d) ^ (k + 1) = (1 + d) ^ k + d * (1 + d) ^ k := by ring
    omega

private lemma not_inActiveSubgroup_of_prime_dvd {q p : ℕ} (hp : Nat.Prime p) (hpq : p ∣ q)
    (hqodd : q % 2 = 1) {z : ℤ} (hpz : (p : ℤ) ∣ z) : ¬ inActiveSubgroup q z := by
  rintro ⟨k, hk⟩
  have hq_dvd : (q : ℤ) ∣ (z - (2 ^ k : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hk, sub_self]
  have hp_dvd_diff : (p : ℤ) ∣ (z - (2 ^ k : ℤ)) :=
    dvd_trans (by exact_mod_cast hpq) hq_dvd
  have hp_dvd_2k : (p : ℤ) ∣ (2 ^ k : ℤ) := by
    have := dvd_sub hpz hp_dvd_diff
    rwa [show z - (z - (2 ^ k : ℤ)) = (2 ^ k : ℤ) by ring] at this
  have hp_dvd_2k_nat : p ∣ 2 ^ k := by exact_mod_cast hp_dvd_2k
  have hp_dvd_2 : p ∣ 2 := hp.dvd_of_dvd_pow hp_dvd_2k_nat
  have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hp_dvd_2 |>.resolve_left hp.ne_one
  subst hp2
  omega

private lemma preTreeCount_eq_one_of_prime_dvd {q p : ℕ} (hp : Nat.Prime p) (hpq : p ∣ q)
    (hq : 3 ≤ q) (hqodd : q % 2 = 1) {z : ℤ} (hpz : (p : ℤ) ∣ z) (n : ℕ) :
    preTreeCount q z n = 1 :=
  theorem_dead_coset_dichotomy hq hqodd (not_inActiveSubgroup_of_prime_dvd hp hpq hqodd hpz) n

private lemma two_pow_mul_ord2_sub_one_dvd {q p k : ℕ} (hp_c : p ∣ wieferichQuot q) :
    ((p * q : ℕ) : ℤ) ∣ ((2 ^ (k * ord2 q) : ℤ) - 1) := by
  have hdvd1 : (2 ^ ord2 q - 1 : ℤ) ∣ ((2 ^ ord2 q : ℤ) ^ k - 1) := by
    simpa using sub_dvd_pow_sub_pow (2 ^ ord2 q : ℤ) 1 k
  have heq : ((2 ^ ord2 q : ℤ) ^ k - 1) = (2 ^ (k * ord2 q) : ℤ) - 1 := by
    rw [← pow_mul, mul_comm]
  rw [← heq]
  have hpq_dvd : ((p * q : ℕ) : ℤ) ∣ (2 ^ ord2 q - 1 : ℤ) := by
    have hnat : p * q ∣ (2 ^ ord2 q - 1) := by
      have h1 : 2 ^ ord2 q - 1 = q * wieferichQuot q := by
        have := two_pow_ord2_eq (q := q); omega
      rw [h1, mul_comm q (wieferichQuot q)]
      exact Nat.mul_dvd_mul_right hp_c q
    have hge1 : 1 ≤ 2 ^ ord2 q := Nat.one_le_pow _ _ (by decide)
    have hcast : ((2 ^ ord2 q - 1 : ℕ) : ℤ) = (2 ^ ord2 q : ℤ) - 1 := by
      rw [Nat.cast_sub hge1]; push_cast; rfl
    rw [← hcast]
    exact_mod_cast hnat
  exact dvd_trans hpq_dvd hdvd1

/-- **Wieferich–Artin Linear-Comb Collapse (`Wave 293-Neon-D` Theorem 2B(2)):**
If `¬ Nat.Coprime (wieferichQuot q) q`, then `T_q^{pre}(1)` collapses to an exact linear comb:
`preTreeCount q 1 n = 1 + n / ord2 q` and `actTreeCount q 1 n = 1` for every `n : ℕ`. -/
theorem theorem_wieferich_linear_comb_collapse {q : ℕ} (hq : 3 ≤ q) (hqodd : q % 2 = 1)
    (hncop : ¬ Nat.Coprime (wieferichQuot q) q) :
    (∀ n : ℕ, preTreeCount q 1 n = 1 + n / ord2 q) ∧
    (∀ n : ℕ, actTreeCount q 1 n = 1) := by
  set g := Nat.gcd (wieferichQuot q) q
  have hg_ne1 : g ≠ 1 := hncop
  set p := g.minFac
  have hp : Nat.Prime p := Nat.minFac_prime hg_ne1
  have hp_g : p ∣ g := Nat.minFac_dvd g
  have hp_c : p ∣ wieferichQuot q := dvd_trans hp_g (Nat.gcd_dvd_left _ _)
  have hp_q : p ∣ q := dvd_trans hp_g (Nat.gcd_dvd_right _ _)
  set d := ord2 q
  have hd_pos : 0 < d := ord2_pos hq hqodd
  have hgen : ∀ n s : ℕ,
      preTreeCount q (2 ^ s : ℤ) n = 1 + (s % d + n) / d ∧
      actTreeCount q (2 ^ s : ℤ) n = 1 := by
    intro n
    induction n with
    | zero =>
      intro s
      have hlt : s % d < d := Nat.mod_lt s hd_pos
      simp [preTreeCount, actTreeCount, Nat.div_eq_of_lt hlt]
    | succ n ih =>
      intro s
      have h2s : (2 : ℤ) * (2 ^ s : ℤ) = (2 ^ (s + 1) : ℤ) := by rw [pow_succ']
      have hih := ih (s + 1)
      by_cases hlast : s % d + 1 = d
      · have hd_dvd : d ∣ (s + 1) := by
          have : (s + 1) % d = 0 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (ord2_ge_two hq hqodd), hlast, Nat.mod_self]
          exact Nat.dvd_of_mod_eq_zero this
        rcases hd_dvd with ⟨k, hk⟩
        have hmul_dvd : ((p * q : ℕ) : ℤ) ∣ ((2 ^ (s + 1) : ℤ) - 1) := by
          rw [hk, mul_comm d k]
          exact two_pow_mul_ord2_sub_one_dvd hp_c
        rcases hmul_dvd with ⟨m, hm⟩
        have hq_dvd : (q : ℤ) ∣ (2 * (2 ^ s : ℤ) - 1) := by
          rw [h2s]
          exact ⟨(p : ℤ) * m, by push_cast at hm; linarith⟩
        have hp_child : (p : ℤ) ∣ ((2 * (2 ^ s : ℤ) - 1) / (q : ℤ)) := by
          rw [h2s]
          have hnum : (2 ^ (s + 1) : ℤ) - 1 = (q : ℤ) * ((p : ℤ) * m) := by
            push_cast at hm; linarith
          rw [hnum, Int.mul_ediv_cancel_left _ (by omega : (q : ℤ) ≠ 0)]
          exact ⟨m, rfl⟩
        have hdead := preTreeCount_eq_one_of_prime_dvd hp hp_q hq hqodd hp_child n
        have hnot_act := not_inActiveSubgroup_of_prime_dvd hp hp_q hqodd hp_child
        have hs1_mod : (s + 1) % d = 0 := by rw [hk, Nat.mul_mod_right]
        refine ⟨?_, ?_⟩
        · rw [preTreeCount]
          simp only [hq_dvd, ite_true]
          rw [hdead, h2s, hih.1, hs1_mod, zero_add]
          have hdiv : (s % d + (n + 1)) / d = 1 + n / d := by
            have heq : s % d + (n + 1) = d + n := by omega
            rw [heq, Nat.add_div_left n hd_pos]
            omega
          omega
        · rw [actTreeCount]
          have hna : ¬ ((q : ℤ) ∣ (2 * (2 ^ s : ℤ) - 1) ∧
              inActiveSubgroup q ((2 * (2 ^ s : ℤ) - 1) / (q : ℤ))) :=
            fun h => hnot_act h.2
          simp only [hna, ite_false, add_zero]
          rw [h2s, hih.2]
      · have hlt : s % d + 1 < d := by
          have := Nat.mod_lt s hd_pos
          omega
        have hs1_mod : (s + 1) % d = s % d + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (ord2_ge_two hq hqodd), Nat.mod_eq_of_lt hlt]
        have hndvd : ¬ ((q : ℤ) ∣ (2 * (2 ^ s : ℤ) - 1)) := by
          rw [h2s]
          intro hdvd
          have hz : ((((2 ^ (s + 1) : ℤ) - 1) : ℤ) : ZMod q) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
          have hpow1 : (2 : ZMod q) ^ (s + 1) = 1 := by
            push_cast at hz
            exact sub_eq_zero.mp hz
          have hd_dvd : d ∣ (s + 1) := orderOf_dvd_of_pow_eq_one hpow1
          have h0 : (s + 1) % d = 0 := Nat.mod_eq_zero_of_dvd hd_dvd
          omega
        refine ⟨?_, ?_⟩
        · rw [preTreeCount]
          simp only [hndvd, ite_false, add_zero]
          rw [h2s, hih.1, hs1_mod]
          have heq : s % d + 1 + n = s % d + (n + 1) := by omega
          rw [heq]
        · rw [actTreeCount]
          have hna : ¬ ((q : ℤ) ∣ (2 * (2 ^ s : ℤ) - 1) ∧
              inActiveSubgroup q ((2 * (2 ^ s : ℤ) - 1) / (q : ℤ))) :=
            fun h => hndvd h.1
          simp only [hna, ite_false, add_zero]
          rw [h2s, hih.2]
  refine ⟨fun n => ?_, fun n => ?_⟩
  · have h := (hgen n 0).1
    simpa [Nat.zero_mod] using h
  · have h := (hgen n 0).2
    simpa using h

/-- **Prime Wieferich `iff` Characterization (`Wave 293-Neon-D` Theorem 2B(3)):**
For any odd prime `q`, `¬ Nat.Coprime (wieferichQuot q) q ↔ q ^ 2 ∣ (2 ^ (q - 1) - 1)`. -/
theorem theorem_prime_wieferich_iff {q : ℕ} (hp : Nat.Prime q) (hqodd : q % 2 = 1) :
    ¬ Nat.Coprime (wieferichQuot q) q ↔ q ^ 2 ∣ (2 ^ (q - 1) - 1) := by
  have hq : 3 ≤ q := by
    have := hp.two_le
    omega
  have : Fact (Nat.Prime q) := ⟨hp⟩
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hdvd
    omega
  have hflt : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne0
  have hd_dvd : ord2 q ∣ (q - 1) := orderOf_dvd_of_pow_eq_one hflt
  rcases hd_dvd with ⟨t, ht⟩
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, mul_zero] at ht
    omega
  have ht_lt : t < q := by
    have hd_pos := ord2_pos hq hqodd
    have : t ≤ ord2 q * t := Nat.le_mul_of_pos_left t hd_pos
    omega
  have hq_ndvd_t : ¬ (q ∣ t) := fun h => by
    have := Nat.le_of_dvd ht_pos h
    omega
  set c := wieferichQuot q
  have hmod : ((2 ^ (q - 1) : ℕ) : ℤ) ≡ (1 + (t : ℤ) * (c : ℤ) * (q : ℤ))
      [ZMOD ((q ^ 2 : ℕ) : ℤ)] := by
    have hpow : 2 ^ (q - 1) = (1 + q * c) ^ t := by
      rw [ht, pow_mul, two_pow_ord2_eq]
    rw [hpow]
    exact one_add_mul_pow_mod_sq q c t
  have hsub_mod := hmod.sub_right 1
  have hge1 : 1 ≤ 2 ^ (q - 1) := Nat.one_le_pow _ _ (by decide)
  have hcast_sub : ((2 ^ (q - 1) - 1 : ℕ) : ℤ) = ((2 ^ (q - 1) : ℕ) : ℤ) - 1 := by
    rw [Nat.cast_sub hge1]; push_cast; rfl
  have hdvd_iff_tc : q ^ 2 ∣ (2 ^ (q - 1) - 1) ↔ q ∣ (t * c) := by
    have h1 : q ^ 2 ∣ (2 ^ (q - 1) - 1) ↔
        ((q ^ 2 : ℕ) : ℤ) ∣ ((2 ^ (q - 1) - 1 : ℕ) : ℤ) := by exact_mod_cast Iff.rfl
    rw [h1, hcast_sub]
    have h2 : ((q ^ 2 : ℕ) : ℤ) ∣ (((2 ^ (q - 1) : ℕ) : ℤ) - 1) ↔
        ((q ^ 2 : ℕ) : ℤ) ∣ ((t : ℤ) * (c : ℤ) * (q : ℤ)) := by
      rw [Int.modEq_iff_dvd] at hsub_mod
      have hsimpl : 1 + (t : ℤ) * (c : ℤ) * (q : ℤ) - 1 = (t : ℤ) * (c : ℤ) * (q : ℤ) := by ring
      rw [hsimpl] at hsub_mod
      constructor <;> intro h
      · have := dvd_add h hsub_mod
        rwa [show (((2 ^ (q - 1) : ℕ) : ℤ) - 1) +
            ((t : ℤ) * (c : ℤ) * (q : ℤ) - (((2 ^ (q - 1) : ℕ) : ℤ) - 1)) =
            (t : ℤ) * (c : ℤ) * (q : ℤ) by ring] at this
      · have := dvd_sub h hsub_mod
        rwa [show (t : ℤ) * (c : ℤ) * (q : ℤ) -
            ((t : ℤ) * (c : ℤ) * (q : ℤ) - (((2 ^ (q - 1) : ℕ) : ℤ) - 1)) =
            ((2 ^ (q - 1) : ℕ) : ℤ) - 1 by ring] at this
    rw [h2]
    have hpow2 : ((q ^ 2 : ℕ) : ℤ) = ((q : ℤ) * (q : ℤ)) := by push_cast; ring
    rw [hpow2]
    have hqne : (q : ℤ) ≠ 0 := by omega
    constructor
    · intro h
      rcases h with ⟨m, hm⟩
      have hmul : (t : ℤ) * (c : ℤ) = (q : ℤ) * m := by
        apply mul_right_cancel₀ hqne
        linarith
      have hd_int : (q : ℤ) ∣ ((t * c : ℕ) : ℤ) := by
        push_cast
        exact ⟨m, hmul⟩
      exact Int.ofNat_dvd.mp hd_int
    · intro h
      rcases h with ⟨m, hm⟩
      refine ⟨(m : ℤ), ?_⟩
      have hm' : (t : ℤ) * (c : ℤ) = (q : ℤ) * (m : ℤ) := by exact_mod_cast hm
      calc
        (t : ℤ) * (c : ℤ) * (q : ℤ) = ((q : ℤ) * (m : ℤ)) * (q : ℤ) := by rw [hm']
        _ = (q : ℤ) * (q : ℤ) * (m : ℤ) := by ring
  rw [hdvd_iff_tc, hp.dvd_mul]
  have hncop_iff : ¬ Nat.Coprime c q ↔ q ∣ c := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, not_not]
  rw [hncop_iff]
  exact ⟨fun h => Or.inr h, fun h => h.resolve_left hq_ndvd_t⟩

/-! ============================================================================================
## SECTION 5 — CONCRETE KERNEL-CHECKED INSTANCES (`q = 3, 21, 1093, 3511`)
============================================================================================ -/

private lemma ord2_three : ord2 3 = 2 := by
  rw [ord2, orderOf_eq_iff (by decide : 0 < 2)]
  refine ⟨by decide, fun m hm hlt => ?_⟩
  have hm1 : m = 1 := by omega
  subst hm1
  decide

private lemma wieferichQuot_three : wieferichQuot 3 = 1 := by
  rw [wieferichQuot, ord2_three]
  decide

private lemma ord2_21 : ord2 21 = 6 := by
  rw [ord2, orderOf_eq_iff (by decide : 0 < 6)]
  refine ⟨by decide, fun m hm hlt => ?_⟩
  have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

private lemma wieferichQuot_21 : wieferichQuot 21 = 3 := by
  rw [wieferichQuot, ord2_21]
  decide

private lemma zmod_pow_sq {M a b : ℕ} {v : ZMod M} (h : (2 : ZMod M) ^ a = v)
    (h2 : b = a * 2) : (2 : ZMod M) ^ b = v ^ 2 := by
  rw [h2, pow_mul, h]

private lemma two_pow_1092_mod_1093_sq : (2 : ZMod (1093 ^ 2)) ^ 1092 = 1 := by
  have h4 : (2 : ZMod (1093 ^ 2)) ^ 4 = 16 := by decide
  have h16 : (2 : ZMod (1093 ^ 2)) ^ 16 = 65536 := by decide
  have h32 : (2 : ZMod (1093 ^ 2)) ^ 32 = 204141 := by
    rw [zmod_pow_sq h16 rfl]; decide
  have h64 : (2 : ZMod (1093 ^ 2)) ^ 64 = 606814 := by
    rw [zmod_pow_sq h32 rfl]; decide
  have h128 : (2 : ZMod (1093 ^ 2)) ^ 128 = 153273 := by
    rw [zmod_pow_sq h64 rfl]; decide
  have h256 : (2 : ZMod (1093 ^ 2)) ^ 256 = 1034593 := by
    rw [zmod_pow_sq h128 rfl]; decide
  have h512 : (2 : ZMod (1093 ^ 2)) ^ 512 = 1064629 := by
    rw [zmod_pow_sq h256 rfl]; decide
  have h1024 : (2 : ZMod (1093 ^ 2)) ^ 1024 = 917050 := by
    rw [zmod_pow_sq h512 rfl]; decide
  have hexp : (2 : ZMod (1093 ^ 2)) ^ 1092 =
      (2 : ZMod (1093 ^ 2)) ^ 1024 * (2 : ZMod (1093 ^ 2)) ^ 64 * (2 : ZMod (1093 ^ 2)) ^ 4 := by
    rw [← pow_add, ← pow_add]
  rw [hexp, h1024, h64, h4]
  decide

private lemma ord2_1093 : ord2 1093 = 364 := by
  have h4 : (2 : ZMod 1093) ^ 4 = 16 := by decide
  have h8 : (2 : ZMod 1093) ^ 8 = 256 := by decide
  have h16 : (2 : ZMod 1093) ^ 16 = 1049 := by decide
  have h32 : (2 : ZMod 1093) ^ 32 = 843 := by
    rw [zmod_pow_sq h16 rfl]; decide
  have h64 : (2 : ZMod 1093) ^ 64 = 199 := by
    rw [zmod_pow_sq h32 rfl]; decide
  have h128 : (2 : ZMod 1093) ^ 128 = 253 := by
    rw [zmod_pow_sq h64 rfl]; decide
  have h256 : (2 : ZMod 1093) ^ 256 = 615 := by
    rw [zmod_pow_sq h128 rfl]; decide
  have h364 : (2 : ZMod 1093) ^ 364 = 1 := by
    have hexp : (2 : ZMod 1093) ^ 364 =
        (2 : ZMod 1093) ^ 256 * (2 : ZMod 1093) ^ 64 * (2 : ZMod 1093) ^ 32 *
        (2 : ZMod 1093) ^ 8 * (2 : ZMod 1093) ^ 4 := by
      simp only [← pow_add]
    rw [hexp, h256, h64, h32, h8, h4]
    decide
  have hdvd : ord2 1093 ∣ 364 := orderOf_dvd_of_pow_eq_one h364
  have h182 : (2 : ZMod 1093) ^ 182 ≠ 1 := by
    have h6 : (2 : ZMod 1093) ^ 6 = 64 := by decide
    have hexp : (2 : ZMod 1093) ^ 182 =
        (2 : ZMod 1093) ^ 128 * (2 : ZMod 1093) ^ 32 * (2 : ZMod 1093) ^ 16 * (2 : ZMod 1093) ^ 6 := by
      simp only [← pow_add]
    rw [hexp, h128, h32, h16, h6]
    decide
  have h52 : (2 : ZMod 1093) ^ 52 ≠ 1 := by
    have hexp : (2 : ZMod 1093) ^ 52 =
        (2 : ZMod 1093) ^ 32 * (2 : ZMod 1093) ^ 16 * (2 : ZMod 1093) ^ 4 := by
      simp only [← pow_add]
    rw [hexp, h32, h16, h4]
    decide
  have h28 : (2 : ZMod 1093) ^ 28 ≠ 1 := by
    have h12 : (2 : ZMod 1093) ^ 12 = 4096 := by decide
    have hexp : (2 : ZMod 1093) ^ 28 = (2 : ZMod 1093) ^ 16 * (2 : ZMod 1093) ^ 12 := by
      rw [← pow_add]
    rw [hexp, h16, h12]
    decide
  rcases hdvd with ⟨k, hk⟩
  by_contra hne
  have hk_ne1 : k ≠ 1 := fun h1 => hne (by rw [h1, mul_one] at hk; exact hk.symm)
  have hk_dvd : k ∣ 364 := ⟨ord2 1093, by linarith⟩
  have hp_k := Nat.minFac_prime hk_ne1
  have hp_364 : k.minFac ∣ 364 := dvd_trans (Nat.minFac_dvd k) hk_dvd
  have hcases : k.minFac = 2 ∨ k.minFac = 7 ∨ k.minFac = 13 := by
    have hfac : k.minFac ∣ 2 ^ 2 * (7 * 13) := by simpa using hp_364
    rcases hp_k.dvd_mul.mp hfac with h2p | h713
    · left
      exact (Nat.dvd_prime Nat.prime_two).mp (hp_k.dvd_of_dvd_pow h2p) |>.resolve_left hp_k.ne_one
    · rcases hp_k.dvd_mul.mp h713 with h7 | h13
      · right; left
        exact (Nat.dvd_prime (by norm_num)).mp h7 |>.resolve_left hp_k.ne_one
      · right; right
        exact (Nat.dvd_prime (by norm_num)).mp h13 |>.resolve_left hp_k.ne_one
  rcases Nat.minFac_dvd k with ⟨r, hr⟩
  rcases hcases with h2 | h7 | h13
  · rw [h2] at hr
    have hdiv : ord2 1093 ∣ 182 := ⟨r, by nlinarith⟩
    exact h182 (orderOf_dvd_iff_pow_eq_one.mp hdiv)
  · rw [h7] at hr
    have hdiv : ord2 1093 ∣ 52 := ⟨r, by nlinarith⟩
    exact h52 (orderOf_dvd_iff_pow_eq_one.mp hdiv)
  · rw [h13] at hr
    have hdiv : ord2 1093 ∣ 28 := ⟨r, by nlinarith⟩
    exact h28 (orderOf_dvd_iff_pow_eq_one.mp hdiv)

private lemma two_pow_3510_mod_3511_sq : (2 : ZMod (3511 ^ 2)) ^ 3510 = 1 := by
  have h6 : (2 : ZMod (3511 ^ 2)) ^ 6 = 64 := by decide
  have h16 : (2 : ZMod (3511 ^ 2)) ^ 16 = 65536 := by decide
  have h32 : (2 : ZMod (3511 ^ 2)) ^ 32 = 5129188 := by
    rw [zmod_pow_sq h16 rfl]; decide
  have h64 : (2 : ZMod (3511 ^ 2)) ^ 64 = 3246902 := by
    rw [zmod_pow_sq h32 rfl]; decide
  have h128 : (2 : ZMod (3511 ^ 2)) ^ 128 = 9157347 := by
    rw [zmod_pow_sq h64 rfl]; decide
  have h256 : (2 : ZMod (3511 ^ 2)) ^ 256 = 697606 := by
    rw [zmod_pow_sq h128 rfl]; decide
  have h512 : (2 : ZMod (3511 ^ 2)) ^ 512 = 4048398 := by
    rw [zmod_pow_sq h256 rfl]; decide
  have h1024 : (2 : ZMod (3511 ^ 2)) ^ 1024 = 2640854 := by
    rw [zmod_pow_sq h512 rfl]; decide
  have h2048 : (2 : ZMod (3511 ^ 2)) ^ 2048 = 4162203 := by
    rw [zmod_pow_sq h1024 rfl]; decide
  have hexp : (2 : ZMod (3511 ^ 2)) ^ 3510 =
      (2 : ZMod (3511 ^ 2)) ^ 2048 * (2 : ZMod (3511 ^ 2)) ^ 1024 *
      (2 : ZMod (3511 ^ 2)) ^ 256 * (2 : ZMod (3511 ^ 2)) ^ 128 *
      (2 : ZMod (3511 ^ 2)) ^ 32 * (2 : ZMod (3511 ^ 2)) ^ 16 * (2 : ZMod (3511 ^ 2)) ^ 6 := by
    simp only [← pow_add]
  rw [hexp, h2048, h1024, h256, h128, h32, h16, h6]
  decide

private lemma ord2_3511 : ord2 3511 = 1755 := by
  have h16 : (2 : ZMod 3511) ^ 16 = 2338 := by decide
  have h32 : (2 : ZMod 3511) ^ 32 = 3128 := by
    rw [zmod_pow_sq h16 rfl]; decide
  have h64 : (2 : ZMod 3511) ^ 64 = 2738 := by
    rw [zmod_pow_sq h32 rfl]; decide
  have h128 : (2 : ZMod 3511) ^ 128 = 659 := by
    rw [zmod_pow_sq h64 rfl]; decide
  have h256 : (2 : ZMod 3511) ^ 256 = 2428 := by
    rw [zmod_pow_sq h128 rfl]; decide
  have h512 : (2 : ZMod 3511) ^ 512 = 215 := by
    rw [zmod_pow_sq h256 rfl]; decide
  have h1024 : (2 : ZMod 3511) ^ 1024 = 582 := by
    rw [zmod_pow_sq h512 rfl]; decide
  have h1755 : (2 : ZMod 3511) ^ 1755 = 1 := by
    have h11 : (2 : ZMod 3511) ^ 11 = 2048 := by decide
    have hexp : (2 : ZMod 3511) ^ 1755 =
        (2 : ZMod 3511) ^ 1024 * (2 : ZMod 3511) ^ 512 * (2 : ZMod 3511) ^ 128 *
        (2 : ZMod 3511) ^ 64 * (2 : ZMod 3511) ^ 16 * (2 : ZMod 3511) ^ 11 := by
      simp only [← pow_add]
    rw [hexp, h1024, h512, h128, h64, h16, h11]
    decide
  have h585 : (2 : ZMod 3511) ^ 585 ≠ 1 := by
    have h9 : (2 : ZMod 3511) ^ 9 = 512 := by decide
    have hexp : (2 : ZMod 3511) ^ 585 =
        (2 : ZMod 3511) ^ 512 * (2 : ZMod 3511) ^ 64 * (2 : ZMod 3511) ^ 9 := by
      simp only [← pow_add]
    rw [hexp, h512, h64, h9]
    decide
  have h351 : (2 : ZMod 3511) ^ 351 ≠ 1 := by
    have h15 : (2 : ZMod 3511) ^ 15 = 32768 := by decide
    have hexp : (2 : ZMod 3511) ^ 351 =
        (2 : ZMod 3511) ^ 256 * (2 : ZMod 3511) ^ 64 * (2 : ZMod 3511) ^ 16 * (2 : ZMod 3511) ^ 15 := by
      simp only [← pow_add]
    rw [hexp, h256, h64, h16, h15]
    decide
  have h135 : (2 : ZMod 3511) ^ 135 ≠ 1 := by
    have h7 : (2 : ZMod 3511) ^ 7 = 128 := by decide
    have hexp : (2 : ZMod 3511) ^ 135 = (2 : ZMod 3511) ^ 128 * (2 : ZMod 3511) ^ 7 := by
      rw [← pow_add]
    rw [hexp, h128, h7]
    decide
  have hdvd : ord2 3511 ∣ 1755 := orderOf_dvd_of_pow_eq_one h1755
  rcases hdvd with ⟨k, hk⟩
  by_contra hne
  have hk_ne1 : k ≠ 1 := fun h1 => hne (by rw [h1, mul_one] at hk; exact hk.symm)
  have hk_dvd : k ∣ 1755 := ⟨ord2 3511, by linarith⟩
  have hp_k := Nat.minFac_prime hk_ne1
  have hp_1755 : k.minFac ∣ 1755 := dvd_trans (Nat.minFac_dvd k) hk_dvd
  have hcases : k.minFac = 3 ∨ k.minFac = 5 ∨ k.minFac = 13 := by
    have hfac : k.minFac ∣ 3 ^ 3 * (5 * 13) := by simpa using hp_1755
    rcases hp_k.dvd_mul.mp hfac with h3p | h513
    · left
      exact (Nat.dvd_prime (by norm_num)).mp (hp_k.dvd_of_dvd_pow h3p) |>.resolve_left hp_k.ne_one
    · rcases hp_k.dvd_mul.mp h513 with h5 | h13
      · right; left
        exact (Nat.dvd_prime (by norm_num)).mp h5 |>.resolve_left hp_k.ne_one
      · right; right
        exact (Nat.dvd_prime (by norm_num)).mp h13 |>.resolve_left hp_k.ne_one
  rcases Nat.minFac_dvd k with ⟨r, hr⟩
  rcases hcases with h3 | h5 | h13
  · rw [h3] at hr
    have hdiv : ord2 3511 ∣ 585 := ⟨r, by nlinarith⟩
    exact h585 (orderOf_dvd_iff_pow_eq_one.mp hdiv)
  · rw [h5] at hr
    have hdiv : ord2 3511 ∣ 351 := ⟨r, by nlinarith⟩
    exact h351 (orderOf_dvd_iff_pow_eq_one.mp hdiv)
  · rw [h13] at hr
    have hdiv : ord2 3511 ∣ 135 := ⟨r, by nlinarith⟩
    exact h135 (orderOf_dvd_iff_pow_eq_one.mp hdiv)

/-! ============================================================================================
## SECTION 6 — HEADLINE PUBLIC THEOREMS
============================================================================================ -/

/-- **Headline Theorem 1 (Comparator Bridge directly onto frozen `Collatz.iter` at `q = 3`):**
For every depth `n : ℕ`, `preTreeLevel 3 8 n` consists of `preTreeCount 3 8 n` pairwise distinct
natural numbers `m ≥ 3`, EVERY one of which reaches `1` under frozen `Collatz.iter`; moreover,
`(preTreeLevel 3 8 (6 * k)).length ≥ 3 ^ k` unconditionally for all `k : ℕ`. -/
theorem theorem_collatz_iter_preimage_tree_bridge :
    (∀ n : ℕ, (preTreeLevel 3 8 n).Nodup) ∧
    (∀ n : ℕ, (preTreeLevel 3 8 n).length = preTreeCount 3 8 n) ∧
    (∀ n m : ℕ, m ∈ preTreeLevel 3 8 n → 3 ≤ m ∧ ∃ k : ℕ, Collatz.iter k m = 1) ∧
    (∀ k : ℕ, 3 ^ k ≤ (preTreeLevel 3 8 (6 * k)).length) := by
  refine ⟨fun n => preTreeLevel_nodup (by decide),
    fun n => preTreeLevel_length_eq_preTreeCount (by decide),
    fun n m hm => ⟨preTreeLevel_three_ge_three (by decide) hm,
      compStepQ_three_iter_reach_one (preTreeLevel_compStepQ_iter (by decide) hm)
        eight_reaches_one⟩,
    fun k => ?_⟩
  rw [preTreeLevel_length_eq_preTreeCount (by decide)]
  have h8_act : inActiveSubgroup 3 (8 : ℤ) := ⟨3, by decide⟩
  have hcop3 : Nat.Coprime (wieferichQuot 3) 3 := by
    rw [wieferichQuot_three]
    decide
  have hbranch := theorem_non_wieferich_exponential_branching (q := 3) (by decide) (by decide) hcop3 k 8 h8_act
  rw [ord2_three] at hbranch
  have h6k : k * (3 * 2) = 6 * k := by ring
  rw [h6k] at hbranch
  exact le_trans hbranch (actTreeCount_le_preTreeCount 3 8 (6 * k))

/-- **Headline Theorem 2 (The Wieferich–Artin Collapse Theorem — Exact `iff` Dichotomy &
    Certified Prime/Composite Instances `q = 21, 1093, 3511`):**
For every odd `q ≥ 3`:
1. If `Nat.Coprime (wieferichQuot q) q`, then every `x ∈ A_q` has exponential backward-tree growth
   `preTreeCount q x (k * (q * ord2 q)) ≥ actTreeCount q x (k * (q * ord2 q)) ≥ (1 + ord2 q) ^ k`.
2. If `¬ Nat.Coprime (wieferichQuot q) q`, then `T_q^{pre}(1)` collapses to an exact linear comb:
   `preTreeCount q 1 n = 1 + n / ord2 q` and `actTreeCount q 1 n = 1` for all `n : ℕ`.
3. For every odd prime `q`, collapse occurs iff `q` is a Wieferich prime (`q ^ 2 ∣ 2^(q - 1) - 1`).
4. Certified unconditional collapses:
   - Composite `q = 21`: `∀ n, preTreeCount 21 1 n = 1 + n / 6 ∧ actTreeCount 21 1 n = 1`.
   - Wieferich prime `q = 1093`: `∀ n, preTreeCount 1093 1 n = 1 + n / 364 ∧ actTreeCount 1093 1 n = 1`.
   - Wieferich prime `q = 3511`: `∀ n, preTreeCount 3511 1 n = 1 + n / 1755 ∧ actTreeCount 3511 1 n = 1`. -/
theorem theorem_wieferich_artin_collapse :
    (∀ q : ℕ, 3 ≤ q → q % 2 = 1 → Nat.Coprime (wieferichQuot q) q →
      ∀ k : ℕ, ∀ x : ℤ, inActiveSubgroup q x →
        (1 + ord2 q) ^ k ≤ actTreeCount q x (k * (q * ord2 q)) ∧
        actTreeCount q x (k * (q * ord2 q)) ≤ preTreeCount q x (k * (q * ord2 q))) ∧
    (∀ q : ℕ, 3 ≤ q → q % 2 = 1 → ¬ Nat.Coprime (wieferichQuot q) q →
      ∀ n : ℕ, preTreeCount q 1 n = 1 + n / ord2 q ∧ actTreeCount q 1 n = 1) ∧
    (∀ q : ℕ, Nat.Prime q → q % 2 = 1 →
      (¬ Nat.Coprime (wieferichQuot q) q ↔ q ^ 2 ∣ (2 ^ (q - 1) - 1))) ∧
    (∀ n : ℕ, preTreeCount 21 1 n = 1 + n / 6 ∧ actTreeCount 21 1 n = 1) ∧
    (∀ n : ℕ, preTreeCount 1093 1 n = 1 + n / 364 ∧ actTreeCount 1093 1 n = 1) ∧
    (∀ n : ℕ, preTreeCount 3511 1 n = 1 + n / 1755 ∧ actTreeCount 3511 1 n = 1) := by
  refine ⟨fun q hq hqo hcop k x hx =>
      ⟨theorem_non_wieferich_exponential_branching hq hqo hcop k x hx,
       actTreeCount_le_preTreeCount q x _⟩,
    fun q hq hqo hncop n =>
      ⟨(theorem_wieferich_linear_comb_collapse hq hqo hncop).1 n,
       (theorem_wieferich_linear_comb_collapse hq hqo hncop).2 n⟩,
    fun q hp hqo => theorem_prime_wieferich_iff hp hqo,
    ?_, ?_, ?_⟩
  · have hncop21 : ¬ Nat.Coprime (wieferichQuot 21) 21 := by
      rw [wieferichQuot_21]; decide
    have h21 := theorem_wieferich_linear_comb_collapse (q := 21) (by decide) (by decide) hncop21
    rw [ord2_21] at h21
    exact fun n => ⟨h21.1 n, h21.2 n⟩
  · have hdvd_of_zmod : ∀ {M e : ℕ}, (2 : ZMod M) ^ e = 1 → M ∣ (2 ^ e - 1) := by
      intro M e h
      have hge1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      have hz : ((2 ^ e - 1 : ℕ) : ZMod M) = 0 := by
        rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, h, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hp1093 : Nat.Prime 1093 := by norm_num
    have hdvd1093 : 1093 ^ 2 ∣ (2 ^ (1093 - 1) - 1) :=
      hdvd_of_zmod two_pow_1092_mod_1093_sq
    have hncop1093 : ¬ Nat.Coprime (wieferichQuot 1093) 1093 :=
      (theorem_prime_wieferich_iff hp1093 (by decide)).mpr hdvd1093
    have h1093 := theorem_wieferich_linear_comb_collapse (q := 1093) (by decide) (by decide) hncop1093
    rw [ord2_1093] at h1093
    exact fun n => ⟨h1093.1 n, h1093.2 n⟩
  · have hdvd_of_zmod : ∀ {M e : ℕ}, (2 : ZMod M) ^ e = 1 → M ∣ (2 ^ e - 1) := by
      intro M e h
      have hge1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      have hz : ((2 ^ e - 1 : ℕ) : ZMod M) = 0 := by
        rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, h, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hp3511 : Nat.Prime 3511 := by norm_num
    have hdvd3511 : 3511 ^ 2 ∣ (2 ^ (3511 - 1) - 1) :=
      hdvd_of_zmod two_pow_3510_mod_3511_sq
    have hncop3511 : ¬ Nat.Coprime (wieferichQuot 3511) 3511 :=
      (theorem_prime_wieferich_iff hp3511 (by decide)).mpr hdvd3511
    have h3511 := theorem_wieferich_linear_comb_collapse (q := 3511) (by decide) (by decide) hncop3511
    rw [ord2_3511] at h3511
    exact fun n => ⟨h3511.1 n, h3511.2 n⟩

end Collatz.Wave293.WieferichArtinCollapse

#print axioms Collatz.Wave293.WieferichArtinCollapse.theorem_dead_coset_dichotomy
#print axioms Collatz.Wave293.WieferichArtinCollapse.theorem_universal_q_adic_adjoint_duality
#print axioms Collatz.Wave293.WieferichArtinCollapse.theorem_q_adic_lipschitz_contraction
#print axioms Collatz.Wave293.WieferichArtinCollapse.theorem_universal_q_adic_tree_walk_duality_and_contraction
#print axioms Collatz.Wave293.WieferichArtinCollapse.theorem_non_wieferich_exponential_branching
#print axioms Collatz.Wave293.WieferichArtinCollapse.theorem_wieferich_linear_comb_collapse
#print axioms Collatz.Wave293.WieferichArtinCollapse.theorem_prime_wieferich_iff
#print axioms Collatz.Wave293.WieferichArtinCollapse.theorem_collatz_iter_preimage_tree_bridge
#print axioms Collatz.Wave293.WieferichArtinCollapse.theorem_wieferich_artin_collapse
