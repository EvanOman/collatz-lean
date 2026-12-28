import Collatz.Statement
import Collatz.Wave275.ZeroAxiomAllHorizonE1LMixingAndFME
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wave 298, Module 1: Baker-Free First-Passage Inequality (`BT-1`), Sharp `K ≥ 42` Reduction to
# Frozen `Collatz.Conjecture`, `(A) ∧ (B')` Decomposition, Sign Dichotomy, & Criterion E

This module formalizes `baker-transcendence` Wave BT-1 (audited independently by
`proof-architect-referee` and `adversarial-falsifier`) directly against the frozen target
`Collatz.Conjecture` in `Collatz/Statement.lean` and the repository's `Collatz.Wave275` Terras
exceedance objects (`T_comp`, `terrasVec`, `E1_set`, `E1_coeff`):

1. **`theorem_BT1_lemma1_first_passage_sharp_carry`**:
   For odd `m ≥ 1` with minimal coefficient stopping time `t = σ_c(m) ≥ 1` and `K = k_t(m)`:
   `2 ≤ t`, `1 ≤ K`, `2 ^ (t - 1) < 3 ^ K < 2 ^ t` (`t = validTime K`), sharp carry bound
   `0 < c` and `3 * c ≤ K * 3 ^ K` (improving Wave 280's `t` to `K`), and whenever `m ≤ T_comp^[t] m`,
   both `3 * m * (2 ^ t - 3 ^ K) ≤ K * 3 ^ K` (`m ≤ R(t)`) and `3 * (T_comp^[t] m - m) < K`
   (`0 ≤ T^t(m) - m < K / 3`).
2. **`theorem_BT1_finite_check_K_le_41_and_m_le_1185`**:
   Pure-kernel `decide` certification that:
   - for every `1 ≤ K ≤ 41`, `K * 3 ^ K < 3 * 1186 * (2 ^ validTime K - 3 ^ K)`
     (`max_{1 ≤ K ≤ 41} ⌊R(t(K))⌋ = 1185`, attained at `K = 41, t = 65`), and
   - every `1 ≤ m ≤ 1185` reaches `1` under frozen `Collatz.iter`.
3. **`theorem_BT1_theoremA_baker_free_K42_implies_collatz_conjecture`**:
   General parametric Baker-free reduction `(∀ K ≥ K₀, H*(K)) → Collatz.Conjecture` (given the
   matching finite reachability check up to `M₀`), instantiated at `(K₀, M₀) = (42, 1185)`:
   `(∀ K ≥ 42, HStar K) → Collatz.Conjecture` with **no** Baker/Rhin–Wu linear-form input and
   upgrading Wave 280's `NoDivergence ∧ FinitelyManyCycles` to the full frozen `Collatz.Conjecture`.
4. **`theorem_BT1_theoremD_conjecture_iff_decomposition`**:
   Exact equivalence on frozen `Collatz.Conjecture`:
   `Collatz.Conjecture ↔ (∀ m ≥ 1, HasFiniteCoeffTime m) ∧ (∀ m ≥ 2, IsFutureMin m → ¬ HasFiniteCoeffTime m)`.
5. **`theorem_BT1_propE_sign_dichotomy_and_propF_criterionE`**:
   - **Proposition E (Sign Dichotomy for `3x + d`, `d` odd):** for `d > 0`, every future minimum with
     finite `σ_c` satisfies `3 * m * (2 ^ t - 3 ^ K) ≤ d * K * 3 ^ K`; for `d < 0`, NO future minimum
     `m ≥ 1` has finite `σ_c` (putting the entire `3x - 1` obstruction in `(A)`).
   - **Proposition F (Criterion E for first-passage prefixes):** equal length-`a` parity blocks at
     `0 ≤ s < u < σ_c(m)` force either `T_comp^[s] m = T_comp^[u] m` or
     `2 ^ a < (m + K_u / 3) * max (3^{K_s} / 2^s) (3^{K_u} / 2^u)`.

**Honest scope note:** `Collatz.Conjecture` remains **OPEN**. Every sufficient condition formalized
here (`∀ K ≥ 42, HStar K`, `(A) ∧ (B')`) is conditional and at least as hard as `Collatz.Conjecture`.
-/

set_option maxHeartbeats 600000

namespace Collatz.Wave298.BakerFreeFirstPassageAndConjectureReduction

open Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN
open Collatz.Wave269
open Collatz.Wave275
open scoped Classical

/-! ============================================================================================
## SECTION 1 — CORE DEFINITIONS & EXACT TERRAS / BITLENGTH INFRASTRUCTURE
============================================================================================ -/

/-- Valid first-passage time `t(K) = bitlength(3^K)`, the unique `t ≥ 1` with `2^(t-1) < 3^K < 2^t`. -/
def validTime (K : ℕ) : ℕ :=
  Nat.log 2 (3 ^ K) + 1

/-- Baker-free first-passage hypothesis `H*(K)` at valid time `t = validTime K`:
`3 * x * (2^t - 3^K) > K * 3^K` for every positive `x ∈ E1_coeff (t - 1)`. -/
def HStar (K : ℕ) : Prop :=
  ∀ x ∈ E1_coeff (validTime K - 1), 1 ≤ x → K * 3 ^ K < 3 * x * (2 ^ validTime K - 3 ^ K)

/-- `m ≥ 1` has finite coefficient stopping time `σ_c(m) < ∞`. -/
def HasFiniteCoeffTime (m : ℕ) : Prop :=
  ∃ t : ℕ, 1 ≤ t ∧ 3 ^ countTrue (terrasVec t m) < 2 ^ t

/-- `m ≥ 1` is a future minimum of the compressed Collatz map `T_comp`. -/
def IsFutureMin (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ i : ℕ, m ≤ T_comp^[i] m

/-- Generalized compressed `3x + d` map on `ℤ` (`d` odd). -/
def T_comp_d (d : ℤ) (x : ℤ) : ℤ :=
  if x % 2 = 0 then x / 2 else (3 * x + d) / 2

/-- Length-`L` parity vector of `x : ℤ` under `T_comp_d d`. -/
def terrasVecZ (d : ℤ) (L : ℕ) (x : ℤ) : Fin L → Bool :=
  fun i => decide ((T_comp_d d)^[i.val] x % 2 ≠ 0)

private lemma three_pow_odd (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

private lemma two_pow_even {k : ℕ} (hk : 1 ≤ k) : 2 ^ k % 2 = 0 := by
  cases k with
  | zero => omega
  | succ j => rw [pow_succ]; omega

private lemma validTime_spec {K : ℕ} (hK : 1 ≤ K) :
    2 ≤ validTime K ∧ 2 ^ (validTime K - 1) < 3 ^ K ∧ 3 ^ K < 2 ^ validTime K := by
  have h3ge2 : 2 ≤ 3 ^ K := by
    calc 2 ≤ 3 ^ 1 := by norm_num
      _ ≤ 3 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have hlog_ge1 : 1 ≤ Nat.log 2 (3 ^ K) :=
    (Nat.le_log_iff_pow_le (by norm_num : 1 < 2) (by omega)).mpr (by simpa using h3ge2)
  have hle : 2 ^ Nat.log 2 (3 ^ K) ≤ 3 ^ K := Nat.pow_log_le_self 2 (by positivity)
  have hne : 2 ^ Nat.log 2 (3 ^ K) ≠ 3 ^ K := by
    intro heq
    have he := two_pow_even hlog_ge1
    have ho := three_pow_odd K
    omega
  have hlt : 3 ^ K < 2 ^ (Nat.log 2 (3 ^ K) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (3 ^ K)
  refine ⟨by dsimp only [validTime]; omega, ?_, hlt⟩
  have hsub : validTime K - 1 = Nat.log 2 (3 ^ K) := by dsimp only [validTime]; omega
  rw [hsub]
  omega

private lemma validTime_unique {K t : ℕ} (_hK : 1 ≤ K) (ht : 1 ≤ t)
    (hlo : 2 ^ (t - 1) < 3 ^ K) (hhi : 3 ^ K < 2 ^ t) :
    t = validTime K := by
  have hlog : Nat.log 2 (3 ^ K) = t - 1 := by
    rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by positivity⟩)]
    refine ⟨hlo.le, ?_⟩
    have : t - 1 + 1 = t := by omega
    rw [this]
    exact hhi
  dsimp only [validTime]
  omega

private lemma collatz_iter_add (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => rw [Nat.add_right_comm, Collatz.iter, Collatz.iter, ih]

private def embedIdx (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => embedIdx n t + (if (T_comp^[t] n) % 2 = 0 then 1 else 2)

private lemma collatz_iter_embedIdx (n t : ℕ) :
    Collatz.iter (embedIdx n t) n = T_comp^[t] n := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [embedIdx, collatz_iter_add, ih, Function.iterate_succ_apply']
    set y := T_comp^[t] n
    by_cases hy : y % 2 = 0
    · simp [T_comp, Collatz.iter, Collatz.step, hy]
    · have h3y : (3 * y + 1) % 2 = 0 := by omega
      simp [T_comp, Collatz.iter, Collatz.step, hy, h3y]

/-- Every odd value hit by `Collatz.iter k n` is also hit by `T_comp^[t] n`. -/
private lemma exists_Tcomp_of_collatz_iter_odd {n k : ℕ} (hodd : Collatz.iter k n % 2 = 1) :
    ∃ t : ℕ, T_comp^[t] n = Collatz.iter k n := by
  induction k using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    cases k with
    | zero => exact ⟨0, rfl⟩
    | succ k' =>
      by_cases hn : n % 2 = 0
      · have hstep : Collatz.step n = T_comp n := by simp [Collatz.step, T_comp, hn]
        have hEq : Collatz.iter (k' + 1) n = Collatz.iter k' (T_comp n) := by
          rw [Collatz.iter, hstep]
        rw [hEq] at hodd ⊢
        obtain ⟨t, ht⟩ := ih k' (by omega) hodd
        exact ⟨t + 1, by rw [Function.iterate_succ_apply, ht]⟩
      · cases k' with
        | zero =>
          have hstep_even : Collatz.iter (0 + 1) n % 2 = 0 := by
            simp only [Collatz.iter, Collatz.step, hn, ↓reduceIte]
            omega
          omega
        | succ k'' =>
          have h3n : (3 * n + 1) % 2 = 0 := by omega
          have hstep2 : Collatz.step (Collatz.step n) = T_comp n := by
            simp [Collatz.step, T_comp, hn, h3n]
          have hEq : Collatz.iter (k'' + 2) n = Collatz.iter k'' (T_comp n) := by
            rw [Collatz.iter, Collatz.iter, hstep2]
          rw [hEq] at hodd ⊢
          obtain ⟨t, ht⟩ := ih k'' (by omega) hodd
          exact ⟨t + 1, by rw [Function.iterate_succ_apply, ht]⟩

private lemma Tcomp_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ T_comp n := by
  unfold T_comp
  split_ifs <;> omega

private lemma Tcomp_iter_pos {n : ℕ} (hn : 1 ≤ n) (t : ℕ) : 1 ≤ T_comp^[t] n := by
  induction t with
  | zero => exact hn
  | succ t ih => rw [Function.iterate_succ_apply']; exact Tcomp_pos ih

private lemma countTruePrefix_eq_countTrue {L m s : ℕ} (hs : s ≤ L) :
    countTruePrefix (terrasVec L m) s = countTrue (terrasVec s m) := by
  unfold countTruePrefix countTrue
  refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2.1⟩) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
  · intro j₁ _ j₂ _ heq
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro k hk
    exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt, (Finset.mem_filter.mp hk).2⟩,
      Fin.ext rfl⟩

private lemma countTrue_terrasVec_mono {m s t : ℕ} (hst : s ≤ t) :
    countTrue (terrasVec s m) ≤ countTrue (terrasVec t m) := by
  rw [← countTruePrefix_eq_countTrue hst]
  unfold countTruePrefix countTrue
  exact Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩

private lemma terras_affine_identity_bt1 (L x : ℕ) :
    2 ^ L * T_comp^[L] x =
      3 ^ (countTrue (terrasVec L x)) * x + carryTerras (terrasVec L x) := by
  induction L with
  | zero =>
    simp only [pow_zero, Function.iterate_zero_apply, one_mul]
    have hc0 : countTrue (terrasVec 0 x) = 0 := by unfold countTrue; simp
    have hcar0 : carryTerras (terrasVec 0 x) = 0 := by unfold carryTerras; simp
    rw [hc0, hcar0, pow_zero, one_mul, add_zero]
  | succ L ih =>
    have hstep_it : T_comp^[L + 1] x = T_comp (T_comp^[L] x) := Function.iterate_succ_apply' T_comp L x
    set y := T_comp^[L] x
    have hpref_eq : ∀ i : Fin L, terrasVec (L + 1) x i.castSucc = terrasVec L x i := fun _ => rfl
    have hlast : terrasVec (L + 1) x (Fin.last L) = decide (y % 2 = 1) := rfl
    have hcnt_succ : countTrue (terrasVec (L + 1) x) =
        countTrue (terrasVec L x) + if y % 2 = 1 then 1 else 0 := by
      unfold countTrue
      have h1 : ∀ {n : ℕ} (f : Fin n → Bool),
          (Finset.univ.filter (fun i : Fin n => f i = true)).card =
          ∑ i : Fin n, if f i = true then 1 else 0 := fun f => by rw [Finset.sum_boole, Nat.cast_id]
      rw [h1, h1, Fin.sum_univ_castSucc]
      simp only [hpref_eq, hlast, decide_eq_true_eq]
    have hpref_lt : ∀ i : Fin L, countTruePrefix (terrasVec (L + 1) x) i.val =
        countTruePrefix (terrasVec L x) i.val := by
      intro i
      rw [countTruePrefix_eq_countTrue (by omega), countTruePrefix_eq_countTrue (by omega)]
    have hpref_L : countTruePrefix (terrasVec (L + 1) x) L = countTrue (terrasVec L x) :=
      countTruePrefix_eq_countTrue (by omega)
    have hcar_succ : carryTerras (terrasVec (L + 1) x) =
        if y % 2 = 1 then 3 * carryTerras (terrasVec L x) + 2 ^ L else carryTerras (terrasVec L x) := by
      unfold carryTerras
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, hpref_eq, hlast, decide_eq_true_eq, hpref_L]
      by_cases hy : y % 2 = 1
      · simp only [hy, ↓reduceIte, hcnt_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : terrasVec L x i = true
        · simp only [hi, ↓reduceIte, hpref_lt i]
          have hlt_cnt : countTruePrefix (terrasVec L x) i.val < countTrue (terrasVec L x) := by
            unfold countTruePrefix countTrue
            refine Finset.card_lt_card ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩, ?_⟩
            intro hsub
            have hi_mem : i ∈ Finset.univ.filter (fun j : Fin L => terrasVec L x j = true) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
            have := (Finset.mem_filter.mp (hsub hi_mem)).2.1
            omega
          have hexp : countTrue (terrasVec L x) - countTruePrefix (terrasVec L x) i.val =
              (countTrue (terrasVec L x) - 1 - countTruePrefix (terrasVec L x) i.val) + 1 := by omega
          rw [hexp, pow_succ']; ring
        · simp only [hi, Bool.false_eq_true, ↓reduceIte, mul_zero]
      · simp only [hy, ↓reduceIte, add_zero, hcnt_succ]
        refine Finset.sum_congr rfl fun i _ => by rw [hpref_lt i]
    rw [hstep_it, hcnt_succ, hcar_succ, pow_succ']
    by_cases hy : y % 2 = 1
    · have hy_ne0 : y % 2 ≠ 0 := by omega
      have hT : T_comp y = (3 * y + 1) / 2 := by unfold T_comp; simp only [hy_ne0, ↓reduceIte]
      have h2T : 2 * T_comp y = 3 * y + 1 := by rw [hT]; omega
      simp only [hy, ↓reduceIte]
      calc 2 * 2 ^ L * T_comp y = 2 ^ L * (2 * T_comp y) := by ring
        _ = 2 ^ L * (3 * y + 1) := by rw [h2T]
        _ = 3 * (2 ^ L * y) + 2 ^ L := by ring
        _ = 3 * (3 ^ countTrue (terrasVec L x) * x + carryTerras (terrasVec L x)) + 2 ^ L := by rw [ih]
        _ = 3 ^ (countTrue (terrasVec L x) + 1) * x + (3 * carryTerras (terrasVec L x) + 2 ^ L) := by
            rw [pow_succ]; ring
    · have hy0 : y % 2 = 0 := by omega
      have hT : T_comp y = y / 2 := by unfold T_comp; simp only [hy0, ↓reduceIte]
      have h2T : 2 * T_comp y = y := by rw [hT]; omega
      simp only [hy, ↓reduceIte, add_zero]
      calc 2 * 2 ^ L * T_comp y = 2 ^ L * (2 * T_comp y) := by ring
        _ = 2 ^ L * y := by rw [h2T]
        _ = 3 ^ countTrue (terrasVec L x) * x + carryTerras (terrasVec L x) := ih

private lemma terrasVec_mod_eq_bt1 : ∀ (L a b : ℕ), a % 2 ^ L = b % 2 ^ L → terrasVec L a = terrasVec L b := by
  intro L
  induction L with
  | zero => intro a b _; ext i; exact Fin.elim0 i
  | succ L ih =>
    intro a b hmod
    have hmod2 : a % 2 = b % 2 := by
      have h2 : 2 ∣ 2 ^ (L + 1) := dvd_pow_self 2 (by omega)
      rw [← Nat.mod_mod_of_dvd a h2, hmod, Nat.mod_mod_of_dvd b h2]
    have hstep_mod : T_comp a % 2 ^ L = T_comp b % 2 ^ L := by
      unfold T_comp
      have hdiv2 : ∀ n : ℕ, (n / 2) % 2 ^ L = (n % (2 * 2 ^ L)) / 2 := fun n => by
        rw [Nat.mod_mul_right_div_self]
      by_cases ha : a % 2 = 0
      · have hb : b % 2 = 0 := by omega
        simp only [ha, hb, ↓reduceIte]
        rw [pow_succ'] at hmod
        rw [hdiv2 a, hdiv2 b, hmod]
      · have hb : b % 2 ≠ 0 := by omega
        simp only [ha, hb, ↓reduceIte]
        rw [pow_succ'] at hmod
        rw [hdiv2 (3 * a + 1), hdiv2 (3 * b + 1)]
        have h3 : (3 * a + 1) % (2 * 2 ^ L) = (3 * b + 1) % (2 * 2 ^ L) := by
          rw [Nat.add_mod, Nat.mul_mod, hmod, ← Nat.mul_mod, ← Nat.add_mod]
        rw [h3]
    ext ⟨i, hi⟩
    cases i with
    | zero =>
      change decide (a % 2 = 1) = decide (b % 2 = 1)
      rw [hmod2]
    | succ j =>
      have hj := congrFun (ih (T_comp a) (T_comp b) hstep_mod) ⟨j, by omega⟩
      change decide ((T_comp^[j + 1] a) % 2 = 1) = decide ((T_comp^[j + 1] b) % 2 = 1)
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact hj

/-- Converse of Terras congruence: equal length-`L` parity vectors force congruence modulo `2^L`. -/
private lemma mod_two_pow_eq_of_terrasVec_eq :
    ∀ (L a b : ℕ), terrasVec L a = terrasVec L b → a % 2 ^ L = b % 2 ^ L := by
  intro L
  induction L with
  | zero => intro a b _; simp [Nat.mod_one]
  | succ L ih =>
    intro a b hvec
    have h0 := congrFun hvec ⟨0, by omega⟩
    change decide (a % 2 = 1) = decide (b % 2 = 1) at h0
    have hpar : a % 2 = b % 2 := by
      by_cases ha : a % 2 = 1
      · simp only [ha, decide_true, true_eq_decide_iff] at h0; omega
      · simp only [ha, decide_false, false_eq_decide_iff] at h0; omega
    have htail : terrasVec L (T_comp a) = terrasVec L (T_comp b) := by
      ext ⟨j, hj⟩
      have hj' := congrFun hvec ⟨j + 1, by omega⟩
      change decide ((T_comp^[j + 1] a) % 2 = 1) = decide ((T_comp^[j + 1] b) % 2 = 1) at hj'
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at hj'
      exact hj'
    have hTmod : T_comp a % 2 ^ L = T_comp b % 2 ^ L := ih (T_comp a) (T_comp b) htail
    have ha_div : a % 2 ^ (L + 1) = 2 * ((a / 2) % 2 ^ L) + a % 2 := by
      have h1 : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
      rw [pow_succ']
      have := Nat.mod_mul_right_div_self a 2 (2 ^ L)
      have hmod2 : (a % (2 * 2 ^ L)) % 2 = a % 2 := Nat.mod_mod_of_dvd a ⟨2 ^ L, rfl⟩
      omega
    have hb_div : b % 2 ^ (L + 1) = 2 * ((b / 2) % 2 ^ L) + b % 2 := by
      rw [pow_succ']
      have := Nat.mod_mul_right_div_self b 2 (2 ^ L)
      have hmod2 : (b % (2 * 2 ^ L)) % 2 = b % 2 := Nat.mod_mod_of_dvd b ⟨2 ^ L, rfl⟩
      omega
    by_cases ha0 : a % 2 = 0
    · have hb0 : b % 2 = 0 := by omega
      have hTa : T_comp a = a / 2 := by unfold T_comp; simp only [ha0, ↓reduceIte]
      have hTb : T_comp b = b / 2 := by unfold T_comp; simp only [hb0, ↓reduceIte]
      rw [hTa, hTb] at hTmod
      rw [ha_div, hb_div, hTmod, hpar]
    · have ha1 : a % 2 = 1 := by omega
      have hb1 : b % 2 = 1 := by omega
      have hb0 : b % 2 ≠ 0 := by omega
      have hTa : T_comp a = (3 * a + 1) / 2 := by unfold T_comp; simp only [ha0, ↓reduceIte]
      have hTb : T_comp b = (3 * b + 1) / 2 := by unfold T_comp; simp only [hb0, ↓reduceIte]
      rw [hTa, hTb] at hTmod
      -- Since `a = 2q + 1`, `(3a + 1)/2 = 3q + 2`, so `3 * (a/2) ≡ 3 * (b/2) (mod 2^L)`.
      have hqa : (3 * a + 1) / 2 = 3 * (a / 2) + 2 := by omega
      have hqb : (3 * b + 1) / 2 = 3 * (b / 2) + 2 := by omega
      rw [hqa, hqb] at hTmod
      -- Cancel `+ 2` and `* 3` mod `2^L` (since `gcd(3, 2^L) = 1`).
      have h3eq : Nat.ModEq (2 ^ L) (3 * (a / 2)) (3 * (b / 2)) :=
        Nat.ModEq.add_right_cancel' 2 hTmod
      have hcop : Nat.Coprime (2 ^ L) 3 := Nat.Coprime.pow_left L (by decide : Nat.Coprime 2 3)
      have hqmod : (a / 2) % 2 ^ L = (b / 2) % 2 ^ L :=
        Nat.ModEq.cancel_left_of_coprime hcop h3eq
      rw [ha_div, hb_div, hqmod, hpar]

private lemma terrasVec_mem_E1_set_of_all_gt {L m : ℕ} (hL : 1 ≤ L)
    (hgt : ∀ s : ℕ, 1 ≤ s → s ≤ L → 2 ^ s < 3 ^ countTrue (terrasVec s m)) :
    terrasVec L m ∈ E1_set L := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hsurv : ∀ t : Fin L, p_c * ((t.val : ℝ) + 1) < (countTruePrefix (terrasVec L m) (t.val + 1) : ℝ) := by
    intro t
    have h := hgt (t.val + 1) (by omega) (by omega)
    rw [countTruePrefix_eq_countTrue (by omega)]
    have hR : (2 : ℝ) ^ (t.val + 1) < (3 : ℝ) ^ countTrue (terrasVec (t.val + 1) m) := by exact_mod_cast h
    have hlog := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at hlog
    unfold p_c
    rw [div_mul_eq_mul_div, div_lt_iff₀ hlog3_pos]
    push_cast at hlog
    linarith
  have hK_ge : K_star L ≤ countTrue (terrasVec L m) := by
    have h1 := hsurv ⟨L - 1, by omega⟩
    have hL1 : L - 1 + 1 = L := by omega
    have hcastL : ((⟨L - 1, by omega⟩ : Fin L).val : ℝ) + 1 = (L : ℝ) := by
      dsimp only; exact_mod_cast hL1
    have hprefL : countTruePrefix (terrasVec L m) L = countTrue (terrasVec L m) :=
      countTruePrefix_eq_countTrue le_rfl
    rw [hL1, hcastL, hprefL] at h1
    have h2 : (L : ℝ) / θ_c = p_c * (L : ℝ) := by
      unfold p_c θ_c
      field_simp [hlog2_pos.ne', hlog3_pos.ne']
    rw [← h2] at h1
    exact Nat.ceil_le.mpr h1.le
  have hK_le : countTrue (terrasVec L m) ≤ L := by
    unfold countTrue
    exact le_trans (Finset.card_le_univ _) (by simp)
  exact Finset.mem_biUnion.mpr ⟨countTrue (terrasVec L m), Finset.mem_Icc.mpr ⟨hK_ge, hK_le⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hsurv⟩⟩

/-- Sharp carry bound: whenever `2^s ≤ 3^{k_s(m)}` for all `1 ≤ s < L`, the Terras carry satisfies
`3 * carryTerras (terrasVec L m) ≤ countTrue (terrasVec L m) * 3 ^ countTrue (terrasVec L m)`. -/
private lemma sharp_carry_bound {L m : ℕ}
    (hpref : ∀ s : ℕ, 1 ≤ s → s < L → 2 ^ s ≤ 3 ^ countTrue (terrasVec s m)) :
    3 * carryTerras (terrasVec L m) ≤
      countTrue (terrasVec L m) * 3 ^ countTrue (terrasVec L m) := by
  set K := countTrue (terrasVec L m)
  have hpref_ok : ∀ i : Fin L, 2 ^ i.val ≤ 3 ^ countTruePrefix (terrasVec L m) i.val := by
    intro i
    cases hi : i.val with
    | zero => exact Nat.one_le_pow _ _ (by norm_num)
    | succ s =>
      rw [countTruePrefix_eq_countTrue (by omega)]
      exact hpref (s + 1) (by omega) (by omega)
  unfold carryTerras
  rw [Finset.mul_sum]
  calc ∑ i : Fin L,
      3 * (if terrasVec L m i = true then 3 ^ (K - 1 - countTruePrefix (terrasVec L m) i.val) * 2 ^ i.val else 0)
      = ∑ i ∈ Finset.univ.filter (fun j : Fin L => terrasVec L m j = true),
          3 * (3 ^ (K - 1 - countTruePrefix (terrasVec L m) i.val) * 2 ^ i.val) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> simp
    _ ≤ ∑ _i ∈ Finset.univ.filter (fun j : Fin L => terrasVec L m j = true), 3 ^ K := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_true : terrasVec L m i = true := (Finset.mem_filter.mp hi).2
          have hlt_cnt : countTruePrefix (terrasVec L m) i.val < K := by
            unfold K countTruePrefix countTrue
            refine Finset.card_lt_card ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩, ?_⟩
            intro hsub
            have hi_mem : i ∈ Finset.univ.filter (fun j : Fin L => terrasVec L m j = true) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_true⟩
            have := (Finset.mem_filter.mp (hsub hi_mem)).2.1
            omega
          calc 3 * (3 ^ (K - 1 - countTruePrefix (terrasVec L m) i.val) * 2 ^ i.val)
              ≤ 3 * (3 ^ (K - 1 - countTruePrefix (terrasVec L m) i.val) * 3 ^ countTruePrefix (terrasVec L m) i.val) :=
                Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ (hpref_ok i))
            _ = 3 ^ (1 + (K - 1 - countTruePrefix (terrasVec L m) i.val) + countTruePrefix (terrasVec L m) i.val) := by
                rw [pow_add, pow_add, pow_one]; ring
            _ = 3 ^ K := by congr 1; omega
    _ = K * 3 ^ K := by rw [Finset.sum_const, smul_eq_mul]; rfl

/-! ============================================================================================
## SECTION 2 — HEADLINE THEOREM 1: LEMMA 1 (SHARP FIRST-PASSAGE CARRY & RETURN BOUND)
============================================================================================ -/

/-- **Headline Theorem 1 (`theorem_BT1_lemma1_first_passage_sharp_carry`):**
Let `m` be odd with minimal coefficient stopping time `t ≥ 1` (`3 ^ K < 2 ^ t`, where
`K = countTrue (terrasVec t m)`). Then:
1. `2 ≤ t`, `1 ≤ K`, `2 ^ (t - 1) < 3 ^ K < 2 ^ t`, and `t = validTime K`.
2. `2 ^ t * T_comp^[t] m = 3 ^ K * m + carryTerras (terrasVec t m)`.
3. Sharp carry bound: `0 < carryTerras (terrasVec t m)` and
   `3 * carryTerras (terrasVec t m) ≤ K * 3 ^ K` (i.e. `c ≤ K · 3^{K-1}`, strictly replacing
   Wave 280's `t` by `K`).
4. If `m ≤ T_comp^[t] m`, then:
   - `3 * m * (2 ^ t - 3 ^ K) ≤ K * 3 ^ K` (i.e. `m ≤ R(t)`), and
   - `3 * (T_comp^[t] m - m) < K` (i.e. `0 ≤ T^t(m) - m < K / 3`). -/
theorem theorem_BT1_lemma1_first_passage_sharp_carry
    {m t : ℕ} (hm_odd : m % 2 = 1) (ht1 : 1 ≤ t)
    (hlt : 3 ^ countTrue (terrasVec t m) < 2 ^ t)
    (hmin : ∀ s : ℕ, 1 ≤ s → s < t → 2 ^ s < 3 ^ countTrue (terrasVec s m)) :
    let K := countTrue (terrasVec t m)
    2 ≤ t ∧ 1 ≤ K ∧ 2 ^ (t - 1) < 3 ^ K ∧ 3 ^ K < 2 ^ t ∧ t = validTime K ∧
    2 ^ t * T_comp^[t] m = 3 ^ K * m + carryTerras (terrasVec t m) ∧
    0 < carryTerras (terrasVec t m) ∧
    3 * carryTerras (terrasVec t m) ≤ K * 3 ^ K ∧
    (m ≤ T_comp^[t] m →
      3 * m * (2 ^ t - 3 ^ K) ≤ K * 3 ^ K ∧ 3 * (T_comp^[t] m - m) < K) := by
  intro K
  have ht2 : 2 ≤ t := by
    by_contra hlt2
    have ht_eq : t = 1 := by omega
    have hc1 : countTrue (terrasVec 1 m) = 1 := by
      have h1 : (Finset.univ.filter (fun j : Fin 1 => terrasVec 1 m j = true)) = {⟨0, by decide⟩} := by
        ext ⟨j, hj⟩; simp [Fin.ext_iff, terrasVec, hm_odd]
      unfold countTrue; rw [h1, Finset.card_singleton]
    have hlt' : 3 ^ countTrue (terrasVec 1 m) < 2 ^ 1 := by rw [← ht_eq]; exact hlt
    rw [hc1] at hlt'; omega
  have hK1 : 1 ≤ K := by
    unfold K countTrue
    exact Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [terrasVec, hm_odd]⟩⟩
  have hlo : 2 ^ (t - 1) < 3 ^ K := by
    have h1 := hmin (t - 1) (by omega) (by omega)
    have hmono : countTrue (terrasVec (t - 1) m) ≤ K := countTrue_terrasVec_mono (by omega)
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hmono)
  have hvalid : t = validTime K := validTime_unique hK1 ht1 hlo hlt
  have hid := terras_affine_identity_bt1 t m
  have hcar_pos : 0 < carryTerras (terrasVec t m) := by
    unfold carryTerras
    have hmem : (⟨0, by omega⟩ : Fin t) ∈ Finset.univ := Finset.mem_univ _
    have hterm : 1 ≤ (if terrasVec t m ⟨0, by omega⟩ = true then
        3 ^ (countTrue (terrasVec t m) - 1 - countTruePrefix (terrasVec t m) 0) * 2 ^ 0 else 0) := by
      have h0 : terrasVec t m ⟨0, by omega⟩ = true := by simp [terrasVec, hm_odd]
      simp only [h0, ↓reduceIte, pow_zero, mul_one]
      exact Nat.one_le_pow _ _ (by norm_num)
    have hsum_ge := Finset.single_le_sum
      (f := fun i : Fin t => if terrasVec t m i = true then
        3 ^ (countTrue (terrasVec t m) - 1 - countTruePrefix (terrasVec t m) i.val) * 2 ^ i.val else 0)
      (fun _ _ => Nat.zero_le _) hmem
    exact lt_of_lt_of_le (by omega : 0 < 1) (le_trans hterm hsum_ge)
  have hcar_le : 3 * carryTerras (terrasVec t m) ≤ K * 3 ^ K :=
    sharp_carry_bound fun s hs1 hst => (hmin s hs1 hst).le
  refine ⟨ht2, hK1, hlo, hlt, hvalid, hid, hcar_pos, hcar_le, ?_⟩
  intro hge
  have hmul : 2 ^ t * m ≤ 3 ^ K * m + carryTerras (terrasVec t m) := by
    rw [← hid]; exact Nat.mul_le_mul_left (2 ^ t) hge
  have hsub_add : m * (2 ^ t - 3 ^ K) + 3 ^ K * m = 2 ^ t * m := by
    calc m * (2 ^ t - 3 ^ K) + 3 ^ K * m
        = (2 ^ t - 3 ^ K) * m + 3 ^ K * m := by ring
      _ = (2 ^ t - 3 ^ K + 3 ^ K) * m := (Nat.add_mul _ _ _).symm
      _ = 2 ^ t * m := by rw [Nat.sub_add_cancel hlt.le]
  have hdiff_le : m * (2 ^ t - 3 ^ K) ≤ carryTerras (terrasVec t m) := by omega
  have hm_bd : 3 * m * (2 ^ t - 3 ^ K) ≤ K * 3 ^ K := by
    calc 3 * m * (2 ^ t - 3 ^ K) = 3 * (m * (2 ^ t - 3 ^ K)) := by ring
      _ ≤ 3 * carryTerras (terrasVec t m) := Nat.mul_le_mul_left 3 hdiff_le
      _ ≤ K * 3 ^ K := hcar_le
  have hret_bd : 3 * (T_comp^[t] m - m) < K := by
    have hsub_T : 2 ^ t * (T_comp^[t] m - m) + 2 ^ t * m = 2 ^ t * T_comp^[t] m := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hge]
    have h2t_le : 2 ^ t * (T_comp^[t] m - m) ≤ carryTerras (terrasVec t m) := by
      have h3m : 3 ^ K * m ≤ 2 ^ t * m := Nat.mul_le_mul_right m hlt.le
      dsimp only [K] at h3m
      omega
    have h3_lt : 2 ^ t * (3 * (T_comp^[t] m - m)) < 2 ^ t * K := by
      calc 2 ^ t * (3 * (T_comp^[t] m - m))
          = 3 * (2 ^ t * (T_comp^[t] m - m)) := by ring
        _ ≤ 3 * carryTerras (terrasVec t m) := Nat.mul_le_mul_left 3 h2t_le
        _ ≤ K * 3 ^ K := hcar_le
        _ < K * 2 ^ t := Nat.mul_lt_mul_of_pos_left hlt (by omega)
        _ = 2 ^ t * K := by ring
    exact Nat.lt_of_mul_lt_mul_left h3_lt
  exact ⟨hm_bd, hret_bd⟩

/-! ============================================================================================
## SECTION 3 — HEADLINE THEOREM 2: KERNEL-`decide` CERTIFICATES FOR `1 ≤ K ≤ 41` AND `1 ≤ m ≤ 1185`
============================================================================================ -/

/-- Exact table of `(K, validTime K)` for `1 ≤ K ≤ 41`. -/
private def smallKTable : List (ℕ × ℕ) :=
  [ (1, 2), (2, 4), (3, 5), (4, 7), (5, 8), (6, 10), (7, 12), (8, 13), (9, 15), (10, 16),
    (11, 18), (12, 20), (13, 21), (14, 23), (15, 24), (16, 26), (17, 27), (18, 29), (19, 31), (20, 32),
    (21, 34), (22, 35), (23, 37), (24, 39), (25, 40), (26, 42), (27, 43), (28, 45), (29, 46), (30, 48),
    (31, 50), (32, 51), (33, 53), (34, 54), (35, 56), (36, 58), (37, 59), (38, 61), (39, 62), (40, 64),
    (41, 65) ]

private def checkSmallKTable : Bool :=
  (smallKTable.map Prod.fst == List.range' 1 41) &&
  (smallKTable.all fun p =>
    let K := p.1
    let t := p.2
    1 <= t && 2 ^ (t - 1) < 3 ^ K && 3 ^ K < 2 ^ t &&
    K * 3 ^ K < 3 * 1186 * (2 ^ t - 3 ^ K))

private theorem checkSmallKTable_ok : checkSmallKTable = true := by decide

/-- Bounded-fuel checker verifying that `x` strictly drops below `target` (while remaining `> 0`)
within `fuel` steps of `Collatz.step`. -/
private def dropsBelowLoop : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, target, x =>
      let y := Collatz.step x
      if y < target then decide (0 < y) else dropsBelowLoop fuel target y

private lemma dropsBelowLoop_sound :
    ∀ (fuel target x : ℕ), dropsBelowLoop fuel target x = true →
      ∃ k : ℕ, 1 ≤ k ∧ 0 < Collatz.iter k x ∧ Collatz.iter k x < target := by
  intro fuel
  induction fuel with
  | zero => intro target x h; simp [dropsBelowLoop] at h
  | succ fuel ih =>
    intro target x h
    simp only [dropsBelowLoop] at h
    split_ifs at h with hlt
    · refine ⟨1, le_rfl, ?_, hlt⟩
      simp only [decide_eq_true_eq] at h
      exact h
    · obtain ⟨k, hk1, hpos, hlt'⟩ := ih target (Collatz.step x) h
      exact ⟨k + 1, by omega, hpos, hlt'⟩

/-- Check all odd integers `2 * (start + j) + 1` for `0 ≤ j < count` (chunked `≤ 50` to stay
far below the default recursion depth limit). -/
private def checkDropsOdd (start count : ℕ) : Bool :=
  (List.range count).all fun j =>
    let m := 2 * (start + j) + 1
    dropsBelowLoop 160 m m

private theorem checkDropsOdd_0 : checkDropsOdd 1 50 = true := by decide
private theorem checkDropsOdd_1 : checkDropsOdd 51 50 = true := by decide
private theorem checkDropsOdd_2 : checkDropsOdd 101 50 = true := by decide
private theorem checkDropsOdd_3 : checkDropsOdd 151 50 = true := by decide
private theorem checkDropsOdd_4 : checkDropsOdd 201 50 = true := by decide
private theorem checkDropsOdd_5 : checkDropsOdd 251 50 = true := by decide
private theorem checkDropsOdd_6 : checkDropsOdd 301 50 = true := by decide
private theorem checkDropsOdd_7 : checkDropsOdd 351 50 = true := by decide
private theorem checkDropsOdd_8 : checkDropsOdd 401 50 = true := by decide
private theorem checkDropsOdd_9 : checkDropsOdd 451 50 = true := by decide
private theorem checkDropsOdd_10 : checkDropsOdd 501 50 = true := by decide
private theorem checkDropsOdd_11 : checkDropsOdd 551 42 = true := by decide

private lemma checkDropsOdd_sound {start count m : ℕ}
    (hcheck : checkDropsOdd start count = true)
    (hm_odd : m % 2 = 1) (hm_lo : 2 * start + 1 ≤ m) (hm_hi : m < 2 * (start + count) + 1) :
    ∃ k : ℕ, 1 ≤ k ∧ 0 < Collatz.iter k m ∧ Collatz.iter k m < m := by
  have hj_lt : (m - 1) / 2 - start < count := by omega
  have hmem : (m - 1) / 2 - start ∈ List.range count := List.mem_range.mpr hj_lt
  have hall := List.all_eq_true.mp hcheck _ hmem
  have hm_eq : 2 * (start + ((m - 1) / 2 - start)) + 1 = m := by omega
  dsimp only at hall
  rw [hm_eq] at hall
  exact dropsBelowLoop_sound 160 m m hall

/-- **Headline Theorem 2 (`theorem_BT1_finite_check_K_le_41_and_m_le_1185`):**
Pure-kernel-`decide` certification of the two finite bases for `K ≥ 42`:
1. For every `1 ≤ K ≤ 41`, `K * 3 ^ K < 3 * 1186 * (2 ^ validTime K - 3 ^ K)` (and equality of the
   integer floor `1185` is attained at `K = 41, t = 65`: `3 * 1185 * (2 ^ 65 - 3 ^ 41) ≤ 41 * 3 ^ 41`).
2. Every integer `1 ≤ m ≤ 1185` reaches `1` under frozen `Collatz.iter`. -/
theorem theorem_BT1_finite_check_K_le_41_and_m_le_1185 :
    (∀ K : ℕ, 1 ≤ K → K ≤ 41 → K * 3 ^ K < 3 * 1186 * (2 ^ validTime K - 3 ^ K)) ∧
    (3 * 1185 * (2 ^ validTime 41 - 3 ^ 41) ≤ 41 * 3 ^ 41) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 1185 → ∃ k : ℕ, Collatz.iter k m = 1) := by
  have hK41 : ∀ K : ℕ, 1 ≤ K → K ≤ 41 → K * 3 ^ K < 3 * 1186 * (2 ^ validTime K - 3 ^ K) := by
    intro K hK1 hK41
    have hboth := Bool.and_eq_true_iff.mp checkSmallKTable_ok
    have hmap : smallKTable.map Prod.fst = List.range' 1 41 := by simpa using hboth.1
    have hlen : smallKTable.length = 41 := by
      have := congrArg List.length hmap
      simpa using this
    have hall := List.all_eq_true.mp hboth.2
    have hidx : K - 1 < smallKTable.length := by omega
    have hfst : (smallKTable[K - 1]'hidx).1 = K := by
      have h1 : (smallKTable.map Prod.fst)[K - 1]'(by simp [hidx]) =
          (List.range' 1 41)[K - 1]'(by simp; omega) := by
        congr 1
      simp only [List.getElem_map, List.getElem_range'] at h1
      omega
    have hmem : smallKTable[K - 1]'hidx ∈ smallKTable := List.getElem_mem hidx
    have hrow := hall _ hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
    rw [hfst] at hrow
    have hteq : (smallKTable[K - 1]'hidx).2 = validTime K :=
      validTime_unique hK1 hrow.1.1.1 hrow.1.1.2 hrow.1.2
    rw [← hteq]
    exact hrow.2
  have hsharp41 : 3 * 1185 * (2 ^ validTime 41 - 3 ^ 41) ≤ 41 * 3 ^ 41 := by
    have ht41 : validTime 41 = 65 := (validTime_unique (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm
    rw [ht41]
    norm_num
  have hreach : ∀ m : ℕ, 1 ≤ m → m ≤ 1185 → ∃ k : ℕ, Collatz.iter k m = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm1 hm_le
      by_cases h1 : m = 1
      · exact ⟨0, by rw [h1]; rfl⟩
      · have hm2 : 2 ≤ m := by omega
        obtain ⟨k₁, _, hpos, hlt⟩ : ∃ k : ℕ, 1 ≤ k ∧ 0 < Collatz.iter k m ∧ Collatz.iter k m < m := by
          by_cases heven : m % 2 = 0
          · refine ⟨1, le_rfl, ?_, ?_⟩ <;> simp only [Collatz.iter, Collatz.step, heven, ↓reduceIte] <;> omega
          · have hm_odd : m % 2 = 1 := by omega
            by_cases h101 : m < 103
            · exact checkDropsOdd_sound checkDropsOdd_0 hm_odd (by omega) (by omega)
            · by_cases h201 : m < 203
              · exact checkDropsOdd_sound checkDropsOdd_1 hm_odd (by omega) (by omega)
              · by_cases h301 : m < 303
                · exact checkDropsOdd_sound checkDropsOdd_2 hm_odd (by omega) (by omega)
                · by_cases h401 : m < 403
                  · exact checkDropsOdd_sound checkDropsOdd_3 hm_odd (by omega) (by omega)
                  · by_cases h501 : m < 503
                    · exact checkDropsOdd_sound checkDropsOdd_4 hm_odd (by omega) (by omega)
                    · by_cases h601 : m < 603
                      · exact checkDropsOdd_sound checkDropsOdd_5 hm_odd (by omega) (by omega)
                      · by_cases h701 : m < 703
                        · exact checkDropsOdd_sound checkDropsOdd_6 hm_odd (by omega) (by omega)
                        · by_cases h801 : m < 803
                          · exact checkDropsOdd_sound checkDropsOdd_7 hm_odd (by omega) (by omega)
                          · by_cases h901 : m < 903
                            · exact checkDropsOdd_sound checkDropsOdd_8 hm_odd (by omega) (by omega)
                            · by_cases h1001 : m < 1003
                              · exact checkDropsOdd_sound checkDropsOdd_9 hm_odd (by omega) (by omega)
                              · by_cases h1101 : m < 1103
                                · exact checkDropsOdd_sound checkDropsOdd_10 hm_odd (by omega) (by omega)
                                · exact checkDropsOdd_sound checkDropsOdd_11 hm_odd (by omega) (by omega)
        obtain ⟨k₂, hk₂⟩ := ih (Collatz.iter k₁ m) hlt (by omega) (by omega)
        exact ⟨k₁ + k₂, by rw [collatz_iter_add, hk₂]⟩
  exact ⟨hK41, hsharp41, hreach⟩

/-! ============================================================================================
## SECTION 4 — HEADLINE THEOREM 3: BAKER-FREE SHARP `K ≥ 42` REDUCTION TO `Collatz.Conjecture`
============================================================================================ -/

/-- General parametric Baker-free reduction: for ANY cutoff `(K₀, M₀)` covering `1 ≤ K < K₀` and
`1 ≤ m ≤ M₀`, `∀ K ≥ K₀, HStar K` implies the FULL frozen `Collatz.Conjecture`. -/
theorem theorem_BT1_parametric_baker_free_implies_conjecture
    {K₀ M₀ : ℕ} (hK₀ : 1 ≤ K₀) (hM₀ : 1 ≤ M₀)
    (hsmallK : ∀ K : ℕ, 1 ≤ K → K < K₀ → K * 3 ^ K < 3 * (M₀ + 1) * (2 ^ validTime K - 3 ^ K))
    (hsmallM : ∀ m : ℕ, 1 ≤ m → m ≤ M₀ → ∃ k : ℕ, Collatz.iter k m = 1)
    (hHStar : ∀ K : ℕ, K₀ ≤ K → HStar K) :
    Collatz.Conjecture := by
  intro n hn_pos
  by_contra hno
  -- Consider the minimum element `m*` of the `T_comp`-orbit of `n`.
  have horb_ne : ∃ m : ℕ, ∃ i : ℕ, T_comp^[i] n = m := ⟨n, 0, rfl⟩
  set mstar := Nat.find horb_ne
  obtain ⟨i₀, hi₀⟩ : ∃ i : ℕ, T_comp^[i] n = mstar := Nat.find_spec horb_ne
  have hmstar_min : ∀ i : ℕ, mstar ≤ T_comp^[i] n := fun i =>
    Nat.find_min' horb_ne ⟨i, rfl⟩
  have hmstar_pos : 1 ≤ mstar := by rw [← hi₀]; exact Tcomp_iter_pos hn_pos i₀
  have hmstar_no : ∀ k : ℕ, Collatz.iter k mstar ≠ 1 := by
    intro k hk
    apply hno
    refine ⟨embedIdx n i₀ + k, ?_⟩
    rw [collatz_iter_add, collatz_iter_embedIdx, hi₀, hk]
  have hmstar_gt_M0 : M₀ + 1 ≤ mstar := by
    by_contra hle
    obtain ⟨k, hk⟩ := hsmallM mstar hmstar_pos (by omega)
    exact hmstar_no k hk
  have hmstar_ge2 : 2 ≤ mstar := by omega
  have hmstar_fmin : ∀ i : ℕ, mstar ≤ T_comp^[i] mstar := by
    intro i
    conv_rhs => rw [← hi₀, ← Function.iterate_add_apply]
    exact hmstar_min (i + i₀)
  have hmstar_odd : mstar % 2 = 1 := by
    have h1 := hmstar_fmin 1
    simp only [Function.iterate_one] at h1
    unfold T_comp at h1
    by_cases he : mstar % 2 = 0
    · simp only [he, ↓reduceIte] at h1; omega
    · omega
  by_cases hfin : HasFiniteCoeffTime mstar
  · -- Finite first passage `t = σ_c(mstar)`: Lemma 1 + `hsmallK` / `hHStar`.
    set t := Nat.find hfin
    obtain ⟨ht1, hlt⟩ : 1 ≤ t ∧ 3 ^ countTrue (terrasVec t mstar) < 2 ^ t := Nat.find_spec hfin
    have hmin_t : ∀ s : ℕ, 1 ≤ s → s < t → 2 ^ s < 3 ^ countTrue (terrasVec s mstar) := by
      intro s hs1 hst
      have hge : 2 ^ s ≤ 3 ^ countTrue (terrasVec s mstar) := by
        by_contra hlt'
        exact Nat.find_min hfin hst ⟨hs1, by omega⟩
      have hne : 2 ^ s ≠ 3 ^ countTrue (terrasVec s mstar) := by
        intro heq
        have he := two_pow_even hs1
        have ho := three_pow_odd (countTrue (terrasVec s mstar))
        omega
      omega
    obtain ⟨ht2, hK1, _, _, hvalid, _, _, _, hrem⟩ :=
      theorem_BT1_lemma1_first_passage_sharp_carry hmstar_odd ht1 hlt hmin_t
    set K := countTrue (terrasVec t mstar)
    have hbd : 3 * mstar * (2 ^ t - 3 ^ K) ≤ K * 3 ^ K := (hrem (hmstar_fmin t)).1
    by_cases hKsmall : K < K₀
    · have h1 := hsmallK K hK1 hKsmall
      rw [← hvalid] at h1
      have h2 : 3 * (M₀ + 1) * (2 ^ t - 3 ^ K) ≤ 3 * mstar * (2 ^ t - 3 ^ K) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hmstar_gt_M0)
      omega
    · have hKge : K₀ ≤ K := by omega
      set L := validTime K - 1
      have hL1 : 1 ≤ L := by omega
      have hLt : L = t - 1 := by omega
      set x := mstar % 2 ^ L
      have hx_le : x ≤ mstar := Nat.mod_le mstar (2 ^ L)
      have hx_odd : x % 2 = 1 := by
        have h2 : 2 ∣ 2 ^ L := dvd_pow_self 2 (by omega)
        rw [Nat.mod_mod_of_dvd mstar h2]; exact hmstar_odd
      have hx_pos : 1 ≤ x := by omega
      have hx_lt : x < 2 ^ L := Nat.mod_lt mstar (by positivity)
      have hvec_eq : terrasVec L x = terrasVec L mstar :=
        terrasVec_mod_eq_bt1 L x mstar (Nat.mod_mod mstar (2 ^ L))
      have hmstar_E1 : terrasVec L mstar ∈ E1_set L :=
        terrasVec_mem_E1_set_of_all_gt hL1 fun s hs1 hsL => hmin_t s hs1 (by omega)
      have hx_E1 : x ∈ E1_coeff L :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt, by rw [hvec_eq]; exact hmstar_E1⟩
      have hH := hHStar K hKge x hx_E1 hx_pos
      rw [← hvalid] at hH
      have h3 : 3 * x * (2 ^ t - 3 ^ K) ≤ 3 * mstar * (2 ^ t - 3 ^ K) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hx_le)
      omega
  · -- Infinite coefficient stopping time `σ_c(mstar) = ∞`: `HStar` forces `x_min(t-1) > K/3 → ∞`!
    have hall_gt : ∀ s : ℕ, 1 ≤ s → 2 ^ s < 3 ^ countTrue (terrasVec s mstar) := by
      intro s hs1
      have hge : 2 ^ s ≤ 3 ^ countTrue (terrasVec s mstar) := by
        by_contra hlt'
        exact hfin ⟨s, hs1, by omega⟩
      have hne : 2 ^ s ≠ 3 ^ countTrue (terrasVec s mstar) := by
        intro heq
        have he := two_pow_even hs1
        have ho := three_pow_odd (countTrue (terrasVec s mstar))
        omega
      omega
    set K := max K₀ (3 * mstar + 1)
    have hKge : K₀ ≤ K := le_max_left _ _
    have hK1 : 1 ≤ K := by omega
    obtain ⟨ht2, hlo, hhi⟩ := validTime_spec hK1
    set L := validTime K - 1
    have hL1 : 1 ≤ L := by omega
    set x := mstar % 2 ^ L
    have hx_le : x ≤ mstar := Nat.mod_le mstar (2 ^ L)
    have hx_odd : x % 2 = 1 := by
      have h2 : 2 ∣ 2 ^ L := dvd_pow_self 2 (by omega)
      rw [Nat.mod_mod_of_dvd mstar h2]; exact hmstar_odd
    have hx_pos : 1 ≤ x := by omega
    have hx_lt : x < 2 ^ L := Nat.mod_lt mstar (by positivity)
    have hvec_eq : terrasVec L x = terrasVec L mstar :=
      terrasVec_mod_eq_bt1 L x mstar (Nat.mod_mod mstar (2 ^ L))
    have hmstar_E1 : terrasVec L mstar ∈ E1_set L :=
      terrasVec_mem_E1_set_of_all_gt hL1 fun s hs1 _ => hall_gt s hs1
    have hx_E1 : x ∈ E1_coeff L :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt, by rw [hvec_eq]; exact hmstar_E1⟩
    have hH := hHStar K hKge x hx_E1 hx_pos
    -- Since `2 ^ (validTime K - 1) < 3 ^ K`, we have `2 ^ validTime K < 2 * 3 ^ K`, hence `2 ^ validTime K - 3 ^ K < 3 ^ K`.
    have hgap_lt : 2 ^ validTime K - 3 ^ K < 3 ^ K := by
      have h2t : 2 ^ validTime K = 2 * 2 ^ (validTime K - 1) := by
        conv_lhs => rw [show validTime K = (validTime K - 1) + 1 by omega, pow_succ']
      have hlt2 : 2 ^ validTime K < 2 * 3 ^ K := by
        rw [h2t]; exact Nat.mul_lt_mul_of_pos_left hlo (by norm_num)
      omega
    have hK_lt : K * 3 ^ K < (3 * mstar) * 3 ^ K := by
      calc K * 3 ^ K < 3 * x * (2 ^ validTime K - 3 ^ K) := hH
        _ ≤ 3 * mstar * (2 ^ validTime K - 3 ^ K) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hx_le)
        _ < 3 * mstar * 3 ^ K := Nat.mul_lt_mul_of_pos_left hgap_lt (by omega)
    have hK_lt' : K < 3 * mstar := Nat.lt_of_mul_lt_mul_right hK_lt
    have hK_ge' : 3 * mstar + 1 ≤ K := le_max_right _ _
    omega

/-- **Headline Theorem 3 (`theorem_BT1_theoremA_baker_free_K42_implies_collatz_conjecture`):**
Sharp Baker-free `K ≥ 42` reduction directly to the frozen target `Collatz.Conjecture`:
if `H*(K)` (`3 * x * (2 ^ validTime K - 3 ^ K) > K * 3 ^ K` for all `1 ≤ x ∈ E1_coeff (validTime K - 1)`)
holds for every `K ≥ 42` (valid times `t ≥ 67`, i.e. all valid `t ≥ 66`), then `Collatz.Conjecture` holds. -/
theorem theorem_BT1_theoremA_baker_free_K42_implies_collatz_conjecture
    (hHStar42 : ∀ K : ℕ, 42 ≤ K → HStar K) :
    Collatz.Conjecture := by
  obtain ⟨hK41, _, hreach⟩ := theorem_BT1_finite_check_K_le_41_and_m_le_1185
  exact theorem_BT1_parametric_baker_free_implies_conjecture
    (K₀ := 42) (M₀ := 1185) (by norm_num) (by norm_num)
    (fun K hK1 hKlt => hK41 K hK1 (by omega)) hreach hHStar42

/-! ============================================================================================
## SECTION 5 — HEADLINE THEOREM 4: EXACT `(A) ∧ (B')` DECOMPOSITION OF `Collatz.Conjecture`
============================================================================================ -/

private lemma Tcomp_iter_one_even_odd (r : ℕ) :
    T_comp^[2 * r] 1 = 1 ∧ T_comp^[2 * r + 1] 1 = 2 := by
  induction r with
  | zero =>
    refine ⟨rfl, ?_⟩
    simp [T_comp]
  | succ r ih =>
    have h1 : T_comp^[2 * (r + 1)] 1 = T_comp (T_comp^[2 * r + 1] 1) := by
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Function.iterate_succ_apply']
    have h2 : T_comp^[2 * (r + 1) + 1] 1 = T_comp (T_comp^[2 * (r + 1)] 1) :=
      Function.iterate_succ_apply' T_comp (2 * (r + 1)) 1
    have hT2 : T_comp 2 = 1 := by simp [T_comp]
    have hT1 : T_comp 1 = 2 := by simp [T_comp]
    rw [h1, ih.2, hT2] at h2 ⊢
    exact ⟨rfl, by rw [h2, hT1]⟩

private lemma countTrue_terrasVec_one_two_mul (r : ℕ) :
    countTrue (terrasVec (2 * r) 1) = r := by
  induction r with
  | zero => unfold countTrue; simp
  | succ r ih =>
    have h1 : ∀ {n : ℕ} (f : Fin n → Bool),
        (Finset.univ.filter (fun i : Fin n => f i = true)).card =
        ∑ i : Fin n, if f i = true then 1 else 0 := fun f => by rw [Finset.sum_boole, Nat.cast_id]
    have hmul : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
    rw [hmul]
    unfold countTrue at ih ⊢
    rw [h1, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hpref : ∀ i : Fin (2 * r),
        terrasVec (2 * r + 1 + 1) 1 i.castSucc.castSucc = terrasVec (2 * r) 1 i := fun _ => rfl
    have hpen : terrasVec (2 * r + 1 + 1) 1 (Fin.last (2 * r)).castSucc = true := by
      change decide (T_comp^[2 * r] 1 % 2 = 1) = true
      rw [(Tcomp_iter_one_even_odd r).1]; decide
    have hlast : terrasVec (2 * r + 1 + 1) 1 (Fin.last (2 * r + 1)) = false := by
      change decide (T_comp^[2 * r + 1] 1 % 2 = 1) = false
      rw [(Tcomp_iter_one_even_odd r).2]; decide
    simp only [hpref, hpen, hlast, ↓reduceIte, Bool.false_eq_true, add_zero]
    rw [← h1, ih]

private lemma countTrue_terrasVec_add (a b m : ℕ) :
    countTrue (terrasVec (a + b) m) = countTrue (terrasVec a m) + countTrue (terrasVec b (T_comp^[a] m)) := by
  have h1 : ∀ {n : ℕ} (f : Fin n → Bool),
      (Finset.univ.filter (fun i : Fin n => f i = true)).card =
      ∑ i : Fin n, if f i = true then 1 else 0 := fun f => by rw [Finset.sum_boole, Nat.cast_id]
  unfold countTrue
  rw [h1, h1, h1, Fin.sum_univ_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have heq : terrasVec (a + b) m (Fin.natAdd a j) = terrasVec b (T_comp^[a] m) j := by
    change decide (T_comp^[a + j.val] m % 2 = 1) = decide (T_comp^[j.val] (T_comp^[a] m) % 2 = 1)
    rw [Nat.add_comm a j.val, Function.iterate_add_apply]
  rw [heq]

/-- **Headline Theorem 4 (`theorem_BT1_theoremD_conjecture_iff_decomposition`):**
Exact equivalence on frozen `Collatz.Conjecture`:
`Collatz.Conjecture` holds iff BOTH:
- **(A)** every `m ≥ 1` has finite coefficient stopping time `σ_c(m) < ∞`, AND
- **(B′)** no future minimum `m ≥ 2` has finite coefficient stopping time `σ_c(m) < ∞`. -/
theorem theorem_BT1_theoremD_conjecture_iff_decomposition :
    Collatz.Conjecture ↔
      (∀ m : ℕ, 1 ≤ m → HasFiniteCoeffTime m) ∧
      (∀ m : ℕ, 2 ≤ m → IsFutureMin m → ¬ HasFiniteCoeffTime m) := by
  constructor
  · intro hConj
    refine ⟨?_, ?_⟩
    · intro m hm1
      obtain ⟨k, hk⟩ := hConj m hm1
      obtain ⟨j, hj⟩ := exists_Tcomp_of_collatz_iter_odd (by rw [hk] : Collatz.iter k m % 2 = 1)
      rw [hk] at hj
      -- At `t = j + 2 * (2 * j + 1)`, `K ≤ j + (2 * j + 1) = 3 * j + 1` while `t = 5 * j + 2`,
      -- and `3 ^ (3 * j + 1) = 3 * 27^j < 4 * 32^j = 2 ^ (5 * j + 2)`!
      refine ⟨j + 2 * (2 * j + 1), by omega, ?_⟩
      rw [countTrue_terrasVec_add, hj, countTrue_terrasVec_one_two_mul]
      have hcj : countTrue (terrasVec j m) ≤ j := by
        unfold countTrue; exact le_trans (Finset.card_le_univ _) (by simp)
      have hpow : 3 ^ (countTrue (terrasVec j m) + (2 * j + 1)) ≤ 3 ^ (3 * j + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3lt2 : 3 ^ (3 * j + 1) < 2 ^ (j + 2 * (2 * j + 1)) := by
        have h1 : 3 ^ (3 * j + 1) = 3 * (3 ^ 3) ^ j := by rw [pow_succ, pow_mul]; ring
        have h2 : 2 ^ (j + 2 * (2 * j + 1)) = 4 * (2 ^ 5) ^ j := by
          rw [show j + 2 * (2 * j + 1) = 5 * j + 2 by omega, pow_add, pow_mul]; ring
        rw [h1, h2]
        have h27 : (3 ^ 3) ^ j ≤ (2 ^ 5) ^ j := Nat.pow_le_pow_left (by norm_num) j
        have hpos : 0 < (2 ^ 5) ^ j := by positivity
        omega
      exact lt_of_le_of_lt hpow h3lt2
    · intro m hm2 hfmin _
      obtain ⟨k, hk⟩ := hConj m (by omega)
      obtain ⟨j, hj⟩ := exists_Tcomp_of_collatz_iter_odd (by rw [hk] : Collatz.iter k m % 2 = 1)
      rw [hk] at hj
      have hge := hfmin.2 j
      omega
  · rintro ⟨hA, hB'⟩ n hn_pos
    by_contra hno
    have horb_ne : ∃ m : ℕ, ∃ i : ℕ, T_comp^[i] n = m := ⟨n, 0, rfl⟩
    set mstar := Nat.find horb_ne
    obtain ⟨i₀, hi₀⟩ : ∃ i : ℕ, T_comp^[i] n = mstar := Nat.find_spec horb_ne
    have hmstar_pos : 1 ≤ mstar := by rw [← hi₀]; exact Tcomp_iter_pos hn_pos i₀
    have hmstar_ge2 : 2 ≤ mstar := by
      by_contra hlt
      have hm1 : mstar = 1 := by omega
      apply hno
      refine ⟨embedIdx n i₀, ?_⟩
      rw [collatz_iter_embedIdx, hi₀, hm1]
    have hmstar_fmin : IsFutureMin mstar := ⟨hmstar_pos, fun i => by
      conv_rhs => rw [← hi₀, ← Function.iterate_add_apply]
      exact Nat.find_min' horb_ne ⟨i + i₀, rfl⟩⟩
    exact hB' mstar hmstar_ge2 hmstar_fmin (hA mstar hmstar_pos)

/-! ============================================================================================
## SECTION 6 — HEADLINE THEOREM 5: PROPOSITION E (SIGN DICHOTOMY) & PROPOSITION F (CRITERION E)
============================================================================================ -/

private lemma countTruePrefixZ_eq_countTrue {d : ℤ} {L s : ℕ} {x : ℤ} (hs : s ≤ L) :
    countTruePrefix (terrasVecZ d L x) s = countTrue (terrasVecZ d s x) := by
  unfold countTruePrefix countTrue
  refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2.1⟩) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
  · intro j₁ _ j₂ _ heq
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro k hk
    exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt, (Finset.mem_filter.mp hk).2⟩,
      Fin.ext rfl⟩

private lemma terrasZ_affine_identity {d : ℤ} (hd_odd : d % 2 ≠ 0) (L : ℕ) (x : ℤ) :
    (2 : ℤ) ^ L * (T_comp_d d)^[L] x =
      (3 : ℤ) ^ countTrue (terrasVecZ d L x) * x + d * (carryTerras (terrasVecZ d L x) : ℤ) := by
  induction L with
  | zero =>
    simp only [pow_zero, Function.iterate_zero_apply, one_mul]
    have hc0 : countTrue (terrasVecZ d 0 x) = 0 := by unfold countTrue; simp
    have hcar0 : carryTerras (terrasVecZ d 0 x) = 0 := by unfold carryTerras; simp
    rw [hc0, hcar0]; simp
  | succ L ih =>
    have hstep_it : (T_comp_d d)^[L + 1] x = T_comp_d d ((T_comp_d d)^[L] x) :=
      Function.iterate_succ_apply' (T_comp_d d) L x
    set y := (T_comp_d d)^[L] x
    have hpref_eq : ∀ i : Fin L, terrasVecZ d (L + 1) x i.castSucc = terrasVecZ d L x i := fun _ => rfl
    have hlast : terrasVecZ d (L + 1) x (Fin.last L) = decide (y % 2 ≠ 0) := rfl
    have hcnt_succ : countTrue (terrasVecZ d (L + 1) x) =
        countTrue (terrasVecZ d L x) + if y % 2 ≠ 0 then 1 else 0 := by
      unfold countTrue
      have h1 : ∀ {n : ℕ} (f : Fin n → Bool),
          (Finset.univ.filter (fun i : Fin n => f i = true)).card =
          ∑ i : Fin n, if f i = true then 1 else 0 := fun f => by rw [Finset.sum_boole, Nat.cast_id]
      rw [h1, h1, Fin.sum_univ_castSucc]
      simp only [hpref_eq, hlast, decide_eq_true_eq]
    have hpref_lt : ∀ i : Fin L, countTruePrefix (terrasVecZ d (L + 1) x) i.val =
        countTruePrefix (terrasVecZ d L x) i.val := by
      intro i
      rw [countTruePrefixZ_eq_countTrue (by omega), countTruePrefixZ_eq_countTrue (by omega)]
    have hpref_L : countTruePrefix (terrasVecZ d (L + 1) x) L = countTrue (terrasVecZ d L x) :=
      countTruePrefixZ_eq_countTrue (by omega)
    have hcar_succ : carryTerras (terrasVecZ d (L + 1) x) =
        if y % 2 ≠ 0 then 3 * carryTerras (terrasVecZ d L x) + 2 ^ L else carryTerras (terrasVecZ d L x) := by
      unfold carryTerras
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, hpref_eq, hlast, decide_eq_true_eq, hpref_L]
      by_cases hy : y % 2 = 0
      · have hne : ¬ (y % 2 ≠ 0) := by omega
        simp only [hne, ↓reduceIte, add_zero, hcnt_succ]
        refine Finset.sum_congr rfl fun i _ => by rw [hpref_lt i]
      · simp only [ne_eq, hy, not_false_eq_true, ↓reduceIte, hcnt_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : terrasVecZ d L x i = true
        · simp only [hi, ↓reduceIte, hpref_lt i]
          have hlt_cnt : countTruePrefix (terrasVecZ d L x) i.val < countTrue (terrasVecZ d L x) := by
            unfold countTruePrefix countTrue
            refine Finset.card_lt_card ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩, ?_⟩
            intro hsub
            have hi_mem : i ∈ Finset.univ.filter (fun j : Fin L => terrasVecZ d L x j = true) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
            have := (Finset.mem_filter.mp (hsub hi_mem)).2.1
            omega
          have hexp : countTrue (terrasVecZ d L x) - countTruePrefix (terrasVecZ d L x) i.val =
              (countTrue (terrasVecZ d L x) - 1 - countTruePrefix (terrasVecZ d L x) i.val) + 1 := by omega
          rw [hexp, pow_succ']; ring
        · simp only [hi, Bool.false_eq_true, ↓reduceIte, mul_zero]
    rw [hstep_it, hcnt_succ, hcar_succ, pow_succ']
    by_cases hy : y % 2 = 0
    · have hT : T_comp_d d y = y / 2 := by unfold T_comp_d; simp only [hy, ↓reduceIte]
      have h2T : 2 * T_comp_d d y = y := by rw [hT]; omega
      simp only [ne_eq, hy, not_true_eq_false, ↓reduceIte, add_zero]
      calc 2 * (2 : ℤ) ^ L * T_comp_d d y = (2 : ℤ) ^ L * (2 * T_comp_d d y) := by ring
        _ = (2 : ℤ) ^ L * y := by rw [h2T]
        _ = (3 : ℤ) ^ countTrue (terrasVecZ d L x) * x + d * (carryTerras (terrasVecZ d L x) : ℤ) := ih
    · have hT : T_comp_d d y = (3 * y + d) / 2 := by unfold T_comp_d; simp only [hy, ↓reduceIte]
      have h2T : 2 * T_comp_d d y = 3 * y + d := by rw [hT]; omega
      simp only [ne_eq, hy, not_false_eq_true, ↓reduceIte]
      push_cast
      calc 2 * (2 : ℤ) ^ L * T_comp_d d y = (2 : ℤ) ^ L * (2 * T_comp_d d y) := by ring
        _ = (2 : ℤ) ^ L * (3 * y + d) := by rw [h2T]
        _ = 3 * ((2 : ℤ) ^ L * y) + d * (2 : ℤ) ^ L := by ring
        _ = 3 * ((3 : ℤ) ^ countTrue (terrasVecZ d L x) * x + d * (carryTerras (terrasVecZ d L x) : ℤ)) +
            d * (2 : ℤ) ^ L := by rw [ih]
        _ = (3 : ℤ) ^ (countTrue (terrasVecZ d L x) + 1) * x +
            d * (3 * (carryTerras (terrasVecZ d L x) : ℤ) + (2 : ℤ) ^ L) := by rw [pow_succ]; ring

private lemma sharp_carry_boundZ {d : ℤ} {L : ℕ} {m : ℤ}
    (hpref : ∀ s : ℕ, 1 ≤ s → s < L → 2 ^ s ≤ 3 ^ countTrue (terrasVecZ d s m)) :
    3 * carryTerras (terrasVecZ d L m) ≤
      countTrue (terrasVecZ d L m) * 3 ^ countTrue (terrasVecZ d L m) := by
  set K := countTrue (terrasVecZ d L m)
  have hpref_ok : ∀ i : Fin L, 2 ^ i.val ≤ 3 ^ countTruePrefix (terrasVecZ d L m) i.val := by
    intro i
    cases hi : i.val with
    | zero => exact Nat.one_le_pow _ _ (by norm_num)
    | succ s =>
      rw [countTruePrefixZ_eq_countTrue (by omega)]
      exact hpref (s + 1) (by omega) (by omega)
  unfold carryTerras
  rw [Finset.mul_sum]
  calc ∑ i : Fin L,
      3 * (if terrasVecZ d L m i = true then 3 ^ (K - 1 - countTruePrefix (terrasVecZ d L m) i.val) * 2 ^ i.val else 0)
      = ∑ i ∈ Finset.univ.filter (fun j : Fin L => terrasVecZ d L m j = true),
          3 * (3 ^ (K - 1 - countTruePrefix (terrasVecZ d L m) i.val) * 2 ^ i.val) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> simp
    _ ≤ ∑ _i ∈ Finset.univ.filter (fun j : Fin L => terrasVecZ d L m j = true), 3 ^ K := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_true : terrasVecZ d L m i = true := (Finset.mem_filter.mp hi).2
          have hlt_cnt : countTruePrefix (terrasVecZ d L m) i.val < K := by
            unfold K countTruePrefix countTrue
            refine Finset.card_lt_card ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩, ?_⟩
            intro hsub
            have hi_mem : i ∈ Finset.univ.filter (fun j : Fin L => terrasVecZ d L m j = true) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_true⟩
            have := (Finset.mem_filter.mp (hsub hi_mem)).2.1
            omega
          calc 3 * (3 ^ (K - 1 - countTruePrefix (terrasVecZ d L m) i.val) * 2 ^ i.val)
              ≤ 3 * (3 ^ (K - 1 - countTruePrefix (terrasVecZ d L m) i.val) * 3 ^ countTruePrefix (terrasVecZ d L m) i.val) :=
                Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ (hpref_ok i))
            _ = 3 ^ (1 + (K - 1 - countTruePrefix (terrasVecZ d L m) i.val) + countTruePrefix (terrasVecZ d L m) i.val) := by
                rw [pow_add, pow_add, pow_one]; ring
            _ = 3 ^ K := by congr 1; omega
    _ = K * 3 ^ K := by rw [Finset.sum_const, smul_eq_mul]; rfl

/-- **Headline Theorem 5 (`theorem_BT1_propE_sign_dichotomy_and_propF_criterionE`):**
1. **Proposition E (`d > 0` odd):** For every `m ≥ 1` with `∀ i, m ≤ (T_comp_d d)^[i] m` and minimal
   first passage `t ≥ 1` (`3^K < 2^t`), `3 * m * (2 ^ t - 3 ^ K) ≤ d * (K : ℤ) * 3 ^ K`.
2. **Proposition E (`d < 0` odd):** For every `m ≥ 1` with `∀ i, m ≤ (T_comp_d d)^[i] m`, NO `t ≥ 1`
   has `3 ^ countTrue (terrasVecZ d t m) < 2 ^ t` (so all `3x - 1` future minima live in `(A)`).
3. **Proposition F (Criterion E for first-passage prefixes):** If `m ≥ 1` is odd, `s < u`,
   `∀ r ∈ [1, u], 2 ^ r < 3 ^ k_r(m)`, and `terrasVec a (T_comp^[s] m) = terrasVec a (T_comp^[u] m)`,
   then EITHER `T_comp^[s] m = T_comp^[u] m`, OR
   `(2 : ℝ) ^ a < ((m : ℝ) + (k_u(m) : ℝ) / 3) * max ((3 : ℝ) ^ k_s(m) / (2 : ℝ) ^ s) ((3 : ℝ) ^ k_u(m) / (2 : ℝ) ^ u)`. -/
theorem theorem_BT1_propE_sign_dichotomy_and_propF_criterionE :
    (∀ (d : ℤ), 0 < d → d % 2 ≠ 0 → ∀ (m : ℤ), 1 ≤ m → (∀ i : ℕ, m ≤ (T_comp_d d)^[i] m) →
      ∀ (t : ℕ), 1 ≤ t → 3 ^ countTrue (terrasVecZ d t m) < 2 ^ t →
        (∀ r : ℕ, 1 ≤ r → r < t → 2 ^ r ≤ 3 ^ countTrue (terrasVecZ d r m)) →
        3 * m * ((2 : ℤ) ^ t - (3 : ℤ) ^ countTrue (terrasVecZ d t m)) ≤
          d * (countTrue (terrasVecZ d t m) : ℤ) * (3 : ℤ) ^ countTrue (terrasVecZ d t m)) ∧
    (∀ (d : ℤ), d < 0 → d % 2 ≠ 0 → ∀ (m : ℤ), 1 ≤ m → (∀ i : ℕ, m ≤ (T_comp_d d)^[i] m) →
      ∀ (t : ℕ), 1 ≤ t → ¬ (3 ^ countTrue (terrasVecZ d t m) < 2 ^ t)) ∧
    (∀ (m s u a : ℕ), 1 ≤ m → m % 2 = 1 → s < u →
      (∀ r : ℕ, 1 ≤ r → r ≤ u → 2 ^ r < 3 ^ countTrue (terrasVec r m)) →
      terrasVec a (T_comp^[s] m) = terrasVec a (T_comp^[u] m) →
      T_comp^[s] m = T_comp^[u] m ∨
        ((2 : ℝ) ^ a < ((m : ℝ) + (countTrue (terrasVec u m) : ℝ) / 3) *
          max ((3 : ℝ) ^ countTrue (terrasVec s m) / (2 : ℝ) ^ s)
              ((3 : ℝ) ^ countTrue (terrasVec u m) / (2 : ℝ) ^ u))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Prop E (`d > 0`)
    intro d hd_pos hd_odd m hm1 hfmin t ht1 hlt hmin
    have hid := terrasZ_affine_identity hd_odd t m
    have hcar : (3 : ℤ) * (carryTerras (terrasVecZ d t m) : ℤ) ≤
        (countTrue (terrasVecZ d t m) : ℤ) * (3 : ℤ) ^ countTrue (terrasVecZ d t m) := by
      exact_mod_cast sharp_carry_boundZ hmin
    have h2m : (2 : ℤ) ^ t * m ≤ (2 : ℤ) ^ t * (T_comp_d d)^[t] m :=
      mul_le_mul_of_nonneg_left (hfmin t) (by positivity)
    rw [hid] at h2m
    have hdiff : m * ((2 : ℤ) ^ t - (3 : ℤ) ^ countTrue (terrasVecZ d t m)) ≤
        d * (carryTerras (terrasVecZ d t m) : ℤ) := by linarith
    have hmul3 : 3 * (m * ((2 : ℤ) ^ t - (3 : ℤ) ^ countTrue (terrasVecZ d t m))) ≤
        3 * (d * (carryTerras (terrasVecZ d t m) : ℤ)) := by linarith
    have hdc : d * (3 * (carryTerras (terrasVecZ d t m) : ℤ)) ≤
        d * ((countTrue (terrasVecZ d t m) : ℤ) * (3 : ℤ) ^ countTrue (terrasVecZ d t m)) :=
      mul_le_mul_of_nonneg_left hcar hd_pos.le
    linarith
  · -- Part 2: Prop E (`d < 0`)
    intro d hd_neg hd_odd m hm1 hfmin t ht1 hlt
    have hid := terrasZ_affine_identity hd_odd t m
    have h2m : (2 : ℤ) ^ t * m ≤ (2 : ℤ) ^ t * (T_comp_d d)^[t] m :=
      mul_le_mul_of_nonneg_left (hfmin t) (by positivity)
    rw [hid] at h2m
    have hdc : d * (carryTerras (terrasVecZ d t m) : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hd_neg.le (Nat.cast_nonneg _)
    have h3lt2 : (3 : ℤ) ^ countTrue (terrasVecZ d t m) < (2 : ℤ) ^ t := by exact_mod_cast hlt
    have h3m_lt : (3 : ℤ) ^ countTrue (terrasVecZ d t m) * m < (2 : ℤ) ^ t * m :=
      mul_lt_mul_of_pos_right h3lt2 (by omega)
    linarith
  · -- Part 3: Prop F (Criterion E for first-passage prefixes)
    intro m s u a hm1 _ hsu hgt hvec
    by_cases heq : T_comp^[s] m = T_comp^[u] m
    · exact Or.inl heq
    · right
      have hmod : T_comp^[s] m % 2 ^ a = T_comp^[u] m % 2 ^ a :=
        mod_two_pow_eq_of_terrasVec_eq a _ _ hvec
      have hpos_s : 1 ≤ T_comp^[s] m := Tcomp_iter_pos hm1 s
      have hpos_u : 1 ≤ T_comp^[u] m := Tcomp_iter_pos hm1 u
      have h2a_lt_max : (2 ^ a : ℕ) < max (T_comp^[s] m) (T_comp^[u] m) := by
        have hlt_or : T_comp^[s] m < T_comp^[u] m ∨ T_comp^[u] m < T_comp^[s] m := by omega
        rcases hlt_or with h1 | h1
        · have hdvd : 2 ^ a ∣ T_comp^[u] m - T_comp^[s] m :=
            (Nat.modEq_iff_dvd' h1.le).mp hmod
          have hge : 2 ^ a ≤ T_comp^[u] m - T_comp^[s] m :=
            Nat.le_of_dvd (by omega) hdvd
          exact lt_of_le_of_lt (by omega : 2 ^ a ≤ T_comp^[u] m - 1) (lt_of_lt_of_le (by omega) (le_max_right _ _))
        · have hdvd : 2 ^ a ∣ T_comp^[s] m - T_comp^[u] m :=
            (Nat.modEq_iff_dvd' h1.le).mp hmod.symm
          have hge : 2 ^ a ≤ T_comp^[s] m - T_comp^[u] m :=
            Nat.le_of_dvd (by omega) hdvd
          exact lt_of_le_of_lt (by omega : 2 ^ a ≤ T_comp^[s] m - 1) (lt_of_lt_of_le (by omega) (le_max_left _ _))
      have hbound_i : ∀ i : ℕ, i ≤ u →
          (T_comp^[i] m : ℝ) ≤
            ((m : ℝ) + (countTrue (terrasVec u m) : ℝ) / 3) *
              ((3 : ℝ) ^ countTrue (terrasVec i m) / (2 : ℝ) ^ i) := by
        intro i hiu
        have hid : (2 : ℝ) ^ i * (T_comp^[i] m : ℝ) =
            (3 : ℝ) ^ countTrue (terrasVec i m) * (m : ℝ) + (carryTerras (terrasVec i m) : ℝ) := by
          exact_mod_cast terras_affine_identity_bt1 i m
        have hcar : 3 * carryTerras (terrasVec i m) ≤
            countTrue (terrasVec i m) * 3 ^ countTrue (terrasVec i m) :=
          sharp_carry_bound fun r hr1 hri => (hgt r hr1 (by omega)).le
        have hcarR : (carryTerras (terrasVec i m) : ℝ) ≤
            ((countTrue (terrasVec u m) : ℝ) / 3) * (3 : ℝ) ^ countTrue (terrasVec i m) := by
          have h1 : (3 : ℝ) * (carryTerras (terrasVec i m) : ℝ) ≤
              (countTrue (terrasVec i m) : ℝ) * (3 : ℝ) ^ countTrue (terrasVec i m) := by
            exact_mod_cast hcar
          have hmono : (countTrue (terrasVec i m) : ℝ) ≤ (countTrue (terrasVec u m) : ℝ) := by
            exact_mod_cast countTrue_terrasVec_mono hiu
          have h2 : (countTrue (terrasVec i m) : ℝ) * (3 : ℝ) ^ countTrue (terrasVec i m) ≤
              (countTrue (terrasVec u m) : ℝ) * (3 : ℝ) ^ countTrue (terrasVec i m) :=
            mul_le_mul_of_nonneg_right hmono (by positivity)
          linarith
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
        rw [mul_div_assoc', le_div_iff₀ h2pos]
        linarith
      have h2a_ltR : ((2 : ℝ) ^ a) < max (T_comp^[s] m : ℝ) (T_comp^[u] m : ℝ) := by
        have h1 : ((2 ^ a : ℕ) : ℝ) < ((max (T_comp^[s] m) (T_comp^[u] m) : ℕ) : ℝ) := by
          exact_mod_cast h2a_lt_max
        simpa [Nat.cast_max] using h1
      have hfactor_nn : (0 : ℝ) ≤ (m : ℝ) + (countTrue (terrasVec u m) : ℝ) / 3 := by positivity
      have hmax_le : max (T_comp^[s] m : ℝ) (T_comp^[u] m : ℝ) ≤
          ((m : ℝ) + (countTrue (terrasVec u m) : ℝ) / 3) *
            max ((3 : ℝ) ^ countTrue (terrasVec s m) / (2 : ℝ) ^ s)
                ((3 : ℝ) ^ countTrue (terrasVec u m) / (2 : ℝ) ^ u) := by
        refine max_le ?_ ?_
        · exact le_trans (hbound_i s hsu.le) (mul_le_mul_of_nonneg_left (le_max_left _ _) hfactor_nn)
        · exact le_trans (hbound_i u le_rfl) (mul_le_mul_of_nonneg_left (le_max_right _ _) hfactor_nn)
      exact lt_of_lt_of_le h2a_ltR hmax_le

end Collatz.Wave298.BakerFreeFirstPassageAndConjectureReduction

#print axioms Collatz.Wave298.BakerFreeFirstPassageAndConjectureReduction.theorem_BT1_lemma1_first_passage_sharp_carry
#print axioms Collatz.Wave298.BakerFreeFirstPassageAndConjectureReduction.theorem_BT1_finite_check_K_le_41_and_m_le_1185
#print axioms Collatz.Wave298.BakerFreeFirstPassageAndConjectureReduction.theorem_BT1_theoremA_baker_free_K42_implies_collatz_conjecture
#print axioms Collatz.Wave298.BakerFreeFirstPassageAndConjectureReduction.theorem_BT1_theoremD_conjecture_iff_decomposition
#print axioms Collatz.Wave298.BakerFreeFirstPassageAndConjectureReduction.theorem_BT1_propE_sign_dichotomy_and_propF_criterionE
