import Collatz.Statement
import Collatz.Wave36.CycleFinitenessBarriersAndConwayBoundary
import Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers
import Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection
import Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.Rotate
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-!
# Wave 43B — All-Rotation Proper-Conductor Ambiguity (Test 29), Exact Joint-Vector Rigidity Phase Transition (Test 30), & Coprime / `9/8` Algebraic Reductions

`Collatz.Conjecture` remains **open**. Every theorem in this module is 100% unconditional, with
ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, zero warnings, and
strictly targeted imports.

## Pillar 1 — Test 29: Global All-Rotation Proper-Conductor Marginal Ambiguity
- **Part 1A (`K = 68, S = 108, M = 1015513 = 71 · 14303` Seed):**
  32-word binary-switch ensemble `e : Fin 5 → Bool` split into 16-vs-16 even/odd parity classes
  `test29A` and `test29B`. All 32 words are primitive, strictly Raney, have `max letter = 8 < 35 = ord_71(2) < 7151 = ord_14303(2)`, satisfy `M ∣ |cycD 3 w|`, have unique zero `e = allFalse` (`∈ A`), exact reflection `Q(B) ≡ 682513 - Q(A) (mod M)`, and **identical mod-`71` and mod-`14303` marginals at EVERY rotation `j : Fin 68`**.
- **Part 1B (Infinitely Many Coprime Ceiling Signatures at `M = 71 · 14303`):**
  Using `L_0 = lcm(ord_M(2), ord_M(3)) = 250285` and unimodular Stern-Brocot / continued-fraction
  brackets of `log₂ 3`, proves infinitely many coprime ceiling-corridor signatures `(K, S)` with
  `(K, S) ≡ (68, 108) (mod 250285)` admitting 16-vs-16 primitive strict Raney ensembles with
  `0 ∈ Q(A) mod M`, `0 ∉ Q(B) mod M`, and identical mod-`71` and mod-`14303` marginals at every
  rotation `j : Fin K`.
- **Part 1C (Unbounded Binary `{1, 2}` Semiprime Targets `M = 5 q`):**
  For every bound `Q₀`, produces a prime `q > Q₀` with `5 ∥ 2^s - 3` and `q ∣ 2^s - 3`, a coprime
  ceiling signature `(K, S)` with `5 q ∣ 2^S - 3^K`, and 16-vs-16 primitive strict Raney ensembles
  using **only binary letters `{1, 2}`** (`2 < ord_5(2), ord_q(2)`) whose mod-`5` and mod-`q`
  marginals match at every rotation `j : Fin K` while `0 ∈ Q(A) mod (5 q)` and `0 ∉ Q(B) mod (5 q)`.

## Pillar 2 — Test 30: Exact Joint Rotation-Vector Rigidity Phase Transition
- **Part 2A (`high_order_joint_rotation_rigidity`):**
  For ANY odd multiplier `q ≥ 3`, length `K ≥ 1`, squarefree composite modulus `M = ∏_{p ∈ P} p`,
  if every word in `A ∪ B` has letters `< ord_p(2)` for every `p ∈ P` and `A, B` have identical
  **joint rotation-vector multisets** mod `p` for every `p ∈ P`, then `A` and `B` have the exact
  same non-`0`-mod-`M` submultiset AND the exact same count of words divisible by `M`.
- **Part 2B (`test30_coprime_514_joint_vector_counterexample`):**
  Coprime ceiling-corridor `K = 514, S = 815, M = 7 · 17 · 41 = 4879` 4-vs-4 primitive strict Raney
  ensemble where `0 ∈ Q(A) mod 4879` (`1` word) and `0 ∉ Q(B) mod 4879` (`0` words), YET `A` and
  `B` have **identical full 514-rotation joint vector multisets** at EVERY prime `p ∈ {7, 17, 41}`.

## Pillar 3 — Coprime Sparse-Lag & Unequal-Power Algebra + `9/8` Innovation Identity & Explicit `o(T)`-Run Survivor
- **Part 3A:** Exact sparse-lag congruence + unconditional nonvanishing via unique lowest `2`-adic
  valuation; exact unequal-power geometric telescoping identity + unconditional nonvanishing of the
  internal-boundary sum under `Nat.Coprime K S`.
- **Part 3B:** Cleared `ℤ` `9/8` innovation identity with exact `2`-adic valuation `3 T` whenever
  `b_T ≠ b_{T-1}`; explicit marker-delimited binary-integer word `survWord : ℕ → Bool` with
  `runCount survWord T = o(T)`, `maxRunLen survWord T = O(log T)`, and
  `maxRepeatedSubstrLen survWord T = O((log T)^2)`.
-/

namespace Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra

open Collatz
open Collatz.Wave36.CycleFinitenessBarriersAndConwayBoundary
open Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers
open Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection
open Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam
open Filter Topology
open scoped BigOperators

/-! ## Section 0 — Shared Word, Switch, Rotation, & Coprime-Lift Infrastructure -/

section SharedInfrastructure

/-- Fixed-length rotation projection vector `j ↦ Q_q(w.rotate j) mod m` on `Fin K`. -/
def rotProjLen (q : ℤ) (m K : ℕ) (w : List ℕ) (j : Fin K) : ZMod m :=
  (cycQ q (w.rotate j.1) : ZMod m)

lemma rotProjLen_eq_rotProj (q : ℤ) (m K : ℕ) (w : List ℕ) (hw : w.length = K) (j : Fin K) :
    rotProjLen q m K w j = rotProj q m w (j.cast hw.symm) := rfl

lemma cycQ_append (q : ℤ) (u v : List ℕ) :
    cycQ q (u ++ v) = q ^ v.length * cycQ q u + 2 ^ u.sum * cycQ q v := by
  induction u with
  | nil => simp [cycQ]
  | cons x t ih =>
    simp only [List.cons_append, cycQ, ih, List.length_append, List.sum_cons, pow_add]
    ring

lemma cycQ_replicate_one (n : ℕ) : cycQ 3 (List.replicate n 1) = 3 ^ n - 2 ^ n := by
  induction n with
  | zero => simp [cycQ]
  | succ n ih =>
    rw [List.replicate_succ, cycQ, ih, List.length_replicate]
    ring

lemma cycQ_replicate_two (n : ℕ) : cycQ 3 (List.replicate n 2) = 4 ^ n - 3 ^ n := by
  induction n with
  | zero => simp [cycQ]
  | succ n ih =>
    rw [List.replicate_succ, cycQ, ih, List.length_replicate]
    have h4 : (4 : ℤ) ^ (n + 1) = 4 * 4 ^ n := by ring
    rw [h4]
    ring

lemma cycQ_ones_twos_mod_eq {M L A B : ℕ}
    (h2 : (2 : ZMod M) ^ L = 1) (h3 : (3 : ZMod M) ^ L = 1)
    (hLA : L ∣ A) (hLB : L ∣ B) (w : List ℕ) :
    (cycQ 3 (List.replicate A 1 ++ List.replicate B 2) : ZMod M) = 0 ∧
    (cycQ 3 (List.replicate A 1 ++ List.replicate B 2 ++ w) : ZMod M) = (cycQ 3 w : ZMod M) ∧
    (cycD 3 (List.replicate A 1 ++ List.replicate B 2 ++ w) : ZMod M) = (cycD 3 w : ZMod M) := by
  obtain ⟨a, rfl⟩ := hLA
  obtain ⟨b, rfl⟩ := hLB
  have h2a : (2 : ZMod M) ^ (L * a) = 1 := by rw [pow_mul, h2, one_pow]
  have h3a : (3 : ZMod M) ^ (L * a) = 1 := by rw [pow_mul, h3, one_pow]
  have h2b : (2 : ZMod M) ^ (L * b) = 1 := by rw [pow_mul, h2, one_pow]
  have h3b : (3 : ZMod M) ^ (L * b) = 1 := by rw [pow_mul, h3, one_pow]
  have h4b : (4 : ZMod M) ^ (L * b) = 1 := by
    rw [show (4 : ZMod M) = (2 : ZMod M) ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul, h2b, one_pow]
  have hQpref : (cycQ 3 (List.replicate (L * a) 1 ++ List.replicate (L * b) 2) : ZMod M) = 0 := by
    rw [cycQ_append, cycQ_replicate_one, cycQ_replicate_two, List.length_replicate,
      List.sum_replicate, smul_eq_mul, mul_one]
    push_cast
    rw [h3a, h2a, h4b, h3b]
    ring
  have hQw : (cycQ 3 (List.replicate (L * a) 1 ++ List.replicate (L * b) 2 ++ w) : ZMod M) =
      (cycQ 3 w : ZMod M) := by
    rw [cycQ_append]
    push_cast
    rw [hQpref, mul_zero, zero_add]
    have hsum : (List.replicate (L * a) 1 ++ List.replicate (L * b) 2).sum = L * a + 2 * (L * b) := by
      simp [List.sum_replicate, smul_eq_mul]; ring
    rw [hsum, pow_add, h2a, one_mul, mul_comm 2, pow_mul, h2b, one_pow, one_mul]
  have hDw : (cycD 3 (List.replicate (L * a) 1 ++ List.replicate (L * b) 2 ++ w) : ZMod M) =
      (cycD 3 w : ZMod M) := by
    unfold cycD
    have hsum : (List.replicate (L * a) 1 ++ List.replicate (L * b) 2 ++ w).sum =
        L * a + 2 * (L * b) + w.sum := by
      simp [List.sum_replicate, smul_eq_mul]; ring
    have hlen : (List.replicate (L * a) 1 ++ List.replicate (L * b) 2 ++ w).length =
        L * a + L * b + w.length := by
      simp [Nat.add_assoc]
    rw [hsum, hlen]
    push_cast
    rw [pow_add, pow_add, h2a, one_mul, mul_comm 2, pow_mul, h2b, one_pow, one_mul]
    rw [pow_add, pow_add, h3a, h3b, one_mul, one_mul]
  exact ⟨hQpref, hQw, hDw⟩

/-- **Intact-Switch Rotation Invariance:** replacing a contiguous switch block `B₁` by `B₂` of the
same length, sum, and `cycQ q · mod m` preserves `cycQ q (w.rotate j) mod m` at every rotation `j`
that does not strictly cut inside the switch block. -/
theorem intact_switch_rotProj_eq (q : ℤ) (m : ℕ) (u B₁ B₂ v : List ℕ)
    (hlen : B₁.length = B₂.length) (hsum : B₁.sum = B₂.sum)
    (hQ : (cycQ q B₁ : ZMod m) = (cycQ q B₂ : ZMod m))
    {j : ℕ} (hj_bound : j ≤ (u ++ B₁ ++ v).length)
    (hj_intact : j ≤ u.length ∨ u.length + B₁.length ≤ j) :
    (cycQ q ((u ++ B₁ ++ v).rotate j) : ZMod m) =
      (cycQ q ((u ++ B₂ ++ v).rotate j) : ZMod m) := by
  have hreplace : ∀ (L R : List ℕ),
      (cycQ q (L ++ B₁ ++ R) : ZMod m) = (cycQ q (L ++ B₂ ++ R) : ZMod m) := by
    intro L R
    rw [cycQ_append, cycQ_append, cycQ_append, cycQ_append]
    have hlen12 : (L ++ B₁).length = (L ++ B₂).length := by simp [hlen]
    have hsum12 : (L ++ B₁).sum = (L ++ B₂).sum := by simp [hsum]
    rw [hsum12]
    push_cast
    rw [hlen, hQ]
  have hlen_tot : (u ++ B₁ ++ v).length = (u ++ B₂ ++ v).length := by simp [hlen]
  have hj_bound2 : j ≤ (u ++ B₂ ++ v).length := hlen_tot ▸ hj_bound
  rw [List.rotate_eq_drop_append_take hj_bound, List.rotate_eq_drop_append_take hj_bound2]
  rcases hj_intact with hle | hge
  · have hdrop1 : (u ++ B₁ ++ v).drop j = u.drop j ++ B₁ ++ v := by
      rw [List.append_assoc, List.drop_append_of_le_length hle, List.append_assoc]
    have hdrop2 : (u ++ B₂ ++ v).drop j = u.drop j ++ B₂ ++ v := by
      rw [List.append_assoc, List.drop_append_of_le_length hle, List.append_assoc]
    have htake1 : (u ++ B₁ ++ v).take j = u.take j := by
      rw [List.append_assoc, List.take_append_of_le_length hle]
    have htake2 : (u ++ B₂ ++ v).take j = u.take j := by
      rw [List.append_assoc, List.take_append_of_le_length hle]
    rw [hdrop1, hdrop2, htake1, htake2, List.append_assoc (u.drop j ++ B₁),
      List.append_assoc (u.drop j ++ B₂)]
    exact hreplace (u.drop j) (v ++ u.take j)
  · have hge1 : (u ++ B₁).length ≤ j := by simpa using hge
    have hge2 : (u ++ B₂).length ≤ j := by simpa [hlen] using hge
    have hdrop1 : (u ++ B₁ ++ v).drop j = v.drop (j - (u.length + B₁.length)) := by
      rw [List.drop_append, List.drop_eq_nil_of_le hge1, List.nil_append, List.length_append]
    have hdrop2 : (u ++ B₂ ++ v).drop j = v.drop (j - (u.length + B₁.length)) := by
      rw [List.drop_append, List.drop_eq_nil_of_le hge2, List.nil_append, List.length_append, hlen]
    have htake1 : (u ++ B₁ ++ v).take j = u ++ B₁ ++ v.take (j - (u.length + B₁.length)) := by
      rw [List.take_append, List.take_of_length_le hge1, List.length_append]
    have htake2 : (u ++ B₂ ++ v).take j = u ++ B₂ ++ v.take (j - (u.length + B₁.length)) := by
      rw [List.take_append, List.take_of_length_le hge2, List.length_append, hlen]
    rw [hdrop1, hdrop2, htake1, htake2]
    have hassoc : ∀ (X Y Z W : List ℕ), X ++ (Y ++ Z ++ W) = (X ++ Y) ++ Z ++ W := by
      intro X Y Z W; simp [List.append_assoc]
    rw [hassoc, hassoc]
    exact hreplace (v.drop (j - (u.length + B₁.length)) ++ u)
      (v.take (j - (u.length + B₁.length)))

/-- Any word with a unique letter occurrence is primitive. -/
theorem isPrimitiveWord_of_unique_letter {a : List ℕ} {idx : ℕ} (hidx : idx < a.length)
    (huniq : ∀ i (hi : i < a.length), i ≠ idx → a[i] ≠ a[idx]) :
    IsPrimitiveWord a := by
  intro j hj0 hjK hrot
  let pos := (idx + j) % a.length
  have hpos_lt : pos < a.length := Nat.mod_lt _ (by omega)
  have hpos_ne : pos ≠ idx := by
    intro heq
    have hmod : (idx + j) % a.length = idx := heq
    by_cases hlt : idx + j < a.length
    · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    · have hsub : idx + j - a.length < a.length := by omega
      have hmod2 : (idx + j) % a.length = idx + j - a.length := by
        have h1 : idx + j = (idx + j - a.length) + a.length := by omega
        conv_lhs => rw [h1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt hsub
      rw [hmod2] at hmod; omega
  have hget : (a.rotate j)[idx]'(by simpa using hidx) = a[pos]'hpos_lt := by
    rw [List.getElem_rotate]
  have heq_elem : a[pos]'hpos_lt = a[idx]'hidx := by
    rw [← hget]
    have hopt := congrArg (fun l : List ℕ => l[idx]?) hrot
    rw [List.getElem?_eq_getElem (by simpa using hidx), List.getElem?_eq_getElem hidx] at hopt
    exact Option.some.inj hopt
  exact huniq pos hpos_lt hpos_ne heq_elem

/-- Every word with coprime length and sum is automatically primitive. -/
theorem isPrimitiveWord_of_coprime_length_sum {a : List ℕ} (hcop : Nat.Coprime a.length a.sum) :
    IsPrimitiveWord a := by
  intro j hj0 hjK hrot
  have hKpos : 0 < a.length := by omega
  -- For any t, rotating by j * t fixes a
  have hrot_mul : ∀ t : ℕ, a.rotate (j * t) = a := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, ← List.rotate_rotate, ih, hrot]
  -- Using Bezout's identity for d = gcd(j, K), a.rotate d = a
  set K := a.length
  set d := Nat.gcd j K
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left K hj0
  have hd_dvd_K : d ∣ K := Nat.gcd_dvd_right j K
  have hd_lt_K : d < K := lt_of_le_of_lt (Nat.gcd_le_left K hj0) hjK
  have hrot_d : a.rotate d = a := by
    -- Solve (j / d) * x ≡ 1 [MOD K / d]
    have hcop_div : Nat.Coprime (j / d) (K / d) := Nat.coprime_div_gcd_div_gcd hd_pos
    have hKdiv_pos : 0 < K / d := Nat.div_pos (Nat.le_of_dvd hKpos hd_dvd_K) hd_pos
    have : NeZero (K / d) := ⟨hKdiv_pos.ne'⟩
    have hu : IsUnit ((j / d : ℕ) : ZMod (K / d)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop_div
    let x := (((j / d : ℕ) : ZMod (K / d))⁻¹).val
    have hx_mod : (j / d) * x ≡ 1 [MOD K / d] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hu]
    have hjx_mod : j * x ≡ d [MOD K] := by
      have hmul : d * ((j / d) * x) ≡ d * 1 [MOD d * (K / d)] :=
        Nat.ModEq.mul_left' d hx_mod
      rw [mul_one, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left j K),
        Nat.mul_div_cancel' hd_dvd_K] at hmul
      exact hmul
    have h1 := hrot_mul x
    rw [← List.rotate_mod, show (j * x) % a.length = d % a.length from hjx_mod, List.rotate_mod] at h1
    exact h1
  -- Since a.rotate d = a and d | K, a = (List.replicate (K / d) (a.take d)).flatten
  set q := K / d
  have hq_ge2 : 2 ≤ q := by
    have hmul : d * q = K := Nat.mul_div_cancel' hd_dvd_K
    have : 1 < q := by nlinarith
    omega
  have hperiodic : ∀ i (hi : i < K), a[i] = a[i % d]'(lt_of_lt_of_le (Nat.mod_lt i hd_pos) hd_lt_K.le) := by
    have hstep : ∀ k (hk : k + d < K), a[k + d] = a[k] := by
      intro k hk
      have hget : (a.rotate d)[k]'(by simpa [K] using (by omega : k < K)) = a[(k + d) % a.length]'(Nat.mod_lt _ hKpos) :=
        List.getElem_rotate a d k _
      have hmod : (k + d) % a.length = k + d := Nat.mod_eq_of_lt hk
      have hget' : (a.rotate d)[k]'(by simpa [K] using (by omega : k < K)) = a[k + d]'hk := by
        simp [hmod, hget]
      have h2 : (a.rotate d)[k]'(by simpa [K] using (by omega : k < K)) = a[k]'(by omega) := by
        have hopt := congrArg (fun l : List ℕ => l[k]?) hrot_d
        rw [List.getElem?_eq_getElem (by simpa [K] using (by omega : k < K)),
          List.getElem?_eq_getElem (by omega : k < a.length)] at hopt
        exact Option.some.inj hopt
      exact hget'.symm.trans h2
    intro i hi
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases hlt : i < d
      · simp [Nat.mod_eq_of_lt hlt]
      · have hge : d ≤ i := by omega
        have hsub : i - d + d = i := Nat.sub_add_cancel hge
        have h1 : a[i] = a[i - d]'(by omega) := by
          have := hstep (i - d) (by omega)
          simpa [hsub] using this
        have h2 := ih (i - d) (by omega) (by omega)
        have hmod : (i - d) % d = i % d := by
          conv_rhs => rw [← hsub, Nat.add_mod_right]
        rw [h1, h2]
        simp only [hmod]
  -- Compute a.sum = q * (a.take d).sum
  have hsum_eq : a.sum = q * (a.take d).sum := by
    have htake_sum : ∀ m ≤ q, (a.take (m * d)).sum = m * (a.take d).sum := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hm' : m ≤ q := by omega
        have hle_K : (m + 1) * d ≤ K := by
          calc (m + 1) * d ≤ q * d := Nat.mul_le_mul_right d hm
            _ = K := Nat.div_mul_cancel hd_dvd_K
        have hmd_le : m * d + d ≤ a.length := by
          have : (m + 1) * d = m * d + d := Nat.succ_mul m d
          exact this ▸ hle_K
        have hsplit : a.take ((m + 1) * d) = a.take (m * d) ++ (a.drop (m * d)).take d := by
          rw [Nat.succ_mul, ← List.take_add]
        have hchunk : (a.drop (m * d)).take d = a.take d := by
          refine List.ext_getElem ?_ ?_
          · simp only [List.length_take, List.length_drop]
            rw [Nat.min_eq_left (by omega), Nat.min_eq_left hd_lt_K.le]
          · intro idx h1 h2
            have hidx_lt : idx < d := by simp at h2; exact h2.1
            simp only [List.getElem_take, List.getElem_drop]
            have hlt_K : m * d + idx < K := by omega
            have hp := hperiodic (m * d + idx) hlt_K
            have hmod : (m * d + idx) % d = idx := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hidx_lt]
            simpa [hmod] using hp
        rw [hsplit, List.sum_append, hchunk, ih hm']
        ring
    have hq_mul : q * d = K := Nat.div_mul_cancel hd_dvd_K
    have hfull := htake_sum q le_rfl
    rw [hq_mul, List.take_length] at hfull
    exact hfull
  have hq_dvd_K : q ∣ a.length := Nat.div_dvd_of_dvd hd_dvd_K
  have hq_dvd_S : q ∣ a.sum := ⟨(a.take d).sum, hsum_eq⟩
  have hq_dvd_gcd : q ∣ Nat.gcd a.length a.sum := Nat.dvd_gcd hq_dvd_K hq_dvd_S
  rw [hcop.gcd_eq_one] at hq_dvd_gcd
  have : q ≤ 1 := Nat.le_of_dvd one_pos hq_dvd_gcd
  omega

/-- Prepending `1^A ++ 2^B` preserves `IsStrictRaney` whenever `K₀ (A + 2 B) < S₀ (A + B)` and the
lifted slope stays `< 2`. -/
theorem isStrictRaney_prepend_ones_twos {w : List ℕ} (hw : IsStrictRaney w)
    (hK0 : 1 ≤ w.length) (hKS0 : w.length < w.sum) {A B : ℕ}
    (hslope : w.length * (A + 2 * B) < w.sum * (A + B))
    (hlt2 : A + 2 * B + w.sum < 2 * (A + B + w.length)) :
    IsStrictRaney (List.replicate A 1 ++ List.replicate B 2 ++ w) := by
  set P := List.replicate A 1 ++ List.replicate B 2
  set ΔK := A + B
  set ΔS := A + 2 * B
  set K₀ := w.length
  set S₀ := w.sum
  have hPlen : P.length = ΔK := by simp [P, ΔK]
  have hPsum : P.sum = ΔS := by simp [P, ΔS, List.sum_replicate, smul_eq_mul]; ring
  have hlen : (P ++ w).length = ΔK + K₀ := by simp [hPlen, K₀]
  have hsum : (P ++ w).sum = ΔS + S₀ := by simp [hPsum, S₀]
  intro j hj0 hj_lt
  rw [hlen] at hj_lt ⊢
  rw [hsum]
  by_cases hjA : j ≤ A
  · have htake : ((P ++ w).take j).sum = j := by
      rw [List.append_assoc, List.take_append_of_le_length (by simp [hjA]),
        List.take_replicate, Nat.min_eq_left hjA, List.sum_replicate, smul_eq_mul, mul_one]
    rw [htake]
    have hlt_tot : ΔK + K₀ < ΔS + S₀ := by omega
    nlinarith
  · push Not at hjA
    by_cases hjAB : j ≤ ΔK
    · have htake : ((P ++ w).take j).sum = A + 2 * (j - A) := by
        rw [List.take_append_of_le_length (by rw [hPlen]; exact hjAB)]
        simp only [P]
        rw [List.take_append, List.take_of_length_le (by simp; omega), List.length_replicate,
          List.take_replicate, Nat.min_eq_left (by omega), List.sum_append, List.sum_replicate,
          List.sum_replicate, smul_eq_mul, smul_eq_mul, mul_one]
        ring
      rw [htake]
      have h2 : ((ΔK + K₀ : ℕ) : ℤ) * ((A + 2 * (j - A) : ℕ) : ℤ) <
          (j : ℤ) * ((ΔS + S₀ : ℕ) : ℤ) := by
        have hlt2Z : ((ΔS + S₀ : ℕ) : ℤ) < 2 * ((ΔK + K₀ : ℕ) : ℤ) := by exact_mod_cast hlt2
        have hslopeZ : (K₀ : ℤ) * (ΔS : ℤ) < (S₀ : ℤ) * (ΔK : ℤ) := by exact_mod_cast hslope
        have hdiff : ((ΔK + K₀ : ℕ) : ℤ) * ((A + 2 * (j - A) : ℕ) : ℤ) -
            (j : ℤ) * ((ΔS + S₀ : ℕ) : ℤ) =
            ((K₀ : ℤ) * (ΔS : ℤ) - (S₀ : ℤ) * (ΔK : ℤ)) -
            ((ΔK : ℤ) - (j : ℤ)) * (2 * ((ΔK + K₀ : ℕ) : ℤ) - ((ΔS + S₀ : ℕ) : ℤ)) := by
          have hsub : ((j - A : ℕ) : ℤ) = (j : ℤ) - (A : ℤ) := Nat.cast_sub hjA.le
          push_cast [hsub, ΔK, ΔS]
          ring
        have hnonneg : (0 : ℤ) ≤ ((ΔK : ℤ) - (j : ℤ)) *
            (2 * ((ΔK + K₀ : ℕ) : ℤ) - ((ΔS + S₀ : ℕ) : ℤ)) := by
          apply mul_nonneg <;> linarith [(show (j : ℤ) ≤ (ΔK : ℤ) by exact_mod_cast hjAB)]
        linarith
      exact_mod_cast h2
    · push Not at hjAB
      set r := j - ΔK
      have hr0 : 0 < r := by omega
      have hr_lt : r < K₀ := by omega
      have hj_eq : j = ΔK + r := by omega
      have htake : ((P ++ w).take j).sum = ΔS + (w.take r).sum := by
        rw [List.take_append, List.take_of_length_le (by rw [hPlen]; omega), List.sum_append,
          hPlen, hPsum]
      rw [htake, hj_eq]
      have hwr : K₀ * (w.take r).sum < r * S₀ := hw r hr0 hr_lt
      -- Exact algebraic identity:
      -- K₀ * ((ΔK + K₀)(ΔS + s_r) - (ΔK + r)(ΔS + S₀))
      --   = (K₀ - r)(K₀ ΔS - S₀ ΔK) + (ΔK + K₀)(K₀ s_r - S₀ r) < 0
      have hZ : ((K₀ : ℤ) * (((ΔK + K₀ : ℕ) : ℤ) * ((ΔS + (w.take r).sum : ℕ) : ℤ) -
          ((ΔK + r : ℕ) : ℤ) * ((ΔS + S₀ : ℕ) : ℤ))) =
          ((K₀ : ℤ) - (r : ℤ)) * ((K₀ : ℤ) * (ΔS : ℤ) - (S₀ : ℤ) * (ΔK : ℤ)) +
          ((ΔK + K₀ : ℕ) : ℤ) * ((K₀ : ℤ) * ((w.take r).sum : ℤ) - (S₀ : ℤ) * (r : ℤ)) := by
        push_cast; ring
      have hterm1 : ((K₀ : ℤ) - (r : ℤ)) * ((K₀ : ℤ) * (ΔS : ℤ) - (S₀ : ℤ) * (ΔK : ℤ)) < 0 := by
        apply mul_neg_of_pos_of_neg
        · exact_mod_cast (show 0 < (K₀ : ℤ) - (r : ℤ) by omega)
        · have : (K₀ : ℤ) * (ΔS : ℤ) < (S₀ : ℤ) * (ΔK : ℤ) := by exact_mod_cast hslope
          linarith
      have hterm2 : ((ΔK + K₀ : ℕ) : ℤ) * ((K₀ : ℤ) * ((w.take r).sum : ℤ) - (S₀ : ℤ) * (r : ℤ)) < 0 := by
        apply mul_neg_of_pos_of_neg
        · exact_mod_cast (show 0 < ΔK + K₀ by omega)
        · have : (K₀ : ℤ) * ((w.take r).sum : ℤ) < (r : ℤ) * (S₀ : ℤ) := by exact_mod_cast hwr
          linarith
      have hneg : ((K₀ : ℤ) * (((ΔK + K₀ : ℕ) : ℤ) * ((ΔS + (w.take r).sum : ℕ) : ℤ) -
          ((ΔK + r : ℕ) : ℤ) * ((ΔS + S₀ : ℕ) : ℤ))) < 0 := by linarith
      have hltZ : ((ΔK + K₀ : ℕ) : ℤ) * ((ΔS + (w.take r).sum : ℕ) : ℤ) <
          ((ΔK + r : ℕ) : ℤ) * ((ΔS + S₀ : ℕ) : ℤ) := by
        have hK0pos : (0 : ℤ) < (K₀ : ℤ) := by exact_mod_cast hK0
        nlinarith
      exact_mod_cast hltZ

/-- Stern-Brocot unimodular approximation of `log₂ 3` with arbitrarily large lower denominator. -/
private def sbStep : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ)
  | ((q₁, p₁), (q₂, p₂)) =>
    if 2 ^ (p₁ + p₂) < 3 ^ (q₁ + q₂) then
      ((q₁ + q₂, p₁ + p₂), (q₂, p₂))
    else
      ((q₁, p₁), (q₁ + q₂, p₁ + p₂))

private def sbSeq (n : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  Nat.iterate sbStep n ((1, 1), (1, 2))

private lemma sbSeq_inv (n : ℕ) :
    let ((q₁, p₁), (q₂, p₂)) := sbSeq n
    1 ≤ q₁ ∧ 1 ≤ q₂ ∧ 2 ^ p₁ < 3 ^ q₁ ∧ 3 ^ q₂ < 2 ^ p₂ ∧ p₂ * q₁ = p₁ * q₂ + 1 := by
  induction n with
  | zero =>
    change 1 ≤ 1 ∧ 1 ≤ 1 ∧ 2 ^ 1 < 3 ^ 1 ∧ 3 ^ 1 < 2 ^ 2 ∧ 2 * 1 = 1 * 1 + 1
    decide
  | succ n ih =>
    have hstep : sbSeq (n + 1) = sbStep (sbSeq n) := Function.iterate_succ_apply' sbStep n _
    rw [hstep]
    rcases h : sbSeq n with ⟨⟨q₁, p₁⟩, ⟨q₂, p₂⟩⟩
    rw [h] at ih
    obtain ⟨hq₁, hq₂, hl, hu, hdet⟩ := ih
    simp only [sbStep]
    split_ifs with hcmp
    · refine ⟨by dsimp; omega, hq₂, hcmp, hu, ?_⟩
      dsimp; nlinarith
    · have hne : 2 ^ (p₁ + p₂) ≠ 3 ^ (q₁ + q₂) := by
        intro heq
        have hp₂ : 1 ≤ p₂ := by
          by_contra h0; push Not at h0
          have hp0 : p₂ = 0 := by omega
          rw [hp0, pow_zero] at hu
          have : 1 ≤ 3 ^ q₂ := Nat.one_le_pow _ _ (by decide)
          omega
        have heven : Even (2 ^ (p₁ + p₂)) := even_two.pow_of_ne_zero (by omega)
        have hodd : Odd (3 ^ (q₁ + q₂)) := (by decide : Odd 3).pow
        rw [heq] at heven
        exact (Nat.not_even_iff_odd.mpr hodd) heven
      refine ⟨hq₁, by dsimp; omega, hl, ?_, ?_⟩
      · exact Nat.lt_of_le_of_ne (Nat.not_lt.mp hcmp) hne.symm
      · dsimp; nlinarith

theorem stern_brocot_log23_unimodular (N : ℕ) :
    ∃ q₁ p₁ q₂ p₂ : ℕ, N ≤ q₁ ∧ 1 ≤ q₂ ∧ 2 ^ p₁ < 3 ^ q₁ ∧ 3 ^ q₂ < 2 ^ p₂ ∧
      p₂ * q₁ = p₁ * q₂ + 1 := by
  -- q₁ in sbSeq n is unbounded because if q₁ stayed constant from some n₀ onwards,
  -- q₂, p₂ would add (q₁, p₁) every step and eventually violate 3^q₂ < 2^p₂.
  have hmono : ∀ n, (sbSeq n).1.1 ≤ (sbSeq (n + 1)).1.1 := by
    intro n
    have hstep : sbSeq (n + 1) = sbStep (sbSeq n) := Function.iterate_succ_apply' sbStep n _
    rw [hstep]
    rcases sbSeq n with ⟨⟨q₁, p₁⟩, ⟨q₂, p₂⟩⟩
    simp only [sbStep]
    split_ifs <;> simp
  have hunb : ∀ M : ℕ, ∃ n, M ≤ (sbSeq n).1.1 := by
    intro M
    by_contra hcon
    push Not at hcon
    -- Bounded monotone sequence in ℕ achieves a maximum at some n₀
    have hex : ∃ n₀, ∀ n ≥ n₀, (sbSeq n).1.1 = (sbSeq n₀).1.1 := by
      have hne : (Set.range (fun n => (sbSeq n).1.1)).Nonempty := ⟨_, 0, rfl⟩
      have hbdd : BddAbove (Set.range (fun n => (sbSeq n).1.1)) :=
        ⟨M, by rintro _ ⟨n, rfl⟩; exact (hcon n).le⟩
      have hmem : sSup (Set.range (fun n => (sbSeq n).1.1)) ∈ Set.range (fun n => (sbSeq n).1.1) :=
        Nat.sSup_mem hne hbdd
      obtain ⟨n₀, hn₀⟩ := hmem
      refine ⟨n₀, fun n hn => ?_⟩
      have hle : (sbSeq n).1.1 ≤ (sbSeq n₀).1.1 := by
        change (fun k => (sbSeq k).1.1) n ≤ (fun k => (sbSeq k).1.1) n₀
        rw [hn₀]
        exact le_csSup hbdd ⟨n, rfl⟩
      have hge : (sbSeq n₀).1.1 ≤ (sbSeq n).1.1 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        clear hle hn
        induction k with
        | zero => simp
        | succ k ih => exact le_trans ih (hmono (n₀ + k))
      omega
    obtain ⟨n₀, hstab⟩ := hex
    rcases h0 : sbSeq n₀ with ⟨⟨q₁, p₁⟩, ⟨q₂, p₂⟩⟩
    have hinv0 := sbSeq_inv n₀
    rw [h0] at hinv0
    obtain ⟨hq₁, hq₂, hl0, hu0, _⟩ := hinv0
    -- For every t, sbSeq (n₀ + t) = ((q₁, p₁), (q₂ + t * q₁, p₂ + t * p₁))
    have hlin : ∀ t : ℕ, sbSeq (n₀ + t) = ((q₁, p₁), (q₂ + t * q₁, p₂ + t * p₁)) := by
      intro t
      induction t with
      | zero => simpa using h0
      | succ t ih =>
        have hstep : sbSeq (n₀ + (t + 1)) = sbStep (sbSeq (n₀ + t)) :=
          Function.iterate_succ_apply' sbStep (n₀ + t) _
        have hst : (sbSeq (n₀ + (t + 1))).1.1 = q₁ := by
          have := hstab (n₀ + (t + 1)) (by omega)
          rw [h0] at this
          exact this
        rw [hstep, ih] at hst ⊢
        simp only [sbStep] at hst ⊢
        split_ifs with hcmp
        · exfalso
          rw [ite_eq_left hcmp] at hst
          dsimp at hst
          omega
        · congr 2 <;> ring
    -- Since 2^p₁ < 3^q₁, ((3^q₁)/(2^p₁))^t → ∞ by Bernoulli's inequality
    have hratio : (1 : ℝ) < ((3 : ℝ) ^ q₁) / ((2 : ℝ) ^ p₁) := by
      rw [one_lt_div (by positivity)]
      exact_mod_cast hl0
    set r : ℝ := ((3 : ℝ) ^ q₁) / ((2 : ℝ) ^ p₁) - 1
    have hr_pos : 0 < r := by linarith
    obtain ⟨t, ht_nat⟩ := exists_nat_gt ((((2 : ℝ) ^ p₂) / ((3 : ℝ) ^ q₂)) / r)
    have ht : ((2 : ℝ) ^ p₂) / ((3 : ℝ) ^ q₂) < (((3 : ℝ) ^ q₁) / ((2 : ℝ) ^ p₁)) ^ t := by
      have hbern : 1 + (t : ℝ) * r ≤ (1 + r) ^ t := one_add_mul_le_pow (by linarith) t
      have h1 : ((2 : ℝ) ^ p₂) / ((3 : ℝ) ^ q₂) < (t : ℝ) * r := (div_lt_iff₀ hr_pos).mp ht_nat
      have hr_eq : 1 + r = ((3 : ℝ) ^ q₁) / ((2 : ℝ) ^ p₁) := by dsimp [r]; ring
      rw [hr_eq] at hbern
      linarith
    have hinvt := sbSeq_inv (n₀ + t)
    rw [hlin t] at hinvt
    have hut : (3 : ℝ) ^ (q₂ + t * q₁) < (2 : ℝ) ^ (p₂ + t * p₁) := by
      exact_mod_cast hinvt.2.2.2.1
    rw [pow_add, pow_add, mul_comm t q₁, mul_comm t p₁, pow_mul, pow_mul] at hut
    rw [div_pow] at ht
    have hpos3 : (0 : ℝ) < (3 : ℝ) ^ q₂ := by positivity
    have hpos2 : (0 : ℝ) < ((2 : ℝ) ^ p₁) ^ t := by positivity
    have hmul : (2 : ℝ) ^ p₂ * ((2 : ℝ) ^ p₁) ^ t < (3 : ℝ) ^ q₂ * ((3 : ℝ) ^ q₁) ^ t := by
      have h1 := (div_lt_div_iff₀ hpos3 hpos2).mp ht
      linarith
    linarith
  obtain ⟨n, hn⟩ := hunb (max N 1)
  rcases h : sbSeq n with ⟨⟨q₁, p₁⟩, ⟨q₂, p₂⟩⟩
  have hinv := sbSeq_inv n
  rw [h] at hinv hn
  exact ⟨q₁, p₁, q₂, p₂, le_trans (le_max_left N 1) hn, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2⟩

/-- Elementary coprime residue-class shift lemma: if `Nat.Coprime (Int.gcd c₁ c₂) L` (`L ≥ 1`),
there exist `x ∈ [1, L]`, `P ∈ [1, L]`, and `y₀ : ℕ` such that `x ≡ c₁ [ZMOD L]` and for every
`t : ℕ`, `y = y₀ + t * (P * L)` satisfies `y ≡ c₂ [ZMOD L]` AND `Nat.Coprime x y`. -/
theorem coprime_shift_exists {L : ℕ} (hL : 1 ≤ L) (c₁ c₂ : ℤ)
    (hcop : Nat.Coprime (Int.gcd c₁ c₂) L) :
    ∃ x P y₀ : ℕ, 1 ≤ x ∧ x ≤ L ∧ 1 ≤ P ∧ P ≤ L ∧ y₀ < P * L ∧
      (x : ℤ) ≡ c₁ [ZMOD (L : ℤ)] ∧
      ∀ t : ℕ, ((y₀ + t * (P * L) : ℕ) : ℤ) ≡ c₂ [ZMOD (L : ℤ)] ∧
        Nat.Coprime x (y₀ + t * (P * L)) := by
  have hLpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
  let r₁ : ℕ := (c₁ % (L : ℤ)).toNat
  have hr₁_lt : r₁ < L := by
    have h1 : 0 ≤ c₁ % (L : ℤ) := Int.emod_nonneg c₁ hLpos.ne'
    have h2 : c₁ % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos c₁ hLpos
    omega
  let x : ℕ := if r₁ = 0 then L else r₁
  have hx1 : 1 ≤ x := by dsimp only [x]; split_ifs <;> omega
  have hxL : x ≤ L := by dsimp only [x]; split_ifs <;> omega
  have hx_mod : (x : ℤ) ≡ c₁ [ZMOD (L : ℤ)] := by
    have h1 : (r₁ : ℤ) = c₁ % (L : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg c₁ hLpos.ne')
    dsimp only [x]
    split_ifs with h0
    · rw [h0] at h1
      change (L : ℤ) % (L : ℤ) = c₁ % (L : ℤ)
      rw [Int.emod_self, ← h1]
      rfl
    · change (r₁ : ℤ) % (L : ℤ) = c₁ % (L : ℤ)
      rw [h1, Int.emod_emod]
  -- Radical P of the primes dividing x that do not divide L
  let S : Finset ℕ := x.primeFactors.filter (fun p => ¬ p ∣ L)
  let P : ℕ := ∏ p ∈ S, p
  have hP_dvd_x : P ∣ x := by
    have hsub : S ⊆ x.primeFactors := Finset.filter_subset _ _
    have hprod_dvd : (∏ p ∈ S, p) ∣ (∏ p ∈ x.primeFactors, p) := Finset.prod_dvd_prod_of_subset S _ id hsub
    exact dvd_trans hprod_dvd (Nat.prod_primeFactors_dvd x)
  have hP1 : 1 ≤ P := Nat.pos_of_dvd_of_pos hP_dvd_x (by omega)
  have hPL : P ≤ L := le_trans (Nat.le_of_dvd (by omega) hP_dvd_x) hxL
  have hcop_PL : Nat.Coprime P L := by
    refine Nat.coprime_of_dvd fun p hp hpP hpL => ?_
    have hmem : p ∈ S := by
      have hex := Prime.exists_mem_finset_dvd hp.prime hpP
      obtain ⟨q, hqS, hpq⟩ := hex
      have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS).1
      have heq : p = q := ((hq_prime.dvd_iff_eq hp.ne_one).mp hpq).symm
      rwa [heq]
    exact (Finset.mem_filter.mp hmem).2 hpL
  -- Solve c₂ + L * b ≡ 1 [ZMOD P]
  have : NeZero P := ⟨by omega⟩
  have huL : IsUnit (L : ZMod P) := (ZMod.isUnit_iff_coprime L P).mpr hcop_PL.symm
  let b : ℕ := (((1 : ZMod P) - (c₂ : ZMod P)) * (L : ZMod P)⁻¹).val
  have hb_eq : ((c₂ + (L : ℤ) * (b : ℤ)) : ZMod P) = 1 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    calc (c₂ : ZMod P) + (L : ZMod P) * (((1 : ZMod P) - (c₂ : ZMod P)) * (L : ZMod P)⁻¹)
        = (c₂ : ZMod P) + ((L : ZMod P) * (L : ZMod P)⁻¹) * ((1 : ZMod P) - (c₂ : ZMod P)) := by ring
      _ = (c₂ : ZMod P) + 1 * ((1 : ZMod P) - (c₂ : ZMod P)) := by rw [ZMod.mul_inv_of_unit _ huL]
      _ = 1 := by ring
  -- Pick y₀ ≥ 0 with y₀ ≡ c₂ + L * b [ZMOD P * L]
  have hPL_pos : (0 : ℤ) < ((P * L : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hP1 hL
  let y₀ : ℕ := ((c₂ + (L : ℤ) * (b : ℤ)) % ((P * L : ℕ) : ℤ)).toNat
  have hy₀_mod_PL : (y₀ : ℤ) ≡ c₂ + (L : ℤ) * (b : ℤ) [ZMOD ((P * L : ℕ) : ℤ)] := by
    have h1 : (y₀ : ℤ) = (c₂ + (L : ℤ) * (b : ℤ)) % ((P * L : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hPL_pos.ne')
    change (y₀ : ℤ) % ((P * L : ℕ) : ℤ) = (c₂ + (L : ℤ) * (b : ℤ)) % ((P * L : ℕ) : ℤ)
    rw [h1, Int.emod_emod]
  have hy₀_lt : y₀ < P * L := by
    have h1 : 0 ≤ (c₂ + (L : ℤ) * (b : ℤ)) % ((P * L : ℕ) : ℤ) := Int.emod_nonneg _ hPL_pos.ne'
    have h2 : (c₂ + (L : ℤ) * (b : ℤ)) % ((P * L : ℕ) : ℤ) < ((P * L : ℕ) : ℤ) :=
      Int.emod_lt_of_pos _ hPL_pos
    omega
  refine ⟨x, P, y₀, hx1, hxL, hP1, hPL, hy₀_lt, hx_mod, fun t => ?_⟩
  have hy_mod_PL : ((y₀ + t * (P * L) : ℕ) : ℤ) ≡ c₂ + (L : ℤ) * (b : ℤ) [ZMOD ((P * L : ℕ) : ℤ)] := by
    have hadd : ((y₀ + t * (P * L) : ℕ) : ℤ) ≡ (y₀ : ℤ) [ZMOD ((P * L : ℕ) : ℤ)] := by
      push_cast
      rw [Int.ModEq, Int.add_mul_emod_self_right]
    exact hadd.trans hy₀_mod_PL
  have hy_mod_L : ((y₀ + t * (P * L) : ℕ) : ℤ) ≡ c₂ [ZMOD (L : ℤ)] := by
    have h1 : ((y₀ + t * (P * L) : ℕ) : ℤ) ≡ c₂ + (L : ℤ) * (b : ℤ) [ZMOD (L : ℤ)] :=
      hy_mod_PL.of_dvd (by exact_mod_cast dvd_mul_left L P)
    have h2 : c₂ + (L : ℤ) * (b : ℤ) ≡ c₂ [ZMOD (L : ℤ)] := by
      rw [Int.ModEq, Int.add_mul_emod_self_left]
    exact h1.trans h2
  have hy_mod_P : ((y₀ + t * (P * L) : ℕ) : ZMod P) = 1 := by
    have h1 : ((y₀ + t * (P * L) : ℕ) : ℤ) ≡ c₂ + (L : ℤ) * (b : ℤ) [ZMOD (P : ℤ)] :=
      hy_mod_PL.of_dvd (by exact_mod_cast dvd_mul_right P L)
    have h2 := (ZMod.intCast_eq_intCast_iff _ _ P).mpr h1
    rw [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at h2
    have h3 : (c₂ : ZMod P) + (L : ZMod P) * (b : ZMod P) = 1 := by simpa using hb_eq
    exact h2.trans h3
  refine ⟨hy_mod_L, ?_⟩
  refine Nat.coprime_of_dvd fun p hp hpx hpy => ?_
  by_cases hpL : p ∣ L
  · have hp_c1 : (p : ℤ) ∣ c₁ := by
      have h1 : (x : ℤ) ≡ c₁ [ZMOD (p : ℤ)] := hx_mod.of_dvd (Int.natCast_dvd_natCast.mpr hpL)
      have h2 : (p : ℤ) ∣ (x : ℤ) := Int.natCast_dvd_natCast.mpr hpx
      have h3 : (p : ℤ) ∣ c₁ - (x : ℤ) := Int.modEq_iff_dvd.mp h1
      have h4 := dvd_add h3 h2
      simpa using h4
    have hp_c2 : (p : ℤ) ∣ c₂ := by
      have h1 : ((y₀ + t * (P * L) : ℕ) : ℤ) ≡ c₂ [ZMOD (p : ℤ)] :=
        hy_mod_L.of_dvd (Int.natCast_dvd_natCast.mpr hpL)
      have h2 : (p : ℤ) ∣ ((y₀ + t * (P * L) : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hpy
      have h3 : (p : ℤ) ∣ c₂ - ((y₀ + t * (P * L) : ℕ) : ℤ) := Int.modEq_iff_dvd.mp h1
      have h4 := dvd_add h3 h2
      simpa using h4
    have hp_gcd : p ∣ Int.gcd c₁ c₂ :=
      Nat.dvd_gcd (Int.natCast_dvd.mp hp_c1) (Int.natCast_dvd.mp hp_c2)
    have h1 := Nat.dvd_gcd hp_gcd hpL
    rw [hcop.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  · have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpx, by omega⟩, hpL⟩
    have hpP : p ∣ P := Finset.dvd_prod_of_mem _ hpS
    have hmod_p : ((y₀ + t * (P * L) : ℕ) : ZMod p) = 1 := by
      have hcast := congrArg (ZMod.castHom hpP (ZMod p)) hy_mod_P
      rw [map_natCast, map_one] at hcast
      exact hcast
    have hzero : ((y₀ + t * (P * L) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hpy
    rw [hzero] at hmod_p
    have : Fact p.Prime := ⟨hp⟩
    exact zero_ne_one hmod_p

/-- **General Coprime Ceiling-Corridor Prepending Lift Theorem:**
For ANY odd modulus `M ≥ 2`, period `L ≥ 1` with `2^L ≡ 1` and `3^L ≡ 1 (mod M)`, seed signature
`(K₀, S₀)` with `1 ≤ K₀`, `3^K₀ < 2^S₀`, `Nat.Coprime (Nat.gcd K₀ S₀) L`, and ANY bound `N : ℕ`,
there exist `A, B : ℕ` with `L ∣ A`, `L ∣ B`, `K = A + B + K₀ ≥ N`, `S = A + 2B + S₀` such that:
1. `Nat.Coprime K S`,
2. `3 ^ K < 2 ^ S < 2 * 3 ^ K` (ceiling corridor),
3. `K₀ * (A + 2 * B) < S₀ * (A + B)` (preserves strict Raney on any strict Raney seed),
4. `S < 2 * K`. -/
theorem coprime_ceiling_corridor_prepend_lift {L K₀ S₀ : ℕ} (hL : 1 ≤ L) (hK₀ : 1 ≤ K₀)
    (hcor0 : 3 ^ K₀ < 2 ^ S₀) (hcop0 : Nat.Coprime (Nat.gcd K₀ S₀) L) (N : ℕ) :
    ∃ A B : ℕ, L ∣ A ∧ L ∣ B ∧ N ≤ A + B + K₀ ∧
      Nat.Coprime (A + B + K₀) (A + 2 * B + S₀) ∧
      3 ^ (A + B + K₀) < 2 ^ (A + 2 * B + S₀) ∧
      2 ^ (A + 2 * B + S₀) < 2 * 3 ^ (A + B + K₀) ∧
      K₀ * (A + 2 * B) < S₀ * (A + B) ∧
      A + 2 * B + S₀ < 2 * (A + B + K₀) := by
  set α : ℝ := Real.log 3 / Real.log 2
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hδ0_pos : (0 : ℝ) < (S₀ : ℝ) - (K₀ : ℝ) * α := by
    have h1 : Real.log ((3 : ℝ) ^ K₀) < Real.log ((2 : ℝ) ^ S₀) :=
      Real.log_lt_log (by positivity) (by exact_mod_cast hcor0)
    rw [Real.log_pow, Real.log_pow] at h1
    have h2 : (K₀ : ℝ) * α < (S₀ : ℝ) := by
      dsimp only [α]
      rw [mul_div_assoc', div_lt_iff₀ hlog2_pos]
      linarith
    linarith
  -- Choose threshold Q_min large enough for all inequalities
  obtain ⟨Mδ, hMδ⟩ := exists_nat_gt ((K₀ : ℝ) / ((S₀ : ℝ) - (K₀ : ℝ) * α))
  set Q_min : ℕ := max (max N (max (L * L + 1) (Mδ + 1))) (10 * K₀ + 10 * S₀ + 100)
  obtain ⟨q₁, p₁, q₂, p₂, hq₁_ge, hq₂_pos, hlow, hupp, hdet⟩ :=
    stern_brocot_log23_unimodular Q_min
  have hq₁_pos : 1 ≤ q₁ := by omega
  have hdetZ : (p₂ : ℤ) * (q₁ : ℤ) - (p₁ : ℤ) * (q₂ : ℤ) = 1 := by
    have : ((p₂ * q₁ : ℕ) : ℤ) = ((p₁ * q₂ + 1 : ℕ) : ℤ) := by exact_mod_cast hdet
    push_cast at this; linarith
  -- Express (K₀, S₀) = c₁ (q₁, p₁) + c₂ (q₂, p₂)
  let c₁ : ℤ := (K₀ : ℤ) * (p₂ : ℤ) - (S₀ : ℤ) * (q₂ : ℤ)
  let c₂ : ℤ := (S₀ : ℤ) * (q₁ : ℤ) - (K₀ : ℤ) * (p₁ : ℤ)
  have hc_K : c₁ * (q₁ : ℤ) + c₂ * (q₂ : ℤ) = (K₀ : ℤ) := by
    dsimp only [c₁, c₂]
    linear_combination (K₀ : ℤ) * hdetZ
  have hc_S : c₁ * (p₁ : ℤ) + c₂ * (p₂ : ℤ) = (S₀ : ℤ) := by
    dsimp only [c₁, c₂]
    linear_combination (S₀ : ℤ) * hdetZ
  have hgcd_eq : Int.gcd c₁ c₂ = Nat.gcd K₀ S₀ := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ ?_
      · have hd1 : (Int.gcd c₁ c₂ : ℤ) ∣ c₁ := Int.gcd_dvd_left c₁ c₂
        have hd2 : (Int.gcd c₁ c₂ : ℤ) ∣ c₂ := Int.gcd_dvd_right c₁ c₂
        have hdK : (Int.gcd c₁ c₂ : ℤ) ∣ (K₀ : ℤ) := by
          rw [← hc_K]; exact dvd_add (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_left hd2 _)
        exact Int.natCast_dvd_natCast.mp hdK
      · have hd1 : (Int.gcd c₁ c₂ : ℤ) ∣ c₁ := Int.gcd_dvd_left c₁ c₂
        have hd2 : (Int.gcd c₁ c₂ : ℤ) ∣ c₂ := Int.gcd_dvd_right c₁ c₂
        have hdS : (Int.gcd c₁ c₂ : ℤ) ∣ (S₀ : ℤ) := by
          rw [← hc_S]; exact dvd_add (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_left hd2 _)
        exact Int.natCast_dvd_natCast.mp hdS
    · refine Nat.dvd_gcd ?_ ?_
      · have h1 : (Nat.gcd K₀ S₀ : ℤ) ∣ (K₀ : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
        have h2 : (Nat.gcd K₀ S₀ : ℤ) ∣ (S₀ : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
        exact Int.natCast_dvd.mp (dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _))
      · have h1 : (Nat.gcd K₀ S₀ : ℤ) ∣ (K₀ : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
        have h2 : (Nat.gcd K₀ S₀ : ℤ) ∣ (S₀ : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
        exact Int.natCast_dvd.mp (dvd_sub (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_left h1 _))
  have hcop_c : Nat.Coprime (Int.gcd c₁ c₂) L := hgcd_eq ▸ hcop0
  obtain ⟨x, P, y₀, hx1, hxL, hP1, hPL, hy₀_lt, hx_mod, hy_spec⟩ := coprime_shift_exists hL c₁ c₂ hcop_c
  -- Approximation errors ε₁ = q₁ α - p₁ > 0 and ε₂ = p₂ - q₂ α > 0
  set ε₁ : ℝ := (q₁ : ℝ) * α - (p₁ : ℝ)
  set ε₂ : ℝ := (p₂ : ℝ) - (q₂ : ℝ) * α
  have hε₁_pos : 0 < ε₁ := by
    have h1 : Real.log ((2 : ℝ) ^ p₁) < Real.log ((3 : ℝ) ^ q₁) :=
      Real.log_lt_log (by positivity) (by exact_mod_cast hlow)
    rw [Real.log_pow, Real.log_pow] at h1
    have h2 : (p₁ : ℝ) < (q₁ : ℝ) * α := by
      dsimp only [α]; rw [mul_div_assoc', lt_div_iff₀ hlog2_pos]; linarith
    linarith
  have hε₂_pos : 0 < ε₂ := by
    have h1 : Real.log ((3 : ℝ) ^ q₂) < Real.log ((2 : ℝ) ^ p₂) :=
      Real.log_lt_log (by positivity) (by exact_mod_cast hupp)
    rw [Real.log_pow, Real.log_pow] at h1
    have h2 : (q₂ : ℝ) * α < (p₂ : ℝ) := by
      dsimp only [α]; rw [mul_div_assoc', div_lt_iff₀ hlog2_pos]; linarith
    linarith
  have hε₂_lt : ε₂ < 1 / (q₁ : ℝ) := by
    have hq₁R_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁_pos
    rw [lt_div_iff₀ hq₁R_pos]
    have hdetR : (p₂ : ℝ) * (q₁ : ℝ) - (p₁ : ℝ) * (q₂ : ℝ) = 1 := by exact_mod_cast hdetZ
    have hprod : ε₂ * (q₁ : ℝ) = 1 - (q₂ : ℝ) * ε₁ := by
      dsimp only [ε₁, ε₂]; linarith
    have hq₂ε₁ : 0 < (q₂ : ℝ) * ε₁ := mul_pos (by exact_mod_cast hq₂_pos) hε₁_pos
    linarith
  -- Choose t : ℕ so that 0 < (y₀ + t * step) * ε₂ - x * ε₁ ≤ step * ε₂ < 1
  set step : ℕ := P * L
  have hstep_pos : 1 ≤ step := Nat.mul_pos hP1 hL
  have hstepR_pos : (0 : ℝ) < (step : ℝ) := by exact_mod_cast hstep_pos
  have hstep_le : step ≤ L * L := Nat.mul_le_mul_right L hPL
  have hstep_eps_lt : (step : ℝ) * ε₂ < 1 := by
    have h1 : (step : ℝ) ≤ (L * L : ℕ) := by exact_mod_cast hstep_le
    have h2 : ((L * L : ℕ) : ℝ) < (q₁ : ℝ) := by
      exact_mod_cast (show L * L < q₁ by omega)
    have hq₁R_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁_pos
    calc (step : ℝ) * ε₂
        < (step : ℝ) * (1 / (q₁ : ℝ)) := mul_lt_mul_of_pos_left hε₂_lt hstepR_pos
      _ = (step : ℝ) / (q₁ : ℝ) := by ring
      _ < 1 := (div_lt_one hq₁R_pos).mpr (lt_of_le_of_lt h1 h2)
  have hex_t : ∃ t : ℕ, 0 < ((y₀ + t * step : ℕ) : ℝ) * ε₂ - (x : ℝ) * ε₁ ∧
      ((y₀ + t * step : ℕ) : ℝ) * ε₂ - (x : ℝ) * ε₁ < 1 := by
    by_cases h0 : (x : ℝ) * ε₁ < (y₀ : ℝ) * ε₂
    · refine ⟨0, ?_, ?_⟩
      · simp; linarith
      · simp only [zero_mul, add_zero]
        have hy₀_lt_step : (y₀ : ℝ) < (step : ℝ) := by exact_mod_cast hy₀_lt
        have hxε₁_pos : 0 < (x : ℝ) * ε₁ := mul_pos (by exact_mod_cast hx1) hε₁_pos
        have h1 : (y₀ : ℝ) * ε₂ < (step : ℝ) * ε₂ := mul_lt_mul_of_pos_right hy₀_lt_step hε₂_pos
        linarith
    · push Not at h0
      let r : ℝ := ((x : ℝ) * ε₁ / ε₂ - (y₀ : ℝ)) / (step : ℝ)
      have hr_nonneg : 0 ≤ r := by
        dsimp only [r]
        apply div_nonneg _ hstepR_pos.le
        have h1 : (y₀ : ℝ) ≤ (x : ℝ) * ε₁ / ε₂ := (le_div_iff₀ hε₂_pos).mpr h0
        linarith
      let t : ℕ := Nat.floor r + 1
      have ht_gt : r < (t : ℝ) := by
        dsimp only [t]; push_cast; exact Nat.lt_floor_add_one r
      have ht_le : (t : ℝ) ≤ r + 1 := by
        dsimp only [t]; push_cast; linarith [Nat.floor_le hr_nonneg]
      have hlow_y : (x : ℝ) * ε₁ / ε₂ < (y₀ : ℝ) + (t : ℝ) * (step : ℝ) := by
        have h1 : (x : ℝ) * ε₁ / ε₂ - (y₀ : ℝ) < (t : ℝ) * (step : ℝ) :=
          (div_lt_iff₀ hstepR_pos).mp ht_gt
        linarith
      have hupp_y : (y₀ : ℝ) + (t : ℝ) * (step : ℝ) ≤ (x : ℝ) * ε₁ / ε₂ + (step : ℝ) := by
        have h1 : (t : ℝ) * (step : ℝ) ≤ (r + 1) * (step : ℝ) :=
          mul_le_mul_of_nonneg_right ht_le hstepR_pos.le
        have h2 : r * (step : ℝ) = (x : ℝ) * ε₁ / ε₂ - (y₀ : ℝ) := div_mul_cancel₀ _ hstepR_pos.ne'
        linarith
      refine ⟨t, ?_, ?_⟩
      · push_cast
        have h1 : (x : ℝ) * ε₁ < ((y₀ : ℝ) + (t : ℝ) * (step : ℝ)) * ε₂ :=
          (div_lt_iff₀ hε₂_pos).mp hlow_y
        linarith
      · push_cast
        have h1 : ((y₀ : ℝ) + (t : ℝ) * (step : ℝ)) * ε₂ ≤ ((x : ℝ) * ε₁ / ε₂ + (step : ℝ)) * ε₂ :=
          mul_le_mul_of_nonneg_right hupp_y hε₂_pos.le
        have h2 : ((x : ℝ) * ε₁ / ε₂ + (step : ℝ)) * ε₂ = (x : ℝ) * ε₁ + (step : ℝ) * ε₂ := by
          field_simp [hε₂_pos.ne']
        linarith
  obtain ⟨t, hgap_pos, hgap_lt1⟩ := hex_t
  set y : ℕ := y₀ + t * step
  obtain ⟨hy_mod, hcop_xy⟩ := hy_spec t
  set K : ℕ := x * q₁ + y * q₂
  set S : ℕ := x * p₁ + y * p₂
  have hK_ge_q1 : q₁ ≤ K := by
    calc q₁ = 1 * q₁ := (one_mul _).symm
      _ ≤ x * q₁ := Nat.mul_le_mul_right q₁ hx1
      _ ≤ x * q₁ + y * q₂ := Nat.le_add_right _ _
  have hgap_eq : (S : ℝ) - (K : ℝ) * α = (y : ℝ) * ε₂ - (x : ℝ) * ε₁ := by
    dsimp only [K, S, ε₁, ε₂]; push_cast; ring
  have hS_gt_Kα : (K : ℝ) * α < (S : ℝ) := by linarith
  have hS_lt_Kα1 : (S : ℝ) < (K : ℝ) * α + 1 := by linarith
  -- Convert 0 < S - K α < 1 back to 3^K < 2^S < 2 * 3^K
  have hcor_low : 3 ^ K < 2 ^ S := by
    have hlog : Real.log ((3 : ℝ) ^ K) < Real.log ((2 : ℝ) ^ S) := by
      rw [Real.log_pow, Real.log_pow]
      have h1 : (K : ℝ) * (Real.log 3 / Real.log 2) < (S : ℝ) := hS_gt_Kα
      rw [mul_div_assoc', div_lt_iff₀ hlog2_pos] at h1
      linarith
    have hR : (3 : ℝ) ^ K < (2 : ℝ) ^ S := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog
    exact_mod_cast hR
  have hcor_upp : 2 ^ S < 2 * 3 ^ K := by
    have hlog : Real.log ((2 : ℝ) ^ S) < Real.log ((2 : ℝ) * (3 : ℝ) ^ K) := by
      rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have h1 : (S : ℝ) < (K : ℝ) * (Real.log 3 / Real.log 2) + 1 := hS_lt_Kα1
      have h2 : (S : ℝ) * Real.log 2 < ((K : ℝ) * (Real.log 3 / Real.log 2) + 1) * Real.log 2 :=
        mul_lt_mul_of_pos_right h1 hlog2_pos
      have h3 : ((K : ℝ) * (Real.log 3 / Real.log 2) + 1) * Real.log 2 =
          (K : ℝ) * Real.log 3 + Real.log 2 := by field_simp [hlog2_pos.ne']
      linarith
    have hR : (2 : ℝ) ^ S < (2 : ℝ) * (3 : ℝ) ^ K :=
      (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog
    exact_mod_cast hR
  -- Bounds on α: 3/2 < α < 8/5
  have hα_gt : (3 / 2 : ℝ) < α := by
    dsimp only [α]; rw [div_lt_div_iff₀ (by norm_num) hlog2_pos]
    have h1 : Real.log ((2 : ℝ) ^ 3) < Real.log ((3 : ℝ) ^ 2) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith
  have hα_lt : α < (8 / 5 : ℝ) := by
    dsimp only [α]; rw [div_lt_div_iff₀ hlog2_pos (by norm_num)]
    have h1 : Real.log ((3 : ℝ) ^ 5) < Real.log ((2 : ℝ) ^ 8) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith
  -- ΔK = K - K₀, ΔS = S - S₀ satisfy ΔK ≤ ΔS ≤ 2 ΔK
  have hK_gt_K0 : K₀ < K := by omega
  have hS_bounds : (3 / 2 : ℝ) * (K : ℝ) < (S : ℝ) ∧ (S : ℝ) < (8 / 5 : ℝ) * (K : ℝ) + 1 := by
    constructor <;> nlinarith [(show (0 : ℝ) < (K : ℝ) by exact_mod_cast (show 0 < K by omega))]
  have hS_gt_S0 : S₀ < S := by
    have h1 : (S₀ : ℝ) < (3 / 2 : ℝ) * (K : ℝ) := by
      have : (10 * S₀ : ℝ) < (K : ℝ) := by exact_mod_cast (show 10 * S₀ < K by omega)
      linarith
    have : (S₀ : ℝ) < (S : ℝ) := lt_trans h1 hS_bounds.1
    exact_mod_cast this
  set ΔK : ℕ := K - K₀
  set ΔS : ℕ := S - S₀
  have hΔK_le_ΔS : ΔK ≤ ΔS := by
    have h1 : (ΔK : ℝ) ≤ (ΔS : ℝ) := by
      have hKcast : (ΔK : ℝ) = (K : ℝ) - (K₀ : ℝ) := by exact_mod_cast Nat.cast_sub hK_gt_K0.le
      have hScast : (ΔS : ℝ) = (S : ℝ) - (S₀ : ℝ) := by exact_mod_cast Nat.cast_sub hS_gt_S0.le
      have hKbig : (10 * K₀ + 10 * S₀ : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (show 10 * K₀ + 10 * S₀ ≤ K by omega)
      linarith
    exact_mod_cast h1
  have hΔS_le_2ΔK : ΔS ≤ 2 * ΔK := by
    have h1 : (ΔS : ℝ) ≤ 2 * (ΔK : ℝ) := by
      have hKcast : (ΔK : ℝ) = (K : ℝ) - (K₀ : ℝ) := by exact_mod_cast Nat.cast_sub hK_gt_K0.le
      have hScast : (ΔS : ℝ) = (S : ℝ) - (S₀ : ℝ) := by exact_mod_cast Nat.cast_sub hS_gt_S0.le
      have hKbig : (10 * K₀ + 10 * S₀ + 100 : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (show 10 * K₀ + 10 * S₀ + 100 ≤ K by omega)
      linarith
    exact_mod_cast h1
  set A : ℕ := 2 * ΔK - ΔS
  set B : ℕ := ΔS - ΔK
  have hAB_K : A + B + K₀ = K := by omega
  have hAB_S : A + 2 * B + S₀ = S := by omega
  -- Divisibility L | ΔK and L | ΔS, hence L | A and L | B
  have hL_dvd_ΔK : L ∣ ΔK := by
    have hZ : (L : ℤ) ∣ (ΔK : ℤ) := by
      have hsub : (ΔK : ℤ) = ((x : ℤ) - c₁) * (q₁ : ℤ) + ((y : ℤ) - c₂) * (q₂ : ℤ) := by
        have h1 : (ΔK : ℤ) = (K : ℤ) - (K₀ : ℤ) := Nat.cast_sub hK_gt_K0.le
        rw [h1, ← hc_K]
        dsimp only [K]; push_cast; ring
      rw [hsub]
      have hx_dvd : (L : ℤ) ∣ (x : ℤ) - c₁ := (Int.modEq_iff_dvd.mp hx_mod.symm)
      have hy_dvd : (L : ℤ) ∣ (y : ℤ) - c₂ := (Int.modEq_iff_dvd.mp hy_mod.symm)
      exact dvd_add (dvd_mul_of_dvd_left hx_dvd _) (dvd_mul_of_dvd_left hy_dvd _)
    exact Int.natCast_dvd_natCast.mp hZ
  have hL_dvd_ΔS : L ∣ ΔS := by
    have hZ : (L : ℤ) ∣ (ΔS : ℤ) := by
      have hsub : (ΔS : ℤ) = ((x : ℤ) - c₁) * (p₁ : ℤ) + ((y : ℤ) - c₂) * (p₂ : ℤ) := by
        have h1 : (ΔS : ℤ) = (S : ℤ) - (S₀ : ℤ) := Nat.cast_sub hS_gt_S0.le
        rw [h1, ← hc_S]
        dsimp only [S]; push_cast; ring
      rw [hsub]
      have hx_dvd : (L : ℤ) ∣ (x : ℤ) - c₁ := (Int.modEq_iff_dvd.mp hx_mod.symm)
      have hy_dvd : (L : ℤ) ∣ (y : ℤ) - c₂ := (Int.modEq_iff_dvd.mp hy_mod.symm)
      exact dvd_add (dvd_mul_of_dvd_left hx_dvd _) (dvd_mul_of_dvd_left hy_dvd _)
    exact Int.natCast_dvd_natCast.mp hZ
  have hL_dvd_A : L ∣ A := Nat.dvd_sub (dvd_mul_of_dvd_right hL_dvd_ΔK 2) hL_dvd_ΔS
  have hL_dvd_B : L ∣ B := Nat.dvd_sub hL_dvd_ΔS hL_dvd_ΔK
  -- Coprimality Nat.Coprime K S via unimodular basis
  have hcop_KS : Nat.Coprime K S := by
    refine Nat.coprime_of_dvd fun p hp hpK hpS => ?_
    have hpKZ : (p : ℤ) ∣ (K : ℤ) := Int.natCast_dvd_natCast.mpr hpK
    have hpSZ : (p : ℤ) ∣ (S : ℤ) := Int.natCast_dvd_natCast.mpr hpS
    have hx_eq : (x : ℤ) = (p₂ : ℤ) * (K : ℤ) - (q₂ : ℤ) * (S : ℤ) := by
      dsimp only [K, S]; push_cast; linear_combination -(x : ℤ) * hdetZ
    have hy_eq : (y : ℤ) = (q₁ : ℤ) * (S : ℤ) - (p₁ : ℤ) * (K : ℤ) := by
      dsimp only [K, S]; push_cast; linear_combination -(y : ℤ) * hdetZ
    have hpx : p ∣ x := Int.natCast_dvd_natCast.mp (by rw [hx_eq]; exact dvd_sub (dvd_mul_of_dvd_right hpKZ _) (dvd_mul_of_dvd_right hpSZ _))
    have hpy : p ∣ y := Int.natCast_dvd_natCast.mp (by rw [hy_eq]; exact dvd_sub (dvd_mul_of_dvd_right hpSZ _) (dvd_mul_of_dvd_right hpKZ _))
    have h1 := Nat.dvd_gcd hpx hpy
    rw [hcop_xy.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  -- Strict Raney slope condition: K₀ * ΔS < S₀ * ΔK ↔ K₀ * S < S₀ * K
  have hslope : K₀ * (A + 2 * B) < S₀ * (A + B) := by
    have h1 : (K₀ : ℝ) * (S : ℝ) < (S₀ : ℝ) * (K : ℝ) := by
      have hK_gt_Mδ : (K₀ : ℝ) / ((S₀ : ℝ) - (K₀ : ℝ) * α) < (K : ℝ) :=
        lt_of_lt_of_le hMδ (by exact_mod_cast (show Mδ ≤ K by omega))
      have hK_δ : (K₀ : ℝ) < (K : ℝ) * ((S₀ : ℝ) - (K₀ : ℝ) * α) :=
        (div_lt_iff₀ hδ0_pos).mp hK_gt_Mδ
      have hK₀_gap : (K₀ : ℝ) * ((S : ℝ) - (K : ℝ) * α) < (K₀ : ℝ) := by
        nlinarith [(show (0 : ℝ) < (K₀ : ℝ) by exact_mod_cast hK₀)]
      nlinarith
    have h2 : K₀ * S < S₀ * K := by exact_mod_cast h1
    have h3 : K₀ * ΔS < S₀ * ΔK := by
      have hKeq : K = ΔK + K₀ := by omega
      have hSeq : S = ΔS + S₀ := by omega
      rw [hKeq, hSeq] at h2
      nlinarith
    have hΔK_eq : A + B = ΔK := by omega
    have hΔS_eq : A + 2 * B = ΔS := by omega
    rw [hΔK_eq, hΔS_eq]
    exact h3
  have hlt2 : S < 2 * K := by
    have h1 : (S : ℝ) < 2 * (K : ℝ) := by
      have hKbig : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 100 ≤ K by omega)
      linarith [hS_bounds.2]
    exact_mod_cast h1
  refine ⟨A, B, hL_dvd_A, hL_dvd_B, ?_, ?_, ?_, ?_, hslope, ?_⟩
  · rw [hAB_K]; omega
  · rw [hAB_K, hAB_S]; exact hcop_KS
  · rw [hAB_K, hAB_S]; exact hcor_low
  · rw [hAB_K, hAB_S]; exact hcor_upp
  · rw [hAB_K, hAB_S]; exact hlt2

end SharedInfrastructure

/-! ## Pillar 1 — Test 29: Global All-Rotation Proper-Conductor Marginal Ambiguity -/

section Pillar1Test29

/-- Parity of a 5-bit switch vector `e : Fin 5 → Bool`. -/
def parity5 (e : Fin 5 → Bool) : Bool :=
  ((((e 0 ^^ e 1) ^^ e 2) ^^ e 3) ^^ e 4)

/-- Flip bit `i : Fin 5` of a 5-bit switch vector. -/
def flipBit5 (i : Fin 5) (e : Fin 5 → Bool) : Fin 5 → Bool :=
  Function.update e i (!(e i))

/-- Bitwise complement of a 5-bit switch vector. -/
def notMask5 (e : Fin 5 → Bool) : Fin 5 → Bool := fun i => !(e i)

/-- Even-parity 5-bit switch vectors (`16` elements). -/
def evenMask5 : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun e => parity5 e = false)

/-- Odd-parity 5-bit switch vectors (`16` elements). -/
def oddMask5 : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun e => parity5 e = true)

private lemma flipBit5_invol (i : Fin 5) (e : Fin 5 → Bool) :
    flipBit5 i (flipBit5 i e) = e := by
  ext j
  unfold flipBit5
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private lemma parity5_flipBit5 (i : Fin 5) (e : Fin 5 → Bool) :
    parity5 (flipBit5 i e) = !(parity5 e) := by
  revert i e; decide

private lemma parity5_notMask5 (e : Fin 5 → Bool) :
    parity5 (notMask5 e) = !(parity5 e) := by
  unfold parity5 notMask5
  cases e 0 <;> cases e 1 <;> cases e 2 <;> cases e 3 <;> cases e 4 <;> rfl

private lemma notMask5_invol (e : Fin 5 → Bool) : notMask5 (notMask5 e) = e := by
  ext i; simp [notMask5]

private lemma evenMask5_card : evenMask5.card = 16 := by decide
private lemma oddMask5_card : oddMask5.card = 16 := by decide

private lemma multiset_map_even_eq_odd_of_involution {α : Type*}
    (g : (Fin 5 → Bool) → (Fin 5 → Bool))
    (hinv : ∀ e, g (g e) = e)
    (hpar : ∀ e, parity5 (g e) = !(parity5 e))
    (f₁ f₂ : (Fin 5 → Bool) → α)
    (hf : ∀ e, f₂ (g e) = f₁ e) :
    evenMask5.val.map f₁ = oddMask5.val.map f₂ := by
  have hmap : evenMask5.val.map g = oddMask5.val := by
    have heq : evenMask5.image g = oddMask5 := by
      ext e
      simp only [Finset.mem_image, evenMask5, oddMask5, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e', he', rfl⟩
        rw [hpar, he']; rfl
      · intro he
        refine ⟨g e, ?_, hinv e⟩
        rw [hpar, he]; rfl
    have hinj : Function.Injective g := Function.Involutive.injective hinv
    have hnd : (evenMask5.val.map g).Nodup := evenMask5.nodup.map hinj
    have hval : (evenMask5.image g).val = evenMask5.val.map g := by
      simp [Finset.image, Multiset.dedup_eq_self.mpr hnd]
    rw [← hval, heq]
  rw [← hmap, Multiset.map_map]
  refine Multiset.map_congr rfl fun e _ => ?_
  exact (hf e).symm

private lemma multiset_map_even_eq_odd_of_flip {α : Type*} (i : Fin 5)
    (f : (Fin 5 → Bool) → α) (hf : ∀ e, f (flipBit5 i e) = f e) :
    evenMask5.val.map f = oddMask5.val.map f :=
  multiset_map_even_eq_odd_of_involution (flipBit5 i) (flipBit5_invol i) (parity5_flipBit5 i) f f hf

/-! ### Part 1A — Exact `K = 68, S = 108, M = 1015513 = 71 · 14303` Seed -/

/-- Test 29 mod-`71` binary switch: `[1,1,6]` vs `[3,4,1]` (`ΔQ = 142 = 2 · 71`). -/
def test29Sw1 (b : Bool) : List ℕ := if b then [3, 4, 1] else [1, 1, 6]

/-- Test 29 mod-`14303` binary switch: `[1,1,1,1,1,5,2]` vs `[4,3,1,1,1,1,1]` (`ΔQ = 28606 = 2 · 14303`). -/
def test29Sw2 (b : Bool) : List ℕ := if b then [4, 3, 1, 1, 1, 1, 1] else [1, 1, 1, 1, 1, 5, 2]

/-- Test 29 fixed tail of length `18`, sum `33`, with unique letter `8` at offset `15`. -/
def test29Tail : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 8, 4, 4]

/-- The 32-word Test 29 seed family at `(K, S, M) = (68, 108, 71 · 14303)`. -/
def test29Word (e : Fin 5 → Bool) : List ℕ :=
  List.replicate 27 1 ++ test29Sw1 (e 0) ++ test29Sw1 (e 1) ++ test29Sw1 (e 2) ++
    test29Sw2 (e 3) ++ test29Sw2 (e 4) ++ test29Tail

/-- Side `A` (16 even-parity words, containing `e = allFalse` with `M ∣ Q`). -/
def test29A : Multiset (List ℕ) := evenMask5.val.map test29Word

/-- Side `B` (16 odd-parity words, avoiding `0 mod M`). -/
def test29B : Multiset (List ℕ) := oddMask5.val.map test29Word

private lemma test29Sw1_props (b : Bool) :
    (test29Sw1 b).length = 3 ∧ (test29Sw1 b).sum = 8 ∧
    (∀ v ∈ test29Sw1 b, 1 ≤ v ∧ v ≤ 6) ∧
    cycQ 3 (test29Sw1 b) = 19 + (if b then 142 else 0) := by
  cases b <;> decide

private lemma test29Sw2_props (b : Bool) :
    (test29Sw2 b).length = 7 ∧ (test29Sw2 b).sum = 12 ∧
    (∀ v ∈ test29Sw2 b, 1 ≤ v ∧ v ≤ 5) ∧
    cycQ 3 (test29Sw2 b) = 3019 + (if b then 28606 else 0) := by
  cases b <;> decide

private lemma test29Word_len_sum_letters (e : Fin 5 → Bool) :
    (test29Word e).length = 68 ∧ (test29Word e).sum = 108 ∧
    (∀ v ∈ test29Word e, 1 ≤ v ∧ v ≤ 8) := by
  have h10 := test29Sw1_props (e 0)
  have h11 := test29Sw1_props (e 1)
  have h12 := test29Sw1_props (e 2)
  have h23 := test29Sw2_props (e 3)
  have h24 := test29Sw2_props (e 4)
  refine ⟨?_, ?_, ?_⟩
  · simp [test29Word, test29Tail, h10.1, h11.1, h12.1, h23.1, h24.1]
  · simp [test29Word, test29Tail, h10.2.1, h11.2.1, h12.2.1, h23.2.1, h24.2.1]
  · intro v hv
    simp only [test29Word, List.mem_append, List.mem_replicate] at hv
    rcases hv with (((((⟨_, rfl⟩ | h) | h) | h) | h) | h) | h
    · omega
    · have := h10.2.2.1 v h; omega
    · have := h11.2.2.1 v h; omega
    · have := h12.2.2.1 v h; omega
    · have := h23.2.2.1 v h; omega
    · have := h24.2.2.1 v h; omega
    · revert v h; decide

private lemma test29Word_cycQ_linear (e : Fin 5 → Bool) :
    cycQ 3 (test29Word e) =
      cycQ 3 (test29Word (fun _ => false)) +
        (if e 0 then 3 ^ 38 * 2 ^ 27 * 142 else 0) +
        (if e 1 then 3 ^ 35 * 2 ^ 35 * 142 else 0) +
        (if e 2 then 3 ^ 32 * 2 ^ 43 * 142 else 0) +
        (if e 3 then 3 ^ 25 * 2 ^ 51 * 28606 else 0) +
        (if e 4 then 3 ^ 18 * 2 ^ 63 * 28606 else 0) := by
  have hexp : ∀ e' : Fin 5 → Bool,
      cycQ 3 (test29Word e') =
        3 ^ 41 * cycQ 3 (List.replicate 27 1) +
        3 ^ 38 * 2 ^ 27 * cycQ 3 (test29Sw1 (e' 0)) +
        3 ^ 35 * 2 ^ 35 * cycQ 3 (test29Sw1 (e' 1)) +
        3 ^ 32 * 2 ^ 43 * cycQ 3 (test29Sw1 (e' 2)) +
        3 ^ 25 * 2 ^ 51 * cycQ 3 (test29Sw2 (e' 3)) +
        3 ^ 18 * 2 ^ 63 * cycQ 3 (test29Sw2 (e' 4)) +
        2 ^ 75 * cycQ 3 test29Tail := by
    intro e'
    unfold test29Word
    repeat rw [cycQ_append]
    simp only [List.sum_append, List.sum_replicate,
      smul_eq_mul, mul_one, (test29Sw1_props _).1, (test29Sw1_props _).2.1,
      (test29Sw2_props _).1, (test29Sw2_props _).2.1,
      show test29Tail.length = 18 by decide]
    ring
  rw [hexp e, hexp (fun _ => false)]
  simp only [(test29Sw1_props _).2.2.2, (test29Sw2_props _).2.2.2]
  cases e 0 <;> cases e 1 <;> cases e 2 <;> cases e 3 <;> cases e 4 <;> simp <;> ring

private lemma test29Word_cycQ_mod_M (e : Fin 5 → Bool) :
    (cycQ 3 (test29Word e) : ZMod 1015513) =
      (if e 0 then (698072 : ZMod 1015513) else 0) +
      (if e 1 then (224786 : ZMod 1015513) else 0) +
      (if e 2 then (589229 : ZMod 1015513) else 0) +
      (if e 3 then (128727 : ZMod 1015513) else 0) +
      (if e 4 then (57212 : ZMod 1015513) else 0) := by
  have hbase : (cycQ 3 (test29Word (fun _ => false)) : ZMod 1015513) = 0 := by
    unfold test29Word
    repeat rw [cycQ_append]
    rw [cycQ_replicate_one]
    simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
    decide
  have h0 : ((3 ^ 38 * 2 ^ 27 * 142 : ℤ) : ZMod 1015513) = 698072 := by decide
  have h1 : ((3 ^ 35 * 2 ^ 35 * 142 : ℤ) : ZMod 1015513) = 224786 := by decide
  have h2 : ((3 ^ 32 * 2 ^ 43 * 142 : ℤ) : ZMod 1015513) = 589229 := by decide
  have h3 : ((3 ^ 25 * 2 ^ 51 * 28606 : ℤ) : ZMod 1015513) = 128727 := by decide
  have h4 : ((3 ^ 18 * 2 ^ 63 * 28606 : ℤ) : ZMod 1015513) = 57212 := by decide
  rw [test29Word_cycQ_linear e]
  have hf : ∀ (b : Bool) (x : ℤ) (y : ZMod 1015513), (x : ZMod 1015513) = y →
      (((if b then x else 0 : ℤ) : ZMod 1015513)) = if b then y else 0 := by
    intro b x y hxy; cases b <;> simp [hxy]
  simp only [Int.cast_add, hbase, zero_add]
  rw [hf (e 0) _ _ h0, hf (e 1) _ _ h1, hf (e 2) _ _ h2, hf (e 3) _ _ h3, hf (e 4) _ _ h4]

private lemma test29Word_strict_raney (e : Fin 5 → Bool) : IsStrictRaney (test29Word e) := by
  have htop : IsStrictRaney (test29Word (fun _ => true)) := by
    intro j hj0 hjK
    have hj68 : j < 68 := by simpa [(test29Word_len_sum_letters _).1] using hjK
    have hfin : ∀ k : Fin 68, 0 < k.1 →
        (test29Word (fun _ => true)).length * ((test29Word (fun _ => true)).take k.1).sum <
          k.1 * (test29Word (fun _ => true)).sum := by decide
    exact hfin ⟨j, hj68⟩ hj0
  have hsw1_le : ∀ (b : Bool) (k : ℕ), ((test29Sw1 b).take k).sum ≤ ((test29Sw1 true).take k).sum := by
    intro b k
    cases b
    · rcases lt_or_ge k 4 with hk | hk
      · interval_cases k <;> decide
      · rw [List.take_of_length_le (by simp [test29Sw1]; omega),
            List.take_of_length_le (by simp [test29Sw1]; omega)]
        decide
    · exact le_rfl
  have hsw2_le : ∀ (b : Bool) (k : ℕ), ((test29Sw2 b).take k).sum ≤ ((test29Sw2 true).take k).sum := by
    intro b k
    cases b
    · rcases lt_or_ge k 8 with hk | hk
      · interval_cases k <;> decide
      · rw [List.take_of_length_le (by simp [test29Sw2]; omega),
            List.take_of_length_le (by simp [test29Sw2]; omega)]
        decide
    · exact le_rfl
  have happ_le : ∀ (u₁ u₂ v₁ v₂ : List ℕ),
      u₁.length = u₂.length → u₁.sum = u₂.sum →
      (∀ k, (u₁.take k).sum ≤ (u₂.take k).sum) →
      (∀ k, (v₁.take k).sum ≤ (v₂.take k).sum) →
      ∀ k, ((u₁ ++ v₁).take k).sum ≤ ((u₂ ++ v₂).take k).sum := by
    intro u₁ u₂ v₁ v₂ hlen hsum hu hv k
    rw [List.take_append, List.take_append, List.sum_append, List.sum_append, hlen]
    exact Nat.add_le_add (hu k) (hv (k - u₂.length))
  have htake_le : ∀ k, ((test29Word e).take k).sum ≤ ((test29Word (fun _ => true)).take k).sum := by
    unfold test29Word
    refine happ_le _ _ _ _ ?_ ?_ ?_ (fun _ => le_rfl)
    · simp [(test29Sw1_props _).1, (test29Sw2_props _).1]
    · simp [(test29Sw1_props _).2.1, (test29Sw2_props _).2.1]
    · refine happ_le _ _ _ _ ?_ ?_ ?_ (hsw2_le (e 4))
      · simp [(test29Sw1_props _).1, (test29Sw2_props _).1]
      · simp [(test29Sw1_props _).2.1, (test29Sw2_props _).2.1]
      · refine happ_le _ _ _ _ ?_ ?_ ?_ (hsw2_le (e 3))
        · simp [(test29Sw1_props _).1]
        · simp [(test29Sw1_props _).2.1]
        · refine happ_le _ _ _ _ ?_ ?_ ?_ (hsw1_le (e 2))
          · simp [(test29Sw1_props _).1]
          · simp [(test29Sw1_props _).2.1]
          · refine happ_le _ _ _ _ ?_ ?_ ?_ (hsw1_le (e 1))
            · simp [(test29Sw1_props _).1]
            · simp [(test29Sw1_props _).2.1]
            · exact happ_le _ _ _ _ rfl rfl (fun _ => le_rfl) (hsw1_le (e 0))
  intro j hj0 hjK
  have hlen1 := (test29Word_len_sum_letters e).1
  have hsum1 := (test29Word_len_sum_letters e).2.1
  have hlen2 := (test29Word_len_sum_letters (fun _ => true)).1
  have hsum2 := (test29Word_len_sum_letters (fun _ => true)).2.1
  have htop_j := htop j hj0 (by rw [hlen2, ← hlen1]; exact hjK)
  rw [hlen1, hsum1]
  rw [hlen2, hsum2] at htop_j
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 68 (htake_le j)) htop_j

private lemma test29Word_primitive (e : Fin 5 → Bool) : IsPrimitiveWord (test29Word e) := by
  have hlen := (test29Word_len_sum_letters e).1
  refine isPrimitiveWord_of_unique_letter (idx := 65) (by omega) ?_
  set pref : List ℕ := List.replicate 27 1 ++ test29Sw1 (e 0) ++ test29Sw1 (e 1) ++
      test29Sw1 (e 2) ++ test29Sw2 (e 3) ++ test29Sw2 (e 4) with hpref_def
  have hword : test29Word e = pref ++ test29Tail := rfl
  have hpref_len : pref.length = 50 := by
    rw [hpref_def]; simp [(test29Sw1_props _).1, (test29Sw2_props _).1]
  have htail_get : ∀ i (hi : i < (test29Word e).length), 50 ≤ i →
      (test29Word e)[i]'hi = test29Tail[i - 50]'(by simp [test29Tail]; omega) := by
    intro i hi hi50
    have hge : pref.length ≤ i := by omega
    have h1 := List.getElem_append_right (as := pref) (bs := test29Tail) (i := i) hge
      (h₂ := by rw [← hword]; exact hi)
    have h2 : (test29Word e)[i]'hi = (pref ++ test29Tail)[i]'(by rw [← hword]; exact hi) := rfl
    rw [h2, h1]
    simp only [hpref_len]
  have h65 : (test29Word e)[65]'(by omega) = 8 := by
    rw [htail_get 65 (by omega) (by omega)]
    exact (by decide : test29Tail[15]'(by decide) = 8)
  intro i hi hne heq
  rw [h65] at heq
  by_cases hi50 : i < 50
  · have hmem : (test29Word e)[i]'hi ∈ pref := by
      have h1 : (test29Word e)[i]'hi = pref[i]'(by omega) := by
        have h2 := List.getElem_append_left (as := pref) (bs := test29Tail) (i := i) (by omega)
          (h' := by rw [← hword]; exact hi)
        exact h2
      rw [h1]; exact List.getElem_mem _
    have hle6 : ∀ v ∈ pref, v ≤ 6 := by
      intro v hv
      rw [hpref_def] at hv
      simp only [List.mem_append, List.mem_replicate] at hv
      rcases hv with ((((⟨_, rfl⟩ | h) | h) | h) | h) | h
      · omega
      · exact (test29Sw1_props _).2.2.1 v h |>.2
      · exact (test29Sw1_props _).2.2.1 v h |>.2
      · exact (test29Sw1_props _).2.2.1 v h |>.2
      · have := (test29Sw2_props _).2.2.1 v h |>.2; omega
      · have := (test29Sw2_props _).2.2.1 v h |>.2; omega
    have := hle6 _ hmem
    omega
  · rw [htail_get i hi (by omega)] at heq
    have hsub_ne : i - 50 ≠ 15 := by omega
    have hsub_lt : i - 50 < 18 := by omega
    have hcheck : ∀ k : Fin 18, k.1 ≠ 15 → test29Tail[k.1]'(by simp [test29Tail]) ≠ 8 := by decide
    exact hcheck ⟨i - 50, hsub_lt⟩ hsub_ne heq

/-- **Part 1A — Test 29 Seed Properties, Multiplicative Orders, & Exact Reflection:**
Certifies `orderOf (2 : ZMod 71) = 35`, `orderOf (2 : ZMod 14303) = 7151`,
`orderOf (2 : ZMod 1015513) = 250285`, `orderOf (3 : ZMod 1015513) = 250285`, all 32 words are
strictly Raney and primitive of signature `(68, 108)` with `M = 1015513 = 71 · 14303 ∣ |cycD 3 w|`
and `max letter ≤ 8 < 35 < 7151`, unique zero `e = allFalse` (`∈ A`), and exact reflection
`Q(B) ≡ 682513 - Q(A) (mod M)`. -/
theorem test29_orders_and_seed_properties :
    let M : ℕ := 1015513
    M = 71 * 14303 ∧ Nat.Prime 71 ∧ Nat.Prime 14303 ∧
    orderOf (2 : ZMod 71) = 35 ∧
    orderOf (2 : ZMod 14303) = 7151 ∧
    orderOf (2 : ZMod M) = 250285 ∧
    orderOf (3 : ZMod M) = 250285 ∧
    Nat.lcm (orderOf (2 : ZMod M)) (orderOf (3 : ZMod M)) = 250285 ∧
    test29A.card = 16 ∧ test29B.card = 16 ∧
    (∀ e : Fin 5 → Bool,
      (test29Word e).length = 68 ∧ (test29Word e).sum = 108 ∧
      M ∣ (cycD 3 (test29Word e)).natAbs ∧
      IsStrictRaney (test29Word e) ∧ IsPrimitiveWord (test29Word e) ∧
      (∀ v ∈ test29Word e, 1 ≤ v ∧ v ≤ 8 ∧ v < orderOf (2 : ZMod 71) ∧ v < orderOf (2 : ZMod 14303))) ∧
    (∀ e : Fin 5 → Bool, M ∣ (cycQ 3 (test29Word e)).natAbs ↔ e = (fun _ => false)) ∧
    ((0 : ZMod M) ∈ test29A.map (fun w => (cycQ 3 w : ZMod M)) ∧
     (0 : ZMod M) ∉ test29B.map (fun w => (cycQ 3 w : ZMod M))) ∧
    test29B.map (fun w => (cycQ 3 w : ZMod M)) =
      test29A.map (fun w => (682513 : ZMod M) - (cycQ 3 w : ZMod M)) := by
  dsimp only
  have hord71 : orderOf (2 : ZMod 71) = 35 := test27_order_two_mod_71_and_recovery_mechanism.1
  have hord14303 : orderOf (2 : ZMod 14303) = 7151 := by
    have hprime : Nat.Prime 7151 := by norm_num
    have hpow : (2 : ZMod 14303) ^ 7151 = 1 := by decide
    have hdvd : orderOf (2 : ZMod 14303) ∣ 7151 := orderOf_dvd_of_pow_eq_one hpow
    rcases hprime.eq_one_or_self_of_dvd _ hdvd with h1 | hself
    · have hne : (2 : ZMod 14303) ^ 1 ≠ 1 := by decide
      have hp := pow_orderOf_eq_one (2 : ZMod 14303)
      rw [h1] at hp; exact absurd hp hne
    · exact hself
  have hord_of_250285 : ∀ x : ZMod 1015513,
      x ^ 250285 = 1 → x ^ 50057 ≠ 1 → x ^ 35755 ≠ 1 → x ^ 35 ≠ 1 → orderOf x = 250285 := by
    intro x hfull h5 h7 h7151
    have hdvd : orderOf x ∣ 250285 := orderOf_dvd_of_pow_eq_one hfull
    by_contra hne
    have hlt : orderOf x < 250285 := lt_of_le_of_ne (Nat.le_of_dvd (by decide) hdvd) hne
    obtain ⟨k, hk⟩ := hdvd
    have hk_gt1 : 1 < k := by nlinarith
    have hp_dvd : (Nat.minFac k) ∣ 250285 := dvd_trans (Nat.minFac_dvd k) ⟨orderOf x, by linarith⟩
    have hp_prime : Nat.Prime (Nat.minFac k) := Nat.minFac_prime (by omega)
    have hfac : 250285 = 5 * 7 * 7151 := by norm_num
    have hp_cases : Nat.minFac k = 5 ∨ Nat.minFac k = 7 ∨ Nat.minFac k = 7151 := by
      rw [hfac] at hp_dvd
      rcases hp_prime.dvd_mul.mp hp_dvd with h57 | h7151'
      · rcases hp_prime.dvd_mul.mp h57 with h5' | h7'
        · left; exact ((by norm_num : Nat.Prime 5).dvd_iff_eq hp_prime.ne_one).mp h5' |>.symm
        · right; left; exact ((by norm_num : Nat.Prime 7).dvd_iff_eq hp_prime.ne_one).mp h7' |>.symm
      · right; right; exact ((by norm_num : Nat.Prime 7151).dvd_iff_eq hp_prime.ne_one).mp h7151' |>.symm
    have hord_dvd_quot : orderOf x ∣ 250285 / Nat.minFac k := by
      obtain ⟨m, hm⟩ := Nat.minFac_dvd k
      refine ⟨m, ?_⟩
      have h1 : Nat.minFac k * (orderOf x * m) = 250285 := by
        calc Nat.minFac k * (orderOf x * m) = orderOf x * (Nat.minFac k * m) := by ring
          _ = orderOf x * k := by rw [← hm]
          _ = 250285 := hk.symm
      exact (Nat.eq_div_of_mul_eq_right hp_prime.ne_zero h1).symm
    rcases hp_cases with h5' | h7' | h7151'
    · rw [h5'] at hord_dvd_quot
      exact h5 (orderOf_dvd_iff_pow_eq_one.mp hord_dvd_quot)
    · rw [h7'] at hord_dvd_quot
      exact h7 (orderOf_dvd_iff_pow_eq_one.mp hord_dvd_quot)
    · rw [h7151'] at hord_dvd_quot
      exact h7151 (orderOf_dvd_iff_pow_eq_one.mp hord_dvd_quot)
  have hordM2 : orderOf (2 : ZMod 1015513) = 250285 :=
    hord_of_250285 2 (by decide) (by decide) (by decide) (by decide)
  have hordM3 : orderOf (3 : ZMod 1015513) = 250285 :=
    hord_of_250285 3 (by decide) (by decide) (by decide) (by decide)
  have hD_dvd : ∀ e : Fin 5 → Bool, 1015513 ∣ (cycD 3 (test29Word e)).natAbs := by
    intro e
    have hlen := (test29Word_len_sum_letters e).1
    have hsum := (test29Word_len_sum_letters e).2.1
    rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold cycD
    rw [hlen, hsum]
    push_cast
    decide
  have huniq_zero : ∀ e : Fin 5 → Bool,
      1015513 ∣ (cycQ 3 (test29Word e)).natAbs ↔ e = (fun _ => false) := by
    intro e
    rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, test29Word_cycQ_mod_M e]
    constructor
    · intro h0
      ext i
      have hall : e 0 = false ∧ e 1 = false ∧ e 2 = false ∧ e 3 = false ∧ e 4 = false := by
        cases h0e : e 0 <;> cases h1e : e 1 <;> cases h2e : e 2 <;>
          cases h3e : e 3 <;> cases h4e : e 4
        all_goals
          simp only [h0e, h1e, h2e, h3e, h4e] at h0
          first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | exact absurd h0 (by decide)
      fin_cases i
      · exact hall.1
      · exact hall.2.1
      · exact hall.2.2.1
      · exact hall.2.2.2.1
      · exact hall.2.2.2.2
    · rintro rfl; simp
  have hzero_A : (0 : ZMod 1015513) ∈ test29A.map (fun w => (cycQ 3 w : ZMod 1015513)) := by
    rw [Multiset.mem_map]
    refine ⟨test29Word (fun _ => false), ?_, ?_⟩
    · unfold test29A
      rw [Multiset.mem_map]
      exact ⟨fun _ => false, by simp [evenMask5, parity5], rfl⟩
    · rw [test29Word_cycQ_mod_M]; simp
  have hzero_B : (0 : ZMod 1015513) ∉ test29B.map (fun w => (cycQ 3 w : ZMod 1015513)) := by
    rw [Multiset.mem_map]
    rintro ⟨w, hwB, hw0⟩
    unfold test29B at hwB
    rw [Multiset.mem_map] at hwB
    obtain ⟨e, heB, rfl⟩ := hwB
    have he0 : e = (fun _ => false) :=
      (huniq_zero e).mp (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hw0))
    rw [he0] at heB
    have : parity5 (fun _ => false) = true := (Finset.mem_filter.mp (Finset.mem_val.mp heB)).2
    exact absurd this (by decide)
  have hrefl : test29B.map (fun w => (cycQ 3 w : ZMod 1015513)) =
      test29A.map (fun w => (682513 : ZMod 1015513) - (cycQ 3 w : ZMod 1015513)) := by
    unfold test29A test29B
    rw [Multiset.map_map, Multiset.map_map]
    exact (multiset_map_even_eq_odd_of_involution notMask5 notMask5_invol parity5_notMask5
      (fun e => (682513 : ZMod 1015513) - (cycQ 3 (test29Word e) : ZMod 1015513))
      (fun e => (cycQ 3 (test29Word e) : ZMod 1015513)) (fun e => by
        rw [test29Word_cycQ_mod_M (notMask5 e), test29Word_cycQ_mod_M e]
        unfold notMask5
        cases e 0 <;> cases e 1 <;> cases e 2 <;> cases e 3 <;> cases e 4 <;> decide)).symm
  refine ⟨by norm_num, by norm_num, by norm_num, hord71, hord14303, hordM2, hordM3,
    by rw [hordM2, hordM3]; decide,
    by simp [test29A, evenMask5_card], by simp [test29B, oddMask5_card],
    fun e => ?_, huniq_zero, ⟨hzero_A, hzero_B⟩, hrefl⟩
  have hl := test29Word_len_sum_letters e
  exact ⟨hl.1, hl.2.1, hD_dvd e, test29Word_strict_raney e, test29Word_primitive e,
    fun v hv => ⟨(hl.2.2 v hv).1, (hl.2.2 v hv).2,
      by rw [hord71]; have := (hl.2.2 v hv).2; omega,
      by rw [hord14303]; have := (hl.2.2 v hv).2; omega⟩⟩

/-- General intact-switch all-rotation marginal matching for ANY prefix `P` prepended to `test29Word`. -/
private lemma test29_prepend_all_rotations_match (P : List ℕ) (j : ℕ) (hj : j ≤ P.length + 68) :
    (evenMask5.val.map (fun e => (cycQ 3 ((P ++ test29Word e).rotate j) : ZMod 71)) =
     oddMask5.val.map (fun e => (cycQ 3 ((P ++ test29Word e).rotate j) : ZMod 71))) ∧
    (evenMask5.val.map (fun e => (cycQ 3 ((P ++ test29Word e).rotate j) : ZMod 14303)) =
     oddMask5.val.map (fun e => (cycQ 3 ((P ++ test29Word e).rotate j) : ZMod 14303))) := by
  have hQ71 : ∀ b : Bool, (cycQ 3 (test29Sw1 (!b)) : ZMod 71) = (cycQ 3 (test29Sw1 b) : ZMod 71) := by
    intro b; cases b <;> decide
  have hQ14 : ∀ b : Bool, (cycQ 3 (test29Sw2 (!b)) : ZMod 14303) = (cycQ 3 (test29Sw2 b) : ZMod 14303) := by
    intro b; cases b <;> decide
  constructor
  · -- Choose intact sw1 switch: bit 1 if P.length + 27 < j < P.length + 30, else bit 0
    by_cases hcut : P.length + 27 < j ∧ j < P.length + 30
    · refine multiset_map_even_eq_odd_of_flip 1 _ fun e => ?_
      let u := P ++ List.replicate 27 1 ++ test29Sw1 (e 0)
      let v := test29Sw1 (e 2) ++ test29Sw2 (e 3) ++ test29Sw2 (e 4) ++ test29Tail
      have hdecomp : ∀ e' : Fin 5 → Bool,
          P ++ test29Word e' =
            (P ++ List.replicate 27 1 ++ test29Sw1 (e' 0)) ++ test29Sw1 (e' 1) ++
              (test29Sw1 (e' 2) ++ test29Sw2 (e' 3) ++ test29Sw2 (e' 4) ++ test29Tail) := by
        intro e'; simp [test29Word, List.append_assoc]
      have hflip : flipBit5 1 e 0 = e 0 ∧ flipBit5 1 e 1 = !(e 1) ∧ flipBit5 1 e 2 = e 2 ∧
          flipBit5 1 e 3 = e 3 ∧ flipBit5 1 e 4 = e 4 := by
        simp [flipBit5]
      rw [hdecomp (flipBit5 1 e), hdecomp e, hflip.1, hflip.2.1, hflip.2.2.1, hflip.2.2.2.1, hflip.2.2.2.2]
      have hulen : u.length = P.length + 30 := by
        simp [u, (test29Sw1_props _).1]
      have htot : (u ++ test29Sw1 (!(e 1)) ++ v).length = P.length + 68 := by
        have := congrArg List.length (hdecomp (flipBit5 1 e))
        rw [List.length_append, (test29Word_len_sum_letters _).1] at this
        simpa [u, v, hflip.1, hflip.2.1, hflip.2.2.1, hflip.2.2.2.1, hflip.2.2.2.2] using this.symm
      exact intact_switch_rotProj_eq 3 71 u (test29Sw1 (!(e 1))) (test29Sw1 (e 1)) v
        (by rw [(test29Sw1_props _).1, (test29Sw1_props _).1])
        (by rw [(test29Sw1_props _).2.1, (test29Sw1_props _).2.1])
        (hQ71 (e 1)) (by omega) (Or.inl (by omega))
    · refine multiset_map_even_eq_odd_of_flip 0 _ fun e => ?_
      let u := P ++ List.replicate 27 1
      let v := test29Sw1 (e 1) ++ test29Sw1 (e 2) ++ test29Sw2 (e 3) ++ test29Sw2 (e 4) ++ test29Tail
      have hdecomp : ∀ e' : Fin 5 → Bool,
          P ++ test29Word e' =
            (P ++ List.replicate 27 1) ++ test29Sw1 (e' 0) ++
              (test29Sw1 (e' 1) ++ test29Sw1 (e' 2) ++ test29Sw2 (e' 3) ++ test29Sw2 (e' 4) ++ test29Tail) := by
        intro e'; simp [test29Word, List.append_assoc]
      have hflip : flipBit5 0 e 0 = !(e 0) ∧ flipBit5 0 e 1 = e 1 ∧ flipBit5 0 e 2 = e 2 ∧
          flipBit5 0 e 3 = e 3 ∧ flipBit5 0 e 4 = e 4 := by
        simp [flipBit5]
      rw [hdecomp (flipBit5 0 e), hdecomp e, hflip.1, hflip.2.1, hflip.2.2.1, hflip.2.2.2.1, hflip.2.2.2.2]
      have hulen : u.length = P.length + 27 := by simp [u]
      have htot : (u ++ test29Sw1 (!(e 0)) ++ v).length = P.length + 68 := by
        have := congrArg List.length (hdecomp (flipBit5 0 e))
        rw [List.length_append, (test29Word_len_sum_letters _).1] at this
        simpa [u, v, hflip.1, hflip.2.1, hflip.2.2.1, hflip.2.2.2.1, hflip.2.2.2.2] using this.symm
      exact intact_switch_rotProj_eq 3 71 u (test29Sw1 (!(e 0))) (test29Sw1 (e 0)) v
        (by rw [(test29Sw1_props _).1, (test29Sw1_props _).1])
        (by rw [(test29Sw1_props _).2.1, (test29Sw1_props _).2.1])
        (hQ71 (e 0)) (by omega)
        (by rw [hulen, (test29Sw1_props _).1]; omega)
  · -- Choose intact sw2 switch: bit 4 if P.length + 36 < j < P.length + 43, else bit 3
    by_cases hcut : P.length + 36 < j ∧ j < P.length + 43
    · refine multiset_map_even_eq_odd_of_flip 4 _ fun e => ?_
      let u := P ++ List.replicate 27 1 ++ test29Sw1 (e 0) ++ test29Sw1 (e 1) ++
          test29Sw1 (e 2) ++ test29Sw2 (e 3)
      let v := test29Tail
      have hdecomp : ∀ e' : Fin 5 → Bool,
          P ++ test29Word e' =
            (P ++ List.replicate 27 1 ++ test29Sw1 (e' 0) ++ test29Sw1 (e' 1) ++
              test29Sw1 (e' 2) ++ test29Sw2 (e' 3)) ++ test29Sw2 (e' 4) ++ test29Tail := by
        intro e'; simp [test29Word, List.append_assoc]
      have hflip : flipBit5 4 e 0 = e 0 ∧ flipBit5 4 e 1 = e 1 ∧ flipBit5 4 e 2 = e 2 ∧
          flipBit5 4 e 3 = e 3 ∧ flipBit5 4 e 4 = !(e 4) := by
        simp [flipBit5]
      rw [hdecomp (flipBit5 4 e), hdecomp e, hflip.1, hflip.2.1, hflip.2.2.1, hflip.2.2.2.1, hflip.2.2.2.2]
      have hulen : u.length = P.length + 43 := by
        simp [u, (test29Sw1_props _).1, (test29Sw2_props _).1]
      have htot : (u ++ test29Sw2 (!(e 4)) ++ v).length = P.length + 68 := by
        have := congrArg List.length (hdecomp (flipBit5 4 e))
        rw [List.length_append, (test29Word_len_sum_letters _).1] at this
        simpa [u, v, hflip.1, hflip.2.1, hflip.2.2.1, hflip.2.2.2.1, hflip.2.2.2.2] using this.symm
      exact intact_switch_rotProj_eq 3 14303 u (test29Sw2 (!(e 4))) (test29Sw2 (e 4)) v
        (by rw [(test29Sw2_props _).1, (test29Sw2_props _).1])
        (by rw [(test29Sw2_props _).2.1, (test29Sw2_props _).2.1])
        (hQ14 (e 4)) (by omega) (Or.inl (by omega))
    · refine multiset_map_even_eq_odd_of_flip 3 _ fun e => ?_
      let u := P ++ List.replicate 27 1 ++ test29Sw1 (e 0) ++ test29Sw1 (e 1) ++ test29Sw1 (e 2)
      let v := test29Sw2 (e 4) ++ test29Tail
      have hdecomp : ∀ e' : Fin 5 → Bool,
          P ++ test29Word e' =
            (P ++ List.replicate 27 1 ++ test29Sw1 (e' 0) ++ test29Sw1 (e' 1) ++ test29Sw1 (e' 2)) ++
              test29Sw2 (e' 3) ++ (test29Sw2 (e' 4) ++ test29Tail) := by
        intro e'; simp [test29Word, List.append_assoc]
      have hflip : flipBit5 3 e 0 = e 0 ∧ flipBit5 3 e 1 = e 1 ∧ flipBit5 3 e 2 = e 2 ∧
          flipBit5 3 e 3 = !(e 3) ∧ flipBit5 3 e 4 = e 4 := by
        simp [flipBit5]
      rw [hdecomp (flipBit5 3 e), hdecomp e, hflip.1, hflip.2.1, hflip.2.2.1, hflip.2.2.2.1, hflip.2.2.2.2]
      have hulen : u.length = P.length + 36 := by
        simp [u, (test29Sw1_props _).1]
      have htot : (u ++ test29Sw2 (!(e 3)) ++ v).length = P.length + 68 := by
        have := congrArg List.length (hdecomp (flipBit5 3 e))
        rw [List.length_append, (test29Word_len_sum_letters _).1] at this
        simpa [u, v, hflip.1, hflip.2.1, hflip.2.2.1, hflip.2.2.2.1, hflip.2.2.2.2] using this.symm
      exact intact_switch_rotProj_eq 3 14303 u (test29Sw2 (!(e 3))) (test29Sw2 (e 3)) v
        (by rw [(test29Sw2_props _).1, (test29Sw2_props _).1])
        (by rw [(test29Sw2_props _).2.1, (test29Sw2_props _).2.1])
        (hQ14 (e 3)) (by omega)
        (by rw [hulen, (test29Sw2_props _).1]; omega)

/-- **Part 1A Master Theorem — Test 29 All-68-Rotation Proper-Conductor Marginal Ambiguity:**
For EVERY rotation `j : Fin 68`, `test29A` and `test29B` have IDENTICAL mod-`71` AND mod-`14303`
rotation-`j` multisets, while `0 ∈ Q(test29A) mod 1015513` and `0 ∉ Q(test29B) mod 1015513`. -/
theorem test29_all_68_rotations_marginal_ambiguity :
    ∀ j : Fin 68,
      test29A.map (fun w => rotProjLen 3 71 68 w j) =
        test29B.map (fun w => rotProjLen 3 71 68 w j) ∧
      test29A.map (fun w => rotProjLen 3 14303 68 w j) =
        test29B.map (fun w => rotProjLen 3 14303 68 w j) := by
  intro j
  have h := test29_prepend_all_rotations_match [] j.1 (by simp)
  unfold test29A test29B rotProjLen
  simpa [Multiset.map_map] using h

/-! ### Part 1B — Infinitely Many Coprime Ceiling Signatures at `M = 71 · 14303` -/

/-- **Part 1B — Infinitely Many Coprime Ceiling-Corridor All-Rotation Ambiguity Ensembles at `M = 71 · 14303`:**
For every `N : ℕ`, there exist `K ≥ N`, `S`, and 16-vs-16 primitive strict Raney ceiling-corridor
ensembles `A, B` with `Nat.Coprime K S`, `(K, S) ≡ (68, 108) [MOD 250285]`, `M ∣ 2^S - 3^K`,
`max letter ≤ 8 < 35 < 7151`, `0 ∈ Q(A) mod M`, `0 ∉ Q(B) mod M`, and IDENTICAL mod-`71` and
mod-`14303` marginals at EVERY rotation `j : Fin K`. -/
theorem test29_infinite_coprime_ceiling_ambiguity (N : ℕ) :
    let M : ℕ := 1015513
    let L₀ : ℕ := 250285
    ∃ K S : ℕ, ∃ A B : Multiset (List ℕ),
      N ≤ K ∧ Nat.Coprime K S ∧ 3 ^ K < 2 ^ S ∧ 2 ^ S < 2 * 3 ^ K ∧
      K ≡ 68 [MOD L₀] ∧ S ≡ 108 [MOD L₀] ∧ M ∣ (2 ^ S - 3 ^ K) ∧
      A.card = 16 ∧ B.card = 16 ∧
      (∀ w ∈ A + B, w.length = K ∧ w.sum = S ∧ IsCorridorWord K w ∧
        IsStrictRaney w ∧ IsPrimitiveWord w ∧ (∀ v ∈ w, 1 ≤ v ∧ v ≤ 8)) ∧
      ((0 : ZMod M) ∈ A.map (fun w => (cycQ 3 w : ZMod M)) ∧
       (0 : ZMod M) ∉ B.map (fun w => (cycQ 3 w : ZMod M))) ∧
      (∀ j : Fin K,
        A.map (fun w => rotProjLen 3 71 K w j) = B.map (fun w => rotProjLen 3 71 K w j) ∧
        A.map (fun w => rotProjLen 3 14303 K w j) = B.map (fun w => rotProjLen 3 14303 K w j)) := by
  dsimp only
  have hcor0 : 3 ^ 68 < 2 ^ 108 := by decide
  have hcop0 : Nat.Coprime (Nat.gcd 68 108) 250285 := by decide
  obtain ⟨A₀, B₀, hLA, hLB, hK_ge, hcop_KS, hcor_low, hcor_upp, hslope, hlt2⟩ :=
    coprime_ceiling_corridor_prepend_lift (L := 250285) (K₀ := 68) (S₀ := 108)
      (by decide) (by decide) hcor0 hcop0 N
  let P : List ℕ := List.replicate A₀ 1 ++ List.replicate B₀ 2
  set K : ℕ := A₀ + B₀ + 68
  set S : ℕ := A₀ + 2 * B₀ + 108
  let liftWord : (Fin 5 → Bool) → List ℕ := fun e => P ++ test29Word e
  let A_ens : Multiset (List ℕ) := evenMask5.val.map liftWord
  let B_ens : Multiset (List ℕ) := oddMask5.val.map liftWord
  have h2L : (2 : ZMod 1015513) ^ 250285 = 1 := by decide
  have h3L : (3 : ZMod 1015513) ^ 250285 = 1 := by decide
  have hPlen : P.length = A₀ + B₀ := by simp [P]
  have hPsum : P.sum = A₀ + 2 * B₀ := by simp [P, List.sum_replicate, smul_eq_mul]; ring
  have hceilS : ceilS K = S := ceilS_unique (by omega) hcor_low hcor_upp
  have hQeq : ∀ e : Fin 5 → Bool,
      (cycQ 3 (liftWord e) : ZMod 1015513) = (cycQ 3 (test29Word e) : ZMod 1015513) := by
    intro e
    simpa [liftWord, P, List.append_assoc] using (cycQ_ones_twos_mod_eq h2L h3L hLA hLB (test29Word e)).2.1
  have hDeq : ∀ e : Fin 5 → Bool,
      (cycD 3 (liftWord e) : ZMod 1015513) = (cycD 3 (test29Word e) : ZMod 1015513) := by
    intro e
    simpa [liftWord, P, List.append_assoc] using (cycQ_ones_twos_mod_eq h2L h3L hLA hLB (test29Word e)).2.2
  have hM_dvd_D : 1015513 ∣ (2 ^ S - 3 ^ K) := by
    obtain ⟨a, ha⟩ := hLA
    obtain ⟨b, hb⟩ := hLB
    have h2S : (2 : ZMod 1015513) ^ S = (2 : ZMod 1015513) ^ 108 := by
      dsimp only [S]
      rw [ha, hb, pow_add, pow_add, pow_mul, h2L, one_pow, one_mul,
        mul_comm 2, mul_assoc, pow_mul, h2L, one_pow, one_mul]
    have h3K : (3 : ZMod 1015513) ^ K = (3 : ZMod 1015513) ^ 68 := by
      dsimp only [K]
      rw [ha, hb, pow_add, pow_add, pow_mul, h3L, one_pow, one_mul,
        pow_mul, h3L, one_pow, one_mul]
    have h108_68 : (2 : ZMod 1015513) ^ 108 = (3 : ZMod 1015513) ^ 68 := by decide
    have hcast : ((2 ^ S - 3 ^ K : ℕ) : ZMod 1015513) = 0 := by
      rw [Nat.cast_sub hcor_low.le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
        h2S, h3K, h108_68, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hK_mod : K ≡ 68 [MOD 250285] := by
    obtain ⟨a, ha⟩ := hLA
    obtain ⟨b, hb⟩ := hLB
    change (A₀ + B₀ + 68) % 250285 = 68 % 250285
    rw [ha, hb, show 250285 * a + 250285 * b + 68 = 68 + 250285 * (a + b) by ring, Nat.add_mul_mod_self_left]
  have hS_mod : S ≡ 108 [MOD 250285] := by
    obtain ⟨a, ha⟩ := hLA
    obtain ⟨b, hb⟩ := hLB
    change (A₀ + 2 * B₀ + 108) % 250285 = 108 % 250285
    rw [ha, hb, show 250285 * a + 2 * (250285 * b) + 108 = 108 + 250285 * (a + 2 * b) by ring,
      Nat.add_mul_mod_self_left]
  have hseed := test29_orders_and_seed_properties
  refine ⟨K, S, A_ens, B_ens, hK_ge, hcop_KS, hcor_low, hcor_upp, hK_mod, hS_mod, hM_dvd_D,
    by simp [A_ens, evenMask5_card], by simp [B_ens, oddMask5_card], ?_, ?_, ?_⟩
  · intro w hw
    have hex : ∃ e : Fin 5 → Bool, w = liftWord e := by
      rw [Multiset.mem_add] at hw
      rcases hw with hw | hw
      · obtain ⟨e, _, rfl⟩ := Multiset.mem_map.mp hw; exact ⟨e, rfl⟩
      · obtain ⟨e, _, rfl⟩ := Multiset.mem_map.mp hw; exact ⟨e, rfl⟩
    obtain ⟨e, rfl⟩ := hex
    have hl := test29Word_len_sum_letters e
    have hlenw : (liftWord e).length = K := by simp [liftWord, hPlen, hl.1, K]
    have hsumw : (liftWord e).sum = S := by simp [liftWord, hPsum, hl.2.1, S]
    have hletters : ∀ v ∈ liftWord e, 1 ≤ v ∧ v ≤ 8 := by
      intro v hv
      simp only [liftWord, P, List.mem_append, List.mem_replicate] at hv
      rcases hv with (⟨_, rfl⟩ | ⟨_, rfl⟩) | hv
      · omega
      · omega
      · exact hl.2.2 v hv
    have hraney : IsStrictRaney (liftWord e) := by
      have h1 := isStrictRaney_prepend_ones_twos (test29Word_strict_raney e)
        (by rw [hl.1]; decide) (by rw [hl.1, hl.2.1]; decide)
        (by rw [hl.1, hl.2.1]; exact hslope)
        (by rw [hl.1, hl.2.1]; exact hlt2)
      simpa [liftWord, P, List.append_assoc] using h1
    have hprim : IsPrimitiveWord (liftWord e) :=
      isPrimitiveWord_of_coprime_length_sum (by rw [hlenw, hsumw]; exact hcop_KS)
    exact ⟨hlenw, hsumw, ⟨hlenw, fun v hv => (hletters v hv).1, hsumw.trans hceilS.symm⟩,
      hraney, hprim, hletters⟩
  · have hA_eq : A_ens.map (fun w => (cycQ 3 w : ZMod 1015513)) =
        test29A.map (fun w => (cycQ 3 w : ZMod 1015513)) := by
      unfold A_ens test29A
      rw [Multiset.map_map, Multiset.map_map]
      exact Multiset.map_congr rfl fun e _ => hQeq e
    have hB_eq : B_ens.map (fun w => (cycQ 3 w : ZMod 1015513)) =
        test29B.map (fun w => (cycQ 3 w : ZMod 1015513)) := by
      unfold B_ens test29B
      rw [Multiset.map_map, Multiset.map_map]
      exact Multiset.map_congr rfl fun e _ => hQeq e
    rw [hA_eq, hB_eq]
    exact hseed.2.2.2.2.2.2.2.2.2.2.2.2.1
  · intro j
    have hj : j.1 ≤ P.length + 68 := by rw [hPlen]; omega
    have h := test29_prepend_all_rotations_match P j.1 hj
    unfold A_ens B_ens rotProjLen
    simpa [Multiset.map_map, liftWord] using h

/-! ### Part 1C — Unbounded Semiprime Targets `M = 5 q` with Binary `{1, 2}` Letters Alone! -/

/-- For every bound `Q₀`, there exist `s` and a prime `q > Q₀` with `5 ∥ 2^s - 3` and `q ∣ 2^s - 3`. -/
theorem exists_prime_dvd_two_pow_sub_three_exact_five (Q₀ : ℕ) :
    ∃ s q : ℕ, 3 ≤ s ∧ Nat.Prime q ∧ Q₀ < q ∧
      5 ∣ (2 ^ s - 3) ∧ ¬ 25 ∣ (2 ^ s - 3) ∧ q ∣ (2 ^ s - 3) := by
  set B := max Q₀ 5
  let S_pr : Finset ℕ := (Finset.range (B + 1)).filter (fun p => Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 5)
  let t : ℕ := 20 * ∏ p ∈ S_pr, (p - 1)
  let s : ℕ := 3 + t
  have hs3 : 3 ≤ s := Nat.le_add_right 3 t
  have h2pow_gt : 8 ≤ 2 ^ s := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs3
  have ht_pos : 1 ≤ t := by
    have hprod : 1 ≤ ∏ p ∈ S_pr, (p - 1) := by
      apply Finset.one_le_prod
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2.1
      have := hp'.two_le
      omega
    dsimp only [t]; omega
  -- 20 | t, so 2^t ≡ 1 (mod 25), hence 2^s = 8 * 2^t ≡ 8 (mod 25), giving 5 | 2^s - 3 and ¬ 25 | 2^s - 3
  have h2t_mod25 : (2 : ZMod 25) ^ t = 1 := by
    have h20 : (2 : ZMod 25) ^ 20 = 1 := by decide
    dsimp only [t]
    rw [pow_mul, h20, one_pow]
  have h2s_mod25 : ((2 ^ s - 3 : ℕ) : ZMod 25) = 5 := by
    have hZ : (((2 ^ s - 3 : ℕ) : ℤ) : ZMod 25) = 5 := by
      rw [Nat.cast_sub (by omega : 3 ≤ 2 ^ s)]
      push_cast
      dsimp only [s]
      rw [pow_add, h2t_mod25, mul_one]
      decide
    simpa using hZ
  have h5_dvd : 5 ∣ (2 ^ s - 3) := by
    have hmod5 : ((2 ^ s - 3 : ℕ) : ZMod 5) = 0 := by
      have hcast := congrArg (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)) h2s_mod25
      rw [map_natCast] at hcast
      have h5z : ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5) 5 = 0 := by decide
      rw [h5z] at hcast
      exact hcast
    exact (ZMod.natCast_eq_zero_iff _ _).mp hmod5
  have h25_ndvd : ¬ 25 ∣ (2 ^ s - 3) := by
    intro hd
    have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [h2s_mod25] at h0
    exact absurd h0 (by decide)
  -- Check (2^s - 3) / 5 > 1
  have hquot_gt1 : 1 < (2 ^ s - 3) / 5 := by
    have hs23 : 23 ≤ s := by
      dsimp only [s, t]
      have hprod : 1 ≤ ∏ p ∈ S_pr, (p - 1) := Finset.one_le_prod fun p hp => by
        have := (Finset.mem_filter.mp hp).2.1.two_le; omega
      omega
    have h2_23 : 2 ^ 23 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs23
    have hbig : 10 ≤ 2 ^ s - 3 := by
      have : 2 ^ 23 = 8388608 := by norm_num
      omega
    omega
  let q : ℕ := Nat.minFac ((2 ^ s - 3) / 5)
  have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
  have hq_dvd_quot : q ∣ (2 ^ s - 3) / 5 := Nat.minFac_dvd _
  have hq_dvd : q ∣ (2 ^ s - 3) := dvd_trans hq_dvd_quot (Nat.div_dvd_of_dvd h5_dvd)
  have hq_gt_B : B < q := by
    by_contra hle
    push Not at hle
    by_cases hq2 : q = 2
    · rw [hq2] at hq_dvd
      have hodd : Odd (2 ^ s - 3) := by
        have h1 : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have h2 : 2 ^ (s - 1) ≥ 4 := by
          have : 2 ^ 2 ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          norm_num at this; exact this
        exact ⟨2 ^ (s - 1) - 2, by omega⟩
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hq_dvd)
    · by_cases hq5 : q = 5
      · rw [hq5] at hq_dvd_quot
        have h25 : 25 ∣ (2 ^ s - 3) := by
          obtain ⟨k, hk⟩ := hq_dvd_quot
          refine ⟨k, ?_⟩
          have hmul := Nat.mul_div_cancel' h5_dvd
          omega
        exact h25_ndvd h25
      · -- q ∈ S_pr, so (q - 1) | t, so 2^t ≡ 1 (mod q), hence 2^s - 3 ≡ 5 (mod q), forcing q | 5!
        have hqS : q ∈ S_pr :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq_prime, hq2, hq5⟩
        have hqm1_dvd_t : (q - 1) ∣ t :=
          dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hqS) 20
        have : Fact q.Prime := ⟨hq_prime⟩
        have h2_ne0 : (2 : ZMod q) ≠ 0 := by
          rw [show (2 : ZMod q) = ((2 : ℕ) : ZMod q) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
          intro hd
          exact hq2 ((Nat.prime_two.dvd_iff_eq hq_prime.ne_one).mp hd).symm
        have hflt : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne0
        obtain ⟨k, hk⟩ := hqm1_dvd_t
        have h2t_q : (2 : ZMod q) ^ t = 1 := by rw [hk, pow_mul, hflt, one_pow]
        have h0_q : ((2 ^ s - 3 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq_dvd
        have h5_q : ((2 ^ s - 3 : ℕ) : ZMod q) = 5 := by
          have hZ : (((2 ^ s - 3 : ℕ) : ℤ) : ZMod q) = 5 := by
            rw [Nat.cast_sub (by omega : 3 ≤ 2 ^ s)]
            push_cast
            dsimp only [s]
            rw [pow_add, h2t_q, mul_one]
            norm_num
          simpa using hZ
        rw [h5_q] at h0_q
        have hq_dvd5 : q ∣ 5 := (ZMod.natCast_eq_zero_iff 5 q).mp (by simpa using h0_q)
        have := ((by norm_num : Nat.Prime 5).dvd_iff_eq hq_prime.ne_one).mp hq_dvd5
        exact hq5 this.symm
  exact ⟨s, q, hs3, hq_prime, lt_of_le_of_lt (le_max_left Q₀ 5) hq_gt_B, h5_dvd, h25_ndvd, hq_dvd⟩

private lemma cycQ_replicate_flatten (q : ℤ) (B : List ℕ) (n : ℕ) :
    cycQ q (List.replicate n B).flatten =
      cycQ q B * ∑ i ∈ Finset.range n, (q ^ B.length) ^ (n - 1 - i) * ((2 : ℤ) ^ B.sum) ^ i := by
  induction n with
  | zero => simp [cycQ]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, cycQ_append, ih]
    have hlen : (List.replicate n B).flatten.length = n * B.length := by
      simp [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    rw [hlen, Finset.sum_range_succ', Finset.mul_sum, Finset.mul_sum]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one, mul_comm n B.length, pow_mul]
    rw [mul_add, mul_comm ((q ^ B.length) ^ n) (cycQ q B), add_comm (cycQ q B * (q ^ B.length) ^ n)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [show n - (i + 1) = n - 1 - i by omega, pow_succ']
    ring

private lemma replicate_flatten_length (B : List ℕ) (n : ℕ) :
    (List.replicate n B).flatten.length = n * B.length := by
  simp [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]

private lemma replicate_flatten_sum (B : List ℕ) (n : ℕ) :
    (List.replicate n B).flatten.sum = n * B.sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, List.sum_append, ih]; ring

private lemma mem_replicate_flatten {x : ℕ} {B : List ℕ} {n : ℕ}
    (hx : x ∈ (List.replicate n B).flatten) : x ∈ B := by
  rw [List.mem_flatten] at hx
  obtain ⟨l, hl, hxl⟩ := hx
  rw [List.eq_of_mem_replicate hl] at hxl
  exact hxl

/-- Binary `{1, 2}` switch for mod `5`: `[1, 1, 2]` vs `[2, 1, 1]` (`ΔQ = 10 = 2 · 5`). -/
def binSw5 (b : Bool) : List ℕ := if b then [2, 1, 1] else [1, 1, 2]

/-- Binary `{1, 2}` switch for mod `q` (`q ≥ 7` prime): `q` copies of `[1,2] ++ 1^{q-2} ++ 2^{q-2}`
vs `q` copies of `[2,1] ++ 1^{q-2} ++ 2^{q-2}`. Satisfies `q ∣ ΔQ` and `5 ∤ ΔQ` for EVERY prime `q ≥ 7`! -/
def binSwQ (q : ℕ) (b : Bool) : List ℕ :=
  let step := List.replicate (q - 2) 1 ++ List.replicate (q - 2) 2
  (List.replicate q ((if b then [2, 1] else [1, 2]) ++ step)).flatten

/-- **Part 1C — Unbounded Semiprime `M = 5 q` All-Rotation Ambiguity Using Binary `{1, 2}` Letters Alone:**
For every bound `Q₀`, there exist `s`, prime `q > Q₀` with `5 ∥ 2^s - 3` and `q ∣ 2^s - 3`,
a coprime ceiling signature `(K, S)` with `5 q ∣ 2^S - 3^K`, and 16-vs-16 primitive strict Raney
ensembles `A, B` using **only letters `{1, 2}`** (`2 < ord_5(2), ord_q(2)`) that have identical
mod-`5` and mod-`q` marginals at EVERY rotation `j : Fin K`, while `0 ∈ Q(A) mod (5 q)` and
`0 ∉ Q(B) mod (5 q)`. -/
theorem test29_unbounded_binary_semiprime_ambiguity (Q₀ : ℕ) :
    ∃ s q K S : ℕ, ∃ A B : Multiset (List ℕ),
      Nat.Prime q ∧ Q₀ < q ∧ 5 ∣ (2 ^ s - 3) ∧ ¬ 25 ∣ (2 ^ s - 3) ∧ q ∣ (2 ^ s - 3) ∧
      Nat.Coprime K S ∧ 3 ^ K < 2 ^ S ∧ 2 ^ S < 2 * 3 ^ K ∧ (5 * q) ∣ (2 ^ S - 3 ^ K) ∧
      A.card = 16 ∧ B.card = 16 ∧
      2 < orderOf (2 : ZMod 5) ∧ 2 < orderOf (2 : ZMod q) ∧
      (∀ w ∈ A + B, w.length = K ∧ w.sum = S ∧ IsCorridorWord K w ∧
        IsStrictRaney w ∧ IsPrimitiveWord w ∧ (∀ v ∈ w, v = 1 ∨ v = 2)) ∧
      ((0 : ZMod (5 * q)) ∈ A.map (fun w => (cycQ 3 w : ZMod (5 * q))) ∧
       (0 : ZMod (5 * q)) ∉ B.map (fun w => (cycQ 3 w : ZMod (5 * q)))) ∧
      (∀ j : Fin K,
        A.map (fun w => rotProjLen 3 5 K w j) = B.map (fun w => rotProjLen 3 5 K w j) ∧
        A.map (fun w => rotProjLen 3 q K w j) = B.map (fun w => rotProjLen 3 q K w j)) := by
  obtain ⟨s, q, hs3, hq_prime, hq_gt, h5_dvd, h25_ndvd, hq_dvd⟩ :=
    exists_prime_dvd_two_pow_sub_three_exact_five (max Q₀ 197)
  have hq_gt197 : 197 < q := lt_of_le_of_lt (le_max_right Q₀ 197) hq_gt
  have hq_gtQ0 : Q₀ < q := lt_of_le_of_lt (le_max_left Q₀ 197) hq_gt
  have hq_odd : Odd q := hq_prime.odd_of_ne_two (by omega)
  have : Fact q.Prime := ⟨hq_prime⟩
  have hcop5q : Nat.Coprime 5 q := by
    rw [Nat.Prime.coprime_iff_not_dvd (by norm_num)]
    intro hd
    have := (hq_prime.dvd_iff_eq (by norm_num : (5 : ℕ) ≠ 1)).mp hd
    omega
  set M : ℕ := 5 * q
  set L_M : ℕ := 4 * (q - 1)
  have hM_pos : 1 ≤ M := by omega
  have hLM_pos : 1 ≤ L_M := by omega
  have hcop2q : Nat.Coprime 2 q :=
    (Nat.prime_two.coprime_iff_not_dvd).mpr fun hd => by
      have := (hq_prime.dvd_iff_eq (by norm_num : (2 : ℕ) ≠ 1)).mp hd; omega
  have hcop3q : Nat.Coprime 3 q :=
    ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd).mpr fun hd => by
      have := (hq_prime.dvd_iff_eq (by norm_num : (3 : ℕ) ≠ 1)).mp hd; omega
  have hcop2M : Nat.Coprime 2 M := Nat.Coprime.mul_right (by decide) hcop2q
  have hcop3M : Nat.Coprime 3 M := Nat.Coprime.mul_right (by decide) hcop3q
  -- Prove 2^L_M = 1 and 3^L_M = 1 in ZMod M (by CRT mod 5 and mod q)
  have hpow_LM : ∀ a : ℕ, Nat.Coprime a 5 → Nat.Coprime a q → (a : ZMod M) ^ L_M = 1 := by
    intro a ha5 haq
    have ha5_ne : (a : ZMod 5) ≠ 0 := by
      intro h0
      have hd : 5 ∣ a := (ZMod.natCast_eq_zero_iff a 5).mp h0
      have h1 := Nat.dvd_gcd hd dvd_rfl
      rw [ha5.gcd_eq_one] at h1
      have : 5 ≤ 1 := Nat.le_of_dvd one_pos h1
      omega
    have haq_ne : (a : ZMod q) ≠ 0 := by
      intro h0
      have hd : q ∣ a := (ZMod.natCast_eq_zero_iff a q).mp h0
      have h1 := Nat.dvd_gcd hd dvd_rfl
      rw [haq.gcd_eq_one] at h1
      have : q ≤ 1 := Nat.le_of_dvd one_pos h1
      omega
    have h5 : (a : ZMod 5) ^ L_M = 1 := by
      dsimp only [L_M]; rw [pow_mul]
      have hflt5 : ∀ x : ZMod 5, x ≠ 0 → x ^ 4 = 1 := by decide
      rw [hflt5 _ ha5_ne, one_pow]
    have hq : (a : ZMod q) ^ L_M = 1 := by
      dsimp only [L_M]; rw [mul_comm, pow_mul]
      have : (a : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one haq_ne
      rw [this, one_pow]
    have h5d : ((5 : ℕ) : ℤ) ∣ (a : ℤ) ^ L_M - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [h5, sub_self]
    have hqd : (q : ℤ) ∣ (a : ℤ) ^ L_M - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hq, sub_self]
    have hMd : (M : ℤ) ∣ (a : ℤ) ^ L_M - 1 := by
      have hcopZ : IsCoprime ((5 : ℕ) : ℤ) (q : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop5q
      have := hcopZ.mul_dvd h5d hqd
      simpa [M] using this
    have hM0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr hMd
    push_cast at hM0
    exact sub_eq_zero.mp hM0
  have h2LM : (2 : ZMod M) ^ L_M = 1 := hpow_LM 2 (by decide) hcop2q
  have h3LM : (3 : ZMod M) ^ L_M = 1 := hpow_LM 3 (by decide) hcop3q
  -- Orders of 2 mod 5 and mod q are > 2
  have hord5 : 2 < orderOf (2 : ZMod 5) := by
    have h4 : orderOf (2 : ZMod 5) = 4 := by
      have hdvd : orderOf (2 : ZMod 5) ∣ 4 := orderOf_dvd_of_pow_eq_one (by decide)
      have hne1 : (2 : ZMod 5) ^ 1 ≠ 1 := by decide
      have hne2 : (2 : ZMod 5) ^ 2 ≠ 1 := by decide
      have hmem : orderOf (2 : ZMod 5) ∈ ({1, 2, 4} : Finset ℕ) := by
        have h1 : orderOf (2 : ZMod 5) ∈ Nat.divisors 4 := Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
        have h2 : Nat.divisors 4 = {1, 2, 4} := by decide
        rwa [h2] at h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2 | h4
      · exact absurd (by have h := pow_orderOf_eq_one (2 : ZMod 5); rwa [h1] at h) hne1
      · exact absurd (by have h := pow_orderOf_eq_one (2 : ZMod 5); rwa [h2] at h) hne2
      · exact h4
    omega
  have hordq : 2 < orderOf (2 : ZMod q) := by
    have hpos : 0 < orderOf (2 : ZMod q) := by
      have hfin : IsOfFinOrder (2 : ZMod q) := by
        rw [isOfFinOrder_iff_pow_eq_one]
        refine ⟨q - 1, by omega, ZMod.pow_card_sub_one_eq_one ?_⟩
        rw [show (2 : ZMod q) = ((2 : ℕ) : ZMod q) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
        exact fun hd => by have := (Nat.prime_two.dvd_iff_eq hq_prime.ne_one).mp hd; omega
      exact hfin.orderOf_pos
    by_contra hle
    push Not at hle
    have hcases : orderOf (2 : ZMod q) = 1 ∨ orderOf (2 : ZMod q) = 2 := by omega
    rcases hcases with h1 | h2
    · have hp := pow_orderOf_eq_one (2 : ZMod q); rw [h1, pow_one] at hp
      have h0 : ((1 : ℕ) : ZMod q) = 0 := by
        have : (2 : ZMod q) - 1 = 0 := sub_eq_zero.mpr hp
        have h1eq : ((1 : ℕ) : ZMod q) = (2 : ZMod q) - 1 := by norm_num
        rw [h1eq, this]
      have hd : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp h0
      exact hq_prime.not_dvd_one hd
    · have hp := pow_orderOf_eq_one (2 : ZMod q); rw [h2] at hp
      have h0 : ((3 : ℕ) : ZMod q) = 0 := by
        have : (2 : ZMod q) ^ 2 - 1 = 0 := sub_eq_zero.mpr hp
        have h3 : ((3 : ℕ) : ZMod q) = (2 : ZMod q) ^ 2 - 1 := by norm_num
        rw [h3, this]
      have hd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h0
      have := Nat.le_of_dvd (by decide) hd; omega
  -- Properties of binSw5
  have hsw5_props : ∀ b : Bool, (binSw5 b).length = 3 ∧ (binSw5 b).sum = 4 ∧
      (∀ v ∈ binSw5 b, v = 1 ∨ v = 2) ∧
      cycQ 3 (binSw5 b) = 19 + (if b then 10 else 0) := by
    intro b; cases b <;> decide
  -- Properties of binSwQ q
  let stepQ : List ℕ := List.replicate (q - 2) 1 ++ List.replicate (q - 2) 2
  have hstepQ_len : stepQ.length = 2 * (q - 2) := by simp [stepQ]; omega
  have hstepQ_sum : stepQ.sum = 3 * (q - 2) := by
    simp [stepQ, List.sum_replicate, smul_eq_mul]; omega
  have hswQ_block_len : ∀ b : Bool, ((if b then [2, 1] else [1, 2]) ++ stepQ).length = 2 * (q - 1) := by
    intro b; cases b <;> simp [hstepQ_len] <;> omega
  have hswQ_block_sum : ∀ b : Bool, ((if b then [2, 1] else [1, 2]) ++ stepQ).sum = 3 * (q - 1) := by
    intro b; cases b <;> simp [hstepQ_sum] <;> omega
  have hswQ_len : ∀ b : Bool, (binSwQ q b).length = q * (2 * (q - 1)) := by
    intro b; unfold binSwQ; rw [replicate_flatten_length, hswQ_block_len]
  have hswQ_sum : ∀ b : Bool, (binSwQ q b).sum = q * (3 * (q - 1)) := by
    intro b; unfold binSwQ; rw [replicate_flatten_sum, hswQ_block_sum]
  have hswQ_bin : ∀ b : Bool, ∀ v ∈ binSwQ q b, v = 1 ∨ v = 2 := by
    intro b v hv
    have hv' := mem_replicate_flatten hv
    simp only [List.mem_append, List.mem_replicate] at hv'
    rcases hv' with h1 | (⟨_, rfl⟩ | ⟨_, rfl⟩)
    · cases b <;> simp at h1 <;> omega
    · left; rfl
    · right; rfl
  -- Exact ΔQ(binSwQ q) formula and its mod-q (= 0) and mod-5 (≠ 0) values!
  set ΔQ_swQ : ℤ := cycQ 3 (binSwQ q true) - cycQ 3 (binSwQ q false)
  have hΔQ_swQ_eq : ΔQ_swQ =
      (2 * 3 ^ (2 * (q - 2))) *
        ∑ i ∈ Finset.range q, ((3 : ℤ) ^ (2 * (q - 1))) ^ (q - 1 - i) *
          ((2 : ℤ) ^ (3 * (q - 1))) ^ i := by
    dsimp only [ΔQ_swQ]
    unfold binSwQ
    rw [cycQ_replicate_flatten, cycQ_replicate_flatten, hswQ_block_len true, hswQ_block_len false,
      hswQ_block_sum true, hswQ_block_sum false, ← sub_mul]
    congr 1
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [cycQ_append 3 [2, 1], cycQ_append 3 [1, 2]]
    have hQ12 : cycQ 3 [1, 2] = 5 := by decide
    have hQ21 : cycQ 3 [2, 1] = 7 := by decide
    have hS12 : ([1, 2] : List ℕ).sum = 3 := by decide
    have hS21 : ([2, 1] : List ℕ).sum = 3 := by decide
    rw [hQ12, hQ21, hS12, hS21]
    have hlen_s : (List.replicate (q - 2) 1 ++ List.replicate (q - 2) 2).length = 2 * (q - 2) := hstepQ_len
    rw [hlen_s]
    ring
  have hΔQ_swQ_mod_q : (ΔQ_swQ : ZMod q) = 0 := by
    rw [hΔQ_swQ_eq]
    push_cast
    have h2q : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one (by
      rw [show (2 : ZMod q) = ((2 : ℕ) : ZMod q) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd => by have := (Nat.prime_two.dvd_iff_eq hq_prime.ne_one).mp hd; omega)
    have h3q : (3 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one (by
      rw [show (3 : ZMod q) = ((3 : ℕ) : ZMod q) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd => by have := ((by norm_num : Nat.Prime 3).dvd_iff_eq hq_prime.ne_one).mp hd; omega)
    have hsum_q : (∑ i ∈ Finset.range q,
        (((3 : ZMod q) ^ (2 * (q - 1))) ^ (q - 1 - i) * ((2 : ZMod q) ^ (3 * (q - 1))) ^ i)) = 0 := by
      have hterm : ∀ i ∈ Finset.range q,
          ((3 : ZMod q) ^ (2 * (q - 1))) ^ (q - 1 - i) * ((2 : ZMod q) ^ (3 * (q - 1))) ^ i = 1 := by
        intro i _
        rw [mul_comm 2, pow_mul, h3q, one_pow, one_pow, mul_comm 3, pow_mul, h2q, one_pow, one_pow, one_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        ZMod.natCast_self]
    rw [hsum_q, mul_zero]
  have hmul5_ne : ∀ x y : ZMod 5, x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by decide
  have hpow5_ne : ∀ (x : ZMod 5) (n : ℕ), x ≠ 0 → x ^ n ≠ 0 := by
    intro x n hx
    induction n with
    | zero => rw [pow_zero]; decide
    | succ n ih => rw [pow_succ]; exact hmul5_ne _ _ ih hx
  have hΔQ_swQ_mod_5_ne : (ΔQ_swQ : ZMod 5) ≠ 0 := by
    rw [hΔQ_swQ_eq]
    push_cast
    have h3_sq : (3 : ZMod 5) ^ (2 * (q - 1)) = 1 := by
      obtain ⟨m, hm⟩ := hq_odd
      have hqm1 : 2 * (q - 1) = 4 * m := by omega
      rw [hqm1, pow_mul, show (3 : ZMod 5) ^ 4 = 1 by decide, one_pow]
    have hpref_ne : (2 : ZMod 5) * (3 : ZMod 5) ^ (2 * (q - 2)) ≠ 0 :=
      hmul5_ne 2 _ (by decide) (hpow5_ne 3 _ (by decide))
    apply hmul5_ne _ _ hpref_ne
    -- Split by q % 4 = 1 vs q % 4 = 3
    obtain ⟨m, hm⟩ := hq_odd
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · -- q = 4k + 1: 2^{3(q-1)} = (2^4)^{3k} = 1 (mod 5), so sum = q ≠ 0 (mod 5)
      have h2p : (2 : ZMod 5) ^ (3 * (q - 1)) = 1 := by
        have : 3 * (q - 1) = 4 * (3 * k) := by omega
        rw [this, pow_mul, show (2 : ZMod 5) ^ 4 = 1 by decide, one_pow]
      have hterm : ∀ i ∈ Finset.range q,
          ((3 : ZMod 5) ^ (2 * (q - 1))) ^ (q - 1 - i) * ((2 : ZMod 5) ^ (3 * (q - 1))) ^ i = 1 := by
        intro i _; rw [h3_sq, h2p, one_pow, one_pow, one_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd; have := (hq_prime.dvd_iff_eq (by decide)).mp hd; omega
    · -- q = 4k + 3: 2^{3(q-1)} = -1 (mod 5), so alternating sum of odd length q equals 1 ≠ 0 (mod 5)
      have h2p : (2 : ZMod 5) ^ (3 * (q - 1)) = -1 := by
        have : 3 * (q - 1) = 4 * (3 * k + 1) + 2 := by omega
        rw [this, pow_add, pow_mul, show (2 : ZMod 5) ^ 4 = 1 by decide, one_pow, one_mul]
        decide
      have hterm : ∀ i ∈ Finset.range q,
          ((3 : ZMod 5) ^ (2 * (q - 1))) ^ (q - 1 - i) * ((2 : ZMod 5) ^ (3 * (q - 1))) ^ i = (-1 : ZMod 5) ^ i := by
        intro i _; rw [h3_sq, h2p, one_pow, one_mul]
      rw [Finset.sum_congr rfl hterm]
      have halt : ∀ n : ℕ, ∑ i ∈ Finset.range (2 * n + 1), (-1 : ZMod 5) ^ i = 1 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, ih]
          rw [show (-1 : ZMod 5) ^ (2 * n + 1) = -1 by rw [pow_succ, pow_mul]; norm_num,
              show (-1 : ZMod 5) ^ (2 * n + 1 + 1) = 1 by
                rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, pow_mul]; norm_num]
          ring
      rw [hm, halt m]
      decide
  -- Build Core(e) = sw5(e 0) ++ sw5(e 1) ++ sw5(e 2) ++ swQ(e 3) ++ sep ++ swQ(e 4)
  let sep : List ℕ := if q % 4 = 1 then [] else [1]
  let coreWord : (Fin 5 → Bool) → List ℕ := fun e =>
    binSw5 (e 0) ++ binSw5 (e 1) ++ binSw5 (e 2) ++ binSwQ q (e 3) ++ sep ++ binSwQ q (e 4)
  have hcore_len : ∀ e, (coreWord e).length = 9 + sep.length + 2 * (q * (2 * (q - 1))) := by
    intro e
    simp only [coreWord, List.length_append, (hsw5_props _).1, hswQ_len]
    ring
  have hcore_sum : ∀ e, (coreWord e).sum = 12 + sep.sum + 2 * (q * (3 * (q - 1))) := by
    intro e
    simp only [coreWord, List.sum_append, (hsw5_props _).2.1, hswQ_sum]
    ring
  have hcore_bin : ∀ e, ∀ v ∈ coreWord e, v = 1 ∨ v = 2 := by
    intro e v hv
    simp only [coreWord, List.mem_append] at hv
    rcases hv with ((((h | h) | h) | h) | h) | h
    · exact (hsw5_props _).2.2.1 v h
    · exact (hsw5_props _).2.2.1 v h
    · exact (hsw5_props _).2.2.1 v h
    · exact hswQ_bin _ v h
    · dsimp only [sep] at h; split_ifs at h <;> simp at h; left; exact h
    · exact hswQ_bin _ v h
  -- Build residue-adjuster blocks U₀, U₁ of length 2*L_M and sum 3*L_M
  let U₀ : List ℕ := [1, 2] ++ List.replicate (L_M - 1) 1 ++ List.replicate (L_M - 1) 2
  let U₁ : List ℕ := [2, 1] ++ List.replicate (L_M - 1) 1 ++ List.replicate (L_M - 1) 2
  have hU₀_len : U₀.length = 2 * L_M := by simp [U₀]; omega
  have hU₁_len : U₁.length = 2 * L_M := by simp [U₁]; omega
  have hU₀_sum : U₀.sum = 3 * L_M := by simp [U₀, List.sum_replicate, smul_eq_mul]; omega
  have hU₁_sum : U₁.sum = 3 * L_M := by simp [U₁, List.sum_replicate, smul_eq_mul]; omega
  have hU_bin : ∀ v ∈ U₀, v = 1 ∨ v = 2 := by
    intro v hv; simp only [U₀, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate] at hv
    rcases hv with ((rfl | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> simp
  have hU₁_bin : ∀ v ∈ U₁, v = 1 ∨ v = 2 := by
    intro v hv; simp only [U₁, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate] at hv
    rcases hv with ((rfl | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> simp
  have hΔU : cycQ 3 U₁ - cycQ 3 U₀ = 2 * 3 ^ (2 * L_M - 2) := by
    dsimp only [U₀, U₁]
    rw [List.append_assoc, List.append_assoc, cycQ_append 3 [2, 1], cycQ_append 3 [1, 2]]
    have hlen_tail : (List.replicate (L_M - 1) 1 ++ List.replicate (L_M - 1) 2).length = 2 * L_M - 2 := by
      simp; omega
    rw [hlen_tail, show cycQ 3 [2, 1] = 7 by decide, show cycQ 3 [1, 2] = 5 by decide,
      show ([2, 1] : List ℕ).sum = 3 by decide, show ([1, 2] : List ℕ).sum = 3 by decide]
    ring
  let adjWord : ℕ → List ℕ := fun t => (List.replicate t U₁).flatten ++ (List.replicate (M - t) U₀).flatten
  have hadj_len : ∀ t ≤ M, (adjWord t).length = 2 * M * L_M := by
    intro t ht
    simp only [adjWord, List.length_append, replicate_flatten_length, hU₁_len, hU₀_len]
    have : t * (2 * L_M) + (M - t) * (2 * L_M) = (t + (M - t)) * (2 * L_M) := by ring
    rw [this, Nat.add_sub_cancel' ht]; ring
  have hadj_sum : ∀ t ≤ M, (adjWord t).sum = 3 * M * L_M := by
    intro t ht
    simp only [adjWord, List.sum_append, replicate_flatten_sum, hU₁_sum, hU₀_sum]
    have : t * (3 * L_M) + (M - t) * (3 * L_M) = (t + (M - t)) * (3 * L_M) := by ring
    rw [this, Nat.add_sub_cancel' ht]; ring
  have hadj_bin : ∀ t, ∀ v ∈ adjWord t, v = 1 ∨ v = 2 := by
    intro t v hv
    simp only [adjWord, List.mem_append] at hv
    rcases hv with h | h
    · exact hU₁_bin v (mem_replicate_flatten h)
    · exact hU_bin v (mem_replicate_flatten h)
  have hadj_cycQ_mod : ∀ t ≤ M,
      (cycQ 3 (adjWord t) : ZMod M) = (t : ZMod M) * ((2 : ZMod M) * (3 : ZMod M) ^ (2 * L_M - 2)) := by
    intro t ht
    dsimp only [adjWord]
    rw [cycQ_append, cycQ_replicate_flatten, cycQ_replicate_flatten,
      replicate_flatten_length, replicate_flatten_sum, hU₀_len, hU₁_len, hU₀_sum, hU₁_sum]
    push_cast
    have h3_2LM : (3 : ZMod M) ^ (2 * L_M) = 1 := by
      rw [mul_comm 2, pow_mul, h3LM, one_pow]
    have h2_3LM : (2 : ZMod M) ^ (3 * L_M) = 1 := by
      rw [mul_comm 3, pow_mul, h2LM, one_pow]
    have hpow3 : (3 : ZMod M) ^ ((M - t) * (2 * L_M)) = 1 := by
      rw [mul_comm, pow_mul, h3_2LM, one_pow]
    have hpow2 : (2 : ZMod M) ^ (t * (3 * L_M)) = 1 := by
      rw [mul_comm, pow_mul, h2_3LM, one_pow]
    have hsum1 : ∑ i ∈ Finset.range t, ((3 : ZMod M) ^ (2 * L_M)) ^ (t - 1 - i) *
        ((2 : ZMod M) ^ (3 * L_M)) ^ i = (t : ZMod M) := by
      simp [h3_2LM, h2_3LM]
    have hsum0 : ∑ i ∈ Finset.range (M - t), ((3 : ZMod M) ^ (2 * L_M)) ^ (M - t - 1 - i) *
        ((2 : ZMod M) ^ (3 * L_M)) ^ i = ((M - t : ℕ) : ZMod M) := by
      simp [h3_2LM, h2_3LM]
    rw [hpow3, hpow2, hsum1, hsum0, one_mul, one_mul]
    have hMt : ((M - t : ℕ) : ZMod M) = -(t : ZMod M) := by
      have h1 : (((M - t : ℕ) + t : ℕ) : ZMod M) = (M : ZMod M) := by rw [Nat.sub_add_cancel ht]
      push_cast at h1
      rw [ZMod.natCast_self] at h1
      exact eq_neg_of_add_eq_zero_left h1
    rw [hMt]
    have hΔUZ : (cycQ 3 U₁ : ZMod M) - (cycQ 3 U₀ : ZMod M) = (2 : ZMod M) * (3 : ZMod M) ^ (2 * L_M - 2) := by
      have := congrArg (Int.cast (R := ZMod M)) hΔU
      push_cast at this; exact this
    calc (cycQ 3 U₁ : ZMod M) * (t : ZMod M) + (cycQ 3 U₀ : ZMod M) * -(t : ZMod M)
        = (t : ZMod M) * ((cycQ 3 U₁ : ZMod M) - (cycQ 3 U₀ : ZMod M)) := by ring
      _ = (t : ZMod M) * ((2 : ZMod M) * (3 : ZMod M) ^ (2 * L_M - 2)) := by rw [hΔUZ]
  -- Choose pad1, pad2 so K_seed ≡ 1 (mod L_M), S_seed ≡ s (mod L_M), and S_seed / K_seed > 8/5
  set K_m : ℕ := (coreWord (fun _ => false)).length + 2 * M * L_M
  set S_m : ℕ := (coreWord (fun _ => false)).sum + 3 * M * L_M
  have hKm_pos : 1 ≤ K_m := by dsimp only [K_m]; rw [hcore_len (fun _ => false)]; omega
  have hSm_le : S_m ≤ 2 * K_m := by
    dsimp only [K_m, S_m]
    rw [hcore_len (fun _ => false), hcore_sum (fun _ => false)]
    have hsep : sep.sum ≤ 2 * sep.length := by dsimp only [sep]; split_ifs <;> decide
    nlinarith
  have : NeZero L_M := ⟨by omega⟩
  let r₂ : ℕ := (((s : ZMod L_M) - (S_m : ZMod L_M)) - ((1 : ZMod L_M) - (K_m : ZMod L_M))).val
  let r₁ : ℕ := ((1 : ZMod L_M) - (K_m : ZMod L_M) - (r₂ : ZMod L_M)).val
  have hr₁_lt : r₁ < L_M := ZMod.val_lt _
  have hr₂_lt : r₂ < L_M := ZMod.val_lt _
  set pad1 : ℕ := r₁ + K_m * L_M
  set pad2 : ℕ := r₂ + 2 * K_m * L_M
  set K_seed : ℕ := pad1 + K_m + pad2
  set S_seed : ℕ := pad1 + S_m + 2 * pad2
  have hKseed_mod : (K_seed : ZMod L_M) = 1 := by
    dsimp only [K_seed, pad1, pad2]
    push_cast
    rw [ZMod.natCast_self, mul_zero, mul_zero, add_zero, add_zero]
    dsimp only [r₁]; rw [ZMod.natCast_zmod_val]; ring
  have hSseed_mod : (S_seed : ZMod L_M) = (s : ZMod L_M) := by
    dsimp only [S_seed, pad1, pad2]
    push_cast
    rw [ZMod.natCast_self, mul_zero, mul_zero, add_zero, add_zero]
    dsimp only [r₁]; rw [ZMod.natCast_zmod_val]
    have h1 : ((1 : ZMod L_M) - (K_m : ZMod L_M) - (r₂ : ZMod L_M)) + (S_m : ZMod L_M) + 2 * (r₂ : ZMod L_M) =
        (1 : ZMod L_M) - (K_m : ZMod L_M) + (S_m : ZMod L_M) + (r₂ : ZMod L_M) := by ring
    rw [h1]
    dsimp only [r₂]; rw [ZMod.natCast_zmod_val]; ring
  have hKseed_mod_nat : K_seed ≡ 1 [MOD L_M] := by
    rw [← ZMod.natCast_eq_natCast_iff]; simpa using hKseed_mod
  have hSseed_mod_nat : S_seed ≡ s [MOD L_M] := by
    rw [← ZMod.natCast_eq_natCast_iff]; simpa using hSseed_mod
  -- Choose t_val < M so that cycQ 3 (seedWord t_val allFalse) = 0 in ZMod M
  let seedWord : ℕ → (Fin 5 → Bool) → List ℕ := fun t e =>
    List.replicate pad1 1 ++ coreWord e ++ adjWord t ++ List.replicate pad2 2
  have hseed_len : ∀ t ≤ M, ∀ e, (seedWord t e).length = K_seed := by
    intro t ht e
    simp only [seedWord, List.length_append, List.length_replicate, hadj_len t ht, K_seed, K_m]
    rw [hcore_len e, hcore_len (fun _ => false)]
    ring
  have hseed_sum : ∀ t ≤ M, ∀ e, (seedWord t e).sum = S_seed := by
    intro t ht e
    simp only [seedWord, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one, hadj_sum t ht,
      S_seed, S_m]
    rw [hcore_sum e, hcore_sum (fun _ => false)]
    ring
  have hseed_bin : ∀ t, ∀ e, ∀ v ∈ seedWord t e, v = 1 ∨ v = 2 := by
    intro t e v hv
    simp only [seedWord, List.mem_append, List.mem_replicate] at hv
    rcases hv with ((⟨_, rfl⟩ | h) | h) | ⟨_, rfl⟩
    · left; rfl
    · exact hcore_bin e v h
    · exact hadj_bin t v h
    · right; rfl
  -- Linear dependence of seedWord on t mod M
  have hseed_Q_t : ∀ t ≤ M, ∀ e,
      (cycQ 3 (seedWord t e) : ZMod M) =
        (cycQ 3 (seedWord 0 e) : ZMod M) +
          (t : ZMod M) * ((2 : ZMod M) ^ (pad1 + (coreWord e).sum) *
            (3 : ZMod M) ^ pad2 * ((2 : ZMod M) * (3 : ZMod M) ^ (2 * L_M - 2))) := by
    intro t ht e
    have hexp : ∀ t' ≤ M,
        (cycQ 3 (seedWord t' e) : ZMod M) =
          (3 : ZMod M) ^ ((coreWord e).length + 2 * M * L_M + pad2) *
            (cycQ 3 (List.replicate pad1 1) : ZMod M) +
          (2 : ZMod M) ^ pad1 * (3 : ZMod M) ^ (2 * M * L_M + pad2) *
            (cycQ 3 (coreWord e) : ZMod M) +
          (2 : ZMod M) ^ (pad1 + (coreWord e).sum) * (3 : ZMod M) ^ pad2 *
            (cycQ 3 (adjWord t') : ZMod M) +
          (2 : ZMod M) ^ (pad1 + (coreWord e).sum + 3 * M * L_M) *
            (cycQ 3 (List.replicate pad2 2) : ZMod M) := by
      intro t' ht'
      dsimp only [seedWord]
      rw [cycQ_append, cycQ_append, cycQ_append]
      simp only [List.sum_append, List.length_replicate, List.sum_replicate,
        smul_eq_mul, mul_one, hadj_len t' ht', hadj_sum t' ht']
      push_cast
      rw [pow_add, pow_add, pow_add, pow_add, pow_add]
      ring
    rw [hexp t ht, hexp 0 (Nat.zero_le M), hadj_cycQ_mod t ht, hadj_cycQ_mod 0 (Nat.zero_le M)]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    ring
  -- Find unique t_val < M with (cycQ 3 (seedWord t_val allFalse) : ZMod M) = 0
  have hu2M : IsUnit (2 : ZMod M) := by
    rw [show (2 : ZMod M) = ((2 : ℕ) : ZMod M) by norm_num]
    exact (ZMod.isUnit_iff_coprime 2 M).mpr hcop2M
  have hu3M : IsUnit (3 : ZMod M) := by
    rw [show (3 : ZMod M) = ((3 : ℕ) : ZMod M) by norm_num]
    exact (ZMod.isUnit_iff_coprime 3 M).mpr hcop3M
  set coeff_t : ZMod M :=
    (2 : ZMod M) ^ (pad1 + (coreWord (fun _ => false)).sum) *
      (3 : ZMod M) ^ pad2 * ((2 : ZMod M) * (3 : ZMod M) ^ (2 * L_M - 2))
  have hcoeff_unit : IsUnit coeff_t :=
    ((hu2M.pow _).mul (hu3M.pow _)).mul (hu2M.mul (hu3M.pow _))
  have : NeZero M := ⟨by omega⟩
  let t_val : ℕ := (-(cycQ 3 (seedWord 0 (fun _ => false)) : ZMod M) * coeff_t⁻¹).val
  have ht_val_lt : t_val < M := ZMod.val_lt _
  have hseed_zero_allFalse : (cycQ 3 (seedWord t_val (fun _ => false)) : ZMod M) = 0 := by
    rw [hseed_Q_t t_val ht_val_lt.le (fun _ => false)]
    change (cycQ 3 (seedWord 0 (fun _ => false)) : ZMod M) + (t_val : ZMod M) * coeff_t = 0
    dsimp only [t_val]
    rw [ZMod.natCast_zmod_val, mul_assoc, ZMod.inv_mul_of_unit _ hcoeff_unit, mul_one]
    ring
  -- Prove seedWord t_val e hits 0 mod M ONLY at e = allFalse!
  have hseed_unique_zero : ∀ e : Fin 5 → Bool,
      (cycQ 3 (seedWord t_val e) : ZMod M) = 0 ↔ e = (fun _ => false) := by
    intro e
    constructor
    · intro h0
      -- Difference cycQ 3 (seedWord t_val e) - cycQ 3 (seedWord t_val allFalse) is a unit multiple of core difference!
      have hdiff_M : (cycQ 3 (coreWord e) : ZMod M) = (cycQ 3 (coreWord (fun _ => false)) : ZMod M) := by
        have hsub : (cycQ 3 (seedWord t_val e) : ZMod M) - (cycQ 3 (seedWord t_val (fun _ => false)) : ZMod M) =
            (2 : ZMod M) ^ pad1 * (3 : ZMod M) ^ (2 * M * L_M + pad2) *
              ((cycQ 3 (coreWord e) : ZMod M) - (cycQ 3 (coreWord (fun _ => false)) : ZMod M)) := by
          dsimp only [seedWord]
          repeat rw [cycQ_append]
          simp only [List.sum_append, List.length_replicate, List.sum_replicate,
            smul_eq_mul, mul_one, hadj_len t_val ht_val_lt.le, hadj_sum t_val ht_val_lt.le,
            hcore_len e, hcore_len (fun _ => false), hcore_sum e, hcore_sum (fun _ => false)]
          push_cast; rw [pow_add]; ring
        rw [h0, hseed_zero_allFalse, sub_self] at hsub
        have hu : IsUnit ((2 : ZMod M) ^ pad1 * (3 : ZMod M) ^ (2 * M * L_M + pad2)) :=
          (hu2M.pow _).mul (hu3M.pow _)
        exact sub_eq_zero.mp ((hu.mul_right_eq_zero).mp hsub.symm)
      -- Project hdiff_M to mod 5 and mod q
      have hdiff_5 : (cycQ 3 (coreWord e) : ZMod 5) = (cycQ 3 (coreWord (fun _ => false)) : ZMod 5) := by
        have h := congrArg (ZMod.castHom (dvd_mul_right 5 q) (ZMod 5)) hdiff_M
        simpa using h
      have hdiff_q : (cycQ 3 (coreWord e) : ZMod q) = (cycQ 3 (coreWord (fun _ => false)) : ZMod q) := by
        have h := congrArg (ZMod.castHom (dvd_mul_left q 5) (ZMod q)) hdiff_M
        simpa using h
      -- Compute core difference explicitly
      have hcore_diff : cycQ 3 (coreWord e) - cycQ 3 (coreWord (fun _ => false)) =
          (if e 0 then 3 ^ (6 + sep.length + 2 * (q * (2 * (q - 1)))) * 10 else 0) +
          (if e 1 then 3 ^ (3 + sep.length + 2 * (q * (2 * (q - 1)))) * 2 ^ 4 * 10 else 0) +
          (if e 2 then 3 ^ (sep.length + 2 * (q * (2 * (q - 1)))) * 2 ^ 8 * 10 else 0) +
          (if e 3 then 3 ^ (sep.length + q * (2 * (q - 1))) * 2 ^ 12 * ΔQ_swQ else 0) +
          (if e 4 then 2 ^ (12 + q * (3 * (q - 1)) + sep.sum) * ΔQ_swQ else 0) := by
        have hexp : ∀ e' : Fin 5 → Bool,
            cycQ 3 (coreWord e') =
              3 ^ (6 + sep.length + 2 * (q * (2 * (q - 1)))) * cycQ 3 (binSw5 (e' 0)) +
              3 ^ (3 + sep.length + 2 * (q * (2 * (q - 1)))) * 2 ^ 4 * cycQ 3 (binSw5 (e' 1)) +
              3 ^ (sep.length + 2 * (q * (2 * (q - 1)))) * 2 ^ 8 * cycQ 3 (binSw5 (e' 2)) +
              3 ^ (sep.length + q * (2 * (q - 1))) * 2 ^ 12 * cycQ 3 (binSwQ q (e' 3)) +
              3 ^ (q * (2 * (q - 1))) * 2 ^ (12 + q * (3 * (q - 1))) * cycQ 3 sep +
              2 ^ (12 + q * (3 * (q - 1)) + sep.sum) * cycQ 3 (binSwQ q (e' 4)) := by
          intro e'
          dsimp only [coreWord]
          repeat rw [cycQ_append]
          simp only [List.sum_append, (hsw5_props _).1, (hsw5_props _).2.1,
            hswQ_len, hswQ_sum]
          have h1 : 6 + sep.length + 2 * (q * (2 * (q - 1))) =
              3 + (3 + (q * (2 * (q - 1)) + (sep.length + q * (2 * (q - 1))))) := by ring
          have h2 : 3 + sep.length + 2 * (q * (2 * (q - 1))) =
              3 + (q * (2 * (q - 1)) + (sep.length + q * (2 * (q - 1)))) := by ring
          have h3 : sep.length + 2 * (q * (2 * (q - 1))) =
              q * (2 * (q - 1)) + (sep.length + q * (2 * (q - 1))) := by ring
          have h4 : sep.length + q * (2 * (q - 1)) = q * (2 * (q - 1)) + sep.length := by ring
          have h5 : 12 + q * (3 * (q - 1)) + sep.sum =
              4 + 4 + 4 + q * (3 * (q - 1)) + sep.sum := by ring
          have h6 : 12 + q * (3 * (q - 1)) = 4 + 4 + 4 + q * (3 * (q - 1)) := by ring
          rw [h1, h2, h3, h4, h5, h6]
          repeat rw [pow_add]
          ring
        rw [hexp e, hexp (fun _ => false)]
        simp only [(hsw5_props _).2.2.2]
        have hq3 : cycQ 3 (binSwQ q (e 3)) - cycQ 3 (binSwQ q false) =
            if e 3 then ΔQ_swQ else 0 := by cases e 3 <;> simp [ΔQ_swQ]
        have hq4 : cycQ 3 (binSwQ q (e 4)) - cycQ 3 (binSwQ q false) =
            if e 4 then ΔQ_swQ else 0 := by cases e 4 <;> simp [ΔQ_swQ]
        calc _ = 3 ^ (6 + sep.length + 2 * (q * (2 * (q - 1)))) * ((19 + if e 0 then 10 else 0) - 19) +
              3 ^ (3 + sep.length + 2 * (q * (2 * (q - 1)))) * 2 ^ 4 * ((19 + if e 1 then 10 else 0) - 19) +
              3 ^ (sep.length + 2 * (q * (2 * (q - 1)))) * 2 ^ 8 * ((19 + if e 2 then 10 else 0) - 19) +
              3 ^ (sep.length + q * (2 * (q - 1))) * 2 ^ 12 * (cycQ 3 (binSwQ q (e 3)) - cycQ 3 (binSwQ q false)) +
              2 ^ (12 + q * (3 * (q - 1)) + sep.sum) * (cycQ 3 (binSwQ q (e 4)) - cycQ 3 (binSwQ q false)) := by
                simp only [Bool.false_eq_true, ite_false, add_zero]; ring
          _ = _ := by
                rw [hq3, hq4]
                cases e 0 <;> cases e 1 <;> cases e 2 <;> cases e 3 <;> cases e 4 <;> simp
      -- Step 1 (mod 5): forces e 3 = false and e 4 = false!
      have he34 : e 3 = false ∧ e 4 = false := by
        have h0_5 : ((cycQ 3 (coreWord e) - cycQ 3 (coreWord (fun _ => false)) : ℤ) : ZMod 5) = 0 := by
          push_cast; exact sub_eq_zero.mpr hdiff_5
        rw [hcore_diff] at h0_5
        simp only [Int.cast_add, Int.cast_ite, Int.cast_zero, Int.cast_mul, Int.cast_pow,
          Int.cast_ofNat] at h0_5
        have h10_5 : (10 : ZMod 5) = 0 := by decide
        have ht0 : (if e 0 then (3 : ZMod 5) ^ (6 + sep.length + 2 * (q * (2 * (q - 1)))) * 10 else 0) = 0 := by
          split_ifs <;> simp [h10_5]
        have ht1 : (if e 1 then (3 : ZMod 5) ^ (3 + sep.length + 2 * (q * (2 * (q - 1)))) * 2 ^ 4 * 10 else 0) = 0 := by
          split_ifs <;> simp [h10_5]
        have ht2 : (if e 2 then (3 : ZMod 5) ^ (sep.length + 2 * (q * (2 * (q - 1)))) * 2 ^ 8 * 10 else 0) = 0 := by
          split_ifs <;> simp [h10_5]
        rw [ht0, ht1, ht2, zero_add, zero_add, zero_add] at h0_5
        -- Key: ratio of e 4 weight to e 3 weight mod 5 is +1!
        have hwt_eq : (2 : ZMod 5) ^ (12 + q * (3 * (q - 1)) + sep.sum) =
            (3 : ZMod 5) ^ (sep.length + q * (2 * (q - 1))) * (2 : ZMod 5) ^ 12 := by
          have h3p : (3 : ZMod 5) ^ (q * (2 * (q - 1))) = 1 := by
            obtain ⟨m, hm⟩ := hq_odd
            have hqm1 : q - 1 = 2 * m := by omega
            have : q * (2 * (q - 1)) = 4 * (q * m) := by rw [hqm1]; ring
            rw [this, pow_mul, show (3 : ZMod 5) ^ 4 = 1 by decide, one_pow]
          rw [pow_add (3 : ZMod 5), h3p, mul_one, pow_add (2 : ZMod 5), pow_add (2 : ZMod 5)]
          obtain ⟨m, hm⟩ := hq_odd
          rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
          · have hq4 : q % 4 = 1 := by omega
            have hsep0 : sep = [] := by simp [sep, hq4]
            have h2p : (2 : ZMod 5) ^ (q * (3 * (q - 1))) = 1 := by
              have hqm1 : q - 1 = 4 * k := by omega
              have : q * (3 * (q - 1)) = 4 * (q * (3 * k)) := by rw [hqm1]; ring
              rw [this, pow_mul, show (2 : ZMod 5) ^ 4 = 1 by decide, one_pow]
            simp [hsep0, h2p]
          · have hq4 : q % 4 ≠ 1 := by omega
            have hsep1 : sep = [1] := by simp [sep, hq4]
            have h2p : (2 : ZMod 5) ^ (q * (3 * (q - 1))) = -1 := by
              have hq_sub : 3 * (q - 1) = 4 * (3 * k + 1) + 2 := by omega
              rw [mul_comm q, pow_mul, hq_sub, pow_add, pow_mul,
                show (2 : ZMod 5) ^ 4 = 1 by decide, one_pow, one_mul,
                show (2 : ZMod 5) ^ 2 = (-1 : ZMod 5) by decide, hm, pow_succ, pow_mul]
              norm_num
            simp only [hsep1, List.length_singleton, List.sum_singleton, pow_one, h2p]
            have h12 : (2 : ZMod 5) ^ 12 = 1 := by decide
            rw [h12]; decide
        have hw3_ne : (3 : ZMod 5) ^ (sep.length + q * (2 * (q - 1))) * (2 : ZMod 5) ^ 12 * (ΔQ_swQ : ZMod 5) ≠ 0 :=
          hmul5_ne _ _ (hmul5_ne _ _ (hpow5_ne 3 _ (by decide)) (hpow5_ne 2 _ (by decide))) hΔQ_swQ_mod_5_ne
        rw [hwt_eq] at h0_5
        cases h3e : e 3 <;> cases h4e : e 4
        · exact ⟨rfl, rfl⟩
        · simp [h3e, h4e] at h0_5; exact absurd h0_5 hw3_ne
        · simp [h3e, h4e] at h0_5; exact absurd h0_5 hw3_ne
        · simp [h3e, h4e] at h0_5
          have h2w : (2 : ZMod 5) * ((3 : ZMod 5) ^ (sep.length + q * (2 * (q - 1))) *
              (2 : ZMod 5) ^ 12 * (ΔQ_swQ : ZMod 5)) = 0 := by
            linear_combination h0_5
          exact absurd h2w (hmul5_ne 2 _ (by decide) hw3_ne)
      -- Step 2 (mod q): with e 3 = e 4 = false, forces e 0 = e 1 = e 2 = false (since q > 197)!
      have he012 : e 0 = false ∧ e 1 = false ∧ e 2 = false := by
        have h0_q : ((cycQ 3 (coreWord e) - cycQ 3 (coreWord (fun _ => false)) : ℤ) : ZMod q) = 0 := by
          push_cast; exact sub_eq_zero.mpr hdiff_q
        rw [hcore_diff, he34.1, he34.2] at h0_q
        simp only [Bool.false_eq_true, ite_false, add_zero, Int.cast_add, Int.cast_ite,
          Int.cast_zero, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at h0_q
        -- Factor out 3^{sep.length + 2*(q*(2*(q-1)))} * 10 (a unit mod q!)
        set C : ZMod q := (3 : ZMod q) ^ (sep.length + 2 * (q * (2 * (q - 1)))) * 10
        have hC_ne : C ≠ 0 := by
          apply mul_ne_zero
          · apply pow_ne_zero
            rw [show (3 : ZMod q) = ((3 : ℕ) : ZMod q) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
            exact fun hd => by have := ((by norm_num : Nat.Prime 3).dvd_iff_eq hq_prime.ne_one).mp hd; omega
          · rw [show (10 : ZMod q) = ((10 : ℕ) : ZMod q) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
            exact fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
        have hfac : (if e 0 then (3 : ZMod q) ^ (6 + sep.length + 2 * (q * (2 * (q - 1)))) * 10 else 0) +
            (if e 1 then (3 : ZMod q) ^ (3 + sep.length + 2 * (q * (2 * (q - 1)))) * 2 ^ 4 * 10 else 0) +
            (if e 2 then (3 : ZMod q) ^ (sep.length + 2 * (q * (2 * (q - 1)))) * 2 ^ 8 * 10 else 0) =
            C * ((if e 0 then (729 : ZMod q) else 0) +
                 (if e 1 then (432 : ZMod q) else 0) +
                 (if e 2 then (256 : ZMod q) else 0)) := by
          have h6 : 6 + sep.length + 2 * (q * (2 * (q - 1))) = 6 + (sep.length + 2 * (q * (2 * (q - 1)))) := by ring
          have h3 : 3 + sep.length + 2 * (q * (2 * (q - 1))) = 3 + (sep.length + 2 * (q * (2 * (q - 1)))) := by ring
          dsimp only [C]
          cases e 0 <;> cases e 1 <;> cases e 2 <;>
            simp only [↓reduceIte, Bool.false_eq_true, add_zero, zero_add, mul_zero, h6, h3, pow_add] <;> ring
        rw [hfac] at h0_q
        have hsum_q : (if e 0 then (729 : ZMod q) else 0) +
            (if e 1 then (432 : ZMod q) else 0) +
            (if e 2 then (256 : ZMod q) else 0) = 0 :=
          (mul_eq_zero.mp h0_q).resolve_left hC_ne
        -- Every nonempty subset of {729, 432, 256} has all prime factors ≤ 197 < q!
        have hndvd_small : ∀ n : ℕ, 0 < n → (∀ p, Nat.Prime p → p ∣ n → p ≤ 197) → (n : ZMod q) ≠ 0 := by
          intro n hn hmax h0
          have hd : q ∣ n := (ZMod.natCast_eq_zero_iff n q).mp h0
          have := hmax q hq_prime hd
          omega
        cases h0e : e 0 <;> cases h1e : e 1 <;> cases h2e : e 2
        · exact ⟨rfl, rfl, rfl⟩
        · simp [h0e, h1e, h2e] at hsum_q
          -- 256 = 2^8
          exact absurd hsum_q (hndvd_small 256 (by decide) fun p hp hd => by
            have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 8 from hd)); omega)
        · simp [h0e, h1e, h2e] at hsum_q
          -- 432 = 16 * 27 = 2^4 * 3^3
          exact absurd hsum_q (hndvd_small 432 (by decide) fun p hp hd => by
            rw [show (432 : ℕ) = 2 ^ 4 * 3 ^ 3 by norm_num] at hd
            rcases hp.dvd_mul.mp hd with h2 | h3
            · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h2); omega
            · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h3); omega)
        · simp [h0e, h1e, h2e] at hsum_q
          -- 432 + 256 = 688 = 2^4 * 43
          have h1 : ((688 : ℕ) : ZMod q) = 0 := by
            rw [show ((688 : ℕ) : ZMod q) = (432 : ZMod q) + (256 : ZMod q) by norm_num]; exact hsum_q
          exact absurd h1 (hndvd_small 688 (by decide) fun p hp hd => by
            rw [show (688 : ℕ) = 2 ^ 4 * 43 by norm_num] at hd
            rcases hp.dvd_mul.mp hd with h2 | h43
            · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h2); omega
            · have := Nat.le_of_dvd (by decide) h43; omega)
        · simp [h0e, h1e, h2e] at hsum_q
          -- 729 = 3^6
          exact absurd hsum_q (hndvd_small 729 (by decide) fun p hp hd => by
            have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow (show p ∣ 3 ^ 6 from hd)); omega)
        · simp [h0e, h1e, h2e] at hsum_q
          -- 729 + 256 = 985 = 5 * 197
          have h1 : ((985 : ℕ) : ZMod q) = 0 := by
            rw [show ((985 : ℕ) : ZMod q) = (729 : ZMod q) + (256 : ZMod q) by norm_num]; exact hsum_q
          exact absurd h1 (hndvd_small 985 (by decide) fun p hp hd => by
            rw [show (985 : ℕ) = 5 * 197 by norm_num] at hd
            rcases hp.dvd_mul.mp hd with h5 | h197
            · have := Nat.le_of_dvd (by decide) h5; omega
            · have := Nat.le_of_dvd (by decide) h197; omega)
        · simp [h0e, h1e, h2e] at hsum_q
          -- 729 + 432 = 1161 = 3^3 * 43
          have h1 : ((1161 : ℕ) : ZMod q) = 0 := by
            rw [show ((1161 : ℕ) : ZMod q) = (729 : ZMod q) + (432 : ZMod q) by norm_num]; exact hsum_q
          exact absurd h1 (hndvd_small 1161 (by decide) fun p hp hd => by
            rw [show (1161 : ℕ) = 3 ^ 3 * 43 by norm_num] at hd
            rcases hp.dvd_mul.mp hd with h3 | h43
            · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h3); omega
            · have := Nat.le_of_dvd (by decide) h43; omega)
        · simp [h0e, h1e, h2e] at hsum_q
          -- 729 + 432 + 256 = 1417 = 13 * 109
          have h1 : ((1417 : ℕ) : ZMod q) = 0 := by
            rw [show ((1417 : ℕ) : ZMod q) = (729 : ZMod q) + (432 : ZMod q) + (256 : ZMod q) by norm_num]
            exact hsum_q
          exact absurd h1 (hndvd_small 1417 (by decide) fun p hp hd => by
            rw [show (1417 : ℕ) = 13 * 109 by norm_num] at hd
            rcases hp.dvd_mul.mp hd with h13 | h109
            · have := Nat.le_of_dvd (by decide) h13; omega
            · have := Nat.le_of_dvd (by decide) h109; omega)
      ext i; fin_cases i
      · exact he012.1
      · exact he012.2.1
      · exact he012.2.2
      · exact he34.1
      · exact he34.2
    · rintro rfl; exact hseed_zero_allFalse
  -- Prove seedWord t_val e is strictly Raney AND satisfies 3^{K_seed} < 2^{S_seed}
  have h5S_gt_8K : 8 * K_seed < 5 * S_seed := by
    dsimp only [K_seed, S_seed, pad1, pad2]
    have hLM_big : 100 ≤ L_M := by omega
    have hKm_big : 10 ≤ K_m := by
      dsimp only [K_m]; rw [hcore_len (fun _ => false)]; nlinarith
    have hSm_ge : K_m ≤ S_m := by
      dsimp only [K_m, S_m]; rw [hcore_len (fun _ => false), hcore_sum (fun _ => false)]
      have hsep : sep.length ≤ sep.sum := by dsimp only [sep]; split_ifs <;> decide
      nlinarith
    nlinarith
  have hcor0_seed : 3 ^ K_seed < 2 ^ S_seed := by
    have h5 : (3 ^ K_seed) ^ 5 < (2 ^ S_seed) ^ 5 := by
      rw [← pow_mul, ← pow_mul, mul_comm K_seed 5, pow_mul, show 3 ^ 5 = 243 by norm_num]
      calc 243 ^ K_seed < 256 ^ K_seed := Nat.pow_lt_pow_left (by norm_num) (by omega)
        _ = (2 ^ 8) ^ K_seed := by norm_num
        _ = 2 ^ (8 * K_seed) := by rw [← pow_mul]
        _ < 2 ^ (5 * S_seed) := Nat.pow_lt_pow_right (by norm_num) h5S_gt_8K
        _ = 2 ^ (S_seed * 5) := by rw [mul_comm]
    exact lt_of_pow_lt_pow_left₀ 5 (by positivity) h5
  have hseed_strict_raney : ∀ e, IsStrictRaney (seedWord t_val e) := by
    intro e j hj0 hjK
    rw [hseed_len t_val ht_val_lt.le e] at hjK ⊢
    rw [hseed_sum t_val ht_val_lt.le e]
    have hSseed_lt_2K : S_seed < 2 * K_seed := by
      dsimp only [K_seed, S_seed, pad1, pad2]; nlinarith
    have hKseed_lt_S : K_seed < S_seed := by omega
    by_cases hj1 : j ≤ pad1
    · have htake : ((seedWord t_val e).take j).sum = j := by
        dsimp only [seedWord]
        rw [List.append_assoc, List.append_assoc,
          List.take_append_of_le_length (by simp [hj1]),
          List.take_replicate, Nat.min_eq_left hj1, List.sum_replicate, smul_eq_mul, mul_one]
      rw [htake]; nlinarith
    · push Not at hj1
      by_cases hj2 : j ≤ pad1 + K_m
      · have hmid_len : (List.replicate pad1 1 ++ coreWord e ++ adjWord t_val).length = pad1 + K_m := by
          simp only [List.length_append, List.length_replicate, hadj_len t_val ht_val_lt.le,
            hcore_len e, K_m, hcore_len (fun _ => false)]
          ring
        have htake_le : ((seedWord t_val e).take j).sum ≤ pad1 + 2 * (j - pad1) := by
          dsimp only [seedWord]
          rw [List.take_append_of_le_length (by rw [hmid_len]; exact hj2),
            List.append_assoc, List.take_append, List.take_of_length_le (by simp; omega),
            List.length_replicate, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
          have hsub_le : (((coreWord e ++ adjWord t_val).take (j - pad1))).sum ≤ 2 * (j - pad1) := by
            have hle2 : ∀ v ∈ (coreWord e ++ adjWord t_val).take (j - pad1), v ≤ 2 := by
              intro v hv
              have hv' := List.mem_of_mem_take hv
              rcases List.mem_append.mp hv' with h | h
              · rcases hcore_bin e v h with rfl | rfl <;> omega
              · rcases hadj_bin t_val v h with rfl | rfl <;> omega
            calc ((coreWord e ++ adjWord t_val).take (j - pad1)).sum
                ≤ ((coreWord e ++ adjWord t_val).take (j - pad1)).length * 2 :=
                  List.sum_le_length_nsmul _ 2 hle2
              _ ≤ (j - pad1) * 2 := Nat.mul_le_mul_right 2 (List.length_take_le _ _)
              _ = 2 * (j - pad1) := by ring
          omega
        -- pad1 + 2*(j - pad1) ≤ pad1 + 2*K_m, and pad1 ≥ 700 * K_m, while 8 * K_seed < 5 * S_seed!
        have hLM_big : 700 ≤ L_M := by omega
        have hpad1_big : 700 * K_m ≤ pad1 := by
          dsimp only [pad1]
          have : 700 * K_m ≤ K_m * L_M := by
            rw [mul_comm K_m L_M]; exact Nat.mul_le_mul_right K_m hLM_big
          omega
        have hbound : K_seed * (pad1 + 2 * K_m) < pad1 * S_seed := by
          have h5_lt_8 : 5 * (pad1 + 2 * K_m) < 8 * pad1 := by omega
          have hmul5 : 5 * (K_seed * (pad1 + 2 * K_m)) < 5 * (pad1 * S_seed) := by
            calc 5 * (K_seed * (pad1 + 2 * K_m))
                = K_seed * (5 * (pad1 + 2 * K_m)) := by ring
              _ < K_seed * (8 * pad1) := Nat.mul_lt_mul_of_pos_left h5_lt_8 (by omega)
              _ = (8 * K_seed) * pad1 := by ring
              _ < (5 * S_seed) * pad1 := Nat.mul_lt_mul_of_pos_right h5S_gt_8K (by omega)
              _ = 5 * (pad1 * S_seed) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul5
        calc K_seed * ((seedWord t_val e).take j).sum
            ≤ K_seed * (pad1 + 2 * (j - pad1)) := Nat.mul_le_mul_left _ htake_le
          _ ≤ K_seed * (pad1 + 2 * K_m) := Nat.mul_le_mul_left _ (by omega)
          _ < pad1 * S_seed := hbound
          _ ≤ j * S_seed := Nat.mul_le_mul_right _ hj1.le
      · push Not at hj2
        -- In the 2^{pad2} tail: remaining suffix has sum 2 * (K_seed - j)
        have hdrop : ((seedWord t_val e).drop j).sum = 2 * (K_seed - j) := by
          have hmid_len : (List.replicate pad1 1 ++ coreWord e ++ adjWord t_val).length = pad1 + K_m := by
            simp only [List.length_append, List.length_replicate, hadj_len t_val ht_val_lt.le,
              hcore_len e, K_m, hcore_len (fun _ => false)]
            ring
          dsimp only [seedWord]
          rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hmid_len]; omega), List.nil_append,
            hmid_len, List.drop_replicate, List.sum_replicate, smul_eq_mul]
          have : pad2 - (j - (pad1 + K_m)) = K_seed - j := by omega
          rw [this]; ring
        have hsplit : ((seedWord t_val e).take j).sum + ((seedWord t_val e).drop j).sum = S_seed := by
          rw [← List.sum_append, List.take_append_drop, hseed_sum t_val ht_val_lt.le e]
        have htake_eq : ((seedWord t_val e).take j).sum = S_seed - 2 * (K_seed - j) := by omega
        have hle_S : 2 * (K_seed - j) ≤ S_seed := by omega
        have hpos_prod : (0 : ℤ) < ((K_seed : ℤ) - (j : ℤ)) * (2 * (K_seed : ℤ) - (S_seed : ℤ)) := by
          have hjZ : (j : ℤ) < (K_seed : ℤ) := by exact_mod_cast hjK
          have hSZ : (S_seed : ℤ) < 2 * (K_seed : ℤ) := by exact_mod_cast hSseed_lt_2K
          exact mul_pos (by linarith) (by linarith)
        have hZ : (K_seed : ℤ) * (((seedWord t_val e).take j).sum : ℤ) < (j : ℤ) * (S_seed : ℤ) := by
          have htZ : (((seedWord t_val e).take j).sum : ℤ) = (S_seed : ℤ) - 2 * ((K_seed : ℤ) - (j : ℤ)) := by
            rw [htake_eq, Nat.cast_sub hle_S, Nat.cast_mul, Nat.cast_sub hjK.le]; norm_num
          rw [htZ]
          linarith [hpos_prod]
        exact_mod_cast hZ
  -- Coprimality of gcd(K_seed, S_seed) with L_M (automatic since K_seed ≡ 1 mod L_M!)
  have hcop_seed_LM : Nat.Coprime (Nat.gcd K_seed S_seed) L_M := by
    have hcop_K : Nat.Coprime K_seed L_M := by
      have h1 : Nat.gcd K_seed L_M = Nat.gcd 1 L_M := hKseed_mod_nat.gcd_eq
      simpa [Nat.Coprime] using h1
    exact hcop_K.coprime_dvd_left (Nat.gcd_dvd_left _ _)
  -- Apply coprime_ceiling_corridor_prepend_lift!
  obtain ⟨A₀, B₀, hLA, hLB, -, hcop_KS, hcor_low, hcor_upp, hslope, hlt2⟩ :=
    coprime_ceiling_corridor_prepend_lift hLM_pos (by omega : 1 ≤ K_seed) hcor0_seed hcop_seed_LM 1
  let P : List ℕ := List.replicate A₀ 1 ++ List.replicate B₀ 2
  set K : ℕ := A₀ + B₀ + K_seed
  set S : ℕ := A₀ + 2 * B₀ + S_seed
  let liftWord : (Fin 5 → Bool) → List ℕ := fun e => P ++ seedWord t_val e
  let A_ens : Multiset (List ℕ) := evenMask5.val.map liftWord
  let B_ens : Multiset (List ℕ) := oddMask5.val.map liftWord
  have hPlen : P.length = A₀ + B₀ := by simp [P]
  have hPsum : P.sum = A₀ + 2 * B₀ := by simp [P, List.sum_replicate, smul_eq_mul]; ring
  have hceilS : ceilS K = S := ceilS_unique (by omega) hcor_low hcor_upp
  have hQeq : ∀ e : Fin 5 → Bool,
      (cycQ 3 (liftWord e) : ZMod M) = (cycQ 3 (seedWord t_val e) : ZMod M) := by
    intro e
    simpa [liftWord, P, List.append_assoc] using (cycQ_ones_twos_mod_eq h2LM h3LM hLA hLB (seedWord t_val e)).2.1
  -- M | 2^S - 3^K because K ≡ 1 (mod L_M) and S ≡ s (mod L_M) and M | 2^s - 3!
  have hM_dvd_D : M ∣ (2 ^ S - 3 ^ K) := by
    have hK_mod : K ≡ 1 [MOD L_M] := by
      obtain ⟨a, ha⟩ := hLA; obtain ⟨b, hb⟩ := hLB
      have h1 : A₀ + B₀ + K_seed ≡ 0 + K_seed [MOD L_M] :=
        Nat.ModEq.add_right K_seed (by rw [ha, hb, ← mul_add]; exact Nat.mul_mod_right L_M _)
      rw [zero_add] at h1; exact h1.trans hKseed_mod_nat
    have hS_mod : S ≡ s [MOD L_M] := by
      obtain ⟨a, ha⟩ := hLA; obtain ⟨b, hb⟩ := hLB
      have h1 : A₀ + 2 * B₀ + S_seed ≡ 0 + S_seed [MOD L_M] :=
        Nat.ModEq.add_right S_seed (by
          rw [ha, hb, show L_M * a + 2 * (L_M * b) = L_M * (a + 2 * b) by ring]
          exact Nat.mul_mod_right L_M _)
      rw [zero_add] at h1; exact h1.trans hSseed_mod_nat
    have hpow_mod : ∀ (a : ZMod M) (m n : ℕ), a ^ L_M = 1 → m ≡ n [MOD L_M] → a ^ m = a ^ n := by
      intro a m n haL hmn
      have hm : m = L_M * (m / L_M) + m % L_M := (Nat.div_add_mod m L_M).symm
      have hn : n = L_M * (n / L_M) + n % L_M := (Nat.div_add_mod n L_M).symm
      rw [hm, hn, pow_add, pow_add, pow_mul a L_M (m / L_M), pow_mul a L_M (n / L_M),
        haL, one_pow, one_pow, one_mul, one_mul, hmn]
    have h2S : (2 : ZMod M) ^ S = (2 : ZMod M) ^ s := hpow_mod 2 S s h2LM hS_mod
    have h3K : (3 : ZMod M) ^ K = (3 : ZMod M) ^ 1 := hpow_mod 3 K 1 h3LM hK_mod
    have hM_2s3 : M ∣ (2 ^ s - 3) := hcop5q.mul_dvd_of_dvd_of_dvd h5_dvd hq_dvd
    have h2s3_0 : ((2 ^ s - 3 : ℕ) : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hM_2s3
    have h2s_eq_3 : (2 : ZMod M) ^ s = 3 := by
      have hZ : (((2 ^ s - 3 : ℕ) : ℤ) : ZMod M) = 0 := by simpa using h2s3_0
      have hle : 3 ≤ 2 ^ s := by
        calc 3 ≤ 2 ^ 3 := by norm_num
          _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs3
      rw [Nat.cast_sub hle] at hZ; push_cast at hZ; exact sub_eq_zero.mp hZ
    have hD0 : ((2 ^ S - 3 ^ K : ℕ) : ZMod M) = 0 := by
      have hZ : (((2 ^ S - 3 ^ K : ℕ) : ℤ) : ZMod M) = 0 := by
        rw [Nat.cast_sub hcor_low.le]; push_cast; rw [h2S, h3K, pow_one, h2s_eq_3, sub_self]
      simpa using hZ
    exact (ZMod.natCast_eq_zero_iff _ _).mp hD0
  -- All-rotation matching mod 5 and mod q via intact switches!
  have hrot_match : ∀ j : Fin K,
      A_ens.map (fun w => rotProjLen 3 5 K w j) = B_ens.map (fun w => rotProjLen 3 5 K w j) ∧
      A_ens.map (fun w => rotProjLen 3 q K w j) = B_ens.map (fun w => rotProjLen 3 q K w j) := by
    intro j
    unfold A_ens B_ens rotProjLen
    rw [Multiset.map_map, Multiset.map_map, Multiset.map_map, Multiset.map_map]
    have hQ5 : ∀ b : Bool, (cycQ 3 (binSw5 (!b)) : ZMod 5) = (cycQ 3 (binSw5 b) : ZMod 5) := by
      intro b; cases b <;> decide
    have hQq : ∀ b : Bool, (cycQ 3 (binSwQ q (!b)) : ZMod q) = (cycQ 3 (binSwQ q b) : ZMod q) := by
      intro b; cases b
      · exact sub_eq_zero.mp (by simpa [ΔQ_swQ] using hΔQ_swQ_mod_q)
      · exact (sub_eq_zero.mp (by simpa [ΔQ_swQ] using hΔQ_swQ_mod_q)).symm
    set off0 := P.length + pad1
    constructor
    · -- Mod 5: pick intact binSw5 (bit 1 if off0 < j.1 < off0 + 3, else bit 0)
      by_cases hcut : off0 < j.1 ∧ j.1 < off0 + 3
      · refine multiset_map_even_eq_odd_of_flip 1 _ fun e => ?_
        let u := P ++ List.replicate pad1 1 ++ binSw5 (e 0)
        let v := binSw5 (e 2) ++ binSwQ q (e 3) ++ sep ++ binSwQ q (e 4) ++ adjWord t_val ++ List.replicate pad2 2
        have hdecomp : ∀ e' : Fin 5 → Bool,
            liftWord e' =
              (P ++ List.replicate pad1 1 ++ binSw5 (e' 0)) ++ binSw5 (e' 1) ++
                (binSw5 (e' 2) ++ binSwQ q (e' 3) ++ sep ++ binSwQ q (e' 4) ++ adjWord t_val ++ List.replicate pad2 2) := by
          intro e'; simp [liftWord, seedWord, coreWord, List.append_assoc]
        have hflip : flipBit5 1 e 0 = e 0 ∧ flipBit5 1 e 1 = !(e 1) ∧ flipBit5 1 e 2 = e 2 ∧
            flipBit5 1 e 3 = e 3 ∧ flipBit5 1 e 4 = e 4 := by simp [flipBit5]
        change (cycQ 3 ((liftWord (flipBit5 1 e)).rotate j.1) : ZMod 5) =
          (cycQ 3 ((liftWord e).rotate j.1) : ZMod 5)
        rw [hdecomp (flipBit5 1 e), hdecomp e, hflip.1, hflip.2.1, hflip.2.2.1, hflip.2.2.2.1, hflip.2.2.2.2]
        have hulen : u.length = off0 + 3 := by simp [u, off0, (hsw5_props _).1]; omega
        have htot : (u ++ binSw5 (!(e 1)) ++ v).length = K := by
          have := congrArg List.length (hdecomp (flipBit5 1 e))
          rw [show (liftWord (flipBit5 1 e)).length = K by
            simp [liftWord, hPlen, hseed_len t_val ht_val_lt.le, K]] at this
          simpa [u, v, hflip.1, hflip.2.1, hflip.2.2.1, hflip.2.2.2.1, hflip.2.2.2.2] using this.symm
        exact intact_switch_rotProj_eq 3 5 u (binSw5 (!(e 1))) (binSw5 (e 1)) v
          (by rw [(hsw5_props _).1, (hsw5_props _).1])
          (by rw [(hsw5_props _).2.1, (hsw5_props _).2.1])
          (hQ5 (e 1)) (by omega) (Or.inl (by omega))
      · refine multiset_map_even_eq_odd_of_flip 0 _ fun e => ?_
        let u := P ++ List.replicate pad1 1
        let v := binSw5 (e 1) ++ binSw5 (e 2) ++ binSwQ q (e 3) ++ sep ++ binSwQ q (e 4) ++ adjWord t_val ++ List.replicate pad2 2
        have hdecomp : ∀ e' : Fin 5 → Bool,
            liftWord e' =
              (P ++ List.replicate pad1 1) ++ binSw5 (e' 0) ++
                (binSw5 (e' 1) ++ binSw5 (e' 2) ++ binSwQ q (e' 3) ++ sep ++ binSwQ q (e' 4) ++ adjWord t_val ++ List.replicate pad2 2) := by
          intro e'; simp [liftWord, seedWord, coreWord, List.append_assoc]
        have hflip : flipBit5 0 e 0 = !(e 0) ∧ flipBit5 0 e 1 = e 1 ∧ flipBit5 0 e 2 = e 2 ∧
            flipBit5 0 e 3 = e 3 ∧ flipBit5 0 e 4 = e 4 := by simp [flipBit5]
        change (cycQ 3 ((liftWord (flipBit5 0 e)).rotate j.1) : ZMod 5) =
          (cycQ 3 ((liftWord e).rotate j.1) : ZMod 5)
        rw [hdecomp (flipBit5 0 e), hdecomp e, hflip.1, hflip.2.1, hflip.2.2.1, hflip.2.2.2.1, hflip.2.2.2.2]
        have hulen : u.length = off0 := by simp [u, off0]
        have htot : (u ++ binSw5 (!(e 0)) ++ v).length = K := by
          have := congrArg List.length (hdecomp (flipBit5 0 e))
          rw [show (liftWord (flipBit5 0 e)).length = K by
            simp [liftWord, hPlen, hseed_len t_val ht_val_lt.le, K]] at this
          simpa [u, v, hflip.1, hflip.2.1, hflip.2.2.1, hflip.2.2.2.1, hflip.2.2.2.2] using this.symm
        exact intact_switch_rotProj_eq 3 5 u (binSw5 (!(e 0))) (binSw5 (e 0)) v
          (by rw [(hsw5_props _).1, (hsw5_props _).1])
          (by rw [(hsw5_props _).2.1, (hsw5_props _).2.1])
          (hQ5 (e 0)) (by omega) (by rw [hulen, (hsw5_props _).1]; omega)
    · -- Mod q: pick intact binSwQ (bit 4 if off0 + 9 < j.1 < off0 + 9 + q*(2*(q-1)), else bit 3)
      set swQlen := q * (2 * (q - 1))
      by_cases hcut : off0 + 9 < j.1 ∧ j.1 < off0 + 9 + swQlen
      · refine multiset_map_even_eq_odd_of_flip 4 _ fun e => ?_
        let u := P ++ List.replicate pad1 1 ++ binSw5 (e 0) ++ binSw5 (e 1) ++ binSw5 (e 2) ++ binSwQ q (e 3) ++ sep
        let v := adjWord t_val ++ List.replicate pad2 2
        have hdecomp : ∀ e' : Fin 5 → Bool,
            liftWord e' =
              (P ++ List.replicate pad1 1 ++ binSw5 (e' 0) ++ binSw5 (e' 1) ++ binSw5 (e' 2) ++
                binSwQ q (e' 3) ++ sep) ++ binSwQ q (e' 4) ++ (adjWord t_val ++ List.replicate pad2 2) := by
          intro e'; simp [liftWord, seedWord, coreWord, List.append_assoc]
        have hflip : flipBit5 4 e 0 = e 0 ∧ flipBit5 4 e 1 = e 1 ∧ flipBit5 4 e 2 = e 2 ∧
            flipBit5 4 e 3 = e 3 ∧ flipBit5 4 e 4 = !(e 4) := by simp [flipBit5]
        change (cycQ 3 ((liftWord (flipBit5 4 e)).rotate j.1) : ZMod q) =
          (cycQ 3 ((liftWord e).rotate j.1) : ZMod q)
        rw [hdecomp (flipBit5 4 e), hdecomp e, hflip.1, hflip.2.1, hflip.2.2.1, hflip.2.2.2.1, hflip.2.2.2.2]
        have hulen : u.length = off0 + 9 + swQlen + sep.length := by
          simp [u, off0, swQlen, (hsw5_props _).1, hswQ_len]; omega
        have htot : (u ++ binSwQ q (!(e 4)) ++ v).length = K := by
          have := congrArg List.length (hdecomp (flipBit5 4 e))
          rw [show (liftWord (flipBit5 4 e)).length = K by
            simp [liftWord, hPlen, hseed_len t_val ht_val_lt.le, K]] at this
          simpa [u, v, hflip.1, hflip.2.1, hflip.2.2.1, hflip.2.2.2.1, hflip.2.2.2.2] using this.symm
        exact intact_switch_rotProj_eq 3 q u (binSwQ q (!(e 4))) (binSwQ q (e 4)) v
          (by rw [hswQ_len, hswQ_len]) (by rw [hswQ_sum, hswQ_sum])
          (hQq (e 4)) (by omega) (Or.inl (by omega))
      · refine multiset_map_even_eq_odd_of_flip 3 _ fun e => ?_
        let u := P ++ List.replicate pad1 1 ++ binSw5 (e 0) ++ binSw5 (e 1) ++ binSw5 (e 2)
        let v := sep ++ binSwQ q (e 4) ++ adjWord t_val ++ List.replicate pad2 2
        have hdecomp : ∀ e' : Fin 5 → Bool,
            liftWord e' =
              (P ++ List.replicate pad1 1 ++ binSw5 (e' 0) ++ binSw5 (e' 1) ++ binSw5 (e' 2)) ++
                binSwQ q (e' 3) ++ (sep ++ binSwQ q (e' 4) ++ adjWord t_val ++ List.replicate pad2 2) := by
          intro e'; simp [liftWord, seedWord, coreWord, List.append_assoc]
        have hflip : flipBit5 3 e 0 = e 0 ∧ flipBit5 3 e 1 = e 1 ∧ flipBit5 3 e 2 = e 2 ∧
            flipBit5 3 e 3 = !(e 3) ∧ flipBit5 3 e 4 = e 4 := by simp [flipBit5]
        change (cycQ 3 ((liftWord (flipBit5 3 e)).rotate j.1) : ZMod q) =
          (cycQ 3 ((liftWord e).rotate j.1) : ZMod q)
        rw [hdecomp (flipBit5 3 e), hdecomp e, hflip.1, hflip.2.1, hflip.2.2.1, hflip.2.2.2.1, hflip.2.2.2.2]
        have hulen : u.length = off0 + 9 := by simp [u, off0, (hsw5_props _).1]; omega
        have htot : (u ++ binSwQ q (!(e 3)) ++ v).length = K := by
          have := congrArg List.length (hdecomp (flipBit5 3 e))
          rw [show (liftWord (flipBit5 3 e)).length = K by
            simp [liftWord, hPlen, hseed_len t_val ht_val_lt.le, K]] at this
          simpa [u, v, hflip.1, hflip.2.1, hflip.2.2.1, hflip.2.2.2.1, hflip.2.2.2.2] using this.symm
        exact intact_switch_rotProj_eq 3 q u (binSwQ q (!(e 3))) (binSwQ q (e 3)) v
          (by rw [hswQ_len, hswQ_len]) (by rw [hswQ_sum, hswQ_sum])
          (hQq (e 3)) (by omega) (by rw [hulen, hswQ_len]; omega)
  refine ⟨s, q, K, S, A_ens, B_ens, hq_prime, hq_gtQ0, h5_dvd, h25_ndvd, hq_dvd,
    hcop_KS, hcor_low, hcor_upp, hM_dvd_D,
    by simp [A_ens, evenMask5_card], by simp [B_ens, oddMask5_card],
    hord5, hordq, ?_, ?_, hrot_match⟩
  · intro w hw
    have hex : ∃ e : Fin 5 → Bool, w = liftWord e := by
      rw [Multiset.mem_add] at hw
      rcases hw with hw | hw
      · obtain ⟨e, _, rfl⟩ := Multiset.mem_map.mp hw; exact ⟨e, rfl⟩
      · obtain ⟨e, _, rfl⟩ := Multiset.mem_map.mp hw; exact ⟨e, rfl⟩
    obtain ⟨e, rfl⟩ := hex
    have hlenw : (liftWord e).length = K := by
      simp [liftWord, hPlen, hseed_len t_val ht_val_lt.le e, K]
    have hsumw : (liftWord e).sum = S := by
      simp [liftWord, hPsum, hseed_sum t_val ht_val_lt.le e, S]
    have hbinw : ∀ v ∈ liftWord e, v = 1 ∨ v = 2 := by
      intro v hv
      simp only [liftWord, P, List.mem_append, List.mem_replicate] at hv
      rcases hv with (⟨_, rfl⟩ | ⟨_, rfl⟩) | hv
      · left; rfl
      · right; rfl
      · exact hseed_bin t_val e v hv
    have hraney : IsStrictRaney (liftWord e) := by
      have h1 := isStrictRaney_prepend_ones_twos (hseed_strict_raney e)
        (by rw [hseed_len t_val ht_val_lt.le e]; omega)
        (by rw [hseed_len t_val ht_val_lt.le e, hseed_sum t_val ht_val_lt.le e]; omega)
        (by rw [hseed_len t_val ht_val_lt.le e, hseed_sum t_val ht_val_lt.le e]; exact hslope)
        (by rw [hseed_len t_val ht_val_lt.le e, hseed_sum t_val ht_val_lt.le e]; exact hlt2)
      simpa [liftWord, P, List.append_assoc] using h1
    have hprim : IsPrimitiveWord (liftWord e) :=
      isPrimitiveWord_of_coprime_length_sum (by rw [hlenw, hsumw]; exact hcop_KS)
    exact ⟨hlenw, hsumw,
      ⟨hlenw, fun v hv => by rcases hbinw v hv with rfl | rfl <;> omega, hsumw.trans hceilS.symm⟩,
      hraney, hprim, hbinw⟩
  · constructor
    · rw [Multiset.mem_map]
      refine ⟨liftWord (fun _ => false), ?_, ?_⟩
      · unfold A_ens; rw [Multiset.mem_map]
        exact ⟨fun _ => false, by simp [evenMask5, parity5], rfl⟩
      · rw [hQeq (fun _ => false), hseed_zero_allFalse]
    · rw [Multiset.mem_map]
      rintro ⟨w, hwB, hw0⟩
      unfold B_ens at hwB; rw [Multiset.mem_map] at hwB
      obtain ⟨e, heB, rfl⟩ := hwB
      rw [hQeq] at hw0
      have he0 := (hseed_unique_zero e).mp hw0
      rw [he0] at heB
      have : parity5 (fun _ => false) = true := (Finset.mem_filter.mp (Finset.mem_val.mp heB)).2
      exact absurd this (by decide)

end Pillar1Test29

/-! ## Pillar 2 — Test 30: Exact Joint Rotation-Vector Rigidity Phase Transition -/

section Pillar2Test30

private lemma multiset_eq_of_map_eq_of_injOn {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s t : Multiset α} {f : α → β}
    (hinj : ∀ x ∈ s + t, ∀ y ∈ s + t, f x = f y → x = y)
    (hmap : s.map f = t.map f) : s = t := by
  refine Multiset.ext.mpr fun a => ?_
  by_cases ha : a ∈ s + t
  · have hcount_s : (s.map f).count (f a) = s.count a := by
      rw [Multiset.count_map, Multiset.count_eq_card_filter_eq]
      congr 1
      refine Multiset.filter_congr fun x hx => ?_
      constructor
      · intro hfx; exact hinj a ha x (Multiset.mem_add.mpr (Or.inl hx)) hfx
      · intro hxa; rw [hxa]
    have hcount_t : (t.map f).count (f a) = t.count a := by
      rw [Multiset.count_map, Multiset.count_eq_card_filter_eq]
      congr 1
      refine Multiset.filter_congr fun x hx => ?_
      constructor
      · intro hfx; exact hinj a ha x (Multiset.mem_add.mpr (Or.inr hx)) hfx
      · intro hxa; rw [hxa]
    rw [← hcount_s, hmap, hcount_t]
  · rw [Multiset.mem_add, not_or] at ha
    rw [Multiset.count_eq_zero.mpr ha.1, Multiset.count_eq_zero.mpr ha.2]

private lemma prod_primes_dvd_iff {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ P, p) ∣ n ↔ ∀ p ∈ P, p ∣ n := by
  classical
  induction P using Finset.induction with
  | empty => simp
  | @insert p s hps ih =>
    have hp : Nat.Prime p := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp := hs q hq
      have hne : p ≠ q := fun heq => hps (heq ▸ hq)
      exact (Nat.coprime_primes hp hqp).mpr hne
    rw [Finset.prod_insert hps]
    constructor
    · intro hd q hq
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · exact dvd_trans (dvd_mul_right _ _) hd
      · exact (ih hs).mp (dvd_trans (dvd_mul_left _ _) hd) q hqs
    · intro hall
      exact hcop.mul_dvd_of_dvd_of_dvd (hall p (Finset.mem_insert_self p s))
        ((ih hs).mpr fun q hq => hall q (Finset.mem_insert_of_mem hq))

/-! ### Part 2A — Positive Global Theorem: High-Order Joint Rotation-Vector Rigidity -/

/-- **Part 2A — High-Order Joint Rotation-Vector Rigidity Theorem:**
For ANY odd multiplier `q ≥ 3`, length `K ≥ 1`, squarefree modulus `M = ∏_{p ∈ P} p` (`P` nonempty
set of primes), and multisets `A, B` of positive length-`K` words with `M ∣ |cycD q w|` and every
letter strictly below `orderOf (2 : ZMod p)` for every `p ∈ P`:
if `A` and `B` have identical **joint rotation-vector multisets** `Multiset.map (rotProjLen q p K) A = Multiset.map (rotProjLen q p K) B` at EVERY prime `p ∈ P`, then:
1. `A` and `B` have the EXACT SAME multiset of words not divisible by `M`, AND
2. `A` and `B` have the EXACT SAME count of words divisible by `M`! -/
theorem high_order_joint_rotation_rigidity {q : ℤ} (hq_odd : Odd q) (hq_pos : 0 < q)
    {K : ℕ} (hK : 1 ≤ K) {P : Finset ℕ} (hP_ne : P.Nonempty) (hP_prime : ∀ p ∈ P, Nat.Prime p)
    {A B : Multiset (List ℕ)}
    (hlen : ∀ w ∈ A + B, w.length = K)
    (hpos : ∀ w ∈ A + B, ∀ v ∈ w, 1 ≤ v)
    (hD : ∀ w ∈ A + B, (∏ p ∈ P, p) ∣ (cycD q w).natAbs)
    (hord : ∀ p ∈ P, ∀ w ∈ A + B, ∀ v ∈ w, v < orderOf (2 : ZMod p))
    (hjoint : ∀ p ∈ P, A.map (rotProjLen q p K) = B.map (rotProjLen q p K)) :
    let M : ℕ := ∏ p ∈ P, p
    A.filter (fun w => ¬ M ∣ (cycQ q w).natAbs) = B.filter (fun w => ¬ M ∣ (cycQ q w).natAbs) ∧
    (A.filter (fun w => M ∣ (cycQ q w).natAbs)).card =
      (B.filter (fun w => M ∣ (cycQ q w).natAbs)).card := by
  classical
  dsimp only
  set M : ℕ := ∏ p ∈ P, p
  -- Step 1: For every prime p ∈ P, the non-0-mod-p submultisets of A and B are IDENTICAL!
  have hAp_eq_Bp : ∀ p ∈ P,
      A.filter (fun w => ¬ p ∣ (cycQ q w).natAbs) = B.filter (fun w => ¬ p ∣ (cycQ q w).natAbs) := by
    intro p hpP
    have hp : Nat.Prime p := hP_prime p hpP
    have hzero_iff : ∀ w ∈ A + B, (¬ p ∣ (cycQ q w).natAbs) ↔ rotProjLen q p K w ≠ 0 := by
      intro w hw
      have hw_len : w.length = K := hlen w hw
      have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hpDw : p ∣ (cycD q w).natAbs := dvd_trans (Finset.dvd_prod_of_mem _ hpP) (hD w hw)
      have hiff := (rotProj_zero_iff hq_odd hq_pos hw_ne (hpos w hw) hpDw).out 1 2
      constructor
      · intro hnd h0
        apply hnd
        rw [hiff]
        intro j
        have h0j := congrFun h0 (j.cast hw_len)
        simpa [rotProjLen, rotProj] using h0j
      · intro hne hd
        apply hne
        ext j
        have hall := hiff.mp hd
        have hj := hall (j.cast hw_len.symm)
        simpa [rotProjLen, rotProj] using hj
    have hfilt_map : ∀ S : Multiset (List ℕ), (∀ w ∈ S, w ∈ A + B) →
        (S.filter (fun w => ¬ p ∣ (cycQ q w).natAbs)).map (rotProjLen q p K) =
          (S.map (rotProjLen q p K)).filter (fun v => v ≠ 0) := by
      intro S hS
      rw [Multiset.filter_map]
      congr 1
      exact Multiset.filter_congr fun w hw => hzero_iff w (hS w hw)
    have hmap_p :
        (A.filter (fun w => ¬ p ∣ (cycQ q w).natAbs)).map (rotProjLen q p K) =
        (B.filter (fun w => ¬ p ∣ (cycQ q w).natAbs)).map (rotProjLen q p K) := by
      rw [hfilt_map A (fun w hw => Multiset.mem_add.mpr (Or.inl hw)),
        hfilt_map B (fun w hw => Multiset.mem_add.mpr (Or.inr hw)), hjoint p hpP]
    refine multiset_eq_of_map_eq_of_injOn ?_ hmap_p
    intro x hx y hy hxy
    have hx_mem : x ∈ A + B ∧ ¬ p ∣ (cycQ q x).natAbs := by
      rw [Multiset.mem_add] at hx
      rcases hx with hx | hx
      · exact ⟨Multiset.mem_add.mpr (Or.inl (Multiset.mem_filter.mp hx).1), (Multiset.mem_filter.mp hx).2⟩
      · exact ⟨Multiset.mem_add.mpr (Or.inr (Multiset.mem_filter.mp hx).1), (Multiset.mem_filter.mp hx).2⟩
    have hy_mem : y ∈ A + B ∧ ¬ p ∣ (cycQ q y).natAbs := by
      rw [Multiset.mem_add] at hy
      rcases hy with hy | hy
      · exact ⟨Multiset.mem_add.mpr (Or.inl (Multiset.mem_filter.mp hy).1), (Multiset.mem_filter.mp hy).2⟩
      · exact ⟨Multiset.mem_add.mpr (Or.inr (Multiset.mem_filter.mp hy).1), (Multiset.mem_filter.mp hy).2⟩
    have hlen_x : x.length = K := hlen x hx_mem.1
    have hlen_y : y.length = K := hlen y hy_mem.1
    have hx_ne : x ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hpDx : p ∣ (cycD q x).natAbs := dvd_trans (Finset.dvd_prod_of_mem _ hpP) (hD x hx_mem.1)
    have hpDy : p ∣ (cycD q y).natAbs := dvd_trans (Finset.dvd_prod_of_mem _ hpP) (hD y hy_mem.1)
    refine rotProj_prime_word_recovery hq_odd hq_pos hx_ne (hlen_x.trans hlen_y.symm)
      (hpos x hx_mem.1) (hpos y hy_mem.1) hp hpDx hpDy hx_mem.2 ?_
      (hord p hpP x hx_mem.1) (hord p hpP y hy_mem.1)
    intro j
    have hval := congrFun hxy (j.cast hlen_x)
    simpa [rotProjLen, rotProj] using hval
  -- Step 2: Every w with ¬ M ∣ Q(w) has some p ∈ P with ¬ p ∣ Q(w), so A.count w = B.count w!
  have hnondiv_eq :
      A.filter (fun w => ¬ M ∣ (cycQ q w).natAbs) = B.filter (fun w => ¬ M ∣ (cycQ q w).natAbs) := by
    refine Multiset.ext.mpr fun w => ?_
    by_cases hM : M ∣ (cycQ q w).natAbs
    · simp [hM]
    · have hexp : ∃ p ∈ P, ¬ p ∣ (cycQ q w).natAbs := by
        by_contra hall
        push Not at hall
        exact hM ((prod_primes_dvd_iff hP_prime _).mpr hall)
      obtain ⟨p, hpP, hpnd⟩ := hexp
      have hcnt := congrArg (fun S : Multiset (List ℕ) => S.count w) (hAp_eq_Bp p hpP)
      simp only [Multiset.count_filter, hM, not_false_eq_true, ↓reduceIte, hpnd] at hcnt ⊢
      exact hcnt
  -- Step 3: A.card = B.card (from any p ∈ P), so the M-divisible counts are identical!
  have hcard_eq : A.card = B.card := by
    obtain ⟨p, hpP⟩ := hP_ne
    have h1 := congrArg Multiset.card (hjoint p hpP)
    simpa using h1
  have hcardA := congrArg Multiset.card (Multiset.filter_add_not (fun w => M ∣ (cycQ q w).natAbs) A)
  have hcardB := congrArg Multiset.card (Multiset.filter_add_not (fun w => M ∣ (cycQ q w).natAbs) B)
  rw [Multiset.card_add] at hcardA hcardB
  have hnd_card := congrArg Multiset.card hnondiv_eq
  refine ⟨hnondiv_eq, ?_⟩
  omega

/-! ### Part 2B — Negative Barrier: Coprime `K = 514, S = 815, M = 7 · 17 · 41 = 4879` Full Joint-Vector Counterexample -/

/-- Exact step-law invariance of the FULL rotation projection vector: if `a, b` have equal length `K`,
odd prime `p ∣ |cycD q a|, |cycD q b|`, equal `j = 0` residue mod `p`, AND `(2 : ZMod p) ^ a[j] = (2 : ZMod p) ^ b[j]`
at every index `j : Fin K`, then **`rotProjLen q p K a = rotProjLen q p K b` IDENTICALLY**! -/
theorem rotProjLen_eq_of_eq_zero_and_two_pow_eq {q : ℤ} (hq_odd : Odd q) (hq_pos : 0 < q)
    {K : ℕ} (hK : 1 ≤ K) {a b : List ℕ} (ha_len : a.length = K) (hb_len : b.length = K)
    (hpos_a : ∀ v ∈ a, 1 ≤ v) (_hpos_b : ∀ v ∈ b, 1 ≤ v)
    {p : ℕ} (hp : Nat.Prime p)
    (hpDa : p ∣ (cycD q a).natAbs) (hpDb : p ∣ (cycD q b).natAbs)
    (h0 : (cycQ q a : ZMod p) = (cycQ q b : ZMod p))
    (hstep_pow : ∀ j : Fin K, (2 : ZMod p) ^ (a[j.1]'(by omega)) = (2 : ZMod p) ^ (b[j.1]'(by omega))) :
    rotProjLen q p K a = rotProjLen q p K b := by
  have ha_ne : a ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hb_ne : b ≠ [] := List.ne_nil_of_length_pos (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hcop2 := (coprime_two_and_q_of_dvd_cycD hq_odd hq_pos ha_ne hpos_a hpDa).1
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have h1 := Nat.dvd_gcd hd dvd_rfl
    rw [hcop2.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  have : NeZero a.length := ⟨by omega⟩
  have : NeZero b.length := ⟨by omega⟩
  have hind : ∀ n (hn : n < K), rotProjLen q p K a ⟨n, hn⟩ = rotProjLen q p K b ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => intro _; simpa [rotProjLen] using h0
    | succ n ih =>
      intro hsn
      have hn : n < K := by omega
      have hprev := ih hn
      have hstep_a := rotProj_step_law q a ha_ne p hpDa ⟨n, by omega⟩
      have hstep_b := rotProj_step_law q b hb_ne p hpDb ⟨n, by omega⟩
      have hnext_a : (⟨n, by omega⟩ + 1 : Fin a.length).1 = n + 1 := by
        rw [Fin.val_add, Fin.val_one', Fin.val_mk, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
      have hnext_b : (⟨n, by omega⟩ + 1 : Fin b.length).1 = n + 1 := by
        rw [Fin.val_add, Fin.val_one', Fin.val_mk, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
      have hstep_a' : (2 : ZMod p) ^ (a[n]'(by omega)) * rotProjLen q p K a ⟨n + 1, hsn⟩ =
          (q : ZMod p) * rotProjLen q p K a ⟨n, hn⟩ := by
        unfold rotProjLen
        simpa [rotProj, hnext_a, List.get_eq_getElem] using hstep_a
      have hstep_b' : (2 : ZMod p) ^ (b[n]'(by omega)) * rotProjLen q p K b ⟨n + 1, hsn⟩ =
          (q : ZMod p) * rotProjLen q p K b ⟨n, hn⟩ := by
        unfold rotProjLen
        simpa [rotProj, hnext_b, List.get_eq_getElem] using hstep_b
      have hmul : (2 : ZMod p) ^ (a[n]'(by omega)) * rotProjLen q p K a ⟨n + 1, hsn⟩ =
          (2 : ZMod p) ^ (a[n]'(by omega)) * rotProjLen q p K b ⟨n + 1, hsn⟩ := by
        rw [hstep_a', hprev, ← hstep_b', hstep_pow ⟨n, hn⟩]
      exact mul_left_cancel₀ (pow_ne_zero _ h2ne) hmul
  ext j
  exact hind j.1 j.2

/-- Parity of a 3-bit switch vector `e : Fin 3 → Bool`. -/
def parity3 (e : Fin 3 → Bool) : Bool := (e 0 ^^ e 1) ^^ e 2

/-- Flip bit `i : Fin 3` of a 3-bit switch vector. -/
def flipBit3 (i : Fin 3) (e : Fin 3 → Bool) : Fin 3 → Bool := Function.update e i (!(e i))

/-- Even-parity 3-bit switch vectors (`4` elements). -/
def evenMask3 : Finset (Fin 3 → Bool) := Finset.univ.filter (fun e => parity3 e = false)

/-- Odd-parity 3-bit switch vectors (`4` elements). -/
def oddMask3 : Finset (Fin 3 → Bool) := Finset.univ.filter (fun e => parity3 e = true)

private lemma flipBit3_invol (i : Fin 3) (e : Fin 3 → Bool) : flipBit3 i (flipBit3 i e) = e := by
  ext j; unfold flipBit3; by_cases hj : j = i <;> simp [hj]

private lemma parity3_flipBit3 (i : Fin 3) (e : Fin 3 → Bool) :
    parity3 (flipBit3 i e) = !(parity3 e) := by revert i e; decide

private lemma multiset_map_even3_eq_odd3_of_flip {α : Type*} (i : Fin 3)
    (f : (Fin 3 → Bool) → α) (hf : ∀ e, f (flipBit3 i e) = f e) :
    evenMask3.val.map f = oddMask3.val.map f := by
  have hmap : evenMask3.val.map (flipBit3 i) = oddMask3.val := by
    have heq : evenMask3.image (flipBit3 i) = oddMask3 := by
      ext e
      simp only [Finset.mem_image, evenMask3, oddMask3, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e', he', rfl⟩; rw [parity3_flipBit3, he']; rfl
      · intro he; refine ⟨flipBit3 i e, ?_, flipBit3_invol i e⟩; rw [parity3_flipBit3, he]; rfl
    have hnd : (evenMask3.val.map (flipBit3 i)).Nodup :=
      evenMask3.nodup.map (Function.Involutive.injective (flipBit3_invol i))
    have hval : (evenMask3.image (flipBit3 i)).val = evenMask3.val.map (flipBit3 i) := by
      simp [Finset.image, Multiset.dedup_eq_self.mpr hnd]
    rw [← hval, heq]
  rw [← hmap, Multiset.map_map]
  exact Multiset.map_congr rfl fun e _ => (hf e).symm

/-- Test 30 switches: `([1, 41], [41, 1])`, `([1, 61], [61, 1])`, `([1, 25], [25, 1])`. -/
def test30SwA (b : Bool) : List ℕ := if b then [41, 1] else [1, 41]
def test30SwB (b : Bool) : List ℕ := if b then [61, 1] else [1, 61]
def test30SwC (b : Bool) : List ℕ := if b then [25, 1] else [1, 25]

/-- The 8-word Test 30 switch family at coprime ceiling signature `(K, S, M) = (514, 815, 7 · 17 · 41)`. -/
def test30Word (e : Fin 3 → Bool) : List ℕ :=
  List.replicate 301 1 ++ test30SwA (e 0) ++ test30SwB (e 1) ++ test30SwC (e 2) ++
    List.replicate 204 1 ++ [69, 27, 84]

/-- Side `A` (4 even-parity words, containing unique `0 mod 4879` witness `e = allFalse`). -/
def test30A : Multiset (List ℕ) := evenMask3.val.map test30Word

/-- Side `B` (4 odd-parity words, zero words divisible by `4879`). -/
def test30B : Multiset (List ℕ) := oddMask3.val.map test30Word

private lemma test30Word_len_sum_pos (e : Fin 3 → Bool) :
    (test30Word e).length = 514 ∧ (test30Word e).sum = 815 ∧ (∀ v ∈ test30Word e, 1 ≤ v) := by
  have hA : (test30SwA (e 0)).length = 2 ∧ (test30SwA (e 0)).sum = 42 ∧ ∀ v ∈ test30SwA (e 0), 1 ≤ v := by
    cases e 0 <;> decide
  have hB : (test30SwB (e 1)).length = 2 ∧ (test30SwB (e 1)).sum = 62 ∧ ∀ v ∈ test30SwB (e 1), 1 ≤ v := by
    cases e 1 <;> decide
  have hC : (test30SwC (e 2)).length = 2 ∧ (test30SwC (e 2)).sum = 26 ∧ ∀ v ∈ test30SwC (e 2), 1 ≤ v := by
    cases e 2 <;> decide
  refine ⟨?_, ?_, ?_⟩
  · simp [test30Word, hA.1, hB.1, hC.1]
  · simp [test30Word, hA.2.1, hB.2.1, hC.2.1]
  · intro v hv
    simp only [test30Word, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    rcases hv with ((((⟨_, rfl⟩ | h) | h) | h) | ⟨_, rfl⟩) | (rfl | rfl | rfl)
    · omega
    · exact hA.2.2 v h
    · exact hB.2.2 v h
    · exact hC.2.2 v h
    · omega
    · omega
    · omega
    · omega

private lemma test30Word_strict_raney (e : Fin 3 → Bool) : IsStrictRaney (test30Word e) := by
  have hlen := (test30Word_len_sum_pos e).1
  have hsum := (test30Word_len_sum_pos e).2.1
  have hA_len : (test30SwA (e 0)).length = 2 := by cases e 0 <;> decide
  have hB_len : (test30SwB (e 1)).length = 2 := by cases e 1 <;> decide
  have hC_len : (test30SwC (e 2)).length = 2 := by cases e 2 <;> decide
  have hA_sum : (test30SwA (e 0)).sum = 42 := by cases e 0 <;> decide
  have hB_sum : (test30SwB (e 1)).sum = 62 := by cases e 1 <;> decide
  have hC_sum : (test30SwC (e 2)).sum = 26 := by cases e 2 <;> decide
  let pre307 : List ℕ := List.replicate 301 1 ++ test30SwA (e 0) ++ test30SwB (e 1) ++ test30SwC (e 2)
  have h307_len : pre307.length = 307 := by simp [pre307, hA_len, hB_len, hC_len]
  have h307_sum : pre307.sum = 431 := by simp [pre307, hA_sum, hB_sum, hC_sum]
  let pre511 : List ℕ := pre307 ++ List.replicate 204 1
  have h511_len : pre511.length = 511 := by simp [pre511, h307_len]
  have h511_sum : pre511.sum = 635 := by simp [pre511, h307_sum]
  have hw_eq : test30Word e = pre511 ++ [69, 27, 84] := by simp [test30Word, pre511, pre307]
  intro j hj0 hjK
  rw [hlen] at hjK ⊢
  rw [hsum]
  by_cases hj301 : j ≤ 301
  · have htake : ((test30Word e).take j).sum = j := by
      rw [hw_eq]
      dsimp only [pre511, pre307]
      repeat rw [List.append_assoc]
      rw [List.take_append_of_le_length (by simp [hj301]),
        List.take_replicate, Nat.min_eq_left hj301, List.sum_replicate, smul_eq_mul, mul_one]
    rw [htake]; omega
  · push Not at hj301
    by_cases hj307 : j ≤ 307
    · have htake_le : ((test30Word e).take j).sum ≤ 431 := by
        rw [hw_eq, show pre511 ++ [69, 27, 84] = pre307 ++ (List.replicate 204 1 ++ [69, 27, 84]) by
          simp [pre511, List.append_assoc]]
        rw [List.take_append_of_le_length (by rw [h307_len]; exact hj307)]
        have hle : (pre307.take j).sum ≤ pre307.sum := by
          have := congrArg List.sum (List.take_append_drop j pre307)
          rw [List.sum_append] at this; omega
        omega
      omega
    · push Not at hj307
      by_cases hj511 : j ≤ 511
      · have htake : ((test30Word e).take j).sum = j + 124 := by
          rw [hw_eq, List.take_append_of_le_length (by rw [h511_len]; exact hj511)]
          dsimp only [pre511]
          rw [List.take_append, List.take_of_length_le (by rw [h307_len]; omega),
            List.sum_append, h307_len, h307_sum, List.take_replicate,
            Nat.min_eq_left (by omega), List.sum_replicate, smul_eq_mul, mul_one]
          omega
        rw [htake]; omega
      · push Not at hj511
        have htake : ((test30Word e).take j).sum = 635 + ([69, 27, 84].take (j - 511)).sum := by
          rw [hw_eq, List.take_append, List.take_of_length_le (by rw [h511_len]; omega),
            List.sum_append, h511_len, h511_sum]
        rw [htake]
        have hj_cases : j = 512 ∨ j = 513 := by omega
        rcases hj_cases with rfl | rfl <;> decide

set_option exponentiation.threshold 1000 in
private lemma test30Word_cycQ_mod_4879 (e : Fin 3 → Bool) :
    (cycQ 3 (test30Word e) : ZMod 4879) =
      (if e 0 then (2091 : ZMod 4879) else 0) +
      (if e 1 then (861 : ZMod 4879) else 0) +
      (if e 2 then (238 : ZMod 4879) else 0) := by
  have hA : (test30SwA (e 0)).length = 2 ∧ (test30SwA (e 0)).sum = 42 ∧
      (cycQ 3 (test30SwA (e 0)) : ZMod 4879) = 5 + (if e 0 then 2788 else 0) := by
    cases e 0 <;> decide
  have hB : (test30SwB (e 1)).length = 2 ∧ (test30SwB (e 1)).sum = 62 ∧
      (cycQ 3 (test30SwB (e 1)) : ZMod 4879) = 5 + (if e 1 then 574 else 0) := by
    cases e 1 <;> decide
  have hC : (test30SwC (e 2)).length = 2 ∧ (test30SwC (e 2)).sum = 26 ∧
      (cycQ 3 (test30SwC (e 2)) : ZMod 4879) = 5 + (if e 2 then 1547 else 0) := by
    cases e 2 <;> decide
  unfold test30Word
  repeat rw [cycQ_append]
  rw [cycQ_replicate_one 301, cycQ_replicate_one 204]
  simp only [List.sum_append, List.length_replicate, List.sum_replicate, smul_eq_mul, mul_one,
    hA.1, hA.2.1, hB.1, hB.2.1, hC.1, hC.2.1,
    show ([69, 27, 84] : List ℕ).length = 3 by decide]
  push_cast
  rw [hA.2.2, hB.2.2, hC.2.2]
  have htailQ : (cycQ 3 [69, 27, 84] : ZMod 4879) = 3982 := by
    have h1 : cycQ 3 [69, 27, 84] = 9 + 3 * 2 ^ 69 + 2 ^ 96 := by
      simp only [cycQ, List.length_cons, List.length_nil]; ring
    rw [h1]; push_cast; decide
  rw [htailQ]
  cases e 0 <;> cases e 1 <;> cases e 2 <;> decide

set_option exponentiation.threshold 1000 in
/-- **Part 2B Master Theorem — Test 30 Coprime `K = 514, S = 815, M = 7 · 17 · 41 = 4879` Full Joint-Vector Counterexample:**
Certifies the exact sharp phase-transition barrier opposite Part 2A:
- `Nat.Coprime 514 815`, `4879 = 7 * 17 * 41`, `3^514 < 2^815 < 2 * 3^514`, `4879 ∣ 2^815 - 3^514`,
- `orderOf (2 : ZMod 7) = 3`, `orderOf (2 : ZMod 17) = 8`, `orderOf (2 : ZMod 41) = 20`,
- All 8 words are primitive strict Raney ceiling-corridor words,
- ONLY `e = (false, false, false) ∈ A` hits `0 mod 4879` (`1` word in `A` vs `0` words in `B`),
- **YET `A` and `B` have IDENTICAL FULL 514-ROTATION JOINT VECTOR MULTISETS**
  `test30A.map (rotProjLen 3 p 514) = test30B.map (rotProjLen 3 p 514)` at **EVERY prime `p ∈ {7, 17, 41}`**! -/
theorem test30_coprime_514_joint_vector_counterexample :
    Nat.Coprime 514 815 ∧ 4879 = 7 * 17 * 41 ∧
    Nat.Prime 7 ∧ Nat.Prime 17 ∧ Nat.Prime 41 ∧
    3 ^ 514 < 2 ^ 815 ∧ 2 ^ 815 < 2 * 3 ^ 514 ∧ 4879 ∣ (2 ^ 815 - 3 ^ 514) ∧
    orderOf (2 : ZMod 7) = 3 ∧ orderOf (2 : ZMod 17) = 8 ∧ orderOf (2 : ZMod 41) = 20 ∧
    test30A.card = 4 ∧ test30B.card = 4 ∧
    (∀ e : Fin 3 → Bool,
      (test30Word e).length = 514 ∧ (test30Word e).sum = 815 ∧
      IsCorridorWord 514 (test30Word e) ∧ IsStrictRaney (test30Word e) ∧
      IsPrimitiveWord (test30Word e) ∧ 4879 ∣ (cycD 3 (test30Word e)).natAbs) ∧
    (∀ e : Fin 3 → Bool, 4879 ∣ (cycQ 3 (test30Word e)).natAbs ↔ e = (fun _ => false)) ∧
    (test30A.filter (fun w => 4879 ∣ (cycQ 3 w).natAbs)).card = 1 ∧
    (test30B.filter (fun w => 4879 ∣ (cycQ 3 w).natAbs)).card = 0 ∧
    (∀ p ∈ ({7, 17, 41} : Finset ℕ),
      test30A.map (rotProjLen 3 p 514) = test30B.map (rotProjLen 3 p 514)) := by
  have hcor_low : 3 ^ 514 < 2 ^ 815 := by decide
  have hcor_upp : 2 ^ 815 < 2 * 3 ^ 514 := by decide
  have hceil : ceilS 514 = 815 := ceilS_unique (by decide) hcor_low hcor_upp
  have hcop : Nat.Coprime 514 815 := by decide
  have h4879_D : 4879 ∣ (2 ^ 815 - 3 ^ 514) := by
    have h0 : ((2 ^ 815 - 3 ^ 514 : ℕ) : ZMod 4879) = 0 := by
      rw [Nat.cast_sub hcor_low.le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
      decide
    exact (ZMod.natCast_eq_zero_iff _ _).mp h0
  -- Multiplicative orders of 2 mod 7, 17, 41
  have hord7 : orderOf (2 : ZMod 7) = 3 := by
    have hdvd : orderOf (2 : ZMod 7) ∣ 3 := orderOf_dvd_of_pow_eq_one (by decide)
    rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd _ hdvd with h1 | h3
    · exfalso; have h := pow_orderOf_eq_one (2 : ZMod 7); rw [h1] at h; exact absurd h (by decide)
    · exact h3
  have hord17 : orderOf (2 : ZMod 17) = 8 := by
    have hdvd : orderOf (2 : ZMod 17) ∣ 8 := orderOf_dvd_of_pow_eq_one (by decide)
    have hmem : orderOf (2 : ZMod 17) ∈ ({1, 2, 4, 8} : Finset ℕ) := by
      have h1 := Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
      rwa [show Nat.divisors 8 = {1, 2, 4, 8} by decide] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2 | h4 | h8
    · exact absurd (by have h := pow_orderOf_eq_one (2 : ZMod 17); rwa [h1] at h) (by decide)
    · exact absurd (by have h := pow_orderOf_eq_one (2 : ZMod 17); rwa [h2] at h) (by decide)
    · exact absurd (by have h := pow_orderOf_eq_one (2 : ZMod 17); rwa [h4] at h) (by decide)
    · exact h8
  have hord41 : orderOf (2 : ZMod 41) = 20 := by
    have hdvd : orderOf (2 : ZMod 41) ∣ 20 := orderOf_dvd_of_pow_eq_one (by decide)
    have hmem : orderOf (2 : ZMod 41) ∈ ({1, 2, 4, 5, 10, 20} : Finset ℕ) := by
      have h1 := Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
      rwa [show Nat.divisors 20 = {1, 2, 4, 5, 10, 20} by decide] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2 | h4 | h5 | h10 | h20
    · exact absurd (by have h := pow_orderOf_eq_one (2 : ZMod 41); rwa [h1] at h) (by decide)
    · exact absurd (by have h := pow_orderOf_eq_one (2 : ZMod 41); rwa [h2] at h) (by decide)
    · exact absurd (by have h := pow_orderOf_eq_one (2 : ZMod 41); rwa [h4] at h) (by decide)
    · exact absurd (by have h := pow_orderOf_eq_one (2 : ZMod 41); rwa [h5] at h) (by decide)
    · exact absurd (by have h := pow_orderOf_eq_one (2 : ZMod 41); rwa [h10] at h) (by decide)
    · exact h20
  have hD_all : ∀ e : Fin 3 → Bool, 4879 ∣ (cycD 3 (test30Word e)).natAbs := by
    intro e
    unfold cycD
    rw [(test30Word_len_sum_pos e).1, (test30Word_len_sum_pos e).2.1]
    have hnat : ((2 : ℤ) ^ 815 - 3 ^ 514).natAbs = 2 ^ 815 - 3 ^ 514 := by
      have hcast : (2 : ℤ) ^ 815 - 3 ^ 514 = ((2 ^ 815 - 3 ^ 514 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hcor_low.le]; push_cast
      rw [hcast, Int.natAbs_natCast]
    rw [hnat]; exact h4879_D
  have huniq : ∀ e : Fin 3 → Bool, 4879 ∣ (cycQ 3 (test30Word e)).natAbs ↔ e = (fun _ => false) := by
    intro e
    rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, test30Word_cycQ_mod_4879 e]
    constructor
    · intro h0
      have hall : e 0 = false ∧ e 1 = false ∧ e 2 = false := by
        cases h0e : e 0 <;> cases h1e : e 1 <;> cases h2e : e 2
        all_goals
          simp only [h0e, h1e, h2e] at h0
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd h0 (by decide)
      ext i; fin_cases i
      · exact hall.1
      · exact hall.2.1
      · exact hall.2.2
    · rintro rfl; simp
  have hcardA : (test30A.filter (fun w => 4879 ∣ (cycQ 3 w).natAbs)).card = 1 := by
    unfold test30A
    rw [Multiset.filter_map, Multiset.card_map]
    change (evenMask3.val.filter (fun e => 4879 ∣ (cycQ 3 (test30Word e)).natAbs)).card = 1
    have hfilt : evenMask3.val.filter (fun e => 4879 ∣ (cycQ 3 (test30Word e)).natAbs) =
        evenMask3.val.filter (fun e => e = (fun _ => false)) :=
      Multiset.filter_congr fun e _ => huniq e
    rw [hfilt]
    have hdec : (evenMask3.filter (fun e => e = (fun _ => false))).card = 1 := by decide
    exact hdec
  have hcardB : (test30B.filter (fun w => 4879 ∣ (cycQ 3 w).natAbs)).card = 0 := by
    unfold test30B
    rw [Multiset.filter_map, Multiset.card_map]
    change (oddMask3.val.filter (fun e => 4879 ∣ (cycQ 3 (test30Word e)).natAbs)).card = 0
    have hfilt : oddMask3.val.filter (fun e => 4879 ∣ (cycQ 3 (test30Word e)).natAbs) =
        oddMask3.val.filter (fun e => e = (fun _ => false)) :=
      Multiset.filter_congr fun e _ => huniq e
    rw [hfilt]
    have hdec : (oddMask3.filter (fun e => e = (fun _ => false))).card = 0 := by decide
    exact hdec
  -- Full 514-rotation joint vector equality at EVERY p ∈ {7, 17, 41}!
  have h2pow_eq_of_sw : ∀ (p : ℕ) (i : Fin 3) (e : Fin 3 → Bool),
      (i = 0 → (2 : ZMod p) ^ 41 = (2 : ZMod p) ^ 1) →
      (i = 1 → (2 : ZMod p) ^ 61 = (2 : ZMod p) ^ 1) →
      (i = 2 → (2 : ZMod p) ^ 25 = (2 : ZMod p) ^ 1) →
      ∀ j : Fin 514,
        (2 : ZMod p) ^ ((test30Word (flipBit3 i e))[j.1]'(by rw [(test30Word_len_sum_pos _).1]; exact j.2)) =
        (2 : ZMod p) ^ ((test30Word e)[j.1]'(by rw [(test30Word_len_sum_pos _).1]; exact j.2)) := by
    intro p i e hA hB hC j
    -- Split word cleanly via `set` so `List.replicate 301 1` is NEVER unfolded!
    have hget_sw : ∀ (e' : Fin 3 → Bool) (k : ℕ) (hk : k < 514),
        (k < 301 → (test30Word e')[k]'(by rw [(test30Word_len_sum_pos _).1]; exact hk) = 1) ∧
        (307 ≤ k → (test30Word e')[k]'(by rw [(test30Word_len_sum_pos _).1]; exact hk) =
          (List.replicate 204 1 ++ [69, 27, 84])[k - 307]'(by simp; omega)) := by
      intro e' k hk
      set pref301 : List ℕ := List.replicate 301 1 with h301_def
      set mid6 : List ℕ := test30SwA (e' 0) ++ test30SwB (e' 1) ++ test30SwC (e' 2) with hmid_def
      set suf207 : List ℕ := List.replicate 204 1 ++ [69, 27, 84] with hsuf_def
      have h301_len : pref301.length = 301 := by rw [h301_def]; simp
      have hmid_len : mid6.length = 6 := by
        rw [hmid_def]
        have ha : (test30SwA (e' 0)).length = 2 := by cases e' 0 <;> decide
        have hb : (test30SwB (e' 1)).length = 2 := by cases e' 1 <;> decide
        have hc : (test30SwC (e' 2)).length = 2 := by cases e' 2 <;> decide
        simp [ha, hb, hc]
      have h307_len : (pref301 ++ mid6).length = 307 := by simp [h301_len, hmid_len]
      have hw1 : test30Word e' = pref301 ++ (mid6 ++ suf207) := by
        simp only [test30Word, h301_def, hmid_def, hsuf_def, List.append_assoc]
      have hw2 : test30Word e' = (pref301 ++ mid6) ++ suf207 := by
        simp only [test30Word, h301_def, hmid_def, hsuf_def, List.append_assoc]
      constructor
      · intro hk301
        have hget := List.getElem_append_left (as := pref301) (bs := mid6 ++ suf207)
          (i := k) (by omega) (h' := by rw [← hw1, (test30Word_len_sum_pos _).1]; exact hk)
        have hrep : pref301[k]'(by omega) = 1 := by
          have : (List.replicate 301 1)[k]'(by simp [hk301]) = 1 := List.getElem_replicate _
          simpa only [h301_def] using this
        have heq : (test30Word e')[k]'(by rw [(test30Word_len_sum_pos _).1]; exact hk) =
            (pref301 ++ (mid6 ++ suf207))[k]'(by rw [← hw1, (test30Word_len_sum_pos _).1]; exact hk) := by
          congr 1
        rw [heq, hget, hrep]
      · intro hk307
        have hget := List.getElem_append_right (as := pref301 ++ mid6) (bs := suf207)
          (i := k) (by omega) (h₂ := by rw [← hw2, (test30Word_len_sum_pos _).1]; exact hk)
        have heq : (test30Word e')[k]'(by rw [(test30Word_len_sum_pos _).1]; exact hk) =
            ((pref301 ++ mid6) ++ suf207)[k]'(by rw [← hw2, (test30Word_len_sum_pos _).1]; exact hk) := by
          congr 1
        rw [heq, hget]
        simp only [h307_len]
        rfl
    by_cases hlt : j.1 < 301
    · rw [(hget_sw (flipBit3 i e) j.1 j.2).1 hlt, (hget_sw e j.1 j.2).1 hlt]
    · by_cases hge : 307 ≤ j.1
      · rw [(hget_sw (flipBit3 i e) j.1 j.2).2 hge, (hget_sw e j.1 j.2).2 hge]
      · have hmid_get : ∀ (e' : Fin 3 → Bool) (k : ℕ) (hk1 : 301 ≤ k) (hk2 : k < 307),
            (test30Word e')[k]'(by rw [(test30Word_len_sum_pos _).1]; omega) =
              (test30SwA (e' 0) ++ test30SwB (e' 1) ++ test30SwC (e' 2))[k - 301]'(by
                have ha : (test30SwA (e' 0)).length = 2 := by cases e' 0 <;> decide
                have hb : (test30SwB (e' 1)).length = 2 := by cases e' 1 <;> decide
                have hc : (test30SwC (e' 2)).length = 2 := by cases e' 2 <;> decide
                simp [ha, hb, hc]; omega) := by
          intro e' k hk1 hk2
          set pref301 : List ℕ := List.replicate 301 1 with h301_def
          set mid6 : List ℕ := test30SwA (e' 0) ++ test30SwB (e' 1) ++ test30SwC (e' 2) with hmid_def
          set suf207 : List ℕ := List.replicate 204 1 ++ [69, 27, 84] with hsuf_def
          have h301_len : pref301.length = 301 := by rw [h301_def]; simp
          have hmid_len : mid6.length = 6 := by
            rw [hmid_def]
            have ha : (test30SwA (e' 0)).length = 2 := by cases e' 0 <;> decide
            have hb : (test30SwB (e' 1)).length = 2 := by cases e' 1 <;> decide
            have hc : (test30SwC (e' 2)).length = 2 := by cases e' 2 <;> decide
            simp [ha, hb, hc]
          have hw1 : test30Word e' = pref301 ++ (mid6 ++ suf207) := by
            simp only [test30Word, h301_def, hmid_def, hsuf_def, List.append_assoc]
          have hget1 := List.getElem_append_right (as := pref301) (bs := mid6 ++ suf207)
            (i := k) (by omega) (h₂ := by rw [← hw1, (test30Word_len_sum_pos _).1]; omega)
          have hget2 := List.getElem_append_left (as := mid6) (bs := suf207)
            (i := k - 301) (by omega) (h' := by simp [hmid_len]; omega)
          have heq : (test30Word e')[k]'(by rw [(test30Word_len_sum_pos _).1]; omega) =
              (pref301 ++ (mid6 ++ suf207))[k]'(by rw [← hw1, (test30Word_len_sum_pos _).1]; omega) := by
            congr 1
          rw [heq, hget1]
          simp only [h301_len]
          exact hget2
        rw [hmid_get (flipBit3 i e) j.1 (by omega) (by omega), hmid_get e j.1 (by omega) (by omega)]
        set idx := j.1 - 301
        have hidx : idx < 6 := by omega
        fin_cases i
        · have hA' := hA rfl
          have hf0 : flipBit3 0 e 0 = !(e 0) ∧ flipBit3 0 e 1 = e 1 ∧ flipBit3 0 e 2 = e 2 := by simp [flipBit3]
          dsimp only
          have hgoal : ∀ (a b c : Bool),
              (2 : ZMod p) ^ ((test30SwA (!a) ++ test30SwB b ++ test30SwC c)[idx]'(by cases a <;> cases b <;> cases c <;> (simp [test30SwA, test30SwB, test30SwC]; exact hidx))) =
              (2 : ZMod p) ^ ((test30SwA a ++ test30SwB b ++ test30SwC c)[idx]'(by cases a <;> cases b <;> cases c <;> (simp [test30SwA, test30SwB, test30SwC]; exact hidx))) := by
            intro a b c
            interval_cases idx <;> cases a <;> cases b <;> cases c <;>
              simp [test30SwA, test30SwB, test30SwC, hA']
          rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl]
          simpa only [hf0.1, hf0.2.1, hf0.2.2] using hgoal (e 0) (e 1) (e 2)
        · have hB' := hB rfl
          have hf1 : flipBit3 1 e 0 = e 0 ∧ flipBit3 1 e 1 = !(e 1) ∧ flipBit3 1 e 2 = e 2 := by simp [flipBit3]
          dsimp only
          have hgoal : ∀ (a b c : Bool),
              (2 : ZMod p) ^ ((test30SwA a ++ test30SwB (!b) ++ test30SwC c)[idx]'(by cases a <;> cases b <;> cases c <;> (simp [test30SwA, test30SwB, test30SwC]; exact hidx))) =
              (2 : ZMod p) ^ ((test30SwA a ++ test30SwB b ++ test30SwC c)[idx]'(by cases a <;> cases b <;> cases c <;> (simp [test30SwA, test30SwB, test30SwC]; exact hidx))) := by
            intro a b c
            interval_cases idx <;> cases a <;> cases b <;> cases c <;>
              simp [test30SwA, test30SwB, test30SwC, hB']
          rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl]
          simpa only [hf1.1, hf1.2.1, hf1.2.2] using hgoal (e 0) (e 1) (e 2)
        · have hC' := hC rfl
          have hf2 : flipBit3 2 e 0 = e 0 ∧ flipBit3 2 e 1 = e 1 ∧ flipBit3 2 e 2 = !(e 2) := by simp [flipBit3]
          dsimp only
          have hgoal : ∀ (a b c : Bool),
              (2 : ZMod p) ^ ((test30SwA a ++ test30SwB b ++ test30SwC (!c))[idx]'(by cases a <;> cases b <;> cases c <;> (simp [test30SwA, test30SwB, test30SwC]; exact hidx))) =
              (2 : ZMod p) ^ ((test30SwA a ++ test30SwB b ++ test30SwC c)[idx]'(by cases a <;> cases b <;> cases c <;> (simp [test30SwA, test30SwB, test30SwC]; exact hidx))) := by
            intro a b c
            interval_cases idx <;> cases a <;> cases b <;> cases c <;>
              simp [test30SwA, test30SwB, test30SwC, hC']
          rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl]
          simpa only [hf2.1, hf2.2.1, hf2.2.2] using hgoal (e 0) (e 1) (e 2)
  have hjoint_all : ∀ p ∈ ({7, 17, 41} : Finset ℕ),
      test30A.map (rotProjLen 3 p 514) = test30B.map (rotProjLen 3 p 514) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    unfold test30A test30B
    rw [Multiset.map_map, Multiset.map_map]
    rcases hp with rfl | rfl | rfl
    · -- p = 7: flip bit 1 (swB: 61 ≡ 1 mod 3, 861 ≡ 0 mod 7)
      refine multiset_map_even3_eq_odd3_of_flip 1 _ fun e => ?_
      refine rotProjLen_eq_of_eq_zero_and_two_pow_eq (by decide) (by decide) (by decide)
        (test30Word_len_sum_pos _).1 (test30Word_len_sum_pos _).1
        (test30Word_len_sum_pos _).2.2 (test30Word_len_sum_pos _).2.2
        (by norm_num) (dvd_trans (by decide : 7 ∣ 4879) (hD_all _))
        (dvd_trans (by decide : 7 ∣ 4879) (hD_all _)) ?_
        (h2pow_eq_of_sw 7 1 e (by decide) (fun _ => by decide) (by decide))
      have hf1 : flipBit3 1 e 0 = e 0 ∧ flipBit3 1 e 1 = !(e 1) ∧ flipBit3 1 e 2 = e 2 := by simp [flipBit3]
      have hcast1 := congrArg (ZMod.castHom (by decide : 7 ∣ 4879) (ZMod 7)) (test30Word_cycQ_mod_4879 (flipBit3 1 e))
      have hcast2 := congrArg (ZMod.castHom (by decide : 7 ∣ 4879) (ZMod 7)) (test30Word_cycQ_mod_4879 e)
      simp only [map_intCast] at hcast1 hcast2
      rw [hcast1, hcast2, hf1.1, hf1.2.1, hf1.2.2]
      cases e 0 <;> cases e 1 <;> cases e 2 <;> decide
    · -- p = 17: flip bit 0 (swA: 41 ≡ 1 mod 8, 2091 ≡ 0 mod 17)
      refine multiset_map_even3_eq_odd3_of_flip 0 _ fun e => ?_
      refine rotProjLen_eq_of_eq_zero_and_two_pow_eq (by decide) (by decide) (by decide)
        (test30Word_len_sum_pos _).1 (test30Word_len_sum_pos _).1
        (test30Word_len_sum_pos _).2.2 (test30Word_len_sum_pos _).2.2
        (by norm_num) (dvd_trans (by decide : 17 ∣ 4879) (hD_all _))
        (dvd_trans (by decide : 17 ∣ 4879) (hD_all _)) ?_
        (h2pow_eq_of_sw 17 0 e (fun _ => by decide) (by decide) (by decide))
      have hf0 : flipBit3 0 e 0 = !(e 0) ∧ flipBit3 0 e 1 = e 1 ∧ flipBit3 0 e 2 = e 2 := by simp [flipBit3]
      have hcast1 := congrArg (ZMod.castHom (by decide : 17 ∣ 4879) (ZMod 17)) (test30Word_cycQ_mod_4879 (flipBit3 0 e))
      have hcast2 := congrArg (ZMod.castHom (by decide : 17 ∣ 4879) (ZMod 17)) (test30Word_cycQ_mod_4879 e)
      simp only [map_intCast] at hcast1 hcast2
      rw [hcast1, hcast2, hf0.1, hf0.2.1, hf0.2.2]
      cases e 0 <;> cases e 1 <;> cases e 2 <;> decide
    · -- p = 41: flip bit 0 (swA: 41 ≡ 1 mod 20, 2091 ≡ 0 mod 41)
      refine multiset_map_even3_eq_odd3_of_flip 0 _ fun e => ?_
      refine rotProjLen_eq_of_eq_zero_and_two_pow_eq (by decide) (by decide) (by decide)
        (test30Word_len_sum_pos _).1 (test30Word_len_sum_pos _).1
        (test30Word_len_sum_pos _).2.2 (test30Word_len_sum_pos _).2.2
        (by norm_num) (dvd_trans (by decide : 41 ∣ 4879) (hD_all _))
        (dvd_trans (by decide : 41 ∣ 4879) (hD_all _)) ?_
        (h2pow_eq_of_sw 41 0 e (fun _ => by decide) (by decide) (by decide))
      have hf0 : flipBit3 0 e 0 = !(e 0) ∧ flipBit3 0 e 1 = e 1 ∧ flipBit3 0 e 2 = e 2 := by simp [flipBit3]
      have hcast1 := congrArg (ZMod.castHom (by decide : 41 ∣ 4879) (ZMod 41)) (test30Word_cycQ_mod_4879 (flipBit3 0 e))
      have hcast2 := congrArg (ZMod.castHom (by decide : 41 ∣ 4879) (ZMod 41)) (test30Word_cycQ_mod_4879 e)
      simp only [map_intCast] at hcast1 hcast2
      rw [hcast1, hcast2, hf0.1, hf0.2.1, hf0.2.2]
      cases e 0 <;> cases e 1 <;> cases e 2 <;> decide
  refine ⟨hcop, by norm_num, by norm_num, by norm_num, by norm_num, hcor_low, hcor_upp, h4879_D,
    hord7, hord17, hord41, by decide, by decide, fun e => ?_, huniq, hcardA, hcardB, hjoint_all⟩
  have hl := test30Word_len_sum_pos e
  exact ⟨hl.1, hl.2.1, ⟨hl.1, hl.2.2, hl.2.1.trans hceil.symm⟩, test30Word_strict_raney e,
    isPrimitiveWord_of_coprime_length_sum (by rw [hl.1, hl.2.1]; exact hcop), hD_all e⟩

end Pillar2Test30

/-! ## Pillar 3 — Unconditional Coprime Sparse-Lag & Unequal-Power Algebraic Reductions, `9/8` Innovation Identity, & Explicit `o(T)`-Run Symbolic Survivor -/

section Pillar3CoprimeAndNineEighthsAlgebra

/-! ### Part 3A.1 — Coprime Sparse-Lag Exact Congruence & Unconditional Nonvanishing -/

/-- Cyclic `r`-step prefix sum `Δ_r(i) = ((a.rotate i).take r).sum`. -/
def cyclicLagSum (a : List ℕ) (r i : ℕ) : ℕ :=
  ((a.rotate i).take r).sum

/-- Exact sparse-lag difference sum `T(a, r, u) = ∑_{i < K} 3^{K-1-i} 2^{P_i} (2^{Δ_r(i)} - 2^u)`. -/
def sparseLagSum (a : List ℕ) (r u : ℕ) : ℤ :=
  ∑ i ∈ Finset.range a.length,
    (3 : ℤ) ^ (a.length - 1 - i) * (2 : ℤ) ^ (a.take i).sum *
      ((2 : ℤ) ^ cyclicLagSum a r i - (2 : ℤ) ^ u)

/-- Cleared integer-`u` sparse-lag sum `∑_{i < K} 3^{K-1-i} 2^{P_i} (2^{Δ_r(i) + (-u)^+} - 2^{u^+})`. -/
def sparseLagSumInt (a : List ℕ) (r : ℕ) (u : ℤ) : ℤ :=
  ∑ i ∈ Finset.range a.length,
    (3 : ℤ) ^ (a.length - 1 - i) * (2 : ℤ) ^ (a.take i).sum *
      ((2 : ℤ) ^ (cyclicLagSum a r i + (-u).toNat) - (2 : ℤ) ^ u.toNat)

private lemma take_add_cyclicLagSum {a : List ℕ} {r i : ℕ} (hr : r ≤ a.length) (hi : i < a.length) :
    (i + r < a.length → (a.take i).sum + cyclicLagSum a r i = (a.take (i + r)).sum) ∧
    (a.length ≤ i + r → (a.take i).sum + cyclicLagSum a r i = a.sum + (a.take (i + r - a.length)).sum) := by
  unfold cyclicLagSum
  rw [List.rotate_eq_drop_append_take hi.le]
  constructor
  · intro hlt
    rw [List.take_append_of_le_length (by simp; omega), ← List.sum_append, ← List.take_add]
  · intro hge
    have hdrop_take : List.take r (a.drop i) = a.drop i := List.take_of_length_le (by simp; omega)
    rw [List.take_append, hdrop_take, List.length_drop,
      List.take_take, Nat.min_eq_left (by omega), List.sum_append, ← add_assoc,
      ← List.sum_append, List.take_append_drop]
    have hsub : r - (a.length - i) = i + r - a.length := by omega
    rw [hsub]

/-- **Part 3A.1a — Exact Sparse-Lag Cleared Integer Congruence:**
For EVERY word `a`, lag `1 ≤ r < a.length`, and `u : ℕ`:
`sparseLagSum a r u = (3 ^ r - 2 ^ u) * cycQ 3 a + cycD 3 a * cycQ 3 (a.take r)`,
and for arbitrary integer `u : ℤ`:
`sparseLagSumInt a r u = (2 ^ (-u).toNat * 3 ^ r - 2 ^ u.toNat) * cycQ 3 a + 2 ^ (-u).toNat * cycD 3 a * cycQ 3 (a.take r)`. -/
theorem sparse_lag_exact_identity (a : List ℕ) {r : ℕ} (hr1 : 1 ≤ r) (hrK : r < a.length) (u : ℕ) :
    sparseLagSum a r u = (3 ^ r - 2 ^ u) * cycQ 3 a + cycD 3 a * cycQ 3 (a.take r) ∧
    (∀ uz : ℤ, sparseLagSumInt a r uz =
      ((2 : ℤ) ^ (-uz).toNat * 3 ^ r - (2 : ℤ) ^ uz.toNat) * cycQ 3 a +
        (2 : ℤ) ^ (-uz).toNat * cycD 3 a * cycQ 3 (a.take r)) := by
  set K := a.length
  -- Compute the shifted sum ∑_{i < K} 3^{K-1-i} 2^{P_i + Δ_r(i)} = 3^r C(a) + D * Q(a.take r)
  have hshift : ∑ i ∈ Finset.range K, (3 : ℤ) ^ (K - 1 - i) * (2 : ℤ) ^ ((a.take i).sum + cyclicLagSum a r i) =
      (3 : ℤ) ^ r * cycQ 3 a + cycD 3 a * cycQ 3 (a.take r) := by
    rw [← Finset.sum_range_add_sum_Ico _ (show K - r ≤ K by omega)]
    -- First sum: i ∈ [0, K - r), reindex j = i + r ∈ [r, K)
    have hsum1 : ∑ i ∈ Finset.range (K - r),
        (3 : ℤ) ^ (K - 1 - i) * (2 : ℤ) ^ ((a.take i).sum + cyclicLagSum a r i) =
        ∑ j ∈ Finset.Ico r K, (3 : ℤ) ^ r * ((3 : ℤ) ^ (K - 1 - j) * (2 : ℤ) ^ (a.take j).sum) := by
      refine Finset.sum_bij (fun i _ => i + r) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
      · intro i₁ _ i₂ _ h; omega
      · intro j hj; rw [Finset.mem_Ico] at hj
        exact ⟨j - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [(take_add_cyclicLagSum hrK.le (by omega)).1 (by omega)]
        rw [show K - 1 - i = r + (K - 1 - (i + r)) by omega, pow_add]
        ring
    -- Second sum: i ∈ [K - r, K), reindex j = i + r - K ∈ [0, r)
    have hsum2 : ∑ i ∈ Finset.Ico (K - r) K,
        (3 : ℤ) ^ (K - 1 - i) * (2 : ℤ) ^ ((a.take i).sum + cyclicLagSum a r i) =
        (2 : ℤ) ^ a.sum * cycQ 3 (a.take r) := by
      rw [cycQ_eq_sum, List.length_take_of_le hrK.le, Finset.mul_sum]
      refine Finset.sum_bij (fun i _ => i + r - K) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
      · intro i₁ h1 i₂ h2 heq; rw [Finset.mem_Ico] at h1 h2; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + K - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        have hi' := Finset.mem_Ico.mp hi
        rw [(take_add_cyclicLagSum hrK.le hi'.2).2 (by omega),
          List.take_take, Nat.min_eq_left (by omega),
          show K - 1 - i = r - 1 - (i + r - K) by omega, pow_add]
        ring
    -- Split 3^r * cycQ 3 a = ∑_{j < r} + ∑_{r ≤ j < K}
    have hQsplit : (3 : ℤ) ^ r * cycQ 3 a =
        (3 : ℤ) ^ K * cycQ 3 (a.take r) +
        ∑ j ∈ Finset.Ico r K, (3 : ℤ) ^ r * ((3 : ℤ) ^ (K - 1 - j) * (2 : ℤ) ^ (a.take j).sum) := by
      rw [cycQ_eq_sum 3 a, cycQ_eq_sum 3 (a.take r), List.length_take_of_le hrK.le,
        ← Finset.sum_range_add_sum_Ico _ hrK.le, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [List.take_take, Nat.min_eq_left hj'.le]
      change (3 : ℤ) ^ r * ((3 : ℤ) ^ (K - 1 - j) * (2 : ℤ) ^ (a.take j).sum) =
        (3 : ℤ) ^ K * ((3 : ℤ) ^ (r - 1 - j) * (2 : ℤ) ^ (a.take j).sum)
      calc (3 : ℤ) ^ r * ((3 : ℤ) ^ (K - 1 - j) * (2 : ℤ) ^ (a.take j).sum)
          = (3 : ℤ) ^ (r + (K - 1 - j)) * (2 : ℤ) ^ (a.take j).sum := by rw [pow_add]; ring
        _ = (3 : ℤ) ^ (K + (r - 1 - j)) * (2 : ℤ) ^ (a.take j).sum := by
            rw [show r + (K - 1 - j) = K + (r - 1 - j) by omega]
        _ = (3 : ℤ) ^ K * ((3 : ℤ) ^ (r - 1 - j) * (2 : ℤ) ^ (a.take j).sum) := by rw [pow_add]; ring
    rw [hsum1, hsum2]
    unfold cycD
    have hKeq : a.length = K := rfl
    rw [hKeq]
    linarith [hQsplit]
  constructor
  · unfold sparseLagSum
    have hsplit : ∑ i ∈ Finset.range K, (3 : ℤ) ^ (K - 1 - i) * (2 : ℤ) ^ (a.take i).sum *
          ((2 : ℤ) ^ cyclicLagSum a r i - (2 : ℤ) ^ u) =
        (∑ i ∈ Finset.range K, (3 : ℤ) ^ (K - 1 - i) * (2 : ℤ) ^ ((a.take i).sum + cyclicLagSum a r i)) -
        (2 : ℤ) ^ u * cycQ 3 a := by
      rw [cycQ_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_add]; ring
    rw [hsplit, hshift]; ring
  · intro uz
    unfold sparseLagSumInt
    have hsplit : ∑ i ∈ Finset.range K, (3 : ℤ) ^ (K - 1 - i) * (2 : ℤ) ^ (a.take i).sum *
          ((2 : ℤ) ^ (cyclicLagSum a r i + (-uz).toNat) - (2 : ℤ) ^ uz.toNat) =
        (2 : ℤ) ^ (-uz).toNat *
          (∑ i ∈ Finset.range K, (3 : ℤ) ^ (K - 1 - i) * (2 : ℤ) ^ ((a.take i).sum + cyclicLagSum a r i)) -
        (2 : ℤ) ^ uz.toNat * cycQ 3 a := by
      rw [cycQ_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_add, pow_add]; ring
    rw [hsplit, hshift]; ring

private lemma sum_take_strictMono {a : List ℕ} (hpos : ∀ v ∈ a, 1 ≤ v) {i j : ℕ}
    (hij : i < j) (hj : j ≤ a.length) :
    (a.take i).sum < (a.take j).sum := by
  have h1 : (a.take (i + 1)).sum ≤ (a.take j).sum := by
    have hsplit : a.take j = a.take (i + 1) ++ (a.drop (i + 1)).take (j - (i + 1)) := by
      rw [← List.take_add, show i + 1 + (j - (i + 1)) = j by omega]
    rw [hsplit, List.sum_append]; omega
  have h2 : (a.take i).sum < (a.take (i + 1)).sum := by
    rw [List.take_succ_eq_append_getElem (by omega), List.sum_append, List.sum_singleton]
    have := hpos a[i] (List.getElem_mem _)
    omega
  omega

/-- **Part 3A.1b — Unconditional Nonvanishing of the Sparse-Lag Sum (`T ≠ 0`):**
For ANY positive word `a`, lag `1 ≤ r < a.length`, and `u : ℕ`, if there is at least one mismatch
`cyclicLagSum a r i ≠ u`, then **`sparseLagSum a r u ≠ 0`** (proved via unique lowest `2`-adic
valuation at the first mismatch, since `i ↦ min(P_i + Δ_r(i), P_i + u)` is strictly increasing!). -/
theorem sparse_lag_unconditional_nonvanishing {a : List ℕ} (hpos : ∀ v ∈ a, 1 ≤ v)
    {r : ℕ} (hr1 : 1 ≤ r) (hrK : r < a.length) (u : ℕ)
    (hmis : ∃ i < a.length, cyclicLagSum a r i ≠ u) :
    sparseLagSum a r u ≠ 0 := by
  classical
  set K := a.length
  let f : ℕ → ℕ := fun i => (a.take i).sum + cyclicLagSum a r i
  let g : ℕ → ℕ := fun i => (a.take i).sum + u
  let h : ℕ → ℕ := fun i => min (f i) (g i)
  -- Both f and g are strictly increasing on [0, K), hence h = min f g is strictly increasing!
  have hf_mono : ∀ i j, i < j → j < K → f i < f j := by
    intro i j hij hjK
    dsimp only [f]
    by_cases hi : i + r < K
    · rw [(take_add_cyclicLagSum hrK.le (by omega)).1 hi]
      by_cases hj : j + r < K
      · rw [(take_add_cyclicLagSum hrK.le hjK).1 hj]
        exact sum_take_strictMono hpos (by omega) (by omega)
      · rw [(take_add_cyclicLagSum hrK.le hjK).2 (by omega)]
        have hlt : (a.take (i + r)).sum < (a.take K).sum := sum_take_strictMono hpos hi le_rfl
        rw [List.take_length] at hlt
        omega
    · rw [(take_add_cyclicLagSum hrK.le (by omega)).2 (by omega),
          (take_add_cyclicLagSum hrK.le hjK).2 (by omega)]
      have hlt : (a.take (i + r - a.length)).sum < (a.take (j + r - a.length)).sum :=
        sum_take_strictMono hpos (by omega) (by omega)
      omega
  have hg_mono : ∀ i j, i < j → j < K → g i < g j := by
    intro i j hij hjK
    dsimp only [g]
    have := sum_take_strictMono hpos hij hjK.le
    omega
  have hh_mono : ∀ i j, i < j → j < K → h i < h j := by
    intro i j hij hjK
    dsimp only [h]
    exact lt_min (lt_of_le_of_lt (min_le_left _ _) (hf_mono i j hij hjK))
      (lt_of_le_of_lt (min_le_right _ _) (hg_mono i j hij hjK))
  -- Take the FIRST mismatch i₀
  let i₀ : ℕ := Nat.find hmis
  have hi₀_spec : i₀ < K ∧ cyclicLagSum a r i₀ ≠ u := Nat.find_spec hmis
  have hi₀_min : ∀ i < i₀, cyclicLagSum a r i = u := by
    intro i hi
    by_contra hne
    exact Nat.find_min hmis hi ⟨by omega, hne⟩
  let term : ℕ → ℤ := fun i =>
    (3 : ℤ) ^ (K - 1 - i) * (2 : ℤ) ^ (a.take i).sum * ((2 : ℤ) ^ cyclicLagSum a r i - (2 : ℤ) ^ u)
  -- Show 2^{h i₀ + 1} divides term i for all i ≠ i₀, but does NOT divide term i₀!
  have hterm_eq : ∀ i, term i = (3 : ℤ) ^ (K - 1 - i) * ((2 : ℤ) ^ f i - (2 : ℤ) ^ g i) := by
    intro i; dsimp only [term, f, g]; rw [pow_add, pow_add]; ring
  have hdiv_other : ∀ i ∈ Finset.range K, i ≠ i₀ → (2 : ℤ) ^ (h i₀ + 1) ∣ term i := by
    intro i hi hne
    have hiK := Finset.mem_range.mp hi
    by_cases hlt : i < i₀
    · have heq := hi₀_min i hlt
      dsimp only [term]; rw [heq, sub_self, mul_zero]; exact dvd_zero _
    · have hgt : i₀ < i := by omega
      have hh_ge : h i₀ + 1 ≤ h i := hh_mono i₀ i hgt hiK
      have hf_ge : h i₀ + 1 ≤ f i := le_trans hh_ge (min_le_left _ _)
      have hg_ge : h i₀ + 1 ≤ g i := le_trans hh_ge (min_le_right _ _)
      rw [hterm_eq i]
      exact dvd_mul_of_dvd_right (dvd_sub (pow_dvd_pow 2 hf_ge) (pow_dvd_pow 2 hg_ge)) _
  have hndiv_i0 : ¬ (2 : ℤ) ^ (h i₀ + 1) ∣ term i₀ := by
    rw [hterm_eq i₀]
    have hfg_ne : f i₀ ≠ g i₀ := by dsimp only [f, g]; omega
    -- Write 2^(f i₀) - 2^(g i₀) = 2^(h i₀) * (odd integer)
    have hodd_factor : ∃ oddZ : ℤ, Odd oddZ ∧
        (3 : ℤ) ^ (K - 1 - i₀) * ((2 : ℤ) ^ f i₀ - (2 : ℤ) ^ g i₀) = (2 : ℤ) ^ h i₀ * oddZ := by
      rcases lt_or_gt_of_ne hfg_ne with hlt | hgt
      · have hh_eq : h i₀ = f i₀ := min_eq_left hlt.le
        set d := g i₀ - f i₀
        have hd1 : 1 ≤ d := by omega
        have hsub : (2 : ℤ) ^ f i₀ - (2 : ℤ) ^ g i₀ = (2 : ℤ) ^ f i₀ * (1 - (2 : ℤ) ^ d) := by
          rw [show g i₀ = f i₀ + d by omega, pow_add]; ring
        refine ⟨(3 : ℤ) ^ (K - 1 - i₀) * (1 - (2 : ℤ) ^ d), ?_, by rw [hh_eq, hsub]; ring⟩
        refine ((by decide : Odd (3 : ℤ)).pow).mul ?_
        have h2d : Even ((2 : ℤ) ^ d) := even_two.pow_of_ne_zero (by omega)
        exact odd_one.sub_even h2d
      · have hh_eq : h i₀ = g i₀ := min_eq_right hgt.le
        set d := f i₀ - g i₀
        have hd1 : 1 ≤ d := by omega
        have hsub : (2 : ℤ) ^ f i₀ - (2 : ℤ) ^ g i₀ = (2 : ℤ) ^ g i₀ * ((2 : ℤ) ^ d - 1) := by
          rw [show f i₀ = g i₀ + d by omega, pow_add]; ring
        refine ⟨(3 : ℤ) ^ (K - 1 - i₀) * ((2 : ℤ) ^ d - 1), ?_, by rw [hh_eq, hsub]; ring⟩
        refine ((by decide : Odd (3 : ℤ)).pow).mul ?_
        have h2d : Even ((2 : ℤ) ^ d) := even_two.pow_of_ne_zero (by omega)
        exact h2d.sub_odd odd_one
    obtain ⟨oddZ, hodd, heq⟩ := hodd_factor
    rw [heq, pow_succ]
    intro hd
    have h2dvd : (2 : ℤ) ∣ oddZ := (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ h i₀ ≠ 0)).mp hd
    exact (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2dvd)
  intro hzero
  have hsum_dvd : (2 : ℤ) ^ (h i₀ + 1) ∣ ∑ i ∈ Finset.range K, term i := by
    change (2 : ℤ) ^ (h i₀ + 1) ∣ sparseLagSum a r u
    rw [hzero]; exact dvd_zero _
  have hsplit : ∑ i ∈ Finset.range K, term i =
      term i₀ + ∑ i ∈ (Finset.range K).erase i₀, term i :=
    (Finset.add_sum_erase _ _ (Finset.mem_range.mpr hi₀_spec.1)).symm
  have herase_dvd : (2 : ℤ) ^ (h i₀ + 1) ∣ ∑ i ∈ (Finset.range K).erase i₀, term i :=
    Finset.dvd_sum fun i hi => hdiv_other i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  rw [hsplit] at hsum_dvd
  exact hndiv_i0 ((dvd_add_left herase_dvd).mp hsum_dvd)

/-! ### Part 3A.2 — Coprime Unequal-Power Exact Telescoping & Nonzero Internal-Boundary Sum -/

/-- Unequal-power concatenation `a = B_0^{n_0} ++ B_1^{n_1} ++ ... ++ B_{J-1}^{n_{J-1}}`. -/
def powerWord (B : ℕ → List ℕ) (n : ℕ → ℕ) (J : ℕ) : List ℕ :=
  ((List.range J).map (fun k => (List.replicate (n k) (B k)).flatten)).flatten

/-- Length of the `k`-th power block `B_k^{n_k}`. -/
def powBlockLen (B : ℕ → List ℕ) (n : ℕ → ℕ) (k : ℕ) : ℕ := n k * (B k).length

/-- Sum of the `k`-th power block `B_k^{n_k}`. -/
def powBlockSum (B : ℕ → List ℕ) (n : ℕ → ℕ) (k : ℕ) : ℕ := n k * (B k).sum

/-- Boundary weight `X_k = 3^{∑_{j=k}^{J-1} n_j ℓ_j} · 2^{∑_{j=0}^{k-1} n_j s_j}`. -/
def powWeightX (B : ℕ → List ℕ) (n : ℕ → ℕ) (J k : ℕ) : ℤ :=
  (3 : ℤ) ^ (∑ j ∈ Finset.Ico k J, powBlockLen B n j) *
    (2 : ℤ) ^ (∑ j ∈ Finset.range k, powBlockSum B n j)

/-- Common denominator product `Π = ∏_{j < J} cycD 3 (B j)`. -/
def blockDenomProd (B : ℕ → List ℕ) (J : ℕ) : ℤ :=
  ∏ j ∈ Finset.range J, cycD 3 (B j)

/-- Cleared rational fixed-point numerator `F_k = cycQ 3 (B k) * ∏_{j ≠ k} cycD 3 (B j)`. -/
def clearedBlockFP (B : ℕ → List ℕ) (J k : ℕ) : ℤ :=
  cycQ 3 (B k) * ∏ j ∈ (Finset.range J).erase k, cycD 3 (B j)

/-- Cleared internal-boundary telescoping sum `∑_{k=1}^{J} X_k (F_{k-1} - F_{k mod J})`. -/
def internalBdrySum (B : ℕ → List ℕ) (n : ℕ → ℕ) (J : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 J,
    powWeightX B n J k *
      (clearedBlockFP B J (k - 1) - clearedBlockFP B J (if k = J then 0 else k))

private lemma powerWord_len_sum (B : ℕ → List ℕ) (n : ℕ → ℕ) (J : ℕ) :
    (powerWord B n J).length = ∑ k ∈ Finset.range J, powBlockLen B n k ∧
    (powerWord B n J).sum = ∑ k ∈ Finset.range J, powBlockSum B n k := by
  induction J with
  | zero => simp [powerWord]
  | succ J ih =>
    unfold powerWord at ih ⊢
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton, List.length_append, List.sum_append,
      replicate_flatten_length, replicate_flatten_sum, Finset.sum_range_succ, Finset.sum_range_succ,
      ih.1, ih.2]
    exact ⟨rfl, rfl⟩

private lemma cycD_mul_cycQ_replicate_flatten (B : List ℕ) (m : ℕ) :
    cycD 3 B * cycQ 3 (List.replicate m B).flatten =
      cycQ 3 B * ((2 : ℤ) ^ (m * B.sum) - (3 : ℤ) ^ (m * B.length)) := by
  rw [cycQ_replicate_flatten]
  have hgeom : ∀ (U V : ℤ) (k : ℕ),
      (U - V) * ∑ i ∈ Finset.range k, V ^ (k - 1 - i) * U ^ i = U ^ k - V ^ k := by
    intro U V k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, mul_add]
      have hfactor : ∑ i ∈ Finset.range k, V ^ (k - i) * U ^ i =
          V * ∑ i ∈ Finset.range k, V ^ (k - 1 - i) * U ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        rw [show k - i = (k - 1 - i) + 1 by omega, pow_succ]; ring
      rw [hfactor, ← mul_assoc, mul_comm (U - V) V, mul_assoc, ih, pow_succ, pow_succ]
      ring
  unfold cycD
  calc ((2 : ℤ) ^ B.sum - 3 ^ B.length) *
        (cycQ 3 B * ∑ i ∈ Finset.range m, (3 ^ B.length) ^ (m - 1 - i) * ((2 : ℤ) ^ B.sum) ^ i)
      = cycQ 3 B * (((2 : ℤ) ^ B.sum - 3 ^ B.length) *
          ∑ i ∈ Finset.range m, (3 ^ B.length) ^ (m - 1 - i) * ((2 : ℤ) ^ B.sum) ^ i) := by ring
    _ = cycQ 3 B * (((2 : ℤ) ^ B.sum) ^ m - ((3 : ℤ) ^ B.length) ^ m) := by rw [hgeom]
    _ = cycQ 3 B * ((2 : ℤ) ^ (m * B.sum) - (3 : ℤ) ^ (m * B.length)) := by
        rw [← pow_mul, ← pow_mul, mul_comm B.sum m, mul_comm B.length m]

/-- **Part 3A.2a — Exact Unequal-Power Geometric Telescoping Identity (Cleared Integer Form):**
For ANY blocks `B`, exponents `n`, and `J ≥ 1`:
`blockDenomProd B J * cycQ 3 (powerWord B n J) = cycD 3 (powerWord B n J) * clearedBlockFP B J 0 + internalBdrySum B n J`. -/
theorem unequal_power_telescoping_identity (B : ℕ → List ℕ) (n : ℕ → ℕ) {J : ℕ} (hJ : 1 ≤ J) :
    blockDenomProd B J * cycQ 3 (powerWord B n J) =
      cycD 3 (powerWord B n J) * clearedBlockFP B J 0 + internalBdrySum B n J := by
  -- Step 1: Express cycQ 3 (powerWord B n J) as ∑_{k < J} 3^{K_suf(k+1)} * 2^{S_pref(k)} * cycQ 3 (B_k^{n_k})
  have hQ_decomp : ∀ m ≤ J,
      (3 : ℤ) ^ (∑ j ∈ Finset.Ico m J, powBlockLen B n j) * cycQ 3 (powerWord B n m) =
        ∑ k ∈ Finset.range m,
          (3 : ℤ) ^ (∑ j ∈ Finset.Ico (k + 1) J, powBlockLen B n j) *
            (2 : ℤ) ^ (∑ j ∈ Finset.range k, powBlockSum B n j) *
              cycQ 3 (List.replicate (n k) (B k)).flatten := by
    intro m hm
    induction m with
    | zero => simp [powerWord, cycQ]
    | succ m ih =>
      unfold powerWord
      rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton, cycQ_append, replicate_flatten_length, Finset.sum_range_succ,
        mul_add]
      have hlen_m := (powerWord_len_sum B n m).2
      change (3 : ℤ) ^ (∑ j ∈ Finset.Ico (m + 1) J, powBlockLen B n j) *
            ((3 : ℤ) ^ (n m * (B m).length) * cycQ 3 (powerWord B n m)) +
          (3 : ℤ) ^ (∑ j ∈ Finset.Ico (m + 1) J, powBlockLen B n j) *
            ((2 : ℤ) ^ (powerWord B n m).sum * cycQ 3 (List.replicate (n m) (B m)).flatten) = _
      have hico : ∑ j ∈ Finset.Ico m J, powBlockLen B n j =
          powBlockLen B n m + ∑ j ∈ Finset.Ico (m + 1) J, powBlockLen B n j :=
        Finset.sum_eq_sum_Ico_succ_bot hm _
      rw [← mul_assoc, ← pow_add, add_comm (∑ j ∈ Finset.Ico (m + 1) J, _),
        show n m * (B m).length = powBlockLen B n m from rfl, ← hico, ih (by omega),
        hlen_m]
      ring
  -- Step 2: Multiply by Π = blockDenomProd B J, turning each term into (X_{k+1} - X_k) * F_k
  have hprod_eq : blockDenomProd B J * cycQ 3 (powerWord B n J) =
      ∑ k ∈ Finset.range J, (powWeightX B n J (k + 1) - powWeightX B n J k) * clearedBlockFP B J k := by
    have hfull := hQ_decomp J le_rfl
    simp only [Finset.Ico_self, Finset.sum_empty, pow_zero, one_mul] at hfull
    rw [hfull, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have hsplit_prod : blockDenomProd B J =
        cycD 3 (B k) * ∏ j ∈ (Finset.range J).erase k, cycD 3 (B j) := by
      unfold blockDenomProd
      exact (Finset.mul_prod_erase _ _ hk).symm
    have hXdiff : powWeightX B n J (k + 1) - powWeightX B n J k =
        (3 : ℤ) ^ (∑ j ∈ Finset.Ico (k + 1) J, powBlockLen B n j) *
          (2 : ℤ) ^ (∑ j ∈ Finset.range k, powBlockSum B n j) *
            ((2 : ℤ) ^ (n k * (B k).sum) - (3 : ℤ) ^ (n k * (B k).length)) := by
      unfold powWeightX
      have hico : ∑ j ∈ Finset.Ico k J, powBlockLen B n j =
          powBlockLen B n k + ∑ j ∈ Finset.Ico (k + 1) J, powBlockLen B n j :=
        Finset.sum_eq_sum_Ico_succ_bot hk' _
      rw [Finset.sum_range_succ, hico, pow_add, pow_add]
      unfold powBlockLen powBlockSum
      ring
    rw [hsplit_prod, hXdiff]
    unfold clearedBlockFP
    have hkey := cycD_mul_cycQ_replicate_flatten (B k) (n k)
    calc (cycD 3 (B k) * ∏ j ∈ (Finset.range J).erase k, cycD 3 (B j)) *
          ((3 : ℤ) ^ (∑ j ∈ Finset.Ico (k + 1) J, powBlockLen B n j) *
            (2 : ℤ) ^ (∑ j ∈ Finset.range k, powBlockSum B n j) *
              cycQ 3 (List.replicate (n k) (B k)).flatten)
        = (∏ j ∈ (Finset.range J).erase k, cycD 3 (B j)) *
            ((3 : ℤ) ^ (∑ j ∈ Finset.Ico (k + 1) J, powBlockLen B n j) *
              (2 : ℤ) ^ (∑ j ∈ Finset.range k, powBlockSum B n j)) *
            (cycD 3 (B k) * cycQ 3 (List.replicate (n k) (B k)).flatten) := by ring
      _ = (∏ j ∈ (Finset.range J).erase k, cycD 3 (B j)) *
            ((3 : ℤ) ^ (∑ j ∈ Finset.Ico (k + 1) J, powBlockLen B n j) *
              (2 : ℤ) ^ (∑ j ∈ Finset.range k, powBlockSum B n j)) *
            (cycQ 3 (B k) * ((2 : ℤ) ^ (n k * (B k).sum) - (3 : ℤ) ^ (n k * (B k).length))) := by rw [hkey]
      _ = _ := by ring
  -- Step 3: Pure Abel summation-by-parts identity on ∑_{k < J} (X_{k+1} - X_k) F_k
  have hX0 : powWeightX B n J 0 = (3 : ℤ) ^ (powerWord B n J).length := by
    unfold powWeightX
    rw [(powerWord_len_sum B n J).1, Finset.range_zero, Finset.sum_empty, pow_zero, mul_one]
    have : Finset.Ico 0 J = Finset.range J := by ext x; simp
    rw [this]
  have hXJ : powWeightX B n J J = (2 : ℤ) ^ (powerWord B n J).sum := by
    unfold powWeightX
    rw [(powerWord_len_sum B n J).2, Finset.Ico_self, Finset.sum_empty, pow_zero, one_mul]
  have hD_eq : cycD 3 (powerWord B n J) = powWeightX B n J J - powWeightX B n J 0 := by
    unfold cycD; rw [hX0, hXJ]
  -- Algebraic telescoping: ∑_{k < J} (X_{k+1} - X_k) F_k = (X_J - X_0) F_0 + ∑_{k ∈ Icc 1 J} X_k (F_{k-1} - F_{k mod J})
  have habel : ∀ (X F : ℕ → ℤ) (m : ℕ), 1 ≤ m →
      ∑ k ∈ Finset.range m, (X (k + 1) - X k) * F k =
        (X m - X 0) * F 0 +
          ∑ k ∈ Finset.Icc 1 m, X k * (F (k - 1) - F (if k = m then 0 else k)) := by
    intro X F m hm
    -- Split ∑_{k < m} X (k+1) F k = ∑_{k ∈ Icc 1 m} X k F (k-1)
    have hpos_sum : ∑ k ∈ Finset.range m, X (k + 1) * F k =
        ∑ k ∈ Finset.Icc 1 m, X k * F (k - 1) := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro a _ b _ h; omega
      · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; simp
    -- Split ∑_{k < m} X k F k = X 0 F 0 + ∑_{k ∈ Ico 1 m} X k F k
    have hneg_sum : ∑ k ∈ Finset.range m, X k * F k =
        X 0 * F 0 + ∑ k ∈ Finset.Ico 1 m, X k * F k := by
      have h1 : Finset.range m = insert 0 (Finset.Ico 1 m) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_insert (by simp)]
    have hlast_sum : ∑ k ∈ Finset.Icc 1 m, X k * F (if k = m then 0 else k) =
        X m * F 0 + ∑ k ∈ Finset.Ico 1 m, X k * F k := by
      have h1 : Finset.Icc 1 m = insert m (Finset.Ico 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_insert (by simp)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_Ico.mp hk
      simp only [show k ≠ m by omega, ↓reduceIte]
    calc ∑ k ∈ Finset.range m, (X (k + 1) - X k) * F k
        = (∑ k ∈ Finset.range m, X (k + 1) * F k) - (∑ k ∈ Finset.range m, X k * F k) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = (∑ k ∈ Finset.Icc 1 m, X k * F (k - 1)) - (X 0 * F 0 + ∑ k ∈ Finset.Ico 1 m, X k * F k) := by
            rw [hpos_sum, hneg_sum]
      _ = (X m - X 0) * F 0 +
            ((∑ k ∈ Finset.Icc 1 m, X k * F (k - 1)) -
              (X m * F 0 + ∑ k ∈ Finset.Ico 1 m, X k * F k)) := by ring
      _ = (X m - X 0) * F 0 +
            ((∑ k ∈ Finset.Icc 1 m, X k * F (k - 1)) -
              ∑ k ∈ Finset.Icc 1 m, X k * F (if k = m then 0 else k)) := by rw [← hlast_sum]
      _ = (X m - X 0) * F 0 +
            ∑ k ∈ Finset.Icc 1 m, X k * (F (k - 1) - F (if k = m then 0 else k)) := by
            congr 1; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hprod_eq, hD_eq]
  exact habel (powWeightX B n J) (clearedBlockFP B J) J hJ

private lemma cycQ_odd_of_pos {a : List ℕ} (ha : a ≠ []) (hpos : ∀ v ∈ a, 1 ≤ v) : Odd (cycQ 3 a) := by
  cases a with
  | nil => exact absurd rfl ha
  | cons h t =>
    simp only [cycQ]
    have hh : 1 ≤ h := hpos h List.mem_cons_self
    have h3 : Odd ((3 : ℤ) ^ t.length) := (by decide : Odd (3 : ℤ)).pow
    have h2 : Even ((2 : ℤ) ^ h * cycQ 3 t) := (even_two.pow_of_ne_zero (by omega)).mul_right _
    exact h3.add_even h2

private lemma two_pow_mul_odd_eq {x y : ℕ} {u v : ℤ} (hu : Odd u) (hv : Odd v)
    (heq : (2 : ℤ) ^ x * u = (2 : ℤ) ^ y * v) : x = y ∧ u = v := by
  have hxy : x = y := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2dvd : (2 : ℤ) ^ (x + 1) ∣ (2 : ℤ) ^ x * u := by
        rw [heq]; exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hlt) v
      rw [pow_succ] at h2dvd
      have h2u : (2 : ℤ) ∣ u := (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ x ≠ 0)).mp h2dvd
      exact (Int.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr h2u)
    · have h2dvd : (2 : ℤ) ^ (y + 1) ∣ (2 : ℤ) ^ y * v := by
        rw [← heq]; exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hgt) u
      rw [pow_succ] at h2dvd
      have h2v : (2 : ℤ) ∣ v := (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ y ≠ 0)).mp h2dvd
      exact (Int.not_even_iff_odd.mpr hv) (even_iff_two_dvd.mpr h2v)
  subst hxy
  exact ⟨rfl, mul_left_cancel₀ (by positivity : (2 : ℤ) ^ x ≠ 0) heq⟩

/-- **Part 3A.2b — Unconditional Nonvanishing of the Internal-Boundary Sum under `Nat.Coprime K S`:**
If `a = powerWord B n J` has `J ≥ 1`, positive nonempty blocks `B k`, `n k ≥ 1`, `(B 0).length < a.length`
(e.g. `J ≥ 2`), AND `Nat.Coprime a.length a.sum`, then **`internalBdrySum B n J ≠ 0`**! -/
theorem unequal_power_internal_boundary_nonzero (B : ℕ → List ℕ) (n : ℕ → ℕ) {J : ℕ} (hJ : 1 ≤ J)
    (hB : ∀ k < J, B k ≠ [] ∧ (∀ v ∈ B k, 1 ≤ v) ∧ 1 ≤ n k)
    (hproper : (B 0).length < (powerWord B n J).length)
    (hcop : Nat.Coprime (powerWord B n J).length (powerWord B n J).sum) :
    internalBdrySum B n J ≠ 0 := by
  set a := powerWord B n J
  have ha_pos : ∀ v ∈ a, 1 ≤ v := by
    intro v hv
    dsimp only [a, powerWord] at hv
    rw [List.mem_flatten] at hv
    obtain ⟨l, hl, hvl⟩ := hv
    rw [List.mem_map] at hl
    obtain ⟨k, hk, rfl⟩ := hl
    exact (hB k (List.mem_range.mp hk)).2.1 v (mem_replicate_flatten hvl)
  have ha_ne : a ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hB0_pos : 0 < (B 0).length := List.length_pos_iff.mpr (hB 0 (by omega)).1
  -- Write a = B 0 ++ tail
  have hdecomp : ∃ tail : List ℕ, a = B 0 ++ tail := by
    have hJ1 : J = (J - 1) + 1 := by omega
    have hrange : List.range J = 0 :: (List.range (J - 1)).map (· + 1) := by
      conv_lhs => rw [hJ1]
      rw [List.range_succ_eq_map]
    have hn0 : n 0 = (n 0 - 1) + 1 := by have := (hB 0 (by omega)).2.2; omega
    dsimp only [a, powerWord]
    rw [hrange, List.map_cons, List.flatten_cons, hn0, List.replicate_succ, List.flatten_cons,
      List.append_assoc]
    exact ⟨_, rfl⟩
  obtain ⟨tail, htail⟩ := hdecomp
  intro hzero
  -- From telescoping identity, blockDenomProd B J * Q(a) = D(a) * F_0
  have htel := unequal_power_telescoping_identity B n hJ
  rw [hzero, add_zero] at htel
  -- Cancel ∏_{j ∈ (range J).erase 0} cycD 3 (B j) ≠ 0 (every factor is odd!)
  have hrest_ne : ∏ j ∈ (Finset.range J).erase 0, cycD 3 (B j) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hjJ : j < J := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
    have hodd : Odd (cycD 3 (B j)) := cycD_odd (by decide) (hB j hjJ).1 (hB j hjJ).2.1
    intro h0; rw [h0] at hodd; exact (by decide : ¬ Odd (0 : ℤ)) hodd
  have hfp_eq : cycD 3 (B 0) * cycQ 3 a = cycD 3 a * cycQ 3 (B 0) := by
    have hsplit : blockDenomProd B J = cycD 3 (B 0) * ∏ j ∈ (Finset.range J).erase 0, cycD 3 (B j) := by
      unfold blockDenomProd; exact (Finset.mul_prod_erase _ _ (Finset.mem_range.mpr (by omega))).symm
    rw [hsplit] at htel
    unfold clearedBlockFP at htel
    have hmul : (cycD 3 (B 0) * cycQ 3 a) * ∏ j ∈ (Finset.range J).erase 0, cycD 3 (B j) =
        (cycD 3 a * cycQ 3 (B 0)) * ∏ j ∈ (Finset.range J).erase 0, cycD 3 (B j) := by
      linear_combination htel
    exact mul_right_cancel₀ hrest_ne hmul
  -- Deduce cycQ 3 (a.rotate (B 0).length) = cycQ 3 a!
  have hrot_eq_tail : a.rotate (B 0).length = tail ++ B 0 := by
    rw [htail, List.rotate_append_length_eq]
  have hQ_rot0 : cycQ 3 (a.rotate (B 0).length) = cycQ 3 a := by
    have h1 : (2 : ℤ) ^ (B 0).sum * cycQ 3 (tail ++ B 0) =
        (3 : ℤ) ^ (B 0).length * cycQ 3 a + cycD 3 a * cycQ 3 (B 0) := by
      have hQa : cycQ 3 a = (3 : ℤ) ^ tail.length * cycQ 3 (B 0) + (2 : ℤ) ^ (B 0).sum * cycQ 3 tail := by
        rw [htail, cycQ_append]
      have hQt : cycQ 3 (tail ++ B 0) = (3 : ℤ) ^ (B 0).length * cycQ 3 tail + (2 : ℤ) ^ tail.sum * cycQ 3 (B 0) :=
        cycQ_append 3 tail (B 0)
      have hDa : cycD 3 a = (2 : ℤ) ^ (B 0).sum * (2 : ℤ) ^ tail.sum -
          (3 : ℤ) ^ (B 0).length * (3 : ℤ) ^ tail.length := by
        unfold cycD; rw [htail, List.sum_append, List.length_append, pow_add, pow_add]
      rw [hQt, hQa, hDa]; ring
    rw [← hrot_eq_tail, ← hfp_eq] at h1
    unfold cycD at h1
    have h2 : (2 : ℤ) ^ (B 0).sum * cycQ 3 (a.rotate (B 0).length) = (2 : ℤ) ^ (B 0).sum * cycQ 3 a := by
      linear_combination h1
    exact mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (B 0).sum ≠ 0) h2
  -- By 2-adic valuation step induction, cycQ 3 (a.rotate (m + ℓ₀)) = cycQ 3 (a.rotate m) and letters match!
  set ℓ₀ := (B 0).length
  have hstep_ind : ∀ m : ℕ,
      cycQ 3 (a.rotate (m + ℓ₀)) = cycQ 3 (a.rotate m) := by
    intro m
    induction m with
    | zero => simpa using hQ_rot0
    | succ m ih =>
      obtain ⟨h₁, -, -, hrot₁⟩ := cycQ_rotation_step 3 a ha_ne (m + ℓ₀)
      obtain ⟨h₂, -, -, hrot₂⟩ := cycQ_rotation_step 3 a ha_ne m
      have hne1 : a.rotate (m + ℓ₀ + 1) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
      have hne2 : a.rotate (m + 1) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
      have hpos1 : ∀ v ∈ a.rotate (m + ℓ₀ + 1), 1 ≤ v := fun v hv => ha_pos v (List.mem_rotate.mp hv)
      have hpos2 : ∀ v ∈ a.rotate (m + 1), 1 ≤ v := fun v hv => ha_pos v (List.mem_rotate.mp hv)
      have heq : (2 : ℤ) ^ h₁ * cycQ 3 (a.rotate (m + ℓ₀ + 1)) = (2 : ℤ) ^ h₂ * cycQ 3 (a.rotate (m + 1)) := by
        rw [hrot₁, hrot₂, ih]
      have hres := two_pow_mul_odd_eq (cycQ_odd_of_pos hne1 hpos1) (cycQ_odd_of_pos hne2 hpos2) heq
      rw [show m + 1 + ℓ₀ = m + ℓ₀ + 1 by omega]
      exact hres.2
  -- Deduce a.rotate ℓ₀ = a!
  have hrot_eq : a.rotate ℓ₀ = a := by
    refine List.ext_getElem (List.length_rotate a ℓ₀) fun m hm1 hm2 => ?_
    obtain ⟨h₁, -, hh₁, hrot₁⟩ := cycQ_rotation_step 3 a ha_ne (m + ℓ₀)
    obtain ⟨h₂, -, hh₂, hrot₂⟩ := cycQ_rotation_step 3 a ha_ne m
    have hne1 : a.rotate (m + ℓ₀ + 1) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    have hne2 : a.rotate (m + 1) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    have hpos1 : ∀ v ∈ a.rotate (m + ℓ₀ + 1), 1 ≤ v := fun v hv => ha_pos v (List.mem_rotate.mp hv)
    have hpos2 : ∀ v ∈ a.rotate (m + 1), 1 ≤ v := fun v hv => ha_pos v (List.mem_rotate.mp hv)
    have heq : (2 : ℤ) ^ h₁ * cycQ 3 (a.rotate (m + ℓ₀ + 1)) = (2 : ℤ) ^ h₂ * cycQ 3 (a.rotate (m + 1)) := by
      rw [hrot₁, hrot₂, hstep_ind m]
    have hh_eq : h₁ = h₂ := (two_pow_mul_odd_eq (cycQ_odd_of_pos hne1 hpos1) (cycQ_odd_of_pos hne2 hpos2) heq).1
    have h2_val : h₂ = a[m]'hm2 := hh₂ hm2
    -- Also h₁ = (a.rotate ℓ₀)[m] via List.head?_rotate on (a.rotate ℓ₀).rotate m = a.rotate (m + ℓ₀)!
    have h1_val : h₁ = (a.rotate ℓ₀)[m]'hm1 := by
      have hhead : (a.rotate (m + ℓ₀)).head? = some h₁ := by
        obtain ⟨h', t', hr, -, -, -⟩ : ∃ h' t', a.rotate (m + ℓ₀) = h' :: t' ∧
            a.rotate (m + ℓ₀ + 1) = t' ++ [h'] ∧ h' ∈ a ∧ True := by
          cases hcase : a.rotate (m + ℓ₀) with
          | nil =>
            have := congrArg List.length hcase
            simp only [List.length_rotate, List.length_nil] at this
            exact absurd (List.length_eq_zero_iff.mp this) ha_ne
          | cons h' t' =>
            refine ⟨h', t', rfl, ?_, List.mem_rotate.mp (hcase ▸ List.mem_cons_self), trivial⟩
            rw [← List.rotate_rotate, hcase, List.rotate_cons_succ, List.rotate_zero]
        have hrot' : 2 ^ h' * cycQ 3 (a.rotate (m + ℓ₀ + 1)) = 3 * cycQ 3 (a.rotate (m + ℓ₀)) + cycD 3 a := by
          have h1' := cycQ_rotation_cons 3 h' t'
          rw [← hr, cycD_rotate] at h1'
          have hnext : a.rotate (m + ℓ₀ + 1) = t' ++ [h'] := by
            rw [← List.rotate_rotate, hr, List.rotate_cons_succ, List.rotate_zero]
          rwa [← hnext] at h1'
        have hpow_eq : (2 : ℤ) ^ h₁ * cycQ 3 (a.rotate (m + ℓ₀ + 1)) =
            (2 : ℤ) ^ h' * cycQ 3 (a.rotate (m + ℓ₀ + 1)) := by rw [hrot₁, hrot']
        have hQne : cycQ 3 (a.rotate (m + ℓ₀ + 1)) ≠ 0 := by
          have hodd := cycQ_odd_of_pos hne1 hpos1
          intro h0; rw [h0] at hodd; exact (by decide : ¬ Odd (0 : ℤ)) hodd
        have h2eq : (2 : ℤ) ^ h₁ = (2 : ℤ) ^ h' := mul_right_cancel₀ hQne hpow_eq
        have hh'eq : h₁ = h' := by
          have hnat : (2 : ℕ) ^ h₁ = 2 ^ h' := by exact_mod_cast h2eq
          exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hnat
        rw [hr, hh'eq]; rfl
      have hhead2 : ((a.rotate ℓ₀).rotate m).head? = some ((a.rotate ℓ₀)[m]'hm1) := by
        rw [List.head?_rotate hm1, List.getElem?_eq_getElem hm1]
      rw [List.rotate_rotate, add_comm ℓ₀ m] at hhead2
      exact Option.some.inj (hhead.symm.trans hhead2)
    rw [← h1_val, hh_eq, h2_val]
  exact isPrimitiveWord_of_coprime_length_sum hcop ℓ₀ hB0_pos hproper hrot_eq

/-! ### Part 3B.1 — Exact Cleared `9/8` Innovation Identity & `v_2 = 3 T` Valuation -/

/-- Cleared `ℤ` left-hand side of the `9/8` innovation identity:
`9^T (u_0 + b_0) + ∑_{r=1}^{T-1} 9^{T - r} 8^r (b_r - b_{r-1})`. -/
def nineEighthsInnovLHS (u b : ℕ → ℤ) (T : ℕ) : ℤ :=
  (9 : ℤ) ^ T * (u 0 + b 0) +
    ∑ r ∈ Finset.Ico 1 T, (9 : ℤ) ^ (T - r) * (8 : ℤ) ^ r * (b r - b (r - 1))

/-- **Part 3B.1a — Exact Cleared `ℤ` `9/8` Innovation Identity:**
For any sequences `u, b : ℕ → ℤ` satisfying `8 * u (n + 1) = 9 * u n + b n` for all `n`,
and every `T ≥ 1`:
`9^T (u_0 + b_0) + ∑_{r=1}^{T-1} 9^{T-r} 8^r (b_r - b_{r-1}) = 8^T (u_T + b_{T-1})`. -/
theorem nine_eighths_innovation_cleared_sum_identity (u b : ℕ → ℤ)
    (hrec : ∀ n, 8 * u (n + 1) = 9 * u n + b n) {T : ℕ} (hT : 1 ≤ T) :
    nineEighthsInnovLHS u b T = (8 : ℤ) ^ T * (u T + b (T - 1)) := by
  induction T, hT using Nat.le_induction with
  | base =>
    unfold nineEighthsInnovLHS
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero, pow_one, Nat.sub_self]
    have h0 := hrec 0
    linarith
  | succ T hT ih =>
    unfold nineEighthsInnovLHS at ih ⊢
    rw [Finset.sum_Ico_succ_top hT, Nat.add_sub_cancel]
    have hpull : ∑ r ∈ Finset.Ico 1 T, (9 : ℤ) ^ (T + 1 - r) * (8 : ℤ) ^ r * (b r - b (r - 1)) =
        9 * ∑ r ∈ Finset.Ico 1 T, (9 : ℤ) ^ (T - r) * (8 : ℤ) ^ r * (b r - b (r - 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := Finset.mem_Ico.mp hr
      rw [show T + 1 - r = (T - r) + 1 by omega, pow_succ]; ring
    rw [hpull, show T + 1 - T = 1 by omega, pow_one, pow_succ (9 : ℤ) T]
    have hrecT := hrec T
    have hstep : 9 * ((9 : ℤ) ^ T * (u 0 + b 0) +
        ∑ r ∈ Finset.Ico 1 T, (9 : ℤ) ^ (T - r) * (8 : ℤ) ^ r * (b r - b (r - 1))) =
        9 * ((8 : ℤ) ^ T * (u T + b (T - 1))) := congrArg (9 * ·) ih
    rw [pow_succ (8 : ℤ) T]
    linear_combination hstep - (8 : ℤ) ^ T * hrecT

/-- **Part 3B.1b — Exact `2`-Adic Valuation `v_2(LHS) = 3 T` at Every Innovation Transition `b_T ≠ b_{T-1}`:**
When `b n ∈ {0, 1}` for all `n` and `b T ≠ b (T - 1)` (`T ≥ 1`), `u_T + b_{T-1}` is ODD, so
`2^{3 T} ∣ LHS`, `¬ 2^{3 T + 1} ∣ LHS`, and `multiplicity 2 (LHS).natAbs = 3 * T`! -/
theorem nine_eighths_innovation_exact_two_adic_val (u b : ℕ → ℤ)
    (hrec : ∀ n, 8 * u (n + 1) = 9 * u n + b n)
    (hbin : ∀ n, b n = 0 ∨ b n = 1) {T : ℕ} (hT : 1 ≤ T) (hchange : b T ≠ b (T - 1)) :
    Odd (u T + b (T - 1)) ∧
    (2 : ℤ) ^ (3 * T) ∣ nineEighthsInnovLHS u b T ∧
    ¬ (2 : ℤ) ^ (3 * T + 1) ∣ nineEighthsInnovLHS u b T ∧
    multiplicity 2 (nineEighthsInnovLHS u b T).natAbs = 3 * T := by
  have hodd : Odd (u T + b (T - 1)) := by
    have hrecT := hrec T
    -- 8 * u (T+1) = 9 * u T + b T => u T ≡ b T (mod 2)
    rcases hbin T with hT0 | hT1 <;> rcases hbin (T - 1) with hP0 | hP1
    · exact absurd (hT0.trans hP0.symm) hchange
    · -- b T = 0, b (T-1) = 1 => 9 * u T = 8 * u (T+1) => u T is even => u T + 1 is odd
      rw [hT0, add_zero] at hrecT
      have hu_even : Even (u T) := by
        refine ⟨4 * u (T + 1) - 4 * u T, ?_⟩; linarith
      rw [hP1]; exact hu_even.add_odd odd_one
    · -- b T = 1, b (T-1) = 0 => 9 * u T + 1 = 8 * u (T+1) => u T is odd => u T + 0 is odd
      rw [hT1] at hrecT
      have hu_odd : Odd (u T) := by
        refine ⟨4 * u (T + 1) - 4 * u T - 1, ?_⟩; linarith
      rw [hP0, add_zero]; exact hu_odd
    · exact absurd (hT1.trans hP1.symm) hchange
  have hid := nine_eighths_innovation_cleared_sum_identity u b hrec hT
  have h8 : (8 : ℤ) ^ T = (2 : ℤ) ^ (3 * T) := by
    rw [show (8 : ℤ) = (2 : ℤ) ^ 3 by norm_num, ← pow_mul]
  rw [h8] at hid
  have hdvd : (2 : ℤ) ^ (3 * T) ∣ nineEighthsInnovLHS u b T := ⟨u T + b (T - 1), hid⟩
  have hndvd : ¬ (2 : ℤ) ^ (3 * T + 1) ∣ nineEighthsInnovLHS u b T := by
    rw [hid, pow_succ]
    intro hd
    have h2dvd : (2 : ℤ) ∣ u T + b (T - 1) :=
      (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ (3 * T) ≠ 0)).mp hd
    exact (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2dvd)
  have hpadic : multiplicity 2 (nineEighthsInnovLHS u b T).natAbs = 3 * T := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hnat_eq : (nineEighthsInnovLHS u b T).natAbs = 2 ^ (3 * T) * (u T + b (T - 1)).natAbs := by
      rw [hid, Int.natAbs_mul, Int.natAbs_pow]; norm_num
    have hodd_nat : Odd (u T + b (T - 1)).natAbs := Int.natAbs_odd.mpr hodd
    have hodd_ne : (u T + b (T - 1)).natAbs ≠ 0 := by
      intro h0; rw [h0] at hodd_nat; exact (by decide : ¬ Odd 0) hodd_nat
    have hval_odd : multiplicity 2 (u T + b (T - 1)).natAbs = 0 :=
      multiplicity_eq_zero_of_not_dvd fun hd =>
        (Nat.not_even_iff_odd.mpr hodd_nat) (even_iff_two_dvd.mpr hd)
    rw [hnat_eq, Nat.multiplicity_mul (by positivity) hodd_ne, Nat.multiplicity_prime_pow,
      hval_odd, add_zero]
  exact ⟨hodd, hdvd, hndvd, hpadic⟩

/-! ### Part 3B.2 — Explicit Marker-Delimited Binary-Integer Word `survWord : ℕ → Bool` (`o(T)` Runs, `O(log T)` Max Run, `O((log T)^2)` Max Repeated Substring) -/

/-- Binary bit-length `ℓ_k = ⌊log₂ k⌋ + 1` of a positive integer `k ≥ 1`. -/
def survBitLen (k : ℕ) : ℕ := Nat.log 2 k + 1

/-- Number of alternating runs in block `k ≥ 1`: `1` marker run + `ℓ_k` payload runs. -/
def survBlockRunCount (k : ℕ) : ℕ := 1 + survBitLen k

/-- Cumulative run offset at the start of 0-indexed block `m` (which encodes positive integer `m + 1`). -/
def survBlockRunOffset (m : ℕ) : ℕ := ∑ j ∈ Finset.range m, survBlockRunCount (j + 1)

private lemma survBlockRunOffset_strictMono : StrictMono survBlockRunOffset := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  unfold survBlockRunOffset survBlockRunCount survBitLen
  rw [Finset.sum_range_succ]
  omega

private lemma survBlockRunOffset_ge (m : ℕ) : 2 * m ≤ survBlockRunOffset m := by
  induction m with
  | zero => simp [survBlockRunOffset]
  | succ m ih =>
    unfold survBlockRunOffset at ih ⊢
    rw [Finset.sum_range_succ]
    have hge2 : 2 ≤ survBlockRunCount (m + 1) := by unfold survBlockRunCount survBitLen; omega
    omega

/-- Block index `m` containing run `n` (so `survBlockRunOffset m ≤ n < survBlockRunOffset (m + 1)`). -/
def survRunBlock (n : ℕ) : ℕ :=
  Nat.find (⟨n, by have := survBlockRunOffset_ge (n + 1); omega⟩ : ∃ m, n < survBlockRunOffset (m + 1))

private lemma survRunBlock_spec (n : ℕ) :
    survBlockRunOffset (survRunBlock n) ≤ n ∧ n < survBlockRunOffset (survRunBlock n + 1) := by
  have hlt : n < survBlockRunOffset (survRunBlock n + 1) := Nat.find_spec (p := fun m => n < survBlockRunOffset (m + 1)) _
  refine ⟨?_, hlt⟩
  cases hm : survRunBlock n with
  | zero => simp [survBlockRunOffset]
  | succ k =>
    have hmin := Nat.find_min (p := fun m => n < survBlockRunOffset (m + 1))
      ⟨n, by have := survBlockRunOffset_ge (n + 1); omega⟩ (show k < survRunBlock n by omega)
    omega

private lemma survRunBlock_eq_iff (n m : ℕ) :
    survRunBlock n = m ↔ survBlockRunOffset m ≤ n ∧ n < survBlockRunOffset (m + 1) := by
  constructor
  · rintro rfl; exact survRunBlock_spec n
  · rintro ⟨h1, h2⟩
    have hs := survRunBlock_spec n
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : survBlockRunOffset (survRunBlock n + 1) ≤ survBlockRunOffset m :=
        survBlockRunOffset_strictMono.monotone (by omega)
      omega
    · have : survBlockRunOffset (m + 1) ≤ survBlockRunOffset (survRunBlock n) :=
        survBlockRunOffset_strictMono.monotone (by omega)
      omega

/-- Run length of the `n`-th alternating run in `survWord`:
- `1` at every block marker `n = survBlockRunOffset m`,
- `3 + ℓ_{m+1} + d_i ∈ [4, 4 + ℓ_{m+1}]` for the `i`-th binary bit `d_i` of `m + 1`. -/
def survRunLen (n : ℕ) : ℕ :=
  let m := survRunBlock n
  let r := n - survBlockRunOffset m
  if r = 0 then 1 else 3 + survBitLen (m + 1) + (((m + 1) / 2 ^ (r - 1)) % 2)

private lemma survRunLen_pos (n : ℕ) : 1 ≤ survRunLen n := by
  unfold survRunLen; dsimp only; split_ifs <;> omega

private lemma survRunLen_eq_one_iff (n : ℕ) :
    survRunLen n = 1 ↔ n = survBlockRunOffset (survRunBlock n) := by
  unfold survRunLen survBitLen; dsimp only
  have hge := (survRunBlock_spec n).1
  split_ifs with hr
  · constructor
    · intro _; omega
    · intro _; rfl
  · constructor
    · intro h1; omega
    · intro heq; omega

/-- Starting bit position of the `n`-th run in `survWord`. -/
def survRunStart (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, survRunLen i

private lemma survRunStart_strictMono : StrictMono survRunStart := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  unfold survRunStart
  rw [Finset.sum_range_succ]
  have := survRunLen_pos n
  omega

private lemma survRunStart_ge (n : ℕ) : n ≤ survRunStart n := by
  induction n with
  | zero => simp [survRunStart]
  | succ n ih =>
    unfold survRunStart at ih ⊢
    rw [Finset.sum_range_succ]
    have := survRunLen_pos n
    omega

/-- Run index `n` covering bit position `t` (`survRunStart n ≤ t < survRunStart (n + 1)`). -/
def survPosRun (t : ℕ) : ℕ :=
  Nat.find (⟨t, by have := survRunStart_ge (t + 1); omega⟩ : ∃ n, t < survRunStart (n + 1))

private lemma survPosRun_spec (t : ℕ) :
    survRunStart (survPosRun t) ≤ t ∧ t < survRunStart (survPosRun t + 1) := by
  have hlt : t < survRunStart (survPosRun t + 1) := Nat.find_spec (p := fun n => t < survRunStart (n + 1)) _
  refine ⟨?_, hlt⟩
  cases hn : survPosRun t with
  | zero => simp [survRunStart]
  | succ k =>
    have hmin := Nat.find_min (p := fun n => t < survRunStart (n + 1))
      ⟨t, by have := survRunStart_ge (t + 1); omega⟩ (show k < survPosRun t by omega)
    omega

private lemma survPosRun_eq_iff (t n : ℕ) :
    survPosRun t = n ↔ survRunStart n ≤ t ∧ t < survRunStart (n + 1) := by
  constructor
  · rintro rfl; exact survPosRun_spec t
  · rintro ⟨h1, h2⟩
    have hs := survPosRun_spec t
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : survRunStart (survPosRun t + 1) ≤ survRunStart n :=
        survRunStart_strictMono.monotone (by omega)
      omega
    · have : survRunStart (n + 1) ≤ survRunStart (survPosRun t) :=
        survRunStart_strictMono.monotone (by omega)
      omega

/-- **Explicit Marker-Delimited Binary-Integer Symbolic Survivor `survWord : ℕ → Bool`:**
Alternating Boolean runs with lengths `1, 3 + ℓ_k + d_0, ..., 3 + ℓ_k + d_{ℓ_k - 1}` for `k = 1, 2, 3, ...`. -/
def survWord (t : ℕ) : Bool := decide (survPosRun t % 2 = 1)

/-- Number of maximal constant runs in the prefix `w[0..T)`. -/
def runCount (w : ℕ → Bool) (T : ℕ) : ℕ :=
  if T = 0 then 0 else 1 + ((Finset.range (T - 1)).filter (fun t => w t ≠ w (t + 1))).card

open Classical in
/-- Maximum constant-run length inside `w[0..T)`. -/
noncomputable def maxRunLen (w : ℕ → Bool) (T : ℕ) : ℕ :=
  ((Finset.range (T + 1)).filter (fun L =>
    ∃ p ∈ Finset.range (T + 1), p + L ≤ T ∧ ∀ r ∈ Finset.range L, w (p + r) = w p)).sup
      (fun L : ℕ => L)

open Classical in
/-- Maximum repeated substring length inside `w[0..T)`. -/
noncomputable def maxRepeatedSubstrLen (w : ℕ → Bool) (T : ℕ) : ℕ :=
  ((Finset.range (T + 1)).filter (fun L =>
    ∃ p₁ ∈ Finset.range T, ∃ p₂ ∈ Finset.range T,
      p₁ < p₂ ∧ p₂ + L ≤ T ∧ ∀ r ∈ Finset.range L, w (p₁ + r) = w (p₂ + r))).sup
        (fun L : ℕ => L)

private lemma survWord_change_iff (t : ℕ) :
    survWord t ≠ survWord (t + 1) ↔ survPosRun (t + 1) = survPosRun t + 1 := by
  have hs := survPosRun_spec t
  have hcases : survPosRun (t + 1) = survPosRun t ∨ survPosRun (t + 1) = survPosRun t + 1 := by
    by_cases hlt : t + 1 < survRunStart (survPosRun t + 1)
    · left; exact (survPosRun_eq_iff (t + 1) (survPosRun t)).mpr ⟨by omega, hlt⟩
    · right
      have heq : t + 1 = survRunStart (survPosRun t + 1) := by omega
      have hlen := survRunLen_pos (survPosRun t + 1)
      have hnext : survRunStart (survPosRun t + 1 + 1) = survRunStart (survPosRun t + 1) + survRunLen (survPosRun t + 1) := by
        unfold survRunStart; rw [Finset.sum_range_succ]
      exact (survPosRun_eq_iff (t + 1) (survPosRun t + 1)).mpr ⟨heq.ge, by omega⟩
  unfold survWord
  rcases hcases with hsame | hinc
  · rw [hsame]; simp
  · rw [hinc]; simp only [ne_eq, decide_eq_decide]
    constructor
    · intro _; trivial
    · intro _; omega

private lemma survWord_isolated_iff {t : ℕ} (ht : 1 ≤ t) :
    (survWord (t - 1) ≠ survWord t ∧ survWord t ≠ survWord (t + 1)) ↔
      ∃ m : ℕ, 1 ≤ m ∧ t = survRunStart (survBlockRunOffset m) := by
  have h1 : survWord (t - 1) ≠ survWord t ↔ survPosRun t = survPosRun (t - 1) + 1 := by
    have := survWord_change_iff (t - 1)
    rwa [Nat.sub_add_cancel ht] at this
  have h2 := survWord_change_iff t
  rw [h1, h2]
  constructor
  · rintro ⟨hprev, hnext⟩
    set n := survPosRun t
    have hsn : survRunStart n ≤ t ∧ t < survRunStart (n + 1) := survPosRun_spec t
    have hsp := survPosRun_spec (t - 1)
    have hsn1 := survPosRun_spec (t + 1)
    rw [← hprev] at hsp
    have ht_eq : t = survRunStart n := by omega
    have ht1_eq : t + 1 = survRunStart (n + 1) := by
      rw [hnext] at hsn1
      omega
    have hlen1 : survRunLen n = 1 := by
      have : survRunStart (n + 1) = survRunStart n + survRunLen n := by
        unfold survRunStart; rw [Finset.sum_range_succ]
      omega
    have hn_off : n = survBlockRunOffset (survRunBlock n) := (survRunLen_eq_one_iff n).mp hlen1
    have hm1 : 1 ≤ survRunBlock n := by
      by_contra h0; push Not at h0
      have hm0 : survRunBlock n = 0 := by omega
      rw [hm0] at hn_off
      have hn0 : n = 0 := by simpa [survBlockRunOffset] using hn_off
      rw [hn0] at ht_eq
      simp [survRunStart] at ht_eq
      omega
    exact ⟨survRunBlock n, hm1, ht_eq.trans (congrArg survRunStart hn_off)⟩
  · rintro ⟨m, hm1, rfl⟩
    set n := survBlockRunOffset m
    have hn_pos : 1 ≤ n := by have := survBlockRunOffset_ge m; omega
    have hrb : survRunBlock n = m :=
      (survRunBlock_eq_iff n m).mpr ⟨le_rfl, survBlockRunOffset_strictMono (by omega)⟩
    have hlen1 : survRunLen n = 1 := (survRunLen_eq_one_iff n).mpr (by rw [hrb])
    have hnext_s : survRunStart (n + 1) = survRunStart n + 1 := by
      unfold survRunStart; rw [Finset.sum_range_succ, hlen1]
    have hpos_t : survPosRun (survRunStart n) = n :=
      (survPosRun_eq_iff _ n).mpr ⟨le_rfl, by omega⟩
    have hpos_prev : survPosRun (survRunStart n - 1) = n - 1 := by
      have hsn_sub : survRunStart n = survRunStart (n - 1) + survRunLen (n - 1) := by
        unfold survRunStart
        conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ]
      have hlen_prev := survRunLen_pos (n - 1)
      exact (survPosRun_eq_iff _ (n - 1)).mpr
        ⟨by omega, by rw [Nat.sub_add_cancel hn_pos]; omega⟩
    have hpos_next : survPosRun (survRunStart n + 1) = n + 1 := by
      have hlen_n1 := survRunLen_pos (n + 1)
      have hnext2 : survRunStart (n + 1 + 1) = survRunStart (n + 1) + survRunLen (n + 1) := by
        unfold survRunStart; rw [Finset.sum_range_succ]
      exact (survPosRun_eq_iff _ (n + 1)).mpr ⟨by omega, by omega⟩
    rw [hpos_t, hpos_prev, hpos_next]
    exact ⟨by omega, rfl⟩

private lemma survWord_runCount_eq {T : ℕ} (hT : 1 ≤ T) :
    runCount survWord T = survPosRun (T - 1) + 1 := by
  unfold runCount
  simp only [show T ≠ 0 by omega, ↓reduceIte]
  have hind : ∀ k : ℕ, ((Finset.range k).filter (fun t => survWord t ≠ survWord (t + 1))).card =
      survPosRun k := by
    intro k
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty]
      exact ((survPosRun_eq_iff 0 0).mpr ⟨by simp [survRunStart], by
        unfold survRunStart; rw [Finset.sum_range_one]; exact survRunLen_pos 0⟩).symm
    | succ k ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with hc
      · rw [Finset.card_insert_of_notMem (by simp), ih, (survWord_change_iff k).mp hc]
      · rw [ih]
        have hnot : survPosRun (k + 1) ≠ survPosRun k + 1 := fun h => hc ((survWord_change_iff k).mpr h)
        have hs := survPosRun_spec k
        by_cases hlt : k + 1 < survRunStart (survPosRun k + 1)
        · exact ((survPosRun_eq_iff (k + 1) (survPosRun k)).mpr ⟨by omega, hlt⟩).symm
        · exfalso; apply hnot
          have hnext : survRunStart (survPosRun k + 1 + 1) =
              survRunStart (survPosRun k + 1) + survRunLen (survPosRun k + 1) := by
            unfold survRunStart; rw [Finset.sum_range_succ]
          have := survRunLen_pos (survPosRun k + 1)
          exact (survPosRun_eq_iff (k + 1) (survPosRun k + 1)).mpr ⟨by omega, by omega⟩
  rw [hind (T - 1)]
  omega

/-- Block bit-length `L(m) = ∑_{r < 1 + ℓ_{m+1}} survRunLen (offset m + r)`. -/
private def survBlockBits (m : ℕ) : ℕ :=
  survRunStart (survBlockRunOffset (m + 1)) - survRunStart (survBlockRunOffset m)

private lemma survBlockBits_bounds (m : ℕ) :
    1 + survBitLen (m + 1) * (3 + survBitLen (m + 1)) ≤ survBlockBits m ∧
    survBlockBits m ≤ 1 + survBitLen (m + 1) * (4 + survBitLen (m + 1)) := by
  have hsum : survBlockBits m =
      ∑ i ∈ Finset.Ico (survBlockRunOffset m) (survBlockRunOffset (m + 1)), survRunLen i := by
    unfold survBlockBits survRunStart
    have hle := (survBlockRunOffset_strictMono (show m < m + 1 by omega)).le
    have hsplit := Finset.sum_range_add_sum_Ico survRunLen hle
    omega
  rw [hsum]
  have hoff_step : survBlockRunOffset (m + 1) = survBlockRunOffset m + (1 + survBitLen (m + 1)) := by
    unfold survBlockRunOffset survBlockRunCount; rw [Finset.sum_range_succ]
  have hbij : ∑ i ∈ Finset.Ico (survBlockRunOffset m) (survBlockRunOffset (m + 1)), survRunLen i =
      1 + ∑ r ∈ Finset.range (survBitLen (m + 1)),
        (3 + survBitLen (m + 1) + ((m + 1) / 2 ^ r) % 2) := by
    have h0 : survBlockRunOffset m < survBlockRunOffset (m + 1) := survBlockRunOffset_strictMono (by omega)
    rw [Finset.sum_eq_sum_Ico_succ_bot h0]
    have hfirst : survRunLen (survBlockRunOffset m) = 1 :=
      (survRunLen_eq_one_iff _).mpr (by
        have hrb : survRunBlock (survBlockRunOffset m) = m :=
          (survRunBlock_eq_iff _ m).mpr ⟨le_rfl, h0⟩
        rw [hrb])
    rw [hfirst]
    congr 1
    refine Finset.sum_bij (fun i _ => i - survBlockRunOffset m - 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
    · intro a ha b hb heq; rw [Finset.mem_Ico] at ha hb; omega
    · intro r hr; rw [Finset.mem_range] at hr
      exact ⟨survBlockRunOffset m + 1 + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      have hi' := Finset.mem_Ico.mp hi
      have hrb : survRunBlock i = m := (survRunBlock_eq_iff i m).mpr ⟨by omega, hi'.2⟩
      unfold survRunLen; dsimp only
      rw [hrb]
      simp only [show i - survBlockRunOffset m ≠ 0 by omega, ↓reduceIte]
  rw [hbij]
  constructor
  · have hlo : ∑ _r ∈ Finset.range (survBitLen (m + 1)), (3 + survBitLen (m + 1)) ≤
        ∑ r ∈ Finset.range (survBitLen (m + 1)), (3 + survBitLen (m + 1) + ((m + 1) / 2 ^ r) % 2) :=
      Finset.sum_le_sum fun r _ => by omega
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hlo
    omega
  · have hhi : ∑ r ∈ Finset.range (survBitLen (m + 1)), (3 + survBitLen (m + 1) + ((m + 1) / 2 ^ r) % 2) ≤
        ∑ _r ∈ Finset.range (survBitLen (m + 1)), (4 + survBitLen (m + 1)) :=
      Finset.sum_le_sum fun r _ => by omega
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hhi
    omega

/-- **Part 3B.2a — Sublinear Run Count `runCount survWord T = o(T)`:**
Proves `Tendsto (fun T : ℕ => (runCount survWord T : ℝ) / (T : ℝ)) atTop (nhds 0)`. -/
theorem survWord_runCount_little_o :
    Tendsto (fun T : ℕ => (runCount survWord T : ℝ) / (T : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick K₀ ≥ 1 such that 1 / K₀ < ε / 2; for all blocks m ≥ 2^{K₀}, survBitLen (m + 1) ≥ K₀ + 1
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 / ε)
  set M₀ : ℕ := 2 ^ K₀
  -- For EVERY run n ≥ survBlockRunOffset M₀, let m = survRunBlock n ≥ M₀, so ℓ_{m+1} ≥ K₀ + 1!
  -- Actually even cleaner: in every block m ≥ M₀, run count = 1 + ℓ ≤ (bits in block m) / (K₀ + 1)!
  -- And for ANY run n ≥ N₀ := survBlockRunOffset M₀, sum of survRunLen over [N₀, n] covers ≥ (n - N₀) * (K₀ + 1)?
  -- Careful: markers have length 1, payload runs have length ≥ K₀ + 4!
  -- Specifically, for any block m ≥ M₀, `survBlockRunCount (m + 1) * (K₀ + 1) ≤ survBlockBits m`!
  have hblock_ratio : ∀ m ≥ M₀, (K₀ + 1) * survBlockRunCount (m + 1) ≤ survBlockBits m := by
    intro m hm
    have hlog : K₀ ≤ Nat.log 2 (m + 1) := by
      exact Nat.le_log_of_pow_le (by norm_num) (by dsimp only [M₀] at hm; omega)
    have hℓ : K₀ + 1 ≤ survBitLen (m + 1) := by unfold survBitLen; omega
    have hlo := (survBlockBits_bounds m).1
    unfold survBlockRunCount
    nlinarith
  -- For any T ≥ 1, let n = survPosRun (T - 1), m = survRunBlock n.
  -- If m ≥ M₀:
  --   * Blocks [M₀, m) contribute (m's offset - M₀'s offset) runs and ≥ (K₀+1) * (those runs) bits!
  --   * Partial block m has r = n - offset m runs; the r - 1 payload runs before n each have length ≥ K₀ + 4!
  --   Hence (K₀ + 1) * (n - offset M₀ - 1) ≤ T!
  set N₀ : ℕ := survBlockRunOffset M₀
  have hbound_n : ∀ T ≥ 1, (K₀ + 1) * (runCount survWord T - (N₀ + 3)) ≤ T := by
    intro T hT
    rw [survWord_runCount_eq hT]
    set n := survPosRun (T - 1)
    set m := survRunBlock n
    by_cases hn_le : n + 1 ≤ N₀ + 3
    · have : n + 1 - (N₀ + 3) = 0 := by omega
      rw [this, mul_zero]; exact Nat.zero_le T
    · push Not at hn_le
      have hn_ge_N0 : N₀ ≤ n := by omega
      have hm_ge_M0 : M₀ ≤ m := by
        by_contra hlt; push Not at hlt
        have h1 : survBlockRunOffset (m + 1) ≤ survBlockRunOffset M₀ :=
          survBlockRunOffset_strictMono.monotone (by omega)
        have h2 : n < survBlockRunOffset (m + 1) := (survRunBlock_spec n).2
        omega
      -- Lower bound T ≥ survRunStart n + 1 ≥ (survRunStart (offset m) - survRunStart N₀) + (survRunStart n - survRunStart (offset m))
      have hT_ge : survRunStart n < T := by
        have h1 : survRunStart n ≤ T - 1 := (survPosRun_spec (T - 1)).1
        omega
      have hpart1 : (K₀ + 1) * (survBlockRunOffset m - N₀) ≤ survRunStart (survBlockRunOffset m) := by
        have h1 : survBlockRunOffset m - N₀ = ∑ k ∈ Finset.Ico M₀ m, survBlockRunCount (k + 1) := by
          unfold N₀ survBlockRunOffset
          have := Finset.sum_range_add_sum_Ico (fun j => survBlockRunCount (j + 1)) hm_ge_M0
          omega
        have h2 : ∑ k ∈ Finset.Ico M₀ m, survBlockBits k ≤ survRunStart (survBlockRunOffset m) := by
          have htelesc : ∀ a b : ℕ, a ≤ b →
              ∑ k ∈ Finset.Ico a b, survBlockBits k =
                survRunStart (survBlockRunOffset b) - survRunStart (survBlockRunOffset a) := by
            intro a b hab
            induction b, hab using Nat.le_induction with
            | base => simp
            | succ b hab ih =>
              rw [Finset.sum_Ico_succ_top hab, ih]
              unfold survBlockBits
              have hle1 : survRunStart (survBlockRunOffset a) ≤ survRunStart (survBlockRunOffset b) :=
                survRunStart_strictMono.monotone (survBlockRunOffset_strictMono.monotone hab)
              have hle2 : survRunStart (survBlockRunOffset b) ≤ survRunStart (survBlockRunOffset (b + 1)) :=
                survRunStart_strictMono.monotone (survBlockRunOffset_strictMono.monotone (by omega))
              omega
          rw [htelesc M₀ m hm_ge_M0]; exact Nat.sub_le _ _
        rw [h1, Finset.mul_sum]
        exact le_trans (Finset.sum_le_sum fun k hk => hblock_ratio k (Finset.mem_Ico.mp hk).1) h2
      have hpart2 : (K₀ + 1) * (n - survBlockRunOffset m - 1) ≤
          survRunStart n - survRunStart (survBlockRunOffset m) := by
        set r := n - survBlockRunOffset m
        have hsum_part : survRunStart n - survRunStart (survBlockRunOffset m) =
            ∑ i ∈ Finset.Ico (survBlockRunOffset m) n, survRunLen i := by
          unfold survRunStart
          have h1 := Finset.sum_range_add_sum_Ico survRunLen
            (show survBlockRunOffset m ≤ n from (survRunBlock_spec n).1)
          omega
        rw [hsum_part]
        by_cases hr1 : r ≤ 1
        · have : r - 1 = 0 := by omega
          rw [this, mul_zero]; exact Nat.zero_le _
        · push Not at hr1
          have hsub_ge : ∑ i ∈ Finset.Ico (survBlockRunOffset m + 1) n, (K₀ + 1) ≤
              ∑ i ∈ Finset.Ico (survBlockRunOffset m) n, survRunLen i := by
            have hle_set : Finset.Ico (survBlockRunOffset m + 1) n ⊆ Finset.Ico (survBlockRunOffset m) n :=
              Finset.Ico_subset_Ico_left (by omega)
            calc ∑ i ∈ Finset.Ico (survBlockRunOffset m + 1) n, (K₀ + 1)
                ≤ ∑ i ∈ Finset.Ico (survBlockRunOffset m + 1) n, survRunLen i := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  have hi' := Finset.mem_Ico.mp hi
                  have hrb : survRunBlock i = m := (survRunBlock_eq_iff i m).mpr
                    ⟨by omega, lt_trans hi'.2 (survRunBlock_spec n).2⟩
                  have hlog : K₀ ≤ Nat.log 2 (m + 1) :=
                    Nat.le_log_of_pow_le (by norm_num) (by dsimp only [M₀] at hm_ge_M0; omega)
                  unfold survRunLen survBitLen; dsimp only
                  rw [hrb]
                  simp only [show i - survBlockRunOffset m ≠ 0 by omega, ↓reduceIte]
                  omega
              _ ≤ ∑ i ∈ Finset.Ico (survBlockRunOffset m) n, survRunLen i :=
                  Finset.sum_le_sum_of_subset hle_set
          simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hsub_ge
          have hcard : n - (survBlockRunOffset m + 1) = r - 1 := by omega
          rw [hcard, mul_comm] at hsub_ge
          exact hsub_ge
      have hstart_le : survRunStart (survBlockRunOffset m) ≤ survRunStart n :=
        survRunStart_strictMono.monotone (survRunBlock_spec n).1
      have hN0_le : N₀ ≤ survBlockRunOffset m := survBlockRunOffset_strictMono.monotone hm_ge_M0
      have hcomb : n + 1 - (N₀ + 3) ≤ (survBlockRunOffset m - N₀) + (n - survBlockRunOffset m - 1) := by
        have := (survRunBlock_spec n).1
        omega
      calc (K₀ + 1) * (n + 1 - (N₀ + 3))
          ≤ (K₀ + 1) * ((survBlockRunOffset m - N₀) + (n - survBlockRunOffset m - 1)) :=
            Nat.mul_le_mul_left _ hcomb
        _ = (K₀ + 1) * (survBlockRunOffset m - N₀) + (K₀ + 1) * (n - survBlockRunOffset m - 1) := by ring
        _ ≤ survRunStart (survBlockRunOffset m) + (survRunStart n - survRunStart (survBlockRunOffset m)) :=
            Nat.add_le_add hpart1 hpart2
        _ = survRunStart n := by omega
        _ ≤ T := hT_ge.le
  -- Choose T₀ so (N₀ + 3) / T₀ < ε / 2
  obtain ⟨T₁, hT₁⟩ := exists_nat_gt (2 * ((N₀ + 3 : ℕ) : ℝ) / ε)
  refine ⟨max T₁ 1, fun T hT => ?_⟩
  have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hK0_pos : (0 : ℝ) < ((K₀ + 1 : ℕ) : ℝ) := by positivity
  have h1 : (runCount survWord T : ℝ) ≤ ((N₀ + 3 : ℕ) : ℝ) + (T : ℝ) / ((K₀ + 1 : ℕ) : ℝ) := by
    have hbR : ((K₀ + 1 : ℕ) : ℝ) * ((runCount survWord T - (N₀ + 3) : ℕ) : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast hbound_n T hT1
    have hsub : (runCount survWord T : ℝ) - ((N₀ + 3 : ℕ) : ℝ) ≤ ((runCount survWord T - (N₀ + 3) : ℕ) : ℝ) := by
      by_cases hle : N₀ + 3 ≤ runCount survWord T
      · rw [Nat.cast_sub hle]
      · have : runCount survWord T - (N₀ + 3) = 0 := by omega
        rw [this, Nat.cast_zero]
        have : (runCount survWord T : ℝ) ≤ ((N₀ + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : runCount survWord T ≤ N₀ + 3)
        linarith
    have hdiv : ((runCount survWord T - (N₀ + 3) : ℕ) : ℝ) ≤ (T : ℝ) / ((K₀ + 1 : ℕ) : ℝ) :=
      (le_div_iff₀ hK0_pos).mpr (by linarith)
    linarith
  have hdiv1 : ((N₀ + 3 : ℕ) : ℝ) / (T : ℝ) < ε / 2 := by
    have hT_gt : 2 * ((N₀ + 3 : ℕ) : ℝ) / ε < (T : ℝ) :=
      lt_of_lt_of_le hT₁ (by exact_mod_cast le_trans (le_max_left T₁ 1) hT)
    have h2 : 2 * ((N₀ + 3 : ℕ) : ℝ) < (T : ℝ) * ε := (div_lt_iff₀ hε).mp hT_gt
    rw [div_lt_div_iff₀ hT_pos (by norm_num)]; linarith
  have hdiv2 : 1 / ((K₀ + 1 : ℕ) : ℝ) < ε / 2 := by
    have hK_gt : 2 / ε < ((K₀ + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h2 : 2 < ((K₀ + 1 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp hK_gt
    rw [div_lt_div_iff₀ hK0_pos (by norm_num)]; linarith
  calc (runCount survWord T : ℝ) / (T : ℝ)
      ≤ (((N₀ + 3 : ℕ) : ℝ) + (T : ℝ) / ((K₀ + 1 : ℕ) : ℝ)) / (T : ℝ) :=
        div_le_div_of_nonneg_right h1 hT_pos.le
    _ = ((N₀ + 3 : ℕ) : ℝ) / (T : ℝ) + 1 / ((K₀ + 1 : ℕ) : ℝ) := by
        field_simp [hT_pos.ne', hK0_pos.ne']
    _ < ε / 2 + ε / 2 := add_lt_add hdiv1 hdiv2
    _ = ε := by ring

/-- **Part 3B.2b — Logarithmic Maximum Run Length `maxRunLen survWord T = O(log T)`:** -/
theorem survWord_maxRunLen_O_log :
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ 2, (maxRunLen survWord T : ℝ) ≤ C * Real.log (T : ℝ) := by
  -- Every run touching [0, T) has block index m ≤ T, so survRunLen n ≤ 4 + (Nat.log 2 (T + 1) + 1) = 5 + Nat.log 2 (T + 1).
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨12 / Real.log 2, div_pos (by norm_num) hlog2_pos, fun T hT => ?_⟩
  have hmax_nat : maxRunLen survWord T ≤ 5 + Nat.log 2 (T + 1) := by
    unfold maxRunLen
    refine Finset.sup_le fun L hL => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hL
    obtain ⟨-, p, -, hpL, hconst⟩ := hL
    by_cases hL0 : L = 0
    · omega
    · -- All positions p, ..., p + L - 1 lie in the SAME run n = survPosRun p!
      set n := survPosRun p
      have hsame_run : ∀ r < L, survPosRun (p + r) = n := by
        intro r hr
        induction r with
        | zero => simp [n]
        | succ r ih =>
          have hr_prev := ih (by omega)
          have heq_w : survWord (p + r) = survWord (p + r + 1) := by
            have h1 := hconst r (by omega)
            have h2 := hconst (r + 1) hr
            rw [show p + (r + 1) = p + r + 1 by omega] at h2
            exact h1.trans h2.symm
          have hnc : survPosRun (p + r + 1) ≠ survPosRun (p + r) + 1 :=
            fun h => (survWord_change_iff (p + r)).mpr h heq_w
          have hs := survPosRun_spec (p + r)
          by_cases hlt : p + r + 1 < survRunStart (survPosRun (p + r) + 1)
          · have h1 := (survPosRun_eq_iff (p + r + 1) (survPosRun (p + r))).mpr ⟨by omega, hlt⟩
            rw [show p + (r + 1) = p + r + 1 by omega, h1, hr_prev]
          · exfalso; apply hnc
            have hnext : survRunStart (survPosRun (p + r) + 1 + 1) =
                survRunStart (survPosRun (p + r) + 1) + survRunLen (survPosRun (p + r) + 1) := by
              unfold survRunStart; rw [Finset.sum_range_succ]
            have := survRunLen_pos (survPosRun (p + r) + 1)
            exact (survPosRun_eq_iff (p + r + 1) (survPosRun (p + r) + 1)).mpr ⟨by omega, by omega⟩
      have hlast := hsame_run (L - 1) (by omega)
      have hsn : survRunStart n ≤ p ∧ p < survRunStart (n + 1) := survPosRun_spec p
      have hsn_last := survPosRun_spec (p + (L - 1))
      rw [hlast] at hsn_last
      have hL_le_len : L ≤ survRunLen n := by
        have hstep : survRunStart (n + 1) = survRunStart n + survRunLen n := by
          unfold survRunStart; rw [Finset.sum_range_succ]
        omega
      -- Bound survRunBlock n ≤ T
      have hn_le_T : n ≤ T := by
        have h1 := survRunStart_ge n
        omega
      have hm_le_T : survRunBlock n ≤ T := by
        have h1 := survBlockRunOffset_ge (survRunBlock n)
        have h2 := (survRunBlock_spec n).1
        omega
      have hlen_le : survRunLen n ≤ 5 + Nat.log 2 (survRunBlock n + 1) := by
        unfold survRunLen survBitLen; dsimp only
        split_ifs <;> omega
      have hlog_mono : Nat.log 2 (survRunBlock n + 1) ≤ Nat.log 2 (T + 1) :=
        Nat.log_mono_right (by omega)
      omega
  -- Convert 5 + Nat.log 2 (T + 1) ≤ (12 / log 2) * log T for T ≥ 2
  have hlogT_ge : Real.log 2 ≤ Real.log (T : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hT)
  have hnatlog_le : (Nat.log 2 (T + 1) : ℝ) ≤ Real.log ((T + 1 : ℕ) : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hpow : 2 ^ Nat.log 2 (T + 1) ≤ T + 1 := Nat.pow_log_le_self 2 (by omega)
    have hlog := Real.log_le_log (by positivity) (by exact_mod_cast hpow : ((2 : ℝ) ^ Nat.log 2 (T + 1)) ≤ ((T + 1 : ℕ) : ℝ))
    rwa [Real.log_pow] at hlog
  have hlog_Tp1 : Real.log ((T + 1 : ℕ) : ℝ) ≤ 2 * Real.log (T : ℝ) := by
    have hle : ((T + 1 : ℕ) : ℝ) ≤ (T : ℝ) ^ 2 := by
      have : T + 1 ≤ T * T := by nlinarith
      exact_mod_cast (by simpa [sq] using this : T + 1 ≤ T ^ 2)
    have h1 := Real.log_le_log (by positivity) hle
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  calc (maxRunLen survWord T : ℝ)
      ≤ ((5 + Nat.log 2 (T + 1) : ℕ) : ℝ) := by exact_mod_cast hmax_nat
    _ = 5 + (Nat.log 2 (T + 1) : ℝ) := by push_cast; rfl
    _ ≤ 5 + Real.log ((T + 1 : ℕ) : ℝ) / Real.log 2 := by linarith
    _ ≤ 5 + (2 * Real.log (T : ℝ)) / Real.log 2 := by
        linarith [div_le_div_of_nonneg_right hlog_Tp1 hlog2_pos.le]
    _ ≤ (12 / Real.log 2) * Real.log (T : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos, add_mul]
        have h1 : (5 : ℝ) * Real.log 2 ≤ 5 * Real.log (T : ℝ) := by linarith
        have h2 : (2 * Real.log (T : ℝ)) / Real.log 2 * Real.log 2 = 2 * Real.log (T : ℝ) :=
          div_mul_cancel₀ _ hlog2_pos.ne'
        linarith

private lemma survBlockRuns_injective {m₁ m₂ : ℕ}
    (hlen : survBlockRunOffset (m₁ + 1) - survBlockRunOffset m₁ =
      survBlockRunOffset (m₂ + 1) - survBlockRunOffset m₂)
    (hruns : ∀ r < survBlockRunOffset (m₁ + 1) - survBlockRunOffset m₁,
      survRunLen (survBlockRunOffset m₁ + r) = survRunLen (survBlockRunOffset m₂ + r)) :
    m₁ = m₂ := by
  have hoff : ∀ m, survBlockRunOffset (m + 1) - survBlockRunOffset m = 1 + survBitLen (m + 1) := by
    intro m; unfold survBlockRunOffset survBlockRunCount; rw [Finset.sum_range_succ]; omega
  rw [hoff m₁, hoff m₂] at hlen
  have hℓ_eq : survBitLen (m₁ + 1) = survBitLen (m₂ + 1) := by omega
  -- Every binary bit i < survBitLen (m₁ + 1) of (m₁ + 1) and (m₂ + 1) is equal!
  have hbits : ∀ i < survBitLen (m₁ + 1), ((m₁ + 1) / 2 ^ i) % 2 = ((m₂ + 1) / 2 ^ i) % 2 := by
    intro i hi
    have hr := hruns (i + 1) (by rw [hoff m₁]; omega)
    have hrb1 : survRunBlock (survBlockRunOffset m₁ + (i + 1)) = m₁ :=
      (survRunBlock_eq_iff _ m₁).mpr ⟨by omega, by rw [show survBlockRunOffset (m₁ + 1) =
        survBlockRunOffset m₁ + (1 + survBitLen (m₁ + 1)) by
          unfold survBlockRunOffset survBlockRunCount; rw [Finset.sum_range_succ]]; omega⟩
    have hrb2 : survRunBlock (survBlockRunOffset m₂ + (i + 1)) = m₂ :=
      (survRunBlock_eq_iff _ m₂).mpr ⟨by omega, by rw [show survBlockRunOffset (m₂ + 1) =
        survBlockRunOffset m₂ + (1 + survBitLen (m₂ + 1)) by
          unfold survBlockRunOffset survBlockRunCount; rw [Finset.sum_range_succ]]; omega⟩
    unfold survRunLen at hr
    rw [hrb1, hrb2] at hr
    simp only [Nat.add_sub_cancel_left, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at hr
    omega
  -- Reconstruct any positive n < 2^L from its L binary digits!
  have hrecon : ∀ L a b : ℕ, a < 2 ^ L → b < 2 ^ L →
      (∀ i < L, (a / 2 ^ i) % 2 = (b / 2 ^ i) % 2) → a = b := by
    intro L
    induction L with
    | zero => intro a b ha hb _; simp at ha hb; omega
    | succ L ih =>
      intro a b ha hb hd
      have h0 : a % 2 = b % 2 := by simpa using hd 0 (by omega)
      have hdiv : a / 2 = b / 2 := ih (a / 2) (b / 2) (by rw [pow_succ'] at ha; omega)
        (by rw [pow_succ'] at hb; omega) fun i hi => by
          have := hd (i + 1) (by omega)
          rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
          exact this
      omega
  have ha_lt : m₁ + 1 < 2 ^ survBitLen (m₁ + 1) := Nat.lt_pow_succ_log_self (by norm_num) (m₁ + 1)
  have hb_lt : m₂ + 1 < 2 ^ survBitLen (m₁ + 1) := by
    rw [hℓ_eq]; exact Nat.lt_pow_succ_log_self (by norm_num) (m₂ + 1)
  have hsucc_eq := hrecon (survBitLen (m₁ + 1)) (m₁ + 1) (m₂ + 1) ha_lt hb_lt hbits
  omega

/-- **Part 3B.2c — Polylogarithmic Maximum Repeated Substring Length `maxRepeatedSubstrLen survWord T = O((log T)^2)`:**
Proved unconditionally via marker-delimited block uniqueness: any repeated substring of length
`≥ 3 * max_{m ≤ T} survBlockBits m` must contain an entire interior marker-delimited block `m`,
whose run-length sequence uniquely identifies `m`, forcing the two occurrences to coincide! -/
theorem survWord_maxRepeatedSubstrLen_O_log_sq :
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ 2, (maxRepeatedSubstrLen survWord T : ℝ) ≤ C * (Real.log (T : ℝ)) ^ 2 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨180 / (Real.log 2) ^ 2, div_pos (by norm_num) (by positivity), fun T hT => ?_⟩
  set B : ℕ := 6 * (Nat.log 2 (T + 2) + 1) ^ 2
  have hB_ge : ∀ m ≤ T + 1, survBlockBits m ≤ B := by
    intro m hm
    have hhi := (survBlockBits_bounds m).2
    have hℓ : survBitLen (m + 1) ≤ Nat.log 2 (T + 2) + 1 := by
      unfold survBitLen; have := Nat.log_mono_right (b := 2) (show m + 1 ≤ T + 2 by omega); omega
    have h1 : 1 ≤ Nat.log 2 (T + 2) + 1 := by omega
    dsimp only [B]
    nlinarith
  have hmax_nat : maxRepeatedSubstrLen survWord T ≤ 3 * B := by
    unfold maxRepeatedSubstrLen
    refine Finset.sup_le fun L hL => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hL
    obtain ⟨-, p₁, -, p₂, -, hp_lt, hp2L, hmatch⟩ := hL
    by_contra hbig
    push Not at hbig
    -- Find the FIRST block m ≥ 1 starting strictly after p₁: s_m := survRunStart (offset m) ≥ p₁ + 1
    set m₀ : ℕ := survRunBlock (survPosRun p₁)
    set m : ℕ := m₀ + 1
    have hm1 : 1 ≤ m := by omega
    set s₁ : ℕ := survRunStart (survBlockRunOffset m)
    set s₂ : ℕ := survRunStart (survBlockRunOffset (m + 1))
    -- Bounds: p₁ < s₁ ≤ p₁ + B, s₂ = s₁ + survBlockBits m ≤ p₁ + 2*B, and s₂ + 1 < p₁ + L!
    have hm0_le_T : m₀ ≤ T := by
      have h1 := survBlockRunOffset_ge m₀
      have h2 : survBlockRunOffset m₀ ≤ survPosRun p₁ := (survRunBlock_spec (survPosRun p₁)).1
      have h3 := survRunStart_ge (survPosRun p₁)
      have h4 := (survPosRun_spec p₁).1
      omega
    have hs1_gt_p1 : p₁ < s₁ := by
      have h1 := (survPosRun_spec p₁).2
      have h2 : survPosRun p₁ < survBlockRunOffset m := (survRunBlock_spec (survPosRun p₁)).2
      have h3 : survRunStart (survPosRun p₁ + 1) ≤ s₁ :=
        survRunStart_strictMono.monotone (by omega)
      omega
    have hs1_le : s₁ ≤ p₁ + B := by
      have h0_le : survRunStart (survBlockRunOffset m₀) ≤ p₁ :=
        le_trans (survRunStart_strictMono.monotone (survRunBlock_spec (survPosRun p₁)).1)
          (survPosRun_spec p₁).1
      have hbits0 : survBlockBits m₀ ≤ B := hB_ge m₀ (by omega)
      have : s₁ - survRunStart (survBlockRunOffset m₀) = survBlockBits m₀ := rfl
      omega
    have hs2_le : s₂ ≤ p₁ + 2 * B := by
      have hbits1 : survBlockBits m ≤ B := hB_ge m (by omega)
      have : s₂ - s₁ = survBlockBits m := rfl
      omega
    have hB_pos : 6 ≤ B := by
      dsimp only [B]
      have h1 : 0 < (Nat.log 2 (T + 2) + 1) ^ 2 := by positivity
      omega
    -- Offsets d₁ = s₁ - p₁ ≥ 1 and d₂ = s₂ - p₁ satisfy d₂ + 1 < L
    set d₁ : ℕ := s₁ - p₁
    set d₂ : ℕ := s₂ - p₁
    have hd1_ge1 : 1 ≤ d₁ := by omega
    have hd1_lt_d2 : d₁ < d₂ := by
      have : s₁ < s₂ := survRunStart_strictMono (survBlockRunOffset_strictMono (by omega))
      omega
    have hd2_succ_lt : d₂ + 1 < L := by omega
    -- Both s₁ and s₂ are isolated bits in survWord!
    have hiso_s1 : survWord (s₁ - 1) ≠ survWord s₁ ∧ survWord s₁ ≠ survWord (s₁ + 1) :=
      (survWord_isolated_iff (by omega)).mpr ⟨m, hm1, rfl⟩
    have hiso_s2 : survWord (s₂ - 1) ≠ survWord s₂ ∧ survWord s₂ ≠ survWord (s₂ + 1) :=
      (survWord_isolated_iff (by omega)).mpr ⟨m + 1, by omega, rfl⟩
    -- Transfer isolated-bit property to p₂ + d₁ and p₂ + d₂ via hmatch!
    have hiso_q1 : survWord (p₂ + d₁ - 1) ≠ survWord (p₂ + d₁) ∧
        survWord (p₂ + d₁) ≠ survWord (p₂ + d₁ + 1) := by
      have hm_prev := hmatch (d₁ - 1) (by omega)
      have hm_curr := hmatch d₁ (by omega)
      have hm_next := hmatch (d₁ + 1) (by omega)
      rw [show p₁ + (d₁ - 1) = s₁ - 1 by omega, show p₂ + (d₁ - 1) = p₂ + d₁ - 1 by omega] at hm_prev
      rw [show p₁ + d₁ = s₁ by omega] at hm_curr
      rw [show p₁ + (d₁ + 1) = s₁ + 1 by omega, show p₂ + (d₁ + 1) = p₂ + d₁ + 1 by omega] at hm_next
      rw [← hm_prev, ← hm_curr, ← hm_next]
      exact hiso_s1
    have hiso_q2 : survWord (p₂ + d₂ - 1) ≠ survWord (p₂ + d₂) ∧
        survWord (p₂ + d₂) ≠ survWord (p₂ + d₂ + 1) := by
      have hm_prev := hmatch (d₂ - 1) (by omega)
      have hm_curr := hmatch d₂ (by omega)
      have hm_next := hmatch (d₂ + 1) (by omega)
      rw [show p₁ + (d₂ - 1) = s₂ - 1 by omega, show p₂ + (d₂ - 1) = p₂ + d₂ - 1 by omega] at hm_prev
      rw [show p₁ + d₂ = s₂ by omega] at hm_curr
      rw [show p₁ + (d₂ + 1) = s₂ + 1 by omega, show p₂ + (d₂ + 1) = p₂ + d₂ + 1 by omega] at hm_next
      rw [← hm_prev, ← hm_curr, ← hm_next]
      exact hiso_s2
    obtain ⟨m', hm'1, hq1_eq⟩ := (survWord_isolated_iff (by omega)).mp hiso_q1
    obtain ⟨m'', hm''1, hq2_eq⟩ := (survWord_isolated_iff (by omega)).mp hiso_q2
    -- Show m'' = m' + 1 (because there are NO isolated bits strictly between s₁ and s₂, hence none between p₂+d₁ and p₂+d₂!)
    have hm'_lt : m' < m'' := by
      have : survRunStart (survBlockRunOffset m') < survRunStart (survBlockRunOffset m'') := by omega
      exact survBlockRunOffset_strictMono.lt_iff_lt.mp (survRunStart_strictMono.lt_iff_lt.mp this)
    have hm''_eq : m'' = m' + 1 := by
      by_contra hne
      have hgt : m' + 1 < m'' := by omega
      set s_mid := survRunStart (survBlockRunOffset (m' + 1))
      have hmid_gt : p₂ + d₁ < s_mid := by
        rw [hq1_eq]; exact survRunStart_strictMono (survBlockRunOffset_strictMono (by omega))
      have hmid_lt : s_mid < p₂ + d₂ := by
        rw [hq2_eq]; exact survRunStart_strictMono (survBlockRunOffset_strictMono hgt)
      have hiso_mid : survWord (s_mid - 1) ≠ survWord s_mid ∧ survWord s_mid ≠ survWord (s_mid + 1) :=
        (survWord_isolated_iff (by omega)).mpr ⟨m' + 1, by omega, rfl⟩
      -- Transfer back to p₁ + (s_mid - p₂) ∈ (s₁, s₂)!
      set d_mid := s_mid - p₂
      have hm_prev := hmatch (d_mid - 1) (by omega)
      have hm_curr := hmatch d_mid (by omega)
      have hm_next := hmatch (d_mid + 1) (by omega)
      rw [show p₂ + (d_mid - 1) = s_mid - 1 by omega, show p₁ + (d_mid - 1) = p₁ + d_mid - 1 by omega] at hm_prev
      rw [show p₂ + d_mid = s_mid by omega] at hm_curr
      rw [show p₂ + (d_mid + 1) = s_mid + 1 by omega, show p₁ + (d_mid + 1) = p₁ + d_mid + 1 by omega] at hm_next
      have hiso_p1 : survWord (p₁ + d_mid - 1) ≠ survWord (p₁ + d_mid) ∧
          survWord (p₁ + d_mid) ≠ survWord (p₁ + d_mid + 1) := by
        rw [hm_prev, hm_curr, hm_next]; exact hiso_mid
      obtain ⟨m_bad, -, hbad_eq⟩ := (survWord_isolated_iff (by omega)).mp hiso_p1
      have hlt1 : m < m_bad := survBlockRunOffset_strictMono.lt_iff_lt.mp
        (survRunStart_strictMono.lt_iff_lt.mp (by omega))
      have hlt2 : m_bad < m + 1 := survBlockRunOffset_strictMono.lt_iff_lt.mp
        (survRunStart_strictMono.lt_iff_lt.mp (by omega))
      omega
    -- Now the matched interval [s₁, s₂) ↔ [p₂ + d₁, p₂ + d₂) has the EXACT SAME sequence of transitions,
    -- hence identical run count and identical run lengths!
    have htrans_eq : ∀ u < d₂ - d₁,
        (survWord (s₁ + u) ≠ survWord (s₁ + u + 1)) ↔
        (survWord (p₂ + d₁ + u) ≠ survWord (p₂ + d₁ + u + 1)) := by
      intro u hu
      have h1 := hmatch (d₁ + u) (by omega)
      have h2 := hmatch (d₁ + u + 1) (by omega)
      rw [show p₁ + (d₁ + u) = s₁ + u by omega, show p₂ + (d₁ + u) = p₂ + d₁ + u by omega] at h1
      rw [show p₁ + (d₁ + u + 1) = s₁ + u + 1 by omega, show p₂ + (d₁ + u + 1) = p₂ + d₁ + u + 1 by omega] at h2
      rw [h1, h2]
    -- Show by induction on u ≤ d₂ - d₁ that survPosRun (s₁ + u) - offset m = survPosRun (p₂ + d₁ + u) - offset m'!
    have hpos_shift : ∀ u ≤ d₂ - d₁,
        survPosRun (s₁ + u) - survBlockRunOffset m = survPosRun (p₂ + d₁ + u) - survBlockRunOffset m' := by
      intro u hu
      induction u with
      | zero =>
        simp only [add_zero]
        have h1 : survPosRun s₁ = survBlockRunOffset m :=
          (survPosRun_eq_iff s₁ _).mpr ⟨le_rfl, survRunStart_strictMono (by omega)⟩
        have h2 : survPosRun (p₂ + d₁) = survBlockRunOffset m' := by
          rw [hq1_eq]; exact (survPosRun_eq_iff _ _).mpr ⟨le_rfl, survRunStart_strictMono (by omega)⟩
        rw [h1, h2, Nat.sub_self, Nat.sub_self]
      | succ u ih =>
        have ih' := ih (by omega)
        have h1_ge : survBlockRunOffset m ≤ survPosRun (s₁ + u) := by
          have : survRunStart (survBlockRunOffset m) ≤ s₁ + u := by omega
          by_contra hlt; push Not at hlt
          have hlt' : survRunStart (survPosRun (s₁ + u) + 1) ≤ survRunStart (survBlockRunOffset m) :=
            survRunStart_strictMono.monotone (by omega)
          have := (survPosRun_spec (s₁ + u)).2
          omega
        have h2_ge : survBlockRunOffset m' ≤ survPosRun (p₂ + d₁ + u) := by
          have : survRunStart (survBlockRunOffset m') ≤ p₂ + d₁ + u := by rw [← hq1_eq]; omega
          by_contra hlt; push Not at hlt
          have hlt' : survRunStart (survPosRun (p₂ + d₁ + u) + 1) ≤ survRunStart (survBlockRunOffset m') :=
            survRunStart_strictMono.monotone (by omega)
          have := (survPosRun_spec (p₂ + d₁ + u)).2
          omega
        have hstep_same : ∀ t, survPosRun (t + 1) = survPosRun t ∨ survPosRun (t + 1) = survPosRun t + 1 := by
          intro t
          by_cases hlt : t + 1 < survRunStart (survPosRun t + 1)
          · left; exact (survPosRun_eq_iff (t + 1) (survPosRun t)).mpr ⟨by have := (survPosRun_spec t).1; omega, hlt⟩
          · right
            have hs := survPosRun_spec t
            have hnext : survRunStart (survPosRun t + 1 + 1) =
                survRunStart (survPosRun t + 1) + survRunLen (survPosRun t + 1) := by
              unfold survRunStart; rw [Finset.sum_range_succ]
            have := survRunLen_pos (survPosRun t + 1)
            exact (survPosRun_eq_iff (t + 1) (survPosRun t + 1)).mpr ⟨by omega, by omega⟩
        by_cases hc : survWord (s₁ + u) ≠ survWord (s₁ + u + 1)
        · have hc' := (htrans_eq u (by omega)).mp hc
          have ha1 := (survWord_change_iff (s₁ + u)).mp hc
          have hb1 := (survWord_change_iff (p₂ + d₁ + u)).mp hc'
          rw [show s₁ + (u + 1) = s₁ + u + 1 by omega, show p₂ + d₁ + (u + 1) = p₂ + d₁ + u + 1 by omega,
            ha1, hb1]
          omega
        · have hc' : ¬ (survWord (p₂ + d₁ + u) ≠ survWord (p₂ + d₁ + u + 1)) :=
            fun h => hc ((htrans_eq u (by omega)).mpr h)
          have ha1 : survPosRun (s₁ + u + 1) = survPosRun (s₁ + u) :=
            (hstep_same (s₁ + u)).resolve_right fun h => hc ((survWord_change_iff _).mpr h)
          have hb1 : survPosRun (p₂ + d₁ + u + 1) = survPosRun (p₂ + d₁ + u) :=
            (hstep_same (p₂ + d₁ + u)).resolve_right fun h => hc' ((survWord_change_iff _).mpr h)
          rw [show s₁ + (u + 1) = s₁ + u + 1 by omega, show p₂ + d₁ + (u + 1) = p₂ + d₁ + u + 1 by omega,
            ha1, hb1]
          exact ih'
    -- Evaluating at u = d₂ - d₁ gives equal run counts in blocks m and m'!
    have hrun_count_eq : survBlockRunOffset (m + 1) - survBlockRunOffset m =
        survBlockRunOffset (m' + 1) - survBlockRunOffset m' := by
      have hu := hpos_shift (d₂ - d₁) le_rfl
      rw [show s₁ + (d₂ - d₁) = s₂ by omega, show p₂ + d₁ + (d₂ - d₁) = p₂ + d₂ by omega, hq2_eq, hm''_eq] at hu
      have h1 : survPosRun s₂ = survBlockRunOffset (m + 1) :=
        (survPosRun_eq_iff s₂ _).mpr ⟨le_rfl, survRunStart_strictMono (by omega)⟩
      have h2 : survPosRun (survRunStart (survBlockRunOffset (m' + 1))) = survBlockRunOffset (m' + 1) :=
        (survPosRun_eq_iff _ _).mpr ⟨le_rfl, survRunStart_strictMono (by omega)⟩
      rwa [h1, h2] at hu
    -- And for every r ≤ run count, the relative run start offsets match, so run lengths match!
    have hoff_m_le : survBlockRunOffset m ≤ survBlockRunOffset (m + 1) :=
      survBlockRunOffset_strictMono.monotone (by omega)
    have hoff_m'_le : survBlockRunOffset m' ≤ survBlockRunOffset (m' + 1) :=
      survBlockRunOffset_strictMono.monotone (by omega)
    have hstart_rel : ∀ r ≤ survBlockRunOffset (m + 1) - survBlockRunOffset m,
        survRunStart (survBlockRunOffset m + r) - s₁ =
          survRunStart (survBlockRunOffset m' + r) - (p₂ + d₁) := by
      intro r hr
      set u₁ := survRunStart (survBlockRunOffset m + r) - s₁
      set u₂ := survRunStart (survBlockRunOffset m' + r) - (p₂ + d₁)
      have hu1_le : u₁ ≤ d₂ - d₁ := by
        have hle : survRunStart (survBlockRunOffset m + r) ≤ s₂ :=
          survRunStart_strictMono.monotone (by omega)
        have hge : s₁ ≤ survRunStart (survBlockRunOffset m + r) :=
          survRunStart_strictMono.monotone (by omega)
        omega
      have hu2_le : u₂ ≤ d₂ - d₁ := by
        have hle : survRunStart (survBlockRunOffset m' + r) ≤ p₂ + d₂ := by
          rw [hq2_eq, hm''_eq]; exact survRunStart_strictMono.monotone (by omega)
        have hge : p₂ + d₁ ≤ survRunStart (survBlockRunOffset m' + r) := by
          rw [hq1_eq]; exact survRunStart_strictMono.monotone (by omega)
        omega
      have hpos1 : survPosRun (s₁ + u₁) = survBlockRunOffset m + r := by
        have hge : s₁ ≤ survRunStart (survBlockRunOffset m + r) := survRunStart_strictMono.monotone (by omega)
        rw [show s₁ + u₁ = survRunStart (survBlockRunOffset m + r) by omega]
        exact (survPosRun_eq_iff _ _).mpr ⟨le_rfl, survRunStart_strictMono (by omega)⟩
      have hpos2 : survPosRun (p₂ + d₁ + u₂) = survBlockRunOffset m' + r := by
        have hge : p₂ + d₁ ≤ survRunStart (survBlockRunOffset m' + r) := by
          rw [hq1_eq]; exact survRunStart_strictMono.monotone (by omega)
        rw [show p₂ + d₁ + u₂ = survRunStart (survBlockRunOffset m' + r) by omega]
        exact (survPosRun_eq_iff _ _).mpr ⟨le_rfl, survRunStart_strictMono (by omega)⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- u₁ < u₂ => p₂ + d₁ + u₁ < survRunStart (offset m' + r), so survPosRun (p₂ + d₁ + u₁) < offset m' + r!
        have hs_shift := hpos_shift u₁ hu1_le
        rw [hpos1, Nat.add_sub_cancel_left] at hs_shift
        have hlt_pos : p₂ + d₁ + u₁ < survRunStart (survBlockRunOffset m' + r) := by
          have hge : p₂ + d₁ ≤ survRunStart (survBlockRunOffset m' + r) := by
            rw [hq1_eq]; exact survRunStart_strictMono.monotone (by omega)
          omega
        have hspec := (survPosRun_spec (p₂ + d₁ + u₁)).1
        have hlt_run : survPosRun (p₂ + d₁ + u₁) < survBlockRunOffset m' + r := by
          by_contra hge'; push Not at hge'
          have := survRunStart_strictMono.monotone hge'
          omega
        have hge_run : survBlockRunOffset m' ≤ survPosRun (p₂ + d₁ + u₁) := by
          by_contra hlt'; push Not at hlt'
          have h1 : survRunStart (survPosRun (p₂ + d₁ + u₁) + 1) ≤ survRunStart (survBlockRunOffset m') :=
            survRunStart_strictMono.monotone (by omega)
          have h2 := (survPosRun_spec (p₂ + d₁ + u₁)).2
          omega
        omega
      · -- u₂ < u₁ => s₁ + u₂ < survRunStart (offset m + r), contradiction!
        have hs_shift := hpos_shift u₂ hu2_le
        rw [hpos2, Nat.add_sub_cancel_left] at hs_shift
        have hlt_pos : s₁ + u₂ < survRunStart (survBlockRunOffset m + r) := by
          have hge : s₁ ≤ survRunStart (survBlockRunOffset m + r) := survRunStart_strictMono.monotone (by omega)
          omega
        have hspec := (survPosRun_spec (s₁ + u₂)).1
        have hlt_run : survPosRun (s₁ + u₂) < survBlockRunOffset m + r := by
          by_contra hge'; push Not at hge'
          have := survRunStart_strictMono.monotone hge'
          omega
        have hge_run : survBlockRunOffset m ≤ survPosRun (s₁ + u₂) := by
          by_contra hlt'; push Not at hlt'
          have h1 : survRunStart (survPosRun (s₁ + u₂) + 1) ≤ survRunStart (survBlockRunOffset m) :=
            survRunStart_strictMono.monotone (by omega)
          have h2 := (survPosRun_spec (s₁ + u₂)).2
          omega
        omega
    have hruns_eq : ∀ r < survBlockRunOffset (m + 1) - survBlockRunOffset m,
        survRunLen (survBlockRunOffset m + r) = survRunLen (survBlockRunOffset m' + r) := by
      intro r hr
      have h1 := hstart_rel r hr.le
      have h2 := hstart_rel (r + 1) hr
      have ha_step : survRunStart (survBlockRunOffset m + r + 1) =
          survRunStart (survBlockRunOffset m + r) + survRunLen (survBlockRunOffset m + r) := by
        unfold survRunStart; rw [Finset.sum_range_succ]
      have hb_step : survRunStart (survBlockRunOffset m' + r + 1) =
          survRunStart (survBlockRunOffset m' + r) + survRunLen (survBlockRunOffset m' + r) := by
        unfold survRunStart; rw [Finset.sum_range_succ]
      have ha_ge : s₁ ≤ survRunStart (survBlockRunOffset m + r) := survRunStart_strictMono.monotone (by omega)
      have hb_ge : p₂ + d₁ ≤ survRunStart (survBlockRunOffset m' + r) := by
        rw [hq1_eq]; exact survRunStart_strictMono.monotone (by omega)
      rw [show survBlockRunOffset m + (r + 1) = survBlockRunOffset m + r + 1 by omega,
          show survBlockRunOffset m' + (r + 1) = survBlockRunOffset m' + r + 1 by omega,
          ha_step, hb_step] at h2
      omega
    -- By injectivity of block run-length encoding, m = m', hence s₁ = p₂ + d₁, hence p₁ = p₂!
    have hm_eq : m = m' := survBlockRuns_injective hrun_count_eq hruns_eq
    rw [← hm_eq] at hq1_eq
    have : p₂ + d₁ = s₁ := hq1_eq
    omega
  -- Convert 3 * B = 18 * (Nat.log 2 (T + 2) + 1)^2 ≤ (180 / (log 2)^2) * (log T)^2 for T ≥ 2
  have hlogT_ge : Real.log 2 ≤ Real.log (T : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hT)
  have hnatlog_le : (Nat.log 2 (T + 2) : ℝ) ≤ Real.log ((T + 2 : ℕ) : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hpow : 2 ^ Nat.log 2 (T + 2) ≤ T + 2 := Nat.pow_log_le_self 2 (by omega)
    have hlog := Real.log_le_log (by positivity)
      (by exact_mod_cast hpow : ((2 : ℝ) ^ Nat.log 2 (T + 2)) ≤ ((T + 2 : ℕ) : ℝ))
    rwa [Real.log_pow] at hlog
  have hlog_Tp2 : Real.log ((T + 2 : ℕ) : ℝ) ≤ 2 * Real.log (T : ℝ) := by
    have hle : ((T + 2 : ℕ) : ℝ) ≤ (T : ℝ) ^ 2 := by
      have : T + 2 ≤ T * T := by nlinarith
      exact_mod_cast (by simpa [sq] using this : T + 2 ≤ T ^ 2)
    have h1 := Real.log_le_log (by positivity) hle
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hinner : ((Nat.log 2 (T + 2) + 1 : ℕ) : ℝ) ≤ 3 * Real.log (T : ℝ) / Real.log 2 := by
    push_cast
    have h1 : (1 : ℝ) ≤ Real.log (T : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlogT_ge
    have h2 : Real.log ((T + 2 : ℕ) : ℝ) / Real.log 2 ≤ 2 * Real.log (T : ℝ) / Real.log 2 :=
      div_le_div_of_nonneg_right hlog_Tp2 hlog2_pos.le
    have h3 : 2 * Real.log (T : ℝ) / Real.log 2 + Real.log (T : ℝ) / Real.log 2 =
        3 * Real.log (T : ℝ) / Real.log 2 := by ring
    linarith
  have hsq : (((Nat.log 2 (T + 2) + 1 : ℕ) : ℝ)) ^ 2 ≤ (3 * Real.log (T : ℝ) / Real.log 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hinner 2
  calc (maxRepeatedSubstrLen survWord T : ℝ)
      ≤ ((3 * B : ℕ) : ℝ) := by exact_mod_cast hmax_nat
    _ = 18 * (((Nat.log 2 (T + 2) + 1 : ℕ) : ℝ)) ^ 2 := by dsimp only [B]; push_cast; ring
    _ ≤ 18 * (3 * Real.log (T : ℝ) / Real.log 2) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = 162 / (Real.log 2) ^ 2 * (Real.log (T : ℝ)) ^ 2 := by ring
    _ ≤ 180 / (Real.log 2) ^ 2 * (Real.log (T : ℝ)) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

end Pillar3CoprimeAndNineEighthsAlgebra

end Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra

/-! ## Soundness Axiom Audit (Every Public Theorem & Lemma) -/

#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.rotProjLen_eq_rotProj
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.cycQ_append
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.cycQ_replicate_one
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.cycQ_replicate_two
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.cycQ_ones_twos_mod_eq
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.intact_switch_rotProj_eq
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.isPrimitiveWord_of_unique_letter
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.isPrimitiveWord_of_coprime_length_sum
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.isStrictRaney_prepend_ones_twos
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.stern_brocot_log23_unimodular
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.coprime_shift_exists
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.coprime_ceiling_corridor_prepend_lift
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.test29_orders_and_seed_properties
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.test29_all_68_rotations_marginal_ambiguity
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.test29_infinite_coprime_ceiling_ambiguity
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.exists_prime_dvd_two_pow_sub_three_exact_five
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.test29_unbounded_binary_semiprime_ambiguity
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.high_order_joint_rotation_rigidity
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.rotProjLen_eq_of_eq_zero_and_two_pow_eq
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.test30_coprime_514_joint_vector_counterexample
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.sparse_lag_exact_identity
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.sparse_lag_unconditional_nonvanishing
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.unequal_power_telescoping_identity
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.unequal_power_internal_boundary_nonzero
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.nine_eighths_innovation_cleared_sum_identity
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.nine_eighths_innovation_exact_two_adic_val
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.survWord_runCount_little_o
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.survWord_maxRunLen_O_log
#print axioms Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.survWord_maxRepeatedSubstrLen_O_log_sq
