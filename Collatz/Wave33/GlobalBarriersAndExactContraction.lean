import Collatz.Wave4.RewritingAndTiles
import Collatz.Theory.ValuationsAndOrders
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Wave 33B — Global Barriers, Automatic Rewriting No-Go & Exact Contraction

This module formally proves three non-incremental global structural theorems in Lean 4
with zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and targeted imports:

1. **Pillar 1 — Universal Synchronously Automatic Rewriting No-Go (`∀ b ≥ 2`, all 11 rules):**
   For every integer base `b ≥ 2` and every rule tag `tag : Fin 11` of the repository's 11-rule
   mixed-radix Collatz string rewriting system (`Collatz.Wave4.RewritingAndTiles.Matrices.TaggedStep`),
   there is NO synchronously automatic well-founded relation `R` (under either left-padded
   units-aligned or right-padded MSD-aligned encoding) orienting all canonical marked segments
   firing `tag` (`no_synchronous_automatic_wf_collatz_srs`), together with the certified explicit
   `466019 → 6377291` full 11-rule coverage witness (`marked_witness_466019_6377291`).

2. **Pillar 2 — Exact Sign-Sensitive Weighted Variation Contraction, Hilbert Defect Valuation
   Parity, All-`r` Reciprocal Cycle Identity & `3n + 5` `187`-Cycle Countermodel:**
   - Exact Koopman variation identity `weighted_variation_koopman_exact`:
     `W(U_σ F) = (1/4) W(F) + M_σ(F)` and uniform contraction bound
     `weighted_variation_contraction_uniform_bound`.
   - Exact Hilbert defect valuation parity `hilbert_defect_valuation_parity`:
     `v_p(D^2 + rad(D) C^2) = min (2 v_p(D)) (1 + 2 v_p(C))`, giving exact divisibility
     characterizations via valuation parity (`dvd_iff_forall_even_hilbert_defect`) and global
     quadratic residue products (`dvd_iff_forall_coprime_jacobi_hilbert_defect`).
   - Exact all-`r` reciprocal cycle identity (`cycle_reciprocal_power_identity`), strictly
     increasing pointwise domination (`cycle_increasing_domination`), and the explicit `3n + 5`
     `187`-cycle global Jacobi-zero countermodel (`cycle187_countermodel`).

3. **Pillar 3 — Critical Second-Moment Lower Bound & Transported `3`-Adic Singularities of `p_k`:**
   - Exact sign reflection symmetry `ternary_transfer_sign_reflection`: `p_k^+(y) = p_k^-(-y)`.
   - Critical second-moment lower bound `ternary_transfer_second_moment_lower`:
     `(1 / 3^(k+1)) ∑ y, (p_k y)^2 ≥ 2/3 + k/8` for all `k`.
   - Infinitely many pairwise distinct transported `3`-adic singularities
     `q_j = -1 + (1/2) (3/2)^j mod 3^(k+1)` satisfying `p_k(q_j) ≥ (1/2) (3/2)^k`
     (`transported_minus_one_singularity_lower`, `transported_singularities_pairwise_distinct`).
-/

namespace Collatz.Wave33.GlobalBarriersAndExactContraction

open scoped BigOperators

/-! =========================================================================
    PILLAR 1: UNIVERSAL SYNCHRONOUSLY AUTOMATIC REWRITING NO-GO
              (`∀ b ≥ 2`, ALL 11 RULES, BOTH PADDING CONVENTIONS)
    ========================================================================= -/

section Pillar1BaseB

/-- A base-`b` MSB-first digit list is canonically valid iff it is nonempty and has a nonzero
leading digit. -/
def ValidMSB (b : ℕ) : List (Fin b) → Prop
  | [] => False
  | d :: _ => d.1 ≠ 0

/-- Evaluate an MSB-first list of base-`b` digits as a natural number. -/
def evalMSB (b : ℕ) : List (Fin b) → ℕ :=
  List.foldl (fun acc d => acc * b + d.1) 0

private lemma evalMSB_foldl_shift (b : ℕ) (acc : ℕ) (w : List (Fin b)) :
    w.foldl (fun a d => a * b + d.1) acc = acc * b ^ w.length + evalMSB b w := by
  induction w generalizing acc with
  | nil => simp [evalMSB]
  | cons d w ih =>
    simp only [List.foldl_cons, evalMSB, List.length_cons]
    rw [ih (acc * b + d.1), ih (0 * b + d.1)]
    rw [pow_succ']
    ring

private lemma evalMSB_append (b : ℕ) (u v : List (Fin b)) :
    evalMSB b (u ++ v) = evalMSB b u * b ^ v.length + evalMSB b v := by
  unfold evalMSB
  rw [List.foldl_append]
  exact evalMSB_foldl_shift b (evalMSB b u) v

private lemma evalMSB_cons (b : ℕ) (d : Fin b) (w : List (Fin b)) :
    evalMSB b (d :: w) = d.1 * b ^ w.length + evalMSB b w := by
  have := evalMSB_append b [d] w
  simpa [evalMSB] using this

private lemma evalMSB_lt (b : ℕ) (w : List (Fin b)) : evalMSB b w < b ^ w.length := by
  induction w with
  | nil => simp [evalMSB]
  | cons d w ih =>
    rw [evalMSB_cons, List.length_cons, pow_succ']
    have hd : d.1 + 1 ≤ b := d.2
    have hmul : (d.1 + 1) * b ^ w.length ≤ b * b ^ w.length := Nat.mul_le_mul_right _ hd
    linarith

private lemma evalMSB_ge_of_valid {b : ℕ} {w : List (Fin b)} (hw : ValidMSB b w) :
    b ^ (w.length - 1) ≤ evalMSB b w := by
  cases w with
  | nil => exact False.elim hw
  | cons d w =>
    simp only [ValidMSB] at hw
    rw [evalMSB_cons, List.length_cons, Nat.add_sub_cancel]
    have h1 : 1 ≤ d.1 := Nat.pos_of_ne_zero hw
    have hmul : 1 * b ^ w.length ≤ d.1 * b ^ w.length := Nat.mul_le_mul_right _ h1
    omega

private lemma evalMSB_pos_of_valid {b : ℕ} (hb : 2 ≤ b) {w : List (Fin b)} (hw : ValidMSB b w) :
    0 < evalMSB b w := by
  have hge := evalMSB_ge_of_valid hw
  have hpos : 0 < b ^ (w.length - 1) := Nat.pow_pos (by omega)
  omega

/-- Canonical MSB-first base-`b` representation of `n : ℕ` (`repMSB b hb 0 = []`). -/
def repMSB (b : ℕ) (hb : 2 ≤ b) (n : ℕ) : List (Fin b) :=
  if h0 : n = 0 then []
  else repMSB b hb (n / b) ++ [⟨n % b, Nat.mod_lt n (by omega)⟩]
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega)

private lemma evalMSB_repMSB (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    evalMSB b (repMSB b hb n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold repMSB
    split_ifs with h0
    · subst h0; simp [evalMSB]
    · rw [evalMSB_append]
      have hlt : n / b < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega)
      rw [ih (n / b) hlt]
      simp only [List.length_singleton, pow_one, evalMSB, List.foldl_cons, List.foldl_nil,
        zero_mul, zero_add]
      have := Nat.div_add_mod n b
      have hcomm : n / b * b = b * (n / b) := mul_comm _ _
      omega

private lemma validMSB_append {b : ℕ} {u v : List (Fin b)} (hu : ValidMSB b u) :
    ValidMSB b (u ++ v) := by
  cases u with
  | nil => exact False.elim hu
  | cons d u => exact hu

private lemma validMSB_repMSB (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (hn : 0 < n) :
    ValidMSB b (repMSB b hb n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold repMSB
    have h0 : n ≠ 0 := by omega
    simp only [h0, ↓reduceDIte]
    by_cases hq : n / b = 0
    · have hmod : n % b ≠ 0 := by
        have hdm := Nat.div_add_mod n b
        rw [hq, mul_zero, zero_add] at hdm
        omega
      have hnil : repMSB b hb (n / b) = [] := by rw [hq]; unfold repMSB; simp
      rw [hnil, List.nil_append]
      exact hmod
    · exact validMSB_append (ih (n / b) (Nat.div_lt_self hn (by omega)) (Nat.pos_of_ne_zero hq))

private lemma repMSB_evalMSB (b : ℕ) (hb : 2 ≤ b) :
    ∀ {w : List (Fin b)}, ValidMSB b w → repMSB b hb (evalMSB b w) = w := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro hw; exact False.elim hw
  | append_singleton u d ih =>
    intro hw
    have hpos : 0 < evalMSB b (u ++ [d]) := evalMSB_pos_of_valid hb hw
    have hev : evalMSB b (u ++ [d]) = evalMSB b u * b + d.1 := by
      rw [evalMSB_append]; simp [evalMSB]
    unfold repMSB
    simp only [hpos.ne', ↓reduceDIte]
    have hdiv : (evalMSB b u * b + d.1) / b = evalMSB b u := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt d.2, add_zero]
    have hmod : (evalMSB b u * b + d.1) % b = d.1 := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt d.2]
    rw [hev, hdiv]
    have hfin : (⟨(evalMSB b u * b + d.1) % b, Nat.mod_lt _ (by omega)⟩ : Fin b) = d := by
      ext; exact hmod
    rw [hfin]
    congr 1
    cases u with
    | nil =>
      simp only [evalMSB, List.foldl_nil]
      unfold repMSB; simp
    | cons a u' =>
      exact ih hw

/-- Fixed-width zero-padded MSB-first base-`b` encoding of `n < b^E`. -/
def repFixed (b : ℕ) (hb : 2 ≤ b) : ℕ → ℕ → List (Fin b)
  | 0, _ => []
  | E + 1, n => repFixed b hb E (n / b) ++ [⟨n % b, Nat.mod_lt n (by omega)⟩]

private lemma repFixed_length (b : ℕ) (hb : 2 ≤ b) (E n : ℕ) :
    (repFixed b hb E n).length = E := by
  induction E generalizing n with
  | zero => simp [repFixed]
  | succ E ih => simp [repFixed, ih]

private lemma evalMSB_repFixed (b : ℕ) (hb : 2 ≤ b) (E n : ℕ) (hn : n < b ^ E) :
    evalMSB b (repFixed b hb E n) = n := by
  induction E generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    have : n = 0 := by omega
    subst this; simp [repFixed, evalMSB]
  | succ E ih =>
    simp only [repFixed]
    rw [evalMSB_append]
    have hdiv_lt : n / b < b ^ E := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa [pow_succ] using hn
    rw [ih (n / b) hdiv_lt]
    simp only [List.length_singleton, pow_one, evalMSB, List.foldl_cons, List.foldl_nil,
      zero_mul, zero_add]
    have := Nat.div_add_mod n b
    have hcomm : n / b * b = b * (n / b) := mul_comm _ _
    omega

private lemma repMSB_prefix_of_interval {b : ℕ} (hb : 2 ≤ b) {V : List (Fin b)}
    (hV : ValidMSB b V) {E y : ℕ}
    (hlo : evalMSB b V * b ^ E ≤ y) (hhi : y < (evalMSB b V + 1) * b ^ E) :
    ∃ s : List (Fin b), s.length = E ∧ repMSB b hb y = V ++ s := by
  have hrem_lt : y - evalMSB b V * b ^ E < b ^ E := by
    have : (evalMSB b V + 1) * b ^ E = evalMSB b V * b ^ E + b ^ E := by ring
    omega
  refine ⟨repFixed b hb E (y - evalMSB b V * b ^ E), repFixed_length b hb E _, ?_⟩
  have hev : evalMSB b (V ++ repFixed b hb E (y - evalMSB b V * b ^ E)) = y := by
    rw [evalMSB_append, repFixed_length, evalMSB_repFixed b hb E _ hrem_lt]
    omega
  have hrep := repMSB_evalMSB b hb (validMSB_append (v := repFixed b hb E (y - evalMSB b V * b ^ E)) hV)
  rwa [hev] at hrep

private lemma repMSB_suffix_of_mod {b : ℕ} (hb : 2 ≤ b) {w : List (Fin b)} {y : ℕ}
    (hy : b ^ w.length ≤ y) (hmod : y % b ^ w.length = evalMSB b w) :
    ∃ pref : List (Fin b), ValidMSB b pref ∧ repMSB b hb y = pref ++ w := by
  have hq_pos : 0 < y / b ^ w.length := Nat.div_pos hy (Nat.pow_pos (by omega))
  refine ⟨repMSB b hb (y / b ^ w.length), validMSB_repMSB b hb hq_pos, ?_⟩
  have hev : evalMSB b (repMSB b hb (y / b ^ w.length) ++ w) = y := by
    rw [evalMSB_append, evalMSB_repMSB, ← hmod, mul_comm]
    exact Nat.div_add_mod y (b ^ w.length)
  have hrep := repMSB_evalMSB b hb (validMSB_append (v := w) (validMSB_repMSB b hb hq_pos))
  rwa [hev] at hrep

end Pillar1BaseB

section Pillar1Automata

/-- Padding convention for synchronous two-tape finite automata on base-`b` representations:
`.left` pads the shorter representation on the left (aligning least-significant digits,
equivalently right-padded LSB-first); `.right` pads on the right (aligning most-significant digits). -/
inductive PaddingSide where
  | left
  | right
  deriving DecidableEq, Repr

/-- Pad two lists to equal length on `side` with `none` and zip them into digit pairs. -/
def padPairWord (side : PaddingSide) {α : Type*} (u v : List α) :
    List (Option α × Option α) :=
  let m := max u.length v.length
  let pu := match side with
    | .left => List.replicate (m - u.length) none ++ u.map some
    | .right => u.map some ++ List.replicate (m - u.length) none
  let pv := match side with
    | .left => List.replicate (m - v.length) none ++ v.map some
    | .right => v.map some ++ List.replicate (m - v.length) none
  List.zip pu pv

/-- Deterministic finite automaton reading padded base-`b` digit pairs. -/
structure SyncPairDFA (b : ℕ) where
  Q : Type
  [finQ : Fintype Q]
  [decQ : DecidableEq Q]
  init : Q
  step : Q → Option (Fin b) × Option (Fin b) → Q
  accept : Q → Prop

attribute [instance] SyncPairDFA.finQ SyncPairDFA.decQ

/-- Run a `SyncPairDFA` on a paired word. -/
def SyncPairDFA.run {b : ℕ} (A : SyncPairDFA b) :
    A.Q → List (Option (Fin b) × Option (Fin b)) → A.Q :=
  List.foldl A.step

/-- A binary relation on `ℕ` is synchronously automatic under `side` in base `b` if a
`SyncPairDFA b` accepts precisely the padded pairs `(repMSB x, repMSB y)` with `R x y`. -/
def SynchronouslyAutomaticSide (side : PaddingSide) (b : ℕ) (hb : 2 ≤ b)
    (R : ℕ → ℕ → Prop) : Prop :=
  ∃ A : SyncPairDFA b, ∀ x y : ℕ,
    R x y ↔ A.accept (A.run A.init (padPairWord side (repMSB b hb x) (repMSB b hb y)))

/-- A relation `R` on `ℕ` is synchronously automatic in base `b ≥ 2` if it is recognized by a
finite automaton on padded base-`b` digit pairs under either padding convention. -/
def SynchronouslyAutomatic (b : ℕ) (hb : 2 ≤ b) (R : ℕ → ℕ → Prop) : Prop :=
  SynchronouslyAutomaticSide .left b hb R ∨ SynchronouslyAutomaticSide .right b hb R

/-- Richness of a set of natural numbers in base `b`: contains a valid prefix `p` followed by
an arbitrary middle word `w` with a bounded-length completion `q` (`|q| ≤ B`). -/
def Rich (b : ℕ) (_hb : 2 ≤ b) (D : ℕ → Prop) : Prop :=
  ∃ p : List (Fin b), ∃ B : ℕ, ValidMSB b p ∧
    ∀ w : List (Fin b), ∃ q : List (Fin b), q.length ≤ B ∧ D (evalMSB b (p ++ w ++ q))

theorem rich_top (b : ℕ) (hb : 2 ≤ b) : Rich b hb (fun _ => True) :=
  ⟨[⟨1, by omega⟩], 0, by simp [ValidMSB], fun _ => ⟨[], le_refl 0, trivial⟩⟩

/-- **Abstract Richness Well-Foundedness Obstruction (Moonshot #5, Section 6 Module B):**
If a predicate `P` holds of the universal set and is pumped into successor sets `R x` from any
set satisfying `P`, then `R` cannot be well-founded. -/
theorem no_wf_of_rich
    (R : ℕ → ℕ → Prop)
    (P : (ℕ → Prop) → Prop)
    (top : P (fun _ => True))
    (pump : ∀ D, P D → ∃ x, D x ∧ P (R x)) :
    ¬ WellFounded (fun y x => R x y) := by
  intro wf
  obtain ⟨x, _, hx⟩ := pump _ top
  refine wf.induction (C := fun t => ¬ P (R t)) x ?_ hx
  intro t ih ht
  obtain ⟨y, hty, hy⟩ := pump _ ht
  exact ih y hty hy

/-- Right-tape transition (first tape padded with `none`). -/
def SyncPairDFA.stepR {b : ℕ} (A : SyncPairDFA b) (s : A.Q) (d : Fin b) : A.Q :=
  A.step s (none, some d)

/-- Run a `SyncPairDFA` along right-tape-only transitions. -/
def SyncPairDFA.runR {b : ℕ} (A : SyncPairDFA b) (s : A.Q) (w : List (Fin b)) : A.Q :=
  w.foldl A.stepR s

private lemma SyncPairDFA.runR_append {b : ℕ} (A : SyncPairDFA b) (s : A.Q)
    (u v : List (Fin b)) : A.runR s (u ++ v) = A.runR (A.runR s u) v := by
  simp [SyncPairDFA.runR, List.foldl_append]

private lemma SyncPairDFA.run_append {b : ℕ} (A : SyncPairDFA b) (s : A.Q)
    (u v : List (Option (Fin b) × Option (Fin b))) :
    A.run s (u ++ v) = A.run (A.run s u) v := by
  simp [SyncPairDFA.run, List.foldl_append]

private lemma SyncPairDFA.run_none_some {b : ℕ} (A : SyncPairDFA b) (s : A.Q)
    (w : List (Fin b)) :
    A.run s (List.zip (List.replicate w.length none) (w.map some)) = A.runR s w := by
  induction w generalizing s with
  | nil => simp [SyncPairDFA.run, SyncPairDFA.runR]
  | cons d w ih =>
    simp [SyncPairDFA.run, SyncPairDFA.runR, SyncPairDFA.stepR, List.replicate_succ]
    exact ih (A.step s (none, some d))

/-- Every finite digit word occurs as a factor of some right-tape path from `s` to `t`. -/
def SyncPairDFA.AllFactors {b : ℕ} (A : SyncPairDFA b) (s t : A.Q) : Prop :=
  ∀ u : List (Fin b), ∃ α β : List (Fin b), A.runR s (α ++ u ++ β) = t

/-- Every `SyncPairDFA` admits a single universal word `U` forcing `AllFactors s t` whenever
`U` occurs as a factor of any right-tape path from `s` to `t`. -/
theorem syncPairDFA_exists_universal_word {b : ℕ} (A : SyncPairDFA b) :
    ∃ U : List (Fin b), ∀ s t : A.Q, ∀ α β : List (Fin b),
      A.runR s (α ++ U ++ β) = t → A.AllFactors s t := by
  classical
  let omitWord : A.Q × A.Q → List (Fin b) := fun p =>
    if h : ¬ A.AllFactors p.1 p.2 then
      Classical.choose (not_forall.mp h)
    else []
  have homit : ∀ s t : A.Q, ¬ A.AllFactors s t →
      ∀ α β : List (Fin b), A.runR s (α ++ omitWord (s, t) ++ β) ≠ t := by
    intro s t hnot α β hrun
    have hspec : ¬ ∃ α' β', A.runR s (α' ++ Classical.choose (not_forall.mp hnot) ++ β') = t :=
      Classical.choose_spec (not_forall.mp hnot)
    have heq : omitWord (s, t) = Classical.choose (not_forall.mp hnot) := by
      simp [omitWord, hnot]
    rw [heq] at hrun
    exact hspec ⟨α, β, hrun⟩
  -- Concatenate `omitWord p` over the finite list `(Finset.univ : Finset (A.Q × A.Q)).toList`.
  let pairs : List (A.Q × A.Q) := (Finset.univ : Finset (A.Q × A.Q)).toList
  let U : List (Fin b) := (pairs.map omitWord).flatten
  refine ⟨U, fun s t α β hrun => ?_⟩
  by_contra hnot
  have hmem : (s, t) ∈ pairs := Finset.mem_toList.mpr (Finset.mem_univ (s, t))
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
  have hU_split : ∃ u₁ u₂ : List (Fin b), U = u₁ ++ omitWord (s, t) ++ u₂ := by
    refine ⟨(l₁.map omitWord).flatten, (l₂.map omitWord).flatten, ?_⟩
    simp [U, hl]
  obtain ⟨u₁, u₂, hU⟩ := hU_split
  rw [hU] at hrun
  have hrun' : A.runR s ((α ++ u₁) ++ omitWord (s, t) ++ (u₂ ++ β)) = t := by
    simpa [List.append_assoc] using hrun
  exact homit s t hnot (α ++ u₁) (u₂ ++ β) hrun'

private lemma syncPairDFA_shortest_path {b : ℕ} (A : SyncPairDFA b) (q t : A.Q)
    (hreach : ∃ β : List (Fin b), A.runR q β = t) :
    ∃ β : List (Fin b), β.length ≤ Fintype.card A.Q ∧ A.runR q β = t := by
  obtain ⟨β, hβ⟩ := hreach
  generalize hn : β.length = n
  induction n using Nat.strongRecOn generalizing β with
  | ind n ih =>
    by_cases hle : n ≤ Fintype.card A.Q
    · exact ⟨β, hn ▸ hle, hβ⟩
    · -- Pigeonhole on the `n + 1 > card Q` prefix states
      let f : Fin (n + 1) → A.Q := fun i => A.runR q (β.take i.1)
      have hcard : Fintype.card A.Q < Fintype.card (Fin (n + 1)) := by
        simp; omega
      obtain ⟨i₁, i₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hpair : ∃ a c : ℕ, a < c ∧ c ≤ n ∧ A.runR q (β.take a) = A.runR q (β.take c) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact ⟨i₁.1, i₂.1, hlt, Nat.le_of_lt_succ i₂.2, hfeq⟩
        · exact ⟨i₂.1, i₁.1, hgt, Nat.le_of_lt_succ i₁.2, hfeq.symm⟩
      obtain ⟨a, c, hac, hcn, hstate⟩ := hpair
      let β' : List (Fin b) := β.take a ++ β.drop c
      have hlen' : β'.length < n := by
        simp only [β', List.length_append, List.length_take, List.length_drop, hn]
        omega
      have hrun' : A.runR q β' = t := by
        rw [show β' = β.take a ++ β.drop c from rfl, SyncPairDFA.runR_append, hstate,
            ← SyncPairDFA.runR_append, List.take_append_drop]
        exact hβ
      exact ih β'.length hlen' β' hrun' rfl

private lemma syncPairDFA_allFactors_rich {b : ℕ} (A : SyncPairDFA b) {s t : A.Q}
    (hall : A.AllFactors s t) :
    ∃ α : List (Fin b), ∀ w : List (Fin b),
      ∃ β : List (Fin b), β.length ≤ Fintype.card A.Q ∧ A.runR s (α ++ w ++ β) = t := by
  classical
  let Live : Finset A.Q :=
    Finset.univ.filter (fun q => (∃ α, A.runR s α = q) ∧ (∃ β, A.runR q β = t))
  have hmem_live : ∀ q, q ∈ Live ↔ (∃ α, A.runR s α = q) ∧ (∃ β, A.runR q β = t) := by
    intro q; simp [Live]
  -- Step 1: Some live state q* stays in Live under every continuation w
  have hex_stable : ∃ q ∈ Live, ∀ w : List (Fin b), A.runR q w ∈ Live := by
    by_contra hno
    push Not at hno
    -- By induction on S.card, any S ⊆ Live can be killed simultaneously by one word W
    have hkill : ∀ (k : ℕ) (S : Finset A.Q), S.card = k → S ⊆ Live →
        ∃ W : List (Fin b), ∀ q ∈ S, A.runR q W ∉ Live := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro S hcard hsub
        rcases Finset.eq_empty_or_nonempty S with rfl | ⟨q₀, hq₀⟩
        · exact ⟨[], fun _ h => False.elim (Finset.notMem_empty _ h)⟩
        · obtain ⟨w₁, hw₁⟩ := hno q₀ (hsub hq₀)
          let S' : Finset A.Q := (S.image (fun q => A.runR q w₁)).filter (· ∈ Live)
          have hS'_sub : S' ⊆ Live := fun q hq => (Finset.mem_filter.mp hq).2
          have hS'_lt : S'.card < k := by
            have hmem_img : A.runR q₀ w₁ ∈ S.image (fun q => A.runR q w₁) :=
              Finset.mem_image_of_mem _ hq₀
            have hnot_mem : A.runR q₀ w₁ ∉ S' := by
              intro hm; exact hw₁ (Finset.mem_filter.mp hm).2
            have hssub : S' ⊂ S.image (fun q => A.runR q w₁) :=
              Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.filter_subset _ _, fun heq => hnot_mem (heq ▸ hmem_img)⟩
            calc S'.card < (S.image (fun q => A.runR q w₁)).card := Finset.card_lt_card hssub
              _ ≤ S.card := Finset.card_image_le
              _ = k := hcard
          obtain ⟨w₂, hw₂⟩ := ih S'.card hS'_lt S' rfl hS'_sub
          refine ⟨w₁ ++ w₂, fun q hq => ?_⟩
          rw [SyncPairDFA.runR_append]
          by_cases h1 : A.runR q w₁ ∈ Live
          · exact hw₂ (A.runR q w₁)
              (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hq, h1⟩)
          · -- Once outside Live from a reachable state, can never re-enter Live
            intro h2
            have hreach_q : ∃ α, A.runR s α = q := ((hmem_live q).mp (hsub hq)).1
            obtain ⟨α, hα⟩ := hreach_q
            obtain ⟨_, β, hβ⟩ := (hmem_live _).mp h2
            apply h1
            rw [hmem_live]
            refine ⟨⟨α ++ w₁, by rw [SyncPairDFA.runR_append, hα]⟩,
                    ⟨w₂ ++ β, by rw [SyncPairDFA.runR_append, hβ]⟩⟩
    obtain ⟨W, hW⟩ := hkill Live.card Live rfl (Finset.Subset.refl _)
    obtain ⟨α, β, hrun⟩ := hall W
    have hq_live : A.runR s α ∈ Live := by
      rw [hmem_live]
      exact ⟨⟨α, rfl⟩, ⟨W ++ β, by simpa [SyncPairDFA.runR_append, List.append_assoc] using hrun⟩⟩
    have hqW_live : A.runR (A.runR s α) W ∈ Live := by
      rw [hmem_live]
      refine ⟨⟨α ++ W, by rw [SyncPairDFA.runR_append]⟩,
              ⟨β, by simpa [SyncPairDFA.runR_append, List.append_assoc] using hrun⟩⟩
    exact hW (A.runR s α) hq_live hqW_live
  obtain ⟨q, hq_live, hq_stable⟩ := hex_stable
  obtain ⟨⟨α, hα⟩, _⟩ := (hmem_live q).mp hq_live
  refine ⟨α, fun w => ?_⟩
  have hreach : ∃ β, A.runR (A.runR q w) β = t := ((hmem_live _).mp (hq_stable w)).2
  obtain ⟨β, hβ_len, hβ_run⟩ := syncPairDFA_shortest_path A (A.runR q w) t hreach
  refine ⟨β, hβ_len, ?_⟩
  simpa [SyncPairDFA.runR_append, hα, List.append_assoc] using hβ_run

private lemma padPairWord_left_of_ge {α : Type*} (u v₁ v₂ : List α)
    (hlen : v₂.length = u.length) :
    padPairWord .left u (v₁ ++ v₂) =
      List.zip (List.replicate v₁.length none) (v₁.map some) ++
        List.zip (u.map some) (v₂.map some) := by
  unfold padPairWord
  have hmax : max u.length (v₁ ++ v₂).length = v₁.length + u.length := by
    simp [List.length_append, hlen]
  have hsub1 : max u.length (v₁ ++ v₂).length - u.length = v₁.length := by omega
  have hsub2 : max u.length (v₁ ++ v₂).length - (v₁ ++ v₂).length = 0 := by
    simp [List.length_append, hlen]
  simp only [hsub1, hsub2, List.replicate_zero, List.nil_append, List.map_append]
  exact List.zip_append (by simp)

private lemma padPairWord_right_of_ge {α : Type*} (u v₁ v₂ : List α)
    (hlen : v₁.length = u.length) :
    padPairWord .right u (v₁ ++ v₂) =
      List.zip (u.map some) (v₁.map some) ++
        List.zip (List.replicate v₂.length none) (v₂.map some) := by
  unfold padPairWord
  have hmax : max u.length (v₁ ++ v₂).length = u.length + v₂.length := by
    simp [List.length_append, hlen]
  have hsub1 : max u.length (v₁ ++ v₂).length - u.length = v₂.length := by omega
  have hsub2 : max u.length (v₁ ++ v₂).length - (v₁ ++ v₂).length = 0 := by
    simp [List.length_append, hlen]
  simp only [hsub1, hsub2, List.replicate_zero, List.append_nil, List.map_append]
  exact List.zip_append (by simp [hlen])

/-- **Finite-Automaton Richness Pumping Lemma (Left Padding):**
If `A` accepts `(x, y)` under left padding and `repMSB y = d :: α ++ U ++ β ++ s_low`
with `d ≠ 0`, `|s_low| = |repMSB x|`, and `U` the universal word of `A`, then the successor set
of `x` is `Rich b hb`. -/
theorem syncPairDFA_rich_left {b : ℕ} (hb : 2 ≤ b) (A : SyncPairDFA b)
    (U : List (Fin b))
    (hU : ∀ s t α β, A.runR s (α ++ U ++ β) = t → A.AllFactors s t)
    {x y : ℕ} (hacc : A.accept (A.run A.init (padPairWord .left (repMSB b hb x) (repMSB b hb y))))
    {d : Fin b} (hd : d.1 ≠ 0) {α β s_low : List (Fin b)}
    (hs_len : s_low.length = (repMSB b hb x).length)
    (hy_rep : repMSB b hb y = (d :: (α ++ U ++ β)) ++ s_low) :
    Rich b hb (fun z =>
      A.accept (A.run A.init (padPairWord .left (repMSB b hb x) (repMSB b hb z)))) := by
  rw [hy_rep, padPairWord_left_of_ge _ _ _ hs_len, SyncPairDFA.run_append,
      SyncPairDFA.run_none_some] at hacc
  set s₁ : A.Q := A.stepR A.init d
  set t₁ : A.Q := A.runR s₁ (α ++ U ++ β)
  have hrun_eq : A.runR A.init (d :: (α ++ U ++ β)) = t₁ := by
    simp [SyncPairDFA.runR, s₁, t₁]
  rw [hrun_eq] at hacc
  have hall : A.AllFactors s₁ t₁ := hU s₁ t₁ α β rfl
  obtain ⟨α0, hα0⟩ := syncPairDFA_allFactors_rich A hall
  refine ⟨d :: α0, Fintype.card A.Q + (repMSB b hb x).length, hd, fun w => ?_⟩
  obtain ⟨q', hq'_len, hq'_run⟩ := hα0 w
  refine ⟨q' ++ s_low, by simp [List.length_append, hs_len]; omega, ?_⟩
  have hvalid : ValidMSB b ((d :: α0) ++ w ++ (q' ++ s_low)) := by
    simpa [ValidMSB, List.cons_append] using hd
  dsimp only
  rw [repMSB_evalMSB b hb hvalid]
  have hsplit : (d :: α0) ++ w ++ (q' ++ s_low) = (d :: (α0 ++ w ++ q')) ++ s_low := by
    simp [List.append_assoc]
  rw [hsplit, padPairWord_left_of_ge _ _ _ hs_len, SyncPairDFA.run_append,
      SyncPairDFA.run_none_some]
  have hrun' : A.runR A.init (d :: (α0 ++ w ++ q')) = t₁ := by
    change A.runR s₁ (α0 ++ w ++ q') = t₁
    exact hq'_run
  rwa [hrun']

/-- **Finite-Automaton Richness Pumping Lemma (Right Padding):**
If `A` accepts `(x, y)` under right padding and `repMSB y = p_high ++ (α ++ U ++ β)`
with `|p_high| = |repMSB x|`, `ValidMSB b p_high`, and `U` the universal word of `A`, then the
successor set of `x` is `Rich b hb`. -/
theorem syncPairDFA_rich_right {b : ℕ} (hb : 2 ≤ b) (A : SyncPairDFA b)
    (U : List (Fin b))
    (hU : ∀ s t α β, A.runR s (α ++ U ++ β) = t → A.AllFactors s t)
    {x y : ℕ} (hacc : A.accept (A.run A.init (padPairWord .right (repMSB b hb x) (repMSB b hb y))))
    {p_high α β : List (Fin b)}
    (hp_valid : ValidMSB b p_high) (hp_len : p_high.length = (repMSB b hb x).length)
    (hy_rep : repMSB b hb y = p_high ++ (α ++ U ++ β)) :
    Rich b hb (fun z =>
      A.accept (A.run A.init (padPairWord .right (repMSB b hb x) (repMSB b hb z)))) := by
  rw [hy_rep, padPairWord_right_of_ge _ _ _ hp_len, SyncPairDFA.run_append,
      SyncPairDFA.run_none_some] at hacc
  set s₁ : A.Q := A.run A.init (List.zip ((repMSB b hb x).map some) (p_high.map some))
  set t₁ : A.Q := A.runR s₁ (α ++ U ++ β)
  have hall : A.AllFactors s₁ t₁ := hU s₁ t₁ α β rfl
  obtain ⟨α0, hα0⟩ := syncPairDFA_allFactors_rich A hall
  refine ⟨p_high ++ α0, Fintype.card A.Q, validMSB_append hp_valid, fun w => ?_⟩
  obtain ⟨q, hq_len, hq_run⟩ := hα0 w
  refine ⟨q, hq_len, ?_⟩
  have hvalid : ValidMSB b ((p_high ++ α0) ++ w ++ q) :=
    validMSB_append (validMSB_append (validMSB_append hp_valid))
  dsimp only
  rw [repMSB_evalMSB b hb hvalid]
  have hsplit : (p_high ++ α0) ++ w ++ q = p_high ++ (α0 ++ w ++ q) := by
    simp [List.append_assoc]
  rw [hsplit, padPairWord_right_of_ge _ _ _ hp_len, SyncPairDFA.run_append,
      SyncPairDFA.run_none_some]
  change A.accept (A.runR s₁ (α0 ++ w ++ q))
  rwa [hq_run]

end Pillar1Automata

section Pillar1SRS

open Collatz.Wave1.AdelicSpectral (T trajectory)
open Collatz.Wave2.Rewriting
open Collatz.Wave2.Rewriting.Digit
open Collatz.Wave4.RewritingAndTiles.Matrices

/-- Canonical all-binary mixed-radix word representing `n ≥ 1` (LSB-first, leading `1` implicit). -/
def canonWord (n : ℕ) : Word :=
  if h : n ≤ 1 then []
  else bin ⟨n % 2, Nat.mod_lt n (by decide)⟩ :: canonWord (n / 2)
termination_by n
decreasing_by omega

/-- Predicate asserting a mixed-radix word consists purely of binary digits. -/
def AllBin : Word → Prop
  | [] => True
  | bin _ :: w => AllBin w
  | ter _ :: _ => False

private lemma allBin_canonWord (n : ℕ) : AllBin (canonWord n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold canonWord
    split_ifs with h
    · trivial
    · exact ih (n / 2) (by omega)

private lemma value_canonWord {n : ℕ} (hn : 0 < n) : value (canonWord n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold canonWord
    split_ifs with h
    · have : n = 1 := by omega
      subst this; rfl
    · simp only [value]
      rw [ih (n / 2) (by omega) (by omega)]
      omega

private lemma eq_canonWord_of_allBin {w : Word} (hb : AllBin w) :
    w = canonWord (value w) := by
  induction w with
  | nil => simp [value, canonWord]
  | cons d w ih =>
    cases d with
    | ter _ => exact False.elim hb
    | bin i =>
      have hw : AllBin w := hb
      have hpos : 0 < value w := by
        clear ih hb hw
        induction w with
        | nil => decide
        | cons d w ihw => cases d <;> simp only [value] <;> omega
      have hgt1 : ¬ (2 * value w + i.1 ≤ 1) := by omega
      simp only [value]
      unfold canonWord
      simp only [hgt1, ↓reduceDIte]
      have hmod : (2 * value w + i.1) % 2 = i.1 := by have := i.2; omega
      have hdiv : (2 * value w + i.1) / 2 = value w := by have := i.2; omega
      congr 1
      · congr 1; ext; exact hmod.symm
      · rw [hdiv]; exact ih hw

/-- A multi-step derivation in the repository's 11-rule Collatz SRS, recording every fired tag. -/
inductive TaggedDeriv : List ℕ → Word → Word → Prop where
  | nil (w : Word) : TaggedDeriv [] w w
  | cons {k : ℕ} {tags : List ℕ} {u v w : Word} :
      TaggedStep k u v → TaggedDeriv tags v w → TaggedDeriv (k :: tags) u w

private lemma TaggedDeriv.append {t₁ t₂ : List ℕ} {u v w : Word}
    (h₁ : TaggedDeriv t₁ u v) (h₂ : TaggedDeriv t₂ v w) :
    TaggedDeriv (t₁ ++ t₂) u w := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hs _ ih => exact .cons hs (ih h₂)

/-- Multi-step conversion derivation (tags 2..10), closed under `outer` digit context. -/
inductive TaggedConvertDeriv : List ℕ → Word → Word → Prop where
  | nil (w : Word) : TaggedConvertDeriv [] w w
  | cons {k : ℕ} {tags : List ℕ} {u v w : Word} :
      TaggedConvert k u v → TaggedConvertDeriv tags v w → TaggedConvertDeriv (k :: tags) u w

private lemma TaggedConvertDeriv.outer (d : Digit) {tags : List ℕ} {u v : Word}
    (h : TaggedConvertDeriv tags u v) :
    TaggedConvertDeriv tags (d :: u) (d :: v) := by
  induction h with
  | nil _ => exact .nil _
  | cons hc _ ih => exact .cons (.outer d hc) ih

private lemma TaggedConvertDeriv.toDeriv {tags : List ℕ} {u v : Word}
    (h : TaggedConvertDeriv tags u v) : TaggedDeriv tags u v := by
  induction h with
  | nil _ => exact .nil _
  | cons hc _ ih => exact .cons (.convert hc) ih

/-- Canonical marked segment for rule `tag : Fin 11`: a non-trivial canonical derivation from
`canonWord x` to `canonWord y` (`1 < x`, `1 < y`) that fires rule `tag`. -/
def MarkedCanonicalSegment (tag : Fin 11) (x y : ℕ) : Prop :=
  1 < x ∧ 1 < y ∧ ∃ tags : List ℕ, tag.1 ∈ tags ∧ TaggedDeriv tags (canonWord x) (canonWord y)

/-- Deterministic normalization pushing a single ternary digit `ter j` across an all-binary word,
returning `(normalizedWord, firedTags)`. -/
def pushTer (j : Fin 3) : Word → Word × List ℕ
  | [] => (lead j, [8 + j.1])
  | bin i :: w =>
    let res := pushTer (carry i j) w
    (bin (lowBit i j) :: res.1, (2 + 3 * i.1 + j.1) :: res.2)
  | ter _ :: w => (w, [])

private lemma pushTer_allBin (j : Fin 3) {w : Word} (hw : AllBin w) :
    AllBin (pushTer j w).1 := by
  induction w generalizing j with
  | nil =>
    fin_cases j <;> simp [pushTer, lead, AllBin]
  | cons d w ih =>
    cases d with
    | ter _ => exact False.elim hw
    | bin i =>
      simp only [pushTer, AllBin]
      exact ih (carry i j) hw

private lemma pushTer_deriv (j : Fin 3) {w : Word} (hw : AllBin w) :
    TaggedConvertDeriv (pushTer j w).2 (ter j :: w) (pushTer j w).1 := by
  induction w generalizing j with
  | nil =>
    exact .cons (.leading j) (.nil _)
  | cons d w ih =>
    cases d with
    | ter _ => exact False.elim hw
    | bin i =>
      exact .cons (.swap i j w) ((ih (carry i j) hw).outer (bin (lowBit i j)))

private lemma pushTer_value (j : Fin 3) {w : Word} (hw : AllBin w) :
    value (pushTer j w).1 = value (ter j :: w) := by
  induction w generalizing j with
  | nil =>
    fin_cases j <;> decide
  | cons d w ih =>
    cases d with
    | ter _ => exact False.elim hw
    | bin i =>
      have hih := ih (carry i j) hw
      simp only [pushTer, value, lowBit, carry] at hih ⊢
      have hi := i.2; have hj := j.2
      omega

/-- One canonical compressed Collatz step with its exact list of fired SRS rule tags. -/
def canonStepTags (n : ℕ) : ℕ × List ℕ :=
  if n % 2 = 0 then (n / 2, [0])
  else
    let res := pushTer 2 (canonWord (n / 2))
    ((3 * n + 1) / 2, 1 :: res.2)

/-- `k` canonical compressed Collatz steps starting at `n`, returning `(endpoint, allFiredTags)`. -/
def canonTrace : ℕ → ℕ → ℕ × List ℕ
  | 0, n => (n, [])
  | k + 1, n =>
    let s1 := canonStepTags n
    let s2 := canonTrace k s1.1
    (s2.1, s1.2 ++ s2.2)

private lemma canonStepTags_fst (n : ℕ) : (canonStepTags n).1 = T n := by
  unfold canonStepTags T
  split_ifs <;> rfl

private lemma trajectory_succ_eq (k n : ℕ) : trajectory (k + 1) n = trajectory k (T n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact congrArg T (ih n)

private lemma canonTrace_fst (k n : ℕ) : (canonTrace k n).1 = trajectory k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [canonTrace, canonStepTags_fst]
    rw [ih (T n), trajectory_succ_eq]

private lemma canonWord_unfold {n : ℕ} (hn : 1 < n) :
    canonWord n = bin ⟨n % 2, Nat.mod_lt n (by decide)⟩ :: canonWord (n / 2) := by
  conv_lhs => unfold canonWord
  simp only [show ¬ n ≤ 1 by omega, ↓reduceDIte]

private lemma canonStepTags_sound {n : ℕ} (hn : 1 < n) :
    TaggedDeriv (canonStepTags n).2 (canonWord n) (canonWord (canonStepTags n).1) := by
  unfold canonStepTags
  split_ifs with hev
  · have hcw : canonWord n = bin 0 :: canonWord (n / 2) := by
      rw [canonWord_unfold hn]
      congr 1; congr 1; ext; exact hev
    rw [hcw]
    exact .cons (.even _) (.nil _)
  · have hodd : n % 2 = 1 := by omega
    have hcw : canonWord n = bin 1 :: canonWord (n / 2) := by
      rw [canonWord_unfold hn]
      congr 1; congr 1; ext; exact hodd
    rw [hcw]
    have hbin : AllBin (canonWord (n / 2)) := allBin_canonWord (n / 2)
    have hval_res : value (pushTer 2 (canonWord (n / 2))).1 = (3 * n + 1) / 2 := by
      rw [pushTer_value 2 hbin, value, value_canonWord (by omega)]
      omega
    have heq_cw : (pushTer 2 (canonWord (n / 2))).1 = canonWord ((3 * n + 1) / 2) := by
      rw [← hval_res]
      exact eq_canonWord_of_allBin (pushTer_allBin 2 hbin)
    refine .cons (.odd _) ?_
    rw [← heq_cw]
    exact (pushTer_deriv 2 hbin).toDeriv

private lemma canonTrace_sound (k n : ℕ) (hgt : ∀ i < k, 1 < trajectory i n) :
    TaggedDeriv (canonTrace k n).2 (canonWord n) (canonWord (canonTrace k n).1) := by
  induction k generalizing n with
  | zero => exact .nil _
  | succ k ih =>
    simp only [canonTrace]
    have h1 : 1 < n := hgt 0 (by omega)
    have hstep := canonStepTags_sound h1
    have hgt' : ∀ i < k, 1 < trajectory i (canonStepTags n).1 := by
      intro i hi
      rw [canonStepTags_fst, ← trajectory_succ_eq]
      exact hgt (i + 1) (by omega)
    exact hstep.append (ih (canonStepTags n).1 hgt')

/-- Structurally recursive canonical binary word generator with explicit fuel for kernel evaluation. -/
def canonWordFuel : ℕ → ℕ → Word
  | 0, _ => []
  | fuel + 1, n =>
    if n ≤ 1 then []
    else bin ⟨n % 2, Nat.mod_lt n (by decide)⟩ :: canonWordFuel fuel (n / 2)

private lemma canonWordFuel_eq : ∀ fuel n : ℕ, n < 2 ^ fuel → canonWordFuel fuel n = canonWord n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have : n = 0 := by simp at hn; omega
    subst this; simp [canonWordFuel, canonWord]
  | succ fuel ih =>
    intro n hn
    simp only [canonWordFuel]
    by_cases h1 : n ≤ 1
    · simp only [h1, ↓reduceIte]
      conv_rhs => unfold canonWord
      simp [h1]
    · simp only [h1, ↓reduceIte]
      rw [canonWord_unfold (by omega), ih (n / 2) (by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
        simpa [pow_succ] using hn)]

/-- Fuel-bounded canonical step tags for kernel evaluation of concrete witnesses. -/
def canonStepTagsFuel (fuel n : ℕ) : ℕ × List ℕ :=
  if n % 2 = 0 then (n / 2, [0])
  else
    let res := pushTer 2 (canonWordFuel fuel (n / 2))
    ((3 * n + 1) / 2, 1 :: res.2)

/-- Fuel-bounded canonical trace for kernel evaluation of concrete witnesses. -/
def canonTraceFuel (fuel : ℕ) : ℕ → ℕ → ℕ × List ℕ
  | 0, n => (n, [])
  | k + 1, n =>
    let s1 := canonStepTagsFuel fuel n
    let s2 := canonTraceFuel fuel k s1.1
    (s2.1, s1.2 ++ s2.2)

private lemma canonTraceFuel_eq (fuel k n : ℕ)
    (hbound : ∀ i < k, trajectory i n / 2 < 2 ^ fuel) :
    canonTraceFuel fuel k n = canonTrace k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have h0 : n / 2 < 2 ^ fuel := hbound 0 (by omega)
    have hstep : canonStepTagsFuel fuel n = canonStepTags n := by
      unfold canonStepTagsFuel canonStepTags
      split_ifs
      · rfl
      · rw [canonWordFuel_eq fuel (n / 2) h0]
    simp only [canonTraceFuel, canonTrace, hstep]
    have hbound' : ∀ i < k, trajectory i (canonStepTags n).1 / 2 < 2 ^ fuel := by
      intro i hi
      rw [canonStepTags_fst, ← trajectory_succ_eq]
      exact hbound (i + 1) (by omega)
    rw [ih (canonStepTags n).1 hbound']

private lemma canonTraceFuel_add (fuel k₁ k₂ n : ℕ) :
    canonTraceFuel fuel (k₁ + k₂) n =
      ((canonTraceFuel fuel k₂ (canonTraceFuel fuel k₁ n).1).1,
       (canonTraceFuel fuel k₁ n).2 ++ (canonTraceFuel fuel k₂ (canonTraceFuel fuel k₁ n).1).2) := by
  induction k₁ generalizing n with
  | zero => simp [canonTraceFuel]
  | succ k₁ ih =>
    simp only [Nat.succ_add, canonTraceFuel, ih, List.append_assoc]

/-- **Certified Full 11-Rule SRS Coverage Witness (Moonshot #5, Section 6 Module C):**
`466019` reaches `6377291` in 20 compressed Collatz steps and 291 literal SRS rewrite steps,
firing every single rule tag `0, 1, ..., 10`. -/
theorem marked_witness_466019_6377291 :
    (canonTrace 20 466019).1 = 6377291 ∧
    (canonTrace 20 466019).2.length = 291 ∧
    ∀ tag : Fin 11, MarkedCanonicalSegment tag 466019 6377291 := by
  have hbound : ∀ i : Fin 20, trajectory i.1 466019 / 2 < 2 ^ 25 := by decide
  have heq : canonTraceFuel 25 20 466019 = canonTrace 20 466019 :=
    canonTraceFuel_eq 25 20 466019 (fun i hi => hbound ⟨i, hi⟩)
  -- Split 20 steps into 4 chunks of 5 steps so kernel `decide` stays well within recursion limits
  have hc1 : (canonTraceFuel 25 5 466019).1 = 131068 := by decide
  have hc2 : (canonTraceFuel 25 5 131068).1 = 110591 := by decide
  have hc3 : (canonTraceFuel 25 5 110591).1 = 839807 := by decide
  have hc4 : (canonTraceFuel 25 5 839807).1 = 6377291 := by decide
  have hl1 : (canonTraceFuel 25 5 466019).2.length = 42 := by decide
  have hl2 : (canonTraceFuel 25 5 131068).2.length = 50 := by decide
  have hl3 : (canonTraceFuel 25 5 110591).2.length = 92 := by decide
  have hl4 : (canonTraceFuel 25 5 839807).2.length = 107 := by decide
  have hsplit : canonTraceFuel 25 20 466019 =
      (6377291, (canonTraceFuel 25 5 466019).2 ++ (canonTraceFuel 25 5 131068).2 ++
        (canonTraceFuel 25 5 110591).2 ++ (canonTraceFuel 25 5 839807).2) := by
    have h20 : (20 : ℕ) = 5 + (5 + (5 + 5)) := rfl
    rw [h20, canonTraceFuel_add, hc1, canonTraceFuel_add, hc2, canonTraceFuel_add, hc3, hc4]
    simp [List.append_assoc]
  have h1 : (canonTraceFuel 25 20 466019).1 = 6377291 := by rw [hsplit]
  have h2 : (canonTraceFuel 25 20 466019).2.length = 291 := by
    rw [hsplit]
    simp only [List.length_append, hl1, hl2, hl3, hl4]
  have htags : ∀ tag : Fin 11,
      tag.1 ∈ (canonTraceFuel 25 5 466019).2 ∨
      tag.1 ∈ (canonTraceFuel 25 5 131068).2 ∨
      tag.1 ∈ (canonTraceFuel 25 5 110591).2 ∨
      tag.1 ∈ (canonTraceFuel 25 5 839807).2 := by decide
  have h3 : ∀ tag : Fin 11, tag.1 ∈ (canonTraceFuel 25 20 466019).2 := by
    intro tag
    rw [hsplit]
    simp only [List.mem_append]
    rcases htags tag with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hgt : ∀ i : Fin 20, 1 < trajectory i.1 466019 := by decide
  rw [heq] at h1 h2 h3
  refine ⟨h1, h2, fun tag => ⟨by decide, by decide, (canonTrace 20 466019).2, h3 tag, ?_⟩⟩
  rw [← h1]
  exact canonTrace_sound 20 466019 (fun i hi => hgt ⟨i, hi⟩)

/-- Any `n ≥ 128` with `n % 128 = 99` fires tags `1, 2, 3, 4, 5, 6, 7` in a single odd step,
and tag `0` on the third step (`n → (3n+1)/2 → ... → 224 + 288t` even). -/
private lemma mod128_99_fires_0_to_7 {n : ℕ} (hge : 128 ≤ n) (hmod : n % 128 = 99) :
    ∀ t < 8, t ∈ (canonTrace 3 n).2 := by
  have hq : 1 ≤ n / 128 := by omega
  have hodd1 : n % 2 = 1 := by omega
  have hstep1_val : (3 * n + 1) / 2 = 192 * (n / 128) + 149 := by omega
  have hodd2 : (192 * (n / 128) + 149) % 2 = 1 := by omega
  have hstep2_val : (3 * (192 * (n / 128) + 149) + 1) / 2 = 288 * (n / 128) + 224 := by omega
  have hev3 : (288 * (n / 128) + 224) % 2 = 0 := by omega
  -- Unfold canonWord (n / 2) by 6 bits: 49 = 0b110001 → [1, 0, 0, 0, 1, 1]
  have hcw6 : ∃ rest : Word,
      canonWord (n / 2) = [bin 1, bin 0, bin 0, bin 0, bin 1, bin 1] ++ rest := by
    let m0 := n / 2
    have hm0 : 64 ≤ m0 ∧ m0 % 64 = 49 := by omega
    have hu0 : canonWord m0 = bin 1 :: canonWord (m0 / 2) := by
      rw [canonWord_unfold (by omega)]; congr 1; congr 1; ext; change m0 % 2 = 1; omega
    let m1 := m0 / 2
    have hm1 : 32 ≤ m1 ∧ m1 % 32 = 24 := by omega
    have hu1 : canonWord m1 = bin 0 :: canonWord (m1 / 2) := by
      rw [canonWord_unfold (by omega)]; congr 1; congr 1; ext; change m1 % 2 = 0; omega
    let m2 := m1 / 2
    have hm2 : 16 ≤ m2 ∧ m2 % 16 = 12 := by omega
    have hu2 : canonWord m2 = bin 0 :: canonWord (m2 / 2) := by
      rw [canonWord_unfold (by omega)]; congr 1; congr 1; ext; change m2 % 2 = 0; omega
    let m3 := m2 / 2
    have hm3 : 8 ≤ m3 ∧ m3 % 8 = 6 := by omega
    have hu3 : canonWord m3 = bin 0 :: canonWord (m3 / 2) := by
      rw [canonWord_unfold (by omega)]; congr 1; congr 1; ext; change m3 % 2 = 0; omega
    let m4 := m3 / 2
    have hm4 : 4 ≤ m4 ∧ m4 % 4 = 3 := by omega
    have hu4 : canonWord m4 = bin 1 :: canonWord (m4 / 2) := by
      rw [canonWord_unfold (by omega)]; congr 1; congr 1; ext; change m4 % 2 = 1; omega
    let m5 := m4 / 2
    have hm5 : 2 ≤ m5 ∧ m5 % 2 = 1 := by omega
    have hu5 : canonWord m5 = bin 1 :: canonWord (m5 / 2) := by
      rw [canonWord_unfold (by omega)]; congr 1; congr 1; ext; change m5 % 2 = 1; omega
    refine ⟨canonWord (m5 / 2), ?_⟩
    change canonWord m0 = _
    rw [hu0, hu1, hu2, hu3, hu4, hu5]
    rfl
  obtain ⟨rest, hrest⟩ := hcw6
  have htags1 : ∃ tail, (canonStepTags n).2 = [1, 7, 4, 3, 2, 5, 6] ++ tail := by
    unfold canonStepTags
    simp only [show ¬ n % 2 = 0 by omega, ↓reduceIte, hrest, List.cons_append, List.nil_append]
    refine ⟨(pushTer 2 rest).2, ?_⟩
    simp [pushTer, carry, lowBit]
  obtain ⟨tail1, htail1⟩ := htags1
  have hstep1_eq : (canonStepTags n).1 = 192 * (n / 128) + 149 := by
    unfold canonStepTags
    simp only [show ¬ n % 2 = 0 by omega, ↓reduceIte]
    exact hstep1_val
  have hstep2_eq : (canonStepTags (192 * (n / 128) + 149)).1 = 288 * (n / 128) + 224 := by
    unfold canonStepTags
    simp only [show ¬ (192 * (n / 128) + 149) % 2 = 0 by omega, ↓reduceIte]
    exact hstep2_val
  have htags3 : (canonStepTags (288 * (n / 128) + 224)).2 = [0] := by
    unfold canonStepTags
    simp [hev3]
  intro t ht
  simp only [canonTrace, hstep1_eq, hstep2_eq, htags3, htail1, List.append_nil]
  have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma pushTer_leading_tag (j : Fin 3) {w : Word} (hw : AllBin w) :
    ∃ j_end : Fin 3, (8 + j_end.1) ∈ (pushTer j w).2 ∧
      value (ter j :: w) / 2 ^ w.length = 3 + j_end.1 := by
  induction w generalizing j with
  | nil =>
    refine ⟨j, by simp [pushTer], ?_⟩
    simp [value]
  | cons d w ih =>
    cases d with
    | ter _ => exact False.elim hw
    | bin i =>
      obtain ⟨j_end, hmem, hdiv⟩ := ih (carry i j) hw
      refine ⟨j_end, ?_, ?_⟩
      · simp only [pushTer, List.mem_cons]
        exact Or.inr hmem
      · rw [List.length_cons, pow_succ']
        have hval : value (ter j :: bin i :: w) =
            2 * value (ter (carry i j) :: w) + (lowBit i j).1 := by
          simp only [value, carry, lowBit]
          have hi := i.2; have hj := j.2
          omega
        rw [hval, ← Nat.div_div_eq_div_mul]
        have h2 : (2 * value (ter (carry i j) :: w) + (lowBit i j).1) / 2 =
            value (ter (carry i j) :: w) := by
          have hl := (lowBit i j).2
          omega
        rw [h2]
        exact hdiv

private lemma canonWord_length_of_bounds {m k : ℕ} (hlo : 2 ^ k ≤ m) (hhi : m < 2 ^ (k + 1)) :
    (canonWord m).length = k := by
  induction k generalizing m with
  | zero =>
    have : m = 1 := by simp at hlo hhi; omega
    subst this; simp [canonWord]
  | succ k ih =>
    have hgt1 : ¬ m ≤ 1 := by
      have : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    unfold canonWord
    simp only [hgt1, ↓reduceDIte, List.length_cons]
    have hlo' : 2 ^ k ≤ m / 2 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
      simpa [pow_succ] using hlo
    have hhi' : m / 2 < 2 ^ (k + 1) := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      simpa [pow_succ] using hhi
    rw [ih hlo' hhi']

private lemma odd_step_leading_tag {n k : ℕ} (hk : 1 ≤ k) (hodd : n % 2 = 1)
    (hlo : 2 ^ k ≤ n) (hhi : n < 2 ^ (k + 1)) :
    ∀ j : Fin 3, (3 + j.1) * 2 ^ k ≤ 3 * n + 1 → 3 * n + 1 < (4 + j.1) * 2 ^ k →
      (8 + j.1) ∈ (canonStepTags n).2 := by
  intro j hjlo hjhi
  have hlo2 : 2 ^ (k - 1) ≤ n / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    have : 2 ^ (k - 1) * 2 = 2 ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
    omega
  have hhi2 : n / 2 < 2 ^ k := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
    simpa [pow_succ] using hhi
  have hlen : (canonWord (n / 2)).length = k - 1 := by
    have hhi2' : n / 2 < 2 ^ ((k - 1) + 1) := by rwa [Nat.sub_add_cancel hk]
    exact canonWord_length_of_bounds hlo2 hhi2'
  obtain ⟨j_end, hmem, hdiv⟩ := pushTer_leading_tag 2 (allBin_canonWord (n / 2))
  have hval : value (ter 2 :: canonWord (n / 2)) = (3 * n + 1) / 2 := by
    simp only [value]
    rw [value_canonWord (by have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by decide); omega)]
    omega
  rw [hval, hlen] at hdiv
  have hdiv_eq : ((3 * n + 1) / 2) / 2 ^ (k - 1) = (3 * n + 1) / 2 ^ k := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ', Nat.sub_add_cancel hk]
  rw [hdiv_eq] at hdiv
  have hq_eq : (3 * n + 1) / 2 ^ k = 3 + j.1 := by
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hge := Nat.div_le_div_right (c := 2 ^ k) hjlo
    rw [Nat.mul_div_cancel _ hpos] at hge
    have hlt : (3 * n + 1) / 2 ^ k < 4 + j.1 := (Nat.div_lt_iff_lt_mul hpos).mpr hjhi
    omega
  have hjeq : j_end.1 = j.1 := by omega
  unfold canonStepTags
  simp only [show ¬ n % 2 = 0 by omega, ↓reduceIte, List.mem_cons]
  exact Or.inr (hjeq ▸ hmem)

private lemma all_odd_pow_formula {n : ℕ} :
    ∀ m : ℕ, (∀ i < m, trajectory i n % 2 = 1) →
      2 ^ m * (trajectory m n + 1) = 3 ^ m * (n + 1) := by
  intro m
  induction m with
  | zero => intro _; simp [trajectory]
  | succ m ih =>
    intro hodd
    have hm_odd : trajectory m n % 2 = 1 := hodd m (by omega)
    have hT : trajectory (m + 1) n = (3 * trajectory m n + 1) / 2 := by
      simp only [trajectory, T, show ¬ trajectory m n % 2 = 0 by omega, ↓reduceIte]
    have hstep : 2 * (trajectory (m + 1) n + 1) = 3 * (trajectory m n + 1) := by omega
    have hih := ih (fun i hi => hodd i (by omega))
    calc 2 ^ (m + 1) * (trajectory (m + 1) n + 1)
        = 2 ^ m * (2 * (trajectory (m + 1) n + 1)) := by rw [pow_succ]; ring
      _ = 2 ^ m * (3 * (trajectory m n + 1)) := by rw [hstep]
      _ = 3 * (2 ^ m * (trajectory m n + 1)) := by ring
      _ = 3 * (3 ^ m * (n + 1)) := by rw [hih]
      _ = 3 ^ (m + 1) * (n + 1) := by rw [pow_succ]; ring

private lemma nine_eighths_hits_interval {N0 : ℕ} (hN : 100 ≤ N0)
    {a b : ℚ} (ha1 : 1 < a) (hb2 : b < 2) (hratio : (9 / 8 : ℚ) * a < b) :
    ∃ i ≤ 6, ∃ k : ℕ, 1 ≤ k ∧ 50 ≤ 2 ^ k ∧
      a * (2 : ℚ) ^ k ≤ ((9 / 4 : ℚ) ^ i * ((N0 : ℚ) + 1)) ∧
      ((9 / 4 : ℚ) ^ i * ((N0 : ℚ) + 1)) < b * (2 : ℚ) ^ k := by
  let x : ℕ → ℚ := fun i => (9 / 8 : ℚ) ^ i * ((N0 : ℚ) + 1)
  have hx0_pos : (0 : ℚ) < x 0 := by dsimp [x]; positivity
  have hx0_ge : (101 : ℚ) ≤ x 0 := by dsimp [x]; simp; exact_mod_cast (show 101 ≤ N0 + 1 by omega)
  have hx6_gt : 2 * x 0 < x 6 := by
    dsimp [x]
    have h98 : (2 : ℚ) < (9 / 8 : ℚ) ^ 6 := by norm_num
    nlinarith
  -- Find r : ℕ with 2^r * a ≤ x 0 < 2^(r+1) * a
  have hex_r : ∃ r : ℕ, (2 : ℚ) ^ r * a ≤ x 0 ∧ x 0 < (2 : ℚ) ^ (r + 1) * a := by
    have hbase : (2 : ℚ) ^ 0 * a ≤ x 0 := by simp; linarith
    have hex_gt : ∃ m : ℕ, x 0 < (2 : ℚ) ^ m * a := by
      refine ⟨N0 + 2, ?_⟩
      have hpow : ((N0 + 2 : ℕ) : ℚ) ≤ (2 : ℚ) ^ (N0 + 2) := by
        exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := N0 + 2))
      push_cast at hpow
      have hx0_eq : x 0 = (N0 : ℚ) + 1 := by dsimp [x]; simp
      nlinarith
    classical
    let m := Nat.find hex_gt
    have hm_gt : x 0 < (2 : ℚ) ^ m * a := Nat.find_spec hex_gt
    have hm_pos : 0 < m := by
      by_contra h0
      have : m = 0 := by omega
      rw [this] at hm_gt
      linarith
    refine ⟨m - 1, ?_, ?_⟩
    · have hnot : ¬ (x 0 < (2 : ℚ) ^ (m - 1) * a) := Nat.find_min hex_gt (by omega)
      linarith
    · rwa [Nat.sub_add_cancel hm_pos]
  obtain ⟨r, hr_le, hr_gt⟩ := hex_r
  set T : ℚ := (2 : ℚ) ^ (r + 1) * a
  have hT_gt : x 0 < T := hr_gt
  have hT_le2 : T ≤ 2 * x 0 := by
    dsimp [T]; rw [pow_succ]; linarith
  have hT_lt6 : T < x 6 := lt_of_le_of_lt hT_le2 hx6_gt
  -- Pick the least i ≤ 6 with T ≤ x i
  have hex_i : ∃ i, T ≤ x i := ⟨6, le_of_lt hT_lt6⟩
  classical
  let i := Nat.find hex_i
  have hi_le6 : i ≤ 6 := Nat.find_min' hex_i (le_of_lt hT_lt6)
  have hi_ge : T ≤ x i := Nat.find_spec hex_i
  have hi_pos : 0 < i := by
    by_contra h0
    have : i = 0 := by omega
    rw [this] at hi_ge
    linarith
  have hi_prev : x (i - 1) < T := by
    have hnot : ¬ (T ≤ x (i - 1)) := Nat.find_min hex_i (by omega)
    linarith
  have hxi_lt : x i < (2 : ℚ) ^ (r + 1) * b := by
    have hstep : x i = (9 / 8 : ℚ) * x (i - 1) := by
      dsimp [x]
      conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
      ring
    rw [hstep]
    have h1 : (9 / 8 : ℚ) * x (i - 1) < (9 / 8 : ℚ) * T := by linarith
    have h2 : (9 / 8 : ℚ) * T < (2 : ℚ) ^ (r + 1) * b := by
      dsimp [T]
      have hpos : (0 : ℚ) < (2 : ℚ) ^ (r + 1) := by positivity
      nlinarith
    linarith
  refine ⟨i, hi_le6, r + 1 + i, by omega, ?_, ?_, ?_⟩
  · -- 50 ≤ 2^(r + 1 + i)
    have h2r1_gt : (50 : ℚ) < (2 : ℚ) ^ (r + 1) := by nlinarith
    have h2r1_le : (2 : ℚ) ^ (r + 1) ≤ (2 : ℚ) ^ (r + 1 + i) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h50 : (50 : ℚ) < ((2 ^ (r + 1 + i) : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast le_of_lt h50
  · have hmul : (9 / 4 : ℚ) ^ i * ((N0 : ℚ) + 1) = (2 : ℚ) ^ i * x i := by
      dsimp [x]; rw [← mul_assoc, ← mul_pow]; norm_num
    rw [hmul, pow_add]
    have hpos : (0 : ℚ) < (2 : ℚ) ^ i := by positivity
    nlinarith [hi_ge]
  · have hmul : (9 / 4 : ℚ) ^ i * ((N0 : ℚ) + 1) = (2 : ℚ) ^ i * x i := by
      dsimp [x]; rw [← mul_assoc, ← mul_pow]; norm_num
    rw [hmul, pow_add]
    have hpos : (0 : ℚ) < (2 : ℚ) ^ i := by positivity
    nlinarith [hxi_lt]

/-- Any `n ≥ 100` undergoing 14 consecutive odd compressed steps fires all three leading rules
(tags `8, 9, 10`). -/
private lemma fourteen_odd_steps_fires_8_9_10 {n : ℕ} (hN : 100 ≤ n)
    (hodd : ∀ i < 14, trajectory i n % 2 = 1) :
    8 ∈ (canonTrace 14 n).2 ∧ 9 ∈ (canonTrace 14 n).2 ∧ 10 ∈ (canonTrace 14 n).2 := by
  have hmem_step : ∀ m < 14, ∀ tag, tag ∈ (canonStepTags (trajectory m n)).2 →
      tag ∈ (canonTrace 14 n).2 := by
    have hgen : ∀ k x m, m < k → ∀ tag, tag ∈ (canonStepTags (trajectory m x)).2 →
        tag ∈ (canonTrace k x).2 := by
      intro k
      induction k with
      | zero => intro _ _ hm; omega
      | succ k ih =>
        intro x m hm tag htag
        simp only [canonTrace, List.mem_append]
        cases m with
        | zero => exact Or.inl htag
        | succ m =>
          right
          rw [canonStepTags_fst]
          rw [trajectory_succ_eq] at htag
          exact ih (T x) m (by omega) tag htag
    exact hgen 14 n
  have hhit (j : Fin 3) (a b : ℚ) (ha1 : 1 < a) (hb2 : b < 2) (hratio : (9 / 8 : ℚ) * a < b)
      (hlo_guard : (3 + (j.1 : ℚ)) ≤ 3 * a - 3 / 50)
      (hhi_guard : 3 * b ≤ 4 + (j.1 : ℚ))
      (ha_guard : (1 : ℚ) + 1 / 50 ≤ a) :
      (8 + j.1) ∈ (canonTrace 14 n).2 := by
    obtain ⟨i, hi6, k, hk1, hk50, hlo, hhi⟩ := nine_eighths_hits_interval hN ha1 hb2 hratio
    have h2i_lt : 2 * i < 14 := by omega
    have hpow_eq := all_odd_pow_formula (n := n) (2 * i) (fun r hr => hodd r (by omega))
    have hq_eq : ((trajectory (2 * i) n : ℚ) + 1) = (9 / 4 : ℚ) ^ i * ((n : ℚ) + 1) := by
      have hcast : ((2 ^ (2 * i) : ℕ) : ℚ) * ((trajectory (2 * i) n : ℚ) + 1) =
          ((3 ^ (2 * i) : ℕ) : ℚ) * ((n : ℚ) + 1) := by
        exact_mod_cast hpow_eq
      have h2ne : ((2 ^ (2 * i) : ℕ) : ℚ) ≠ 0 := by positivity
      have h94 : (9 / 4 : ℚ) ^ i = ((3 ^ (2 * i) : ℕ) : ℚ) / ((2 ^ (2 * i) : ℕ) : ℚ) := by
        push_cast; rw [div_pow, pow_mul, pow_mul]; norm_num
      rw [h94]
      field_simp [h2ne]
      linarith
    rw [← hq_eq] at hlo hhi
    set N := trajectory (2 * i) n
    have h2k_ge : (50 : ℚ) ≤ (2 : ℚ) ^ k := by exact_mod_cast hk50
    have h1_le : (1 : ℚ) ≤ (1 / 50 : ℚ) * (2 : ℚ) ^ k := by linarith
    have hN_lo : 2 ^ k ≤ N := by
      have : ((2 ^ k : ℕ) : ℚ) ≤ (N : ℚ) := by push_cast; nlinarith
      exact_mod_cast this
    have hN_hi : N < 2 ^ (k + 1) := by
      have : (N : ℚ) < ((2 ^ (k + 1) : ℕ) : ℚ) := by push_cast; rw [pow_succ]; nlinarith
      exact_mod_cast this
    have hj_lo : (3 + j.1) * 2 ^ k ≤ 3 * N + 1 := by
      have : ((3 + j.1) * 2 ^ k : ℚ) ≤ (3 * N + 1 : ℚ) := by nlinarith
      exact_mod_cast this
    have hj_hi : 3 * N + 1 < (4 + j.1) * 2 ^ k := by
      have : (3 * N + 1 : ℚ) < ((4 + j.1) * 2 ^ k : ℚ) := by nlinarith
      exact_mod_cast this
    exact hmem_step (2 * i) h2i_lt (8 + j.1)
      (odd_step_leading_tag hk1 (hodd (2 * i) h2i_lt) hN_lo hN_hi j hj_lo hj_hi)
  refine ⟨?_, ?_, ?_⟩
  · exact hhit 0 (105 / 100) (130 / 100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact hhit 1 (136 / 100) (163 / 100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact hhit 2 (170 / 100) (195 / 100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

end Pillar1SRS

section Pillar1SteeringAndNoGo

open Collatz.Wave1.AdelicSpectral (T trajectory)

/-! ### Kronecker Density for `(3/2)^d / b^E` (All Bases `b ≥ 2`, All Strides `d ≥ 1`) -/

private lemma three_halves_log_ratio_ne_int {b d : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d)
    {a : ℕ} (ha : 1 ≤ a) (c : ℤ) :
    (a : ℝ) * (Real.log ((3 / 2 : ℝ) ^ d) / Real.log b) ≠ (c : ℝ) := by
  intro heq
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have h32 : (1 : ℝ) < (3 / 2 : ℝ) ^ d := one_lt_pow₀ (by norm_num) (by omega)
  have hl1 : 0 < Real.log ((3 / 2 : ℝ) ^ d) := Real.log_pos h32
  have hl2 : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  have hpos : 0 < (a : ℝ) * (Real.log ((3 / 2 : ℝ) ^ d) / Real.log b) :=
    mul_pos (by exact_mod_cast ha) (div_pos hl1 hl2)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
  have hc_int : 0 < c := by exact_mod_cast hc_pos
  set c' : ℕ := c.toNat
  have hc'_cast : (c' : ℝ) = (c : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (le_of_lt hc_int)
  have hmul : (a : ℝ) * Real.log ((3 / 2 : ℝ) ^ d) = (c' : ℝ) * Real.log (b : ℝ) := by
    rw [hc'_cast, ← heq]; field_simp [hl2.ne']
  have hlog : Real.log (((3 / 2 : ℝ) ^ d) ^ a) = Real.log ((b : ℝ) ^ c') := by
    rw [Real.log_pow ((3 / 2 : ℝ) ^ d) a, Real.log_pow (b : ℝ) c', hmul]
  have hpow : ((3 / 2 : ℝ) ^ d) ^ a = (b : ℝ) ^ c' :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hlog
  rw [← pow_mul, div_pow] at hpow
  have h2ne : (2 : ℝ) ^ (d * a) ≠ 0 := by positivity
  have hR : (3 : ℝ) ^ (d * a) = (2 : ℝ) ^ (d * a) * (b : ℝ) ^ c' := by
    have := (div_eq_iff h2ne).mp hpow
    linarith
  have hN : 3 ^ (d * a) = 2 ^ (d * a) * b ^ c' := by exact_mod_cast hR
  have hmod2_lhs : 3 ^ (d * a) % 2 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have hda : 1 ≤ d * a := Nat.mul_pos hd ha
  have h2dvd : 2 ∣ 2 ^ (d * a) * b ^ c' :=
    dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have hmod2_rhs : (2 ^ (d * a) * b ^ c') % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
  omega

private lemma kronecker_small_pos_three_halves {b d : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a c : ℕ, 1 ≤ a ∧ 1 ≤ c ∧
      0 < (a : ℝ) * (Real.log ((3 / 2 : ℝ) ^ d) / Real.log b) - (c : ℝ) ∧
      (a : ℝ) * (Real.log ((3 / 2 : ℝ) ^ d) / Real.log b) - (c : ℝ) < ε := by
  set θ : ℝ := Real.log ((3 / 2 : ℝ) ^ d) / Real.log b
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have h32 : (1 : ℝ) < (3 / 2 : ℝ) ^ d := one_lt_pow₀ (by norm_num) (by omega)
  have hθ : 0 < θ := div_pos (Real.log_pos h32) (Real.log_pos hb1)
  set ε' : ℝ := min ε (min θ 1)
  have hε' : 0 < ε' := lt_min hε (lt_min hθ zero_lt_one)
  obtain ⟨N, hN_lt⟩ := exists_nat_one_div_lt hε'
  set M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have h1M : 1 / (M : ℝ) < ε' := by simpa [M] using hN_lt
  let bucket : Fin (M + 1) → Fin M := fun j =>
    ⟨⌊(M : ℝ) * Int.fract ((j.1 : ℝ) * θ)⌋₊, by
      have hfr_lt : Int.fract ((j.1 : ℝ) * θ) < 1 := Int.fract_lt_one _
      have hmul : (M : ℝ) * Int.fract ((j.1 : ℝ) * θ) < (M : ℝ) := by nlinarith
      exact (Nat.floor_lt (mul_nonneg (le_of_lt hM_pos) (Int.fract_nonneg _))).mpr hmul⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
  obtain ⟨j₁, j₂, hne, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hpair : ∃ u v : ℕ, u < v ∧
      ⌊(M : ℝ) * Int.fract ((u : ℝ) * θ)⌋₊ = ⌊(M : ℝ) * Int.fract ((v : ℝ) * θ)⌋₊ := by
    have hval := congrArg Fin.val hbeq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨j₁.1, j₂.1, hlt, hval⟩
    · exact ⟨j₂.1, j₁.1, hgt, hval.symm⟩
  obtain ⟨u, v, huv, hfl_eq⟩ := hpair
  set c0 : ℕ := ⌊(M : ℝ) * Int.fract ((u : ℝ) * θ)⌋₊
  have hu_ge : (c0 : ℝ) ≤ (M : ℝ) * Int.fract ((u : ℝ) * θ) :=
    Nat.floor_le (mul_nonneg (le_of_lt hM_pos) (Int.fract_nonneg _))
  have hu_lt : (M : ℝ) * Int.fract ((u : ℝ) * θ) < (c0 : ℝ) + 1 := Nat.lt_floor_add_one _
  have hv_ge : (c0 : ℝ) ≤ (M : ℝ) * Int.fract ((v : ℝ) * θ) := by
    rw [hfl_eq]; exact Nat.floor_le (mul_nonneg (le_of_lt hM_pos) (Int.fract_nonneg _))
  have hv_lt : (M : ℝ) * Int.fract ((v : ℝ) * θ) < (c0 : ℝ) + 1 := by
    rw [hfl_eq]; exact Nat.lt_floor_add_one _
  set diff : ℕ := v - u
  have hdiff1 : 1 ≤ diff := by omega
  set e : ℤ := ⌊(v : ℝ) * θ⌋ - ⌊(u : ℝ) * θ⌋
  have hdiff_eq : (diff : ℝ) * θ - (e : ℝ) =
      Int.fract ((v : ℝ) * θ) - Int.fract ((u : ℝ) * θ) := by
    have hdv : (diff : ℝ) = (v : ℝ) - (u : ℝ) := by
      have : (u + diff : ℕ) = v := by omega
      have hcast : ((u + diff : ℕ) : ℝ) = (v : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    simp only [Int.fract, e, Int.cast_sub]
    rw [hdv]; ring
  have hdiff_ne : (diff : ℝ) * θ - (e : ℝ) ≠ 0 := by
    intro h0; exact three_halves_log_ratio_ne_int hb hd hdiff1 e (sub_eq_zero.mp h0)
  have hdiff_lt : (diff : ℝ) * θ - (e : ℝ) < 1 / (M : ℝ) := by
    rw [hdiff_eq, lt_div_iff₀ hM_pos]; nlinarith
  have hdiff_gt : -(1 / (M : ℝ)) < (diff : ℝ) * θ - (e : ℝ) := by
    rw [hdiff_eq, neg_lt, lt_div_iff₀ hM_pos]; nlinarith
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_θ : ε' ≤ θ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε'_le_one : ε' ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  rcases lt_or_gt_of_ne hdiff_ne with hneg | hpos
  · set δ : ℝ := (e : ℝ) - (diff : ℝ) * θ
    have hδ_pos : 0 < δ := by linarith
    have hδ_lt : δ < 1 / (M : ℝ) := by linarith
    have hδ_lt1 : δ < 1 := lt_of_lt_of_le (lt_trans hδ_lt h1M) hε'_le_one
    set m : ℕ := ⌊1 / δ⌋₊
    have hm_ge1 : 1 ≤ m := by
      have h1 : (1 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ_pos).mpr (by linarith)
      exact Nat.le_floor (by simpa using h1)
    have hm_le : (m : ℝ) ≤ 1 / δ := Nat.floor_le (by positivity)
    have hm_lt : 1 / δ < (m : ℝ) + 1 := Nat.lt_floor_add_one (1 / δ)
    have hmδ_le : (m : ℝ) * δ ≤ 1 := (le_div_iff₀ hδ_pos).mp hm_le
    have hmδ_gt : 1 < ((m : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp hm_lt
    set a : ℕ := m * diff
    have ha : 1 ≤ a := Nat.mul_pos hm_ge1 hdiff1
    set cZ : ℤ := (m : ℤ) * e - 1
    have hval_eq : (a : ℝ) * θ - (cZ : ℝ) = 1 - (m : ℝ) * δ := by
      simp only [a, cZ, δ, Nat.cast_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one]
      ring
    have hval_ne : (a : ℝ) * θ - (cZ : ℝ) ≠ 0 := by
      intro h0; exact three_halves_log_ratio_ne_int hb hd ha cZ (sub_eq_zero.mp h0)
    have hval_pos : 0 < (a : ℝ) * θ - (cZ : ℝ) := by
      rw [hval_eq]
      have hne1 : 1 - (m : ℝ) * δ ≠ 0 := by rwa [← hval_eq]
      exact lt_of_le_of_ne (by linarith) hne1.symm
    have hval_lt : (a : ℝ) * θ - (cZ : ℝ) < ε' := by
      rw [hval_eq]
      have : 1 - (m : ℝ) * δ < δ := by nlinarith
      exact lt_trans this (lt_trans hδ_lt h1M)
    have hcZ_pos : (0 : ℝ) < (cZ : ℝ) := by
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have : θ ≤ (a : ℝ) * θ := le_mul_of_one_le_left (le_of_lt hθ) ha1
      linarith
    have hcZ_int : 0 < cZ := by exact_mod_cast hcZ_pos
    set c : ℕ := cZ.toNat
    have hc_cast : (c : ℝ) = (cZ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (le_of_lt hcZ_int)
    exact ⟨a, c, ha, by omega, by rw [hc_cast]; exact hval_pos,
      by rw [hc_cast]; exact lt_of_lt_of_le hval_lt hε'_le_ε⟩
  · have hval_lt : (diff : ℝ) * θ - (e : ℝ) < ε' := lt_trans hdiff_lt h1M
    have he_pos : (0 : ℝ) < (e : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (diff : ℝ) := by exact_mod_cast hdiff1
      have : θ ≤ (diff : ℝ) * θ := le_mul_of_one_le_left (le_of_lt hθ) hd1
      linarith
    have he_int : 0 < e := by exact_mod_cast he_pos
    set c : ℕ := e.toNat
    have hc_cast : (c : ℝ) = (e : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (le_of_lt he_int)
    exact ⟨diff, c, hdiff1, by omega, by rw [hc_cast]; exact hpos,
      by rw [hc_cast]; exact lt_of_lt_of_le hval_lt hε'_le_ε⟩

private lemma kronecker_density_three_halves_raw {b d : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    ∃ k E : ℕ, 1 ≤ k ∧ 1 ≤ E ∧
      α < ((3 / 2 : ℝ) ^ d) ^ k / (b : ℝ) ^ E ∧
      ((3 / 2 : ℝ) ^ d) ^ k / (b : ℝ) ^ E < β := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlb : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  set x : ℝ := Real.log α / Real.log b
  set y : ℝ := Real.log β / Real.log b
  have hxy : x < y := div_lt_div_of_pos_right (Real.log_lt_log hα hαβ) hlb
  obtain ⟨a₀, c₀, ha₀, hc₀, hη_pos, hη_lt⟩ :=
    kronecker_small_pos_three_halves hb hd (sub_pos.mpr hxy)
  set η : ℝ := (a₀ : ℝ) * (Real.log ((3 / 2 : ℝ) ^ d) / Real.log b) - (c₀ : ℝ)
  set c : ℕ := max 1 (⌊-x⌋₊ + 1)
  have hc1 : 1 ≤ c := le_max_left _ _
  have hxc_pos : 0 < x + (c : ℝ) := by
    have h1 : -x < (⌊-x⌋₊ + 1 : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (-x)
    have h2 : (⌊-x⌋₊ + 1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast le_max_right 1 (⌊-x⌋₊ + 1)
    linarith
  set m : ℕ := ⌊(x + (c : ℝ)) / η⌋₊ + 1
  have hm1 : 1 ≤ m := by omega
  have hm_gt : (x + (c : ℝ)) / η < (m : ℝ) := by
    simpa [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((x + (c : ℝ)) / η)
  have hm_le : (m : ℝ) ≤ (x + (c : ℝ)) / η + 1 := by
    have hfl : (⌊(x + (c : ℝ)) / η⌋₊ : ℝ) ≤ (x + (c : ℝ)) / η :=
      Nat.floor_le (div_nonneg (le_of_lt hxc_pos) (le_of_lt hη_pos))
    simpa [m, Nat.cast_add, Nat.cast_one] using add_le_add_right hfl 1
  have hmη_gt : x + (c : ℝ) < (m : ℝ) * η := (div_lt_iff₀ hη_pos).mp hm_gt
  have hmη_lt : (m : ℝ) * η < y + (c : ℝ) := by
    have h1 : (m : ℝ) * η ≤ x + (c : ℝ) + η := by
      have := mul_le_mul_of_nonneg_right hm_le (le_of_lt hη_pos)
      rwa [add_mul, one_mul, div_mul_cancel₀ _ hη_pos.ne'] at this
    linarith
  have hlog_eq : Real.log (((3 / 2 : ℝ) ^ d) ^ (m * a₀) / (b : ℝ) ^ (m * c₀ + c)) =
      ((m : ℝ) * η - (c : ℝ)) * Real.log b := by
    rw [Real.log_div (by positivity) (by positivity),
        Real.log_pow ((3 / 2 : ℝ) ^ d) (m * a₀), Real.log_pow (b : ℝ) (m * c₀ + c)]
    push_cast
    simp only [η]
    field_simp [hlb.ne']
    ring
  have hlog_lo : Real.log α < Real.log (((3 / 2 : ℝ) ^ d) ^ (m * a₀) / (b : ℝ) ^ (m * c₀ + c)) := by
    rw [hlog_eq]
    have hx_eq : Real.log α = x * Real.log b := by simp only [x]; field_simp [hlb.ne']
    rw [hx_eq]
    exact mul_lt_mul_of_pos_right (by linarith) hlb
  have hlog_hi : Real.log (((3 / 2 : ℝ) ^ d) ^ (m * a₀) / (b : ℝ) ^ (m * c₀ + c)) < Real.log β := by
    rw [hlog_eq]
    have hy_eq : Real.log β = y * Real.log b := by simp only [y]; field_simp [hlb.ne']
    rw [hy_eq]
    exact mul_lt_mul_of_pos_right (by linarith) hlb
  refine ⟨m * a₀, m * c₀ + c, Nat.mul_pos hm1 ha₀, by omega,
    (Real.log_lt_log_iff hα (by positivity)).mp hlog_lo,
    (Real.log_lt_log_iff (by positivity) (lt_trans hα hαβ)).mp hlog_hi⟩

/-- **Shifted Kronecker Density for `(3/2)^d / b^E`:**
For any base `b ≥ 2`, stride `d ≥ 1`, open interval `(α, β) ⊂ (0, ∞)`, and lower floors
`k_min, E_min`, there exist `k ≥ k_min` and `E ≥ E_min` with `α < ((3/2)^d)^k / b^E < β`. -/
private lemma kronecker_density_three_halves {b d : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (k_min E_min : ℕ) :
    ∃ k E : ℕ, k_min ≤ k ∧ E_min ≤ E ∧
      α < ((3 / 2 : ℝ) ^ d) ^ k / (b : ℝ) ^ E ∧
      ((3 / 2 : ℝ) ^ d) ^ k / (b : ℝ) ^ E < β := by
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ E_min := by positivity
  have h32_pos : (0 : ℝ) < ((3 / 2 : ℝ) ^ d) ^ k_min := by positivity
  set s : ℝ := (b : ℝ) ^ E_min / ((3 / 2 : ℝ) ^ d) ^ k_min
  have hs_pos : 0 < s := div_pos hb_pos h32_pos
  obtain ⟨k', E', _, _, hlo, hhi⟩ := kronecker_density_three_halves_raw hb hd
    (mul_pos hα hs_pos) (mul_lt_mul_of_pos_right hαβ hs_pos)
  have heq : ((3 / 2 : ℝ) ^ d) ^ (k' + k_min) / (b : ℝ) ^ (E' + E_min) =
      (((3 / 2 : ℝ) ^ d) ^ k' / (b : ℝ) ^ E') / s := by
    rw [pow_add, pow_add]
    dsimp [s]
    field_simp [hb_pos.ne', h32_pos.ne', (show (b : ℝ) ^ E' ≠ 0 by positivity)]
  refine ⟨k' + k_min, E' + E_min, by omega, by omega,
    by rw [heq]; exact (lt_div_iff₀ hs_pos).mpr hlo,
    by rw [heq]; exact (div_lt_iff₀ hs_pos).mpr hhi⟩

/-! ### Parity-Word Affine Mechanics, Modular Steering & Simultaneous Progression Refinement -/

/-- `x` follows the finite parity word `w : List Bool` under compressed Collatz `T`
(`false` = even step, `true` = odd step). -/
def FollowsWord : List Bool → ℕ → Prop
  | [], _ => True
  | false :: w, x => x % 2 = 0 ∧ FollowsWord w (T x)
  | true :: w, x => x % 2 = 1 ∧ FollowsWord w (T x)

/-- Number of odd steps in a parity word. -/
def wordOddCount : List Bool → ℕ
  | [] => 0
  | false :: w => wordOddCount w
  | true :: w => wordOddCount w + 1

/-- Exact numerator `C(w)` so `2^|w| * trajectory |w| x = 3^(wordOddCount w) * x + wordNum w`. -/
def wordNum : List Bool → ℕ
  | [] => 0
  | false :: w => 2 * wordNum w
  | true :: w => 3 ^ wordOddCount w + 2 * wordNum w

private lemma wordOddCount_append (u v : List Bool) :
    wordOddCount (u ++ v) = wordOddCount u + wordOddCount v := by
  induction u with
  | nil => simp [wordOddCount]
  | cons b u ih =>
    cases b with
    | false => simp [wordOddCount, ih]
    | true => simp [wordOddCount, ih]; omega

private lemma wordOddCount_replicate_true (u : ℕ) :
    wordOddCount (List.replicate u true) = u := by
  induction u with
  | zero => simp [wordOddCount]
  | succ u ih => simp [List.replicate_succ, wordOddCount, ih]

private lemma wordOddCount_replicate_false (v : ℕ) :
    wordOddCount (List.replicate v false) = 0 := by
  induction v with
  | zero => simp [wordOddCount]
  | succ v ih => simp [List.replicate_succ, wordOddCount, ih]

private lemma trajectory_add (k₁ k₂ n : ℕ) :
    trajectory (k₁ + k₂) n = trajectory k₂ (trajectory k₁ n) := by
  induction k₁ generalizing n with
  | zero => simp [trajectory]
  | succ k₁ ih =>
    rw [Nat.succ_add, trajectory_succ_eq, trajectory_succ_eq, ih]

private lemma followsWord_append {u v : List Bool} {x : ℕ} :
    FollowsWord (u ++ v) x ↔ FollowsWord u x ∧ FollowsWord v (trajectory u.length x) := by
  induction u generalizing x with
  | nil => simp [FollowsWord, trajectory]
  | cons b u ih =>
    cases b <;>
      simp only [List.cons_append, FollowsWord, List.length_cons, trajectory_succ_eq, ih, and_assoc]

private lemma followsWord_affine {w : List Bool} {x : ℕ} (h : FollowsWord w x) :
    2 ^ w.length * trajectory w.length x = 3 ^ wordOddCount w * x + wordNum w := by
  induction w generalizing x with
  | nil => simp [trajectory, wordOddCount, wordNum]
  | cons b w ih =>
    cases b with
    | false =>
      obtain ⟨hev, hw⟩ := h
      have hT : 2 * T x = x := by simp [T, hev]; omega
      have hih := ih hw
      simp only [List.length_cons, trajectory_succ_eq, wordOddCount, wordNum, pow_succ']
      calc 2 * 2 ^ w.length * trajectory w.length (T x)
          = 2 * (2 ^ w.length * trajectory w.length (T x)) := by ring
        _ = 2 * (3 ^ wordOddCount w * T x + wordNum w) := by rw [hih]
        _ = 3 ^ wordOddCount w * (2 * T x) + 2 * wordNum w := by ring
        _ = 3 ^ wordOddCount w * x + 2 * wordNum w := by rw [hT]
    | true =>
      obtain ⟨hodd, hw⟩ := h
      have hT : 2 * T x = 3 * x + 1 := by
        simp [T, show ¬ x % 2 = 0 by omega]; omega
      have hih := ih hw
      simp only [List.length_cons, trajectory_succ_eq, wordOddCount, wordNum, pow_succ']
      calc 2 * 2 ^ w.length * trajectory w.length (T x)
          = 2 * (2 ^ w.length * trajectory w.length (T x)) := by ring
        _ = 2 * (3 ^ wordOddCount w * T x + wordNum w) := by rw [hih]
        _ = 3 ^ wordOddCount w * (2 * T x) + 2 * wordNum w := by ring
        _ = 3 ^ wordOddCount w * (3 * x + 1) + 2 * wordNum w := by rw [hT]
        _ = 3 * 3 ^ wordOddCount w * x + (3 ^ wordOddCount w + 2 * wordNum w) := by ring

private lemma followsWord_replicate_true_odd {u x : ℕ}
    (h : FollowsWord (List.replicate u true) x) :
    ∀ i < u, trajectory i x % 2 = 1 := by
  induction u generalizing x with
  | zero => intro i hi; omega
  | succ u ih =>
    rw [List.replicate_succ] at h
    obtain ⟨hodd, hrest⟩ := h
    intro i hi
    cases i with
    | zero => exact hodd
    | succ i =>
      rw [trajectory_succ_eq]
      exact ih hrest i (by omega)

private lemma followsWord_of_modEq {w : List Bool} {x y : ℕ}
    (hmod : x ≡ y [MOD 2 ^ w.length]) :
    FollowsWord w x ↔ FollowsWord w y := by
  induction w generalizing x y with
  | nil => simp [FollowsWord]
  | cons b w ih =>
    have h2dvd : 2 ∣ 2 ^ (w.length + 1) := dvd_pow_self 2 (by omega)
    have hmod2 : x % 2 = y % 2 := hmod.of_dvd h2dvd
    have hTmod : T x ≡ T y [MOD 2 ^ w.length] := by
      have hpow : 2 ^ (b :: w).length = 2 * 2 ^ w.length := by rw [List.length_cons, pow_succ']
      rw [hpow] at hmod
      by_cases hx : x % 2 = 0
      · have hy : y % 2 = 0 := by omega
        simp only [T, hx, hy, ↓reduceIte]
        have h2x : 2 * (x / 2) = x := by omega
        have h2y : 2 * (y / 2) = y := by omega
        rw [← h2x, ← h2y] at hmod
        exact Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) hmod
      · have hy : ¬ y % 2 = 0 := by omega
        simp only [T, hx, hy, ↓reduceIte]
        have h3mod : 3 * x + 1 ≡ 3 * y + 1 [MOD 2 * 2 ^ w.length] :=
          (hmod.mul_left 3).add_right 1
        have h2x : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
        have h2y : 2 * ((3 * y + 1) / 2) = 3 * y + 1 := by omega
        rw [← h2x, ← h2y] at h3mod
        exact Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) h3mod
    cases b <;> simp only [FollowsWord, hmod2, ih hTmod]

private lemma exists_word_of_len (h x : ℕ) :
    ∃ w : List Bool, w.length = h ∧ FollowsWord w x := by
  induction h generalizing x with
  | zero => exact ⟨[], rfl, trivial⟩
  | succ h ih =>
    obtain ⟨w, hlen, hw⟩ := ih (T x)
    by_cases hev : x % 2 = 0
    · exact ⟨false :: w, by simp [hlen], hev, hw⟩
    · exact ⟨true :: w, by simp [hlen], by omega, hw⟩

/-- Finite Bernstein parity bijection with terminal `2^e` residue control. -/
private lemma exists_mod_for_word_and_end (w : List Bool) (r e : ℕ) :
    ∃ z₀ : ℕ, ∀ z : ℕ, z ≡ z₀ [MOD 2 ^ (w.length + e)] →
      FollowsWord w z ∧ trajectory w.length z ≡ r [MOD 2 ^ e] := by
  induction w generalizing r with
  | nil =>
    exact ⟨r, fun z hz => ⟨trivial, by simpa [trajectory] using hz⟩⟩
  | cons b w ih =>
    obtain ⟨z₁, hz₁⟩ := ih r
    cases b with
    | false =>
      refine ⟨2 * z₁, fun z hz => ?_⟩
      have hpow : 2 ^ ((false :: w).length + e) = 2 * 2 ^ (w.length + e) := by
        rw [List.length_cons, show w.length + 1 + e = (w.length + e) + 1 by omega, pow_succ']
      have hev : z % 2 = 0 := by
        have h2 := hz.of_dvd (hpow ▸ dvd_mul_right 2 (2 ^ (w.length + e)))
        change z % 2 = (2 * z₁) % 2 at h2; omega
      have hT : T z ≡ z₁ [MOD 2 ^ (w.length + e)] := by
        simp only [T, hev, ↓reduceIte]
        rw [hpow] at hz
        have h2div : 2 * (z / 2) = z := by omega
        rw [← h2div] at hz
        exact Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) hz
      obtain ⟨hw, hend⟩ := hz₁ (T z) hT
      exact ⟨⟨hev, hw⟩, by simpa [List.length_cons, trajectory_succ_eq] using hend⟩
    | true =>
      set N := 2 ^ (w.length + 1 + e)
      have hcop3 : Nat.Coprime 3 N := (by decide : Nat.Coprime 3 2).pow_right _
      have hu3 : IsUnit (3 : ZMod N) := by
        simpa using (ZMod.isUnit_iff_coprime 3 N).mpr hcop3
      let inv3 : ZMod N := (hu3.unit⁻¹ : (ZMod N)ˣ)
      have h3inv : (3 : ZMod N) * inv3 = 1 := hu3.mul_val_inv
      let z₀Z : ZMod N := inv3 * ((2 * z₁ : ℕ) - 1 : ZMod N)
      refine ⟨z₀Z.val, fun z hz => ?_⟩
      have h3z : (3 * z + 1 : ℕ) ≡ 2 * z₁ [MOD N] := by
        have hcast : ((3 * z + 1 : ℕ) : ZMod N) = ((2 * z₁ : ℕ) : ZMod N) := by
          have hzZ : (z : ZMod N) = z₀Z := by
            rw [← ZMod.natCast_zmod_val z₀Z]
            exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hz
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, hzZ]
          dsimp [z₀Z]
          rw [← mul_assoc, h3inv, one_mul]
          ring
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
      have hodd : z % 2 = 1 := by
        have h2 := h3z.of_dvd (dvd_pow_self 2 (by omega))
        change (3 * z + 1) % 2 = (2 * z₁) % 2 at h2; omega
      have hpow : N = 2 * 2 ^ (w.length + e) := by
        dsimp [N]; rw [show w.length + 1 + e = (w.length + e) + 1 by omega, pow_succ']
      have hT : T z ≡ z₁ [MOD 2 ^ (w.length + e)] := by
        simp only [T, show ¬ z % 2 = 0 by omega, ↓reduceIte]
        have hz' : 2 * ((3 * z + 1) / 2) ≡ 2 * z₁ [MOD 2 * 2 ^ (w.length + e)] := by
          rw [← hpow]; simpa [show 2 * ((3 * z + 1) / 2) = 3 * z + 1 by omega] using h3z
        exact Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) hz'
      obtain ⟨hw, hend⟩ := hz₁ (T z) hT
      exact ⟨⟨hodd, hw⟩, by simpa [List.length_cons, trajectory_succ_eq] using hend⟩

/-! ### Modular Action on `ZMod m` (`gcd(m, 6) = 1`) and `ZMod (3^f)` -/

/-- Affine step on `ZMod m` corresponding to a parity bit (`false` = `/2`, `true` = `(3x+1)/2`). -/
def stepZMod (m : ℕ) (b : Bool) (x : ZMod m) : ZMod m :=
  if b then (2 : ZMod m)⁻¹ * (3 * x + 1) else (2 : ZMod m)⁻¹ * x

/-- Action of a parity word on `ZMod m`. -/
def wordZMod (m : ℕ) (w : List Bool) (x : ZMod m) : ZMod m :=
  w.foldl (fun acc b => stepZMod m b acc) x

private lemma wordZMod_append (m : ℕ) (u v : List Bool) (x : ZMod m) :
    wordZMod m (u ++ v) x = wordZMod m v (wordZMod m u x) := by
  simp [wordZMod, List.foldl_append]

private lemma two_mul_inv_zmod {m : ℕ} (hm : Nat.Coprime m 6) :
    (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1 := by
  have hm_pos : 0 < m := by
    by_contra h0; have : m = 0 := by omega
    subst this; simp at hm
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hcop2 : Nat.Coprime 2 m := (hm.coprime_dvd_right (by decide : 2 ∣ 6)).symm
  have hu : IsUnit (2 : ZMod m) := by simpa using (ZMod.isUnit_iff_coprime 2 m).mpr hcop2
  exact ZMod.mul_inv_of_unit (2 : ZMod m) hu

private lemma three_mul_inv_zmod {m : ℕ} (hm : Nat.Coprime m 6) :
    (3 : ZMod m) * (3 : ZMod m)⁻¹ = 1 := by
  have hm_pos : 0 < m := by
    by_contra h0; have : m = 0 := by omega
    subst this; simp at hm
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hcop3 : Nat.Coprime 3 m := (hm.coprime_dvd_right (by decide : 3 ∣ 6)).symm
  have hu : IsUnit (3 : ZMod m) := by simpa using (ZMod.isUnit_iff_coprime 3 m).mpr hcop3
  exact ZMod.mul_inv_of_unit (3 : ZMod m) hu

private lemma wordZMod_eq_trajectory {m : ℕ} (hm : Nat.Coprime m 6) {w : List Bool} {x : ℕ}
    (hw : FollowsWord w x) :
    (trajectory w.length x : ZMod m) = wordZMod m w (x : ZMod m) := by
  have h2 := two_mul_inv_zmod hm
  induction w generalizing x with
  | nil => simp [trajectory, wordZMod]
  | cons b w ih =>
    cases b with
    | false =>
      obtain ⟨hev, hw'⟩ := hw
      have hT : ((T x : ℕ) : ZMod m) = stepZMod m false (x : ZMod m) := by
        have h2T : 2 * T x = x := by simp [T, hev]; omega
        have hcast : (2 : ZMod m) * (T x : ZMod m) = (x : ZMod m) := by
          simpa using congrArg (Nat.cast : ℕ → ZMod m) h2T
        unfold stepZMod; simp only [Bool.false_eq_true, ↓reduceIte]
        calc (T x : ZMod m) = ((2 : ZMod m)⁻¹ * 2) * (T x : ZMod m) := by
              rw [mul_comm (2 : ZMod m)⁻¹, h2, one_mul]
          _ = (2 : ZMod m)⁻¹ * ((2 : ZMod m) * (T x : ZMod m)) := by ring
          _ = (2 : ZMod m)⁻¹ * (x : ZMod m) := by rw [hcast]
      simp only [List.length_cons, trajectory_succ_eq, wordZMod, List.foldl_cons]
      rw [ih hw', hT]; rfl
    | true =>
      obtain ⟨hodd, hw'⟩ := hw
      have hT : ((T x : ℕ) : ZMod m) = stepZMod m true (x : ZMod m) := by
        have h2T : 2 * T x = 3 * x + 1 := by simp [T, show ¬ x % 2 = 0 by omega]; omega
        have hcast : (2 : ZMod m) * (T x : ZMod m) = 3 * (x : ZMod m) + 1 := by
          simpa using congrArg (Nat.cast : ℕ → ZMod m) h2T
        unfold stepZMod; simp only [↓reduceIte]
        calc (T x : ZMod m) = ((2 : ZMod m)⁻¹ * 2) * (T x : ZMod m) := by
              rw [mul_comm (2 : ZMod m)⁻¹, h2, one_mul]
          _ = (2 : ZMod m)⁻¹ * ((2 : ZMod m) * (T x : ZMod m)) := by ring
          _ = (2 : ZMod m)⁻¹ * (3 * (x : ZMod m) + 1) := by rw [hcast]
      simp only [List.length_cons, trajectory_succ_eq, wordZMod, List.foldl_cons]
      rw [ih hw', hT]; rfl

private lemma stepZMod_equiv {m : ℕ} (hm : Nat.Coprime m 6) (b : Bool) :
    Function.Bijective (stepZMod m b) := by
  have h2 := two_mul_inv_zmod hm
  have h3 := three_mul_inv_zmod hm
  cases b with
  | false =>
    refine Function.bijective_iff_has_inverse.mpr ⟨fun x => 2 * x, ?_, ?_⟩
    · intro x; unfold stepZMod; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← mul_assoc, h2, one_mul]
    · intro x; unfold stepZMod; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← mul_assoc, mul_comm (2 : ZMod m)⁻¹, h2, one_mul]
  | true =>
    refine Function.bijective_iff_has_inverse.mpr ⟨fun x => (3 : ZMod m)⁻¹ * (2 * x - 1), ?_, ?_⟩
    · intro x; unfold stepZMod; simp only [↓reduceIte]
      have : 2 * ((2 : ZMod m)⁻¹ * (3 * x + 1)) - 1 = 3 * x := by
        rw [← mul_assoc, h2, one_mul]; ring
      rw [this, ← mul_assoc, mul_comm (3 : ZMod m)⁻¹, h3, one_mul]
    · intro x; unfold stepZMod; simp only [↓reduceIte]
      have : 3 * ((3 : ZMod m)⁻¹ * (2 * x - 1)) + 1 = 2 * x := by
        rw [← mul_assoc, h3, one_mul]; ring
      rw [this, ← mul_assoc, mul_comm (2 : ZMod m)⁻¹, h2, one_mul]

private lemma wordZMod_replicate_eq_iterate (m : ℕ) (w : List Bool) (k : ℕ) (x : ZMod m) :
    wordZMod m ((List.replicate k w).flatten) x = (wordZMod m w)^[k] x := by
  induction k generalizing x with
  | zero => simp [wordZMod]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, wordZMod_append, ih, Function.iterate_succ_apply]

private lemma exists_order_word_zmod {m : ℕ} (hm : Nat.Coprime m 6) (w : List Bool) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ x : ZMod m, (wordZMod m w)^[d] x = x := by
  have hm_pos : 0 < m := by
    by_contra h0; have : m = 0 := by omega
    subst this; simp at hm
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hbij : Function.Bijective (wordZMod m w) := by
    induction w with
    | nil => exact Function.bijective_id
    | cons b w ih =>
      have hcomp : wordZMod m (b :: w) = wordZMod m w ∘ stepZMod m b := by
        ext x; simp [wordZMod]
      rw [hcomp]
      exact ih.comp (stepZMod_equiv hm b)
  let e : Equiv.Perm (ZMod m) := Equiv.ofBijective (wordZMod m w) hbij
  refine ⟨orderOf e, orderOf_pos e, fun x => ?_⟩
  have hpow : (e ^ orderOf e) x = x := by rw [pow_orderOf_eq_one]; rfl
  have hiter : ∀ k (y : ZMod m), (e ^ k) y = (wordZMod m w)^[k] y := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
      rfl
  rwa [hiter] at hpow

private lemma exists_word_mod_m {m : ℕ} (hm : Nat.Coprime m 6) (src dst : ZMod m) :
    ∃ w : List Bool, wordZMod m w src = dst := by
  have hm_pos : 0 < m := by
    by_contra h0; have : m = 0 := by omega
    subst this; simp at hm
  have : NeZero m := ⟨hm_pos.ne'⟩
  have h2 := two_mul_inv_zmod hm
  obtain ⟨d, hd1, hord⟩ := exists_order_word_zmod hm [true, false]
  -- W_step = [true, false]^(d-1) ++ [false, true] implements x ↦ x + 4⁻¹
  let W_step : List Bool := (List.replicate (d - 1) [true, false]).flatten ++ [false, true]
  have hW_step : ∀ x : ZMod m, wordZMod m W_step x = x + (2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹ := by
    intro x
    set y : ZMod m := (wordZMod m [true, false])^[d - 1] x
    have hEO_y : wordZMod m [true, false] y = x := by
      dsimp [y]
      rw [← Function.iterate_succ_apply' (wordZMod m [true, false]) (d - 1) x,
          Nat.succ_eq_add_one, Nat.sub_add_cancel hd1]
      exact hord x
    have hEO_formula : wordZMod m [true, false] y =
        (2 : ZMod m)⁻¹ * ((2 : ZMod m)⁻¹ * (3 * y + 1)) := by
      simp [wordZMod, stepZMod]
    have hOE_formula : wordZMod m [false, true] y =
        (2 : ZMod m)⁻¹ * (3 * ((2 : ZMod m)⁻¹ * y) + 1) := by
      simp [wordZMod, stepZMod]
    have hdiff : wordZMod m [false, true] y =
        wordZMod m [true, false] y + (2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹ := by
      rw [hEO_formula, hOE_formula]
      have h1 : (2 : ZMod m)⁻¹ * (3 * ((2 : ZMod m)⁻¹ * y) + 1) =
          (2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹ * (3 * y + 2) := by
        have h21 : (2 : ZMod m)⁻¹ * 1 = (2 : ZMod m)⁻¹ * ((2 : ZMod m)⁻¹ * 2) := by
          rw [mul_comm (2 : ZMod m)⁻¹ 2, h2]
        calc (2 : ZMod m)⁻¹ * (3 * ((2 : ZMod m)⁻¹ * y) + 1)
            = (2 : ZMod m)⁻¹ * (3 * ((2 : ZMod m)⁻¹ * y)) + (2 : ZMod m)⁻¹ * 1 := by ring
          _ = (2 : ZMod m)⁻¹ * (3 * ((2 : ZMod m)⁻¹ * y)) +
              (2 : ZMod m)⁻¹ * ((2 : ZMod m)⁻¹ * 2) := by rw [h21]
          _ = (2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹ * (3 * y + 2) := by ring
      rw [h1]; ring
    rw [show W_step = (List.replicate (d - 1) [true, false]).flatten ++ [false, true] from rfl,
        wordZMod_append, wordZMod_replicate_eq_iterate, hdiff, hEO_y]
  have hiter_step : ∀ k (x : ZMod m),
      wordZMod m ((List.replicate k W_step).flatten) x =
        x + (k : ZMod m) * ((2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹) := by
    intro k
    induction k with
    | zero => intro x; simp [wordZMod]
    | succ k ih =>
      intro x
      rw [List.replicate_succ, List.flatten_cons, wordZMod_append, hW_step, ih]
      push_cast; ring
  let k : ℕ := (4 * (dst - src)).val
  refine ⟨(List.replicate k W_step).flatten, ?_⟩
  rw [hiter_step k src]
  have hk_cast : (k : ZMod m) = 4 * (dst - src) := ZMod.natCast_zmod_val _
  rw [hk_cast]
  have h4inv : (4 : ZMod m) * ((2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹) = 1 := by
    calc (4 : ZMod m) * ((2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹)
        = (2 * (2 : ZMod m)⁻¹) * (2 * (2 : ZMod m)⁻¹) := by ring
      _ = 1 * 1 := by rw [h2]
      _ = 1 := by ring
  calc src + 4 * (dst - src) * ((2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹)
      = src + (dst - src) * ((4 : ZMod m) * ((2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹)) := by ring
    _ = src + (dst - src) * 1 := by rw [h4inv]
    _ = dst := by ring

private lemma wordNum_replicate_false (v : ℕ) : wordNum (List.replicate v false) = 0 := by
  induction v with
  | zero => rfl
  | succ v ih => simp [List.replicate_succ, wordNum, ih]

private lemma exists_ev_mod_three_pow (f r : ℕ) (hr : f = 0 ∨ r % 3 ≠ 0) :
    ∃ v : ℕ, ∀ u ≥ f, ∀ x : ℕ,
      FollowsWord (List.replicate u true ++ List.replicate v false) x →
      trajectory (u + v) x ≡ r [MOD 3 ^ f] := by
  rcases hr with rfl | hr3
  · exact ⟨0, fun _ _ _ _ => by simp [Nat.ModEq, Nat.mod_one]⟩
  · by_cases hf0 : f = 0
    · subst hf0; exact ⟨0, fun _ _ _ _ => by simp [Nat.ModEq, Nat.mod_one]⟩
    · have hf_pos : 0 < f := Nat.pos_of_ne_zero hf0
      have : NeZero (3 ^ f) := ⟨by positivity⟩
      have hcop_r : Nat.Coprime r (3 ^ f) := by
        have hcop3 : Nat.Coprime r 3 := by
          rw [Nat.coprime_iff_gcd_eq_one]
          have hd : Nat.gcd r 3 ∣ 3 := Nat.gcd_dvd_right r 3
          have hle : Nat.gcd r 3 ≤ 3 := Nat.le_of_dvd (by decide) hd
          have hne3 : Nat.gcd r 3 ≠ 3 := by
            intro h3
            have : 3 ∣ r := h3 ▸ Nat.gcd_dvd_left r 3
            omega
          have hne2 : Nat.gcd r 3 ≠ 2 := by
            intro h2; rw [h2] at hd; omega
          have hpos : 0 < Nat.gcd r 3 := Nat.gcd_pos_of_pos_right r (by decide)
          omega
        exact hcop3.pow_right f
      have hu_r : IsUnit (r : ZMod (3 ^ f)) := (ZMod.isUnit_iff_coprime r (3 ^ f)).mpr hcop_r
      let inv_r : ZMod (3 ^ f) := (hu_r.unit⁻¹ : (ZMod (3 ^ f))ˣ)
      have hr_inv : (r : ZMod (3 ^ f)) * inv_r = 1 := hu_r.mul_val_inv
      let c : ℕ := (-inv_r).val
      have hc_cop3 : Nat.gcd c 3 = 1 := by
        have hc_unit : IsUnit (c : ZMod (3 ^ f)) := by
          rw [ZMod.natCast_zmod_val]; exact hu_r.unit⁻¹.isUnit.neg
        have hc_cop : Nat.Coprime c (3 ^ f) := (ZMod.isUnit_iff_coprime c (3 ^ f)).mp hc_unit
        exact (hc_cop.coprime_dvd_right (dvd_pow_self 3 hf0)).gcd_eq_one
      obtain ⟨v, _, hv_mod⟩ := Collatz.Theory.two_generates_mod_pow_three hf_pos hc_cop3
      refine ⟨v, fun u hu x hfol => ?_⟩
      obtain ⟨hodd, hev⟩ := followsWord_append.mp hfol
      simp only [List.length_replicate] at hev
      -- After u ≥ f odd steps: 2^u * (z + 1) = 3^u * (x + 1), so z ≡ -1 (mod 3^f)
      set z := trajectory u x
      have hodd_pow : 2 ^ u * (z + 1) = 3 ^ u * (x + 1) :=
        all_odd_pow_formula u (followsWord_replicate_true_odd hodd)
      have hz_neg1 : (z : ZMod (3 ^ f)) = -1 := by
        have hcast : ((2 ^ u : ℕ) : ZMod (3 ^ f)) * ((z : ZMod (3 ^ f)) + 1) =
            ((3 ^ u : ℕ) : ZMod (3 ^ f)) * ((x : ZMod (3 ^ f)) + 1) := by
          have := congrArg (Nat.cast : ℕ → ZMod (3 ^ f)) hodd_pow
          simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using this
        have h3u0 : ((3 ^ u : ℕ) : ZMod (3 ^ f)) = 0 :=
          (ZMod.natCast_eq_zero_iff (3 ^ u) (3 ^ f)).mpr (Nat.pow_dvd_pow 3 hu)
        rw [h3u0, zero_mul] at hcast
        have h2u_unit : IsUnit ((2 ^ u : ℕ) : ZMod (3 ^ f)) :=
          (ZMod.isUnit_iff_coprime (2 ^ u) (3 ^ f)).mpr
            (((by decide : Nat.Coprime 2 3).pow_left u).pow_right f)
        let inv2u : ZMod (3 ^ f) := (h2u_unit.unit⁻¹ : (ZMod (3 ^ f))ˣ)
        have hz1 : (z : ZMod (3 ^ f)) + 1 = 0 := by
          have := congrArg (fun a => inv2u * a) hcast
          rw [← mul_assoc, h2u_unit.val_inv_mul, one_mul, mul_zero] at this
          exact this
        exact eq_neg_of_add_eq_zero_left hz1
      -- After v even steps from z: 2^v * y = z = -1 = 2^v * r in ZMod (3^f)
      have haff := followsWord_affine hev
      simp only [List.length_replicate, wordOddCount_replicate_false, pow_zero, one_mul,
        wordNum_replicate_false, add_zero] at haff
      rw [trajectory_add]
      have hy_cast : ((2 ^ v : ℕ) : ZMod (3 ^ f)) * (trajectory v z : ZMod (3 ^ f)) =
          (z : ZMod (3 ^ f)) := by
        simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod (3 ^ f)) haff
      have h2v_eq : ((2 ^ v : ℕ) : ZMod (3 ^ f)) = -inv_r := by
        have := (ZMod.natCast_eq_natCast_iff (2 ^ v) c (3 ^ f)).mpr hv_mod
        rwa [ZMod.natCast_zmod_val] at this
      have h2v_r : ((2 ^ v : ℕ) : ZMod (3 ^ f)) * (r : ZMod (3 ^ f)) = -1 := by
        rw [h2v_eq, neg_mul, mul_comm, hr_inv]
      have h2v_unit : IsUnit ((2 ^ v : ℕ) : ZMod (3 ^ f)) :=
        (ZMod.isUnit_iff_coprime (2 ^ v) (3 ^ f)).mpr
          (((by decide : Nat.Coprime 2 3).pow_left v).pow_right f)
      let inv2v : ZMod (3 ^ f) := (h2v_unit.unit⁻¹ : (ZMod (3 ^ f))ˣ)
      have hy_eq : (trajectory v z : ZMod (3 ^ f)) = (r : ZMod (3 ^ f)) := by
        have heq_mul : ((2 ^ v : ℕ) : ZMod (3 ^ f)) * (trajectory v z : ZMod (3 ^ f)) =
            ((2 ^ v : ℕ) : ZMod (3 ^ f)) * (r : ZMod (3 ^ f)) := by
          rw [hy_cast, hz_neg1, h2v_r]
        have := congrArg (fun a => inv2v * a) heq_mul
        rw [← mul_assoc, ← mul_assoc, h2v_unit.val_inv_mul, one_mul, one_mul] at this
        exact this
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hy_eq

/-- The fixed 7-step parity block forcing `z ≡ 99 (mod 128)`. -/
def word99 : List Bool := [true, true, false, false, false, false, false]

/-- The fixed 21-step parity block forcing all 11 SRS rules once `z ≥ 2000`. -/
def word11 : List Bool := word99 ++ List.replicate 14 true

private lemma follows_word99_mod128 {z : ℕ} (h : FollowsWord word99 z) :
    z % 128 = 99 ∧ trajectory 7 z = 7 + 9 * (z / 128) := by
  have haff := followsWord_affine h
  have hlen : word99.length = 7 := rfl
  have hodd : wordOddCount word99 = 2 := rfl
  have hnum : wordNum word99 = 5 := rfl
  rw [hlen, hodd, hnum] at haff
  -- 128 * trajectory 7 z = 9 * z + 5
  have hmod : (9 * (z % 128) + 5) % 128 = 0 := by omega
  have h99 : z % 128 = 99 := by
    have hlt : z % 128 < 128 := Nat.mod_lt z (by decide)
    omega
  refine ⟨h99, by omega⟩

private lemma follows_word11_fires_all_11 {z : ℕ} (hz : 2000 ≤ z) (h : FollowsWord word11 z) :
    ∀ tag : Fin 11, tag.1 ∈ (canonTrace 21 z).2 := by
  obtain ⟨h99, h14⟩ := followsWord_append.mp h
  have hlen99 : word99.length = 7 := rfl
  rw [hlen99] at h14
  obtain ⟨hzmod, hz7⟩ := follows_word99_mod128 h99
  have h0_7 : ∀ t < 8, t ∈ (canonTrace 3 z).2 := mod128_99_fires_0_to_7 (by omega) hzmod
  have hz7_ge : 100 ≤ trajectory 7 z := by omega
  have h8_10 := fourteen_odd_steps_fires_8_9_10 hz7_ge (followsWord_replicate_true_odd h14)
  have hadd : ∀ k₁ k₂ n, (canonTrace (k₁ + k₂) n).2 =
      (canonTrace k₁ n).2 ++ (canonTrace k₂ (trajectory k₁ n)).2 := by
    intro k₁
    induction k₁ with
    | zero => intro k₂ n; simp [canonTrace, trajectory]
    | succ k₁ ih =>
      intro k₂ n
      simp only [Nat.succ_add, canonTrace, canonStepTags_fst, trajectory_succ_eq, ih,
        List.append_assoc]
  intro tag
  by_cases ht : tag.1 < 8
  · have h21 : (21 : ℕ) = 3 + 18 := rfl
    rw [h21, hadd 3 18 z, List.mem_append]
    exact Or.inl (h0_7 tag.1 ht)
  · have h21 : (21 : ℕ) = 7 + 14 := rfl
    rw [h21, hadd 7 14 z, List.mem_append]
    right
    have hcases : tag.1 = 8 ∨ tag.1 = 9 ∨ tag.1 = 10 := by have := tag.2; omega
    rcases hcases with h8 | h9 | h10
    · rw [h8]; exact h8_10.1
    · rw [h9]; exact h8_10.2.1
    · rw [h10]; exact h8_10.2.2

/-- Factor any positive integer `N` into `2^e * 3^f * m` with `Nat.Coprime m 6`. -/
private lemma factor_two_three_coprime (N : ℕ) (hN : 0 < N) :
    ∃ e f m : ℕ, Nat.Coprime m 6 ∧ N = 2 ^ e * 3 ^ f * m := by
  let e := N.factorization 2
  let N1 := N / 2 ^ e
  have h2dvd : 2 ^ e ∣ N := Nat.ordProj_dvd N 2
  have hN1_eq : 2 ^ e * N1 = N := Nat.mul_div_cancel' h2dvd
  have hN1_pos : 0 < N1 := Nat.div_pos (Nat.le_of_dvd hN h2dvd) (Nat.pow_pos (by decide))
  have h2ndvd : ¬ 2 ∣ N1 := by
    intro hdvd
    have hpow : 2 ^ (e + 1) ∣ N := by
      rw [← hN1_eq, pow_succ]
      exact mul_dvd_mul_left (2 ^ e) hdvd
    have hle : e + 1 ≤ N.factorization 2 :=
      ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization hN.ne').mp hpow
    omega
  let f := N1.factorization 3
  let m := N1 / 3 ^ f
  have h3dvd : 3 ^ f ∣ N1 := Nat.ordProj_dvd N1 3
  have hm_eq : 3 ^ f * m = N1 := Nat.mul_div_cancel' h3dvd
  have h3ndvd : ¬ 3 ∣ m := by
    intro hdvd
    have hpow : 3 ^ (f + 1) ∣ N1 := by
      rw [← hm_eq, pow_succ]
      exact mul_dvd_mul_left (3 ^ f) hdvd
    have hle : f + 1 ≤ N1.factorization 3 :=
      ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hN1_pos.ne').mp hpow
    omega
  have h2ndvd_m : ¬ 2 ∣ m := fun hd => h2ndvd (dvd_trans hd (hm_eq ▸ dvd_mul_left m (3 ^ f)))
  have hcop : Nat.Coprime m 6 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hp_m : p ∣ m := dvd_trans hp_dvd (Nat.gcd_dvd_left m 6)
    have hp_6 : p ∣ 6 := dvd_trans hp_dvd (Nat.gcd_dvd_right m 6)
    have hp_le : p ≤ 6 := Nat.le_of_dvd (by decide) hp_6
    have hp_ge : 2 ≤ p := hp_prime.two_le
    have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact h2ndvd_m hp_m
    · exact h3ndvd hp_m
    · exact absurd hp_prime (by decide)
    · omega
    · exact absurd hp_prime (by decide)
  exact ⟨e, f, m, hcop, by rw [← hN1_eq, ← hm_eq]; ring⟩

/-- Specification of a steered trajectory segment for one candidate `(j, q)`. -/
private structure SteeredSpec (b : ℕ) (hb : 2 ≤ b) (P : ℕ) (U : List (Fin b)) (j q : ℕ) where
  h : ℕ
  W_pre : List Bool
  W_rest : List Bool
  E0 : ℕ
  hlen_pre : W_pre.length = h
  hE0_ge : j + (repMSB b hb (P + 1)).length + U.length + 2 ≤ E0
  hslope_lo :
    ((evalMSB b (⟨1, by omega⟩ :: U) : ℝ) + 1 / 4) <
      ((3 : ℝ) ^ wordOddCount (W_pre ++ word11 ++ W_rest) /
        (2 : ℝ) ^ (W_pre ++ word11 ++ W_rest).length) * ((P * b ^ j : ℕ) : ℝ) / (b : ℝ) ^ E0
  hslope_hi :
    ((3 : ℝ) ^ wordOddCount (W_pre ++ word11 ++ W_rest) /
      (2 : ℝ) ^ (W_pre ++ word11 ++ W_rest).length) * ((P * b ^ j : ℕ) : ℝ) / (b : ℝ) ^ E0 <
    ((evalMSB b (⟨1, by omega⟩ :: U) : ℝ) + 3 / 4)

private def SteeredValid {b : ℕ} {hb : 2 ≤ b} {P : ℕ} {U : List (Fin b)}
    (X0 M : ℕ) (j q : ℕ) (sp : SteeredSpec b hb P U j q) : Prop :=
  let W := sp.W_pre ++ word11 ++ sp.W_rest
  let r_low := evalMSB b (U ++ [⟨1, by omega⟩])
  ∀ t : ℕ,
    FollowsWord W (b ^ j * (X0 + M * t) + q) ∧
    trajectory W.length (b ^ j * (X0 + M * t) + q) ≡ r_low [MOD b ^ (U.length + 1)]

private lemma steeredValid_refine {b : ℕ} {hb : 2 ≤ b} {P : ℕ} {U : List (Fin b)}
    {X0 M t_sol M_step j q : ℕ} {sp : SteeredSpec b hb P U j q}
    (hv : SteeredValid X0 M j q sp) :
    SteeredValid (X0 + M * t_sol) (M * M_step) j q sp := by
  intro t
  have heq : X0 + M * t_sol + M * M_step * t = X0 + M * (t_sol + M_step * t) := by ring
  rw [heq]
  exact hv (t_sol + M_step * t)

/-- Refine an arithmetic progression `X = X0 + M * t` so that candidate `(j, q)` follows a
steered expanding word firing all 11 SRS rules and hitting both the target leading and trailing
base-`b` cylinders containing `U`. -/
private lemma refine_progression_one {b : ℕ} (hb : 2 ≤ b) {P : ℕ} (hP : 1 ≤ P)
    (U : List (Fin b)) (X0 M : ℕ) (hM : 0 < M) (j q : ℕ) :
    ∃ (t_sol M_step : ℕ) (sp : SteeredSpec b hb P U j q),
      0 < M_step ∧ SteeredValid (X0 + M * t_sol) (M * M_step) j q sp := by
  -- 1. Factor b^j * M = 2^h * A with A odd
  have hbjM_pos : 0 < b ^ j * M := Nat.mul_pos (Nat.pow_pos (by omega)) hM
  let h : ℕ := (b ^ j * M).factorization 2
  let A : ℕ := (b ^ j * M) / 2 ^ h
  have h2h_dvd : 2 ^ h ∣ b ^ j * M := Nat.ordProj_dvd (b ^ j * M) 2
  have h2hA : 2 ^ h * A = b ^ j * M := Nat.mul_div_cancel' h2h_dvd
  have hA_odd : A % 2 = 1 := by
    by_contra hnot
    have h2dvd : 2 ∣ A := by omega
    have hpow : 2 ^ (h + 1) ∣ b ^ j * M := by
      rw [← h2hA, pow_succ]; exact mul_dvd_mul_left (2 ^ h) h2dvd
    have hle : h + 1 ≤ (b ^ j * M).factorization 2 :=
      ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization hbjM_pos.ne').mp hpow
    omega
  -- First h parity steps of x(t) = b^j * X0 + q + (2^h * A) * t are independent of t!
  let x0 := b ^ j * X0 + q
  obtain ⟨W_pre, hlen_pre, hW_pre0⟩ := exists_word_of_len h x0
  have hW_pre_all : ∀ t : ℕ, FollowsWord W_pre (b ^ j * (X0 + M * t) + q) := by
    intro t
    have hmod : b ^ j * (X0 + M * t) + q ≡ x0 [MOD 2 ^ W_pre.length] := by
      rw [hlen_pre]
      have heq : b ^ j * (X0 + M * t) + q = x0 + 2 ^ h * (A * t) := by
        dsimp [x0]; rw [mul_add, ← mul_assoc, ← h2hA]; ring
      rw [heq]
      change (x0 + 2 ^ h * (A * t)) % 2 ^ h = x0 % 2 ^ h
      rw [Nat.add_mul_mod_self_left]
    exact (followsWord_of_modEq hmod).mpr hW_pre0
  -- After h steps: trajectory h (x(t)) = z0 + A1 * t with A1 = 3^(wordOddCount W_pre) * A odd!
  let z0 := trajectory h x0
  let A1 := 3 ^ wordOddCount W_pre * A
  have hA1_odd : A1 % 2 = 1 := by
    have h3odd : 3 ^ wordOddCount W_pre % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    dsimp [A1]; rw [Nat.mul_mod, h3odd, hA_odd]
  have htraj_h : ∀ t : ℕ, trajectory h (b ^ j * (X0 + M * t) + q) = z0 + A1 * t := by
    intro t
    have haff0 := followsWord_affine hW_pre0
    have hafft := followsWord_affine (hW_pre_all t)
    rw [hlen_pre] at haff0 hafft
    have heq : b ^ j * (X0 + M * t) + q = x0 + 2 ^ h * (A * t) := by
      dsimp [x0]; rw [mul_add, ← mul_assoc, ← h2hA]; ring
    rw [heq] at hafft
    have h2h_eq : 2 ^ h * trajectory h (x0 + 2 ^ h * (A * t)) = 2 ^ h * (z0 + A1 * t) := by
      calc 2 ^ h * trajectory h (x0 + 2 ^ h * (A * t))
          = 3 ^ wordOddCount W_pre * (x0 + 2 ^ h * (A * t)) + wordNum W_pre := hafft
        _ = (3 ^ wordOddCount W_pre * x0 + wordNum W_pre) + 2 ^ h * (A1 * t) := by
            dsimp [A1]; ring
        _ = 2 ^ h * z0 + 2 ^ h * (A1 * t) := by rw [← haff0]
        _ = 2 ^ h * (z0 + A1 * t) := by ring
    rw [← heq] at h2h_eq
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) h2h_eq
  -- 2. Factor b^(U.length + 1) = 2^e * 3^f * m with gcd(m, 6) = 1
  let G := U.length + 1
  obtain ⟨e, f, m, hm_cop, hfac⟩ := factor_two_three_coprime (b ^ G) (Nat.pow_pos (by omega))
  have hm_pos : 0 < m := by
    by_contra h0; have : m = 0 := by omega
    subst this; simp at hm_cop
  let r_low : ℕ := evalMSB b (U ++ [⟨1, by omega⟩])
  have hr_low_3 : f = 0 ∨ r_low % 3 ≠ 0 := by
    by_cases hf0 : f = 0
    · exact Or.inl hf0
    · right
      have h3dvd_bG : 3 ∣ b ^ G := by
        rw [hfac]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 hf0) _) _
      have h3dvd_b : 3 ∣ b := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3dvd_bG
      have hr_eq : r_low = evalMSB b U * b + 1 := by
        dsimp [r_low]; rw [evalMSB_append]; simp [evalMSB]
      have hbmod : b % 3 = 0 := Nat.mod_eq_zero_of_dvd h3dvd_b
      rw [hr_eq, Nat.add_mod, Nat.mul_mod, hbmod]
      omega
  -- 3. Choose v for mod 3^f control, W_corr for mod m control, and d_O = order of O mod m
  obtain ⟨v, hv_spec⟩ := exists_ev_mod_three_pow f r_low hr_low_3
  obtain ⟨d_O, hdO1, hdO_spec⟩ := exists_order_word_zmod hm_cop [true]
  let src_m : ZMod m := wordZMod m word11 (z0 : ZMod m)
  let dst_m : ZMod m := (2 : ZMod m) ^ v * (r_low : ZMod m)
  obtain ⟨W_corr, hW_corr⟩ := exists_word_mod_m hm_cop src_m dst_m
  -- 4. Choose k (with d_O * k ≥ f) and E0 via Kronecker density for the high digits
  let W_fixed : List Bool := W_pre ++ word11 ++ W_corr ++ List.replicate v false
  let α0 : ℝ := ((3 : ℝ) ^ wordOddCount W_fixed / (2 : ℝ) ^ W_fixed.length) * ((P * b ^ j : ℕ) : ℝ)
  have hα0_pos : 0 < α0 := by
    dsimp [α0]
    have hPbj : 0 < P * b ^ j := Nat.mul_pos hP (Nat.pow_pos (by omega))
    have : (0 : ℝ) < ((P * b ^ j : ℕ) : ℝ) := by exact_mod_cast hPbj
    positivity
  let V_val : ℕ := evalMSB b (⟨1, by omega⟩ :: U)
  have hV_lo_pos : (0 : ℝ) < ((V_val : ℝ) + 1 / 4) / α0 := by positivity
  have hV_lt : ((V_val : ℝ) + 1 / 4) / α0 < ((V_val : ℝ) + 3 / 4) / α0 :=
    div_lt_div_of_pos_right (by linarith) hα0_pos
  obtain ⟨k, E0, hk_ge, hE0_ge, hk_lo, hk_hi⟩ :=
    kronecker_density_three_halves hb hdO1 hV_lo_pos hV_lt f
      (j + (repMSB b hb (P + 1)).length + U.length + 2)
  let u : ℕ := d_O * k
  have hu_ge_f : f ≤ u := by
    calc f ≤ 1 * k := by omega
      _ ≤ d_O * k := Nat.mul_le_mul_right k hdO1
  let W_rest : List Bool := W_corr ++ List.replicate u true ++ List.replicate v false
  let W_body : List Bool := word11 ++ W_rest
  -- 5. Force FollowsWord W_body (z0 + A1 * t) and terminal residue ≡ r_low (mod 2^e) via 2-adic lift
  obtain ⟨z_star, hz_star⟩ := exists_mod_for_word_and_end W_body r_low e
  set M2 := 2 ^ (W_body.length + e)
  have hcopA1 : Nat.Coprime A1 M2 := by
    have hcop2 : Nat.Coprime A1 2 := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd : Nat.gcd A1 2 ∣ 2 := Nat.gcd_dvd_right A1 2
      have hle : Nat.gcd A1 2 ≤ 2 := Nat.le_of_dvd (by decide) hd
      have hne2 : Nat.gcd A1 2 ≠ 2 := by
        intro h2; have : 2 ∣ A1 := h2 ▸ Nat.gcd_dvd_left A1 2; omega
      have hpos : 0 < Nat.gcd A1 2 := Nat.gcd_pos_of_pos_right A1 (by decide)
      omega
    exact hcop2.pow_right _
  have huA1 : IsUnit (A1 : ZMod M2) := (ZMod.isUnit_iff_coprime A1 M2).mpr hcopA1
  let invA1 : ZMod M2 := (huA1.unit⁻¹ : (ZMod M2)ˣ)
  let t2 : ℕ := (invA1 * ((z_star : ZMod M2) - (z0 : ZMod M2))).val
  have ht2_mod : z0 + A1 * t2 ≡ z_star [MOD M2] := by
    have hcast : ((z0 + A1 * t2 : ℕ) : ZMod M2) = (z_star : ZMod M2) := by
      push_cast
      dsimp [t2]
      rw [ZMod.natCast_zmod_val, ← mul_assoc, huA1.mul_val_inv, one_mul]
      ring
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  -- Combine t ≡ 0 (mod m) and t ≡ t2 (mod M2) by CRT since gcd(m, M2) = 1
  have hcop_m2 : Nat.Coprime m M2 := (hm_cop.coprime_dvd_right (by decide : 2 ∣ 6)).pow_right _
  let t_sol : ℕ := (Nat.chineseRemainder hcop_m2 0 t2).1
  have ht_m : t_sol ≡ 0 [MOD m] := (Nat.chineseRemainder hcop_m2 0 t2).2.1
  have ht_2 : t_sol ≡ t2 [MOD M2] := (Nat.chineseRemainder hcop_m2 0 t2).2.2
  let M_step : ℕ := m * M2
  have hM_step_pos : 0 < M_step := Nat.mul_pos hm_pos (Nat.pow_pos (by decide))
  -- Verify the slope inequality matches W_pre ++ word11 ++ W_rest
  have hslope_eq :
      ((3 : ℝ) ^ wordOddCount (W_pre ++ word11 ++ W_rest) /
        (2 : ℝ) ^ (W_pre ++ word11 ++ W_rest).length) * ((P * b ^ j : ℕ) : ℝ) / (b : ℝ) ^ E0 =
      α0 * (((3 / 2 : ℝ) ^ d_O) ^ k / (b : ℝ) ^ E0) := by
    have hodd_eq : wordOddCount (W_pre ++ word11 ++ W_rest) = wordOddCount W_fixed + u := by
      simp only [W_rest, W_fixed, wordOddCount_append, wordOddCount_replicate_true,
        wordOddCount_replicate_false]
      omega
    have hlen_eq : (W_pre ++ word11 ++ W_rest).length = W_fixed.length + u := by
      simp only [W_rest, W_fixed, List.length_append, List.length_replicate]
      omega
    rw [hodd_eq, hlen_eq, pow_add, pow_add, ← pow_mul, div_pow]
    dsimp [α0, u]
    have h2f : (2 : ℝ) ^ W_fixed.length ≠ 0 := by positivity
    have h2u : (2 : ℝ) ^ (d_O * k) ≠ 0 := by positivity
    have hbE : (b : ℝ) ^ E0 ≠ 0 := by positivity
    field_simp [h2f, h2u, hbE]
  let sp : SteeredSpec b hb P U j q := {
    h := h
    W_pre := W_pre
    W_rest := W_rest
    E0 := E0
    hlen_pre := hlen_pre
    hE0_ge := hE0_ge
    hslope_lo := by rw [hslope_eq]; exact (div_lt_iff₀ hα0_pos).mp hk_lo |> fun h => by linarith
    hslope_hi := by rw [hslope_eq]; exact (lt_div_iff₀ hα0_pos).mp hk_hi |> fun h => by linarith
  }
  refine ⟨t_sol, M_step, sp, hM_step_pos, fun t => ?_⟩
  set t' := t_sol + M_step * t
  have hx_eq : b ^ j * (X0 + M * t_sol + M * M_step * t) + q = b ^ j * (X0 + M * t') + q := by
    dsimp [t']; ring
  rw [hx_eq]
  have hpre_t := hW_pre_all t'
  have hzh := htraj_h t'
  have ht'_2 : z0 + A1 * t' ≡ z_star [MOD M2] := by
    have h1 : t' ≡ t2 [MOD M2] := by
      have hdiv : M2 ∣ M_step * t := dvd_mul_of_dvd_left (dvd_mul_left M2 m) t
      have h0 : M_step * t ≡ 0 [MOD M2] := Nat.modEq_zero_iff_dvd.mpr hdiv
      simpa using ht_2.add h0
    exact ((h1.mul_left A1).add_left z0).trans ht2_mod
  obtain ⟨hbody_t, hend_2e⟩ := hz_star (z0 + A1 * t') ht'_2
  have hW_full : FollowsWord (W_pre ++ word11 ++ W_rest) (b ^ j * (X0 + M * t') + q) := by
    rw [List.append_assoc, followsWord_append, hlen_pre, hzh]
    exact ⟨hpre_t, hbody_t⟩
  refine ⟨hW_full, ?_⟩
  -- Prove trajectory W.length x ≡ r_low [MOD b^G] by CRT on 2^e, 3^f, m
  set y := trajectory (W_pre ++ word11 ++ W_rest).length (b ^ j * (X0 + M * t') + q)
  have hy_body : y = trajectory W_body.length (z0 + A1 * t') := by
    dsimp [y, W_body]
    rw [List.append_assoc, List.length_append, trajectory_add, hlen_pre, hzh]
  -- (a) mod 2^e
  have hy_2e : y ≡ r_low [MOD 2 ^ e] := hy_body ▸ hend_2e
  -- (b) mod 3^f
  have hy_3f : y ≡ r_low [MOD 3 ^ f] := by
    have hsplit : W_body = (word11 ++ W_corr) ++ (List.replicate u true ++ List.replicate v false) := by
      simp [W_body, W_rest, List.append_assoc]
    rw [hsplit] at hbody_t
    obtain ⟨_, htail⟩ := followsWord_append.mp hbody_t
    have hy_tail : y = trajectory (u + v) (trajectory (word11 ++ W_corr).length (z0 + A1 * t')) := by
      rw [hy_body, hsplit, List.length_append, trajectory_add]
      simp [List.length_append, List.length_replicate]
    rw [hy_tail]
    exact hv_spec u hu_ge_f _ htail
  -- (c) mod m
  have hy_m : y ≡ r_low [MOD m] := by
    have ht'_m : t' ≡ 0 [MOD m] := by
      have hdiv : m ∣ M_step * t := dvd_mul_of_dvd_left (dvd_mul_right m M2) t
      have h0 : M_step * t ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr hdiv
      simpa using ht_m.add h0
    have hz_m : ((z0 + A1 * t' : ℕ) : ZMod m) = (z0 : ZMod m) := by
      have hmod : z0 + A1 * t' ≡ z0 [MOD m] := by
        simpa using (ht'_m.mul_left A1).add_left z0
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    have hy_zmod : (y : ZMod m) = wordZMod m W_body (z0 : ZMod m) := by
      rw [hy_body, wordZMod_eq_trajectory hm_cop hbody_t, hz_m]
    have hOu_id : ∀ z : ZMod m, wordZMod m (List.replicate u true) z = z := by
      have hflat : ∀ n : ℕ, List.replicate n true = (List.replicate n [true]).flatten := by
        intro n; induction n with
        | zero => rfl
        | succ n ihn => rw [List.replicate_succ, List.replicate_succ, List.flatten_cons,
            List.singleton_append, ihn]
      have hstep_dO : ∀ z : ZMod m, wordZMod m (List.replicate d_O true) z = z := by
        intro z
        rw [hflat d_O, wordZMod_replicate_eq_iterate]
        exact hdO_spec z
      have hgen : ∀ n : ℕ, ∀ z : ZMod m, wordZMod m (List.replicate (d_O * n) true) z = z := by
        intro n
        induction n with
        | zero => intro z; simp [wordZMod]
        | succ n ihn =>
          intro z
          rw [Nat.mul_succ, List.replicate_add, wordZMod_append, ihn, hstep_dO]
      exact hgen k
    have hEv : ∀ z : ZMod m, wordZMod m (List.replicate v false) z = ((2 : ZMod m)⁻¹) ^ v * z := by
      have hgen : ∀ n : ℕ, ∀ z : ZMod m,
          wordZMod m (List.replicate n false) z = ((2 : ZMod m)⁻¹) ^ n * z := by
        intro n
        induction n with
        | zero => intro z; simp [wordZMod]
        | succ n ihn =>
          intro z
          rw [List.replicate_succ, show false :: List.replicate n false =
              [false] ++ List.replicate n false from rfl, wordZMod_append, ihn]
          simp only [wordZMod, List.foldl_cons, List.foldl_nil, stepZMod, Bool.false_eq_true,
            ↓reduceIte, pow_succ]
          ring
      exact hgen v
    have h2inv := two_mul_inv_zmod hm_cop
    have h2v_inv : ((2 : ZMod m)⁻¹) ^ v * (2 : ZMod m) ^ v = 1 := by
      rw [← mul_pow, mul_comm, h2inv, one_pow]
    have hWbody_eval : wordZMod m W_body (z0 : ZMod m) = (r_low : ZMod m) := by
      simp only [W_body, W_rest, wordZMod_append]
      change wordZMod m (List.replicate v false)
        (wordZMod m (List.replicate u true) (wordZMod m W_corr src_m)) = (r_low : ZMod m)
      rw [hW_corr, hOu_id, hEv]
      dsimp [dst_m]
      rw [← mul_assoc, h2v_inv, one_mul]
    rw [hWbody_eval] at hy_zmod
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hy_zmod
  -- Combine mod 2^e, mod 3^f, mod m into mod b^G
  have hcop23 : Nat.Coprime (2 ^ e) (3 ^ f) :=
    ((by decide : Nat.Coprime 2 3).pow_left e).pow_right f
  have hy_23 : y ≡ r_low [MOD 2 ^ e * 3 ^ f] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop23).mp ⟨hy_2e, hy_3f⟩
  have hcop23m : Nat.Coprime (2 ^ e * 3 ^ f) m :=
    ((hm_cop.coprime_dvd_right (by decide : 2 ∣ 6)).pow_right e).symm.mul_left
      ((hm_cop.coprime_dvd_right (by decide : 3 ∣ 6)).pow_right f).symm
  have hy_all : y ≡ r_low [MOD 2 ^ e * 3 ^ f * m] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop23m).mp ⟨hy_23, hy_m⟩
  rwa [← hfac] at hy_all

/-- Refine one arithmetic progression simultaneously for every `(j, q)` in a finite list. -/
private lemma refine_progression_list {b : ℕ} (hb : 2 ≤ b) {P : ℕ} (hP : 1 ≤ P)
    (U : List (Fin b)) (cands : List (ℕ × ℕ)) :
    ∃ (X0 M : ℕ), 0 < M ∧
      ∀ jq ∈ cands, ∃ sp : SteeredSpec b hb P U jq.1 jq.2, SteeredValid X0 M jq.1 jq.2 sp := by
  induction cands with
  | nil => exact ⟨0, 1, by decide, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons jq rest ih =>
    obtain ⟨X0, M, hM, hrest⟩ := ih
    obtain ⟨t_sol, M_step, sp, hM_step, hsp⟩ :=
      refine_progression_one hb hP U X0 M hM jq.1 jq.2
    refine ⟨X0 + M * t_sol, M * M_step, Nat.mul_pos hM hM_step, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨sp, hsp⟩
    · obtain ⟨sp', hsp'⟩ := hrest p hmem
      exact ⟨sp', steeredValid_refine hsp'⟩

/-- **Simultaneous Expanding Marked-Segment Pumping Lemma (Moonshot #5, Lemma 2):**
For every base `b ≥ 2`, every `Rich b hb D`, and every finite digit word `U`, there exist `x, y`
with `D x` such that:
1. `MarkedCanonicalSegment tag x y` holds for EVERY rule tag `tag : Fin 11`,
2. `repMSB b hb y` contains `U` internally inside its unmatched leading prefix (for left padding),
3. `repMSB b hb y` contains `U` inside its unmatched trailing suffix (for right padding). -/
theorem simultaneous_expanding_marked_segment {b : ℕ} (hb : 2 ≤ b)
    {D : ℕ → Prop} (hD : Rich b hb D) (U : List (Fin b)) :
    ∃ x y : ℕ, D x ∧
      (∀ tag : Fin 11, MarkedCanonicalSegment tag x y) ∧
      (∃ d : Fin b, d.1 ≠ 0 ∧ ∃ α β s_low : List (Fin b),
        s_low.length = (repMSB b hb x).length ∧
        repMSB b hb y = (d :: (α ++ U ++ β)) ++ s_low) ∧
      (∃ p_high α β : List (Fin b),
        ValidMSB b p_high ∧ p_high.length = (repMSB b hb x).length ∧
        repMSB b hb y = p_high ++ (α ++ U ++ β)) := by
  obtain ⟨p, B, hp_valid, hp_rich⟩ := hD
  let P : ℕ := evalMSB b p
  have hP : 1 ≤ P := evalMSB_pos_of_valid hb hp_valid
  -- Enumerate all candidate pairs (j, q) with j ≤ B and q < b^j
  let cands : List (ℕ × ℕ) :=
    (List.range (B + 1)).flatMap (fun j => (List.range (b ^ j)).map (fun q => (j, q)))
  obtain ⟨X0, M, hM, hsteer⟩ := refine_progression_list hb hP U cands
  -- Pick one large L so that X = P * b^L + δ satisfies ALL finite margin/floor bounds simultaneously
  -- For each candidate, choose a finite bound L_cand; take L = max over all candidates + safety
  let V : List (Fin b) := ⟨1, by omega⟩ :: U
  have hV_valid : ValidMSB b V := by simp [V, ValidMSB]
  let V_val : ℕ := evalMSB b V
  have hcand_thresh : ∀ jq ∈ cands,
      ∃ sp : SteeredSpec b hb P U jq.1 jq.2, SteeredValid X0 M jq.1 jq.2 sp ∧
      ∃ L0 : ℕ, ∀ L ≥ L0, ∀ t : ℕ,
        let X := X0 + M * t
        P * b ^ L ≤ X → X < P * b ^ L + M →
        let x := b ^ jq.1 * X + jq.2
        let W := sp.W_pre ++ word11 ++ sp.W_rest
        let y := trajectory W.length x
        (∀ i < W.length, 1 < trajectory i x) ∧
        2000 ≤ trajectory sp.h x ∧
        V_val * b ^ (L + sp.E0) ≤ y ∧
        y < (V_val + 1) * b ^ (L + sp.E0) ∧
        b ^ (U.length + 1) ≤ y ∧
        1 < x ∧ 1 < y := by
    intro jq hjq
    obtain ⟨sp, hsp⟩ := hsteer jq hjq
    refine ⟨sp, hsp, ?_⟩
    let W := sp.W_pre ++ word11 ++ sp.W_rest
    let α : ℝ := (3 : ℝ) ^ wordOddCount W / (2 : ℝ) ^ W.length
    have hα_pos : 0 < α := by positivity
    set errNum : ℝ := α * ((b ^ jq.1 * M + jq.2 : ℕ) : ℝ) +
      (wordNum W : ℝ) / (2 : ℝ) ^ W.length + 1
    have herr_pos : 0 < errNum := by positivity
    obtain ⟨L1, hL1⟩ : ∃ L1 : ℕ, 4 * errNum < (b : ℝ) ^ L1 := by
      obtain ⟨N, hN⟩ := exists_nat_gt (4 * errNum)
      refine ⟨N + 1, ?_⟩
      have h2pow : (N + 1 : ℕ) ≤ 2 ^ (N + 1) := le_of_lt Nat.lt_two_pow_self
      have hbpow : 2 ^ (N + 1) ≤ b ^ (N + 1) := Nat.pow_le_pow_left hb _
      have hcast : ((N + 1 : ℕ) : ℝ) ≤ (b : ℝ) ^ (N + 1) := by exact_mod_cast le_trans h2pow hbpow
      push_cast at hcast; linarith
    let B_nat : ℕ := X0 + M + 2000 * 2 ^ W.length + b ^ (U.length + 1) + 2
    let L0 : ℕ := max L1 B_nat
    refine ⟨L0, fun L hL t hXlo hXhi => ?_⟩
    have hbL_ge_nat : B_nat ≤ b ^ L := by
      have h1 : B_nat ≤ L := le_trans (le_max_right _ _) hL
      have h2 : L ≤ 2 ^ L := le_of_lt Nat.lt_two_pow_self
      have h3 : 2 ^ L ≤ b ^ L := Nat.pow_le_pow_left hb L
      omega
    have hbL_gt_err : 4 * errNum < (b : ℝ) ^ L := by
      have hle : (b : ℝ) ^ L1 ≤ (b : ℝ) ^ L :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) (le_trans (le_max_left _ _) hL)
      linarith
    dsimp only
    set X := X0 + M * t
    set x := b ^ jq.1 * X + jq.2
    set y := trajectory W.length x
    have hfol : FollowsWord W x := (hsp t).1
    have hx_ge : 2000 * 2 ^ W.length ≤ x := by
      have h1 : b ^ L ≤ X := by
        have : 1 * b ^ L ≤ P * b ^ L := Nat.mul_le_mul_right _ hP
        omega
      have h2 : X ≤ x := by
        have hbj : 1 ≤ b ^ jq.1 := Nat.one_le_pow _ _ (by omega)
        have : 1 * X ≤ b ^ jq.1 * X := Nat.mul_le_mul_right _ hbj
        omega
      dsimp [B_nat] at hbL_ge_nat; omega
    -- Every single step T drops by at most a factor of 2: 2 * T z ≥ z - 1 (in fact for z ≥ 2, 2 * T z ≥ z!)
    have hstep_drop : ∀ k z, z / 2 ^ k ≤ trajectory k z := by
      intro k
      induction k with
      | zero => intro z; simp [trajectory]
      | succ k ih =>
        intro z
        rw [trajectory_succ_eq, pow_succ', ← Nat.div_div_eq_div_mul]
        have hTz : z / 2 ≤ T z := by unfold T; split_ifs <;> omega
        exact le_trans (Nat.div_le_div_right hTz) (ih (T z))
    have htraj_ge : ∀ i ≤ W.length, 2000 ≤ trajectory i x := by
      intro i hi
      have hpow : 2 ^ i ≤ 2 ^ W.length := Nat.pow_le_pow_right (by decide) hi
      have hdiv : 2000 ≤ x / 2 ^ i := by
        rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))]
        have : 2000 * 2 ^ i ≤ 2000 * 2 ^ W.length := Nat.mul_le_mul_left 2000 hpow
        omega
      exact le_trans hdiv (hstep_drop i x)
    have haff : (2 : ℝ) ^ W.length * (y : ℝ) = (3 : ℝ) ^ wordOddCount W * (x : ℝ) + (wordNum W : ℝ) := by
      exact_mod_cast followsWord_affine hfol
    have hy_eq : (y : ℝ) = α * (x : ℝ) + (wordNum W : ℝ) / (2 : ℝ) ^ W.length := by
      have h2ne : (2 : ℝ) ^ W.length ≠ 0 := by positivity
      dsimp [α]; field_simp [h2ne]; linarith
    have hbLE_pos : (0 : ℝ) < (b : ℝ) ^ (L + sp.E0) := by positivity
    have hbL_pos : (0 : ℝ) < (b : ℝ) ^ L := by positivity
    have hbE0_pos : (0 : ℝ) < (b : ℝ) ^ sp.E0 := by positivity
    have hbE0_ge1 : (1 : ℝ) ≤ (b : ℝ) ^ sp.E0 := by
      exact_mod_cast Nat.one_le_pow sp.E0 b (by omega)
    have hmain_lo := sp.hslope_lo
    have hmain_hi := sp.hslope_hi
    have hx_loR : ((P * b ^ jq.1 : ℕ) : ℝ) * (b : ℝ) ^ L ≤ (x : ℝ) := by
      have hnat : P * b ^ jq.1 * b ^ L ≤ x := by
        calc P * b ^ jq.1 * b ^ L = b ^ jq.1 * (P * b ^ L) := by ring
          _ ≤ b ^ jq.1 * X := Nat.mul_le_mul_left _ hXlo
          _ ≤ x := Nat.le_add_right _ _
      exact_mod_cast hnat
    have hx_hiR : (x : ℝ) ≤ ((P * b ^ jq.1 : ℕ) : ℝ) * (b : ℝ) ^ L + ((b ^ jq.1 * M + jq.2 : ℕ) : ℝ) := by
      have hnat : x ≤ P * b ^ jq.1 * b ^ L + (b ^ jq.1 * M + jq.2) := by
        have : b ^ jq.1 * X ≤ b ^ jq.1 * (P * b ^ L + M) := Nat.mul_le_mul_left _ (le_of_lt hXhi)
        calc x = b ^ jq.1 * X + jq.2 := rfl
          _ ≤ b ^ jq.1 * (P * b ^ L + M) + jq.2 := Nat.add_le_add_right this _
          _ = P * b ^ jq.1 * b ^ L + (b ^ jq.1 * M + jq.2) := by ring
      exact_mod_cast hnat
    have hdiv_main : (α * (((P * b ^ jq.1 : ℕ) : ℝ) * (b : ℝ) ^ L)) / (b : ℝ) ^ (L + sp.E0) =
        α * ((P * b ^ jq.1 : ℕ) : ℝ) / (b : ℝ) ^ sp.E0 := by
      rw [pow_add]; field_simp [hbL_pos.ne', hbE0_pos.ne']
    have hy_div_lo : (V_val : ℝ) < (y : ℝ) / (b : ℝ) ^ (L + sp.E0) := by
      have h1 : α * (((P * b ^ jq.1 : ℕ) : ℝ) * (b : ℝ) ^ L) ≤ (y : ℝ) := by
        rw [hy_eq]
        have hwn : (0 : ℝ) ≤ (wordNum W : ℝ) / (2 : ℝ) ^ W.length := by positivity
        nlinarith
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hbLE_pos)
      rw [hdiv_main] at h2
      dsimp [α, W, V_val, V] at h2 hmain_lo ⊢
      linarith
    have hy_div_hi : (y : ℝ) / (b : ℝ) ^ (L + sp.E0) < (V_val : ℝ) + 1 := by
      have h1 : (y : ℝ) ≤ α * (((P * b ^ jq.1 : ℕ) : ℝ) * (b : ℝ) ^ L) + errNum := by
        rw [hy_eq]; dsimp [errNum]; nlinarith
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hbLE_pos)
      rw [add_div, hdiv_main] at h2
      have herr_small : errNum / (b : ℝ) ^ (L + sp.E0) < 1 / 4 := by
        rw [pow_add]
        have hden : (b : ℝ) ^ L ≤ (b : ℝ) ^ L * (b : ℝ) ^ sp.E0 :=
          le_mul_of_one_le_right (le_of_lt hbL_pos) hbE0_ge1
        rw [div_lt_iff₀ (mul_pos hbL_pos hbE0_pos)]
        linarith
      dsimp [α, W, V_val, V] at h2 hmain_hi ⊢
      linarith
    have hy_loN : V_val * b ^ (L + sp.E0) ≤ y := by
      have : ((V_val * b ^ (L + sp.E0) : ℕ) : ℝ) < (y : ℝ) := by
        push_cast; exact (lt_div_iff₀ hbLE_pos).mp hy_div_lo
      exact_mod_cast le_of_lt this
    have hy_hiN : y < (V_val + 1) * b ^ (L + sp.E0) := by
      have : (y : ℝ) < (((V_val + 1) * b ^ (L + sp.E0) : ℕ) : ℝ) := by
        push_cast; exact (div_lt_iff₀ hbLE_pos).mp hy_div_hi
      exact_mod_cast this
    have hV_pos : 1 ≤ V_val := evalMSB_pos_of_valid hb hV_valid
    have hy_ge_bG : b ^ (U.length + 1) ≤ y := by
      have hE : U.length + 1 ≤ L + sp.E0 := by have := sp.hE0_ge; omega
      have hpow : b ^ (U.length + 1) ≤ b ^ (L + sp.E0) := Nat.pow_le_pow_right (by omega) hE
      have h1 : 1 * b ^ (L + sp.E0) ≤ V_val * b ^ (L + sp.E0) := Nat.mul_le_mul_right _ hV_pos
      omega
    have hsp_h_le : sp.h ≤ W.length := by
      simp [W, List.length_append, sp.hlen_pre]
    refine ⟨fun i hi => by have := htraj_ge i (le_of_lt hi); omega,
            htraj_ge sp.h hsp_h_le, hy_loN, hy_hiN, hy_ge_bG,
            by have : 1 ≤ 2 ^ W.length := Nat.one_le_pow _ _ (by decide); omega,
            by have := htraj_ge W.length (le_refl _); omega⟩
  -- Take one single L larger than the maximum of all L0 across cands, and large enough that
  -- X0 + M ≤ P * b^L and M ≤ b^L
  have hex_Lmax : ∃ L_max : ℕ,
      (∀ jq ∈ cands, ∃ sp : SteeredSpec b hb P U jq.1 jq.2, SteeredValid X0 M jq.1 jq.2 sp ∧
        ∀ L ≥ L_max, ∀ t : ℕ,
          let X := X0 + M * t
          P * b ^ L ≤ X → X < P * b ^ L + M →
          let x := b ^ jq.1 * X + jq.2
          let W := sp.W_pre ++ word11 ++ sp.W_rest
          let y := trajectory W.length x
          (∀ i < W.length, 1 < trajectory i x) ∧
          2000 ≤ trajectory sp.h x ∧
          V_val * b ^ (L + sp.E0) ≤ y ∧
          y < (V_val + 1) * b ^ (L + sp.E0) ∧
          b ^ (U.length + 1) ≤ y ∧
          1 < x ∧ 1 < y) := by
    classical
    let getL : ℕ × ℕ → ℕ := fun jq =>
      if h : jq ∈ cands then
        Classical.choose (Classical.choose_spec (hcand_thresh jq h)).2
      else 0
    let L_max : ℕ := cands.foldl (fun acc jq => max acc (getL jq)) 0
    have hle_fold : ∀ (l : List (ℕ × ℕ)) (init : ℕ), ∀ a ∈ l,
        getL a ≤ l.foldl (fun acc jq => max acc (getL jq)) init := by
      intro l
      induction l with
      | nil => intro _ _ h; exact False.elim (List.not_mem_nil h)
      | cons a l ih =>
        intro init x hx
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hx with rfl | hmem
        · have hmono : ∀ (l' : List (ℕ × ℕ)) (s₁ s₂ : ℕ), s₁ ≤ s₂ →
              s₁ ≤ l'.foldl (fun acc jq => max acc (getL jq)) s₂ := by
            intro l'
            induction l' with
            | nil => intro _ _ h; exact h
            | cons z l' ihl =>
              intro s₁ s₂ hs
              exact ihl s₁ (max s₂ (getL z)) (le_trans hs (le_max_left _ _))
          exact hmono l (getL x) (max init (getL x)) (le_max_right _ _)
        · exact ih (max init (getL a)) x hmem
    refine ⟨L_max, fun jq hjq => ?_⟩
    let sp := Classical.choose (hcand_thresh jq hjq)
    have hspec := Classical.choose_spec (hcand_thresh jq hjq)
    refine ⟨sp, hspec.1, fun L hL => ?_⟩
    have hL0_le : getL jq ≤ L_max := hle_fold cands 0 jq hjq
    have hget : getL jq = Classical.choose hspec.2 := by simp [getL, hjq]
    have hL_ge_L0 : Classical.choose hspec.2 ≤ L := by omega
    exact Classical.choose_spec hspec.2 L hL_ge_L0
  obtain ⟨L_max, hL_max⟩ := hex_Lmax
  let L : ℕ := max L_max (X0 + M + 2)
  have hbL_ge : X0 + M + 2 ≤ b ^ L := by
    have h1 : X0 + M + 2 ≤ L := le_max_right _ _
    have h2 : L ≤ 2 ^ L := le_of_lt Nat.lt_two_pow_self
    have h3 : 2 ^ L ≤ b ^ L := Nat.pow_le_pow_left hb L
    omega
  -- Choose t : ℕ so X = X0 + M * t lies in [P * b^L, P * b^L + M)
  let t : ℕ := (P * b ^ L - X0 + M - 1) / M
  let X : ℕ := X0 + M * t
  have hPbL_ge : X0 + M ≤ P * b ^ L := by
    have : 1 * b ^ L ≤ P * b ^ L := Nat.mul_le_mul_right _ hP
    omega
  have hX_lo : P * b ^ L ≤ X := by
    dsimp [X, t]
    have hdm := Nat.div_add_mod (P * b ^ L - X0 + M - 1) M
    have hmod_lt : (P * b ^ L - X0 + M - 1) % M < M := Nat.mod_lt _ hM
    omega
  have hX_hi : X < P * b ^ L + M := by
    dsimp [X, t]
    have hdm := Nat.div_add_mod (P * b ^ L - X0 + M - 1) M
    omega
  -- Write X = evalMSB b (p ++ w_X) with w_X of length L
  let δ : ℕ := X - P * b ^ L
  have hδ_lt : δ < b ^ L := by omega
  let w_X : List (Fin b) := repFixed b hb L δ
  have hX_ev : evalMSB b (p ++ w_X) = X := by
    rw [evalMSB_append, repFixed_length, evalMSB_repFixed b hb L δ hδ_lt]
    change P * b ^ L + (X - P * b ^ L) = X
    omega
  -- Apply richness of D to w_X to obtain a valid suffix q_list (length ≤ B) with D x!
  obtain ⟨q_list, hq_len, hDx⟩ := hp_rich w_X
  let j : ℕ := q_list.length
  let q : ℕ := evalMSB b q_list
  have hq_lt : q < b ^ j := evalMSB_lt b q_list
  have hx_ev : evalMSB b (p ++ w_X ++ q_list) = b ^ j * X + q := by
    rw [evalMSB_append, hX_ev]; dsimp [j, q]; ring
  set x := b ^ j * X + q
  rw [hx_ev] at hDx
  have hjq_mem : (j, q) ∈ cands := by
    dsimp [cands]
    rw [List.mem_flatMap]
    refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_map]
    exact ⟨q, List.mem_range.mpr hq_lt, rfl⟩
  obtain ⟨sp, hsp_valid, hsp_bounds⟩ := hL_max (j, q) hjq_mem
  obtain ⟨hgt_all, h2000, hy_lo, hy_hi, hy_ge_bG, hx1, hy1⟩ :=
    hsp_bounds L (le_max_left _ _) t hX_lo hX_hi
  let W := sp.W_pre ++ word11 ++ sp.W_rest
  let y := trajectory W.length x
  refine ⟨x, y, hDx, ?_, ?_, ?_⟩
  · -- (1) MarkedCanonicalSegment tag x y for EVERY tag : Fin 11
    intro tag
    refine ⟨hx1, hy1, (canonTrace W.length x).2, ?_, ?_⟩
    · -- All 11 tags fire inside word11 starting at trajectory sp.h x
      have hW_split : W = sp.W_pre ++ (word11 ++ sp.W_rest) := by simp [W, List.append_assoc]
      have hfol : FollowsWord W x := (hsp_valid t).1
      rw [hW_split, followsWord_append, sp.hlen_pre] at hfol
      obtain ⟨hword11, _⟩ := followsWord_append.mp hfol.2
      have htags11 := follows_word11_fires_all_11 h2000 hword11 tag
      have hadd : ∀ k₁ k₂ n, (canonTrace (k₁ + k₂) n).2 =
          (canonTrace k₁ n).2 ++ (canonTrace k₂ (trajectory k₁ n)).2 := by
        intro k₁; induction k₁ with
        | zero => intro k₂ n; simp [canonTrace, trajectory]
        | succ k₁ ih =>
          intro k₂ n
          simp only [Nat.succ_add, canonTrace, canonStepTags_fst, trajectory_succ_eq, ih,
            List.append_assoc]
      have hlenW : W.length = sp.h + (21 + sp.W_rest.length) := by
        simp only [W, List.length_append, sp.hlen_pre, word11, word99, List.length_replicate]
        simp only [List.length_cons, List.length_nil]
        omega
      rw [hlenW, hadd, hadd, List.mem_append, List.mem_append]
      exact Or.inr (Or.inl htags11)
    · have hfst := canonTrace_fst W.length x
      change TaggedDeriv (canonTrace W.length x).2 (canonWord x) (canonWord (trajectory W.length x))
      rw [← hfst]
      exact canonTrace_sound W.length x hgt_all
  · -- (2) Left-padding structure: repMSB y = (1 :: ([] ++ U ++ s_mid)) ++ s_low
    obtain ⟨s, hs_len, hy_rep⟩ := repMSB_prefix_of_interval hb hV_valid hy_lo hy_hi
    have hx_pos : 0 < x := lt_trans Nat.zero_lt_one hx1
    have hx_lt_pow : x < b ^ (L + j + (repMSB b hb (P + 1)).length) := by
      have hx_lt1 : x < (P + 1) * b ^ (L + j) := by
        have hM_le : M ≤ b ^ L := by omega
        have hX_le : X + 1 ≤ P * b ^ L + b ^ L := by omega
        have h1 : b ^ j * (X + 1) ≤ b ^ j * (P * b ^ L + b ^ L) := Nat.mul_le_mul_left (b ^ j) hX_le
        have h2 : b ^ j * (P * b ^ L + b ^ L) = (P + 1) * b ^ (L + j) := by
          rw [pow_add]; ring
        have h3 : x < b ^ j * (X + 1) := by
          have heqX : b ^ j * (X + 1) = b ^ j * X + b ^ j := by ring
          change b ^ j * X + q < b ^ j * (X + 1)
          omega
        omega
      have hP1_lt : P + 1 < b ^ (repMSB b hb (P + 1)).length := by
        simpa [evalMSB_repMSB] using evalMSB_lt b (repMSB b hb (P + 1))
      have hmul2 : (P + 1) * b ^ (L + j) < b ^ (repMSB b hb (P + 1)).length * b ^ (L + j) :=
        Nat.mul_lt_mul_of_pos_right hP1_lt (Nat.pow_pos (by omega))
      calc x < (P + 1) * b ^ (L + j) := hx_lt1
        _ < b ^ (repMSB b hb (P + 1)).length * b ^ (L + j) := hmul2
        _ = b ^ (L + j + (repMSB b hb (P + 1)).length) := by rw [← pow_add, add_comm]
    have hx_len_le : (repMSB b hb x).length ≤ L + sp.E0 := by
      have hge := evalMSB_ge_of_valid (validMSB_repMSB b hb hx_pos)
      rw [evalMSB_repMSB] at hge
      have hlt_pow : b ^ ((repMSB b hb x).length - 1) < b ^ (L + j + (repMSB b hb (P + 1)).length) :=
        lt_of_le_of_lt hge hx_lt_pow
      have hlt_exp : (repMSB b hb x).length - 1 < L + j + (repMSB b hb (P + 1)).length := by
        by_contra hnot
        have hle := Nat.pow_le_pow_right (by omega : 1 ≤ b) (Nat.le_of_not_lt hnot)
        omega
      have := sp.hE0_ge
      omega
    let cut := s.length - (repMSB b hb x).length
    let s_mid := s.take cut
    let s_low := s.drop cut
    have hs_low_len : s_low.length = (repMSB b hb x).length := by
      simp only [s_low, List.length_drop, cut, hs_len]; omega
    refine ⟨⟨1, by omega⟩, by simp, [], s_mid, s_low, hs_low_len, ?_⟩
    rw [hy_rep]
    have hs_split : s = s_mid ++ s_low := (List.take_append_drop cut s).symm
    rw [hs_split]
    simp [V, List.append_assoc]
  · -- (3) Right-padding structure: repMSB y = p_high ++ (α ++ U ++ [1])
    let d1 : Fin b := ⟨1, by omega⟩
    let U1 : List (Fin b) := U ++ [d1]
    have hU1_len : U1.length = U.length + 1 := by simp [U1]
    have hy_mod : y % b ^ U1.length = evalMSB b U1 := by
      rw [hU1_len]
      have hmod : y ≡ evalMSB b U1 [MOD b ^ (U.length + 1)] := (hsp_valid t).2
      change y % b ^ (U.length + 1) = evalMSB b U1 % b ^ (U.length + 1) at hmod
      have hlt : evalMSB b U1 < b ^ (U.length + 1) := by
        have := evalMSB_lt b U1
        rwa [hU1_len] at this
      rwa [Nat.mod_eq_of_lt hlt] at hmod
    have hy_ge_U1 : b ^ U1.length ≤ y := by rwa [hU1_len]
    obtain ⟨pref, hpref_valid, hy_suf⟩ := repMSB_suffix_of_mod hb hy_ge_U1 hy_mod
    obtain ⟨s, hs_len, hy_pre⟩ := repMSB_prefix_of_interval hb hV_valid hy_lo hy_hi
    have hx_pos : 0 < x := lt_trans Nat.zero_lt_one hx1
    have hx_lt_pow : x < b ^ (L + j + (repMSB b hb (P + 1)).length) := by
      have hx_lt1 : x < (P + 1) * b ^ (L + j) := by
        have hM_le : M ≤ b ^ L := by omega
        have hX_le : X + 1 ≤ P * b ^ L + b ^ L := by omega
        have h1 : b ^ j * (X + 1) ≤ b ^ j * (P * b ^ L + b ^ L) := Nat.mul_le_mul_left (b ^ j) hX_le
        have h2 : b ^ j * (P * b ^ L + b ^ L) = (P + 1) * b ^ (L + j) := by
          rw [pow_add]; ring
        have h3 : x < b ^ j * (X + 1) := by
          have heqX : b ^ j * (X + 1) = b ^ j * X + b ^ j := by ring
          change b ^ j * X + q < b ^ j * (X + 1)
          omega
        omega
      have hP1_lt : P + 1 < b ^ (repMSB b hb (P + 1)).length := by
        simpa [evalMSB_repMSB] using evalMSB_lt b (repMSB b hb (P + 1))
      have hmul2 : (P + 1) * b ^ (L + j) < b ^ (repMSB b hb (P + 1)).length * b ^ (L + j) :=
        Nat.mul_lt_mul_of_pos_right hP1_lt (Nat.pow_pos (by omega))
      calc x < (P + 1) * b ^ (L + j) := hx_lt1
        _ < b ^ (repMSB b hb (P + 1)).length * b ^ (L + j) := hmul2
        _ = b ^ (L + j + (repMSB b hb (P + 1)).length) := by rw [← pow_add, add_comm]
    have hx_len_le_pref : (repMSB b hb x).length ≤ pref.length := by
      have hge := evalMSB_ge_of_valid (validMSB_repMSB b hb hx_pos)
      rw [evalMSB_repMSB] at hge
      have hlt_exp : (repMSB b hb x).length - 1 < L + j + (repMSB b hb (P + 1)).length := by
        by_contra hnot
        have hle := Nat.pow_le_pow_right (by omega : 1 ≤ b) (Nat.le_of_not_lt hnot)
        have : b ^ ((repMSB b hb x).length - 1) < b ^ (L + j + (repMSB b hb (P + 1)).length) :=
          lt_of_le_of_lt hge hx_lt_pow
        omega
      have hy_len1 : (repMSB b hb y).length = pref.length + (U.length + 1) := by
        rw [hy_suf, List.length_append, hU1_len]
      have hy_len2 : (repMSB b hb y).length = (U.length + 1) + (L + sp.E0) := by
        rw [hy_pre, List.length_append, hs_len]; simp [V]
      have := sp.hE0_ge
      omega
    have hx_len_pos : 0 < (repMSB b hb x).length := by
      have hval := validMSB_repMSB b hb hx_pos
      cases h : repMSB b hb x with
      | nil => rw [h] at hval; exact False.elim hval
      | cons _ _ => simp
    let p_high := pref.take (repMSB b hb x).length
    let α := pref.drop (repMSB b hb x).length
    have hp_high_valid : ValidMSB b p_high := by
      cases hpr : pref with
      | nil => rw [hpr] at hpref_valid; exact False.elim hpref_valid
      | cons d pr =>
        rw [hpr] at hpref_valid
        dsimp [p_high]
        rw [hpr]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hx_len_pos.ne'
        rw [hm]; exact hpref_valid
    have hp_high_len : p_high.length = (repMSB b hb x).length := by
      simp only [p_high, List.length_take]; omega
    refine ⟨p_high, α, [d1], hp_high_valid, hp_high_len, ?_⟩
    rw [hy_suf]
    have hsplit : pref = p_high ++ α := (List.take_append_drop _ pref).symm
    rw [hsplit]
    simp [U1, List.append_assoc]

/-- **Universal Synchronously Automatic Rewriting No-Go Theorem (Moonshot #5, Theorem II):**
For EVERY integer base `b ≥ 2` and EVERY rule tag `tag : Fin 11` of the repository's 11-rule
mixed-radix Collatz string rewriting system, there is NO synchronously automatic well-founded
relation `R` (under either left-padded units-aligned or right-padded MSD-aligned encoding)
orienting all canonical marked segments firing `tag`. -/
theorem no_synchronous_automatic_wf_collatz_srs (b : ℕ) (hb : 2 ≤ b) (tag : Fin 11) :
    ¬ ∃ R : ℕ → ℕ → Prop,
      SynchronouslyAutomatic b hb R ∧
      WellFounded (fun y x => R x y) ∧
      ∀ x y, MarkedCanonicalSegment tag x y → R x y := by
  rintro ⟨R, hauto, hwf, horient⟩
  rcases hauto with ⟨A, hA⟩ | ⟨A, hA⟩
  · -- Left-padded (units-aligned / LSB-first right-padded) case
    obtain ⟨U, hU⟩ := syncPairDFA_exists_universal_word A
    refine no_wf_of_rich R (Rich b hb) (rich_top b hb) (fun D hD => ?_) hwf
    obtain ⟨x, y, hDx, hmark, ⟨d, hd, α, β, s_low, hs_len, hy_rep⟩, _⟩ :=
      simultaneous_expanding_marked_segment hb hD U
    have hRxy : R x y := horient x y (hmark tag)
    have hacc := (hA x y).mp hRxy
    have hrich_acc := syncPairDFA_rich_left hb A U hU hacc hd hs_len hy_rep
    have hrich_Rx : Rich b hb (R x) := by
      obtain ⟨p, B, hpv, hpr⟩ := hrich_acc
      exact ⟨p, B, hpv, fun w => by
        obtain ⟨q, hql, hq⟩ := hpr w
        exact ⟨q, hql, (hA x _).mpr hq⟩⟩
    exact ⟨x, hDx, hrich_Rx⟩
  · -- Right-padded (MSD-aligned) case
    obtain ⟨U, hU⟩ := syncPairDFA_exists_universal_word A
    refine no_wf_of_rich R (Rich b hb) (rich_top b hb) (fun D hD => ?_) hwf
    obtain ⟨x, y, hDx, hmark, _, ⟨p_high, α, β, hpv, hpl, hy_rep⟩⟩ :=
      simultaneous_expanding_marked_segment hb hD U
    have hRxy : R x y := horient x y (hmark tag)
    have hacc := (hA x y).mp hRxy
    have hrich_acc := syncPairDFA_rich_right hb A U hU hacc hpv hpl hy_rep
    have hrich_Rx : Rich b hb (R x) := by
      obtain ⟨p, B, hpv', hpr⟩ := hrich_acc
      exact ⟨p, B, hpv', fun w => by
        obtain ⟨q, hql, hq⟩ := hpr w
        exact ⟨q, hql, (hA x _).mpr hq⟩⟩
    exact ⟨x, hDx, hrich_Rx⟩

end Pillar1SteeringAndNoGo

/-! =========================================================================
    PILLAR 2: EXACT VARIATION CONTRACTION, HILBERT DEFECT & RECIPROCAL CYCLES
    ========================================================================= -/

section Pillar2Variation

/-- Sign-dependent ternary offset: `2` for `3n + 1` (`σ = true`), `1` for `3n - 1` (`σ = false`). -/
def cSign (σ : Bool) : ℕ := if σ then 2 else 1

/-- Exact Koopman coefficient update `U_σ` on a sequence `a : ℕ → ℝ`:
`(U_σ a)(2m) = a(m)` and `(U_σ a)(2m + 1) = a(3m + c_σ)`. -/
def koopmanStep (σ : Bool) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then a (n / 2) else a (3 * (n / 2) + cSign σ)

/-- Finite-horizon weighted adjacent-coefficient variation `∑_{m < N} (a_{m+1} - a_m)^2 / (2m+1)`. -/
noncomputable def weightedVarN (N : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.range N, (a (m + 1) - a m) ^ 2 / (2 * (m : ℝ) + 1)

/-- Finite-horizon sign-sensitive mismatch energy `M_σ`. -/
noncomputable def mismatchTermN (N : ℕ) (σ : Bool) (a : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.range N,
    let p : ℝ := 1 / (4 * (m : ℝ) + 1)
    let q : ℝ := 1 / (4 * (m : ℝ) + 3)
    let b : ℝ := (p * a m + q * a (m + 1)) / (p + q)
    (p + q) * (a (3 * m + cSign σ) - b) ^ 2

/-- Weighted adjacent-coefficient variation `W(F) = ∑' m, (a_{m+1} - a_m)^2 / (2m+1)`. -/
noncomputable def weightedVar (a : ℕ → ℝ) : ℝ :=
  ∑' m : ℕ, (a (m + 1) - a m) ^ 2 / (2 * (m : ℝ) + 1)

/-- Sign-sensitive mismatch energy `M_σ(F)`. -/
noncomputable def mismatchTerm (σ : Bool) (a : ℕ → ℝ) : ℝ :=
  ∑' m : ℕ,
    let p : ℝ := 1 / (4 * (m : ℝ) + 1)
    let q : ℝ := 1 / (4 * (m : ℝ) + 3)
    let b : ℝ := (p * a m + q * a (m + 1)) / (p + q)
    (p + q) * (a (3 * m + cSign σ) - b) ^ 2

private lemma complete_square_weighted (p q u v x : ℝ) (hpq : p + q ≠ 0) :
    p * (x - u) ^ 2 + q * (v - x) ^ 2 =
      (p * q / (p + q)) * (v - u) ^ 2 + (p + q) * (x - (p * u + q * v) / (p + q)) ^ 2 := by
  field_simp [hpq]
  ring

private lemma pq_ratio_exact (m : ℕ) :
    let p : ℝ := 1 / (4 * (m : ℝ) + 1)
    let q : ℝ := 1 / (4 * (m : ℝ) + 3)
    p * q / (p + q) = 1 / (4 * (2 * (m : ℝ) + 1)) := by
  dsimp only
  have h1 : (4 * (m : ℝ) + 1) ≠ 0 := by positivity
  have h3 : (4 * (m : ℝ) + 3) ≠ 0 := by positivity
  have h2 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  field_simp [h1, h3, h2]
  ring

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), f k = ∑ m ∈ Finset.range N, (f (2 * m) + f (2 * m + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ac_rfl

/-- Exact finite-range Koopman weighted variation recurrence:
`weightedVarN (2 * N) (koopmanStep σ a) = (1 / 4) * weightedVarN N a + mismatchTermN N σ a`. -/
theorem weighted_variation_koopman_exact_range (σ : Bool) (a : ℕ → ℝ) (N : ℕ) :
    weightedVarN (2 * N) (koopmanStep σ a) =
      (1 / 4 : ℝ) * weightedVarN N a + mismatchTermN N σ a := by
  unfold weightedVarN mismatchTermN
  rw [sum_range_two_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hev0 : koopmanStep σ a (2 * m) = a m := by
    simp [koopmanStep]
  have hodd : koopmanStep σ a (2 * m + 1) = a (3 * m + cSign σ) := by
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    simp [koopmanStep, h1, h2]
  have hev2 : koopmanStep σ a (2 * m + 2) = a (m + 1) := by
    have h1 : (2 * m + 2) % 2 = 0 := by omega
    have h2 : (2 * m + 2) / 2 = m + 1 := by omega
    simp [koopmanStep, h1, h2]
  have hcast0 : (2 * ((2 * m : ℕ) : ℝ) + 1) = 4 * (m : ℝ) + 1 := by push_cast; ring
  have hcast1 : (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) = 4 * (m : ℝ) + 3 := by push_cast; ring
  rw [hev0, hodd, show 2 * m + 1 + 1 = 2 * m + 2 by omega, hev2, hcast0, hcast1]
  set p : ℝ := 1 / (4 * (m : ℝ) + 1)
  set q : ℝ := 1 / (4 * (m : ℝ) + 3)
  have hp_pos : 0 < p := by positivity
  have hq_pos : 0 < q := by positivity
  have hpq : p + q ≠ 0 := by linarith
  have hcs := complete_square_weighted p q (a m) (a (m + 1)) (a (3 * m + cSign σ)) hpq
  have hpq_id : p * q / (p + q) = 1 / (4 * (2 * (m : ℝ) + 1)) := pq_ratio_exact m
  have hlhs :
      (a (3 * m + cSign σ) - a m) ^ 2 / (4 * (m : ℝ) + 1) +
        (a (m + 1) - a (3 * m + cSign σ)) ^ 2 / (4 * (m : ℝ) + 3) =
      p * (a (3 * m + cSign σ) - a m) ^ 2 + q * (a (m + 1) - a (3 * m + cSign σ)) ^ 2 := by
    simp only [p, q]
    ring
  rw [hlhs, hcs, hpq_id]
  have h2m : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  field_simp [h2m]

private lemma weightedVar_eq_range {a : ℕ → ℝ} {N : ℕ} (hsupp : ∀ n ≥ N, a n = 0) :
    weightedVar a = weightedVarN N a := by
  unfold weightedVar weightedVarN
  rw [tsum_eq_sum (s := Finset.range N)]
  intro m hm
  have hge : N ≤ m := by simpa using hm
  rw [hsupp (m + 1) (by omega), hsupp m hge]
  simp

private lemma mismatchTerm_eq_range (σ : Bool) {a : ℕ → ℝ} {N : ℕ}
    (hsupp : ∀ n ≥ N, a n = 0) :
    mismatchTerm σ a = mismatchTermN N σ a := by
  unfold mismatchTerm mismatchTermN
  rw [tsum_eq_sum (s := Finset.range N)]
  intro m hm
  have hge : N ≤ m := by simpa using hm
  have h3 : N ≤ 3 * m + cSign σ := by omega
  rw [hsupp m hge, hsupp (m + 1) (by omega), hsupp (3 * m + cSign σ) h3]
  simp

private lemma koopmanStep_support (σ : Bool) {a : ℕ → ℝ} {N : ℕ}
    (hsupp : ∀ n ≥ N, a n = 0) :
    ∀ n ≥ 2 * N, koopmanStep σ a n = 0 := by
  intro n hn
  unfold koopmanStep
  split_ifs with h
  · exact hsupp (n / 2) (by omega)
  · exact hsupp (3 * (n / 2) + cSign σ) (by omega)

/-- **Exact Sign-Sensitive Weighted Variation Contraction (Moonshot #8, Door 1, Theorem 1):**
For every finitely supported coefficient sequence `a : ℕ → ℝ`,
`weightedVar (koopmanStep σ a) = (1 / 4) * weightedVar a + mismatchTerm σ a`. -/
theorem weighted_variation_koopman_exact (σ : Bool) (a : ℕ → ℝ)
    (hsupp : ∃ N, ∀ n ≥ N, a n = 0) :
    weightedVar (koopmanStep σ a) = (1 / 4 : ℝ) * weightedVar a + mismatchTerm σ a := by
  obtain ⟨N, hN⟩ := hsupp
  rw [weightedVar_eq_range (koopmanStep_support σ hN),
      weightedVar_eq_range hN,
      mismatchTerm_eq_range σ hN]
  exact weighted_variation_koopman_exact_range σ a N

theorem weightedVar_nonneg (a : ℕ → ℝ) : 0 ≤ weightedVar a := by
  unfold weightedVar
  refine tsum_nonneg fun m => ?_
  positivity

/-- **Exact Contraction Uniform-Bound Corollary:**
If `P_{j+1} = U_+ P_j` and the positive-sign mismatch energy satisfies
`M_+(P_j) ≤ (3/4 - η) W(P_j) + C` with `η > 0`, then `W(P_j)` is uniformly bounded for all `j`. -/
theorem weighted_variation_contraction_uniform_bound
    (P : ℕ → (ℕ → ℝ)) (η C : ℝ) (hη : 0 < η)
    (hstep : ∀ j, P (j + 1) = koopmanStep true (P j))
    (hsupp : ∀ j, ∃ N, ∀ n ≥ N, P j n = 0)
    (hmis : ∀ j, mismatchTerm true (P j) ≤ (3 / 4 - η) * weightedVar (P j) + C) :
    ∀ j, weightedVar (P j) ≤ max (weightedVar (P 0)) (max C (C / η)) := by
  set M : ℝ := max (weightedVar (P 0)) (max C (C / η))
  have hM0 : weightedVar (P 0) ≤ M := le_max_left _ _
  have hMC : C ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMCη : C / η ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hC_le : C ≤ η * M := by linarith [(div_le_iff₀ hη).mp hMCη]
  intro j
  induction j with
  | zero => exact hM0
  | succ j ih =>
    rw [hstep j, weighted_variation_koopman_exact true (P j) (hsupp j)]
    have hrec : (1 / 4 : ℝ) * weightedVar (P j) + mismatchTerm true (P j) ≤
        (1 - η) * weightedVar (P j) + C := by
      linarith [hmis j]
    refine le_trans hrec ?_
    by_cases hη1 : η ≤ 1
    · have h1 : (1 - η) * weightedVar (P j) ≤ (1 - η) * M :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      linarith
    · have hnn : 0 ≤ weightedVar (P j) := weightedVar_nonneg (P j)
      have h1 : (1 - η) * weightedVar (P j) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hnn
      linarith

end Pillar2Variation

/-! ### Pillar 2B: Hilbert Defect Valuation Parity & Global Character Detection -/

section Pillar2Hilbert

/-- The squarefree radical of a natural number: product of its distinct prime factors. -/
def rad (D : ℕ) : ℕ := ∏ p ∈ D.primeFactors, p

private lemma rad_pos (D : ℕ) : 0 < rad D := by
  unfold rad
  refine Finset.prod_pos fun p hp => ?_
  exact (Nat.prime_of_mem_primeFactors hp).pos

private lemma padicValNat_eq_factorization {p n : ℕ} (hp : Nat.Prime p) :
    padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def n hp]

private lemma padicValNat_rad_of_mem {D p : ℕ} (hp : p ∈ D.primeFactors) :
    padicValNat p (rad D) = 1 := by
  have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  rw [padicValNat_eq_factorization hprime]
  unfold rad
  rw [← Finset.mul_prod_erase D.primeFactors (fun q => q) hp]
  have hprod_pos : 0 < ∏ q ∈ D.primeFactors.erase p, q :=
    Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).pos
  rw [Nat.factorization_mul hprime.ne_zero hprod_pos.ne', Finsupp.add_apply,
      hprime.factorization_self]
  have hndvd : ¬ p ∣ ∏ q ∈ D.primeFactors.erase p, q := by
    have hgen : ∀ s : Finset ℕ, (∀ q ∈ s, Nat.Prime q ∧ q ≠ p) → ¬ p ∣ ∏ q ∈ s, q := by
      intro s
      induction s using Finset.induction with
      | empty =>
        intro _; simp [hprime.not_dvd_one]
      | @insert a s ha ih =>
        intro hall hdvd
        rw [Finset.prod_insert ha] at hdvd
        rcases hprime.dvd_mul.mp hdvd with hpa | hps
        · have ⟨ha_prime, ha_ne⟩ := hall a (Finset.mem_insert_self a s)
          exact ha_ne ((Nat.prime_dvd_prime_iff_eq hprime ha_prime).mp hpa).symm
        · exact ih (fun q hq => hall q (Finset.mem_insert_of_mem hq)) hps
    exact hgen (D.primeFactors.erase p) fun q hq =>
      ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq), (Finset.mem_erase.mp hq).1⟩
  rw [Nat.factorization_eq_zero_of_not_dvd hndvd]

private lemma padicValNat_add_of_lt {p a b : ℕ} (hprime : Nat.Prime p)
    (ha : a ≠ 0) (hb : b ≠ 0) (hlt : padicValNat p a < padicValNat p b) :
    padicValNat p (a + b) = padicValNat p a := by
  have hlt' : a.factorization p < b.factorization p := by
    rwa [padicValNat_eq_factorization hprime, padicValNat_eq_factorization hprime] at hlt
  rw [padicValNat_eq_factorization hprime, padicValNat_eq_factorization hprime]
  have hne : a + b ≠ 0 := by omega
  have hle : a.factorization p ≤ (a + b).factorization p := by
    have h1 : p ^ (a.factorization p) ∣ a := Nat.ordProj_dvd a p
    have h2 : p ^ (a.factorization p) ∣ b :=
      dvd_trans (Nat.pow_dvd_pow p (le_of_lt hlt')) (Nat.ordProj_dvd b p)
    exact (hprime.pow_dvd_iff_le_factorization hne).mp (Nat.dvd_add h1 h2)
  refine le_antisymm ?_ hle
  by_contra hgt
  push Not at hgt
  have hdvd_sum : p ^ (a.factorization p + 1) ∣ a + b :=
    (hprime.pow_dvd_iff_le_factorization hne).mpr hgt
  have hdvd_b : p ^ (a.factorization p + 1) ∣ b :=
    dvd_trans (Nat.pow_dvd_pow p hlt') (Nat.ordProj_dvd b p)
  have hdvd_a : p ^ (a.factorization p + 1) ∣ a :=
    (Nat.dvd_add_left hdvd_b).mp hdvd_sum
  have hle' : a.factorization p + 1 ≤ a.factorization p :=
    (hprime.pow_dvd_iff_le_factorization ha).mp hdvd_a
  omega

/-- **Exact Hilbert Defect Valuation Parity (Moonshot #8, Door 2, Eq. 24):**
For any `D > 0`, `C > 0`, and every prime `p ∣ D`, the two summands of `D^2 + rad(D) * C^2`
have opposite valuation parity at `p`, so
`padicValNat p (D^2 + rad D * C^2) = min (2 * padicValNat p D) (1 + 2 * padicValNat p C)`. -/
theorem hilbert_defect_valuation_parity {D C p : ℕ} (hD : 0 < D) (hC : 0 < C)
    (hp : p ∈ D.primeFactors) :
    padicValNat p (D ^ 2 + rad D * C ^ 2) =
      min (2 * padicValNat p D) (1 + 2 * padicValNat p C) := by
  have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD.ne'
  have hRC2 : rad D * C ^ 2 ≠ 0 := mul_ne_zero (rad_pos D).ne' (pow_ne_zero 2 hC.ne')
  have hv1 : padicValNat p (D ^ 2) = 2 * padicValNat p D := by
    rw [padicValNat_eq_factorization hprime, padicValNat_eq_factorization hprime,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hv2 : padicValNat p (rad D * C ^ 2) = 1 + 2 * padicValNat p C := by
    rw [padicValNat_eq_factorization hprime,
        Nat.factorization_mul (rad_pos D).ne' (pow_ne_zero 2 hC.ne'), Finsupp.add_apply,
        ← padicValNat_eq_factorization hprime, padicValNat_rad_of_mem hp,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        ← padicValNat_eq_factorization hprime]
  have hne : padicValNat p (D ^ 2) ≠ padicValNat p (rad D * C ^ 2) := by omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [padicValNat_add_of_lt hprime hD2 hRC2 hlt]
    omega
  · rw [add_comm, padicValNat_add_of_lt hprime hRC2 hD2 hgt]
    omega

/-- **Exact Divisibility Equivalence via Hilbert Defect Valuation Parity:**
For any `D > 0` and any `C : ℕ`,
`D ∣ C ↔ ∀ p ∈ D.primeFactors, Even (padicValNat p (D^2 + rad D * C^2))`. -/
theorem dvd_iff_forall_even_hilbert_defect {D C : ℕ} (hD : 0 < D) :
    D ∣ C ↔ ∀ p ∈ D.primeFactors, Even (padicValNat p (D ^ 2 + rad D * C ^ 2)) := by
  by_cases hC0 : C = 0
  · subst hC0
    simp only [dvd_zero, true_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero]
    intro p hp
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    rw [padicValNat_eq_factorization hprime, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact ⟨D.factorization p, by ring⟩
  · have hC : 0 < C := Nat.pos_of_ne_zero hC0
    have hfactor : D ∣ C ↔ ∀ p ∈ D.primeFactors, padicValNat p D ≤ padicValNat p C := by
      rw [← Nat.factorization_le_iff_dvd hD.ne' hC.ne']
      constructor
      · intro h p hp
        have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
        rw [padicValNat_eq_factorization hprime, padicValNat_eq_factorization hprime]
        exact h p
      · intro h p
        by_cases hp : p ∈ D.primeFactors
        · have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
          have := h p hp
          rwa [padicValNat_eq_factorization hprime, padicValNat_eq_factorization hprime] at this
        · have h0 : D.factorization p = 0 := by
            by_contra hne
            have hmem : p ∈ D.factorization.support := Finsupp.mem_support_iff.mpr hne
            rw [Nat.support_factorization] at hmem
            exact hp hmem
          rw [h0]
          exact Nat.zero_le _
    rw [hfactor]
    refine forall₂_congr fun p hp => ?_
    rw [hilbert_defect_valuation_parity hD hC hp]
    constructor
    · intro hle
      have hmin : min (2 * padicValNat p D) (1 + 2 * padicValNat p C) = 2 * padicValNat p D := by
        omega
      rw [hmin]
      exact ⟨padicValNat p D, by ring⟩
    · rintro ⟨k, hk⟩
      omega

private lemma exists_coprime_nonresidue_at_prime {D p₀ : ℕ} (hDodd : D % 2 = 1)
    (hp₀ : p₀ ∈ D.primeFactors) :
    ∃ u : ℕ, Nat.Coprime u D ∧
      jacobiSym (u : ℤ) p₀ = -1 ∧
      ∀ p ∈ D.primeFactors, p ≠ p₀ → jacobiSym (u : ℤ) p = 1 := by
  have hp₀_prime : Nat.Prime p₀ := Nat.prime_of_mem_primeFactors hp₀
  have hp₀_dvd : p₀ ∣ D := Nat.dvd_of_mem_primeFactors hp₀
  have hp₀_ne2 : p₀ ≠ 2 := by
    intro h2
    subst h2
    omega
  have : Fact (Nat.Prime p₀) := ⟨hp₀_prime⟩
  have hcard : Fintype.card (ZMod p₀) % 2 ≠ 0 := by
    rw [ZMod.card p₀]
    rcases hp₀_prime.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hp₀_ne2
    · omega
  obtain ⟨r, hr_notsq⟩ := FiniteField.exists_nonsquare (F := ZMod p₀) (by
    intro h2
    have : (2 : ZMod p₀) = 0 := by
      have := ringChar.spec (ZMod p₀) 2
      exact (ZMod.natCast_eq_zero_iff 2 p₀).mpr (by
        have hch : ringChar (ZMod p₀) = p₀ := ZMod.ringChar_zmod_n p₀
        rw [h2] at hch
        exact hch ▸ dvd_refl 2)
    have hdvd : p₀ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p₀).mp this
    have := Nat.le_of_dvd (by decide) hdvd
    have := hp₀_prime.two_le
    omega)
  have hr_ne0 : r ≠ 0 := by
    intro h0; exact hr_notsq ⟨0, by simp [h0]⟩
  have hleg : legendreSym p₀ (r.val : ℤ) = -1 := by
    rw [legendreSym.eq_neg_one_iff]
    intro hsq
    apply hr_notsq
    simpa [ZMod.natCast_zmod_val] using hsq
  have hjac_r : jacobiSym (r.val : ℤ) p₀ = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, hleg]
  -- Define Q = ∏_{p ∈ D.primeFactors, p ≠ p₀} p, which is coprime to p₀.
  set Q : ℕ := ∏ p ∈ D.primeFactors.erase p₀, p
  have hcop : Nat.Coprime p₀ Q := by
    refine Nat.Coprime.prod_right fun q hq => ?_
    have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
    have hne : p₀ ≠ q := (Finset.mem_erase.mp hq).1.symm
    exact (Nat.coprime_primes hp₀_prime hq_prime).mpr hne
  -- CRT: find u ≡ r.val (mod p₀) and u ≡ 1 (mod Q)
  let u : ℕ := (Nat.chineseRemainder hcop r.val 1).1
  have hu_p₀ : u ≡ r.val [MOD p₀] := (Nat.chineseRemainder hcop r.val 1).2.1
  have hu_Q : u ≡ 1 [MOD Q] := (Nat.chineseRemainder hcop r.val 1).2.2
  refine ⟨u, ?_, ?_, ?_⟩
  · -- Nat.Coprime u D: enough to show no prime factor of D divides u
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨q, hq_prime, hq_dvd_gcd⟩ := Nat.exists_prime_and_dvd hne1
    have hq_u : q ∣ u := dvd_trans hq_dvd_gcd (Nat.gcd_dvd_left u D)
    have hq_D : q ∣ D := dvd_trans hq_dvd_gcd (Nat.gcd_dvd_right u D)
    have hD_ne0 : D ≠ 0 := by omega
    have hq_mem : q ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_D, hD_ne0⟩
    by_cases hqp : q = p₀
    · subst hqp
      have hr0 : q ∣ r.val := (Nat.ModEq.dvd_iff hu_p₀ (dvd_refl q)).mp hq_u
      have : (r.val : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff r.val q).mpr hr0
      rw [ZMod.natCast_zmod_val] at this
      exact hr_ne0 this
    · have hq_Q : q ∣ Q :=
        Finset.dvd_prod_of_mem (fun x => x) (Finset.mem_erase.mpr ⟨hqp, hq_mem⟩)
      have h1 : q ∣ 1 := (Nat.ModEq.dvd_iff (hu_Q.of_dvd hq_Q) (dvd_refl q)).mp hq_u
      exact hq_prime.not_dvd_one h1
  · -- jacobiSym u p₀ = -1
    have hmodZ : (u : ℤ) ≡ (r.val : ℤ) [ZMOD (p₀ : ℤ)] := Int.natCast_modEq_iff.mpr hu_p₀
    rw [jacobiSym.mod_left' hmodZ, hjac_r]
  · -- jacobiSym u p = 1 for all other p ∈ D.primeFactors
    intro p hp hpne
    have hp_Q : p ∣ Q :=
      Finset.dvd_prod_of_mem (fun x => x) (Finset.mem_erase.mpr ⟨hpne, hp⟩)
    have hmodZ : (u : ℤ) ≡ (1 : ℤ) [ZMOD (p : ℤ)] :=
      Int.natCast_modEq_iff.mpr (hu_Q.of_dvd hp_Q)
    rw [jacobiSym.mod_left' hmodZ, jacobiSym.one_left]

/-- **Global Quadratic Hilbert-Symbol Divisibility Characterization (Moonshot #8, Door 2, Eq. 26):**
For odd `D > 0` and any `C : ℕ`, `D ∣ C` holds if and only if the global odd-prime Hilbert
product `∏_{p ∣ D} (u / p)^{v_p(D^2 + rad(D) C^2)}` equals `1` for every `u` coprime to `D`. -/
theorem dvd_iff_forall_coprime_jacobi_hilbert_defect {D C : ℕ} (hD : 0 < D) (hDodd : D % 2 = 1) :
    D ∣ C ↔ ∀ u : ℕ, Nat.Coprime u D →
      ∏ p ∈ D.primeFactors,
        (jacobiSym (u : ℤ) p) ^ (padicValNat p (D ^ 2 + rad D * C ^ 2)) = 1 := by
  rw [dvd_iff_forall_even_hilbert_defect hD]
  constructor
  · intro heven u hcop
    refine Finset.prod_eq_one fun p hp => ?_
    obtain ⟨k, hk⟩ := heven p hp
    have hp_dvd : p ∣ D := Nat.dvd_of_mem_primeFactors hp
    have hcop_p : Nat.Coprime u p := hcop.coprime_dvd_right hp_dvd
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have : NeZero p := ⟨hp_prime.ne_zero⟩
    have hne0 : jacobiSym (u : ℤ) p ≠ 0 := by
      intro h0
      have hgcd : (u : ℤ).gcd (p : ℤ) ≠ 1 := jacobiSym.eq_zero_iff_not_coprime.mp h0
      exact hgcd (by simpa [Int.gcd_natCast_natCast] using hcop_p.gcd_eq_one)
    rcases jacobiSym.trichotomy (u : ℤ) p with h0 | h1 | hm1
    · exact absurd h0 hne0
    · rw [h1, one_pow]
    · rw [hm1, hk, ← two_mul, pow_mul, neg_one_sq, one_pow]
  · intro hall p₀ hp₀
    by_contra hnot_even
    have hodd : Odd (padicValNat p₀ (D ^ 2 + rad D * C ^ 2)) := Nat.not_even_iff_odd.mp hnot_even
    obtain ⟨u, hcop, hneg, hrest⟩ := exists_coprime_nonresidue_at_prime hDodd hp₀
    have hprod := hall u hcop
    rw [← Finset.mul_prod_erase D.primeFactors _ hp₀] at hprod
    have hother : ∏ p ∈ D.primeFactors.erase p₀,
        (jacobiSym (u : ℤ) p) ^ (padicValNat p (D ^ 2 + rad D * C ^ 2)) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      rw [hrest p (Finset.mem_of_mem_erase hp) (Finset.mem_erase.mp hp).1, one_pow]
    rw [hother, mul_one, hneg, hodd.neg_one_pow] at hprod
    omega

end Pillar2Hilbert

/-! ### Pillar 2C: All-`r` Reciprocal Cycle Identity, Pointwise Domination & `3n + 5` `187`-Cycle -/

section Pillar2Reciprocal

/-- **Exact All-`r` Reciprocal Cycle Identity (Moonshot #2, Section I.1):**
For every positive cycle satisfying `2^{a_i} x_{i+1} = p x_i + d` and every `r : ℕ`,
`∑ (2^{r a_i} - p^r) / x_i^r = ∑ ((p x_i + d)^r - (p x_i)^r) / (x_i^r x_{i+1}^r)`. -/
theorem cycle_reciprocal_power_identity {K : ℕ} [NeZero K]
    (x : Fin K → ℝ) (a : Fin K → ℕ) (p d : ℝ)
    (hx : ∀ i, 0 < x i)
    (hstep : ∀ i : Fin K, (2 : ℝ) ^ (a i) * x (i + 1) = p * x i + d)
    (r : ℕ) :
    ∑ i : Fin K, ((2 : ℝ) ^ (r * a i) - p ^ r) / (x i) ^ r =
      ∑ i : Fin K, ((p * x i + d) ^ r - (p * x i) ^ r) / ((x i) ^ r * (x (i + 1)) ^ r) := by
  have hshift : ∑ i : Fin K, p ^ r / (x i) ^ r = ∑ i : Fin K, p ^ r / (x (i + 1)) ^ r := by
    exact (Equiv.sum_comp (Equiv.addRight (1 : Fin K)) (fun i => p ^ r / (x i) ^ r)).symm
  have hlhs :
      ∑ i : Fin K, ((2 : ℝ) ^ (r * a i) - p ^ r) / (x i) ^ r =
        (∑ i : Fin K, (2 : ℝ) ^ (r * a i) / (x i) ^ r) - ∑ i : Fin K, p ^ r / (x i) ^ r := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hlhs, hshift, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hxi : (x i) ^ r ≠ 0 := pow_ne_zero r (hx i).ne'
  have hxi1 : (x (i + 1)) ^ r ≠ 0 := pow_ne_zero r (hx (i + 1)).ne'
  have hpow : (2 : ℝ) ^ (r * a i) * (x (i + 1)) ^ r = (p * x i + d) ^ r := by
    rw [mul_comm r (a i), pow_mul, ← mul_pow, hstep i]
  field_simp [hxi, hxi1]
  rw [hpow, mul_pow]
  ring

/-- **Pointwise Strictly-Increasing Cycle Domination (Moonshot #2, Section I.1):**
For every positive cycle with `d > 0` and EVERY strictly increasing function `f : ℝ → ℝ`,
`∑ f(p / x_i) < ∑ f(2^{a_i} / x_i)`. -/
theorem cycle_increasing_domination {K : ℕ} [NeZero K]
    (x : Fin K → ℝ) (a : Fin K → ℕ) (p d : ℝ)
    (hx : ∀ i, 0 < x i) (hd : 0 < d)
    (hstep : ∀ i : Fin K, (2 : ℝ) ^ (a i) * x (i + 1) = p * x i + d)
    (f : ℝ → ℝ) (hf : StrictMono f) :
    ∑ i : Fin K, f (p / x i) < ∑ i : Fin K, f ((2 : ℝ) ^ (a i) / x i) := by
  have hshift : ∑ i : Fin K, f (p / x i) = ∑ i : Fin K, f (p / x (i + 1)) :=
    (Equiv.sum_comp (Equiv.addRight (1 : Fin K)) (fun i => f (p / x i))).symm
  rw [hshift]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
  apply hf
  have hxi : 0 < x i := hx i
  have hxi1 : 0 < x (i + 1) := hx (i + 1)
  have hfrac : (2 : ℝ) ^ (a i) / x i = p / x (i + 1) + d / (x i * x (i + 1)) := by
    field_simp [hxi.ne', hxi1.ne']
    linarith [hstep i]
  rw [hfrac]
  have hpos : 0 < d / (x i * x (i + 1)) := div_pos hd (mul_pos hxi hxi1)
  linarith

/-- Explicit odd states of the `3n + 5` `187`-cycle (`K = 17, S = 27`). -/
def cycle187Vals (i : Fin 17) : ℕ :=
  match i.1 with
  | 0 => 187 | 1 => 283 | 2 => 427 | 3 => 643 | 4 => 967 | 5 => 1453
  | 6 => 1091 | 7 => 1639 | 8 => 2461 | 9 => 1847 | 10 => 2773 | 11 => 2081
  | 12 => 781 | 13 => 587 | 14 => 883 | 15 => 1327 | _ => 1993

/-- Explicit 2-adic valuation sequence of the `3n + 5` `187`-cycle (`S = 27`). -/
def cycle187Exps (i : Fin 17) : ℕ :=
  match i.1 with
  | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 2
  | 6 => 1 | 7 => 1 | 8 => 2 | 9 => 1 | 10 => 2 | 11 => 3
  | 12 => 2 | 13 => 1 | 14 => 1 | 15 => 1 | _ => 5

/-- Every transition of the `187`-cycle satisfies `2^{a_i} y_{i+1} = 3 y_i + 5`. -/
theorem cycle187_step :
    ∀ i : Fin 17, 2 ^ (cycle187Exps i) * cycle187Vals (i + 1) = 3 * cycle187Vals i + 5 := by
  decide

/-- Sum of exponents of the `187`-cycle is `27`. -/
theorem cycle187_sum_exps : ∑ i : Fin 17, cycle187Exps i = 27 := by
  decide

/-- Exact Bohm–Sontacchi numerator `C(w)` for a length-`K` valuation word. -/
def wordNumerator (K : ℕ) (a : Fin K → ℕ) : ℕ :=
  ∑ j : Fin K, 3 ^ (K - 1 - j.1) * 2 ^ (∑ i ∈ Finset.univ.filter (fun i : Fin K => i.1 < j.1), a i)

/-- **Explicit `3n + 5` `187`-Cycle Global Jacobi-Zero Countermodel (Moonshot #8 & #2):**
`K = 17`, `S = 27`, `D = 2^27 - 3^17 = 5077565`, `C = 189900931`, `5 * C = 187 * D`,
`gcd(C, D) = D / 5 = 1015513`, `¬ (D ∣ C)`, and the global Jacobi symbol `(C / D) = 0`. -/
theorem cycle187_countermodel :
    let D : ℕ := 2 ^ 27 - 3 ^ 17
    let C : ℕ := wordNumerator 17 cycle187Exps
    D = 5077565 ∧
    C = 189900931 ∧
    5 * C = 187 * D ∧
    Nat.gcd C D = D / 5 ∧
    ¬ (D ∣ C) ∧
    jacobiSym (C : ℤ) D = 0 := by
  have hD : 2 ^ 27 - 3 ^ 17 = 5077565 := by decide
  have hC : wordNumerator 17 cycle187Exps = 189900931 := by decide
  refine ⟨hD, hC, ?_, ?_, ?_, ?_⟩
  · rw [hD, hC]
  · rw [hD, hC]; decide
  · rw [hD, hC]; decide
  · rw [hD, hC]
    rw [jacobiSym.eq_zero_iff_not_coprime]
    decide

end Pillar2Reciprocal

/-! =========================================================================
    PILLAR 3: NONLINEAR TERNARY TRANSFER `p_k` SECOND-MOMENT LOWER BOUND &
              TRANSPORTED `3`-ADIC SINGULARITIES
    ========================================================================= -/

section Pillar3TernaryTransfer

/-- Indicator of units modulo `3` on `ZMod N`, valued in `ℚ`. -/
def unitInd {N : ℕ} (y : ZMod N) : ℚ :=
  if y.val % 3 = 0 then 0 else 1

/-- Period `P_k = 2 * 3^(k+1)` of `2^a mod 3^(k+2)`. -/
def transferPeriod (k : ℕ) : ℕ := 2 * 3 ^ (k + 1)

/-- Folded geometric transfer weight `w_a = 3 * 2^(P - a) / (2^P - 1)` for `1 ≤ a ≤ P`. -/
def transferWeight (k a : ℕ) : ℚ :=
  (3 * (2 : ℚ) ^ (transferPeriod k - a)) / ((2 : ℚ) ^ (transferPeriod k) - 1)

/-- Exact inverse branch `(2^a * y - 1) / 3 mod 3^(k+1)` for `3n + 1`. -/
def predPlus (k a : ℕ) (y : ZMod (3 ^ (k + 2))) : ZMod (3 ^ (k + 1)) :=
  (((2 ^ a * y.val - 1) / 3 : ℕ) : ZMod (3 ^ (k + 1)))

/-- Exact inverse branch `(2^a * y + 1) / 3 mod 3^(k+1)` for `3n - 1`. -/
def predMinus (k a : ℕ) (y : ZMod (3 ^ (k + 2))) : ZMod (3 ^ (k + 1)) :=
  (((2 ^ a * y.val + 1) / 3 : ℕ) : ZMod (3 ^ (k + 1)))

/-- Finite-level linear ternary transfer operator `L_± : (ZMod (3^(k+1)) → ℚ) → (ZMod (3^(k+2)) → ℚ)`. -/
def linearTransfer (signPlus : Bool) (k : ℕ)
    (f : ZMod (3 ^ (k + 1)) → ℚ) (y : ZMod (3 ^ (k + 2))) : ℚ :=
  ∑ a ∈ Finset.Icc 1 (transferPeriod k),
    if signPlus then
      if (2 ^ a * y.val) % 3 = 1 then transferWeight k a * f (predPlus k a y) else 0
    else
      if (2 ^ a * y.val) % 3 = 2 then transferWeight k a * f (predMinus k a y) else 0

/-- Nonlinear ternary transfer sequence `p_k^+` (`signPlus = true`) and `p_k^-` (`signPlus = false`). -/
def nonlinearTransfer (signPlus : Bool) : (k : ℕ) → ZMod (3 ^ (k + 1)) → ℚ
  | 0, y => unitInd y
  | k + 1, y => max (unitInd y) (linearTransfer signPlus k (nonlinearTransfer signPlus k) y)

private lemma transferPeriod_ge_six (k : ℕ) : 6 ≤ transferPeriod k := by
  unfold transferPeriod
  have : 3 ≤ 3 ^ (k + 1) := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private lemma denom_pos (k : ℕ) : (0 : ℚ) < (2 : ℚ) ^ (transferPeriod k) - 1 := by
  have hP : 1 ≤ transferPeriod k := by have := transferPeriod_ge_six k; omega
  have hpow : (2 : ℚ) ≤ (2 : ℚ) ^ (transferPeriod k) := by
    calc (2 : ℚ) = (2 : ℚ) ^ 1 := by norm_num
      _ ≤ (2 : ℚ) ^ (transferPeriod k) := pow_le_pow_right₀ (by norm_num) hP
  linarith

private lemma transferWeight_pos (k a : ℕ) : 0 < transferWeight k a := by
  unfold transferWeight
  exact div_pos (by positivity) (denom_pos k)

private lemma transferWeight_ge (k a : ℕ) (ha : a ≤ transferPeriod k) :
    (3 : ℚ) / (2 : ℚ) ^ a ≤ transferWeight k a := by
  unfold transferWeight
  have hd : (0 : ℚ) < (2 : ℚ) ^ (transferPeriod k) - 1 := denom_pos k
  have h2a : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  rw [div_le_div_iff₀ h2a hd]
  have hmul : (2 : ℚ) ^ a * (2 : ℚ) ^ (transferPeriod k - a) = (2 : ℚ) ^ (transferPeriod k) := by
    rw [← pow_add, Nat.add_sub_of_le ha]
  nlinarith

private lemma sum_transferWeight_sq_ge_three (k : ℕ) :
    (3 : ℚ) ≤ ∑ a ∈ Finset.Icc 1 (transferPeriod k), (transferWeight k a) ^ 2 := by
  set P := transferPeriod k
  have hP : 1 ≤ P := by have := transferPeriod_ge_six k; omega
  have hgeom : ∑ a ∈ Finset.Icc 1 P, ((2 : ℚ) ^ (P - a)) ^ 2 = ((4 : ℚ) ^ P - 1) / 3 := by
    have hbij : ∑ a ∈ Finset.Icc 1 P, ((2 : ℚ) ^ (P - a)) ^ 2 =
        ∑ j ∈ Finset.range P, (4 : ℚ) ^ j := by
      refine Finset.sum_bij (fun a _ => P - a) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_Icc] at ha
        simp only [Finset.mem_range]
        omega
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [Finset.mem_Icc] at ha₁ ha₂
        omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨P - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro a _
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
    rw [hbij, geom_sum_eq (by norm_num : (4 : ℚ) ≠ 1)]
    ring
  have hsum : ∑ a ∈ Finset.Icc 1 P, (transferWeight k a) ^ 2 =
      3 * ((2 : ℚ) ^ P + 1) / ((2 : ℚ) ^ P - 1) := by
    have h1 : ∑ a ∈ Finset.Icc 1 P, (transferWeight k a) ^ 2 =
        (9 / ((2 : ℚ) ^ P - 1) ^ 2) * ∑ a ∈ Finset.Icc 1 P, ((2 : ℚ) ^ (P - a)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold transferWeight
      change (3 * (2 : ℚ) ^ (P - a) / ((2 : ℚ) ^ P - 1)) ^ 2 =
        9 / ((2 : ℚ) ^ P - 1) ^ 2 * ((2 : ℚ) ^ (P - a)) ^ 2
      have hd : (2 : ℚ) ^ P - 1 ≠ 0 := (denom_pos k).ne'
      field_simp [hd]
      ring
    rw [h1, hgeom]
    have hd : (2 : ℚ) ^ P - 1 ≠ 0 := (denom_pos k).ne'
    have h4 : (4 : ℚ) ^ P = ((2 : ℚ) ^ P) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    field_simp [hd]
    ring
  rw [hsum]
  have hd : (0 : ℚ) < (2 : ℚ) ^ P - 1 := denom_pos k
  rw [le_div_iff₀ hd]
  linarith

private lemma unitInd_nonneg {N : ℕ} (y : ZMod N) : 0 ≤ unitInd y := by
  unfold unitInd; split_ifs <;> norm_num

private lemma unitInd_neg_three_pow {m : ℕ} (hm : 1 ≤ m) (y : ZMod (3 ^ m)) :
    unitInd (-y) = unitInd y := by
  have h3dvd : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
  have hval : (-y).val % 3 = (3 - y.val % 3) % 3 := by
    by_cases hy0 : y = 0
    · subst hy0; simp
    · have hlt : y.val < 3 ^ m := y.val_lt
      have hpos : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy0 ((ZMod.val_eq_zero y).mp h))
      have hneg_val : (-y).val = 3 ^ m - y.val := by
        rw [ZMod.neg_val, ite_eq_right_iff.mpr (fun h => absurd h hy0)]
      rw [hneg_val]
      obtain ⟨q, hq⟩ := h3dvd
      omega
  unfold unitInd
  rw [hval]
  by_cases h : y.val % 3 = 0
  · simp [h]
  · have hne : (3 - y.val % 3) % 3 ≠ 0 := by omega
    simp [h, hne]

private lemma nat_neg_pred_sum {M N A v : ℕ} (hM : M = 3 * N) (hv : v < M)
    (h1 : (A * v) % 3 = 1) :
    (A * (M - v) + 1) / 3 + (A * v - 1) / 3 = A * N := by
  have hle : A * v ≤ A * M := Nat.mul_le_mul_left A (le_of_lt hv)
  have hsub : A * (M - v) = A * M - A * v := Nat.mul_sub_left_distrib A M v
  have hAM : A * M = 3 * (A * N) := by rw [hM]; ring
  have hpos : 1 ≤ A * v := by
    by_contra h; have h0 : A * v = 0 := by omega
    rw [h0] at h1; simp at h1
  omega

private lemma predMinus_neg_eq_neg_predPlus (k a : ℕ) (y : ZMod (3 ^ (k + 2)))
    (hy : (2 ^ a * y.val) % 3 = 1) :
    predMinus k a (-y) = -predPlus k a y := by
  have hy_ne0 : y ≠ 0 := by
    intro h0; subst h0; simp at hy
  have hneg_val : (-y).val = 3 ^ (k + 2) - y.val := by
    rw [ZMod.neg_val, ite_eq_right_iff.mpr (fun h => absurd h hy_ne0)]
  have h3pow : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ]; ring
  have hsum_nat :
      (2 ^ a * (-y).val + 1) / 3 + (2 ^ a * y.val - 1) / 3 = 2 ^ a * 3 ^ (k + 1) := by
    rw [hneg_val]
    exact nat_neg_pred_sum h3pow y.val_lt hy
  unfold predMinus predPlus
  apply eq_neg_of_add_eq_zero_left
  rw [← Nat.cast_add, hsum_nat, Nat.cast_mul, ZMod.natCast_self, mul_zero]

private lemma nat_mod3_neg_branch {M N A v : ℕ} (hM : M = 3 * N) (hv : v < M) :
    (A * (M - v)) % 3 = 2 ↔ (A * v) % 3 = 1 := by
  have hle : A * v ≤ A * M := Nat.mul_le_mul_left A (le_of_lt hv)
  have hsub : A * (M - v) = A * M - A * v := Nat.mul_sub_left_distrib A M v
  have hAM : A * M = 3 * (A * N) := by rw [hM]; ring
  omega

private lemma mod3_neg_branch (k a : ℕ) (y : ZMod (3 ^ (k + 2))) :
    (2 ^ a * (-y).val) % 3 = 2 ↔ (2 ^ a * y.val) % 3 = 1 := by
  by_cases hy0 : y = 0
  · subst hy0; simp
  · have hneg_val : (-y).val = 3 ^ (k + 2) - y.val := by
      rw [ZMod.neg_val, ite_eq_right_iff.mpr (fun h => absurd h hy0)]
    rw [hneg_val]
    exact nat_mod3_neg_branch (N := 3 ^ (k + 1)) (by rw [pow_succ]; ring) y.val_lt

/-- **Exact Sign Reflection Symmetry (Moonshot #6, Section 6.1):**
`p_k^+(y) = p_k^-(-y)` for every depth `k` and every `y : ZMod (3^(k+1))`. -/
theorem ternary_transfer_sign_reflection :
    ∀ (k : ℕ) (y : ZMod (3 ^ (k + 1))),
      nonlinearTransfer true k y = nonlinearTransfer false k (-y) := by
  intro k
  induction k with
  | zero =>
    intro y
    simp only [nonlinearTransfer]
    exact (unitInd_neg_three_pow (m := 1) (by omega) y).symm
  | succ k ih =>
    intro y
    simp only [nonlinearTransfer]
    rw [unitInd_neg_three_pow (m := k + 2) (by omega) y]
    congr 1
    unfold linearTransfer
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : (2 ^ a * y.val) % 3 = 1
    · have h2 : (2 ^ a * (-y).val) % 3 = 2 := (mod3_neg_branch k a y).mpr h
      simp [h, h2, predMinus_neg_eq_neg_predPlus k a y h, ih]
    · have h2 : ¬ ((2 ^ a * (-y).val) % 3 = 2) := by rwa [mod3_neg_branch k a y]
      simp [h, h2]

private lemma nonlinearTransfer_ge_unitInd (signPlus : Bool) (k : ℕ) (y : ZMod (3 ^ (k + 1))) :
    unitInd y ≤ nonlinearTransfer signPlus k y := by
  cases k with
  | zero => exact le_refl _
  | succ k => exact le_max_left _ _

private lemma nonlinearTransfer_nonneg (signPlus : Bool) (k : ℕ) (y : ZMod (3 ^ (k + 1))) :
    0 ≤ nonlinearTransfer signPlus k y :=
  le_trans (unitInd_nonneg y) (nonlinearTransfer_ge_unitInd signPlus k y)

private lemma nat_div3_mod_of_mod_three_mul {M N v x : ℕ} (hM : M = 3 * N) (hx : x < N)
    (hmod : v % M = 3 * x + 1) :
    ((v - 1) / 3) % N = x := by
  have hdiv : M * (v / M) + (3 * x + 1) = v := by
    simpa [hmod] using Nat.div_add_mod v M
  have hsub : v - 1 = 3 * (N * (v / M) + x) := by
    have hmul : M * (v / M) = 3 * (N * (v / M)) := by rw [hM]; ring
    omega
  rw [hsub, Nat.mul_div_right _ (by decide : 0 < 3), Nat.mul_add_mod, Nat.mod_eq_of_lt hx]

private lemma nat_three_mul_mod_of_mod3 {M N v : ℕ} (hM : M = 3 * N) (hv : v % 3 = 1) :
    (3 * (((v - 1) / 3) % N) + 1) % M = v % M := by
  have hpos : 1 ≤ v := by
    by_contra h; have h0 : v = 0 := by omega
    rw [h0] at hv; simp at hv
  set m := (v - 1) / 3
  have h3m : 3 * m + 1 = v := by omega
  have hdiv := Nat.div_add_mod m N
  have heq : v = M * (m / N) + (3 * (m % N) + 1) := by
    have hmul : 3 * (N * (m / N)) = M * (m / N) := by rw [hM]; ring
    omega
  rw [heq, Nat.mul_add_mod]

private lemma predPlus_bijection_sum (k a : ℕ) (g : ZMod (3 ^ (k + 1)) → ℚ) :
    ∑ y : ZMod (3 ^ (k + 2)),
      (if (2 ^ a * y.val) % 3 = 1 then g (predPlus k a y) else 0) =
    ∑ x : ZMod (3 ^ (k + 1)), g x := by
  have : NeZero (3 ^ (k + 2)) := ⟨by positivity⟩
  have : NeZero (3 ^ (k + 1)) := ⟨by positivity⟩
  have hcop : Nat.Coprime (2 ^ a) (3 ^ (k + 2)) :=
    ((by decide : Nat.Coprime 2 3).pow_left a).pow_right (k + 2)
  have hu : IsUnit ((2 ^ a : ℕ) : ZMod (3 ^ (k + 2))) :=
    (ZMod.isUnit_iff_coprime (2 ^ a) (3 ^ (k + 2))).mpr hcop
  let inv2a : ZMod (3 ^ (k + 2)) := (hu.unit⁻¹ : (ZMod (3 ^ (k + 2)))ˣ)
  have hmul_inv : ((2 ^ a : ℕ) : ZMod (3 ^ (k + 2))) * inv2a = 1 := hu.mul_val_inv
  have hinv_mul : inv2a * ((2 ^ a : ℕ) : ZMod (3 ^ (k + 2))) = 1 := hu.val_inv_mul
  let ψ : ZMod (3 ^ (k + 1)) → ZMod (3 ^ (k + 2)) :=
    fun x => inv2a * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (k + 2)))
  have hψ_mul (x : ZMod (3 ^ (k + 1))) :
      ((2 ^ a : ℕ) : ZMod (3 ^ (k + 2))) * ψ x = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (k + 2))) := by
    simp only [ψ, ← mul_assoc, hmul_inv, one_mul]
  have hψ_mod (x : ZMod (3 ^ (k + 1))) :
      (2 ^ a * (ψ x).val) % (3 ^ (k + 2)) = 3 * x.val + 1 := by
    have hcast : ((2 ^ a * (ψ x).val : ℕ) : ZMod (3 ^ (k + 2))) =
        ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (k + 2))) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, hψ_mul]
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    change (2 ^ a * (ψ x).val) % (3 ^ (k + 2)) = (3 * x.val + 1) % (3 ^ (k + 2)) at hmod
    have hlt : 3 * x.val + 1 < 3 ^ (k + 2) := by
      have hx := x.val_lt
      have h3 : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ]; ring
      omega
    rwa [Nat.mod_eq_of_lt hlt] at hmod
  have hψ_mod3 (x : ZMod (3 ^ (k + 1))) : (2 ^ a * (ψ x).val) % 3 = 1 := by
    have h3dvd : 3 ∣ 3 ^ (k + 2) := dvd_pow_self 3 (by omega)
    rw [← Nat.mod_mod_of_dvd (2 ^ a * (ψ x).val) h3dvd, hψ_mod x]
    omega
  have hpred_ψ (x : ZMod (3 ^ (k + 1))) : predPlus k a (ψ x) = x := by
    unfold predPlus
    have hdiv_mod : ((2 ^ a * (ψ x).val - 1) / 3) % (3 ^ (k + 1)) = x.val :=
      nat_div3_mod_of_mod_three_mul (by rw [pow_succ]; ring) x.val_lt (hψ_mod x)
    have hmod_eq : ((2 ^ a * (ψ x).val - 1) / 3) ≡ x.val [MOD 3 ^ (k + 1)] := by
      change ((2 ^ a * (ψ x).val - 1) / 3) % (3 ^ (k + 1)) = x.val % (3 ^ (k + 1))
      rw [hdiv_mod, Nat.mod_eq_of_lt x.val_lt]
    have hcast : (((2 ^ a * (ψ x).val - 1) / 3 : ℕ) : ZMod (3 ^ (k + 1))) =
        (x.val : ZMod (3 ^ (k + 1))) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_eq
    rwa [ZMod.natCast_zmod_val] at hcast
  have hψ_pred (y : ZMod (3 ^ (k + 2))) (hy : (2 ^ a * y.val) % 3 = 1) :
      ψ (predPlus k a y) = y := by
    have hmul : ((2 ^ a : ℕ) : ZMod (3 ^ (k + 2))) * ψ (predPlus k a y) =
        ((2 ^ a : ℕ) : ZMod (3 ^ (k + 2))) * y := by
      rw [hψ_mul]
      unfold predPlus
      have hval_pred : (((2 ^ a * y.val - 1) / 3 : ℕ) : ZMod (3 ^ (k + 1))).val =
          ((2 ^ a * y.val - 1) / 3) % (3 ^ (k + 1)) := ZMod.val_natCast _ _
      rw [hval_pred]
      have hcast_y : ((2 ^ a : ℕ) : ZMod (3 ^ (k + 2))) * y =
          ((2 ^ a * y.val : ℕ) : ZMod (3 ^ (k + 2))) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      rw [hcast_y]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
        (nat_three_mul_mod_of_mod3 (by rw [pow_succ]; ring) hy)
    calc ψ (predPlus k a y)
        = (inv2a * ((2 ^ a : ℕ) : ZMod (3 ^ (k + 2)))) * ψ (predPlus k a y) := by
            rw [hinv_mul, one_mul]
      _ = inv2a * (((2 ^ a : ℕ) : ZMod (3 ^ (k + 2))) * ψ (predPlus k a y)) := by ring
      _ = inv2a * (((2 ^ a : ℕ) : ZMod (3 ^ (k + 2))) * y) := by rw [hmul]
      _ = (inv2a * ((2 ^ a : ℕ) : ZMod (3 ^ (k + 2)))) * y := by ring
      _ = y := by rw [hinv_mul, one_mul]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun x _ => ψ x) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψ_mod3 x⟩
  · intro x₁ _ x₂ _ heq
    have := congrArg (predPlus k a) heq
    rwa [hpred_ψ x₁, hpred_ψ x₂] at this
  · intro y hy
    have hy3 : (2 ^ a * y.val) % 3 = 1 := (Finset.mem_filter.mp hy).2
    exact ⟨predPlus k a y, Finset.mem_univ _, hψ_pred y hy3⟩
  · intro x _
    rw [hpred_ψ x]

private lemma card_mod9_eq2 (k : ℕ) :
    (Finset.univ.filter (fun y : ZMod (3 ^ (k + 2)) => y.val % 9 = 2)).card = 3 ^ k := by
  have : NeZero (3 ^ (k + 2)) := ⟨by positivity⟩
  have hbij : Finset.univ.filter (fun y : ZMod (3 ^ (k + 2)) => y.val % 9 = 2) =
      (Finset.range (3 ^ k)).image (fun q => ((9 * q + 2 : ℕ) : ZMod (3 ^ (k + 2)))) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    have h3pow : 3 ^ (k + 2) = 9 * 3 ^ k := by rw [pow_succ, pow_succ]; ring
    constructor
    · intro hy
      refine ⟨y.val / 9, ?_, ?_⟩
      · have hlt := y.val_lt; omega
      · have hval : 9 * (y.val / 9) + 2 = y.val := by omega
        rw [hval, ZMod.natCast_zmod_val]
    · rintro ⟨q, hq, rfl⟩
      have hlt : 9 * q + 2 < 3 ^ (k + 2) := by omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      omega
  rw [hbij, Finset.card_image_of_injOn, Finset.card_range]
  intro q₁ hq₁ q₂ hq₂ heq
  simp only [Finset.mem_coe, Finset.mem_range] at hq₁ hq₂
  have h3pow : 3 ^ (k + 2) = 9 * 3 ^ k := by rw [pow_succ, pow_succ]; ring
  have h1 : 9 * q₁ + 2 < 3 ^ (k + 2) := by omega
  have h2 : 9 * q₂ + 2 < 3 ^ (k + 2) := by omega
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
  omega

private lemma sum_sq_ge_diag_plus_pair {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (t : ι → ℚ) (ht : ∀ i ∈ s, 0 ≤ t i) {i₁ i₂ : ι} (hi₁ : i₁ ∈ s) (hi₂ : i₂ ∈ s) (hne : i₁ ≠ i₂) :
    (∑ i ∈ s, (t i) ^ 2) + 2 * t i₁ * t i₂ ≤ (∑ i ∈ s, t i) ^ 2 := by
  have hexp : (∑ i ∈ s, t i) ^ 2 =
      (∑ i ∈ s, (t i) ^ 2) + ∑ i ∈ s, ∑ j ∈ s.erase i, t i * t j := by
    rw [sq, Finset.sum_mul]
    have h1 : ∀ i ∈ s, t i * ∑ j ∈ s, t j = (t i) ^ 2 + ∑ j ∈ s.erase i, t i * t j := by
      intro i hi
      rw [Finset.mul_sum, ← Finset.add_sum_erase s (fun j => t i * t j) hi, sq]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  rw [hexp]
  have hnonneg : ∀ i ∈ s, ∀ j ∈ s.erase i, 0 ≤ t i * t j := by
    intro i hi j hj
    exact mul_nonneg (ht i hi) (ht j (Finset.mem_of_mem_erase hj))
  have hpair_le : 2 * t i₁ * t i₂ ≤ ∑ i ∈ s, ∑ j ∈ s.erase i, t i * t j := by
    have hpair1 : t i₁ * t i₂ ≤ ∑ j ∈ s.erase i₁, t i₁ * t j :=
      Finset.single_le_sum (fun j hj => hnonneg i₁ hi₁ j hj) (Finset.mem_erase.mpr ⟨hne.symm, hi₂⟩)
    have hpair2 : t i₂ * t i₁ ≤ ∑ j ∈ s.erase i₂, t i₂ * t j :=
      Finset.single_le_sum (fun j hj => hnonneg i₂ hi₂ j hj) (Finset.mem_erase.mpr ⟨hne, hi₁⟩)
    have hsub : {i₁, i₂} ⊆ s := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle_s : ∑ i ∈ ({i₁, i₂} : Finset ι), ∑ j ∈ s.erase i, t i * t j ≤
        ∑ i ∈ s, ∑ j ∈ s.erase i, t i * t j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ =>
        Finset.sum_nonneg fun j hj => hnonneg i hi j hj
    rw [Finset.sum_pair hne] at hle_s
    linarith
  linarith

/-- **Critical Second-Moment Lower Bound (Moonshot #6, Theorem 1):**
For every depth `k : ℕ`,
`(1 / 3^(k+1)) * ∑ y : ZMod (3^(k+1)), (p_k^+(y))^2 ≥ 2/3 + k/8`. -/
theorem ternary_transfer_second_moment_lower (k : ℕ) :
    (2 / 3 : ℚ) + (k : ℚ) / 8 ≤
      (1 / (3 ^ (k + 1) : ℚ)) *
        ∑ y : ZMod (3 ^ (k + 1)), (nonlinearTransfer true k y) ^ 2 := by
  induction k with
  | zero =>
    have hsum : ∑ y : ZMod (3 ^ 1), (unitInd y) ^ 2 = 2 := by
      have huniv : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      have h0 : unitInd (0 : ZMod (3 ^ 1)) = 0 := by simp [unitInd]
      have h1 : unitInd (1 : ZMod (3 ^ 1)) = 1 := by
        unfold unitInd; rw [ite_eq_right_iff.mpr (by decide)]
      have h2 : unitInd (2 : ZMod (3 ^ 1)) = 1 := by
        unfold unitInd; rw [ite_eq_right_iff.mpr (by decide)]
      rw [h0, h1, h2]
      norm_num
    simp only [nonlinearTransfer, Nat.cast_zero, zero_div, add_zero, zero_add]
    rw [hsum]
    norm_num
  | succ k ih =>
    set P := transferPeriod k
    have hP6 : 6 ≤ P := transferPeriod_ge_six k
    have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 P := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h3_mem : (3 : ℕ) ∈ Finset.Icc 1 P := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h13_ne : (1 : ℕ) ≠ 3 := by decide
    -- Pointwise lower bound: p_{k+1}(y)^2 ≥ (L p_k)(y)^2 ≥ diag(y) + cross_{1,3}(y)
    let term (y : ZMod (3 ^ (k + 2))) (a : ℕ) : ℚ :=
      if (2 ^ a * y.val) % 3 = 1 then
        transferWeight k a * nonlinearTransfer true k (predPlus k a y)
      else 0
    have hterm_nn (y : ZMod (3 ^ (k + 2))) (a : ℕ) : 0 ≤ term y a := by
      dsimp only [term]
      split_ifs
      · exact mul_nonneg (le_of_lt (transferWeight_pos k a)) (nonlinearTransfer_nonneg true k _)
      · exact le_refl 0
    have hpt (y : ZMod (3 ^ (k + 2))) :
        (∑ a ∈ Finset.Icc 1 P, (term y a) ^ 2) + 2 * term y 1 * term y 3 ≤
          (nonlinearTransfer true (k + 1) y) ^ 2 := by
      have hlin_le : linearTransfer true k (nonlinearTransfer true k) y ≤
          nonlinearTransfer true (k + 1) y := le_max_right _ _
      have hlin_nn : 0 ≤ linearTransfer true k (nonlinearTransfer true k) y := by
        unfold linearTransfer
        exact Finset.sum_nonneg fun a _ => by simpa [term] using hterm_nn y a
      have hsq_le : (linearTransfer true k (nonlinearTransfer true k) y) ^ 2 ≤
          (nonlinearTransfer true (k + 1) y) ^ 2 :=
        pow_le_pow_left₀ hlin_nn hlin_le 2
      have hlin_eq : linearTransfer true k (nonlinearTransfer true k) y =
          ∑ a ∈ Finset.Icc 1 P, term y a := by
        unfold linearTransfer; simp [term, P]
      rw [hlin_eq] at hsq_le
      exact le_trans (sum_sq_ge_diag_plus_pair (Finset.Icc 1 P) (term y) (fun a _ => hterm_nn y a)
        h1_mem h3_mem h13_ne) hsq_le
    -- Sum pointwise bound over all y : ZMod (3^(k+2))
    have hsum_all :
        (∑ y : ZMod (3 ^ (k + 2)), ∑ a ∈ Finset.Icc 1 P, (term y a) ^ 2) +
          ∑ y : ZMod (3 ^ (k + 2)), 2 * term y 1 * term y 3 ≤
        ∑ y : ZMod (3 ^ (k + 2)), (nonlinearTransfer true (k + 1) y) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun y _ => hpt y
    -- Bound 1: Diagonal sum ≥ 3 * ∑ x, p_k(x)^2
    have hdiag :
        3 * (∑ x : ZMod (3 ^ (k + 1)), (nonlinearTransfer true k x) ^ 2) ≤
          ∑ y : ZMod (3 ^ (k + 2)), ∑ a ∈ Finset.Icc 1 P, (term y a) ^ 2 := by
      rw [Finset.sum_comm]
      have hinner : ∀ a ∈ Finset.Icc 1 P,
          ∑ y : ZMod (3 ^ (k + 2)), (term y a) ^ 2 =
            (transferWeight k a) ^ 2 *
              ∑ x : ZMod (3 ^ (k + 1)), (nonlinearTransfer true k x) ^ 2 := by
        intro a _
        have hrew : ∀ y : ZMod (3 ^ (k + 2)),
            (term y a) ^ 2 = if (2 ^ a * y.val) % 3 = 1 then
              (transferWeight k a) ^ 2 * (nonlinearTransfer true k (predPlus k a y)) ^ 2
            else 0 := by
          intro y; dsimp only [term]; split_ifs <;> ring
        simp_rw [hrew]
        rw [predPlus_bijection_sum k a
              (fun x => (transferWeight k a) ^ 2 * (nonlinearTransfer true k x) ^ 2),
            ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right (sum_transferWeight_sq_ge_three k) ?_
      exact Finset.sum_nonneg fun x _ => sq_nonneg _
    -- Bound 2: Cross term (a=1, b=3) on y ≡ 2 (mod 9) contributes ≥ (9/8) * 3^k
    have hcross :
        (9 / 8 : ℚ) * (3 ^ k : ℚ) ≤
          ∑ y : ZMod (3 ^ (k + 2)), 2 * term y 1 * term y 3 := by
      have hw1 : (3 / 2 : ℚ) ≤ transferWeight k 1 := by
        simpa using transferWeight_ge k 1 (by omega)
      have hw3 : (3 / 8 : ℚ) ≤ transferWeight k 3 := by
        have := transferWeight_ge k 3 (by omega)
        norm_num at this ⊢; exact this
      let S9 := Finset.univ.filter (fun y : ZMod (3 ^ (k + 2)) => y.val % 9 = 2)
      have hle_sub : ∑ y ∈ S9, 2 * term y 1 * term y 3 ≤
          ∑ y : ZMod (3 ^ (k + 2)), 2 * term y 1 * term y 3 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ =>
          mul_nonneg (mul_nonneg (by norm_num) (hterm_nn y 1)) (hterm_nn y 3)
      have hterm_S9 : ∀ y ∈ S9, (9 / 8 : ℚ) ≤ 2 * term y 1 * term y 3 := by
        intro y hy
        have hy9 : y.val % 9 = 2 := (Finset.mem_filter.mp hy).2
        have hm1 : (2 ^ 1 * y.val) % 3 = 1 := by omega
        have hm3 : (2 ^ 3 * y.val) % 3 = 1 := by omega
        have h3pow : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (by omega)
        have hu1 : (predPlus k 1 y).val % 3 ≠ 0 := by
          unfold predPlus
          rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3pow]
          omega
        have hu3 : (predPlus k 3 y).val % 3 ≠ 0 := by
          unfold predPlus
          rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3pow]
          omega
        have hp1 : (1 : ℚ) ≤ nonlinearTransfer true k (predPlus k 1 y) := by
          have h := nonlinearTransfer_ge_unitInd true k (predPlus k 1 y)
          unfold unitInd at h; simpa [hu1] using h
        have hp3 : (1 : ℚ) ≤ nonlinearTransfer true k (predPlus k 3 y) := by
          have h := nonlinearTransfer_ge_unitInd true k (predPlus k 3 y)
          unfold unitInd at h; simpa [hu3] using h
        have ht1 : (3 / 2 : ℚ) ≤ term y 1 := by
          dsimp only [term]; simp only [hm1, ↓reduceIte]
          calc (3 / 2 : ℚ) = (3 / 2 : ℚ) * 1 := by ring
            _ ≤ transferWeight k 1 * nonlinearTransfer true k (predPlus k 1 y) :=
              mul_le_mul hw1 hp1 (by norm_num) (le_of_lt (transferWeight_pos k 1))
        have ht3 : (3 / 8 : ℚ) ≤ term y 3 := by
          dsimp only [term]; simp only [hm3, ↓reduceIte]
          calc (3 / 8 : ℚ) = (3 / 8 : ℚ) * 1 := by ring
            _ ≤ transferWeight k 3 * nonlinearTransfer true k (predPlus k 3 y) :=
              mul_le_mul hw3 hp3 (by norm_num) (le_of_lt (transferWeight_pos k 3))
        nlinarith
      calc (9 / 8 : ℚ) * (3 ^ k : ℚ)
          = ∑ _y ∈ S9, (9 / 8 : ℚ) := by
            rw [Finset.sum_const, card_mod9_eq2 k, nsmul_eq_mul]; push_cast; ring
        _ ≤ ∑ y ∈ S9, 2 * term y 1 * term y 3 := Finset.sum_le_sum hterm_S9
        _ ≤ ∑ y : ZMod (3 ^ (k + 2)), 2 * term y 1 * term y 3 := hle_sub
    -- Combine diagonal + cross term and divide by 3^(k+2)
    have hpow_pos : (0 : ℚ) < (3 ^ (k + 2) : ℚ) := by positivity
    have h3pow : (3 ^ (k + 2) : ℚ) = 3 * (3 ^ (k + 1) : ℚ) := by rw [pow_succ]; ring
    have h9pow : (3 ^ (k + 2) : ℚ) = 9 * (3 ^ k : ℚ) := by rw [pow_succ, pow_succ]; ring
    have hstep_ineq :
        (1 / (3 ^ (k + 1) : ℚ)) *
          (∑ x : ZMod (3 ^ (k + 1)), (nonlinearTransfer true k x) ^ 2) + 1 / 8 ≤
        (1 / (3 ^ (k + 2) : ℚ)) *
          ∑ y : ZMod (3 ^ (k + 2)), (nonlinearTransfer true (k + 1) y) ^ 2 := by
      have hcomb : 3 * (∑ x : ZMod (3 ^ (k + 1)), (nonlinearTransfer true k x) ^ 2) +
          (9 / 8 : ℚ) * (3 ^ k : ℚ) ≤
          ∑ y : ZMod (3 ^ (k + 2)), (nonlinearTransfer true (k + 1) y) ^ 2 := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg zero_le_one (le_of_lt hpow_pos))
      have hsimp :
          (1 / (3 ^ (k + 2) : ℚ)) *
            (3 * (∑ x : ZMod (3 ^ (k + 1)), (nonlinearTransfer true k x) ^ 2) +
              (9 / 8 : ℚ) * (3 ^ k : ℚ)) =
          (1 / (3 ^ (k + 1) : ℚ)) *
            (∑ x : ZMod (3 ^ (k + 1)), (nonlinearTransfer true k x) ^ 2) + 1 / 8 := by
        have h3k : (3 ^ k : ℚ) ≠ 0 := by positivity
        have h3k1 : (3 ^ (k + 1) : ℚ) ≠ 0 := by positivity
        rw [mul_add]
        congr 1
        · rw [h3pow]; field_simp [h3k1]
        · rw [h9pow]; field_simp [h3k]
      linarith
    push_cast
    linarith

/-- The `j`-th transported `-1` singularity `q_j = -1 + (1/2) (3/2)^j` in `ZMod (3^r)`. -/
def transportedSingularity (j r : ℕ) : ZMod (3 ^ r) :=
  (-1 : ZMod (3 ^ r)) + (2 : ZMod (3 ^ r))⁻¹ * (3 * (2 : ZMod (3 ^ r))⁻¹) ^ j

private lemma two_mul_inv_zmod_three_pow (r : ℕ) :
    (2 : ZMod (3 ^ r)) * (2 : ZMod (3 ^ r))⁻¹ = 1 := by
  have : NeZero (3 ^ r) := ⟨by positivity⟩
  have hcop : Nat.Coprime 2 (3 ^ r) := (by decide : Nat.Coprime 2 3).pow_right r
  have hu : IsUnit (2 : ZMod (3 ^ r)) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (3 ^ r)).mpr hcop
  exact ZMod.mul_inv_of_unit (2 : ZMod (3 ^ r)) hu

private lemma predPlus_of_mul_eq (k a : ℕ) (y : ZMod (3 ^ (k + 2))) (x : ZMod (3 ^ (k + 1)))
    (heq : ((2 ^ a : ℕ) : ZMod (3 ^ (k + 2))) * y = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (k + 2)))) :
    (2 ^ a * y.val) % 3 = 1 ∧ predPlus k a y = x := by
  have hcast : ((2 ^ a * y.val : ℕ) : ZMod (3 ^ (k + 2))) =
      ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (k + 2))) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, heq]
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  change (2 ^ a * y.val) % (3 ^ (k + 2)) = (3 * x.val + 1) % (3 ^ (k + 2)) at hmod
  have h3pow : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ]; ring
  have hlt : 3 * x.val + 1 < 3 ^ (k + 2) := by have := x.val_lt; omega
  rw [Nat.mod_eq_of_lt hlt] at hmod
  have h3dvd : 3 ∣ 3 ^ (k + 2) := dvd_pow_self 3 (by omega)
  have hm3 : (2 ^ a * y.val) % 3 = 1 := by
    rw [← Nat.mod_mod_of_dvd _ h3dvd, hmod]; omega
  refine ⟨hm3, ?_⟩
  unfold predPlus
  have hdiv_mod : ((2 ^ a * y.val - 1) / 3) % (3 ^ (k + 1)) = x.val :=
    nat_div3_mod_of_mod_three_mul (by rw [pow_succ]; ring) x.val_lt hmod
  have hmod_eq : ((2 ^ a * y.val - 1) / 3) ≡ x.val [MOD 3 ^ (k + 1)] := by
    change ((2 ^ a * y.val - 1) / 3) % (3 ^ (k + 1)) = x.val % (3 ^ (k + 1))
    rw [hdiv_mod, Nat.mod_eq_of_lt x.val_lt]
  have hcast' : (((2 ^ a * y.val - 1) / 3 : ℕ) : ZMod (3 ^ (k + 1))) =
      (x.val : ZMod (3 ^ (k + 1))) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_eq
  rwa [ZMod.natCast_zmod_val] at hcast'

private lemma linearTransfer_ge_single (k a : ℕ) (ha1 : 1 ≤ a) (haP : a ≤ transferPeriod k)
    (y : ZMod (3 ^ (k + 2))) (hy : (2 ^ a * y.val) % 3 = 1) :
    ((3 : ℚ) / (2 : ℚ) ^ a) * nonlinearTransfer true k (predPlus k a y) ≤
      nonlinearTransfer true (k + 1) y := by
  refine le_trans ?_ (le_max_right _ _)
  unfold linearTransfer
  have hterm_nn : ∀ b ∈ Finset.Icc 1 (transferPeriod k),
      0 ≤ (if (2 ^ b * y.val) % 3 = 1 then
        transferWeight k b * nonlinearTransfer true k (predPlus k b y) else 0) := by
    intro b _
    split_ifs
    · exact mul_nonneg (le_of_lt (transferWeight_pos k b)) (nonlinearTransfer_nonneg true k _)
    · exact le_refl 0
  have hsingle := Finset.single_le_sum hterm_nn (Finset.mem_Icc.mpr ⟨ha1, haP⟩)
  simp only [↓reduceIte]
  simp only [hy, ↓reduceIte] at hsingle
  refine le_trans ?_ hsingle
  exact mul_le_mul_of_nonneg_right (transferWeight_ge k a haP) (nonlinearTransfer_nonneg true k _)

private lemma nonlinearTransfer_neg_one_lower (k : ℕ) :
    (3 / 2 : ℚ) ^ k ≤ nonlinearTransfer true k (-1 : ZMod (3 ^ (k + 1))) := by
  induction k with
  | zero =>
    have h : nonlinearTransfer true 0 (-1 : ZMod (3 ^ 1)) = 1 := by
      simp [nonlinearTransfer, unitInd]
    rw [h]; norm_num
  | succ k ih =>
    have hmul : ((2 ^ 1 : ℕ) : ZMod (3 ^ (k + 2))) * (-1 : ZMod (3 ^ (k + 2))) =
        ((3 * (-1 : ZMod (3 ^ (k + 1))).val + 1 : ℕ) : ZMod (3 ^ (k + 2))) := by
      have : NeZero (3 ^ (k + 1)) := ⟨by positivity⟩
      have hval : (-1 : ZMod (3 ^ (k + 1))).val = 3 ^ (k + 1) - 1 := by
        have h1ne0 : (1 : ZMod (3 ^ (k + 1))) ≠ 0 := by
          intro h
          have hdvd := (ZMod.natCast_eq_zero_iff 1 (3 ^ (k + 1))).mp (by simpa using h)
          have hge3 : 3 ≤ 3 ^ (k + 1) := by
            calc 3 = 3 ^ 1 := by norm_num
              _ ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have := Nat.le_of_dvd (by decide) hdvd
          omega
        rw [ZMod.neg_val, ite_eq_right_iff.mpr (fun h => absurd h h1ne0)]
        have hval1 : (1 : ZMod (3 ^ (k + 1))).val = 1 := by
          have hgt1 : 1 < 3 ^ (k + 1) := by
            calc 1 < 3 ^ 1 := by norm_num
              _ ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have : Fact (1 < 3 ^ (k + 1)) := ⟨hgt1⟩
          exact ZMod.val_one (3 ^ (k + 1))
        rw [hval1]
      rw [hval]
      have h3ge : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
      have h3pow : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ]; ring
      have heq_nat : 3 * (3 ^ (k + 1) - 1) + 1 = 3 ^ (k + 2) - 2 := by omega
      rw [heq_nat]
      have hge2 : 2 ≤ 3 ^ (k + 2) := by
        have : 3 ≤ 3 ^ (k + 2) := by
          calc 3 = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [Nat.cast_sub hge2, ZMod.natCast_self, zero_sub]
      norm_num
    obtain ⟨hm3, hpred⟩ := predPlus_of_mul_eq k 1 (-1) (-1) hmul
    have hP := transferPeriod_ge_six k
    have hstep := linearTransfer_ge_single k 1 (by omega) (by omega) (-1) hm3
    rw [hpred] at hstep
    calc (3 / 2 : ℚ) ^ (k + 1)
        = ((3 : ℚ) / (2 : ℚ) ^ 1) * (3 / 2 : ℚ) ^ k := by rw [pow_succ]; ring
      _ ≤ ((3 : ℚ) / (2 : ℚ) ^ 1) * nonlinearTransfer true k (-1) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ nonlinearTransfer true (k + 1) (-1) := hstep

private lemma nat_three_mul_lift {M N zv xv : ℕ} (hM : M = 3 * N) (hmod : zv % N = xv) :
    3 * zv = M * (zv / N) + 3 * xv := by
  have hdiv : N * (zv / N) + xv = zv := by
    simpa [hmod] using Nat.div_add_mod zv N
  calc 3 * zv = 3 * (N * (zv / N) + xv) := by rw [hdiv]
    _ = (3 * N) * (zv / N) + 3 * xv := by ring
    _ = M * (zv / N) + 3 * xv := by rw [← hM]

private lemma three_mul_val_eq_lift (k : ℕ) (x : ZMod (3 ^ (k + 1))) (z : ZMod (3 ^ (k + 2)))
    (hproj : ZMod.castHom (⟨3, by rw [pow_succ]⟩ : 3 ^ (k + 1) ∣ 3 ^ (k + 2))
        (ZMod (3 ^ (k + 1))) z = x) :
    ((3 * x.val : ℕ) : ZMod (3 ^ (k + 2))) = 3 * z := by
  have hz_mod : z.val % 3 ^ (k + 1) = x.val := by
    have hcast : (z.val : ZMod (3 ^ (k + 1))) = x := by
      have := hproj
      rw [← ZMod.natCast_zmod_val z, map_natCast] at this
      exact this
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast] at hval
  have hmul : 3 * z.val = 3 ^ (k + 2) * (z.val / 3 ^ (k + 1)) + 3 * x.val :=
    nat_three_mul_lift (by rw [pow_succ]; ring) hz_mod
  have hcast : ((3 * z.val : ℕ) : ZMod (3 ^ (k + 2))) =
      ((3 * x.val : ℕ) : ZMod (3 ^ (k + 2))) := by
    rw [hmul, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  rw [← hcast, Nat.cast_mul, ZMod.natCast_zmod_val]
  simp

private lemma cast_transportedSingularity (j k : ℕ) :
    ZMod.castHom (⟨3, by rw [pow_succ]⟩ : 3 ^ (k + 1) ∣ 3 ^ (k + 2))
      (ZMod (3 ^ (k + 1))) (transportedSingularity j (k + 2)) =
      transportedSingularity j (k + 1) := by
  have hdvd : 3 ^ (k + 1) ∣ 3 ^ (k + 2) := ⟨3, by rw [pow_succ]⟩
  let f := ZMod.castHom hdvd (ZMod (3 ^ (k + 1)))
  change f (transportedSingularity j (k + 2)) = transportedSingularity j (k + 1)
  unfold transportedSingularity
  have hinv : f ((2 : ZMod (3 ^ (k + 2)))⁻¹) = (2 : ZMod (3 ^ (k + 1)))⁻¹ := by
    have h2 := congrArg f (two_mul_inv_zmod_three_pow (k + 2))
    simp only [map_mul, map_ofNat, map_one] at h2
    have hmul := congrArg (fun z => (2 : ZMod (3 ^ (k + 1)))⁻¹ * z) h2
    rw [← mul_assoc, mul_comm ((2 : ZMod (3 ^ (k + 1)))⁻¹) 2,
        two_mul_inv_zmod_three_pow (k + 1), one_mul, mul_one] at hmul
    exact hmul
  simp only [map_add, map_neg, map_one, map_mul, map_pow, map_ofNat, hinv]

/-- **Transported `3`-Adic Singularities Lower Bound (Moonshot #6, Section 1.2, Eq. 1):**
For every `j < k` (i.e. `r = k + 1 > j + 1`), at the transported singularity
`q_j = -1 + (1/2) (3/2)^j mod 3^(k+1)`,
`p_k^+(q_j) ≥ (1/2) * (3/2)^k`. -/
theorem transported_minus_one_singularity_lower :
    ∀ (j k : ℕ), j < k →
      (1 / 2 : ℚ) * ((3 / 2 : ℚ) ^ k) ≤
        nonlinearTransfer true k (transportedSingularity j (k + 1)) := by
  intro j
  induction j with
  | zero =>
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    -- At j = 0: q_0 = -1 + 1/2 = -1/2 in ZMod (3^(m+2)), so 4 * q_0 = -2 = 3 * (-1) + 1
    have hmul : ((2 ^ 2 : ℕ) : ZMod (3 ^ (m + 2))) * transportedSingularity 0 (m + 2) =
        ((3 * (-1 : ZMod (3 ^ (m + 1))).val + 1 : ℕ) : ZMod (3 ^ (m + 2))) := by
      have hproj : ZMod.castHom (⟨3, by rw [pow_succ]⟩ : 3 ^ (m + 1) ∣ 3 ^ (m + 2))
          (ZMod (3 ^ (m + 1))) (-1 : ZMod (3 ^ (m + 2))) = (-1 : ZMod (3 ^ (m + 1))) := by
        rw [map_neg, map_one]
      rw [Nat.cast_add, Nat.cast_one, three_mul_val_eq_lift m (-1) (-1) hproj]
      unfold transportedSingularity
      simp only [pow_zero, mul_one]
      have h2 := two_mul_inv_zmod_three_pow (m + 2)
      have h4 : ((2 ^ 2 : ℕ) : ZMod (3 ^ (m + 2))) = 2 * 2 := by norm_num
      rw [h4, mul_add, mul_neg, mul_one, mul_assoc, h2, mul_one]
      ring
    obtain ⟨hm3, hpred⟩ := predPlus_of_mul_eq m 2 (transportedSingularity 0 (m + 2)) (-1) hmul
    have hP := transferPeriod_ge_six m
    have hstep := linearTransfer_ge_single m 2 (by omega) (by omega)
      (transportedSingularity 0 (m + 2)) hm3
    rw [hpred] at hstep
    have hneg1 := nonlinearTransfer_neg_one_lower m
    calc (1 / 2 : ℚ) * (3 / 2 : ℚ) ^ (m + 1)
        = ((3 : ℚ) / (2 : ℚ) ^ 2) * (3 / 2 : ℚ) ^ m := by rw [pow_succ]; ring
      _ ≤ ((3 : ℚ) / (2 : ℚ) ^ 2) * nonlinearTransfer true m (-1) :=
        mul_le_mul_of_nonneg_left hneg1 (by positivity)
      _ ≤ nonlinearTransfer true (m + 1) (transportedSingularity 0 (m + 2)) := hstep
  | succ j ih =>
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    -- At j + 1: 2 * q_{j+1} = 3 * q_j + 1 in ZMod (3^(m+2))
    have hmul : ((2 ^ 1 : ℕ) : ZMod (3 ^ (m + 2))) * transportedSingularity (j + 1) (m + 2) =
        ((3 * (transportedSingularity j (m + 1)).val + 1 : ℕ) : ZMod (3 ^ (m + 2))) := by
      rw [Nat.cast_add, Nat.cast_one,
          three_mul_val_eq_lift m (transportedSingularity j (m + 1))
            (transportedSingularity j (m + 2)) (cast_transportedSingularity j m)]
      unfold transportedSingularity
      have h2 := two_mul_inv_zmod_three_pow (m + 2)
      simp only [pow_one, Nat.cast_ofNat]
      rw [mul_add, mul_neg, mul_one, ← mul_assoc, h2, one_mul, pow_succ']
      ring
    obtain ⟨hm3, hpred⟩ := predPlus_of_mul_eq m 1
      (transportedSingularity (j + 1) (m + 2)) (transportedSingularity j (m + 1)) hmul
    have hP := transferPeriod_ge_six m
    have hstep := linearTransfer_ge_single m 1 (by omega) (by omega)
      (transportedSingularity (j + 1) (m + 2)) hm3
    rw [hpred] at hstep
    have hih := ih m (by omega)
    calc (1 / 2 : ℚ) * (3 / 2 : ℚ) ^ (m + 1)
        = ((3 : ℚ) / (2 : ℚ) ^ 1) * ((1 / 2 : ℚ) * (3 / 2 : ℚ) ^ m) := by rw [pow_succ]; ring
      _ ≤ ((3 : ℚ) / (2 : ℚ) ^ 1) * nonlinearTransfer true m (transportedSingularity j (m + 1)) :=
        mul_le_mul_of_nonneg_left hih (by positivity)
      _ ≤ nonlinearTransfer true (m + 1) (transportedSingularity (j + 1) (m + 2)) := hstep

/-- All transported singularities `q_0, q_1, ..., q_k` are pairwise distinct modulo `3^(k+1)`. -/
theorem transported_singularities_pairwise_distinct (k j₁ j₂ : ℕ)
    (hlt : j₁ < j₂) (hbound : j₂ < k + 1) :
    transportedSingularity j₁ (k + 1) ≠ transportedSingularity j₂ (k + 1) := by
  intro heq
  unfold transportedSingularity at heq
  have h1 : (2 : ZMod (3 ^ (k + 1)))⁻¹ * (3 * (2 : ZMod (3 ^ (k + 1)))⁻¹) ^ j₁ =
      (2 : ZMod (3 ^ (k + 1)))⁻¹ * (3 * (2 : ZMod (3 ^ (k + 1)))⁻¹) ^ j₂ :=
    add_left_cancel heq
  -- Multiply both sides by 2^(j₂ + 1)
  have h2inv := two_mul_inv_zmod_three_pow (k + 1)
  have h2pow (m : ℕ) : (2 : ZMod (3 ^ (k + 1))) ^ m * ((2 : ZMod (3 ^ (k + 1)))⁻¹) ^ m = 1 := by
    rw [← mul_pow, h2inv, one_pow]
  have hmul := congrArg (fun z => (2 : ZMod (3 ^ (k + 1))) ^ (j₂ + 1) * z) h1
  have hLHS : (2 : ZMod (3 ^ (k + 1))) ^ (j₂ + 1) *
      ((2 : ZMod (3 ^ (k + 1)))⁻¹ * (3 * (2 : ZMod (3 ^ (k + 1)))⁻¹) ^ j₁) =
      ((2 ^ (j₂ - j₁) * 3 ^ j₁ : ℕ) : ZMod (3 ^ (k + 1))) := by
    have hsplit : (2 : ZMod (3 ^ (k + 1))) ^ (j₂ + 1) =
        (2 : ZMod (3 ^ (k + 1))) ^ (j₂ - j₁) * (2 : ZMod (3 ^ (k + 1))) ^ j₁ * 2 := by
      rw [← pow_add, ← pow_succ, show j₂ - j₁ + j₁ + 1 = j₂ + 1 by omega]
    rw [hsplit, mul_pow]
    calc (2 : ZMod (3 ^ (k + 1))) ^ (j₂ - j₁) * (2 : ZMod (3 ^ (k + 1))) ^ j₁ * 2 *
            ((2 : ZMod (3 ^ (k + 1)))⁻¹ * (3 ^ j₁ * ((2 : ZMod (3 ^ (k + 1)))⁻¹) ^ j₁))
        = (2 : ZMod (3 ^ (k + 1))) ^ (j₂ - j₁) * 3 ^ j₁ *
            (2 * (2 : ZMod (3 ^ (k + 1)))⁻¹) *
            ((2 : ZMod (3 ^ (k + 1))) ^ j₁ * ((2 : ZMod (3 ^ (k + 1)))⁻¹) ^ j₁) := by ring
      _ = (2 : ZMod (3 ^ (k + 1))) ^ (j₂ - j₁) * 3 ^ j₁ := by
            rw [h2inv, h2pow j₁, mul_one, mul_one]
      _ = ((2 ^ (j₂ - j₁) * 3 ^ j₁ : ℕ) : ZMod (3 ^ (k + 1))) := by push_cast; rfl
  have hRHS : (2 : ZMod (3 ^ (k + 1))) ^ (j₂ + 1) *
      ((2 : ZMod (3 ^ (k + 1)))⁻¹ * (3 * (2 : ZMod (3 ^ (k + 1)))⁻¹) ^ j₂) =
      ((3 ^ j₂ : ℕ) : ZMod (3 ^ (k + 1))) := by
    have hsplit : (2 : ZMod (3 ^ (k + 1))) ^ (j₂ + 1) =
        (2 : ZMod (3 ^ (k + 1))) ^ j₂ * 2 := pow_succ _ _
    rw [hsplit, mul_pow]
    calc (2 : ZMod (3 ^ (k + 1))) ^ j₂ * 2 *
            ((2 : ZMod (3 ^ (k + 1)))⁻¹ * (3 ^ j₂ * ((2 : ZMod (3 ^ (k + 1)))⁻¹) ^ j₂))
        = 3 ^ j₂ * (2 * (2 : ZMod (3 ^ (k + 1)))⁻¹) *
            ((2 : ZMod (3 ^ (k + 1))) ^ j₂ * ((2 : ZMod (3 ^ (k + 1)))⁻¹) ^ j₂) := by ring
      _ = 3 ^ j₂ := by rw [h2inv, h2pow j₂, mul_one, mul_one]
      _ = ((3 ^ j₂ : ℕ) : ZMod (3 ^ (k + 1))) := by push_cast; rfl
  rw [hLHS, hRHS] at hmul
  have hmod : 2 ^ (j₂ - j₁) * 3 ^ j₁ ≡ 3 ^ j₂ [MOD 3 ^ (k + 1)] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hmul
  have hdvd_pow : 3 ^ (j₁ + 1) ∣ 3 ^ (k + 1) := Nat.pow_dvd_pow 3 (by omega)
  have hmod' : 2 ^ (j₂ - j₁) * 3 ^ j₁ ≡ 3 ^ j₂ [MOD 3 ^ (j₁ + 1)] := hmod.of_dvd hdvd_pow
  have hdvd_rhs : 3 ^ (j₁ + 1) ∣ 3 ^ j₂ := Nat.pow_dvd_pow 3 (by omega)
  have hdvd_lhs : 3 ^ (j₁ + 1) ∣ 2 ^ (j₂ - j₁) * 3 ^ j₁ :=
    (Nat.ModEq.dvd_iff hmod' (dvd_refl _)).mpr hdvd_rhs
  have hdvd_3 : 3 ∣ 2 ^ (j₂ - j₁) := by
    rw [pow_succ] at hdvd_lhs
    exact (Nat.mul_dvd_mul_iff_right (by positivity : 0 < 3 ^ j₁)).mp (by
      rwa [mul_comm (3 ^ j₁) 3] at hdvd_lhs)
  have hcop : Nat.Coprime 3 (2 ^ (j₂ - j₁)) :=
    (by decide : Nat.Coprime 3 2).pow_right (j₂ - j₁)
  have := hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl 3) hdvd_3
  omega

end Pillar3TernaryTransfer

end Collatz.Wave33.GlobalBarriersAndExactContraction

/-! =========================================================================
    AXIOM AUDIT ON EVERY PUBLIC THEOREM
    ========================================================================= -/

#print axioms Collatz.Wave33.GlobalBarriersAndExactContraction.rich_top
#print axioms Collatz.Wave33.GlobalBarriersAndExactContraction.no_wf_of_rich
#print axioms Collatz.Wave33.GlobalBarriersAndExactContraction.syncPairDFA_exists_universal_word
#print axioms Collatz.Wave33.GlobalBarriersAndExactContraction.syncPairDFA_rich_left
#print axioms Collatz.Wave33.GlobalBarriersAndExactContraction.syncPairDFA_rich_right
#print axioms Collatz.Wave33.GlobalBarriersAndExactContraction.marked_witness_466019_6377291
#print axioms Collatz.Wave33.GlobalBarriersAndExactContraction.simultaneous_expanding_marked_segment
#print axioms Collatz.Wave33.GlobalBarriersAndExactContraction.no_synchronous_automatic_wf_collatz_srs
#print axioms Collatz.Wave33.GlobalBarriersAndExactContraction.weighted_variation_koopman_exact_range
#print axioms Collatz.Wave33.GlobalBarriersAndExactContraction.weighted_variation_koopman_exact
#print axioms Collatz.Wave33.GlobalBarriersAndExactContraction.weightedVar_nonneg
#print axioms Collatz.Wave33.GlobalBarriersAndExactContraction.weighted_variation_contraction_uniform_bound
#print axioms Collatz.Wave33.GlobalBarriersAndExactContraction.hilbert_defect_valuation_parity
#print axioms Collatz.Wave33.GlobalBarriersAndExactContraction.dvd_iff_forall_even_hilbert_defect
#print axioms Collatz.Wave33.GlobalBarriersAndExactContraction.dvd_iff_forall_coprime_jacobi_hilbert_defect
#print axioms Collatz.Wave33.GlobalBarriersAndExactContraction.cycle_reciprocal_power_identity
#print axioms Collatz.Wave33.GlobalBarriersAndExactContraction.cycle_increasing_domination
#print axioms Collatz.Wave33.GlobalBarriersAndExactContraction.cycle187_step
#print axioms Collatz.Wave33.GlobalBarriersAndExactContraction.cycle187_sum_exps
#print axioms Collatz.Wave33.GlobalBarriersAndExactContraction.cycle187_countermodel
#print axioms Collatz.Wave33.GlobalBarriersAndExactContraction.ternary_transfer_sign_reflection
#print axioms Collatz.Wave33.GlobalBarriersAndExactContraction.ternary_transfer_second_moment_lower
#print axioms Collatz.Wave33.GlobalBarriersAndExactContraction.transported_minus_one_singularity_lower
#print axioms Collatz.Wave33.GlobalBarriersAndExactContraction.transported_singularities_pairwise_distinct
