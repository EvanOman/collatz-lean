import Collatz.Wave4.RewritingAndTiles
import Collatz.Wave4.Wave4RedTeam
import Mathlib.Data.Nat.Nth

namespace Collatz.Wave5.Carry

open Collatz.Wave2.Rewriting
open Collatz.Wave3.RedTeam.Rewriting
open Collatz.Wave4.RewritingAndTiles.Matrices

/-- Finitely many *actual labelled firings* on each infinite derivation.
Finite derivations have finitely many firings automatically. -/
def FiniteFiring (k : ℕ) : Prop :=
  ∀ (p : ℕ → Word) (tag : ℕ → ℕ), (∀ i, TaggedStep (tag i) (p i) (p (i+1))) →
    ∃ N, ∀ i ≥ N, tag i ≠ k

private theorem exceptF2_sub {u v} (h : Except 4 u v) : SelectedRewrite tenSwaps u v := by
  obtain ⟨k, hk, step⟩ := h
  cases step with
  | even => exact .even _
  | odd => exact .odd _
  | convert c =>
    apply SelectedRewrite.convert
    induction c with
    | swap i j w =>
      exact .swap i j w ((by decide : ∀ (i : Fin 2) (j : Fin 3),
        2+3*i.val+j.val ≠ 4 → tenSwaps i j = true) i j hk)
    | leading j => exact .leading j
    | outer d _ ih => exact .outer d (ih hk)

private theorem eventually_avoids_impossible {k : ℕ}
    (wf : WellFounded (fun v u => Except k u v)) (p : ℕ → Word) (tag : ℕ → ℕ)
    (hp : ∀ i, TaggedStep (tag i) (p i) (p (i+1)))
    (N : ℕ) (hn : ∀ i ≥ N, tag i ≠ k) : False := by
  apply (wellFounded_iff_isEmpty_descending_chain.mp wf).false
  exact ⟨fun i => p (N+i), fun i => ⟨tag (N+i), hn _ (by omega), hp _⟩⟩

/-- When the complementary subsystem terminates, finite firing of the given
tag on every derivation is equivalent to the frozen ordinary-step conjecture. -/
theorem conjecture_iff_finiteFiring {k : ℕ}
    (wf : WellFounded (fun v u => Except k u v)) : Collatz.Conjecture ↔ FiniteFiring k := by
  constructor
  · intro h p tag hp
    have wf' : WellFounded (fun v u => Rewrite u v) := ⟨mixed_termination_iff_conjecture.mpr h⟩
    exact (wellFounded_iff_isEmpty_descending_chain.mp wf').elim
      ⟨p, fun i => rewrite_iff_tagged.mpr ⟨_, hp i⟩⟩
  · intro h
    apply mixed_termination_iff_conjecture.mp
    apply WellFounded.apply
    apply wellFounded_iff_isEmpty_descending_chain.mpr
    constructor
    rintro ⟨p, hp⟩
    choose tag ht using fun i => rewrite_iff_tagged.mp (hp i)
    obtain ⟨N,hN⟩ := h p tag ht
    exact eventually_avoids_impossible wf p tag ht N hN

theorem conjecture_iff_finite_t2 : Collatz.Conjecture ↔ FiniteFiring 7 :=
  conjecture_iff_finiteFiring t2_deletion_terminates

theorem conjecture_iff_finite_l0 : Collatz.Conjecture ↔ FiniteFiring 8 :=
  conjecture_iff_finiteFiring l0_deletion_terminates

theorem conjecture_iff_finite_f1 : Collatz.Conjecture ↔ FiniteFiring 3 :=
  conjecture_iff_finiteFiring f1_deletion_terminates

theorem conjecture_iff_finite_f2 : Collatz.Conjecture ↔ FiniteFiring 4 :=
  conjecture_iff_finiteFiring (Subrelation.wf (fun h => exceptF2_sub h) ten_terminates)

/-- On every finite block without an L0 step, its exact length is charged to
the decrease of the natural L0-deletion score between its two endpoints. -/
theorem l0_gap_budget (p : ℕ → Word) (tag : ℕ → ℕ) (a len : ℕ)
    (ht : ∀ i, a ≤ i → i < a+len → TaggedStep (tag i) (p i) (p (i+1)))
    (skip : ∀ i, a ≤ i → i < a+len → tag i ≠ 8) :
    len + score l0Matrix (p (a+len)) ≤ score l0Matrix (p a) := by
  induction len with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi hj => ht i hi (by omega)) (fun i hi hj => skip i hi (by omega))
    have drop := l0_deletion_strict ⟨tag (a+n), skip _ (by omega) (by omega),
      ht _ (by omega) (by omega)⟩
    rw [← Nat.add_assoc] at ⊢
    omega

/-- The marked times enumerate *all* L0 steps in order. The inequalities
control the initial unmarked block and every entire unmarked return gap. -/
theorem l0_return_schedule (p : ℕ → Word) (tag : ℕ → ℕ)
    (hp : ∀ i, TaggedStep (tag i) (p i) (p (i+1))) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ (∀ i, tag i = 8 ↔ ∃ j, t j = i) ∧
      t 0 + score l0Matrix (p (t 0)) ≤ score l0Matrix (p 0) ∧
      ∀ j, (t (j+1) - (t j+1)) + score l0Matrix (p (t (j+1))) ≤
        score l0Matrix (p (t j+1)) := by
  let P := fun i => tag i = 8
  have hi : (Set.ofPred P).Infinite := by
    apply Set.infinite_iff_exists_gt.mpr
    intro a
    by_contra! h
    apply eventually_avoids_impossible l0_deletion_terminates p tag hp (a+1)
    intro i hai htag
    have := h i (show i ∈ Set.ofPred P from htag)
    omega
  let t := Nat.nth P
  have mono : StrictMono t := Nat.nth_strictMono hi
  have cover : ∀ i, tag i = 8 ↔ ∃ j, t j = i := fun i =>
    Set.ext_iff.mp (Nat.range_nth_of_infinite hi).symm i
  refine ⟨t, mono, cover, ?_, ?_⟩
  · have skip : ∀ i, 0 ≤ i → i < 0 + t 0 → tag i ≠ 8 := by
      intro i _ hi0 h8
      obtain ⟨j,rfl⟩ := (cover i).mp h8
      have := mono.monotone (Nat.zero_le j)
      omega
    simpa using l0_gap_budget p tag 0 (t 0) (fun i _ _ => hp i) skip
  · intro j
    have hj : t j < t (j+1) := mono (Nat.lt_succ_self j)
    have eq : t j+1+(t (j+1)-(t j+1)) = t (j+1) := by omega
    rw [← eq] at ⊢
    simp only [Nat.add_sub_cancel_left]
    apply l0_gap_budget _ tag _ _ (fun i _ _ => hp i)
    intro i h1 h2 h8
    obtain ⟨k,rfl⟩ := (cover i).mp h8
    have hk := mono.lt_iff_lt.mp (show t j < t k by omega)
    have hkj := mono.lt_iff_lt.mp (show t k < t (j+1) by omega)
    omega

open Collatz.Wave4.RewritingAndTiles.Arithmetic

private theorem word_size_budgets (w : Word) :
    binaryDigits w ≤ w.length ∧ mass w ≤ 2*w.length ∧
    conversionBudget w ≤ w.length*(w.length+2) := by
  induction w with
  | nil => decide
  | cons d w ih =>
    obtain ⟨hb, hm, hc⟩ := ih
    cases d <;> simp only [binaryDigits, mass, conversionBudget, List.length_cons] <;>
      constructor <;> first | omega | (constructor <;> first | omega | nlinarith)

/-- A uniform quadratic bound on the time available between L0 firings,
using the length of the mixed word at the start of the unmarked block. -/
theorem l0_quadratic_gap (p : ℕ → Word) (tag : ℕ → ℕ) (n : ℕ)
    (hp : ∀ i < n, TaggedStep (tag i) (p i) (p (i+1)))
    (h8 : ∀ i < n, tag i ≠ 8) :
    2*(n + conversionBudget (p n)) ≤
      7*(p 0).length^2 + 31*(p 0).length + 28 := by
  have zeroCount (m : ℕ) (h : ∀ i < m, tag i ≠ 8) : occurrences tag (· = 8) m = 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp [occurrences, h m (by omega), ih (fun i hi => h i (by omega))]
  let l := (p 0).length
  obtain ⟨hb, hm, hc⟩ := word_size_budgets (p 0)
  have ho := odd_le_leading_zero p tag n hp
  rw [zeroCount n h8] at ho
  have hg := leading_cost_le_two (p 0)
  have hx : occurrences tag (· == 1) n ≤ l + 4 := by dsimp [l]; omega
  have hm' : 2*mass (p 0) + occurrences tag (· == 1) n + 3 ≤ 5*l+7 := by
    dsimp [l] at *; omega
  have hprod := Nat.mul_le_mul hx hm'
  have budget := (odd_boundary_budget p tag n hp).2
  dsimp only [l] at *
  nlinarith only [hprod, budget, hc]

/-- Exactly the specified number of genuine rewrite steps, each with a tag
different from L0. The length counts individual local rewrites. -/
def UnmarkedSteps : ℕ → Word → Word → Prop
  | 0, u, v => u = v
  | n+1, u, v => ∃ x, Except 8 u x ∧ UnmarkedSteps n x v

private theorem unmarked_trans {m n u v w}
    (hu : UnmarkedSteps m u v) (hv : UnmarkedSteps n v w) : UnmarkedSteps (m+n) u w := by
  induction m generalizing u with
  | zero => simpa [UnmarkedSteps, show u = v from hu] using hv
  | succ m ih =>
    obtain ⟨x,hx,ht⟩ := hu
    rw [Nat.succ_add]
    exact ⟨x,hx,ih ht⟩

open Digit
private theorem contextual_convert (p : Word) {k u v} (h : TaggedConvert k u v) :
    TaggedConvert k (p ++ u) (p ++ v) := by
  induction p with
  | nil => exact h
  | cons d _ ih => exact .outer d ih

private theorem zero_row (p s : Word) (n : ℕ) :
    UnmarkedSteps n (p ++ (ter 0 :: (List.replicate n (bin 0) ++ s)))
      (p ++ (List.replicate n (bin 0) ++ (ter 0 :: s))) := by
  induction n generalizing p with
  | zero => simp [UnmarkedSteps]
  | succ n ih =>
    let w := List.replicate n (bin 0) ++ s
    have sw : TaggedConvert 2 (p ++ ter 0 :: bin 0 :: w) (p ++ bin 0 :: ter 0 :: w) :=
      contextual_convert p (.swap 0 0 w)
    simp only [List.replicate_succ, List.cons_append] at ⊢
    refine ⟨_, ⟨2, by decide, .convert sw⟩, ?_⟩
    simpa [List.replicate_succ, List.append_assoc, w] using ih (p ++ [bin 0])

private theorem zero_grid (p s : Word) (m n : ℕ) :
    UnmarkedSteps (m*n) (p ++ List.replicate m (ter 0) ++ List.replicate n (bin 0) ++ s)
      (p ++ List.replicate n (bin 0) ++ List.replicate m (ter 0) ++ s) := by
  induction m generalizing p with
  | zero => simp [UnmarkedSteps]
  | succ m ih =>
    have grid := ih (p ++ [ter 0])
    have row := zero_row p (List.replicate m (ter 0) ++ s) n
    rw [Nat.succ_mul]
    apply unmarked_trans (v := p ++ ter 0 :: (List.replicate n (bin 0) ++
      List.replicate m (ter 0) ++ s))
    · simpa [List.replicate_succ, List.append_assoc] using grid
    · simpa [List.replicate_succ, List.append_assoc] using row

private theorem lead_gadget (p : Word) :
    UnmarkedSteps 5 (p ++ [ter 0,ter 0,bin 1]) (p ++ [bin 1,bin 1,bin 0,ter 0]) := by
  have localStep (q : Word) {k u v} (hk : k ≠ 8) (h : TaggedConvert k u v) :
      Except 8 (q++u) (q++v) := ⟨k,hk,.convert (contextual_convert q h)⟩
  have h1 := localStep p (k := 5) (by decide) (.outer (ter 0) (.swap 1 0 []))
  have h2 := localStep p (k := 9) (by decide) (.outer (ter 0) (.outer (bin 1) (.leading 1)))
  have h3 := localStep p (k := 5) (by decide) (.swap 1 0 [bin 0,bin 0])
  have h4 := localStep p (k := 3) (by decide) (.outer (bin 1) (.swap 0 1 [bin 0]))
  have h5 := localStep p (k := 2) (by decide) (.outer (bin 1) (.outer (bin 1) (.swap 0 0 [])))
  exact ⟨_,h1,_,h2,_,h3,_,h4,_,h5,rfl⟩

/-- Quadratic return gaps occur between two actual successive L0 firings,
even when the three leading digits of the source are fixed. -/
theorem quadratic_l0_returns (m n : ℕ) :
    ∃ u v x y : Word, u.length = m+n+3 ∧ TaggedStep 8 u v ∧
      UnmarkedSteps (m*n+5) v x ∧ TaggedStep 8 x y := by
  let a := List.replicate m (ter 0)
  let b := List.replicate n (bin 0)
  have first := contextual_convert (a++b++[ter 0, ter 0]) (.leading 0)
  have last := contextual_convert (b++a++[bin 1,bin 1,bin 0]) (.leading 0)
  refine ⟨_,_,_,_,?_,.convert first,?_,.convert last⟩
  · simp [a,b,Nat.add_assoc]
  · have grid := zero_grid [] [ter 0,ter 0,bin 1] m n
    have join := unmarked_trans grid (by simpa [a,b] using lead_gadget (b++a))
    simpa [a,b, List.append_assoc, lead] using join

/-- Allow the marked rule on all representations of multiples of three and
retain every unmarked step, including both arithmetic boundary updates. -/
def Restored (k : ℕ) (u v : Word) : Prop :=
  ∃ j, TaggedStep j u v ∧ (j ≠ k ∨ value u % 3 = 0)

private theorem into_multiple {u v} (h : Rewrite u v) (hv : value v % 3 = 0) :
    value u % 3 = 0 ∧ conversionWeight v < conversionWeight u := by
  cases h with
  | convert c =>
    obtain ⟨he,hw⟩ := conversion_sound c
    exact ⟨he ▸ hv,hw⟩
  | even w => simp only [value,conversionWeight]; constructor <;> omega
  | odd w => simp [value] at hv

/-- A terminating deletion can restore *all* occurrences of its missing tag
at positive values divisible by three. This works for arbitrary schedules. -/
theorem restore_multiples_terminates {k : ℕ}
    (wf : WellFounded (fun v u => Except k u v)) : WellFounded (fun v u => Restored k u v) := by
  have unitAcc : ∀ u, value u % 3 ≠ 0 → Acc (fun v u => Restored k u v) u := by
    intro u
    induction u using wf.induction with
    | h u ih =>
      intro hu
      constructor
      rintro v ⟨j,hs,hj⟩
      apply ih v ⟨j,hj.resolve_right hu,hs⟩
      exact fun hv => hu (into_multiple (rewrite_iff_tagged.mpr ⟨j,hs⟩) hv).1
  constructor
  intro u
  induction u using (measure conversionWeight).wf.induction with
  | h u ih =>
    constructor
    rintro v ⟨j,hs,_⟩
    by_cases hv : value v % 3 = 0
    · exact ih v (into_multiple (rewrite_iff_tagged.mpr ⟨j,hs⟩) hv).2
    · exact unitAcc v hv

theorem restored_l0_terminates : WellFounded (fun v u => Restored 8 u v) :=
  restore_multiples_terminates l0_deletion_terminates

/-- Infinitely many different lengths realize the restored tag itself. -/
theorem restored_l0_instances (n : ℕ) :
    let p := List.replicate n (bin 0)
    TaggedStep 8 (p++[ter 0]) (p++[bin 1]) ∧
      Restored 8 (p++[ter 0]) (p++[bin 1]) := by
  let p := List.replicate n (bin 0)
  have hs : TaggedStep 8 (p++[ter 0]) (p++[bin 1]) :=
    .convert (contextual_convert p (.leading 0))
  refine ⟨hs,8,hs,Or.inr ?_⟩
  clear hs p
  induction n with
  | zero => decide
  | succ n ih =>
    simp [List.replicate_succ, value, Nat.mul_mod, ih]

theorem restored_l0_strict_extension :
    (∀ u v, Except 8 u v → Restored 8 u v) ∧
    ∃ u v, Restored 8 u v ∧ ¬ Except 8 u v := by
  constructor
  · rintro u v ⟨k,hk,hs⟩
    exact ⟨k,hs,Or.inl hk⟩
  · refine ⟨[ter 0],[bin 1],(restored_l0_instances 0).2,?_⟩
    rintro ⟨k,hk,hs⟩
    cases hs with
    | convert c => cases c; exact hk rfl

/-- It suffices to control the marked rule only at unit residues modulo three. -/
theorem conjecture_iff_finite_unit_firing {k : ℕ}
    (wf : WellFounded (fun v u => Except k u v)) :
    Collatz.Conjecture ↔ ∀ (p : ℕ → Word) (tag : ℕ → ℕ),
      (∀ i, TaggedStep (tag i) (p i) (p (i+1))) →
      ∃ N, ∀ i ≥ N, tag i = k → value (p i) % 3 = 0 := by
  constructor
  · intro h p tag hp
    obtain ⟨N,hN⟩ := (conjecture_iff_finiteFiring wf).mp h p tag hp
    exact ⟨N,fun i hi hk => (hN i hi hk).elim⟩
  · intro h
    apply mixed_termination_iff_conjecture.mp
    apply WellFounded.apply
    apply wellFounded_iff_isEmpty_descending_chain.mpr
    constructor
    rintro ⟨p,hp⟩
    choose tag ht using fun i => rewrite_iff_tagged.mp (hp i)
    obtain ⟨N,hN⟩ := h p tag ht
    apply (wellFounded_iff_isEmpty_descending_chain.mp (restore_multiples_terminates wf)).false
    refine ⟨fun i => p (N+i), fun i => ⟨tag _, ht _, ?_⟩⟩
    exact or_iff_not_imp_left.mpr (fun hn => hN _ (by omega) (not_not.mp hn))

/-- From any time in any finite derivation, cut at the first following L0
or at the end. Iterating from one step after each cut gives all return gaps
and retains the initial and terminal incomplete blocks. -/
theorem finite_l0_cut (p : ℕ → Word) (tag : ℕ → ℕ) (a N : ℕ) (ha : a ≤ N)
    (hp : ∀ i < N, TaggedStep (tag i) (p i) (p (i+1))) :
    ∃ b, a ≤ b ∧ b ≤ N ∧ (b = N ∨ tag b = 8) ∧
      (∀ i, a ≤ i → i < b → tag i ≠ 8) ∧
      (b-a) + score l0Matrix (p b) ≤ score l0Matrix (p a) := by
  have endCut : ∃ b, a ≤ b ∧ b ≤ N ∧ (b = N ∨ tag b = 8) :=
    ⟨N,ha,le_rfl,Or.inl rfl⟩
  let b := Nat.find endCut
  obtain ⟨ab,bN,hb⟩ : a ≤ b ∧ b ≤ N ∧ (b = N ∨ tag b = 8) := Nat.find_spec endCut
  have skip : ∀ i, a ≤ i → i < b → tag i ≠ 8 := by
    intro i hi hib ht
    exact Nat.find_min endCut hib ⟨hi,by omega,Or.inr ht⟩
  refine ⟨b,ab,bN,hb,skip,?_⟩
  have eq : a+(b-a) = b := by omega
  simpa only [eq] using l0_gap_budget p tag a (b-a)
    (fun i _ hi => hp i (by omega)) (fun i hi h => skip i hi (by omega))

end Collatz.Wave5.Carry

namespace Collatz.Wave5.CarryObstruction

open Collatz.Wave2.Rewriting Collatz.Wave2.Rewriting.Digit
open Collatz.Wave4.RewritingAndTiles.Matrices
open Collatz.Wave4.RewritingAndTiles.Control
open Collatz.Wave3.RedTeam.Rewriting (Interpretation wordState)
open Collatz.Wave4.RedTeam.Rewriting (colorScore)

local notation "F" => (bin 0)
local notation "T" => (bin 1)

private def chars (s : String) : Word :=
  (s.toList.map (fun c => if c = 'f' then F else T)).reverse

/-- Canonical conversions after the first six positive shortcuts from 27. -/
def trace27 : List Command := [
  .odd (chars "tft"),
  .swapAt 1 2 [] (chars "tf"),
  .swapAt 0 2 (chars "t") (chars "t"),
  .swapAt 1 1 (chars "ft") [],
  .leadAt 2 (chars "fft"),
  .odd (chars "ftff"),
  .swapAt 0 2 [] (chars "ftf"),
  .swapAt 0 1 (chars "f") (chars "ft"),
  .swapAt 1 0 (chars "tf") (chars "f"),
  .swapAt 0 1 (chars "ttf") [],
  .leadAt 0 (chars "tttf"),
  .even (chars "tttt"),
  .odd (chars "ttt"),
  .swapAt 1 2 [] (chars "tt"),
  .swapAt 1 2 (chars "t") (chars "t"),
  .swapAt 1 2 (chars "tt") [],
  .leadAt 2 (chars "ttt"),
  .odd (chars "fttt"),
  .swapAt 1 2 [] (chars "ftt"),
  .swapAt 1 2 (chars "t") (chars "ft"),
  .swapAt 1 2 (chars "tt") (chars "f"),
  .swapAt 0 2 (chars "ttt") [],
  .leadAt 1 (chars "fttt"),
  .odd (chars "ffftt"),
  .swapAt 1 2 [] (chars "ffft"),
  .swapAt 1 2 (chars "t") (chars "fff"),
  .swapAt 0 2 (chars "tt") (chars "ff"),
  .swapAt 0 1 (chars "ftt") (chars "f"),
  .swapAt 0 0 (chars "tftt") [],
  .leadAt 0 (chars "ftftt")]

private def links (u v : Word) : List Command → Bool
  | [] => u == v
  | c :: cs => (u == source c) && links (target 2 c) v cs

private theorem link_weak {α : Type*} [Preorder α] (R : Word → α)
    (weak : ∀ {u v}, Rewrite u v → R v ≤ R u) (cs : List Command) {u v : Word}
    (h : links u v cs = true) : R v ≤ R u := by
  induction cs generalizing u with
  | nil => have e : u = v := by simpa [links] using h
           rw [e]
  | cons c cs ih =>
    obtain ⟨rfl,hc⟩ : u = source c ∧ links (target 2 c) v cs = true := by simpa [links] using h
    exact (ih hc).trans (weak (positive_command c))

private theorem link_ties {α : Type*} [PartialOrder α] (R : Word → α)
    (weak : ∀ {u v}, Rewrite u v → R v ≤ R u) (cs : List Command) {u v : Word}
    (h : links u v cs = true) (back : R u ≤ R v) :
    ∀ c ∈ cs, R (target 2 c) = R (source c) := by
  induction cs generalizing u with
  | nil => simp
  | cons d cs ih =>
    obtain ⟨rfl,hc⟩ : u = source d ∧ links (target 2 d) v cs = true := by simpa [links] using h
    have edge := weak (positive_command d)
    have tail := link_weak R weak cs hc
    intro c hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact le_antisymm edge (back.trans tail)
    · exact ih hc (edge.trans back) c hm

private theorem tagged_command (c : Command) : TaggedStep (ruleIndex c) (source c) (target 2 c) := by
  have ctx (p : Word) {k u v} (h : TaggedConvert k u v) : TaggedConvert k (p++u) (p++v) := by
    induction p with
    | nil => exact h
    | cons d _ ih => exact .outer d ih
  cases c with
  | even => exact .even _
  | odd => exact .odd _
  | leadAt j p => exact .convert (ctx p (.leading j))
  | swapAt i j p w => exact .convert (ctx p (.swap i j w))

/-- Net increase on the seven actual signed odd edges pays all occurrences of
any chosen non-odd strict label. In tag order 3,4,7,8 the charges are 7,3,3,3. -/
theorem signed_margin_by_tag (R : Word → ℤ) (k : Fin 11) (nonodd : k.val ≠ 1)
    (weak : ∀ {u v}, Rewrite u v → R v ≤ R u)
    (strict : ∀ {u v}, TaggedStep k.val u v → R v < R u) :
    ((loop17.map ruleIndex).count k.val : ℤ) ≤
      (loop17.map (fun c => if ruleIndex c = 1 then R (target 1 c)-R (source c) else 0)).sum := by
  let gain (c : Command) := if ruleIndex c = 1 then R (target 1 c)-R (source c) else 0
  have sum (cs : List Command) :
      ((cs.map ruleIndex).count k.val : ℤ) + (cs.map (R ∘ target 1)).sum ≤
      (cs.map (R ∘ source)).sum + (cs.map gain).sum := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      by_cases odd : ruleIndex c = 1
      · have ne : ruleIndex c ≠ k.val := by omega
        have hg : gain c = R (target 1 c)-R (source c) := ite_eq_left odd
        rw [List.count_cons_of_ne ne, hg]
        omega
      · have same : target 1 c = target 2 c := by cases c <;> simp_all [target,ruleIndex]
        have hg : gain c = 0 := ite_eq_right odd
        rw [same, hg]
        by_cases eq : ruleIndex c = k.val
        · have lt := strict (eq ▸ tagged_command c)
          rw [eq, List.count_cons_self, Nat.cast_add, Nat.cast_one]
          omega
        · have le := weak (positive_command c)
          rw [List.count_cons_of_ne eq]
          omega
  have eqsum : (loop17.map (R ∘ target 1)).sum = (loop17.map (R ∘ source)).sum := by
    rw [← List.map_map, ← List.map_map, signed_loops.2.2.2.1]
    exact ((List.rotate_perm _ _).map R).sum_eq
  have h := sum loop17
  rw [eqsum] at h
  change _ ≤ (loop17.map gain).sum
  omega

/-- A single positive trajectory contains a tied occurrence of every label
whenever its endpoint 107 scores at least its starting point 27. -/
theorem positive_27_all_tags_tie {α : Type*} [PartialOrder α] (R : Word → α)
    (weak : ∀ {u v}, Rewrite u v → R v ≤ R u)
    (back : R [T,T,F,T] ≤ R [T,T,F,T,F,T]) (k : Fin 11) :
    ∃ c ∈ trace27, ruleIndex c = k.val ∧
      TaggedStep k.val (source c) (target 2 c) ∧ R (target 2 c) = R (source c) := by
  have hl : links [T,T,F,T] [T,T,F,T,F,T] trace27 = true := by decide
  have allTags : ∀ i : Fin 11, i.val ∈ trace27.map ruleIndex := by decide
  obtain ⟨c,hc,he⟩ := List.mem_map.mp (allTags k)
  exact ⟨c,hc,he,he ▸ tagged_command c,link_ties R weak trace27 hl back c hc⟩

/-- The state transition may depend on the entering state. The score update
can be nonlinear and state-dependent. Numerals are read most significant first. -/
structure DigitAction (Q A : Type*) [Preorder A] where
  next : Q → Digit → Q
  update : Q → Digit → A → A
  mono : ∀ q d, Monotone (update q d)
  grow : ∀ q d a, a ≤ update q d a

def runAction {Q A : Type*} [Preorder A] (I : DigitAction Q A) (q : Q) (a : A) :
    Word → A × Q
  | [] => (a,q)
  | d :: w =>
    let s := runAction I q a w
    (I.update s.2 d s.1, I.next s.2 d)

/-- Any strict tag requires different states after the printed binary
prefixes t and tft, even for unbounded nonlinear monotone, extensive updates. -/
theorem state_merge_all_tags_tie {Q A : Type*} [PartialOrder A]
    (I : DigitAction Q A) (q : Q) (a : A)
    (merge : I.next (I.next (I.next q T) F) T = I.next q T)
    (weak : ∀ {u v}, Rewrite u v → (runAction I q a v).1 ≤ (runAction I q a u).1) (k : Fin 11) :
    ∃ u v, TaggedStep k.val u v ∧ (runAction I q a v).1 = (runAction I q a u).1 := by
  have gain := (I.grow (I.next q T) F (I.update q T a)).trans
    (I.grow (I.next (I.next q T) F) T _)
  have back : (runAction I q a [T,T,F,T]).1 ≤ (runAction I q a [T,T,F,T,F,T]).1 := by
    simp only [runAction,merge]
    exact I.mono _ _ (I.mono _ _ (I.mono _ _ gain))
  obtain ⟨c,_,_,hs,he⟩ := positive_27_all_tags_tie _ weak back k
  exact ⟨_,_,hs,he⟩

/-- In every dimension, the Wave 3D reset-color family ties a positive
occurrence of each of the eleven rules when weak on the entire typed system. -/
theorem reset_color_all_tags_tie {n : ℕ} (I : Interpretation n)
    (weak : ∀ {u v}, Rewrite u v → colorScore I v ≤ colorScore I u) (k : Fin 11) :
    ∃ u v, TaggedStep k.val u v ∧ colorScore I v = colorScore I u := by
  let action : DigitAction (Fin n) ℕ := {
    next := fun _ d => I.color d
    update := fun q d x => I.mult d * x + I.cost q d
    mono := fun _ _ _ _ h => Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
    grow := fun q d x => (Nat.le_mul_of_pos_left x (I.positive d)).trans (Nat.le_add_right _ _) }
  have eq (w : Word) : runAction action I.start 0 w = wordState I w := by
    induction w with
    | nil => rfl
    | cons d w ih => simp only [runAction,ih]; rfl
  have hw {u v} (h : Rewrite u v) : (runAction action I.start 0 v).1 ≤
      (runAction action I.start 0 u).1 := by simpa only [eq] using weak h
  simpa only [eq] using state_merge_all_tags_tie action I.start 0 rfl hw k

end Collatz.Wave5.CarryObstruction

namespace Collatz.Wave5.CarryObstruction

open Collatz.Wave2.Rewriting Collatz.Wave2.Rewriting.Digit
open Collatz.Wave4.RewritingAndTiles.Matrices
open Collatz.Wave4.RewritingAndTiles.Control

local notation "F" => (bin 0)
local notation "T" => (bin 1)

private def binaryLead (j : Fin 3) : List (Fin 2) :=
  if j = 0 then [1] else if j = 1 then [0,0] else [1,0]

private def sweepCommands (p : List (Fin 2)) (j : Fin 3) :
    List (Fin 2) → List Command × List (Fin 2)
  | [] => ([.leadAt j (p.map bin)], p ++ binaryLead j)
  | i::bs =>
    let tail := sweepCommands (p++[lowBit i j]) (carry i j) bs
    (.swapAt i j (p.map bin) (bs.map bin) :: tail.1, tail.2)

private def shortcutCommands : List (Fin 2) → List Command × List (Fin 2)
  | [] => ([],[])
  | i::bs =>
    if i = 0 then ([.even (bs.map bin)],bs)
    else let tail := sweepCommands [] 2 bs
         (.odd (bs.map bin) :: tail.1,tail.2)

private def traceFrom : ℕ → List (Fin 2) → List Command
  | 0, _ => []
  | k+1, bs =>
    let (cs,ws) := shortcutCommands bs
    cs ++ traceFrom k ws

/-- The 52 positive shortcuts from 515 to 2051 give 308 actual local transitions. -/
def trace515 := traceFrom 52 ([1,1] ++ List.replicate 7 0)

private def fState {Q : Type*} (f : Q → Q) (q : Q) : ℕ → Q
  | 0 => q
  | n+1 => f (fState f q n)

private theorem f_run_state {Q A : Type*} [PartialOrder A] (I : DigitAction Q A)
    (q : Q) (a : A) (n : ℕ) :
    (runAction I q a (List.replicate n F)).2 = fState (fun s => I.next s F) q n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,runAction,ih,fState]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem trace515_facts :
    links (T :: T :: List.replicate 7 F) (T :: T :: List.replicate 9 F) trace515 = true ∧
    histogram trace515 = [18,34,26,36,50,22,25,63,14,11,9] ∧
    ∀ k : Fin 11, k.val ∈ trace515.map ruleIndex := by decide

/-- Seven leading binary zeros and nine leading binary zeros must reach
different states under every full weak rank strict on any label. This rules
out arbitrary score updates driven just by suffixes of at most seven digits. -/
theorem seven_zero_merge_all_tags_tie {Q A : Type*} [PartialOrder A]
    (I : DigitAction Q A) (q : Q) (a : A)
    (merge : (runAction I q a (List.replicate 9 F)).2 =
      (runAction I q a (List.replicate 7 F)).2)
    (weak : ∀ {u v}, Rewrite u v → (runAction I q a v).1 ≤ (runAction I q a u).1) (k : Fin 11) :
    ∃ u v, TaggedStep k.val u v ∧ (runAction I q a v).1 = (runAction I q a u).1 := by
  let s := runAction I q a (List.replicate 7 F)
  have gain : (runAction I q a (List.replicate 7 F)).1 ≤ (runAction I q a (List.replicate 9 F)).1 :=
    (I.grow s.2 F s.1).trans (I.grow (I.next s.2 F) F _)
  let rank := fun w => (runAction I q a w).1
  have back : rank (T :: T :: List.replicate 7 F) ≤ rank (T :: T :: List.replicate 9 F) := by
    simp only [rank,runAction,merge]
    exact I.mono _ _ (I.mono _ _ gain)
  obtain ⟨c,hc,eq⟩ := List.mem_map.mp (trace515_facts.2.2 k)
  exact ⟨_,_,eq ▸ tagged_command c,link_ties rank weak trace515 trace515_facts.1 back c hc⟩

/-- Every deterministic two-state machine, including entering-state-dependent
binary and ternary transitions and unbounded nonlinear score updates. -/
theorem two_state_all_tags_tie {A : Type*} [PartialOrder A]
    (I : DigitAction (Fin 2) A) (q : Fin 2) (a : A)
    (weak : ∀ {u v}, Rewrite u v → (runAction I q a v).1 ≤ (runAction I q a u).1) (k : Fin 11) :
    ∃ u v, TaggedStep k.val u v ∧ (runAction I q a v).1 = (runAction I q a u).1 := by
  have periodic : ∀ (f : Fin 2 → Fin 2) (s : Fin 2), fState f s 9 = fState f s 7 := by decide
  apply seven_zero_merge_all_tags_tie I q a _ weak k
  simpa only [f_run_state] using periodic (fun s => I.next s F) q

end Collatz.Wave5.CarryObstruction

namespace Collatz.Wave5.CarryPropagation

open Collatz.Wave2.Rewriting Collatz.Wave2.Rewriting.Digit

/-- Numeric payload of a finite track of low-first bits, without a leading one. -/
def payload : List (Fin 2) → ℕ
  | [] => 0
  | b::bs => b.val + 2*payload bs

def finalCarry (j : Fin 3) : List (Fin 2) → Fin 3
  | [] => j
  | i::bs => finalCarry (carry i j) bs

def emitted (j : Fin 3) : List (Fin 2) → List (Fin 2)
  | [] => []
  | i::bs => lowBit i j :: emitted (carry i j) bs

private theorem ctx (p : Word) {u v} (h : Convert u v) : Convert (p++u) (p++v) := by
  induction p with
  | nil => exact h
  | cons d _ ih => exact .outer d ih

/-- The ripple is an actual path of the shared conversion rules with both
word contexts arbitrary, including when a pending carry reaches another ternary digit. -/
theorem carry_sweep_path (j : Fin 3) (bs : List (Fin 2)) (p w : Word) :
    Relation.ReflTransGen Convert
      (p ++ ter j :: (bs.map bin ++ w))
      (p ++ (emitted j bs).map bin ++ ter (finalCarry j bs) :: w) := by
  induction bs generalizing p j with
  | nil => simpa [emitted,finalCarry] using (Relation.ReflTransGen.refl (r := Convert) (a := p ++ ter j :: w))
  | cons i bs ih =>
    have first := ctx p (Convert.swap i j (bs.map bin ++ w))
    have rest := ih (carry i j) (p++[bin (lowBit i j)])
    apply (Relation.ReflTransGen.single first).trans
    simpa only [emitted,finalCarry,List.map_cons,List.append_assoc,List.cons_append,List.nil_append]
      using rest

private theorem emitted_length (j : Fin 3) (bs : List (Fin 2)) : (emitted j bs).length = bs.length := by
  induction bs generalizing j with
  | nil => rfl
  | cons i bs ih => simp [emitted,ih]

private theorem payload_lt (bs : List (Fin 2)) : payload bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons i bs ih => simp only [payload,List.length_cons,pow_succ]; have := i.isLt; omega

/-- Euclidean quotient and remainder computed by the actual swap table. -/
theorem carry_quotient_remainder (j : Fin 3) (bs : List (Fin 2)) :
    (finalCarry j bs).val = (3*payload bs+j.val) / 2^bs.length ∧
    payload (emitted j bs) = (3*payload bs+j.val) % 2^bs.length := by
  have balance (d : Fin 3) (w : List (Fin 2)) :
      3*payload w+d.val = payload (emitted d w)+2^w.length*(finalCarry d w).val := by
    induction w generalizing d with
    | nil => simp [payload,emitted,finalCarry]
    | cons i w ih =>
      have prev := ih (carry i d)
      have localEq : (lowBit i d).val + 2*(carry i d).val = 3*i.val+d.val := Nat.mod_add_div _ _
      simp only [emitted,finalCarry,payload,List.length_cons,pow_succ]
      nlinarith only [prev,localEq]
  have eq := balance j bs
  have bound := payload_lt (emitted j bs)
  rw [emitted_length] at bound
  rw [eq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt bound,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound]
  simp

/-- After k crossed bits, the positive and signed odd updates still disagree
in their outgoing carry exactly through the 2-adic valuation of 3u+2. -/
theorem signed_carry_depth (bs : List (Fin 2)) :
    finalCarry 2 bs ≠ finalCarry 1 bs ↔
      bs.length ≤ (3*payload bs+2).factorization 2 := by
  rw [← Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3*payload bs+2 ≠ 0)]
  have ep := (carry_quotient_remainder 2 bs).1
  have en := (carry_quotient_remainder 1 bs).1
  change (finalCarry 2 bs).val = (3*payload bs+1+1)/2^bs.length at ep
  change (finalCarry 1 bs).val = (3*payload bs+1)/2^bs.length at en
  rw [Nat.succ_div] at ep
  by_cases h : 2^bs.length ∣ 3*payload bs+2
  · change 2^bs.length ∣ 3*payload bs+1+1 at h
    simp only [h,ite_true] at ep
    exact ⟨fun _ => h, fun _ he => by rw [he] at ep; omega⟩
  · change ¬ 2^bs.length ∣ 3*payload bs+1+1 at h
    simp only [h,ite_false,Nat.add_zero] at ep
    exact ⟨fun he => (he (Fin.ext (ep.trans en.symm))).elim, fun hd => (h hd).elim⟩

/-- Threshold for a ripple at the leading boundary to fire L0.
The sign is represented by its incoming ternary digit (2 or 1). -/
theorem ripple_hits_l0 (j : Fin 3) (bs : List (Fin 2)) :
    finalCarry j bs = 0 ↔ 3*payload bs+j.val < 2^bs.length := by
  have h := (carry_quotient_remainder j bs).1
  constructor
  · intro e
    rw [e] at h
    exact (Nat.div_eq_zero_iff.mp h.symm).resolve_left (by positivity)
  · intro e
    exact Fin.ext (h.trans (Nat.div_eq_of_lt e))

private theorem payload_append (xs ys : List (Fin 2)) :
    payload (xs++ys) = payload xs + 2^xs.length * payload ys := by
  induction xs with
  | nil => simp [payload]
  | cons b xs ih => simp only [List.cons_append,payload,List.length_cons,pow_succ,ih]; ring

/-- One valuation of the entire binary block gives the length of the
initial run of unequal outgoing carries, truncated at the end of the block. -/
theorem prefix_carry_cutoff (xs ys : List (Fin 2)) :
    finalCarry 2 xs ≠ finalCarry 1 xs ↔
      xs.length ≤ (3*payload (xs++ys)+2).factorization 2 := by
  rw [signed_carry_depth,
    ← Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3*payload xs+2 ≠ 0),
    ← Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3*payload (xs++ys)+2 ≠ 0)]
  have e : 3*payload (xs++ys)+2 = (3*payload xs+2)+2^xs.length*(3*payload ys) := by
    rw [payload_append]; ring
  rw [e, Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)]

/-- The next emitted bit differs precisely while its two entering carries
are still distinct. The coalescing column itself can emit different bits. -/
theorem emitted_bit_cutoff (xs ys : List (Fin 2)) (b : Fin 2) :
    lowBit b (finalCarry 2 xs) ≠ lowBit b (finalCarry 1 xs) ↔
      xs.length ≤ (3*payload (xs++b::ys)+2).factorization 2 := by
  rw [← prefix_carry_cutoff xs (b::ys)]
  have hi := (carry_quotient_remainder 2 xs).1
  have lo := (carry_quotient_remainder 1 xs).1
  change (finalCarry 2 xs).val = (3*payload xs+1+1)/2^xs.length at hi
  change (finalCarry 1 xs).val = (3*payload xs+1)/2^xs.length at lo
  rw [Nat.succ_div, ← lo] at hi
  have adjacent : (finalCarry 2 xs).val = (finalCarry 1 xs).val ∨
      (finalCarry 2 xs).val = (finalCarry 1 xs).val+1 := by split at hi <;> omega
  exact (by decide : ∀ (d : Fin 2) (u v : Fin 3), u.val = v.val ∨ u.val = v.val+1 →
    (lowBit d u ≠ lowBit d v ↔ u ≠ v)) b _ _ adjacent

/-- A sweep reaching the physical leading boundary exposes the exact subsequent tag,
with arbitrary lower context p. -/
theorem sweep_to_leading_tag (j : Fin 3) (bs : List (Fin 2)) (p : Word) :
    let q := p ++ (emitted j bs).map bin
    Relation.ReflTransGen Convert (p ++ ter j :: bs.map bin) (q ++ [ter (finalCarry j bs)]) ∧
      Wave4.RewritingAndTiles.Matrices.TaggedStep (8+(3*payload bs+j.val)/2^bs.length)
        (q ++ [ter (finalCarry j bs)]) (q ++ lead (finalCarry j bs)) := by
  constructor
  · simpa using carry_sweep_path j bs p []
  · rw [← (carry_quotient_remainder j bs).1]
    apply Wave4.RewritingAndTiles.Matrices.TaggedStep.convert
    generalize p ++ (emitted j bs).map bin = q
    induction q with
    | nil => exact .leading _
    | cons d q ih => exact .outer d ih

end Collatz.Wave5.CarryPropagation

namespace Collatz.Wave5.TileHeight

abbrev base : ℕ := 2^27
abbrev gain : ℕ := 3^18

/-- Exact finite dynamics after synchronizing the dyadic, ternary and real tests. -/
structure Segment (x c : ℕ → ℕ) (J : ℕ) : Prop where
  step : ∀ i < J, base * x (i+1) = gain * x i + c i
  envelope : ∀ i ≤ J, base^i * x i ≤ gain^i * (x 0+59)
  positive : 0 < x 0

private theorem window_envelope {x : ℕ → ℕ} {J : ℕ} {α lo hi : ℝ}
    (hl : 0 ≤ lo) (hu : hi ≤ 59)
    (w : ∀ i ≤ J, α ∈ Wave4.RewritingAndTiles.Tiles.window lo hi i (x i)) :
    ∀ i ≤ J, base^i*x i ≤ gain^i*(x 0+59) := by
  intro i hiJ
  have first := (w 0 (Nat.zero_le _)).2
  have last := (w i hiJ).1
  simp only [pow_zero, mul_one] at first
  let r := Wave4.RewritingAndTiles.Tiles.rate
  have hr : 0 < r := by norm_num [r, Wave4.RewritingAndTiles.Tiles.rate]
  have hα : α ≤ x 0+59 := by linarith
  have bound : (x i : ℝ) ≤ ((x 0 : ℝ)+59)*r^i :=
    (show (x i : ℝ) ≤ α*r^i by dsimp [r]; linarith).trans
      (mul_le_mul_of_nonneg_right hα (pow_nonneg hr.le _))
  have er : r = (gain : ℝ)/(base : ℝ) := by norm_num [r, Wave4.RewritingAndTiles.Tiles.rate, gain, base]
  rw [er, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)] at bound
  rw [mul_comm (x i : ℝ), mul_comm ((x 0 : ℝ)+59)] at bound
  exact_mod_cast bound

/-- The original finite tests imply the affine dynamics on every checked tile. -/
theorem segment_of_windows {x c : ℕ → ℕ} {J : ℕ} {α : ℝ} (pos : 0 < x 0)
    (offsets : ∀ i < J, 4147566280 ≤ c i ∧ c i ≤ 14836183480)
    (binary : ∀ i < J, base ∣ gain*x i+c i)
    (ternary : ∀ i < J, Nat.ModEq 243 (base*x (i+1)) (c i))
    (real : ∀ i ≤ J, α ∈ Wave4.RewritingAndTiles.Tiles.window 16 59 i (x i)) :
    Segment x c J := by
  refine ⟨?_, window_envelope (by norm_num) le_rfl real, pos⟩
  intro i hi
  have ha := real i (by omega)
  have hb := real (i+1) (by omega)
  simp only [Wave4.RewritingAndTiles.Tiles.window, Set.mem_ofPred_eq, pow_succ] at ha hb
  apply Wave3.AperiodicEscape.tile_synchronization_mod_243 (binary i hi)
    (offsets i hi).1 (offsets i hi).2 ha _ (ternary i hi)
  simpa only [Wave4.RewritingAndTiles.Tiles.rate, mul_assoc, mul_left_comm, mul_comm] using hb

def blockOffset (c : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => gain * blockOffset c a k + base^k * c (a+k)

theorem block_identity {x c J} (s : Segment x c J) (a k : ℕ) (endAt : a+k ≤ J) :
    base^k * x (a+k) = gain^k * x a + blockOffset c a k := by
  induction k with
  | zero => simp [blockOffset]
  | succ k ih =>
    have step := s.step (a+k) (by omega)
    have prev := ih (by omega)
    simp only [blockOffset, pow_succ, Nat.add_succ]
    calc
      base^k * base * x (a+k+1) = base^k * (base * x (a+k+1)) := by ring
      _ = base^k * (gain * x (a+k) + c (a+k)) := by rw [step]
      _ = gain * (base^k * x (a+k)) + base^k * c (a+k) := by ring
      _ = _ := by rw [prev]; ring

private theorem blockOffset_congr {c : ℕ → ℕ} {a b k : ℕ}
    (same : ∀ i < k, c (a+i) = c (b+i)) : blockOffset c a k = blockOffset c b k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [blockOffset]
    rw [ih (fun i hi => same i (by omega)), same n (by omega)]

/-- Equal offset blocks pin their sources to the same dyadic cylinder. -/
theorem equal_block_modulus {x c J} (s : Segment x c J) {a b k : ℕ}
    (ha : a+k ≤ J) (hb : b+k ≤ J) (same : ∀ i < k, c (a+i) = c (b+i)) :
    Nat.ModEq (base^k) (x a) (x b) := by
  have eqOff := blockOffset_congr same
  have zeroAt (p : ℕ) (h : p+k ≤ J) :
      Nat.ModEq (base^k) (gain^k * x p + blockOffset c p k) 0 := by
    rw [← block_identity s p k h]
    exact (dvd_mul_right _ _).modEq_zero_nat
  have h := (zeroAt a ha).trans (zeroAt b hb).symm
  rw [eqOff] at h
  have cop : Nat.Coprime (base^k) (gain^k) :=
    ((by decide : Nat.Coprime base gain).pow_left _).pow_right _
  exact Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_right_cancel' _ h)

private theorem ordered {x c J} (s : Segment x c J) {a b : ℕ} (h : a < b) (hb : b ≤ J) :
    x a < x b := by
  have inc (i : ℕ) (hi : i < J) (hx : 0 < x i) : x i < x (i+1) := by
    have := s.step i hi
    change 134217728 * _ = 387420489 * _ + _ at this
    omega
  have pos (i : ℕ) (hi : i ≤ J) : 0 < x i := by
    induction i with
    | zero => exact s.positive
    | succ i ih => exact (ih (by omega)).trans (inc i (by omega) (ih (by omega)))
  induction b with
  | zero => omega
  | succ b ih =>
    have last := inc b (by omega) (pos b (by omega))
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with lt | rfl
    · exact (ih lt (by omega)).trans last
    · exact last

/-- A repeated block has one positive integer quotient at all cuts. Its
dyadic spacing at entry becomes ternary spacing at exit. -/
theorem mixed_block_spacing {x c J} (s : Segment x c J) {a b k : ℕ}
    (ab : a < b) (stop : b+k ≤ J) (same : ∀ i < k, c (a+i) = c (b+i)) :
    ∃ q : ℕ, 0 < q ∧ ∀ t ≤ k, x (b+t) = x (a+t) + gain^t*base^(k-t)*q := by
  have lt := ordered s ab (by omega)
  obtain ⟨q,hq⟩ := (equal_block_modulus s (by omega) stop same).dvd'
  have start : x b = x a + base^k*q := by omega
  refine ⟨q, ?_, ?_⟩
  · by_contra! z
    have : q = 0 := by omega
    rw [this, mul_zero, add_zero] at start
    omega
  · intro t ht
    have ea := block_identity s a t (by omega)
    have eb := block_identity s b t (by omega)
    have ec := blockOffset_congr (a := a) (b := b) (k := t) (fun i hi => same i (by omega))
    rw [start, ← ec] at eb
    have pw : base^k = base^t*base^(k-t) := by rw [← pow_add, show t+(k-t) = k by omega]
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < base^t)
    rw [eb, Nat.mul_add (base^t), ea, pw]
    ring

theorem endpoint_cap {x c J} (s : Segment x c J)
    (cap : ∀ i < J, c i ≤ (gain-base)*59) {b : ℕ} (hb : b ≤ J) :
    base^b * (x b+59) ≤ gain^b * (x 0+59) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hb' : b < J := by omega
    have hstep := s.step b hb'
    have top := cap b hb'
    have h : base * (x (b+1)+59) ≤ gain * (x b+59) := by
      rw [Nat.mul_add, hstep, Nat.mul_add]
      change _ + 134217728*59 ≤ _ + 387420489*59
      change _ ≤ 253202761*59 at top
      omega
    calc
      base^(b+1) * (x (b+1)+59) = base^b * (base * (x (b+1)+59)) := by rw [pow_succ, mul_assoc]
      _ ≤ base^b * (gain * (x b+59)) := Nat.mul_le_mul_left _ h
      _ = gain * (base^b * (x b+59)) := by ring
      _ ≤ gain * (gain^b * (x 0+59)) := Nat.mul_le_mul_left _ (ih (by omega))
      _ = _ := by ring

/-- A repeated block forces a height cost already at the initial source. -/
theorem repeated_block_height {x c J} (s : Segment x c J) {a b k : ℕ} (hab : a < b)
    (hb : b+k ≤ J) (same : ∀ i < k, c (a+i) = c (b+i)) :
    base^b * base^k < gain^b * (x 0+59) := by
  have gap := ordered s hab (by omega)
  have dv := (equal_block_modulus s (by omega) hb same).dvd'
  have lb := Nat.le_of_dvd (Nat.sub_pos_of_lt gap) dv
  have xa : 0 < x a := by
    rcases Nat.eq_zero_or_pos a with rfl | pos
    · exact s.positive
    · exact s.positive.trans (ordered s pos (by omega))
  exact (Nat.mul_lt_mul_of_pos_left (show base^k < x b by omega)
    (by positivity : 0 < base^b)).trans_le (s.envelope b (by omega))

def factorCount (c : ℕ → ℕ) (k p : ℕ) : ℕ :=
  ((Finset.range (p+1)).image (fun a => List.ofFn (fun i : Fin k => c (a+i)))).card

/-- Among the first p+1 length-k factors, at most p distinct factors force
the displayed lower bound on the initial height. -/
theorem complexity_height_exact {x c J} (s : Segment x c J) {k p : ℕ} (endAt : p+k ≤ J)
    (few : factorCount c k p ≤ p) : base^p*base^k < gain^p*(x 0+59) := by
  let f (a : ℕ) := List.ofFn (fun i : Fin k => c (a+i))
  have card : ((Finset.range (p+1)).image f).card < (Finset.range (p+1)).card := by
    simpa [Finset.card_range, factorCount, f] using Nat.lt_succ_of_le few
  obtain ⟨a,ha,b,hb,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_image_lt card
  have applyPair (u v : ℕ) (uv : u < v) (vp : v ≤ p) (same : f u = f v) :
      base^p*base^k < gain^p*(x 0+59) := by
    have off : ∀ i < k, c (u+i) = c (v+i) := by
      intro i hi
      exact congrFun (List.ofFn_injective same) ⟨i,hi⟩
    have height := repeated_block_height s uv (by omega) off
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le vp
    have scaled := Nat.mul_lt_mul_of_pos_right height (by positivity : 0 < base^d)
    have endBound := Nat.mul_le_mul_left (gain^v*(x 0+59))
      (Nat.pow_le_pow_left (by decide : base ≤ gain) d)
    rw [pow_add, pow_add]
    calc
      base^v*base^d*base^k = base^v*base^k*base^d := by ring
      _ < gain^v*(x 0+59)*base^d := scaled
      _ ≤ gain^v*(x 0+59)*gain^d := endBound
      _ = _ := by ring
  simp only [Finset.mem_range] at ha hb
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact applyPair a b lt (by omega) eq
  · exact applyPair b a gt (by omega) eq.symm

theorem complexity_height {x c J} (s : Segment x c J) {k p : ℕ} (endAt : p+k ≤ J)
    (few : factorCount c k p ≤ p) : base^k < 3^p * (x 0+59) := by
  have height := complexity_height_exact s endAt few
  have gainLe := Nat.pow_le_pow_left (by decide : gain ≤ base*3) p
  rw [mul_pow] at gainLe
  have hh := height.trans_le (Nat.mul_le_mul_right (x 0+59) gainLe)
  rw [mul_assoc] at hh
  exact Nat.lt_of_mul_lt_mul_left hh

/-- In particular every length-(2k+1) segment with at most k+1 distinct
k-factors in these positions has an exponentially large positive start. -/
theorem low_complexity_exponential_height {x c J} (s : Segment x c J) {k : ℕ}
    (endAt : 2*k+1 ≤ J) (few : factorCount c k (k+1) ≤ k+1) :
    (2^25)^k < 3*(x 0+59) := by
  have h := complexity_height s (by omega : k+1+k ≤ J) few
  have small := Nat.pow_le_pow_left (by decide : 3*(2^25) ≤ base) k
  rw [mul_pow] at small
  rw [pow_succ, mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_left (small.trans_lt h)

end Collatz.Wave5.TileHeight

namespace Collatz.Wave5.TileHeight

open Wave1.AdelicSpectral
open Wave4.RewritingAndTiles.Tiles (rate window window_geometry prefix_window_iff)

/-- Union of the two run-parity classes in Wave 2D. The fifth-power test
includes the first two zero bits of the following marker, even on the last tile. -/
def alphabetWord (w : List Bool) : Bool :=
  let runs := (w.drop 3).splitOn false
  let padded := w ++ [false, false]
  w.length == 27 && w.take 3 == [false, false, false] && w.count true == 18 &&
    runs.length == 7 && runs.all (fun r => 1 ≤ r.length && r.length ≤ 4) &&
    (List.range 5).all (fun k =>
      let p := k+1
      (List.range (padded.length+1-5*p)).all (fun i =>
        let t := padded.drop i
        (List.replicate 5 (t.take p)).flatten != t.take (5*p)))

def tileSource (n i : ℕ) := trajectory (27*i) n

def sourceWord (n : ℕ) := (List.range 27).map (fun i => bit i n)

noncomputable def sharpLo : ℝ := 4147566280/253202761
noncomputable def sharpHi : ℝ := 14836183480/253202761

/-- The actual tile alphabet, the source divisibility, the next center's five trits
and one common real parameter for all sharp windows including the terminal center. -/
def Survives (n J : ℕ) : Prop :=
  (∀ i < J, alphabetWord (sourceWord (tileSource n i)) = true) ∧
  (∀ i < J, base ∣ gain * tileSource n i + offset 27 (tileSource n i)) ∧
  (∀ i < J, Nat.ModEq 243 (base * tileSource n (i+1)) (offset 27 (tileSource n i))) ∧
  ∃ α, ∀ i ≤ J, α ∈ window sharpLo sharpHi i (tileSource n i)

private theorem source_odd_count (n : ℕ) (h : alphabetWord (sourceWord n) = true) :
    oddCount 27 n = 18 := by
  simp only [alphabetWord, Bool.and_eq_true, beq_iff_eq] at h
  have cnt (m : ℕ) : ((List.range m).map (fun i => bit i n)).count true = oddCount m n := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.count_append, ih]
      by_cases ev : trajectory m n % 2 = 0
      · simp [oddCount, bit, ev]
      · have od : trajectory m n % 2 = 1 := by omega
        simp [oddCount, bit, od]
  rw [← cnt]
  exact h.1.1.1.2

/-- Every positive survivor of the actual grammar supplies the arithmetic hypotheses
of the modulus and height theorems, including the global envelope from the sharp windows. -/
theorem survivor_segment {n J : ℕ} (pos : 0 < n) (h : Survives n J) :
    Segment (tileSource n) (fun i => offset 27 (tileSource n i)) J := by
  obtain ⟨α,w⟩ := h.2.2.2
  refine ⟨?_, window_envelope (by norm_num [sharpLo]) (by norm_num [sharpHi]) w, pos⟩
  intro i hi
  have compose (a b : ℕ) : trajectory (a+b) n = trajectory b (trajectory a n) := by
    induction b with
    | zero => rfl
    | succ b ih => exact congrArg T ih
  have t : tileSource n (i+1) = trajectory 27 (tileSource n i) := by
    simp only [tileSource, Nat.mul_succ, compose]
  rw [t]
  simpa only [source_odd_count _ (h.1 i hi)] using affine_numerator 27 (tileSource n i)

/-- A binary Thue–Morse substitution of two fixed tile offsets. On a block
of length 2^k the origin carries b and the right half carries its complement. -/
def tileTM (a b : ℕ) : ℕ → Bool → ℕ → ℕ
  | 0, bit, _ => if bit then b else a
  | k+1, bit, i => if i < 2^k then tileTM a b k bit i
                    else tileTM a b k (!bit) (i-2^k)

/-- The middle two quarters of the substituted block agree. A fixed two-tile
Thue–Morse prefix of length 4·2^k therefore costs over 23·2^k bits in n+59. -/
theorem fixed_TM_height {n a b k : ℕ} (pos : 0 < n) (h : Survives n (4*2^k))
    (coding : ∀ i < 4*2^k, offset 27 (tileSource n i) = tileTM a b (k+2) false i) :
    (2^23)^(2^k) < n+59 := by
  let m := 2^k
  have hm : 0 < m := Nat.two_pow_pos k
  have same (i : ℕ) (hi : i < m) :
      offset 27 (tileSource n (m+i)) = offset 27 (tileSource n (2*m+i)) := by
    rw [coding _ (by change _ < 4*m; omega), coding _ (by change _ < 4*m; omega)]
    change (if m+i < 2^(k+1) then _ else _) = (if 2*m+i < 2^(k+1) then _ else _)
    have dbl : 2^(k+1) = 2*m := by rw [pow_succ]; dsimp [m]; omega
    simp only [dbl, ite_eq_left (show m+i < 2*m by omega), ite_eq_right (show ¬2*m+i < 2*m by omega),
      Nat.add_sub_cancel_left, tileTM, Bool.not_false,
      ite_eq_right (show ¬m+i < 2^k by change ¬m+i<m; omega)]
    simp [m, ite_eq_left hi]
  have hrep := repeated_block_height (survivor_segment pos h) (by omega : m < 2*m)
    (by change 2*m+m ≤ 4*m; omega) same
  change base^(2*m)*base^m < gain^(2*m)*(n+59) at hrep
  have hmax := Nat.pow_le_pow_left (by decide : gain ≤ base*3) (2*m)
  rw [mul_pow] at hmax
  have hh := hrep.trans_le (Nat.mul_le_mul_right (n+59) hmax)
  rw [mul_assoc] at hh
  have hsmall := Nat.pow_le_pow_left (by decide : (3^2)*(2^23) ≤ base) m
  rw [mul_pow] at hsmall
  have hh' := hsmall.trans_lt (Nat.lt_of_mul_lt_mul_left hh)
  rw [pow_mul] at hh'
  exact Nat.lt_of_mul_lt_mul_left hh'

private theorem witnessed_survival {n J : ℕ}
    (cert : ∀ i : Fin J, let x := tileSource n i
      alphabetWord (sourceWord x) = true ∧
      base * tileSource n (i.val+1) = gain*x + offset 27 x ∧
      4147566280 ≤ offset 27 x ∧ offset 27 x ≤ 14836183480) : Survives n J := by
  let x := tileSource n
  let c := fun i => offset 27 (x i)
  have st (i : ℕ) (hi : i < J) : base * x (i+1) = gain*x i + c i := (cert ⟨i,hi⟩).2.1
  refine ⟨fun i hi => (cert ⟨i,hi⟩).1, fun i hi => ⟨x (i+1), (st i hi).symm⟩, ?_, ?_⟩
  · intro i hi
    change Nat.ModEq 243 (base * x (i+1)) (c i)
    rw [st i hi]
    have hz : Nat.ModEq 243 (gain*x i) 0 :=
      (dvd_mul_of_dvd_left (by decide : 243 ∣ gain) _).modEq_zero_nat
    simpa using hz.add (Nat.ModEq.refl (c i))
  · have lower (i : ℕ) (hi : i < J) : 253202761*sharpLo ≤ c i := by
      rw [show 253202761*sharpLo = 4147566280 by norm_num [sharpLo]]
      exact_mod_cast (cert ⟨i,hi⟩).2.2.1
    have upper (i : ℕ) (hi : i < J) : (c i : ℝ) ≤ 253202761*sharpHi := by
      rw [show 253202761*sharpHi = 14836183480 by norm_num [sharpHi]]
      exact_mod_cast (cert ⟨i,hi⟩).2.2.2
    refine ⟨((x J : ℝ)+sharpLo)/rate^J, (prefix_window_iff x c J st lower upper).mpr ?_⟩
    rw [(window_geometry sharpLo sharpHi J (x J)).1]
    exact ⟨le_rfl, div_le_div_of_nonneg_right (add_le_add_right (by norm_num [sharpLo,sharpHi]) _)
      (by positivity [show 0 < rate by norm_num [rate]])⟩

def sevenSeed : ℕ := 3024181670282637796159146197779288

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem seven_tile_witness : 2^104 ≤ sevenSeed ∧ sevenSeed < 2^120 ∧
    Survives sevenSeed 7 ∧ tileSource sevenSeed 7 = 5049132771045877129825439700488770565 :=
  ⟨by decide, by decide, witnessed_survival (by decide), by decide⟩

set_option maxRecDepth 12000 in
theorem seven_seed_fails_eighth : ¬ Survives sevenSeed 8 := by
  intro h
  exact (by decide : alphabetWord (sourceWord (tileSource sevenSeed 7)) ≠ true) (h.1 7 (by decide))

end Collatz.Wave5.TileHeight

/-! ## Public theorem audit -/

#print axioms Collatz.Wave5.Carry.conjecture_iff_finiteFiring
#print axioms Collatz.Wave5.Carry.conjecture_iff_finite_t2
#print axioms Collatz.Wave5.Carry.conjecture_iff_finite_l0
#print axioms Collatz.Wave5.Carry.conjecture_iff_finite_f1
#print axioms Collatz.Wave5.Carry.conjecture_iff_finite_f2
#print axioms Collatz.Wave5.Carry.l0_gap_budget
#print axioms Collatz.Wave5.Carry.l0_return_schedule
#print axioms Collatz.Wave5.Carry.l0_quadratic_gap
#print axioms Collatz.Wave5.Carry.quadratic_l0_returns
#print axioms Collatz.Wave5.Carry.restore_multiples_terminates
#print axioms Collatz.Wave5.Carry.restored_l0_terminates
#print axioms Collatz.Wave5.Carry.restored_l0_instances
#print axioms Collatz.Wave5.Carry.restored_l0_strict_extension
#print axioms Collatz.Wave5.Carry.conjecture_iff_finite_unit_firing
#print axioms Collatz.Wave5.Carry.finite_l0_cut
#print axioms Collatz.Wave5.CarryObstruction.signed_margin_by_tag
#print axioms Collatz.Wave5.CarryObstruction.positive_27_all_tags_tie
#print axioms Collatz.Wave5.CarryObstruction.state_merge_all_tags_tie
#print axioms Collatz.Wave5.CarryObstruction.reset_color_all_tags_tie
#print axioms Collatz.Wave5.CarryObstruction.seven_zero_merge_all_tags_tie
#print axioms Collatz.Wave5.CarryObstruction.two_state_all_tags_tie
#print axioms Collatz.Wave5.CarryPropagation.carry_sweep_path
#print axioms Collatz.Wave5.CarryPropagation.carry_quotient_remainder
#print axioms Collatz.Wave5.CarryPropagation.signed_carry_depth
#print axioms Collatz.Wave5.CarryPropagation.ripple_hits_l0
#print axioms Collatz.Wave5.CarryPropagation.prefix_carry_cutoff
#print axioms Collatz.Wave5.CarryPropagation.emitted_bit_cutoff
#print axioms Collatz.Wave5.CarryPropagation.sweep_to_leading_tag
#print axioms Collatz.Wave5.TileHeight.segment_of_windows
#print axioms Collatz.Wave5.TileHeight.block_identity
#print axioms Collatz.Wave5.TileHeight.equal_block_modulus
#print axioms Collatz.Wave5.TileHeight.mixed_block_spacing
#print axioms Collatz.Wave5.TileHeight.endpoint_cap
#print axioms Collatz.Wave5.TileHeight.repeated_block_height
#print axioms Collatz.Wave5.TileHeight.complexity_height_exact
#print axioms Collatz.Wave5.TileHeight.complexity_height
#print axioms Collatz.Wave5.TileHeight.low_complexity_exponential_height
#print axioms Collatz.Wave5.TileHeight.survivor_segment
#print axioms Collatz.Wave5.TileHeight.fixed_TM_height
#print axioms Collatz.Wave5.TileHeight.seven_tile_witness
#print axioms Collatz.Wave5.TileHeight.seven_seed_fails_eighth
