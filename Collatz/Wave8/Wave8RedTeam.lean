import Collatz.Wave7.NonMonotoneRewritingAndNineTiles
import Collatz.Wave7.Wave7RedTeam
import Collatz.Wave7.TaoFullTheorem13
import Collatz.Wave7.FiftyPlusCircuits
import Collatz.Theory.SyracuseAndCircuits
import Mathlib.Data.Nat.PadicValNat
import Mathlib.NumberTheory.LSeries.WeakPNT

/-! # Wave 8D. Harmonic bank barriers, guarded returns and rational cycle controls -/


namespace Collatz.Wave8.RedTeam.Reentry

open Collatz.Theory
open Collatz.Wave2.Rewriting
open Collatz.Wave4.RewritingAndTiles.Matrices
open Collatz.Wave7.Adaptive

private theorem syr_three {n : ℕ} (h : n % 4 = 3) :
    2 * (syrStep n + 1) = 3 * (n + 1) := by
  have hf := syrStep_factor n
  have hp := syrExp_pos (n := n) (by omega)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  cases k with
  | zero => rw [hk] at hf; norm_num at hf; omega
  | succ k =>
    rw [hk, pow_succ, pow_succ] at hf
    rw [show 2^k * 2 * 2 * syrStep n = 4 * (2^k * syrStep n) by ring] at hf
    omega

/-- If c+1 = 2^(r+1) u with u odd, r is the exact first Syracuse time
at which the core is one modulo four. -/
theorem first_one_mod_four {c u r : ℕ} (hu : u % 2 = 1)
    (fac : c+1 = 2^(r+1)*u) :
    syrIter r c % 4 = 1 ∧ ∀ j < r, syrIter j c % 4 = 3 := by
  induction r generalizing c u with
  | zero => simp [syrIter] at *; omega
  | succ r ih =>
    have twice : 2^(r+1+1)*u = 4*(2^r*u) := by rw [pow_succ, pow_succ]; ring
    have hc : c%4 = 3 := by omega
    have hs := syr_three hc
    have fac' : syrStep c+1 = 2^(r+1)*(3*u) := by
      rw [pow_succ 2 (r+1)] at fac
      rw [show 2^(r+1)*2*u = 2*(2^(r+1)*u) by ring] at fac
      rw [show 2^(r+1)*(3*u) = 3*(2^(r+1)*u) by ring]
      omega
    obtain ⟨atEnd, earlier⟩ := ih (by omega : (3*u)%2 = 1) fac'
    refine ⟨atEnd, ?_⟩
    rintro (_ | j) hj
    · exact hc
    · exact earlier j (by omega)

private theorem eventually_one_mod_four {c : ℕ} (ho : c%2 = 1) :
    ∃ r, syrIter r c % 4 = 1 := by
  let u := (c+1).divMaxPow 2
  have fac := Nat.pow_multiplicity_mul_divMaxPow 2 (c+1)
  have unit : u%2 = 1 := by
    have := Nat.not_dvd_divMaxPow (p := 2) (by decide) (Nat.succ_ne_zero c)
    change ¬ 2 ∣ u at this
    omega
  cases he : multiplicity 2 (c+1) with
  | zero =>
    rw [he,pow_zero,one_mul] at fac
    change u = c+1 at fac
    omega
  | succ r =>
    exact ⟨r, (first_one_mod_four unit ((he ▸ fac).symm)).1⟩

private theorem syr_append (i j c : ℕ) :
    syrIter (i+j) c = syrIter j (syrIter i c) := by
  induction i generalizing c with
  | zero => simp [syrIter]
  | succ i ih => simpa [Nat.succ_add, syrIter] using ih (syrStep c)

/-- Every tail of every positive odd orbit has a marked core, including a
hypothetical escaping orbit. -/
theorem cofinal_one_mod_four {c : ℕ} (ho : c%2 = 1) (a : ℕ) :
    ∃ b ≥ a, syrIter b c % 4 = 1 := by
  obtain ⟨r,hr⟩ := eventually_one_mod_four (syrIter_odd a c ho)
  exact ⟨a+r,by omega,by rwa [syr_append]⟩

private theorem raw_append (i j n : ℕ) : iter (i+j) n = iter j (iter i n) := by
  induction i generalizing n with
  | zero => simp [iter]
  | succ i ih => simpa [Nat.succ_add, iter] using ih (step n)

/-- The arithmetic reduction requires actual capture on each marked starting
core. Recurrence of the marked class alone is unconditional. -/
theorem conjecture_iff_capture_one_mod_four :
    Conjecture ↔ ∀ c : ℕ, c%4 = 1 → ∃ k : ℕ, iter k c = 1 := by
  refine ⟨fun h c hc => h c (by omega), ?_⟩
  intro marks n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases even : n%2 = 0
    · obtain ⟨k,hk⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨k+1, by simpa [iter, step, even] using hk⟩
    · have odd : n%2 = 1 := by omega
      obtain ⟨r,hr⟩ := eventually_one_mod_four odd
      obtain ⟨k,hk⟩ := marks _ hr
      exact ⟨r+(syrPath r n).sum+k, by rwa [raw_append, ← syrIter_eq_iter r n odd]⟩

/-- A restored step may follow any finite block of old rules. All intervening
steps must be legal on that same word path. -/
def Return {α : Type*} (old mark : α → α → Prop) (u v : α) : Prop :=
  ∃ w, Relation.ReflTransGen old u w ∧ mark w v

/-- For any terminating subsystem, termination after restoration is exactly
termination of its marked returns, for arbitrary scheduling. -/
theorem restoration_iff_returns {α : Type*} (old mark : α → α → Prop)
    (base : WellFounded (fun v u => old u v)) :
    WellFounded (fun v u => old u v ∨ mark u v) ↔
      WellFounded (fun v u => Return old mark u v) := by
  constructor
  · intro wf
    apply Subrelation.wf _ wf.transGen
    rintro y x ⟨w,path,edge⟩
    apply Relation.transGen_swap.mpr
    have moved : Relation.ReflTransGen (fun u v => old u v ∨ mark u v) x w :=
      Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) x w path
    exact Relation.TransGen.tail' moved (Or.inr edge)
  · intro wf
    suffices go : ∀ x w, Relation.ReflTransGen old x w →
        Acc (fun v u => old u v ∨ mark u v) w from ⟨fun x => go x x .refl⟩
    intro x
    induction x using wf.induction with
    | h x next =>
      intro w
      induction w using base.induction with
      | h w smaller =>
        intro path
        constructor
        rintro v (ordinary | marked)
        · exact smaller v ordinary (path.tail ordinary)
        · exact next v ⟨w,path,marked⟩ v .refl

/-- The allowance-h word system with L0 restored on all dyadic translates
of one-mod-four cores. -/
def ClassStep (h : ℕ) (u v : Word) : Prop :=
  Extended h u v ∨ TaggedStep 8 u v ∧ ((value u).divMaxPow 2)%4 = 1

theorem class_termination_iff_returns (h : ℕ) :
    WellFounded (fun v u => ClassStep h u v) ↔
    WellFounded (fun v u => Return (Extended h)
      (fun x y => TaggedStep 8 x y ∧ ((value x).divMaxPow 2)%4 = 1) u v) :=
  restoration_iff_returns _ _ (extended_terminates h)


open Collatz.Wave2.Rewriting.Digit
open Collatz.Wave6.PrefixGuard

/-- An all-ternary word whose sole conversion is the leading zero. -/
private def wallWord : ℕ → Word
  | 0 => [ter 0]
  | j+1 => ter 2 :: wallWord j

private theorem all_ternary_tags {k j v} (hc : TaggedConvert k (wallWord j) v) : k = 8 := by
  induction j generalizing v with
  | zero =>
    change TaggedConvert k [ter 0] v at hc
    cases hc with
    | leading _ => rfl
    | outer _ empty => cases empty
  | succ j ih =>
    cases j with
    | zero =>
      change TaggedConvert k [ter 2, ter 0] v at hc
      cases hc with
      | outer _ h => exact ih h
    | succ j =>
      change TaggedConvert k (ter 2 :: ter 2 :: wallWord j) v at hc
      cases hc with
      | outer _ h => exact ih h

private theorem wall_tag {k v} (hs : TaggedStep k (wallWord 15) v) : k = 8 := by
  change TaggedStep k (ter 2 :: wallWord 14) v at hs
  cases hs with
  | convert h => exact all_ternary_tags (j := 15) h

private theorem wall_cone : ¬ Wave6.ConeGuard.InCone (value (wallWord 15)) := by
  rintro ⟨a,b,m,he,odd,cert⟩
  change 57395627 = 2^a*m at he
  cases a with
  | succ a =>
    rw [pow_succ, show 2^a*2*m = 2*(2^a*m) by ring] at he
    omega
  | zero =>
    simp only [pow_zero, one_mul] at he
    subst m
    cases b with
    | zero => norm_num at cert
    | succ b => rw [pow_succ, show 2*(2^b*2) = 4*2^b by ring] at cert; omega

set_option maxRecDepth 4096 in
private theorem wall_terminal : ∀ v, ¬ ClassStep 80 (wallWord 15) v := by
  intro v
  have no3 : value (wallWord 15)%3 ≠ 0 := by decide
  have no4 : ((value (wallWord 15)).divMaxPow 2)%4 ≠ 1 := by decide +kernel
  have miss : timed 80 (value (wallWord 15)) = none := by decide +kernel
  rintro ((((⟨k,st,tag|mult⟩ | ⟨_,cone⟩) | ⟨p,pre,_⟩) | ⟨_,hit⟩) | ⟨_,marked⟩)
  · exact tag (wall_tag st)
  · exact no3 mult
  · exact wall_cone cone
  · have mem : bin 0 ∈ wallWord 15 := by rw [pre]; simp
    exact (by decide : bin 0 ∉ wallWord 15) mem
  · simp [miss] at hit
  · exact no4 marked

set_option maxRecDepth 4096 in
/-- In the allowance-80 system, a literal non-root normal form precedes a
marked core by a single Syracuse step. Its arithmetic trajectory hits 1. -/
theorem blocked_before_mark :
    ∃ u : Word, value u = 57395627 ∧ (∀ v, ¬ClassStep 80 u v) ∧
      syrStep (value u) = 86093441 ∧ (syrStep (value u))%4 = 1 ∧
      Wave1.AdelicSpectral.trajectory 129 (value u) = 1 := by
  refine ⟨wallWord 15, rfl, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact wall_terminal

private theorem raw_reaches_mark {n : ℕ} (hn : 0 < n) : ∃ k, iter k n % 4 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases even : n%2 = 0
    · obtain ⟨k,hk⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨k+1, by simpa [iter, step, even] using hk⟩
    · have odd : n%2 = 1 := by omega
      obtain ⟨r,hr⟩ := eventually_one_mod_four odd
      exact ⟨r+(syrPath r n).sum, by rwa [← syrIter_eq_iter r n odd]⟩

/-- On the frozen clock, forbidding arbitrarily late visits to the marked
class before a first visit to one is precisely the full conjecture. -/
theorem conjecture_iff_no_unbounded_pre_hit_returns :
    Conjecture ↔ ∀ n : ℕ, 0 < n → ∃ N, ∀ k ≥ N, iter k n % 4 = 1 →
      ∃ i ≤ k, iter i n = 1 := by
  constructor
  · intro hc n hn
    obtain ⟨i,hi⟩ := hc n hn
    exact ⟨i,fun _ h _ => ⟨i,h,hi⟩⟩
  · intro finite n hn
    obtain ⟨N,hN⟩ := finite n hn
    have pos (a x : ℕ) (hx : 0 < x) : 0 < iter a x := by
      induction a generalizing x with
      | zero => exact hx
      | succ a ih => apply ih; unfold step; split <;> omega
    obtain ⟨r,hr⟩ := raw_reaches_mark (pos N n hn)
    obtain ⟨i,_,hi⟩ := hN (N+r) (by omega) (by rwa [raw_append])
    exact ⟨i,hi⟩

private theorem class_sub {h u v} (e : ClassStep h u v) : Rewrite u v := by
  rcases e with ((((⟨k,st,_⟩ | ⟨st,_⟩) | pre) | ⟨st,_⟩) | ⟨st,_⟩)
  · exact rewrite_iff_tagged.mpr ⟨k,st⟩
  · exact rewrite_iff_tagged.mpr ⟨_,st⟩
  · exact rewrite_iff_tagged.mpr ⟨_,marked_prefix_tag pre⟩
  · exact rewrite_iff_tagged.mpr ⟨_,st⟩
  · exact rewrite_iff_tagged.mpr ⟨_,st⟩

private theorem represent {n : ℕ} (hn : 0 < n) : ∃ w : Word, value w = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases one : n = 1
    · exact ⟨[],one.symm⟩
    obtain ⟨w,hw⟩ := ih (n/2) (by omega) (by omega)
    exact ⟨bin ⟨n%2,by omega⟩ :: w,by simp only [value,hw]; omega⟩

private theorem word_pos (w : Word) : 0 < value w := by
  induction w with
  | nil => decide
  | cons d w ih => cases d <;> simp only [value] <;> omega

/-- Termination plus capture of all terminal spellings is exactly the missing
simulation condition for any restricted rewrite system. -/
theorem conjecture_iff_termination_and_terminal_capture
    (rel : Word → Word → Prop) (sub : ∀ {u v}, rel u v → Rewrite u v) :
    Conjecture ↔ WellFounded (fun v u => rel u v) ∧
      ∀ u : Word, (∀ v, ¬ rel u v) → ∃ k, iter k (value u) = 1 := by
  constructor
  · intro hc
    refine ⟨Subrelation.wf (fun {_ _} e => sub e)
      (show WellFounded (fun v u => Rewrite u v) from ⟨mixed_termination_iff_conjecture.mpr hc⟩), ?_⟩
    intro u _
    exact hc _ (word_pos u)
  · rintro ⟨wf,terminal⟩ n hn
    obtain ⟨w,rfl⟩ := represent hn
    clear hn
    induction w using wf.induction with
    | h u ih =>
      by_cases stop : ∀ v, ¬rel u v
      · exact terminal u stop
      push Not at stop
      obtain ⟨v,e⟩ := stop
      obtain ⟨k,hk⟩ := ih v e
      rcases rewrite_sound (sub e) with ⟨same,_⟩ | ⟨_,next⟩
      · exact ⟨k, same ▸ hk⟩
      · have hT : Wave1.AdelicSpectral.T (value u) = Wave1.AdelicSpectral.trajectory 1 (value u) :=
          rfl
        rw [next,hT,Wave1.AdelicSpectral.trajectory_eq_iter] at hk
        exact ⟨_, (raw_append _ k _).trans hk⟩

theorem class_termination_and_terminal_capture (h : ℕ) :
    Conjecture ↔ WellFounded (fun v u => ClassStep h u v) ∧
      ∀ u : Word, (∀ v, ¬ ClassStep h u v) → ∃ k, iter k (value u) = 1 :=
  conjecture_iff_termination_and_terminal_capture _ class_sub

/-- The conjecture implies termination of the restricted schedules. -/
theorem class_termination_of_conjecture (h : ℕ) (hc : Conjecture) :
    WellFounded (fun v u => ClassStep h u v) := by
  exact (class_termination_and_terminal_capture h).mp hc |>.1

/-- For the minus sign the contracting residue is three modulo four. The
17-cycle visits both residues, with an actual drop from 91 back to 17. -/
theorem signed_seventeen_marked_loop :
    let next := fun n : ℕ => (3*n-1).divMaxPow 2
    ([17,25,37,55,41,61,91].map next) = [25,37,55,41,61,91,17] ∧
      17%4 = 1 ∧ 91%4 = 3 ∧ next 17 > 17 ∧ next 91 < 91 := by decide +kernel


open Collatz.Wave4.RewritingAndTiles.Control

/-- Keep the original signed 17-loop, commuting its odd-boundary update
past the pending leading-zero conversion at value 55. -/
private def reordered17 : List Command :=
  loop17.take 15 ++ [.odd [bin 1,bin 1,bin 0,ter 0],
    .leadAt 0 [ter 1,bin 1,bin 1,bin 0]] ++ loop17.drop 17

/-- Command semantics for the signed word system, including both arbitrary
contexts in each applicable conversion. -/
def SignedClassStep (residue : ℕ) (u v : Word) : Prop :=
  ∃ c : Command, source c = u ∧ target 1 c = v ∧
    (ruleIndex c = 8 → ((value u).divMaxPow 2)%4 = residue)

set_option maxRecDepth 4096 in
private theorem signed_schedule_check :
    (reordered17.filter (fun c => ruleIndex c == 8)).map (fun c => value (source c)) =
      [25,82,61] ∧
    ∀ i : Fin 45, let c := reordered17[i.val]!
      target 1 c = source (reordered17[(i.val+1)%45]!) ∧
      (ruleIndex c = 8 → ((value (source c)).divMaxPow 2)%4 = 1) := by decide +kernel

/-- A real infinite signed derivation survives the one-mod-four restoration.
All three leading-zero firings occur at cores 25, 41, 61. -/
theorem signed_class_nonterminating :
    ((reordered17.filter (fun c => ruleIndex c == 8)).map (fun c => value (source c)) =
      [25,82,61]) ∧ ¬ WellFounded (fun v u => SignedClassStep 1 u v) := by
  refine ⟨signed_schedule_check.1, ?_⟩
  intro wf
  apply (wellFounded_iff_isEmpty_descending_chain.mp wf).false
  let cmd (n : ℕ) := reordered17[n%45]!
  refine ⟨fun n => source (cmd n), fun n => ?_⟩
  have tested := signed_schedule_check.2 ⟨n%45,by omega⟩
  refine ⟨cmd n,rfl,?_,tested.2⟩
  change target 1 (cmd n) = source (reordered17[(n+1)%45]!)
  rw [show (n+1)%45 = ((n%45)+1)%45 by omega]
  exact tested.1


/-- A single L0 at 7 sustains the signed 5-loop, even if L0 is permitted
only on the genuinely contracting signed class (three modulo four). -/
theorem signed_contracting_class_nonterminating :
    ((loop5.filter (fun c => ruleIndex c == 8)).map (fun c => value (source c)) = [7]) ∧
      (3*7-1).divMaxPow 2 = 5 ∧ (3*5-1).divMaxPow 2 = 7 ∧
      ¬ WellFounded (fun v u => SignedClassStep 3 u v) := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, ?_⟩
  intro wf
  apply (wellFounded_iff_isEmpty_descending_chain.mp wf).false
  let cmd (n : ℕ) := loop5[n%7]!
  refine ⟨fun n => source (cmd n), fun n => ?_⟩
  have checked : ∀ i : Fin 7, let c := loop5[i.val]!
      target 1 c = source (loop5[(i.val+1)%7]!) ∧
      (ruleIndex c = 8 → ((value (source c)).divMaxPow 2)%4 = 3) := by decide +kernel
  have tested := checked ⟨n%7,by omega⟩
  refine ⟨cmd n,rfl,?_,tested.2⟩
  change target 1 (cmd n) = source (loop5[(n+1)%7]!)
  rw [show (n+1)%7 = ((n%7)+1)%7 by omega]
  exact tested.1


/-- Expose a low binary digit, stopping if only a leading zero is available. -/
private def expose (j : Fin 3) :
    (w : Word) → Option {v : Word // ∃ k ≠ 8, TaggedConvert k (ter j :: w) v}
  | [] => if hj : j.val = 0 then none else
      some ⟨_, 8+j.val, by omega, .leading j⟩
  | bin i :: w => some ⟨_, 2+3*i.val+j.val, by have := i.isLt; have := j.isLt; omega,
      .swap i j w⟩
  | ter b :: w => (expose b w).map (fun v => ⟨ter j :: v.val, by
      obtain ⟨k,ne,cv⟩ := v.property
      exact ⟨k,ne,.outer _ cv⟩⟩)

private def tick (w : Word) : {v : Word // Relation.ReflTransGen (Except 8) w v} :=
  match w with
  | [] => ⟨[], .refl⟩
  | bin i :: w =>
    if hi : i = 0 then ⟨w, hi ▸ .single ⟨0, by decide, .even _⟩⟩
    else ⟨ter 2 :: w, (show i = 1 from Fin.ext (by have := i.isLt; omega)) ▸
      .single ⟨1, by decide, .odd _⟩⟩
  | ter j :: w =>
    match expose j w with
    | none => ⟨_,.refl⟩
    | some ⟨v,hv⟩ => ⟨v,by
      obtain ⟨k,ne,cv⟩ := hv
      exact .single ⟨k,ne,.convert cv⟩⟩

private def unmarkedRun (w : Word) : (k : ℕ) → {v : Word // Relation.ReflTransGen (Except 8) w v}
  | 0 => ⟨w,.refl⟩
  | k+1 => let prev := unmarkedRun w k
           let now := tick prev.val
           ⟨now.val, prev.property.trans now.property⟩

private theorem outer_context {k u v} (c : TaggedConvert k u v) (p : Word) :
    TaggedConvert k (p++u) (p++v) := by
  induction p with
  | nil => exact c
  | cons d p ih => exact .outer d ih

set_option maxRecDepth 4096 in
/-- An actual marked firing at 174761 has a wholly unmarked continuation to
a non-root normal form, one odd update short of the next marked core. -/
theorem marked_start_reaches_blocked_word :
    ∃ u s v : Word, value u = 174761 ∧ value u % 4 = 1 ∧ TaggedStep 8 u s ∧
      ClassStep 80 u s ∧ Relation.ReflTransGen (Except 8) s v ∧ value v = 57395627 ∧
      (∀ x, ¬ClassStep 80 v x) ∧ syrStep (value v) = 86093441 := by
  let p : Word := [bin 1,bin 0,bin 0,bin 1,bin 0,bin 1,bin 0,bin 1,bin 0,bin 1,
    bin 0,bin 1,bin 0,bin 1]
  let a : Word := p ++ [ter 1,ter 0]
  let b : Word := p ++ [ter 1,bin 1]
  let c : Word := p ++ [bin 0,ter 2]
  let w : Word := p ++ [bin 0,bin 1,bin 0]
  have tag : TaggedStep 8 a b := .convert (outer_context (.outer _ (.leading 0)) p)
  have first : Except 8 b c := ⟨6,by decide,.convert (outer_context (.swap 1 1 []) p)⟩
  have second : Except 8 c w := ⟨10,by decide,.convert (outer_context (.outer _ (.leading 2)) p)⟩
  have seq : (unmarkedRun w 138).val = wallWord 15 := by decide +kernel
  have tail : Relation.ReflTransGen (Except 8) w (wallWord 15) :=
    seq ▸ (unmarkedRun w 138).property
  exact ⟨a,b,wallWord 15,rfl,by decide,tag,Or.inr ⟨tag,by decide +kernel⟩,
    (tail.head second).head first,rfl,wall_terminal,by decide +kernel⟩

end Collatz.Wave8.RedTeam.Reentry


namespace Collatz.Wave8.RedTeam.Ghost

open Collatz.Wave7.FiftyPlusCircuits

/-- The edited quarter begins with the gaps 2,1,1,2. -/
def lap := ghostQuarter 1 true

private def project (p : ℕ) (a : CutArc ℤ) : CutArc (ZMod p) := ⟨a.a, a.b, a.d⟩

private theorem periodicPow {R : Type*} [CommMonoid R] {a : R} {t : ℕ}
    (period : a^t = 1) (j : ℕ) : a^j = a^(j%t) := by
  calc
    a^j = a^(j%t+t*(j/t)) := congrArg (a^·) (Nat.mod_add_div ..).symm
    _ = _ := by rw [pow_add, pow_mul, period, one_pow, mul_one]

private theorem projectQuarter (p t k s l : ℕ)
    (h3 : (3 : ZMod p)^t = 1) (h2 : (2 : ZMod p)^t = 1)
    (h4 : (4 : ZMod p)^t = 1) :
    project p (CutArc.quarter ((3 : ℤ)^k) (2^s) (3^l) (4^l) 1 true) =
      CutArc.quarter ((3 : ZMod p)^(k%t)) (2^(s%t)) (3^(l%t)) (4^(l%t)) 1 true := by
  simp only [project, CutArc.quarter, pow_one, ite_true, Int.cast_mul, Int.cast_add,
    Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
  rw [periodicPow h3 k, periodicPow h2 s, periodicPow h3 l, periodicPow h4 l]

private theorem modFive : project 5 lap = ⟨2, 4, 2⟩ := by
  unfold lap ghostQuarter
  rw [projectQuarter 5 4 _ _ _ (by decide) (by decide) (by decide)]
  decide +kernel

private theorem modBoth : project 437 lap = ⟨303, 158, 202⟩ := by
  unfold lap ghostQuarter
  rw [projectQuarter 437 198 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel

attribute [local irreducible] lap

private theorem coeffs {p : ℕ} {f : CutArc ℤ} {a b d : ZMod p}
    (h : project p f = ⟨a,b,d⟩) :
    (f.a : ZMod p) = a ∧ (f.b : ZMod p) = b ∧ (f.d : ZMod p) = d :=
  ⟨congrArg CutArc.a h, congrArg CutArc.b h, congrArg CutArc.d h⟩

private theorem denomMod : ((lap.d-lap.a : ℤ) : ZMod 437) = 336 := by
  rw [Int.cast_sub, show (lap.d : ZMod 437) = 202 from (coeffs modBoth).2.2,
    show (lap.a : ZMod 437) = 303 from (coeffs modBoth).1]
  decide

private theorem nonzeroDen : lap.d-lap.a ≠ 0 := by
  intro h
  have hz := denomMod
  rw [h, Int.cast_zero] at hz
  exact (by decide : (0 : ZMod 437) ≠ 336) hz

/-- Entry and single-quarter transport use exactly the Wave 7A compressed arc. -/
def entry : ℚ := (lap.b : ℚ) / ((lap.d-lap.a : ℤ) : ℚ)
def quarterMap (x : ℚ) : ℚ := ((lap.a : ℚ)*x+lap.b)/lap.d
def gap (d : ℕ) (x : ℚ) : ℚ := (3*x+1)/2^d

private theorem cleared : ((lap.d-lap.a : ℤ) : ℚ)*entry = lap.b := by
  unfold entry
  have hn : ((lap.d-lap.a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonzeroDen
  field_simp

theorem fixed_nonintegral : lap.Fits entry entry ∧ ¬ ∃ z : ℤ, entry = z := by
  constructor
  · have he := cleared
    rw [Int.cast_sub] at he
    unfold CutArc.Fits
    linarith only [he]
  · rintro ⟨z,hz⟩
    have he := cleared
    rw [hz] at he
    have hz' : (lap.d-lap.a)*z = lap.b := by exact_mod_cast he
    have h5 := congrArg (fun n : ℤ => (n : ZMod 5)) hz'
    change (((lap.d-lap.a)*z : ℤ) : ZMod 5) = (lap.b : ZMod 5) at h5
    rw [Int.cast_mul, Int.cast_sub, show (lap.d : ZMod 5) = 2 from (coeffs modFive).2.2,
      show (lap.a : ZMod 5) = 2 from (coeffs modFive).1,
      show (lap.b : ZMod 5) = 4 from (coeffs modFive).2.1, sub_self, zero_mul] at h5
    exact (by decide : (0 : ZMod 5) ≠ 4) h5

private theorem repeated (f : ℚ → ℚ) (x : ℚ) (fixed : f x = x) (k : ℕ) :
    let u := gap 2 x
    let v := fun i : Fin k => f^[i.val+1] x
    f^[k+1] x = x ∧
      (∀ i : Fin k, 3*v i+1-4*u = 0) ∧
      ∃ (U : ℤ) (V : Fin k → ℤ), ∀ i, 3*v i+1-4*u = ((3*V i+1-4*U : ℤ) : ℚ) := by
  have iter (j : ℕ) : f^[j] x = x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply, fixed, ih]
  dsimp only
  refine ⟨iter _, ?_, 1, fun _ => 1, ?_⟩ <;> intro i <;> rw [iter] <;> unfold gap <;> ring

/-- A common integer tuple represents all k synchronized displacements exactly.
The comparison cuts occur after 1 through k complete quarters of a (k+1)-quarter lap. -/
theorem symmetry_cuts (k : ℕ) :
    let u := gap 2 entry
    let v := fun i : Fin k => quarterMap^[i.val+1] entry
    quarterMap^[k+1] entry = entry ∧
      (∀ i : Fin k, 3*v i+1-4*u = 0) ∧
      ∃ (U : ℤ) (V : Fin k → ℤ), ∀ i, 3*v i+1-4*u = ((3*V i+1-4*U : ℤ) : ℚ) := by
  have hd : (lap.d : ℚ) ≠ 0 := by
    have hi : lap.d ≠ 0 := by
      intro h
      have hb : (lap.d : ZMod 5) = 2 := (coeffs modFive).2.2
      rw [h,Int.cast_zero] at hb
      exact (by decide : (0 : ZMod 5) ≠ 2) hb
    exact_mod_cast hi
  have hf : quarterMap entry = entry := (div_eq_iff hd).mpr (by
    have hh : (lap.d : ℚ)*entry = lap.a*entry+lap.b := fixed_nonintegral.1
    calc
      _ = (lap.d : ℚ)*entry := hh.symm
      _ = _ := mul_comm ..)
  exact repeated quarterMap entry hf k

/-- Reduction witnesses use a common integral denominator invertible at 19 and 23. -/
def LocalRep (x : ℚ) (r : ZMod 437) : Prop :=
  ∃ a d : ℤ, IsUnit (d : ZMod 437) ∧ (d : ℚ)*x = a ∧ (d : ZMod 437)*r = a

private theorem entryRep : LocalRep entry 284 := by
  refine ⟨lap.b, lap.d-lap.a, ?_, cleared, ?_⟩ <;> rw [denomMod]
  · exact (ZMod.isUnit_iff_coprime (336 : ℕ) 437).mpr (by decide)
  · rw [show (lap.b : ZMod 437) = 158 from (coeffs modBoth).2.1]
    decide

private theorem gapRep {x : ℚ} {r r' : ZMod 437} {t : ℕ}
    (h : LocalRep x r) (hr : (2:ZMod 437)^t*r' = 3*r+1) : LocalRep (gap t x) r' := by
  obtain ⟨a,d,hu,hx,hp⟩ := h
  refine ⟨3*a+d, 2^t*d, ?_, ?_, ?_⟩
  · push_cast
    exact (((ZMod.isUnit_iff_coprime (2 : ℕ) 437).mpr (by decide)).pow t).mul hu
  · push_cast
    unfold gap
    field_simp
    linear_combination 3*hx
  · push_cast
    linear_combination d*hr + 3*hp


/-- Every selection of gap-prefix endpoints on this ghost has simultaneous
residues modulo 19 and 23, even when the cut positions are chosen after seeing the word. -/
theorem arbitrary_prefix_mod (word : List ℕ) :
    LocalRep (word.foldl (fun x d => gap d x) entry)
      (word.foldl (fun r d => (3*r+1)*219^d) 284) := by
  suffices all : ∀ (w : List ℕ) (x : ℚ) (r : ZMod 437), LocalRep x r →
      LocalRep (w.foldl (fun y d => gap d y) x)
        (w.foldl (fun s d => (3*s+1)*219^d) r) by
    exact all word entry 284 entryRep
  intro w
  induction w with
  | nil => intro x r h; exact h
  | cons d ds ih =>
    intro x r h
    simp only [List.foldl_cons]
    apply ih
    apply gapRep h
    calc
      _ = (2*219 : ZMod 437)^d*(3*r+1) := by rw [mul_pow]; ring
      _ = _ := by rw [show (2*219 : ZMod 437) = 1 by decide, one_pow, one_mul]

/-- Three interior comparisons, sharing one anchor, pass modulo 19·23 with
nonzero residues 273,400,197. No lap repetition is used. -/
theorem interior_cuts :
    let u := gap 2 entry
    let y := gap 1 u
    let z := gap 1 y
    let w := gap 2 z
    LocalRep entry 284 ∧ LocalRep u 104 ∧ LocalRep y 375 ∧ LocalRep z 126 ∧ LocalRep w 204 ∧
      ((3*375+1-4*104 : ZMod 437), (3*126+1-4*104 : ZMod 437), (3*204+1-4*104 : ZMod 437))
        = (273,400,197) := by
  have hu := gapRep (t := 2) (r' := 104) entryRep (by decide)
  have hy := gapRep (t := 1) (r' := 375) hu (by decide)
  have hz := gapRep (t := 1) (r' := 126) hy (by decide)
  have hw := gapRep (t := 2) (r' := 204) hz (by decide)
  exact ⟨entryRep, hu, hy, hz, hw, by decide⟩


private abbrev K : ℕ := 1679197375015203809383671105181226286109973630925593948958278644511892431814244194985650574284220958418312203051410413536632246933688350594164433413325467862620676996710096533651919179030003012424000705526489181797381315275031390794774950531
private abbrev S : ℕ := 2661464870708498534603373253776923764375997231532634924027555773668230426888852462524308470137441225833585933823065632042640066829027479374839218451534654257617007589700595238255733308701373180828505245994823078921565919524037065905413337009
private abbrev L := 2*S-3*K

private def scale : ℕ := 10^490
private def logA : ℕ := 1177830356563834545387941094705217050684807125647331411073486387948077205281337869296415286382081149499356150702036742836794477445866479710075914866293269354141428258816484287878262818170468993941150902874983291765738224099832979693136848669769580258286916545347738354011131150489730188026277786153758644082315774770723386217421059216877427448908564344175815587885564542101707086620206975230145194111062330143023536738209472897455305815352480356632883969244753644897876174063964012175529114
private def logB : ℕ := 521160011390140183616307870527840213665482857682947742919684077596775096645128904788278419026890563961617028347761571576441407564124453509973566592442206424300067207100646456255878147693285882502739493389364260361850042126280958641818204103199720051912123388895689591604005337046195725723380294834305541721714572794044742814040575522006272236651323924691819185608819396031769295857671428872829768198647516348127527523090962538829470590432059602716256086713408661578826098808362132299340938

set_option maxRecDepth 16384 in
set_option exponentiation.threshold 2048 in
set_option maxHeartbeats 1600000 in
private theorem closeLogs : 0 < (S:ℝ)*Real.log 2 - (K:ℝ)*Real.log 3 ∧
    (S:ℝ)*Real.log 2 - (K:ℝ)*Real.log 3 < 1/2^800 := by
  have A := Collatz.Theory.EffectiveIrrationality.log_enclose_rational
    (u := 1/9) (n := 530) (lo := (logA : ℚ)/scale) (hi := (logA+1 : ℚ)/scale)
    (by norm_num) (by norm_num) (by decide +kernel)
  have B := Collatz.Theory.EffectiveIrrationality.log_enclose_rational
    (u := 13/256) (n := 393) (lo := (logB : ℚ)/scale) (hi := (logB+1 : ℚ)/scale)
    (by norm_num) (by norm_num) (by decide +kernel)
  rw [show 1-((1/9:ℚ):ℝ) = 2^3/3^2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at A
  rw [show 1-((13/256:ℚ):ℝ) = 3^5/2^8 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at B
  norm_num [logA, logB, scale] at A B
  unfold K S
  push_cast
  constructor <;> linarith only [A.1,A.2,B.1,B.2]

set_option maxRecDepth 16384 in
set_option exponentiation.threshold 2048 in
private theorem highFixed (k s l : ℕ) (x : ℚ)
    (small : 0 < (s:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3 ∧
      (s:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3 < 1/2^800)
    (fits : (CutArc.quarter ((3:ℤ)^k) (2^s) (3^l) (4^l) 1 true).Fits x x) :
    (2:ℚ)^792 < x := by
  let r : ℝ := 3^k/2^s
  have hexp : Real.exp ((k:ℝ)*Real.log 3 - (s:ℝ)*Real.log 2) = r := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Real.exp_log (by norm_num)]
  have hlow : 1-1/2^800 < r := by
    have h := Real.add_one_le_exp ((k:ℝ)*Real.log 3 - (s:ℝ)*Real.log 2)
    rw [hexp] at h
    linarith only [h, small.2]
  have hhi : r < 1 := by
    rw [← hexp, Real.exp_lt_one_iff]
    linarith only [small.1]
  have he : (1-r)*(x:ℝ) = 1+(47/9:ℝ)*r-6*(3^l/4^l:ℝ) := by
    simp only [CutArc.Fits, CutArc.quarter, pow_one, ite_true, Int.cast_add, Int.cast_pow,
      Int.cast_mul, Int.cast_sub, Int.cast_ofNat] at fits
    have hh : 9*(2:ℝ)^s*4^l*x = 9*(3^k*4^l)*x +
        (9*2^s*4^l+47*(3^k*4^l)-54*3^l*2^s) := by exact_mod_cast fits
    dsimp only [r]
    field_simp
    linear_combination hh
  have ht : (3^l/4^l : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr
    (pow_le_pow_left₀ (by norm_num) (by norm_num) l)
  have hn : 1/8 < (1-r)*(x:ℝ) := by linarith only [he, hlow, ht]
  have hmul := mul_lt_mul_of_pos_right (show 1-r < (1:ℝ)/2^800 by linarith) (by
    norm_num : (0:ℝ) < 2^792)
  have hb : (1-r)*2^792 < (1-r)*(x:ℝ) := by linarith only [hmul, hn]
  exact_mod_cast (lt_of_mul_lt_mul_left hb (by linarith only [hhi]))

/-- Kernel-checked altitude for the particular compressed rational entry. -/
theorem entry_height : (2:ℚ)^792 < entry := by
  apply highFixed K S L entry closeLogs
  simpa only [lap, ghostQuarter, K, S, L] using fixed_nonintegral.1


private theorem first_summand (w : List ℕ) (hn : w ≠ []) :
    3^w.length ≤ 3*Collatz.Theory.syrOffset w := by
  cases w with
  | nil => contradiction
  | cons a tail =>
    simp only [List.length_cons, pow_succ, Collatz.Theory.syrOffset]
    exact le_trans (by rw [Nat.mul_comm (3^tail.length) 3])
      (Nat.mul_le_mul_left 3 (Nat.le_add_right ..))

private theorem rational_affine (w : List ℕ) (x : ℚ) :
    2^w.sum * w.foldl (fun v d => gap d v) x = 3^w.length*x + (Collatz.Theory.syrOffset w : ℕ) := by
  induction w generalizing x with
  | nil => simp [Collatz.Theory.syrOffset]
  | cons d w ih =>
    simp only [List.sum_cons, List.length_cons, List.foldl_cons, Collatz.Theory.syrOffset,
      Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, pow_add, pow_succ, mul_assoc, ih]
    unfold gap
    field_simp
    ring

set_option maxRecDepth 16384 in
set_option exponentiation.threshold 2048 in
/-- This altitude bound applies to every cyclic rotation and every ordering
of the K gaps with total S, whenever that rational itinerary closes. -/
theorem every_rotated_phase (w : List ℕ) (x : ℚ)
    (hk : w.length = K) (hs : w.sum = S)
    (fix : w.foldl (fun v d => gap d v) x = x) : (2:ℚ)^792 < x := by
  obtain ⟨lo, hi⟩ := closeLogs
  generalize hK : K = k at hk lo hi
  generalize hS : S = s at hs lo hi
  have admissible : w ≠ [] := by
    intro e
    have hz : k = 0 := by simpa [e] using hk.symm
    rw [hz] at hK
    exact (by decide : K ≠ 0) hK
  have lowN := first_summand w admissible
  have rel := rational_affine w x
  rw [fix, hk, hs] at rel
  rw [hk] at lowN
  have hrel : (2:ℝ)^s*x = 3^k*x + Collatz.Theory.syrOffset w := by exact_mod_cast rel
  have hn : (3:ℝ)^k ≤ 3*Collatz.Theory.syrOffset w := by exact_mod_cast lowN
  let r : ℝ := 3^k/2^s
  have hexp : Real.exp ((k:ℝ)*Real.log 3 - (s:ℝ)*Real.log 2) = r := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Real.exp_log (by norm_num)]
  have hr : 1-1/2^800 < r := by
    have h := Real.add_one_le_exp ((k:ℝ)*Real.log 3 - (s:ℝ)*Real.log 2)
    rw [hexp] at h
    linarith only [hi, h]
  have hpos : 0 < 1-r := by
    have hlt : r < 1 := by rw [← hexp, Real.exp_lt_one_iff]; linarith only [lo]
    linarith
  have mass : r ≤ 3*((1-r)*(x:ℝ)) := by
    dsimp only [r]
    field_simp
    linarith only [hn, hrel]
  have bound := mul_lt_mul_of_pos_right (show 1-r < (1:ℝ)/2^800 by linarith) (by
    norm_num : (0:ℝ) < 2^792)
  have hh : (1-r)*2^792 < (1-r)*(x:ℝ) := by linarith only [mass, hr, bound]
  exact_mod_cast (lt_of_mul_lt_mul_left hh hpos.le)


/-- At every floor the same representatives satisfy the local residue conditions and
the exact synchronized displacement equations at all the repeated-quarter cuts. -/
theorem high_joint_representatives (k F : ℕ) :
    ∃ U V : ℤ, (F:ℤ) < U ∧ (F:ℤ) < V ∧ 3*V+1-4*U = 0 ∧
      LocalRep (gap 2 entry) (U : ZMod 437) ∧
      ∀ i : Fin k, LocalRep (quarterMap^[i.val+1] entry) (V : ZMod 437) ∧
        3*quarterMap^[i.val+1] entry + 1 - 4*gap 2 entry = ((3*V+1-4*U : ℤ) : ℚ) := by
  let U : ℤ := 541+1311*F
  let V : ℤ := 721+1748*F
  have ures : (U : ZMod 437) = 104 := by
    dsimp only [U]
    push_cast
    rw [show (1311 : ZMod 437) = 0 by decide, zero_mul, add_zero]
    decide
  have vres : (V : ZMod 437) = 284 := by
    dsimp only [V]
    push_cast
    rw [show (1748 : ZMod 437) = 0 by decide, zero_mul, add_zero]
    decide
  have hzero : 3*V+1-4*U = 0 := by dsimp only [U,V]; ring
  refine ⟨U, V, by dsimp [U]; omega, by dsimp [V]; omega, hzero, ?_, ?_⟩
  · rw [ures]
    exact interior_cuts.2.1
  · intro i
    refine ⟨?_, ?_⟩
    · rw [(symmetry_cuts i.val).1, vres]
      exact entryRep
    · rw [hzero, Int.cast_zero]
      exact (symmetry_cuts k).2.1 i


/-- A compact specification of consecutive copies of the odd-gap pair (1,2). -/
def pairs : ℕ → List ℕ
  | 0 => []
  | n+1 => 1 :: 2 :: pairs n

/-- One edited pair, followed by `a` ordinary pairs and `l` gaps of size two. -/
def edited (a l : ℕ) : List ℕ := 2 :: 1 :: (pairs a ++ List.replicate l 2)

private theorem pairs_size (a : ℕ) : (pairs a).length = 2*a ∧ (pairs a).sum = 3*a := by
  induction a with
  | zero => decide
  | succ a ih =>
    simp only [pairs, List.length_cons, List.sum_cons, ih.1, ih.2]
    omega

private theorem pairs_eval (a : ℕ) (x : ℚ) :
    (pairs a).foldl (fun v d => gap d v) x = (9/8)^a*(x+5)-5 := by
  induction a generalizing x with
  | zero => simp [pairs]
  | succ a ih =>
    simp only [pairs, List.foldl_cons, ih, pow_succ]
    unfold gap
    ring

private theorem tail_eval (l : ℕ) (x : ℚ) :
    (List.replicate l 2).foldl (fun v d => gap d v) x = 1+(3/4)^l*(x-1) := by
  induction l generalizing x with
  | zero => simp
  | succ l ih =>
    simp only [List.replicate_succ, List.foldl_cons, ih, pow_succ]
    unfold gap
    ring

private theorem edited_closes (k s a l : ℕ) (x : ℚ)
    (hk : 2*(a+1)+l = k) (hs : 3*(a+1)+2*l = s)
    (closed : (CutArc.quarter ((3:ℤ)^k) (2^s) (3^l) (4^l) 1 true).Fits x x) :
    (edited a l).length = k ∧ (edited a l).sum = s ∧
      (edited a l).foldl (fun v d => gap d v) x = x := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [edited, List.length_cons, List.length_append, List.length_replicate, (pairs_size a).1]
    omega
  · simp only [edited, List.sum_cons, List.sum_append_nat, List.sum_replicate_nat, (pairs_size a).2]
    omega
  · have slope : (3/4:ℚ)^l*(9/8)^(a+1) = 3^k/2^s := by
      rw [← hk, ← hs, pow_add (3:ℚ) (2*(a+1)) l, pow_add (2:ℚ) (3*(a+1)) (2*l),
        pow_mul (3:ℚ) 2 (a+1), pow_mul (2:ℚ) 3 (a+1), pow_mul (2:ℚ) 2 l,
        show (3:ℚ)^2 = 9 by norm_num, show (2:ℚ)^3 = 8 by norm_num,
        show (2:ℚ)^2 = 4 by norm_num, div_pow, div_pow]
      ring
    calc
      _ = 1+((3/4:ℚ)^l*(9/8)^(a+1))*(x+47/9)-6*(3/4)^l := by
        simp only [edited, List.foldl_cons, List.foldl_append, pairs_eval, tail_eval, pow_succ]
        unfold gap
        ring
      _ = x := by
        rw [slope, div_pow]
        simp only [CutArc.Fits, CutArc.quarter, pow_one, ite_true, Int.cast_add, Int.cast_pow,
          Int.cast_mul, Int.cast_sub, Int.cast_ofNat] at closed
        field_simp
        linear_combination -closed

/-- The concrete symbolic 241-digit exponent word has the stipulated length and
total and returns to the certified nonintegral entry under its actual rational gap maps. -/
theorem explicit_word_closes :
    let w := edited (2*K-S-1) L
    w.length = K ∧ w.sum = S ∧ w.foldl (fun v d => gap d v) entry = entry := by
  apply edited_closes K S (2*K-S-1) L entry (by decide +kernel) (by decide +kernel)
  simpa only [lap, ghostQuarter, K, S, L] using fixed_nonintegral.1

end Collatz.Wave8.RedTeam.Ghost

namespace Collatz.Wave8.RedTeam.Bank

open Collatz.Theory Collatz.Wave7.Stopped Collatz.Wave3.RedTeam.Basins
open Collatz.Wave1.AdversarialBarriers Collatz.Wave7.RedTeam.Dynamics
open Finset Filter
open scoped Topology

private theorem wt_mono {A B : Finset ℕ} (h : A ⊆ B) : harmonicWeight A ≤ harmonicWeight B :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

private theorem full_weight (X : ℕ) : harmonicWeight (Ioc 0 X) = (harmonic X : ℝ) := by
  have h : Ioc 0 X = Icc 1 X := by ext n; simp; omega
  simp [harmonicWeight, h, harmonic_eq_sum_Icc]

/-- E consists of residue matches among S. Its elements outside the genuine hits
are precisely the wrong quotient levels. Every member of Bad survives warm-up. -/
theorem finite_event_cap (S E A : Finset ℕ) (Bad : Set ℕ) [DecidablePred (· ∈ Bad)]
    (X : ℕ) (μ : ℝ) (hS : S ⊆ Ioc 0 X) (hE : E ⊆ S) (hA : A ⊆ E)
    (hbad : (Ioc 0 X).filter (· ∈ Bad) ⊆ S) (hsep : ∀ n ∈ A, n ∉ Bad)
    (hs : 0 < harmonicWeight S) :
    μ ≤ 1 - logSum Bad X / (harmonic X : ℝ) +
      |μ - harmonicWeight E / harmonicWeight S| + harmonicWeight (E \ A) / harmonicWeight S := by
  classical
  let D := (Ioc 0 X).filter (· ∈ Bad)
  have hd : Disjoint A D := disjoint_left.mpr fun n hn hd => hsep n hn (mem_filter.mp hd).2
  have hlog : logSum Bad X = harmonicWeight D := by
    unfold logSum harmonicWeight
    congr 1
    ext n
    simp [D]
  have union_le : harmonicWeight A + logSum Bad X ≤ harmonicWeight S := by
    calc
      _ = harmonicWeight (A ∪ D) := by rw [hlog]; exact (sum_union hd).symm
      _ ≤ _ := wt_mono (union_subset (hA.trans hE) hbad)
  have he : harmonicWeight (E \ A) + harmonicWeight A = harmonicWeight E := sum_sdiff hA
  have htot : harmonicWeight S ≤ (harmonic X : ℝ) := full_weight X ▸ wt_mono hS
  have hnon : 0 ≤ logSum Bad X := sum_nonneg fun _ _ => by positivity
  have hdiv := div_le_div_of_nonneg_left hnon hs htot
  have hau := (div_le_one hs).2 union_le
  rw [add_div] at hau
  have hp := le_abs_self (μ - harmonicWeight E / harmonicWeight S)
  rw [← he, add_div] at hp ⊢
  linarith

private theorem share_floor (Bad : Set ℕ) {d : ℝ} (hd : d < lowerNaturalDensity Bad) :
    ∀ᶠ X : ℕ in atTop, d < logSum Bad X / (harmonic X : ℝ) := by
  obtain ⟨b, hdb, hb⟩ := exists_between (hd.trans_le (lowerNaturalDensity_le_lowerLogDensity Bad))
  have hln := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hbdd : atTop.IsBoundedUnder (· ≥ ·) (logDensityRatio Bad) := by
    apply isBoundedUnder_of_eventually_ge (a := 0)
    filter_upwards [hln.eventually_gt_atTop 0] with X hX
    exact div_nonneg (sum_nonneg fun _ _ => by positivity) hX.le
  have huniv : HasNaturalDensity Set.univ 1 := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hx
    simp [naturalDensityRatio, countingFn, hx.ne']
  have hlim : Tendsto (fun X : ℕ => (harmonic X : ℝ) / Real.log X) atTop (𝓝 1) := by
    have h := huniv.hasLogDensity
    unfold HasLogDensity logDensityRatio logSum at h
    simpa [← full_weight, harmonicWeight] using h
  have hdlim := (tendsto_const_nhds (x := d)).mul hlim
  simp only [mul_one] at hdlim
  filter_upwards [eventually_lt_of_lt_liminf hb hbdd, hdlim.eventually_lt_const hdb,
    hln.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with X hlo hhi hl hx
  have hh : 0 < (harmonic X : ℝ) := by
    have hle := log_add_one_le_harmonic X
    push_cast at hle
    have := Real.log_pos (show (1 : ℝ) < X+1 by exact_mod_cast (show 1<X+1 by omega))
    linarith
  apply (lt_div_iff₀ hh).2
  have h1 := (lt_div_iff₀ hl).mp (show b < logSum Bad X / Real.log X from hlo)
  have h2 := (div_lt_iff₀ hl).mp (show d * (harmonic X : ℝ) / Real.log X < b by
    simpa [mul_div_assoc] using hhi)
  linarith

/-- With cutoff tending to infinity the two vanishing errors force a genuine limsup cap.
The conductor, bank, and stopped cohort may all depend on the cutoff. -/
theorem vanishing_errors_cap (Bad : Set ℕ) (cutoff : ℕ → ℕ)
    (hcut : Tendsto cutoff atTop atTop) (μ P wrong : ℕ → ℝ)
    (hμ : ∀ X, 0 ≤ μ X)
    (hfinite : ∀ᶠ X in atTop, μ X ≤ 1 - logSum Bad (cutoff X) / (harmonic (cutoff X) : ℝ) +
      |μ X - P X| + wrong X)
    (hdisc : Tendsto (fun X => |μ X - P X|) atTop (𝓝 0))
    (halias : Tendsto wrong atTop (𝓝 0)) :
    limsup μ atTop ≤ 1 - lowerNaturalDensity Bad := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  let e := (b - (1 - lowerNaturalDensity Bad)) / 3
  have he : 0 < e := by dsimp [e]; linarith
  have hs := share_floor Bad (show lowerNaturalDensity Bad - e < lowerNaturalDensity Bad by linarith)
  apply limsup_le_of_le (isBoundedUnder_of_eventually_ge (.of_forall hμ)).isCoboundedUnder_le
  filter_upwards [hfinite, hcut.eventually hs, hdisc.eventually_lt_const he, halias.eventually_lt_const he]
    with X h hbad hd hw
  dsimp [e] at *
  linarith

/-- The entire 991-lattice is invariant, giving an unconditional excluded density. -/
theorem offset991_bad :
    Disjoint (basin (plusControl 3 991) 1) {n | n ≡ 0 [MOD 991]} ∧
    HasNaturalDensity {n | n ≡ 0 [MOD 991]} (1/991) := by
  refine ⟨Set.disjoint_left.mpr ?_, hasNaturalDensity_arithProg 991 0 (by decide)⟩
  intro n hn hz
  obtain ⟨_, k, hk⟩ := hn
  have preserves (x : ℕ) (hx : x % 991 = 0) : plusControl 3 991 x % 991 = 0 := by
    unfold plusControl
    split <;> omega
  have hinv (t : ℕ) : (plusControl 3 991)^[t] n % 991 = 0 := by
    induction t with
    | zero => exact hz
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact preserves _ ih
  simpa [hk] using hinv k

/-- The 7-lattice in the toy map is disjoint from the root basin. -/
theorem toy_bad :
    Disjoint (basin Toy 1) {n | n ≡ 0 [MOD 7]} ∧
    HasNaturalDensity {n | n ≡ 0 [MOD 7]} (1/7) := by
  refine ⟨Set.disjoint_left.mpr ?_, hasNaturalDensity_arithProg 7 0 (by decide)⟩
  intro n hn hz
  obtain ⟨_, k, hk⟩ := hn
  have preserves (x : ℕ) (hx : x % 7 = 0) : Toy x % 7 = 0 := by
    unfold Toy
    omega
  have hinv (t : ℕ) : Toy^[t] n % 7 = 0 := by
    induction t with
    | zero => exact hz
    | succ t ih => rw [Function.iterate_succ_apply']; exact preserves _ ih
  simpa [hk] using hinv k

/-- Every power through one coexists in the same system with positive density outside
the root basin. The constants and onset work simultaneously for every exponent. -/
theorem all_powers_with_bad_density :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ γ : ℝ, γ ≤ 1 →
      c * (X : ℝ)^γ ≤ countingFn (basin Toy 1) X) ∧
    upperNaturalDensity (basin Toy 1) ≤ 1 - 1/7 := by
  have hpos := toy_basin_lower 1 (by decide)
  obtain ⟨hd, hden⟩ := toy_bad
  constructor
  · refine ⟨1/32, by norm_num, ?_⟩
    have floor' : (1/32 : ℝ) < lowerNaturalDensity (basin Toy 1) := by norm_num at hpos; linarith
    have he := eventually_lt_of_lt_liminf floor'
      (isBoundedUnder_of_eventually_ge (.of_forall (naturalDensityRatio_nonneg (basin Toy 1))))
    filter_upwards [he, eventually_ge_atTop (1 : ℕ)] with X h hx γ hg
    have hX : (1 : ℝ) ≤ X := by exact_mod_cast hx
    have hp := Real.rpow_le_rpow_of_exponent_le hX hg
    rw [Real.rpow_one] at hp
    have hc := (lt_div_iff₀ (by linarith : (0:ℝ)<X)).mp h
    linarith
  · rw [← hden.lower_eq]
    exact (disjoint_positive_lower_density_prevents_upper_one hd
      (by rw [hden.lower_eq]; norm_num)).1

/-- In the signed example the two omitted basins' lower densities add. -/
theorem minus_two_basin_gap :
    upperNaturalDensity (basin minusControl 1) ≤
      1 - lowerNaturalDensity (basin minusControl 5) - lowerNaturalDensity (basin minusControl 17) := by
  obtain ⟨h15, h117, h517⟩ := minus_three_disjoint
  let D := basin minusControl 5 ∪ basin minusControl 17
  have hd : basin minusControl 1 ⊆ Dᶜ := fun n hn h =>
    h.elim (Set.disjoint_left.mp h15 hn) (Set.disjoint_left.mp h117 hn)
  have h := upperNaturalDensity_mono hd
  have h' := lowerNaturalDensity_add_upperNaturalDensity_compl D
  have h'' := disjoint_lower_density_add_le h517
  dsimp [D] at *
  linarith

/-- Actual modular candidates and the quotient levels that charge their false hits. -/
def matched (S B : Finset ℕ) (m : ℕ) (Y : ℕ → ℕ) :=
  S.filter fun n => Y n % m ∈ B.image (· % m)

def wrongLevel (S B : Finset ℕ) (m : ℕ) (Y : ℕ → ℕ) :=
  S.filter fun n => (Wave7.Height.bankLevels B m (Y n % m)).Nonempty ∧
    Y n / m ∉ Wave7.Height.bankLevels B m (Y n % m)

/-- The empirical law uses reciprocal starting weights even when stopped endpoints coincide. -/
theorem stopped_event_cap (T : ℕ → ℕ) (Bad : Set ℕ) [DecidablePred (· ∈ Bad)]
    (hd : Disjoint (basin T 1) Bad) (cutoff : ℕ → ℕ) (hcut : Tendsto cutoff atTop atTop)
    (S B : ℕ → Finset ℕ) (m : ℕ → ℕ)
    (clock : ℕ → ℕ → ℕ) (μ : ℕ → ℝ) (hμ : ∀ X, 0 ≤ μ X)
    (hS : ∀ X, S X ⊆ Ioc 0 (cutoff X)) (hb : ∀ X b, b ∈ B X → b ∈ basin T 1)
    (hsurv : ∀ X, (Ioc 0 (cutoff X)).filter (· ∈ Bad) ⊆ S X)
    (hpos : ∀ᶠ X in atTop, 0 < harmonicWeight (S X)) :
    let Y := fun X n => T^[clock X n] n
    let P := fun X => harmonicWeight (matched (S X) (B X) (m X) (Y X)) / harmonicWeight (S X)
    let w := fun X => harmonicWeight (wrongLevel (S X) (B X) (m X) (Y X)) / harmonicWeight (S X)
    Tendsto (fun X => |μ X - P X|) atTop (𝓝 0) → Tendsto w atTop (𝓝 0) →
      limsup μ atTop ≤ 1 - lowerNaturalDensity Bad := by
  intro Y P w hdisc hw
  apply vanishing_errors_cap Bad cutoff hcut μ P w hμ _ hdisc hw
  filter_upwards [hpos] with X hx
  let E := matched (S X) (B X) (m X) (Y X)
  let A := (S X).filter fun n => Y X n ∈ B X
  have he : E ⊆ S X := filter_subset _ _
  have ha : A ⊆ E := fun n hn =>
    mem_filter.mpr ⟨(mem_filter.mp hn).1, mem_image_of_mem _ (mem_filter.mp hn).2⟩
  have hsep (n) (hn : n ∈ A) : n ∉ Bad := by
    obtain ⟨_,k,hk⟩ := hb X _ (mem_filter.mp hn).2
    apply Set.disjoint_left.mp hd
    exact ⟨(mem_Ioc.mp (hS X (mem_filter.mp hn).1)).1,k+clock X n,
      by rw [Function.iterate_add_apply]; exact hk⟩
  have eqw : E \ A = wrongLevel (S X) (B X) (m X) (Y X) := by
    ext n
    rw [Finset.mem_sdiff]
    simp only [E, A, matched, wrongLevel, mem_filter,
      ← Wave7.Height.alias_iff_missing_level]
    tauto
  have h := finite_event_cap _ E A Bad (cutoff X) (μ X) (hS X) he ha (hsurv X) hsep hx
  rw [eqw] at h
  exact h

/-- Linear predecessor density at the three signed targets, as in the cited signed
result, supplies all three powers simultaneously and a strict root-density gap. -/
theorem signed_linear_control (density : ∀ a ∈ ({1,5,17} : Finset ℕ),
    0 < lowerNaturalDensity (basin minusControl a)) :
    (∀ a ∈ ({1,5,17} : Finset ℕ), ∃ c : ℝ, 0 < c ∧
      ∀ᶠ X : ℕ in atTop, ∀ γ : ℝ, γ ≤ 1 → c*(X:ℝ)^γ ≤ countingFn (basin minusControl a) X) ∧
    upperNaturalDensity (basin minusControl 1) < 1 := by
  constructor
  · intro a ha
    let d := lowerNaturalDensity (basin minusControl a)
    have hd : 0 < d := density _ ha
    refine ⟨d/2, by positivity, ?_⟩
    have he := eventually_lt_of_lt_liminf (show d/2 < lowerNaturalDensity (basin minusControl a) by
      change d/2 < d; linarith)
      (isBoundedUnder_of_eventually_ge (.of_forall (naturalDensityRatio_nonneg (basin minusControl a))))
    filter_upwards [he, eventually_ge_atTop (1 : ℕ)] with X hr hx γ hg
    have hx' : (1 : ℝ) ≤ X := by exact_mod_cast hx
    have hp := Real.rpow_le_rpow_of_exponent_le hx' hg
    rw [Real.rpow_one] at hp
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans
      ((lt_div_iff₀ (by linarith : (0:ℝ)<X)).mp hr).le
  · linarith [minus_two_basin_gap, density 5 (by decide), density 17 (by decide)]

/-- Negating ternary labels intertwines the homogeneous KL rows at every conductor.
The integrality of the divided child is needed for reflection across zero. -/
theorem reflected_row (w : ℤ → ℝ) (γ : ℝ) (a : ℤ) (ha : a % 3 = 1) :
    let row := fun (z : ℤ) =>
      (1/4 : ℝ)^γ * w (4*z) + (if z%9=5 then 0 else
        (if z%9=2 then (3/4:ℝ) else 3/2)^γ *
        w (if z%9=2 then 2*((2*z-1)/3) else (2*z-1)/3))
    row (-a) = (1/4 : ℝ)^γ * w (-(4*a)) + (if a%9=4 then 0 else
      (if a%9=7 then (3/4:ℝ) else 3/2)^γ *
      w (-(if a%9=7 then 2*((2*a+1)/3) else (2*a+1)/3))) := by
  dsimp only
  rw [mul_neg]
  have h5 : (-a)%9=5 ↔ a%9=4 := by omega
  have h2 : (-a)%9=2 ↔ a%9=7 := by omega
  simp only [h5,h2]
  have negchild : (2*(-a)-1)/3 = -((2*a+1)/3) := by omega
  rw [negchild]
  split_ifs <;> simp [mul_neg]

/-- The actual set of primes satisfies every strict subunit exponent and has density zero. -/
theorem primes_all_subunit_density_zero :
    HasNaturalDensity {n : ℕ | n.Prime} 0 ∧
    ∀ γ : ℝ, γ < 1 → ∀ᶠ X : ℕ in atTop, (X : ℝ)^γ ≤ countingFn {n : ℕ | n.Prime} X := by
  let A := {n : ℕ | n.Prime}
  have pnt : Tendsto (fun X : ℕ => (countingFn A X : ℝ)*Real.log X/X) atTop (𝓝 1) := by
    have h := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := 1) (a := 0)
      (by decide)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [A, countingFn, Function.comp_def, Nat.ModEq, Nat.mod_one] using h
  have logtop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  constructor
  · have lim := pnt.mul (tendsto_inv_atTop_zero.comp logtop)
    rw [mul_zero] at lim
    apply lim.congr'
    filter_upwards [logtop.eventually_gt_atTop 0] with X hx
    change 0 < Real.log (X : ℝ) at hx
    change (countingFn A X : ℝ)*Real.log X/X * (Real.log X)⁻¹ = (countingFn A X : ℝ)/X
    field_simp [hx.ne']
  · intro γ hg
    have slow := (isLittleO_log_rpow_atTop (show 0 < 1-γ by linarith)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [slow.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
      pnt.eventually_const_lt (by norm_num : (1/2:ℝ)<1), logtop.eventually_gt_atTop 0,
      eventually_gt_atTop (0:ℕ)] with X hlog hp hl hx
    change Real.log (X:ℝ) / (X:ℝ)^(1-γ) < 1/2 at hlog
    change 0 < Real.log (X:ℝ) at hl
    have xp : (0:ℝ)<X := by exact_mod_cast hx
    have hprod := mul_lt_mul_of_pos_right ((div_lt_iff₀ (Real.rpow_pos_of_pos xp _)).mp hlog)
      (Real.rpow_pos_of_pos xp γ)
    rw [mul_assoc, ← Real.rpow_add xp, sub_add_cancel, Real.rpow_one] at hprod
    have hi := (lt_div_iff₀ xp).mp hp
    apply (le_of_mul_le_mul_left (a := Real.log X) _ hl)
    linarith

end Collatz.Wave8.RedTeam.Bank


namespace Collatz.Wave8.RedTeam.Escape

open Collatz.Wave1.AdelicSpectral
open Collatz.Wave5.TileHeight
open Collatz.Wave4.RewritingAndTiles.Tiles (rate window_geometry prefix_window_iff)

/-- The attained moment numerator at the winning finite pair in the external sweep. -/
theorem moment_mass : ∑ i ∈ Finset.range 83, 2 ^ oddCount 45 (i + 1) = (42060480512 : ℕ) := by
  decide +kernel

/-- CRT variant 31 in the 1,360-odd, 100-tile, 20-predecessor family. -/
private def liftIndex : ℕ := 21359446349025501009766861970091535483357565382788154459080502217276697898867114965576148447414578113328582471641060652028207405738894092352142331002281134263145664147059099149762606213700190134063215263299922726800306614619002407437666877206248493102910025173243012311341833215259598044463366191257510239985356953204961332473390582520978779645443342449971335738644807933883416696659701550647551397211788076442000201320613448289201207499839556290677811059855177935312727389701315539620477574411149386035617329069320819349487045461462571683046631213933548973768448279898186330147345175607507693447340694421931635068104526571296415403611306189531712318116234004074773872450968461948759752655733338008627253488390859103501089934484298011208333766306373130725809827635079489547389801241347936154358968923185943258667635512929080

def start : ℕ := 2^1360 * (liftIndex+1) - 1

private def tileEntry : ℕ := 3^1360 * (liftIndex+1) - 1

private def aboveTo (floor target : ℕ) : ℕ → ℕ → Bool
  | 0, n => n == target
  | k+1, n => decide (floor ≤ n) && aboveTo floor target k (Collatz.step n)

private theorem aboveTo_sound {floor target k n : ℕ} (h : aboveTo floor target k n = true) :
    Collatz.iter k n = target ∧ ∀ j < k, floor ≤ Collatz.iter j n := by
  induction k generalizing n with
  | zero => simpa [aboveTo, Collatz.iter] using h
  | succ k ih =>
    obtain ⟨hn,ht⟩ : floor ≤ n ∧ aboveTo floor target k (Collatz.step n) = true := by
      simpa [aboveTo] using h
    obtain ⟨hit,early⟩ := ih ht
    refine ⟨hit, ?_⟩
    intro j hj
    cases j with
    | zero => exact hn
    | succ j => exact early j (by omega)

private theorem iter_join (a b n : ℕ) : Collatz.iter (a+b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => simpa [Nat.succ_add, Collatz.iter] using ih (Collatz.step n)


set_option maxRecDepth 350000 in
set_option maxHeartbeats 16000000 in
/-- Exact first raw passage below the verified floor on the longest sampled flight. -/
theorem first_floor :
    Collatz.iter 44758 start = 2173910755832472723167 ∧
    2173910755832472723167 < 2^71 ∧ ∀ j < 44758, 2^71 ≤ Collatz.iter j start := by
  have h := aboveTo_sound (by decide +kernel :
    aboveTo (2^71) 2173910755832472723167 44758 start = true)
  exact ⟨h.1, by decide, h.2⟩

set_option maxRecDepth 10000 in
/-- First ordinary hit at one, including every raw time before the hit. -/
theorem first_one : Collatz.iter 45359 start = 1 ∧ ∀ j < 45359, Collatz.iter j start ≠ 1 := by
  have h := aboveTo_sound (by decide +kernel : aboveTo 2 1 601 2173910755832472723167 = true)
  have hj (j : ℕ) : Collatz.iter (44758+j) start = Collatz.iter j 2173910755832472723167 :=
    by rw [iter_join, first_floor.1]
  refine ⟨(hj 601).trans h.1, ?_⟩
  intro j hj'
  by_cases lt : j < 44758
  · have := first_floor.2.2 j lt
    omega
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lt)
    rw [hj]
    have := h.2 i (by omega)
    omega

private abbrev TileRow (n : ℕ) : Prop :=
  alphabetWord (sourceWord n) = true ∧
    base * trajectory 27 n = gain * n + offset 27 n ∧
    4147566280 ≤ offset 27 n ∧ offset 27 n ≤ 14836183480

/-- Carry the center forward once per row. At the end also test the failed next tile. -/
private def flightRows : ℕ → ℕ → Bool
  | 0, n => !alphabetWord (sourceWord n)
  | k+1, n => decide (TileRow n) && flightRows k (trajectory 27 n)

private theorem traj_sum (a b n : ℕ) : trajectory (a+b) n = trajectory b (trajectory a n) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg T ih

private theorem shift_tile (n j : ℕ) : tileSource n (j+1) = tileSource (trajectory 27 n) j := by
  simp only [tileSource, Nat.mul_succ, Nat.add_comm (27*j) 27, traj_sum]

private theorem rows_sound {n k : ℕ} (h : flightRows k n = true) :
    (∀ i < k, TileRow (tileSource n i)) ∧ alphabetWord (sourceWord (tileSource n k)) = false := by
  induction k generalizing n with
  | zero => simpa [flightRows, tileSource, trajectory] using h
  | succ k ih =>
    obtain ⟨first, rest⟩ : TileRow n ∧ flightRows k (trajectory 27 n) = true := by
      simpa [flightRows] using h
    obtain ⟨rows, rejected⟩ := ih rest
    refine ⟨?_, by rw [shift_tile n k]; exact rejected⟩
    intro i hi
    cases i with
    | zero => exact first
    | succ i => rw [shift_tile]; exact rows i (by omega)

private theorem rows_survive {n k : ℕ} (rows : ∀ i < k, TileRow (tileSource n i)) : Survives n k := by
  let x := tileSource n
  let c := fun i => offset 27 (x i)
  have eqn (i : ℕ) (hi : i < k) : base*x (i+1) = gain*x i+c i := by
    simpa only [x, c, tileSource, Nat.mul_succ, traj_sum] using (rows i hi).2.1
  refine ⟨fun i hi => (rows i hi).1, fun i hi => ⟨_, (eqn i hi).symm⟩, ?_, ?_⟩
  · intro i hi
    change Nat.ModEq 243 (base*x (i+1)) (c i)
    rw [eqn i hi]
    have hz : Nat.ModEq 243 (gain*x i) 0 :=
      (dvd_mul_of_dvd_left (by decide : 243 ∣ gain) _).modEq_zero_nat
    simpa using hz.add (Nat.ModEq.refl (c i))
  · have lo (i : ℕ) (hi : i < k) : 253202761*sharpLo ≤ c i := by
      rw [show 253202761*sharpLo = 4147566280 by norm_num [sharpLo]]
      exact_mod_cast (rows i hi).2.2.1
    have hi (i : ℕ) (hj : i < k) : (c i : ℝ) ≤ 253202761*sharpHi := by
      rw [show 253202761*sharpHi = 14836183480 by norm_num [sharpHi]]
      exact_mod_cast (rows i hj).2.2.2
    refine ⟨((x k : ℝ)+sharpLo)/rate^k, (prefix_window_iff x c k eqn lo hi).mpr ?_⟩
    rw [(window_geometry sharpLo sharpHi k (x k)).1]
    exact ⟨le_rfl, div_le_div_of_nonneg_right (add_le_add_right (by norm_num [sharpLo,sharpHi]) _)
      (by positivity [show 0 < rate by norm_num [rate]])⟩


set_option maxRecDepth 150000 in
set_option maxHeartbeats 16000000 in
set_option exponentiation.threshold 4100 in
/-- All first 1,360 shortcuts are odd. Exactly 100 sharp-window tiles follow. -/
theorem mixed_prefix : 2^4095 ≤ start ∧ start < 2^4096 ∧ oddCount 1360 start = 1360 ∧
    Survives (Collatz.iter 2720 start) 100 ∧ ¬ Survives (Collatz.iter 2720 start) 101 := by
  have ⟨endpoint, odds⟩ := all_odd_shadow 1360 liftIndex 1360 le_rfl
  change oddCount 1360 start = 1360 at odds
  have same : trajectory 1360 start = tileEntry := by
    change trajectory 1360 start + 1 = _ at endpoint
    simp only [Nat.sub_self, pow_zero, mul_one] at endpoint
    unfold tileEntry
    omega
  have raw : Collatz.iter 2720 start = tileEntry := by
    rw [trajectory_eq_iter, odds] at same
    exact same
  have cert := rows_sound (by decide +kernel : flightRows 100 tileEntry = true)
  rw [raw]
  refine ⟨by decide, by decide, odds, rows_survive cert.1, ?_⟩
  intro next
  have bad := next.1 100 (by decide)
  simp [cert.2] at bad

end Collatz.Wave8.RedTeam.Escape

namespace Collatz.Wave8.RedTeam.Toy

open Collatz.Theory Collatz.Wave3.RedTeam.Basins
open Collatz.Wave7.RedTeam.Dynamics (Toy)

private def RootResidue (n : ℕ) : Prop := n%7 = 1 ∨ n%7 = 2 ∨ n%7 = 4

private instance (n : ℕ) : Decidable (RootResidue n) := by unfold RootResidue; infer_instance

private theorem root_step (n : ℕ) : RootResidue (Toy n) ↔ RootResidue n := by
  have low : ∀ i : Fin 14, RootResidue (Toy i.val) ↔ RootResidue i.val := by decide
  have e : Toy n = 7*(n/14) + Toy (n%14) := by
    unfold Toy
    omega
  have rem : (n%14)%7 = n%7 := Nat.mod_mod_of_dvd n (by decide)
  have base : RootResidue (Toy (n%14)) ↔ RootResidue (n%14) := low ⟨n%14,by omega⟩
  rw [e]
  simpa only [RootResidue, Nat.mul_add_mod_self_left, rem] using base

/-- Exact basin for the Wave 7 toy. The mod-seven orbit of one is {1,2,4}. -/
theorem root_basin : basin Toy 1 = {n : ℕ | n%7 = 1 ∨ n%7 = 2 ∨ n%7 = 4} := by
  ext n
  change n ∈ basin Toy 1 ↔ RootResidue n
  constructor
  · rintro ⟨hp,k,hk⟩
    clear hp
    induction k generalizing n with
    | zero => change n = 1 at hk; subst n; decide
    | succ k ih => exact (root_step n).mp (ih (Toy n) hk)
  · intro good
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases small : n ≤ 7
      · have cases' : n = 1 ∨ n = 2 ∨ n = 4 := by unfold RootResidue at good; omega
        rcases cases' with rfl | rfl | rfl
        · exact ⟨by decide,0,rfl⟩
        · exact ⟨by decide,1,rfl⟩
        · exact ⟨by decide,2,rfl⟩
      · have drop : Toy n < n := by unfold Toy; omega
        obtain ⟨_,k,hk⟩ := ih (Toy n) drop ((root_step n).mpr good)
        exact ⟨by omega,k+1,by simpa only [Function.iterate_succ_apply] using hk⟩

/-- Three residue classes visit one; the four remaining classes give a
sharp non-root obstruction for bank coverage. -/
theorem root_and_complement_density :
    HasNaturalDensity (basin Toy 1) (3/7) ∧ HasNaturalDensity (basin Toy 1)ᶜ (4/7) := by
  let A (r : ℕ) : Set ℕ := {n | n ≡ r [MOD 7]}
  have den (r : ℕ) : HasNaturalDensity (A r) (1/7) := hasNaturalDensity_arithProg 7 r (by decide)
  have dis12 : Disjoint (A 1) (A 2) := Set.disjoint_left.mpr (by
    intro n h1 h2
    change n%7 = 1 at h1
    change n%7 = 2 at h2
    omega)
  have dis4 : Disjoint (A 1 ∪ A 2) (A 4) := Set.disjoint_left.mpr (by
    intro n h12 h4
    change n%7 = 1 ∨ n%7 = 2 at h12
    change n%7 = 4 at h4
    omega)
  have same : basin Toy 1 = A 1 ∪ A 2 ∪ A 4 := by
    rw [root_basin]
    ext n
    change (_ ∨ _ ∨ _) ↔ (_ ∨ _) ∨ _
    tauto
  have h := ((den 1).disjoint_union (den 2) dis12).disjoint_union (den 4) dis4
  rw [← same] at h
  norm_num at h
  exact ⟨h,by convert h.compl using 1; norm_num⟩


open Filter Finset Collatz.Wave7.Stopped
open scoped Topology

/-- First root hit on the three recognized residue classes, zero steps elsewhere. -/
noncomputable def stop (n : ℕ) : ℕ := by
  classical
  exact if h : n ∈ basin Toy 1 then Nat.find h.2 else 0

noncomputable def endpoint (n : ℕ) := Toy^[stop n] n

private theorem endpoint_spec {n : ℕ} (hn : 0 < n) :
    (endpoint n = 1 ↔ n ∈ basin Toy 1) ∧ endpoint n ≤ n := by
  classical
  by_cases h : n ∈ basin Toy 1
  · have he : endpoint n = 1 := by simpa [endpoint,stop,h] using Nat.find_spec h.2
    exact ⟨iff_of_true he h, he ▸ hn⟩
  · have he : endpoint n = n := by simp [endpoint,stop,h]
    exact ⟨⟨fun e => ⟨hn,0,he ▸ e⟩,fun hit => (h hit).elim⟩,he.le⟩

noncomputable def bankMass (X : ℕ) : ℝ :=
  harmonicWeight (Bank.matched (Ioc 0 X) {1} (3^(X+1)) endpoint) / harmonicWeight (Ioc 0 X)

/-- At every cutoff, modular hits are exactly the visited-root starts, and
the set of wrong quotient levels is empty. -/
theorem exact_stopped_bank (X : ℕ) :
    bankMass X = logSum (basin Toy 1) X / (harmonic X : ℝ) ∧
    Bank.wrongLevel (Ioc 0 X) {1} (3^(X+1)) endpoint = ∅ := by
  classical
  have bound : X+1 < 3^(X+1) := Nat.lt_pow_self (by decide)
  have atHeight (n : ℕ) (hn : n ∈ Ioc 0 X) :
      endpoint n % 3^(X+1) ∈ ({1} : Finset ℕ).image (· % 3^(X+1)) ↔
        endpoint n ∈ ({1} : Finset ℕ) := by
    obtain ⟨hp,hu⟩ := mem_Ioc.mp hn
    apply Wave7.Height.height_matched_meeting _ (by simp)
    exact lt_of_le_of_lt ((endpoint_spec hp).2.trans hu) (by omega)
  have matched : Bank.matched (Ioc 0 X) {1} (3^(X+1)) endpoint =
      (Ioc 0 X).filter (· ∈ basin Toy 1) := by
    ext n
    simp only [Bank.matched,mem_filter]
    apply and_congr_right
    intro hn
    simpa only [mem_singleton] using (atHeight n hn).trans
      (show endpoint n ∈ ({1} : Finset ℕ) ↔ n ∈ basin Toy 1 from
        mem_singleton.trans (endpoint_spec (mem_Ioc.mp hn).1).1)
  constructor
  · rw [bankMass,matched]
    have eqH : harmonicWeight (Ioc 0 X) = (harmonic X : ℝ) := by
      have h : Ioc 0 X = Icc 1 X := by ext n; simp; omega
      simp [harmonicWeight,h,harmonic_eq_sum_Icc]
    rw [eqH]
    rfl
  · apply eq_empty_iff_forall_notMem.mpr
    intro n hit
    obtain ⟨hn,bad⟩ := mem_filter.mp hit
    obtain ⟨yes,no⟩ := (Wave7.Height.alias_iff_missing_level _ _ _).mpr bad
    exact no ((atHeight n hn).mp yes)

/-- A constant scalar comparison of mass 3/7 has vanishing event discrepancy
in this actual stopped experiment, attaining the excluded-density cap. -/
theorem sharp_scalar_bank :
    Tendsto bankMass atTop (𝓝 (3/7)) ∧
      Tendsto (fun X => |3/7 - bankMass X|) atTop (𝓝 0) := by
  let A := basin Toy 1
  have num : Tendsto (logDensityRatio A) atTop (𝓝 (3/7)) :=
    root_and_complement_density.1.hasLogDensity
  have other : Tendsto (logDensityRatio Aᶜ) atTop (𝓝 (4/7)) :=
    root_and_complement_density.2.hasLogDensity
  have den : Tendsto (fun X : ℕ => (harmonic X : ℝ)/Real.log X) atTop (𝓝 1) := by
    convert num.add other using 1
    · funext X
      change (harmonic X : ℝ)/Real.log X = logSum A X / Real.log X + logSum Aᶜ X / Real.log X
      rw [← add_div,logSum_add_compl]
    · norm_num
  have quotient := num.div den (by norm_num : (1:ℝ) ≠ 0)
  simp only [div_one] at quotient
  have mass : Tendsto bankMass atTop (𝓝 (3/7)) := by
    apply quotient.congr'
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with X hX
    rw [(exact_stopped_bank X).1]
    exact div_div_div_cancel_right₀ (Real.log_pos (by exact_mod_cast hX)).ne' _ _
  exact ⟨mass,by simpa using ((tendsto_const_nhds (x := (3/7 : ℝ))).sub mass).abs⟩

end Collatz.Wave8.RedTeam.Toy

-- DEPENDENCY REPORTS
#print axioms Collatz.Wave8.RedTeam.Reentry.first_one_mod_four
#print axioms Collatz.Wave8.RedTeam.Reentry.cofinal_one_mod_four
#print axioms Collatz.Wave8.RedTeam.Reentry.conjecture_iff_capture_one_mod_four
#print axioms Collatz.Wave8.RedTeam.Reentry.restoration_iff_returns
#print axioms Collatz.Wave8.RedTeam.Reentry.class_termination_iff_returns
#print axioms Collatz.Wave8.RedTeam.Reentry.blocked_before_mark
#print axioms Collatz.Wave8.RedTeam.Reentry.conjecture_iff_no_unbounded_pre_hit_returns
#print axioms Collatz.Wave8.RedTeam.Reentry.conjecture_iff_termination_and_terminal_capture
#print axioms Collatz.Wave8.RedTeam.Reentry.class_termination_and_terminal_capture
#print axioms Collatz.Wave8.RedTeam.Reentry.class_termination_of_conjecture
#print axioms Collatz.Wave8.RedTeam.Reentry.signed_seventeen_marked_loop
#print axioms Collatz.Wave8.RedTeam.Reentry.signed_class_nonterminating
#print axioms Collatz.Wave8.RedTeam.Reentry.signed_contracting_class_nonterminating
#print axioms Collatz.Wave8.RedTeam.Reentry.marked_start_reaches_blocked_word
#print axioms Collatz.Wave8.RedTeam.Ghost.fixed_nonintegral
#print axioms Collatz.Wave8.RedTeam.Ghost.symmetry_cuts
#print axioms Collatz.Wave8.RedTeam.Ghost.arbitrary_prefix_mod
#print axioms Collatz.Wave8.RedTeam.Ghost.interior_cuts
#print axioms Collatz.Wave8.RedTeam.Ghost.entry_height
#print axioms Collatz.Wave8.RedTeam.Ghost.every_rotated_phase
#print axioms Collatz.Wave8.RedTeam.Ghost.high_joint_representatives
#print axioms Collatz.Wave8.RedTeam.Ghost.explicit_word_closes
#print axioms Collatz.Wave8.RedTeam.Bank.finite_event_cap
#print axioms Collatz.Wave8.RedTeam.Bank.vanishing_errors_cap
#print axioms Collatz.Wave8.RedTeam.Bank.offset991_bad
#print axioms Collatz.Wave8.RedTeam.Bank.toy_bad
#print axioms Collatz.Wave8.RedTeam.Bank.all_powers_with_bad_density
#print axioms Collatz.Wave8.RedTeam.Bank.minus_two_basin_gap
#print axioms Collatz.Wave8.RedTeam.Bank.stopped_event_cap
#print axioms Collatz.Wave8.RedTeam.Bank.signed_linear_control
#print axioms Collatz.Wave8.RedTeam.Bank.reflected_row
#print axioms Collatz.Wave8.RedTeam.Bank.primes_all_subunit_density_zero
#print axioms Collatz.Wave8.RedTeam.Escape.moment_mass
#print axioms Collatz.Wave8.RedTeam.Escape.first_floor
#print axioms Collatz.Wave8.RedTeam.Escape.first_one
#print axioms Collatz.Wave8.RedTeam.Escape.mixed_prefix
#print axioms Collatz.Wave8.RedTeam.Toy.root_basin
#print axioms Collatz.Wave8.RedTeam.Toy.root_and_complement_density

#print axioms Collatz.Wave8.RedTeam.Toy.exact_stopped_bank
#print axioms Collatz.Wave8.RedTeam.Toy.sharp_scalar_bank
