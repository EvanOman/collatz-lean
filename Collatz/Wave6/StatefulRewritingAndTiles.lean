import Collatz.Wave5.CarryRewritingAndHeight
import Collatz.Wave5.Wave5RedTeam

/-! # Stateful rewriting and high-complexity linked tiles

Wave 6C. Theorems quantify over the positive mixed rewrite relation or the
sharp linked-tile predicate from Wave 5. The exhaustive minimum uses the Python join. -/

/-! ## Observable scores and finite-horizon return ranks -/

namespace Collatz.Wave6.Stateful

open Collatz.Wave2.Rewriting Collatz.Wave2.Rewriting.Digit
open Collatz.Wave4.RewritingAndTiles.Matrices
open Collatz.Wave4.RewritingAndTiles.Control
open Collatz.Wave5.RedTeam.Rewriting
open Collatz.Wave5.CarryObstruction
open Collatz.Wave1.AdelicSpectral

/-- The observable may be any function of the entire internal configuration.
Only extensiveness on reachable binary extensions enters the proof. -/
theorem binary_extension_ties {A : Type*} [PartialOrder A] (R : Word → A)
    (grow : ∀ (i : Fin 2) w, R w ≤ R (bin i :: w))
    (weak : ∀ {u v}, Rewrite u v → R v ≤ R u) (k : Fin 11) :
    ∃ u v, TaggedStep k.val u v ∧ R v = R u := by
  apply prefix_return_ties R weak _ k
  exact (grow 1 _).trans ((grow 1 _).trans ((grow 0 _).trans ((grow 1 _).trans (grow 0 _))))

/-- In particular this holds simultaneously at every state cardinality in the Wave 5C model. -/
theorem all_state_action_ties {Q A : Type*} [PartialOrder A]
    (I : DigitAction Q A) (q : Q) (z : A)
    (weak : ∀ {u v}, Rewrite u v → (runAction I q z v).1 ≤ (runAction I q z u).1)
    (k : Fin 11) : ∃ u v, TaggedStep k.val u v ∧ (runAction I q z v).1 = (runAction I q z u).1 :=
  binary_extension_ties _ (fun i w => I.grow (runAction I q z w).2 (bin i) _) weak k

/-- A successful strict target must violate extensiveness across this suffix. -/
theorem strict_tag_requires_binary_drop {A : Type*} [PartialOrder A] (R : Word → A)
    (weak : ∀ {u v}, Rewrite u v → R v ≤ R u) (k : Fin 11)
    (strict : ∀ {u v}, TaggedStep k.val u v → R v < R u) :
    ¬ R word27 ≤ R word890 := by
  intro back
  obtain ⟨u,v,h,eq⟩ := prefix_return_ties R weak back k
  exact (strict h).ne eq

/-- Shortcut steps to the first visit to one, truncated at the horizon. -/
def clock : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h+1, n => if n = 1 then 0 else clock h (T n) + 1

private theorem clock_le (h n : ℕ) : clock h n ≤ h := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih => simp only [clock]; split <;> first | omega | exact Nat.succ_le_succ (ih _)

private theorem clock_stable (h n : ℕ) (hit : clock h n < h) :
    clock (h+1) n = clock h n := by
  induction h generalizing n with
  | zero => omega
  | succ h ih =>
    by_cases hn : n = 1
    · simp [clock, hn]
    · simp only [clock, ite_eq_right hn] at hit ⊢
      exact congrArg (· + 1) (ih _ (by omega))

private theorem clock_next_lt {h n : ℕ} (hn : 1 < n) (hit : clock h n < h) :
    clock h (T n) < clock h n := by
  cases h with
  | zero => omega
  | succ h =>
    have eqn : clock (h+1) n = clock h (T n)+1 := ite_eq_right (by omega)
    rw [eqn] at hit ⊢
    rw [clock_stable h (T n) (by omega)]
    omega

/-- Saturation places every unrecognized value at one common maximum.
Inside the horizon a clipped conversion weight orders different spellings. -/
def returnRank (h W : ℕ) (w : Word) : ℕ :=
  let d := clock h (value w)
  d*(W+1) + if d < h then min W (conversionWeight w) else W

private theorem rank_bounds (h W : ℕ) (w : Word) :
    clock h (value w)*(W+1) ≤ returnRank h W w ∧
    returnRank h W w ≤ clock h (value w)*(W+1)+W := by
  unfold returnRank
  dsimp only
  split <;> omega

private theorem rank_drop {h W : ℕ} {u v : Word} (lt : clock h (value v) < clock h (value u)) :
    returnRank h W v < returnRank h W u := by
  have hx := Nat.mul_le_mul_right (W+1) (show clock h (value v)+1 ≤ clock h (value u) from lt)
  rw [Nat.add_mul, one_mul] at hx
  obtain ⟨_,hv⟩ := rank_bounds h W v
  obtain ⟨hu,_⟩ := rank_bounds h W u
  omega

/-- Global weak orientation, for every word, every schedule and both cutoffs. -/
theorem return_rank_weak (h W : ℕ) {u v : Word} (edge : Rewrite u v) :
    returnRank h W v ≤ returnRank h W u := by
  rcases rewrite_sound edge with ⟨eqv,lt⟩ | ⟨pos,eqv⟩
  · simp only [returnRank, eqv]
    split <;> omega
  · by_cases hit : clock h (value u) < h
    · exact (rank_drop (W := W) (eqv ▸ clock_next_lt pos hit)).le
    · have top : clock h (value u) = h := by have := clock_le h (value u); omega
      have hv := (rank_bounds h W v).2
      have cap := Nat.mul_le_mul_right (W+1) (clock_le h (value v))
      have hu : returnRank h W u = h*(W+1)+W := by simp only [returnRank, top, lt_irrefl, ite_false]
      rw [hu]
      omega

/-- Every local edge strictly decreases once the initial value and its
conversion weight are inside the two cutoffs. -/
theorem return_rank_strict_inside {h W : ℕ} {u v : Word} (edge : Rewrite u v)
    (hit : clock h (value u) < h) (small : conversionWeight u ≤ W) :
    returnRank h W v < returnRank h W u := by
  rcases rewrite_sound edge with ⟨eqv,lt⟩ | ⟨pos,eqv⟩
  · simp only [returnRank, eqv, ite_eq_left hit]
    omega
  · exact rank_drop (eqv ▸ clock_next_lt pos hit)

private def b107 : Word := [bin 1,bin 1,bin 0,bin 1,bin 0,bin 1]
private def lowThree (f : ℕ) : Word := bin 1 :: bin 1 :: List.replicate f (bin 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Natural-valued strict gaps at the three controls, and signed changes in
the chronological order of the seven odd commands on the fixed loop. -/
theorem rank_control_margins :
    let R := returnRank 80 255
    value b107 = 107 ∧ value (lowThree 7) = 515 ∧ value (lowThree 9) = 2051 ∧
    R word27 = R b107 + 1534 ∧ R word27 = R word890 + 5627 ∧
    R (lowThree 7) = R (lowThree 9) + 13310 ∧
    ((loop17.filter (fun c => ruleIndex c == 1)).map
      (fun c => (R (target 1 c) : ℤ) - (R (source c) : ℤ))) =
      [1797,-251,14342,-250,-14074,11526,-12025] := by decide +kernel

private theorem even_clock (h n : ℕ) (pos : 0 < n) : clock h (2^h*n) = h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [pow_succ, show 2^h*2*n = 2*(2^h*n) by ring]
    have hp : 0 < 2^h*n := by positivity
    simp [clock, show 2*(2^h*n) ≠ 1 by omega, T, ih]

private def digitCode : Digit → ℕ
  | bin i => i.val
  | ter i => 2+i.val

private theorem digit_small (d : Digit) : digitCode d < 6 := by
  cases d with
  | bin i => exact i.isLt.trans (by decide)
  | ter i => have := i.isLt; simp only [digitCode]; omega

private theorem digit_unique : Function.Injective digitCode := by
  intro a b eqn
  cases a with
  | bin i =>
    cases b with
    | bin j => exact congrArg bin (Fin.ext eqn)
    | ter j => have := i.isLt; simp only [digitCode] at eqn; omega
  | ter i =>
    cases b with
    | bin j => have := j.isLt; simp only [digitCode] at eqn; omega
    | ter j => apply congrArg ter; apply Fin.ext; simp only [digitCode] at eqn; omega

/-- An extensive one-state accumulator storing all five symbols in base six. -/
def encodingAction : DigitAction Unit ℕ where
  next := fun _ _ => ()
  update := fun _ d n => 6*n+digitCode d
  mono := by intro _ _ i j h; dsimp only; omega
  grow := by intro _ _ a; omega

private def code (w : Word) := (runAction encodingAction () 1 w).1

private theorem code_next (d : Digit) (w : Word) : code (d::w) = 6*code w + digitCode d := rfl

private theorem code_pos (w : Word) : 0 < code w := by
  induction w with
  | nil => decide
  | cons d w ih => rw [code_next]; omega

private theorem code_injective : Function.Injective code := by
  intro u
  induction u with
  | nil =>
    intro v eqn
    cases v with
    | nil => rfl
    | cons d w =>
      change 1 = 6*code w + digitCode d at eqn
      have := code_pos w
      omega
  | cons d u ih =>
    intro v eqn
    cases v with
    | nil =>
      change 6*code u + digitCode d = 1 at eqn
      have := code_pos u
      omega
    | cons e v =>
      rw [code_next, code_next] at eqn
      have := digit_small d
      have := digit_small e
      have hd : d = e := digit_unique (by omega)
      rw [hd, ih (by omega : code u = code v)]

/-- An unrestricted terminal decoder makes the accumulator capable of expressing
every word function, including globally weak ranks that fail prefix extensiveness. -/
theorem arbitrary_terminal_readout {A : Type*} (R : Word → A) :
    ∃ readout : ℕ → A, ∀ w, readout (runAction encodingAction () 1 w).1 = R w := by
  classical
  refine ⟨R ∘ Function.invFun code, fun w => ?_⟩
  exact congrArg R (Function.leftInverse_invFun code_injective w)

private theorem word_value_pos (w : Word) : 0 < value w := by
  induction w with
  | nil => decide
  | cons d w ih => cases d <;> simp only [value] <;> omega

private theorem weight_control (w : Word) : conversionWeight w+3 ≤ 3*value w := by
  induction w with
  | nil => decide
  | cons d w ih =>
    have := word_value_pos w
    cases d <;> simp only [value, conversionWeight] <;> omega

private theorem captured_height (h n : ℕ) (hit : clock h n < h) : n ≤ 2^h := by
  induction h generalizing n with
  | zero => omega
  | succ h ih =>
    by_cases one : n = 1
    · subst n; exact Nat.one_le_two_pow
    · simp only [clock, ite_eq_right one] at hit
      have small := ih (T n) (by omega)
      have back : n ≤ 2*T n := by unfold T; split <;> omega
      rw [pow_succ]; omega

/-- At the explicit conversion cap, reaching the clock's interior suffices
for strict orientation of every available positive local step. -/
theorem captured_strict {h : ℕ} {u v : Word} (edge : Rewrite u v) (hit : clock h (value u) < h) :
    returnRank h (3*2^h) v < returnRank h (3*2^h) u := by
  apply return_rank_strict_inside edge hit
  have := captured_height h (value u) hit
  have := weight_control u
  omega

/-- A captured L0 firing strictly pays for an arbitrarily long following return block. -/
theorem captured_return_drop {h : ℕ} {u w v : Word}
    (mark : TaggedStep 8 u w) (path : Relation.ReflTransGen Rewrite w v)
    (hit : clock h (value u) < h) : returnRank h (3*2^h) v < returnRank h (3*2^h) u := by
  have first := captured_strict (rewrite_iff_tagged.mpr ⟨_, mark⟩) hit
  induction path with
  | refl => exact first
  | tail _ edge ih => exact lt_of_le_of_lt (return_rank_weak _ _ edge) ih

end Collatz.Wave6.Stateful

/-! ## Restoring marked steps at certified arithmetic sources -/

namespace Collatz.Wave6.ConeGuard

open Collatz.Wave1.AdelicSpectral (T trajectory)
open Collatz.Wave2.Rewriting Collatz.Wave2.Rewriting.Digit
open Collatz.Wave4.RewritingAndTiles.Matrices
open Collatz.Wave5.Carry

/-- The odd core has a power of two as its next positive shortcut. -/
def InCone (n : ℕ) : Prop := ∃ a b m : ℕ, n = 2^a*m ∧ m % 2 = 1 ∧ 3*m+1 = 2*2^b

def ConeRestored (u v : Word) : Prop := Restored 8 u v ∨ (TaggedStep 8 u v ∧ InCone (value u))

private theorem from_next (j n : ℕ) : trajectory (j+1) n = trajectory j (T n) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg T ih

private theorem skip_twos (a j m : ℕ) : trajectory (a+j) (2^a*m) = trajectory j m := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, from_next, pow_succ, show 2^a*2*m = 2*(2^a*m) by ring]
    simpa [T] using ih

theorem cone_hits (a b m : ℕ) (odd : m%2 = 1) (h : 3*m+1 = 2*2^b) :
    trajectory (a+(b+1)) (2^a*m) = 1 := by
  rw [skip_twos, from_next, show T m = 2^b by simp [T, odd, h]]
  simpa [trajectory] using skip_twos b 0 1

private theorem hits_acc (j : ℕ) (w : Word) (hit : trajectory j (value w) = 1) :
    Acc (fun v u => Rewrite u v) w := by
  induction j generalizing w with
  | zero =>
    have ho : value w = 1 := hit
    clear hit
    induction w using (measure conversionWeight).wf.induction with
    | h w ih =>
      constructor
      intro v hs
      rcases rewrite_sound hs with ⟨eqn, drop⟩ | ⟨gt, _⟩
      · exact ih v drop (eqn.trans ho)
      · omega
  | succ j ih =>
    generalize he : conversionWeight w = e
    induction e using Nat.strongRecOn generalizing w with
    | ind e je =>
      constructor
      intro v hs
      rcases rewrite_sound hs with ⟨eqn, drop⟩ | ⟨_, eqn⟩
      · exact je _ (by omega) v (eqn.symm ▸ hit) rfl
      · exact ih v (by rwa [from_next, ← eqn] at hit)

theorem cone_full_acc {u : Word} (h : InCone (value u)) :
    Acc (fun v u => Rewrite u v) u := by
  obtain ⟨a,b,m,eqn,odd,cert⟩ := h
  exact hits_acc _ u (by rw [eqn]; exact cone_hits a b m odd cert)

private theorem cone_sub {u v : Word} (hs : ConeRestored u v) : Rewrite u v := by
  rcases hs with ⟨j, st, _⟩ | ⟨st, _⟩
  · exact rewrite_iff_tagged.mpr ⟨j, st⟩
  · exact rewrite_iff_tagged.mpr ⟨8, st⟩

theorem cone_restored_terminates : WellFounded (fun v u => ConeRestored u v) := by
  constructor
  intro w
  induction w using restored_l0_terminates.induction with
  | h u ih =>
    by_cases hc : InCone (value u)
    · exact Subrelation.accessible (fun {_ _} e => cone_sub e) (cone_full_acc hc)
    · constructor
      rintro v (hs | ⟨_, h⟩)
      · exact ih v hs
      · exact (hc h).elim

private theorem cone_tag (p : Word) : TaggedConvert 8 (p++[ter 0]) (p++[bin 1]) := by
  induction p with
  | nil => exact .leading 0
  | cons d p ih => exact .outer d ih

/-- Each recursion appends ftftft in printed order. -/
def oddContext : ℕ → Word
  | 0 => [bin 1,bin 0,bin 1,ter 1]
  | j+1 => bin 1 :: bin 0 :: bin 1 :: bin 0 :: bin 1 :: bin 0 :: oddContext j

private theorem odd_data (j : ℕ) :
    let x := value (oddContext j ++ [ter 0])
    x%3 = 1 ∧ x%2 = 1 ∧ 3*x+1 = 2*2^(7+6*j) ∧ 85+j ≤ x := by
  induction j with
  | zero => decide
  | succ j ih =>
    dsimp only at ih ⊢
    let x := value (oddContext j ++ [ter 0])
    have next : value (oddContext (j+1) ++ [ter 0]) = 64*x+21 := by
      simp only [oddContext, List.cons_append, value, x]
      norm_num; ring
    rw [next]
    obtain ⟨h3,_,hc,lower⟩ := ih
    change x%3 = 1 at h3
    change 3*x+1 = 2*2^(7+6*j) at hc
    change 85+j ≤ x at lower
    refine ⟨by omega, by omega, ?_, by omega⟩
    rw [show 7+6*(j+1) = (7+6*j)+6 by omega, pow_add]
    norm_num; omega

/-- Restored marked steps at unbounded odd sources, all in residue one modulo three. -/
theorem odd_unit_restorations (j : ℕ) :
    let u := oddContext j ++ [ter 0]
    let v := oddContext j ++ [bin 1]
    85+j ≤ value u ∧ value u%2 = 1 ∧ value u%3 = 1 ∧ TaggedStep 8 u v ∧ ConeRestored u v := by
  obtain ⟨h3,h2,he,lower⟩ := odd_data j
  have st : TaggedStep 8 (oddContext j ++ [ter 0]) (oddContext j ++ [bin 1]) :=
    .convert (cone_tag _)
  exact ⟨lower,h2,h3,st,Or.inr ⟨st,0,7+6*j,_,by simp,h2,he⟩⟩

theorem cone_strict_extension : (∀ u v, Restored 8 u v → ConeRestored u v) ∧
    ∃ u v, ConeRestored u v ∧ ¬Restored 8 u v := by
  refine ⟨fun _ _ h => Or.inl h, [ter 1, ter 0], [ter 1, bin 1], ?_, ?_⟩
  · exact Or.inr ⟨.convert (cone_tag [ter 1]),1,3,5,by decide,by decide,by decide⟩
  · rintro ⟨k,hs,hk | hm⟩
    · cases hs with
      | convert c => cases c with
        | outer _ inner => cases inner; exact hk rfl
    · exact (by decide : value [ter 1,ter 0] % 3 ≠ 0) hm

end Collatz.Wave6.ConeGuard

/-! ## A prefix-dependent termination certificate -/

namespace Collatz.Wave6.PrefixGuard

open Collatz.Wave2.Rewriting Collatz.Wave2.Rewriting.Digit
open Collatz.Wave4.RewritingAndTiles.Matrices
open Collatz.Wave5.Carry
open Collatz.Wave6.ConeGuard

private instance : Fintype Digit :=
  Fintype.ofList [bin 0,bin 1,ter 0,ter 1,ter 2] (by
    rintro (i|j)
    · fin_cases i <;> decide
    · fin_cases j <;> decide)

private def index : Digit → ℕ
  | bin i => i.val
  | ter j => j.val+2

/-- In each length, index by printed digits in base five, ordered f,t,0,1,2. -/
private def initial : Array ℕ := #[
  0,1,122,0,3,121,2,120,2,2,119,123,268,47,237,267,1,1,0,0,0,118,46,117,32,25,236,266,25,245,265,
  117,45,116,31,24,235,265,24,244,264,109,30,108,16,3,23,17,22,3,16,243,263,242,249,262,
  124,481,106,120,480,531,561,506,540,560,99,119,98,105,118,479,499,478,485,498,539,559,538,545,558,
  108,29,107,15,2,22,16,21,2,15,1,14,0,0,0,1,14,0,0,0,1,14,0,0,0,
  242,262,241,248,261,98,118,97,104,117,234,247,233,233,246,70,90,69,76,89,56,76,55,62,75,
  478,498,477,484,497,538,558,537,544,557,50,63,49,49,62,496,516,495,502,515,536,556,535,542,555]

private def cost (prev d : Digit) := l0Matrix.cost (l0Matrix.color prev) d

/-- The three most significant digits initialize the score. Later digits use the
Wave 4 matrix's transition. Word arguments are stored least significant first. -/
def prefixScore : Word → ℕ
  | [] => 0
  | [d] => initial.getD (1+index d) 0
  | [d,e] => initial.getD (6+5*index e+index d) 0
  | [d,e,f] => initial.getD (31+25*index f+5*index e+index d) 0
  | d::e::f::g::w => 2*prefixScore (e::f::g::w) + cost e d

private abbrev Better (u v : Word) := prefixScore v < prefixScore u ∧
  (∀ d, prefixScore (d::v) < prefixScore (d::u)) ∧
  (∀ d e, prefixScore (d::e::v) < prefixScore (d::e::u)) ∧
  (∀ d e f, prefixScore (d::e::f::v) < prefixScore (d::e::f::u))

private theorem outer_better {u v} (h : Better u v) (d : Digit) : Better (d::u) (d::v) := by
  refine ⟨h.2.1 d, fun a => h.2.2.1 a d, fun a b => h.2.2.2 a b d, ?_⟩
  intro a b c
  change 2*prefixScore (b::c::d::v) + cost b a < 2*prefixScore (b::c::d::u) + cost b a
  have hl := h.2.2.2 b c d
  omega

private theorem context_better {u v} (h : Better u v) (p : Word) : Better (p++u) (p++v) := by
  induction p with
  | nil => exact h
  | cons d p ih => exact outer_better ih d

private def charge (w : Word) (d : Digit) := match w with
  | [] => 0
  | e::_ => cost e d

private theorem mature (w : Word) (hw : 3 ≤ w.length) (d : Digit) :
    prefixScore (d::w) = 2*prefixScore w + charge w d ∧
    score l0Matrix (d::w) = 2*score l0Matrix w + charge w d := by
  rcases w with _|⟨e,_|⟨f,_|⟨g,w⟩⟩⟩
  · simp at hw
  · simp at hw
  · simp at hw
  · exact ⟨rfl,rfl⟩

private theorem difference (p w : Word) (hw : 3 ≤ w.length) :
    (prefixScore (p++w) : ℤ) - score l0Matrix (p++w) =
      2^p.length*((prefixScore w : ℤ)-score l0Matrix w) := by
  induction p with
  | nil => simp
  | cons d p ih =>
    have h := mature (p++w) (by simp; omega) d
    simp only [List.cons_append,List.length_cons,pow_succ,h.1,h.2]
    push_cast
    linear_combination 2*ih

private theorem equal_length_transfer (p q w : Word) (len : p.length = q.length)
    (hw : 3 ≤ w.length) (old : score l0Matrix (q++w) < score l0Matrix (p++w)) :
    prefixScore (q++w) < prefixScore (p++w) := by
  have hp := difference p w hw
  have hq := difference q w hw
  rw [len] at hp
  omega

private abbrev Lhs (i : Fin 2) (j : Fin 3) : Word := [ter j, bin i]
private abbrev Rhs (i : Fin 2) (j : Fin 3) : Word := [bin (lowBit i j), ter (carry i j)]

private theorem old_swap (i : Fin 2) (j : Fin 3) (w p : Word) :
    TaggedConvert (2+3*i.val+j.val) (p++(Lhs i j++w)) (p++(Rhs i j++w)) := by
  induction p with
  | nil => exact .swap i j w
  | cons d p ih => exact .outer d ih

private theorem large_swap (i : Fin 2) (j : Fin 3) (w : Word) (hw : 3 ≤ w.length) :
    Better (Lhs i j++w) (Rhs i j++w) := by
  have go (p : Word) : prefixScore (p++(Rhs i j++w)) < prefixScore (p++(Lhs i j++w)) := by
    rw [← List.append_assoc, ← List.append_assoc]
    apply equal_length_transfer _ _ w (by simp) hw
    rw [List.append_assoc,List.append_assoc]
    exact l0_deletion_strict ⟨_,by omega,.convert (old_swap i j w p)⟩
  exact ⟨go [], fun d => go [d], fun d e => go [d,e], fun d e f => go [d,e,f]⟩

private abbrev SwapOK (i : Fin 2) (j : Fin 3) (w : Word) := Better (Lhs i j++w) (Rhs i j++w)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem short_swaps : ∀ (i : Fin 2) (j : Fin 3), SwapOK i j [] ∧
    (∀ a, SwapOK i j [a]) ∧ (∀ a b, SwapOK i j [a,b]) := by decide +kernel

private abbrev Dyn (w : Word) := prefixScore w < prefixScore (bin 0 :: w) ∧
  prefixScore (ter 2 :: w) < prefixScore (bin 1 :: w)

private theorem dynamics (w : Word) : Dyn w := by
  have small : Dyn [] ∧ (∀ a, Dyn [a]) ∧ (∀ a b, Dyn [a,b]) := by decide +kernel
  rcases w with _|⟨a,_|⟨b,_|⟨c,w⟩⟩⟩
  · exact small.1
  · exact small.2.1 a
  · exact small.2.2 a b
  · have hc := (by decide : ∀ d : Digit, 0 < cost d (bin 0) ∧ cost d (ter 2) < cost d (bin 1)) a
    change _ < 2*prefixScore (a::b::c::w)+cost a (bin 0) ∧
      2*prefixScore (a::b::c::w)+cost a (ter 2) < 2*prefixScore (a::b::c::w)+cost a (bin 1)
    omega

private theorem normal_conversion {k u v} (h : TaggedConvert k u v) (hk : k ≠ 8) : Better u v := by
  induction h with
  | swap i j w =>
    rcases w with _|⟨a,_|⟨b,_|⟨c,w⟩⟩⟩
    · exact (short_swaps i j).1
    · exact (short_swaps i j).2.1 a
    · exact (short_swaps i j).2.2 a b
    · exact large_swap i j _ (by simp)
  | leading j =>
    exact (by decide +kernel : ∀ j : Fin 3, 8+j.val ≠ 8 → Better [ter j] (lead j)) j hk
  | outer d _ ih => exact outer_better (ih hk) d

/-- Printed 0f0 followed by an arbitrary mixed-digit suffix. Only L0 is applied. -/
def MarkedPrefix (u v : Word) : Prop := ∃ p : Word,
  u = p++[ter 0,bin 0,ter 0] ∧ v = p++[ter 0,bin 0,bin 1]

theorem marked_prefix_tag {u v : Word} (h : MarkedPrefix u v) : TaggedStep 8 u v := by
  obtain ⟨p,rfl,rfl⟩ := h
  apply TaggedStep.convert
  induction p with
  | nil => exact .outer _ (.outer _ (.leading 0))
  | cons d p ih => exact .outer d ih

/-- Every deletion step and every guarded marked step is strictly oriented. -/
theorem prefix_score_strict {u v : Word} (h : Except 8 u v ∨ MarkedPrefix u v) :
    prefixScore v < prefixScore u := by
  rcases h with ⟨j,hj,hs⟩ | ⟨p,rfl,rfl⟩
  · cases hs with
    | even => exact (dynamics _).1
    | odd => exact (dynamics _).2
    | convert c => exact (normal_conversion c hj).1
  · exact (context_better (by decide +kernel : Better [ter 0,bin 0,ter 0] [ter 0,bin 0,bin 1]) p).1

/-- Union of the old multiples guard, the certified odd cores, and the word guard. -/
def Combined (u v : Word) : Prop := ConeRestored u v ∨ MarkedPrefix u v

private theorem combined_sub {u v : Word} (h : Combined u v) : Rewrite u v := by
  rcases h with (⟨j,hs,_⟩ | ⟨hs,_⟩) | hp
  · exact rewrite_iff_tagged.mpr ⟨_,hs⟩
  · exact rewrite_iff_tagged.mpr ⟨_,hs⟩
  · exact rewrite_iff_tagged.mpr ⟨_,marked_prefix_tag hp⟩

private theorem into_multiple {u v} (h : Rewrite u v) (hv : value v % 3 = 0) :
    value u % 3 = 0 ∧ conversionWeight v < conversionWeight u := by
  cases h with
  | convert c =>
    obtain ⟨he,hw⟩ := conversion_sound c
    exact ⟨he ▸ hv,hw⟩
  | even w => simp only [value,conversionWeight]; constructor <;> omega
  | odd w => simp [value] at hv

theorem combined_terminates : WellFounded (fun v u => Combined u v) := by
  have unitAcc (u : Word) : value u % 3 ≠ 0 → Acc (fun v u => Combined u v) u := by
    induction u using (measure prefixScore).wf.induction with
    | h u ih =>
      intro hu
      by_cases hc : InCone (value u)
      · exact Subrelation.accessible (fun {_ _} e => combined_sub e) (cone_full_acc hc)
      · constructor
        intro v hv
        have unit := fun hm => hu (into_multiple (combined_sub hv) hm).1
        apply ih v _ unit
        apply prefix_score_strict
        rcases hv with (⟨j,hs,hj⟩ | ⟨_,hit⟩) | hp
        · exact Or.inl ⟨j,hj.resolve_right hu,hs⟩
        · exact (hc hit).elim
        · exact Or.inr hp
  constructor
  intro u
  induction u using (measure conversionWeight).wf.induction with
  | h u ih =>
    constructor
    intro v h
    by_cases hv : value v % 3 = 0
    · exact ih v (into_multiple (combined_sub h) hv).2
    · exact unitAcc v hv

private def binaryLow : ℕ → ℕ → Word
  | 0, _ => []
  | k+1, r => bin ⟨r%2, Nat.mod_lt _ (by decide)⟩ :: binaryLow k (r/2)

private theorem binary_low_value (w : Word) (k r : ℕ) (hr : r < 2^k) :
    value (binaryLow k r ++ w) = 2^k*value w+r := by
  induction k generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    simp [binaryLow, this]
  | succ k ih =>
    rw [pow_succ] at hr ⊢
    simp only [binaryLow, List.cons_append, value, ih (r/2) (by omega)]
    rw [show 2^k*2*value w = 2*(2^k*value w) by ring]
    omega

/-- At each length every value in a full interval occurs at a restored L0. -/
theorem marked_binary_interval (k r : ℕ) (hr : r < 2^k) :
    ∃ u v, value u = 18*2^k+r ∧ TaggedStep 8 u v ∧ MarkedPrefix u v := by
  let p := binaryLow k r
  let u : Word := p++[ter 0,bin 0,ter 0]
  let v : Word := p++[ter 0,bin 0,bin 1]
  have hp : MarkedPrefix u v := ⟨p,rfl,rfl⟩
  refine ⟨u,v,?_,marked_prefix_tag hp,hp⟩
  unfold u p
  rw [binary_low_value _ _ _ hr]
  change 2^k*18+r = 18*2^k+r
  omega

private theorem outside37 : ¬InCone 37 := by
  rintro ⟨a,b,m,hm,_,he⟩
  cases a with
  | zero =>
    simp at hm
    subst m
    by_cases hb : b < 6
    · interval_cases b <;> norm_num at he
    · have big := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ b)
      norm_num at big
      omega
  | succ a =>
    rw [pow_succ, show 2^a*2*m = 2*(2^a*m) by ring] at hm
    omega

theorem combined_strict_extension : (∀ u v, ConeRestored u v → Combined u v) ∧
    ∃ u v, value u = 37 ∧ Combined u v ∧ ¬ConeRestored u v := by
  let u : Word := [bin 1,ter 0,bin 0,ter 0]
  let v : Word := [bin 1,ter 0,bin 0,bin 1]
  refine ⟨fun _ _ h => Or.inl h, u,v,by decide,Or.inr ⟨[bin 1],rfl,rfl⟩,?_⟩
  rintro (⟨k,hs,hk | hm⟩ | ⟨_,hc⟩)
  · change TaggedStep k [bin 1,ter 0,bin 0,ter 0] [bin 1,ter 0,bin 0,bin 1] at hs
    cases hs with
    | convert c => cases c with
      | outer _ c => cases c with
        | outer _ c => cases c with
          | outer _ c => cases c; exact hk rfl
  · exact (by decide : value u % 3 ≠ 0) hm
  · exact outside37 hc

end Collatz.Wave6.PrefixGuard

/-! ## The residual obligation for the frozen conjecture -/

namespace Collatz.Wave6.Frontier

open Collatz.Wave6.Stateful
open Collatz.Wave2.Rewriting.Digit
open Collatz.Wave6.PrefixGuard
open Collatz.Wave6.ConeGuard
open Collatz.Wave5.Carry
open Collatz.Wave2.Rewriting
open Collatz.Wave4.RewritingAndTiles.Matrices

/-- Only firings outside all three restoration guards can sustain an infinite path. -/
theorem conjecture_iff_residual_firings :
    Collatz.Conjecture ↔ ∀ (p : ℕ → Word) (tag : ℕ → ℕ),
      (∀ i, TaggedStep (tag i) (p i) (p (i+1))) →
      ∃ N, ∀ i ≥ N, tag i = 8 → value (p i) % 3 = 0 ∨
        InCone (value (p i)) ∨ MarkedPrefix (p i) (p (i+1)) := by
  constructor
  · intro h p tag hp
    obtain ⟨N,hn⟩ := conjecture_iff_finite_l0.mp h p tag hp
    exact ⟨N, fun i hi he => (hn i hi he).elim⟩
  · intro cover
    apply mixed_termination_iff_conjecture.mp
    apply WellFounded.apply
    apply wellFounded_iff_isEmpty_descending_chain.mpr
    constructor
    rintro ⟨p,hp⟩
    choose tag ht using fun i => rewrite_iff_tagged.mp (hp i)
    obtain ⟨N,hn⟩ := cover p tag ht
    apply (wellFounded_iff_isEmpty_descending_chain.mp combined_terminates).false
    refine ⟨fun i => p (N+i), fun i => ?_⟩
    by_cases mark : tag (N+i) = 8
    · have hs : TaggedStep 8 (p (N+i)) (p (N+i+1)) := mark ▸ ht _
      rcases hn _ (by omega) mark with mult | cone | wordGuard
      · exact Or.inl (Or.inl ⟨_, hs, Or.inr mult⟩)
      · exact Or.inl (Or.inr ⟨hs,cone⟩)
      · exact Or.inr wordGuard
    · exact Or.inl (Or.inl ⟨_, ht _, Or.inl mark⟩)

private theorem halve_cone {n : ℕ} (hc : InCone (2*n)) : InCone n := by
  obtain ⟨a,b,m,eqn,odd,cert⟩ := hc
  cases a with
  | zero => simp only [pow_zero, one_mul] at eqn; omega
  | succ a =>
    rw [pow_succ, show 2^a*2*m = 2*(2^a*m) by ring] at eqn
    exact ⟨a,b,m,by omega,odd,cert⟩

private theorem seven_outside (h : ℕ) : ¬ InCone (2^h*7) := by
  induction h with
  | zero =>
    rintro ⟨a,b,m,eqn,_,cert⟩
    cases a with
    | zero =>
      simp only [pow_zero, one_mul] at eqn
      subst m
      by_cases small : b < 4
      · interval_cases b <;> norm_num at cert
      · have lb := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ b)
        norm_num at lb
        omega
    | succ a =>
      rw [pow_succ, show 2^a*2*m = 2*(2^a*m) by ring] at eqn
      norm_num at eqn
      omega
  | succ h ih =>
    rw [pow_succ, show 2^h*2*7 = 2*(2^h*7) by ring]
    exact fun hc => ih (halve_cone hc)

/-- A tied marked firing outside all three restoration guards at every horizon. -/
theorem residual_plateau (h W : ℕ) :
    ∃ u v, TaggedStep 8 u v ∧ value u = 2^h*7 ∧ value u % 3 ≠ 0 ∧
      ¬ InCone (value u) ∧ ¬ MarkedPrefix u v ∧
      returnRank h W v = returnRank h W u := by
  let pad := List.replicate h (bin 0)
  let u : Word := [bin 1,ter 0]
  let v : Word := [bin 1,bin 1]
  have lift (k : ℕ) (w : Word) : value (List.replicate k (bin 0) ++ w) = 2^k*value w := by
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, value, ih, pow_succ]; ring
  have tag : TaggedConvert 8 u v := .outer _ (.leading 0)
  have outer (p : Word) : TaggedConvert 8 (p++u) (p++v) := by
    induction p with
    | nil => exact tag
    | cons d p ih => exact .outer d ih
  have e₁ : value u = 7 := by decide
  have e₂ : value v = 7 := by decide
  have unit (k : ℕ) : 2^k*7 % 3 ≠ 0 := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ, show 2^k*2*7 = 2*(2^k*7) by ring]; omega
  have val : value (pad++u) = 2^h*7 := by rw [lift, e₁]
  refine ⟨pad++u,pad++v,.convert (outer pad),val,?_,val ▸ seven_outside h,?_,?_⟩
  · simpa only [pad, lift, e₁] using unit h
  · rintro ⟨p,eqn,_⟩
    have rev := congrArg List.reverse eqn
    simp [u, List.reverse_append] at rev
  · simp only [returnRank, pad, lift, e₁, e₂, even_clock h 7 (by decide), lt_irrefl, ite_false]

end Collatz.Wave6.Frontier

/-! ## Inhomogeneous block spacing and population counts -/

namespace Collatz.Wave6.TileSpacing

open Collatz.Wave5.TileHeight
open Collatz.Wave4.RewritingAndTiles.Tiles (parityBlocks aligned_residue_count)
open Collatz.Wave1.AdelicSpectral (trajectory bit T)

/-- Least dyadic source residue selected by the composed affine translation. -/
noncomputable def blockKey (k C : ℕ) : ℕ := by
  classical
  exact if h : ∃ r : ℕ, r < base^k ∧ Nat.ModEq (base^k) (gain^k*r+C) 0
    then Nat.find h else 0

theorem block_key_at {x c J} (s : Segment x c J) (a k : ℕ) (stop : a+k ≤ J) :
    blockKey k (blockOffset c a k) = x a % base^k := by
  classical
  let C := blockOffset c a k
  have z : Nat.ModEq (base^k) (gain^k*x a+C) 0 := by
    dsimp [C]
    rw [← block_identity s a k stop]
    exact (dvd_mul_right _ _).modEq_zero_nat
  have zz := (((Nat.mod_modEq (x a) (base^k)).mul_left (gain^k)).add_right C).trans z
  have h : ∃ r : ℕ, r < base^k ∧ Nat.ModEq (base^k) (gain^k*r+C) 0 :=
    ⟨_, Nat.mod_lt _ (by positivity), zz⟩
  change blockKey k C = _
  rw [blockKey, dite_eq_left h]
  obtain ⟨hr,hz⟩ := Nat.find_spec h
  have cop : Nat.Coprime (base^k) (gain^k) :=
    ((by decide : Nat.Coprime base gain).pow_left _).pow_right _
  have same := Nat.ModEq.cancel_left_of_coprime cop
    (Nat.ModEq.add_right_cancel' C (hz.trans z.symm))
  exact (Nat.mod_eq_of_lt hr).symm.trans same

private theorem segment_strict {x c J} (s : Segment x c J) {a b : ℕ}
    (ab : a < b) (stop : b ≤ J) : x a < x b := by
  obtain ⟨q,hq,he⟩ := mixed_block_spacing s ab (k := 0) (by omega : b+0 ≤ J)
    (fun i hi => by omega)
  have eqn := he 0 (by omega)
  simp only [Nat.add_zero, Nat.sub_zero, pow_zero, one_mul] at eqn
  omega

private theorem quotient_jump {P u v : ℕ} (uv : u < v) (h : v%P ≤ u%P) : u/P < v/P := by
  by_contra! nope
  have hh := Nat.mul_le_mul_left P nope
  have eu := Nat.mod_add_div u P
  have ev := Nat.mod_add_div v P
  omega

/-- An inversion of the two affine residue keys costs a full dyadic period. -/
theorem block_residue_descent_height {x c J} (s : Segment x c J) {a b k : ℕ}
    (ab : a < b) (stop : b+k ≤ J)
    (desc : blockKey k (blockOffset c b k) ≤ blockKey k (blockOffset c a k)) :
    base^b * (base^k + blockKey k (blockOffset c b k)) ≤ gain^b*(x 0+59) := by
  rw [block_key_at s b k stop, block_key_at s a k (by omega)] at desc
  rw [block_key_at s b k stop]
  have jump := quotient_jump (segment_strict s ab (by omega)) desc
  have pos : 1 ≤ x b / base^k := (Nat.zero_le _).trans_lt jump
  have prod := Nat.mul_le_mul_left (base^k) pos
  rw [Nat.mul_one] at prod
  have decomp := Nat.mod_add_div (x b) (base^k)
  exact (Nat.mul_le_mul_left (base^b) (show base^k + x b % base^k ≤ x b by omega)).trans
    (s.envelope b (by omega))

/-- At least half of all ordered block pairs have a weakly descending residue key. -/
theorem ordered_pair_descent_count {α : Type*} (S : Finset α) (key : α → ℕ) :
    S.card^2 ≤ 2*((S ×ˢ S).filter (fun p => key p.2 ≤ key p.1)).card := by
  classical
  let A := S ×ˢ S
  let good := A.filter (fun p => key p.2 ≤ key p.1)
  let bad := A.filter (fun p => ¬ key p.2 ≤ key p.1)
  have le : bad.card ≤ good.card := by
    apply Finset.card_le_card_of_injOn (fun p : α × α => p.swap)
    · rintro ⟨u,v⟩ h
      have hu := Finset.mem_filter.mp h
      obtain ⟨uin,vin⟩ := Finset.mem_product.mp hu.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨vin,uin⟩, le_of_lt (lt_of_not_ge hu.2)⟩
    · exact (Equiv.prodComm α α).injective.injOn
  have split : good.card + bad.card = S.card^2 := by
    simpa only [good,bad,A,Finset.card_product,pow_two] using
      (Finset.card_filter_add_card_filter_not (s := A) (fun p => key p.2 ≤ key p.1))
  change S.card^2 ≤ 2*good.card
  omega


/-- A small representative projects injectively into the shorter set of allowed prefixes. -/
theorem small_height_path_count (S : Finset (Fin 27 → Bool)) {t J : ℕ} (ht : t ≤ J) :
    Nat.card {r : Fin (2^(J*27)) //
      (∀ i, parityBlocks J r i ∈ S) ∧ r.val < 2^(t*27)} ≤ S.card^t := by
  let Y := {v : Fin (2^(t*27)) // ∀ i, parityBlocks t v i ∈ S}
  let f : {r : Fin (2^(J*27)) //
      (∀ i, parityBlocks J r i ∈ S) ∧ r.val < 2^(t*27)} → Y :=
    fun r => ⟨⟨r.1.val,r.2.2⟩, fun i => r.2.1 ⟨i.val,i.isLt.trans_le ht⟩⟩
  rw [← aligned_residue_count S t]
  apply Nat.card_le_card_of_injective f
  intro a b eqn
  exact Subtype.ext (Fin.ext (congrArg (fun z : Y => z.1.val) eqn))

def descentCount (key : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => descentCount key i + if key (i+1) ≤ key i then 1 else 0

theorem cumulative_descent_height {x c J} (s : Segment x c J) {t k : ℕ}
    (p : ℕ → ℕ) (inc : StrictMono p) (stop : p t+k ≤ J) :
    let K := fun i => blockKey k (blockOffset c (p i) k)
    base^(p t)*(base^k*descentCount K t + K t) ≤ gain^(p t)*(x 0+59) := by
  intro K
  let P := base^k
  have room (i : ℕ) (hi : i ≤ t) : p i+k ≤ J :=
    (Nat.add_le_add_right (inc.monotone hi) k).trans stop
  have key (i : ℕ) (hi : i ≤ t) : K i = x (p i)%P := block_key_at s _ _ (room i hi)
  have bound (i : ℕ) : i ≤ t → descentCount K i ≤ x (p i)/P := by
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have old := ih (by omega)
      have lim := room (i+1) hi
      have grow := segment_strict s (inc (Nat.lt_succ_self i)) (show p (i+1) ≤ J by omega)
      rw [descentCount]
      split_ifs with down
      · rw [key (i+1) hi, key i (by omega)] at down
        exact Nat.succ_le_of_lt (old.trans_lt (quotient_jump grow down))
      · rw [Nat.add_zero]
        exact old.trans (Nat.div_le_div_right grow.le)
  have mul := Nat.mul_le_mul_left P (bound t le_rfl)
  have decomp := Nat.mod_add_div (x (p t)) P
  rw [key t le_rfl]
  exact (Nat.mul_le_mul_left (base^(p t))
    (show P*descentCount K t + x (p t)%P ≤ x (p t) by omega)).trans (s.envelope _ (by omega))

theorem swapped_blocks_force_height {x y c d : ℕ → ℕ} {k : ℕ} (hk : 0 < k)
    (sx : Segment x c (k+k)) (sy : Segment y d (k+k))
    (left : blockOffset c 0 k = blockOffset d k k)
    (right : blockOffset c k k = blockOffset d 0 k) :
    base^k*base^k ≤ gain^k*(x 0+59) ∨ base^k*base^k ≤ gain^k*(y 0+59) := by
  by_cases down : blockKey k (blockOffset c k k) ≤ blockKey k (blockOffset c 0 k)
  · exact Or.inl ((Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans
      (block_residue_descent_height sx hk le_rfl down))
  · have up := (lt_of_not_ge down).le
    rw [left, right] at up
    exact Or.inr ((Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans
      (block_residue_descent_height sy hk le_rfl up))

noncomputable def tileAlphabet : Finset (Fin 27 → Bool) :=
  Finset.univ.filter (fun b => alphabetWord (List.ofFn b) = true)

private theorem block_source_spelling {J : ℕ} (r : Fin (2^(J*27))) (i : Fin J) :
    sourceWord (tileSource r.val i.val) = List.ofFn (parityBlocks J r i) := by
  have comp (a b n : ℕ) : trajectory (a+b) n = trajectory b (trajectory a n) := by
    induction b with
    | zero => rfl
    | succ b ih => exact congrArg T ih
  apply List.ext_getElem (by simp [sourceWord])
  intro q h₁ h₂
  simp only [sourceWord, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  change bit q (trajectory (27*i.val) r.val) = bit (q+27*i.val) r.val
  rw [bit, bit, Nat.add_comm q, comp]

theorem small_survivor_count {t J : ℕ} (ht : t ≤ J) :
    Nat.card {r : Fin (2^(J*27)) // Survives r.val J ∧ r.val < 2^(t*27)} ≤ tileAlphabet.card^t := by
  let Y := {r : Fin (2^(J*27)) //
    (∀ i, parityBlocks J r i ∈ tileAlphabet) ∧ r.val < 2^(t*27)}
  let f : {r : Fin (2^(J*27)) // Survives r.val J ∧ r.val < 2^(t*27)} → Y :=
    fun r => ⟨r.1, fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (block_source_spelling r.1 i) ▸ (r.2.1.1 i.val i.isLt)⟩, r.2.2⟩
  exact (Nat.card_le_card_of_injective f fun a b eqn =>
    Subtype.ext (congrArg (fun z : Y => z.1) eqn)).trans (small_height_path_count tileAlphabet ht)

/-- A rational modular near-collision forces a positive multiple of the period. -/
theorem inhomogeneous_block_height {x c J} (s : Segment x c J) {a b k q d : ℕ}
    (ab : a < b) (stop : b+k ≤ J) (hq : 0 < q)
    (near : Nat.ModEq (base^k) (q*blockKey k (blockOffset c b k)+d)
      (q*blockKey k (blockOffset c a k))) :
    base^k ∣ q*(x b-x a)+d ∧ base^k ≤ q*(x b-x a)+d ∧
      base^k*base^b ≤ q*gain^b*(x 0+59)+d*base^b := by
  rw [block_key_at s b k stop, block_key_at s a k (by omega)] at near
  have ha := (Nat.mod_modEq (x a) (base^k)).mul_left q
  have hb := ((Nat.mod_modEq (x b) (base^k)).mul_left q).add_right d
  have dv := ((hb.symm.trans near).trans ha).symm.dvd'
  have lt := segment_strict s ab (show b ≤ J by omega)
  have expanded := congrArg (q*·) (show x b = x a + (x b-x a) by omega)
  simp only [Nat.mul_add] at expanded
  have diff : q*x b+d-q*x a = q*(x b-x a)+d := by omega
  rw [diff] at dv
  have positive := Nat.add_pos_left (Nat.mul_pos hq (Nat.sub_pos_of_lt lt)) d
  have lower := Nat.le_of_dvd positive dv
  refine ⟨dv, lower, ?_⟩
  calc
    base^k*base^b ≤ (q*(x b-x a)+d)*base^b := Nat.mul_le_mul_right _ lower
    _ ≤ (q*x b+d)*base^b := Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.mul_le_mul_left q (Nat.sub_le _ _)) d)
    _ = q*(base^b*x b)+d*base^b := by ring
    _ ≤ q*(gain^b*(x 0+59))+d*base^b := Nat.add_le_add_right
      (Nat.mul_le_mul_left q (s.envelope b (by omega))) _
    _ = _ := by ring

theorem five_block_q4_height {x c J} (s : Segment x c J) (stop : 8 ≤ J)
    (near : Nat.ModEq (base^5) (4*blockKey 5 (blockOffset c 3 5)+
      2415853351509711620781544917942017226752) (4*blockKey 5 (blockOffset c 1 5))) :
    427650759096604329621590691409626867468 ≤ x 0 := by
  have h := (inhomogeneous_block_height s (k := 5) (by decide : 1 < 3) stop (by decide : 0 < 4) near).2.2
  norm_num [base,gain] at h
  omega

end Collatz.Wave6.TileSpacing

/-! ## Kernel replay of the numerical witnesses -/

namespace Collatz.Wave6.Eight

open Collatz.Wave5.TileHeight
open Collatz.Wave1.AdelicSpectral
open Collatz.Wave4.RewritingAndTiles.Tiles (window_geometry prefix_window_iff rate)
open Collatz.Wave6.TileSpacing (blockKey block_key_at)

/-- An executable test for the first ordinary hit at exactly the supplied time. -/
def firstAt : ℕ → ℕ → Bool
  | 0, n => n == 1
  | k+1, n => n != 1 && firstAt k (Collatz.step n)

private theorem firstAt_sound {k n : ℕ} (ok : firstAt k n = true) :
    Collatz.iter k n = 1 ∧ ∀ j < k, Collatz.iter j n ≠ 1 := by
  induction k generalizing n with
  | zero => simpa [firstAt, Collatz.iter] using ok
  | succ k ih =>
    obtain ⟨ne,tail⟩ : n ≠ 1 ∧ firstAt k (Collatz.step n) = true := by simpa [firstAt] using ok
    obtain ⟨hit,early⟩ := ih tail
    refine ⟨hit, ?_⟩
    intro j hj
    cases j with
    | zero => exact ne
    | succ t => exact early t (by omega)

/-- Construct the common sharp-window parameter at the terminal lower endpoint. -/
private theorem certify {n J : ℕ}
    (h : ∀ i : Fin J, let x := tileSource n i
      alphabetWord (sourceWord x) = true ∧
      base * tileSource n (i.val+1) = gain*x + offset 27 x ∧
      4147566280 ≤ offset 27 x ∧ offset 27 x ≤ 14836183480) : Survives n J := by
  let x := tileSource n
  let c := fun i => offset 27 (x i)
  have eqn (i : ℕ) (hi : i < J) : base*x (i+1) = gain*x i+c i := (h ⟨i,hi⟩).2.1
  refine ⟨fun i hi => (h ⟨i,hi⟩).1, fun i hi => ⟨_, (eqn i hi).symm⟩, ?_, ?_⟩
  · intro i hi
    change Nat.ModEq 243 (base*x (i+1)) (c i)
    rw [eqn i hi]
    have hz : Nat.ModEq 243 (gain*x i) 0 :=
      (dvd_mul_of_dvd_left (by decide : 243 ∣ gain) _).modEq_zero_nat
    simpa using hz.add (Nat.ModEq.refl (c i))
  · have lo (i : ℕ) (hi : i < J) : 253202761*sharpLo ≤ c i := by
      rw [show 253202761*sharpLo = 4147566280 by norm_num [sharpLo]]
      exact_mod_cast (h ⟨i,hi⟩).2.2.1
    have hi (i : ℕ) (hj : i < J) : (c i : ℝ) ≤ 253202761*sharpHi := by
      rw [show 253202761*sharpHi = 14836183480 by norm_num [sharpHi]]
      exact_mod_cast (h ⟨i,hj⟩).2.2.2
    refine ⟨((x J : ℝ)+sharpLo)/rate^J, (prefix_window_iff x c J eqn lo hi).mpr ?_⟩
    rw [(window_geometry sharpLo sharpHi J (x J)).1]
    exact ⟨le_rfl, div_le_div_of_nonneg_right (add_le_add_right (by norm_num [sharpLo,sharpHi]) _)
      (by positivity [show 0 < rate by norm_num [rate]])⟩

def seed : ℕ := 485977965229965824089369059987345297272

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem eight_tile_witness :
    2^128 < seed ∧ seed < 2^129 ∧ Survives seed 8 ∧
    tileSource seed 8 = 2342060958274374821336223188880499808453261 :=
  ⟨by decide, by decide, certify (by decide), by decide⟩

set_option maxRecDepth 15000 in
theorem fails_ninth : ¬ Survives seed 9 := by
  intro h
  exact (by decide : alphabetWord (sourceWord (tileSource seed 8)) ≠ true) (h.1 8 (by decide))

set_option maxRecDepth 15000 in
theorem first_raw_hit : Collatz.iter 1310 seed = 1 ∧ ∀ j < 1310, Collatz.iter j seed ≠ 1 :=
  firstAt_sound (by decide +kernel)

/-- The modular key of the natural orbit's next k tiles at position a. -/
noncomputable def sourceKey (n a k : ℕ) : ℕ :=
  blockKey k (blockOffset (fun i => offset 27 (tileSource n i)) a k)

private theorem source_key {n J : ℕ} (hp : 0 < n) (surv : Survives n J)
    (a k : ℕ) (stop : a+k ≤ J) : sourceKey n a k = tileSource n a % base^k :=
  block_key_at (survivor_segment hp surv) a k stop

set_option maxRecDepth 12000 in
theorem seven_key_descent :
    sourceKey sevenSeed 1 4 = 291840913987555330930263163396920 ∧
    sourceKey sevenSeed 2 4 = 209329252544247271973874514125624 := by
  have s := seven_tile_witness.2.2.1
  rw [source_key (by decide) s 1 4 (by decide), source_key (by decide) s 2 4 (by decide)]
  decide

set_option maxRecDepth 12000 in
theorem eight_key_near_collision :
    sourceKey seed 1 5 < sourceKey seed 3 5 ∧
    4 * sourceKey seed 3 5 + 2415853351509711620781544917942017226752 =
      4 * sourceKey seed 1 5 + base^5 := by
  have s := eight_tile_witness.2.2.1
  rw [source_key (by decide) s 1 5 (by decide), source_key (by decide) s 3 5 (by decide)]
  decide

end Collatz.Wave6.Eight

/-! ## Public theorem audit -/

#print axioms Collatz.Wave6.Stateful.binary_extension_ties
#print axioms Collatz.Wave6.Stateful.all_state_action_ties
#print axioms Collatz.Wave6.Stateful.strict_tag_requires_binary_drop
#print axioms Collatz.Wave6.Stateful.return_rank_weak
#print axioms Collatz.Wave6.Stateful.return_rank_strict_inside
#print axioms Collatz.Wave6.Stateful.rank_control_margins
#print axioms Collatz.Wave6.Stateful.arbitrary_terminal_readout
#print axioms Collatz.Wave6.Stateful.captured_strict
#print axioms Collatz.Wave6.Stateful.captured_return_drop
#print axioms Collatz.Wave6.ConeGuard.cone_hits
#print axioms Collatz.Wave6.ConeGuard.cone_full_acc
#print axioms Collatz.Wave6.ConeGuard.cone_restored_terminates
#print axioms Collatz.Wave6.ConeGuard.odd_unit_restorations
#print axioms Collatz.Wave6.ConeGuard.cone_strict_extension
#print axioms Collatz.Wave6.PrefixGuard.marked_prefix_tag
#print axioms Collatz.Wave6.PrefixGuard.prefix_score_strict
#print axioms Collatz.Wave6.PrefixGuard.combined_terminates
#print axioms Collatz.Wave6.PrefixGuard.marked_binary_interval
#print axioms Collatz.Wave6.PrefixGuard.combined_strict_extension
#print axioms Collatz.Wave6.Frontier.residual_plateau
#print axioms Collatz.Wave6.Frontier.conjecture_iff_residual_firings
#print axioms Collatz.Wave6.TileSpacing.block_key_at
#print axioms Collatz.Wave6.TileSpacing.block_residue_descent_height
#print axioms Collatz.Wave6.TileSpacing.ordered_pair_descent_count
#print axioms Collatz.Wave6.TileSpacing.small_height_path_count
#print axioms Collatz.Wave6.TileSpacing.cumulative_descent_height
#print axioms Collatz.Wave6.TileSpacing.swapped_blocks_force_height
#print axioms Collatz.Wave6.TileSpacing.small_survivor_count
#print axioms Collatz.Wave6.TileSpacing.inhomogeneous_block_height
#print axioms Collatz.Wave6.TileSpacing.five_block_q4_height
#print axioms Collatz.Wave6.Eight.eight_tile_witness
#print axioms Collatz.Wave6.Eight.fails_ninth
#print axioms Collatz.Wave6.Eight.first_raw_hit
#print axioms Collatz.Wave6.Eight.seven_key_descent
#print axioms Collatz.Wave6.Eight.eight_key_near_collision
