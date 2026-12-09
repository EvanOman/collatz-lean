import Collatz.Wave3.AperiodicEscape
import Collatz.Wave3.Wave3RedTeam
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace Collatz.Wave4.RewritingAndTiles.Tiles

open Collatz.Wave3.AperiodicEscape

noncomputable def rate : ℝ := 387420489 / 134217728

def window (lo hi : ℝ) (j x : ℕ) : Set ℝ :=
  {α | lo ≤ α*rate^j-x ∧ α*rate^j-x ≤ hi}

/-- A synchronized transition, even tested with the wider window, has only
one possible endpoint. Different increments at a source are excluded by
using the offset of its unique admissible tile. -/
theorem linked_child_unique {x c y y' : ℕ} {z z' : ℝ}
    (hb : 134217728 ∣ 387420489*x+c) (hlo : 4147566280 ≤ c) (hhi : c ≤ 14836183480)
    (ha : 16 ≤ z-x ∧ z-x ≤ 59) (ha' : 16 ≤ z'-x ∧ z'-x ≤ 59)
    (hb₁ : 16 ≤ rate*z-y ∧ rate*z-y ≤ 59) (hb₂ : 16 ≤ rate*z'-y' ∧ rate*z'-y' ≤ 59)
    (hm : Nat.ModEq 243 (134217728*y) c) (hm' : Nat.ModEq 243 (134217728*y') c) :
    y = y' := by
  have h := tile_synchronization_mod_243 hb hlo hhi ha hb₁ hm
  have h' := tile_synchronization_mod_243 hb hlo hhi ha' hb₂ hm'
  omega

/-- For sharp offset bounds, the whole child interval survives intersection
with its parent. This is valid at every depth. -/
theorem child_window_subset {lo hi : ℝ} {j x y c : ℕ}
    (step : 134217728*y = 387420489*x+c)
    (hl : 253202761*lo ≤ c) (hu : (c : ℝ) ≤ 253202761*hi) :
    window lo hi (j+1) y ⊆ window lo hi j x := by
  have h : (134217728 : ℝ)*y = 387420489*x+c := by exact_mod_cast step
  intro α ha
  change lo ≤ α*rate^(j+1)-y ∧ α*rate^(j+1)-y ≤ hi at ha
  change lo ≤ α*rate^j-x ∧ α*rate^j-x ≤ hi
  rw [pow_succ, ← mul_assoc] at ha
  set t := α*rate^j
  change lo ≤ t*rate-y ∧ t*rate-y ≤ hi at ha
  rcases ha with ⟨h₁,h₂⟩
  dsimp [rate] at h₁ h₂
  constructor <;> linarith

/-- Intersecting all windows in a legal finite path retains the complete
terminal window, with no multiplicative-independence assumption. -/
theorem prefix_window_iff {lo hi α : ℝ} (x c : ℕ → ℕ) (N : ℕ)
    (steps : ∀ j < N, 134217728*x (j+1) = 387420489*x j+c j)
    (lower : ∀ j < N, 253202761*lo ≤ c j)
    (upper : ∀ j < N, (c j : ℝ) ≤ 253202761*hi) :
    (∀ j ≤ N, α ∈ window lo hi j (x j)) ↔ α ∈ window lo hi N (x N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    refine ⟨fun h => h _ le_rfl, ?_⟩
    intro h j hj
    rcases lt_or_eq_of_le hj with hj | rfl
    · have hp := child_window_subset (j := n) (steps n (by omega))
        (lower n (by omega)) (upper n (by omega)) h
      exact (ih (fun i hi => steps i (by omega)) (fun i hi => lower i (by omega))
        (fun i hi => upper i (by omega))).mpr hp j (by omega)
    · exact h

theorem window_geometry (lo hi : ℝ) (j x : ℕ) :
    window lo hi j x = Set.Icc (((x : ℝ)+lo)/rate^j) (((x : ℝ)+hi)/rate^j) ∧
    ((x : ℝ)+hi)/rate^j-((x : ℝ)+lo)/rate^j = (hi-lo)/rate^j := by
  have hr : 0 < rate^j := pow_pos (by norm_num [rate]) _
  constructor
  · ext α
    change (lo ≤ α*rate^j-x ∧ α*rate^j-x ≤ hi) ↔
      ((x : ℝ)+lo)/rate^j ≤ α ∧ α ≤ ((x : ℝ)+hi)/rate^j
    rw [div_le_iff₀ hr, le_div_iff₀ hr]
    constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
  · rw [← sub_div]
    ring

/-- Natural sources, their admissibility predicate and a single-valued offset
function. These may specialize to any chosen subset of the tile residues. -/
def LinkedPath (legal : ℕ → Prop) (offset : ℕ → ℕ) (x : ℕ → ℕ) (α : ℝ) : Prop :=
  (∀ j, legal (x j)) ∧
  (∀ j, 134217728 ∣ 387420489*x j+offset (x j)) ∧
  (∀ j, Nat.ModEq 243 (134217728*x (j+1)) (offset (x j))) ∧
  ∀ j, α ∈ window 16 59 j (x j)

private theorem linked_step {legal offset x α} (h : LinkedPath legal offset x α)
    (bounds : ∀ n, legal n → 4147566280 ≤ offset n ∧ offset n ≤ 14836183480) (j : ℕ) :
    134217728*x (j+1) = 387420489*x j+offset (x j) := by
  apply (tile_path_iff_real_window x (fun j => offset (x j)) (fun i =>
    bounds _ (h.1 i))).mpr ⟨h.2.1,h.2.2.1,α,h.2.2.2⟩ j

/-- Two infinite real shadows of the same eligible natural seed coincide. -/
theorem linked_shadow_unique {legal offset x y α β}
    (bounds : ∀ n, legal n → 4147566280 ≤ offset n ∧ offset n ≤ 14836183480)
    (h : LinkedPath legal offset x α) (h' : LinkedPath legal offset y β) (h₀ : x 0 = y 0) :
    α = β := by
  have same (j : ℕ) : x j = y j := by
    induction j with
    | zero => exact h₀
    | succ j ih =>
      have h₁ := linked_step h bounds j
      have h₂ := linked_step h' bounds j
      rw [ih] at h₁
      omega
  have uniq (a b : ℝ) (bound : ∀ j : ℕ, (b-a)*rate^j ≤ 43) : b ≤ a := by
    by_contra! hh
    have pos : 0 < b-a := by linarith
    obtain ⟨j,hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num [rate] : 1 < rate)
      ).eventually_gt_atTop (43/(b-a))).exists
    have := (div_lt_iff₀ pos).mp hj
    linarith [bound j, mul_comm (rate^j) (b-a)]
  apply le_antisymm
  all_goals
    apply uniq
    intro j
    have ha := h.2.2.2 j
    have hb := h'.2.2.2 j
    rw [same j] at ha
    change 16 ≤ α*rate^j-y j ∧ α*rate^j-y j ≤ 59 at ha
    change 16 ≤ β*rate^j-y j ∧ β*rate^j-y j ≤ 59 at hb
    rw [sub_mul]
    linarith [ha.1, ha.2, hb.1, hb.2]

theorem linked_survivors_countable (legal : ℕ → Prop) (offset : ℕ → ℕ)
    (bounds : ∀ n, legal n → 4147566280 ≤ offset n ∧ offset n ≤ 14836183480) :
    {α : ℝ | ∃ x, LinkedPath legal offset x α}.Countable := by
  classical
  let S := {α : ℝ | ∃ x, LinkedPath legal offset x α}
  let path (a : S) : ℕ → ℕ := Classical.choose a.property
  have ok (a : S) : LinkedPath legal offset (path a) a.val := Classical.choose_spec a.property
  apply Set.countable_iff_exists_injective.mpr
  refine ⟨fun a : S => path a 0, ?_⟩
  intro a b hab
  exact Subtype.ext (linked_shadow_unique bounds (ok a) (ok b) hab)

theorem linked_survivors_dimH (legal : ℕ → Prop) (offset : ℕ → ℕ)
    (bounds : ∀ n, legal n → 4147566280 ≤ offset n ∧ offset n ≤ 14836183480) :
    dimH {α : ℝ | ∃ x, LinkedPath legal offset x α} = 0 :=
  (linked_survivors_countable legal offset bounds).dimH_zero

/-- A minimum spacing of 64 for eligible integers gives at least 21 between
distinct infinite real shadows, even for the wider window [16,59]. -/
theorem linked_survivors_gap {legal offset x y α β}
    (bounds : ∀ n, legal n → 4147566280 ≤ offset n ∧ offset n ≤ 14836183480)
    (spacing : ∀ n m, legal n → legal m → n < m → n+64 ≤ m)
    (h : LinkedPath legal offset x α) (h' : LinkedPath legal offset y β) (hne : α ≠ β) :
    21 ≤ |α-β| := by
  have neq : x 0 ≠ y 0 := fun he => hne (linked_shadow_unique bounds h h' he)
  have ha := h.2.2.2 0
  have hb := h'.2.2.2 0
  simp [window] at ha hb
  rcases lt_or_gt_of_ne neq with hl | hr
  · have gap : (x 0 : ℝ)+64 ≤ y 0 := by
      exact_mod_cast spacing _ _ (h.1 0) (h'.1 0) hl
    linarith [neg_le_abs (α-β)]
  · have gap : (y 0 : ℝ)+64 ≤ x 0 := by
      exact_mod_cast spacing _ _ (h'.1 0) (h.1 0) hr
    linarith [le_abs_self (α-β)]

/-- The chronological parity word read in aligned 27-bit blocks. -/
def parityBlocks (j : ℕ) (r : Fin (2^(j*27))) (i : Fin j) (b : Fin 27) : Bool :=
  Collatz.Wave1.AdelicSpectral.Q (j*27) r (finProdFinEquiv (i,b))

/-- Every ordered word of admissible tiles gives one residue per dyadic
period. This applies to any finite parity alphabet at every finite depth. -/
theorem aligned_residue_count (tiles : Finset (Fin 27 → Bool)) (j : ℕ) :
    Nat.card {r : Fin (2^(j*27)) // ∀ i, parityBlocks j r i ∈ tiles} = tiles.card^j := by
  classical
  have bp := Collatz.Wave1.AdelicSpectral.ParityBijection (j*27)
  have bij : Function.Bijective (parityBlocks j) := by
    constructor
    · intro u v eqn
      apply bp.1
      funext k
      obtain ⟨⟨i,b⟩,rfl⟩ := finProdFinEquiv.surjective k
      exact congrFun (congrFun eqn i) b
    · intro w
      obtain ⟨u,hu⟩ := bp.2 (fun k => w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      refine ⟨u, ?_⟩
      funext i b
      simpa [parityBlocks] using congrFun hu (finProdFinEquiv (i,b))
  let e := Equiv.ofBijective (parityBlocks j) bij
  let g : {r : Fin (2^(j*27)) // ∀ i, parityBlocks j r i ∈ tiles} ≃ (Fin j → ↥tiles) :=
    { toFun := fun r i => ⟨parityBlocks j r.val i, r.property i⟩
      invFun := fun w => ⟨e.symm (fun i => (w i).val), fun i => by
        change e (e.symm (fun i => (w i).val)) i ∈ tiles
        rw [e.apply_symm_apply]
        exact (w i).property⟩
      left_inv := fun r => Subtype.ext (e.symm_apply_apply r.val)
      right_inv := fun w => by
        funext i
        apply Subtype.ext
        exact congrFun (e.apply_symm_apply (fun i => (w i).val)) i }
  simpa [Nat.card_eq_fintype_card] using Nat.card_congr g

#print axioms linked_child_unique
#print axioms child_window_subset
#print axioms prefix_window_iff
#print axioms window_geometry
#print axioms linked_shadow_unique
#print axioms linked_survivors_countable
#print axioms linked_survivors_dimH
#print axioms linked_survivors_gap
#print axioms aligned_residue_count

end Collatz.Wave4.RewritingAndTiles.Tiles

namespace Collatz.Wave4.RewritingAndTiles.Relative

open Collatz.Wave2.Rewriting
open Collatz.Wave2.Rewriting.Digit
open Collatz.Wave3.RedTeam.Rewriting

/-- Relative termination over any well-founded partial order, paired with
a terminating complement on the actual well-formed word language. -/
theorem conjecture_of_relative_rank {α : Type*} [PartialOrder α] [WellFoundedLT α]
    (M : Word → α) (rest : Word → Word → Prop) (wf : WellFounded (fun v u => rest u v))
    (weak : ∀ {u v}, Rewrite u v → M v ≤ M u)
    (split : ∀ {u v}, Rewrite u v → rest u v ∨ M v < M u) : Collatz.Conjecture := by
  apply mixed_termination_iff_conjecture.mp
  let key (u : Word) := (M u, u)
  let first : WellFoundedRelation α := ⟨(· < ·), wellFounded_lt⟩
  let second : WellFoundedRelation Word := ⟨fun v u => rest u v, wf⟩
  apply WellFounded.apply
  apply Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (fun v u => rest u v)) key) _
    (InvImage.wf key (Prod.lex first second).wf)
  intro v u h
  change Prod.Lex (· < ·) (fun b a => rest a b) (M v, v) (M u, u)
  rcases split h with hr | hl
  · rcases (weak h).lt_or_eq with hl | he
    · exact Prod.Lex.left _ _ hl
    · rw [he]; exact Prod.Lex.right _ hr
  · exact Prod.Lex.left _ _ hl

theorem conjecture_of_relative_f2 {α : Type*} [PartialOrder α] [WellFoundedLT α] (M : Word → α)
    (weak : ∀ {u v}, Rewrite u v → M v ≤ M u)
    (strict : ∀ {u v}, F2Step u v → M v < M u) : Collatz.Conjecture :=
  conjecture_of_relative_rank M (SelectedRewrite tenSwaps) ten_terminates (fun h => weak h)
    (fun h => (full_step_split h).imp id (fun f => strict f))

#print axioms conjecture_of_relative_rank
#print axioms conjecture_of_relative_f2

/-- YAH, Example 5. Read least-significant digits first, starting at the right marker. -/
private def digitMap : Digit → Nat × Nat → Nat × Nat
  | bin i, (x,y) => if i = 0 then (x+y,x) else (x+3*y+1,3*x+4*y+1)
  | ter j, (x,y) => if j = 0 then (7*x+2*y+2,2*x+5*y+1)
    else if j = 1 then (2*x+y+1,x+y) else (2*x+2*y,2*x+4*y+2)

private def readY : Word → Nat × Nat → Nat
  | [], (x,y) => x + 5*y
  | d :: w, p => readY w (digitMap d p)

def yahScore (w : Word) := readY w (1,1)

private theorem read_strict (w : Word) (a b : Nat × Nat)
    (hx : b.1 < a.1) (hy : b.2 ≤ a.2) : readY w b < readY w a := by
  induction w generalizing a b with
  | nil => simp [readY]; omega
  | cons d w ih =>
    apply ih <;> cases d with
    | bin i => fin_cases i <;> simp [digitMap] <;> omega
    | ter j => fin_cases j <;> simp [digitMap] <;> omega

def exceptF1 (i : Fin 2) (j : Fin 3) := !(i == 0 && j == 1)

private theorem convert_yah {u v : Word} (h : SelectedConvert exceptF1 u v)
    (p : Nat × Nat) : readY v p < readY u p := by
  induction h generalizing p with
  | swap i j w hon =>
    simp only [readY]
    apply read_strict w <;> fin_cases i <;> fin_cases j <;>
      simp [exceptF1, digitMap, lowBit, carry] at * <;> omega
  | leading j =>
    fin_cases j <;> simp [readY, digitMap, lead] <;> omega
  | outer d _ ih => exact ih _

/-- The published two-coordinate affine matrix strictly orients ten repository rules. -/
theorem yah_ten_strict {u v : Word} (h : SelectedRewrite exceptF1 u v) :
    yahScore v < yahScore u := by
  cases h with
  | convert h => exact convert_yah h _
  | even => exact read_strict v (digitMap (bin 0) (1,1)) (1,1) (by decide) (by decide)
  | odd w => exact read_strict w (digitMap (bin 1) (1,1)) (digitMap (ter 2) (1,1)) (by decide) (by decide)

theorem yah_ten_terminates : WellFounded (fun v u => SelectedRewrite exceptF1 u v) :=
  Subrelation.wf (fun h => yah_ten_strict h) (measure yahScore).wf

#print axioms yah_ten_strict
#print axioms yah_ten_terminates

end Collatz.Wave4.RewritingAndTiles.Relative

namespace Collatz.Wave4.RewritingAndTiles.Matrices

open Collatz.Wave2.Rewriting
open Collatz.Wave2.Rewriting.Digit
open Collatz.Wave3.RedTeam.Rewriting (Interpretation)

/-- Tags 2 through 7 are the swaps in binary/ternary lexicographic order;
8 through 10 are the leading rules. -/
inductive TaggedConvert : Nat → Word → Word → Prop where
  | swap (i j w) : TaggedConvert (2 + 3*i.val + j.val) (ter j :: bin i :: w)
      (bin (lowBit i j) :: ter (carry i j) :: w)
  | leading (j) : TaggedConvert (8+j.val) [ter j] (lead j)
  | outer (d) {k u v} : TaggedConvert k u v → TaggedConvert k (d::u) (d::v)

inductive TaggedStep : Nat → Word → Word → Prop where
  | even (w) : TaggedStep 0 (bin 0::w) w
  | odd (w) : TaggedStep 1 (bin 1::w) (ter 2::w)
  | convert {k u v} : TaggedConvert k u v → TaggedStep k u v

theorem rewrite_iff_tagged {u v} : Rewrite u v ↔ ∃ k, TaggedStep k u v := by
  constructor
  · intro h
    cases h with
    | even => exact ⟨_,.even _⟩
    | odd => exact ⟨_,.odd _⟩
    | convert c =>
      suffices hc : ∃ k, TaggedConvert k u v by
        obtain ⟨k,hk⟩ := hc
        exact ⟨k,.convert hk⟩
      induction c with
      | swap i j w => exact ⟨_,.swap i j w⟩
      | leading j => exact ⟨_,.leading j⟩
      | outer d _ ih => obtain ⟨k,hk⟩ := ih; exact ⟨k,.outer d hk⟩
  · rintro ⟨k,h⟩
    cases h with
    | even => exact .even _
    | odd => exact .odd _
    | convert c =>
      apply Rewrite.convert
      induction c with
      | swap i j w => exact .swap i j w
      | leading j => exact .leading j
      | outer d _ ih => exact .outer d ih

/-- Delete all occurrences of the indicated rule, in every permissible context. -/
def Except (skipTag : Nat) (u v : Word) := ∃ k, k ≠ skipTag ∧ TaggedStep k u v

private def push (I : Interpretation n) (d : Digit) (s : Nat × Fin n) :=
  (I.mult d * s.1 + I.cost s.2 d, I.color d)

private def run (I : Interpretation n) : Word → Nat × Fin n → Nat × Fin n
  | [], s => s
  | d :: w, s => push I d (run I w s)

def score (I : Interpretation n) (w : Word) := (run I w (0,I.start)).1

private def slope (I : Interpretation n) : Word → Nat
  | [] => 1
  | d::w => I.mult d * slope I w

private theorem run_offset (I : Interpretation n) (w : Word) (x : Nat) (q : Fin n) :
    run I w (x,q) = (slope I w * x + (run I w (0,q)).1, (run I w (0,q)).2) := by
  induction w with
  | nil => simp [run,slope]
  | cons d w ih =>
    simp only [run,slope,ih,push]
    simp [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

private theorem run_append (I : Interpretation n) (a b : Word) (s : Nat × Fin n) :
    run I (a ++ b) s = run I a (run I b s) := by
  induction a with
  | nil => rfl
  | cons d w ih => exact congrArg (push I d) ih

private abbrev Test (I : Interpretation n) (a b : Word) (q : Fin n) :=
  slope I b ≤ slope I a ∧ (run I b (0,q)).1 < (run I a (0,q)).1

private abbrev Both (P : Word → Word → Prop) (a b : Word) :=
  P a b ∧ (∀ i : Fin 2, P (bin i::a) (bin i::b)) ∧
          (∀ j : Fin 3, P (ter j::a) (ter j::b))

private structure Cert (I : Interpretation n) (skipTag : Nat) : Prop where
  even : ∀ q, Test I [bin 0] [] q
  odd : ∀ q, Test I [bin 1] [ter 2] q
  swaps : ∀ (i : Fin 2) (j : Fin 3), 2+3*i.val+j.val ≠ skipTag → ∀ q, Both (fun a b => Test I a b q)
    [ter j, bin i] [bin (lowBit i j), ter (carry i j)]
  leads : ∀ (j : Fin 3), 8+j.val ≠ skipTag → Both (fun a b => score I b < score I a) [ter j] (lead j)

private theorem compare_context {I : Interpretation n} {a b} (h : ∀ q, Test I a b q) (w) :
    score I (b++w) < score I (a++w) := by
  let s := run I w (0,I.start)
  obtain ⟨hs,hc⟩ := h s.2
  simp only [score,run_append]
  change (run I b (s.1,s.2)).1 < (run I a (s.1,s.2)).1
  rw [run_offset I b, run_offset I a]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hs) hc

private theorem next_context {I : Interpretation n} {d : Digit} {u v : Word}
    (h : score I (d::v) < score I (d::u)) (e : Digit) :
    score I (e::d::v) < score I (e::d::u) := by
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h (I.positive e)) _

private theorem tagged_strict {I : Interpretation n} {skipTag k u v}
    (cert : Cert I skipTag) (hk : k ≠ skipTag) (h : TaggedStep k u v) :
    score I v < score I u := by
  cases h with
  | even => exact compare_context cert.even _
  | odd => exact compare_context cert.odd _
  | convert c =>
    suffices hc : score I v < score I u ∧ ∀ d, score I (d::v) < score I (d::u) from hc.1
    induction c with
    | swap i j w =>
      exact ⟨compare_context (fun q => (cert.swaps i j hk q).1) w, fun d => by
        cases d with
        | bin a => exact compare_context (fun q => (cert.swaps i j hk q).2.1 a) w
        | ter a => exact compare_context (fun q => (cert.swaps i j hk q).2.2 a) w⟩
    | leading j =>
      exact ⟨(cert.leads j hk).1, fun d => by
        cases d with
        | bin a => exact (cert.leads j hk).2.1 a
        | ter a => exact (cert.leads j hk).2.2 a⟩
    | outer d _ ih =>
      exact ⟨(ih hk).2 d, fun e => next_context ((ih hk).2 d) e⟩

private def row {α} (f t d0 d1 d2 : α) : Digit → α
  | bin i => if i = 0 then f else t
  | ter j => if j = 0 then d0 else if j = 1 then d1 else d2

/-- Three-dimensional homogeneous interpretation. Rule 3 is f1 → 0t. -/
def f1Matrix : Interpretation 2 where
  start := 1
  color := fun _ => 0
  mult := row 1 2 2 1 2
  cost := fun q => if q = 0 then row 1 4 9 1 3 else row 1 8 9 3 7
  positive := by rintro (i|j) <;> first
    | exact (by decide : ∀ i : Fin 2, 0 < row 1 2 2 1 2 (bin i)) i
    | exact (by decide : ∀ j : Fin 3, 0 < row 1 2 2 1 2 (ter j)) j

/-- Four-dimensional homogeneous interpretation. Rule 8 is L0 → Lt. -/
def l0Matrix : Interpretation 3 where
  start := 2
  color := row 0 0 1 0 0
  mult := fun _ => 2
  cost := fun q => if q = 0 then row 7 27 6 13 26 else if q = 1 then row 1 14 0 0 13
    else row 1 31 0 10 30
  positive := fun _ => by decide

private theorem f1_cert : Cert f1Matrix 3 := by constructor <;> decide
private theorem l0_cert : Cert l0Matrix 8 := by constructor <;> decide

theorem f1_deletion_strict {u v} (h : Except 3 u v) : score f1Matrix v < score f1Matrix u := by
  obtain ⟨_,hk,hs⟩ := h
  exact tagged_strict f1_cert hk hs

theorem l0_deletion_strict {u v} (h : Except 8 u v) : score l0Matrix v < score l0Matrix u := by
  obtain ⟨_,hk,hs⟩ := h
  exact tagged_strict l0_cert hk hs

theorem f1_deletion_terminates : WellFounded (fun v u => Except 3 u v) :=
  Subrelation.wf (fun h => f1_deletion_strict h) (measure (score f1Matrix)).wf

theorem l0_deletion_terminates : WellFounded (fun v u => Except 8 u v) :=
  Subrelation.wf (fun h => l0_deletion_strict h) (measure (score l0Matrix)).wf

private theorem recurrent {k : Nat} (wf : WellFounded (fun v u => Except k u v))
    (p : Nat → Word) (hp : ∀ i, Rewrite (p i) (p (i+1))) (N : Nat) :
    ∃ i ≥ N, TaggedStep k (p i) (p (i+1)) := by
  by_contra! h
  apply (wellFounded_iff_isEmpty_descending_chain.mp wf).false
  refine ⟨fun i => p (N+i), ?_⟩
  intro i
  obtain ⟨j,hj⟩ := rewrite_iff_tagged.mp (hp (N+i))
  exact ⟨j, fun he => h (N+i) (by omega) (he ▸ hj), hj⟩

theorem f1_and_l0_recur (p : Nat → Word) (hp : ∀ i, Rewrite (p i) (p (i+1))) (N : Nat) :
    (∃ i ≥ N, TaggedStep 3 (p i) (p (i+1))) ∧
    (∃ i ≥ N, TaggedStep 8 (p i) (p (i+1))) :=
  ⟨recurrent f1_deletion_terminates p hp N, recurrent l0_deletion_terminates p hp N⟩

#print axioms rewrite_iff_tagged
#print axioms f1_deletion_strict
#print axioms l0_deletion_strict
#print axioms f1_deletion_terminates
#print axioms l0_deletion_terminates
#print axioms f1_and_l0_recur

end Collatz.Wave4.RewritingAndTiles.Matrices

namespace Collatz.Wave4.RewritingAndTiles.Control

open Collatz.Wave2.Rewriting
open Collatz.Wave2.Rewriting.Digit
open Collatz.Wave3.RedTeam.Rewriting

/-- Concrete instruction together with both permissible contexts, in Lean's digit order. -/
inductive Command
  | even (w : Word)
  | odd (w : Word)
  | leadAt (j : Fin 3) (outside : Word)
  | swapAt (i : Fin 2) (j : Fin 3) (outside inside : Word)
  deriving DecidableEq, Inhabited

def source : Command → Word
  | .even w => bin 0 :: w
  | .odd w => bin 1 :: w
  | .leadAt j o => o ++ [ter j]
  | .swapAt i j o w => o ++ ter j :: bin i :: w

def target (oddDigit : Fin 3) : Command → Word
  | .even w => w
  | .odd w => ter oddDigit :: w
  | .leadAt j o => o ++ lead j
  | .swapAt i j o w => o ++ bin (lowBit i j) :: ter (carry i j) :: w

def ruleIndex : Command → Nat
  | .even _ => 0
  | .odd _ => 1
  | .swapAt i j _ _ => 2 + 3*i.val+j.val
  | .leadAt j _ => 8+j.val

private theorem ctx {u v} (h : Convert u v) (o : Word) : Convert (o++u) (o++v) := by
  induction o with
  | nil => exact h
  | cons d o ih => exact .outer d ih

theorem positive_command (c : Command) : Rewrite (source c) (target 2 c) := by
  cases c with
  | even => exact .even _
  | odd => exact .odd _
  | leadAt j o => exact .convert (ctx (.leading j) o)
  | swapAt i j o w => exact .convert (ctx (.swap i j w) o)

private theorem isF2 (c : Command) (h : ruleIndex c = 4) : F2Step (source c) (target 2 c) := by
  cases c with
  | swapAt i j o w =>
    simp [ruleIndex] at h
    have ei : i = 0 := Fin.ext (by have := j.isLt; omega)
    have ej : j = 2 := Fin.ext (by have := i.isLt; omega)
    subst i; subst j
    induction o with
    | nil => exact .swap _
    | cons d _ ih => exact .outer d ih
  | even => simp [ruleIndex] at h
  | odd => simp [ruleIndex] at h
  | leadAt => simp [ruleIndex] at h; omega

/-- Display a binary suffix in conventional (most significant first) order. -/
private def bits (s : String) : Word :=
  (s.toList.map (fun c => if c = 'f' then bin 0 else if c = 't' then bin 1 else
    if c = '0' then ter 0 else if c = '1' then ter 1 else ter 2)).reverse

def loop5 : List Command :=
  [.odd (bits "f"),
   .swapAt 0 1 [] [],
   .leadAt 0 (bits "t"),
   .odd (bits "t"),
   .swapAt 1 1 [] [],
   .leadAt 2 (bits "f"),
   .even (bits "ft")]

def loop17 : List Command :=
  [.odd (bits "fff"),
   .swapAt 0 1 [] (bits "ff"),
   .swapAt 0 0 (bits "t") (bits "f"),
   .swapAt 0 0 (bits "ft") [],
   .leadAt 0 (bits "fft"),
   .odd (bits "tff"),
   .swapAt 0 1 [] (bits "tf"),
   .swapAt 0 0 (bits "t") (bits "t"),
   .swapAt 1 0 (bits "ft") [],
   .leadAt 1 (bits "tft"),
   .odd (bits "fftf"),
   .swapAt 0 1 [] (bits "fft"),
   .swapAt 1 0 (bits "t") (bits "ff"),
   .swapAt 0 1 (bits "tt") (bits "f"),
   .swapAt 0 0 (bits "ttt") [],
   .leadAt 0 (bits "fttt"),
   .odd (bits "tftt"),
   .swapAt 1 1 [] (bits "tft"),
   .swapAt 1 2 (bits "f") (bits "tf"),
   .swapAt 0 2 (bits "tf") (bits "t"),
   .swapAt 1 1 (bits "ftf") [],
   .leadAt 2 (bits "fftf"),
   .even (bits "ftfft"),
   .odd (bits "ftff"),
   .swapAt 0 1 [] (bits "ftf"),
   .swapAt 0 0 (bits "t") (bits "ft"),
   .swapAt 1 0 (bits "ft") (bits "f"),
   .swapAt 0 1 (bits "tft") [],
   .leadAt 0 (bits "ttft"),
   .odd (bits "tttf"),
   .swapAt 0 1 [] (bits "ttt"),
   .swapAt 1 0 (bits "t") (bits "tt"),
   .swapAt 1 1 (bits "tt") (bits "t"),
   .swapAt 1 2 (bits "ftt") [],
   .leadAt 2 (bits "tftt"),
   .odd (bits "fttft"),
   .swapAt 1 1 [] (bits "fttf"),
   .swapAt 0 2 (bits "f") (bits "ftt"),
   .swapAt 1 1 (bits "ff") (bits "ft"),
   .swapAt 1 2 (bits "fff") (bits "f"),
   .swapAt 0 2 (bits "tfff") [],
   .leadAt 1 (bits "ftfff"),
   .even (bits "ffftff"),
   .even (bits "ffftf"),
   .even (bits "ffft")]

def histogram (cs : List Command) : List Nat :=
  (List.range 11).map (fun i => (cs.map ruleIndex).count i)

/-- The target of each instruction is the next source, including the last-to-first edge. -/
theorem signed_loops :
    value (source loop5[0]!) = 5 ∧ value (source loop17[0]!) = 17 ∧
    loop5.map (target 1) = (loop5.map source).rotate 1 ∧
    loop17.map (target 1) = (loop17.map source).rotate 1 ∧
    histogram loop5 = [1,2,0,1,0,0,1,0,1,0,1] ∧
    histogram loop17 = [4,7,5,7,3,4,5,3,3,2,2] := by decide

/-- On the control loop the total signed odd-digit penalty must pay for every
positive-system margin. In the sum only the seven odd boundary commands can contribute. -/
theorem control_margin_budget (M : Word → ℤ) (margin : Command → ℤ)
    (h : ∀ c ∈ loop17, margin c ≤ M (source c) - M (target 2 c)) :
    (loop17.map margin).sum ≤
      (loop17.map (fun c => M (target 1 c) - M (target 2 c))).sum := by
  have eqsum : (loop17.map (fun c => M (target 1 c))).sum =
      (loop17.map (fun c => M (source c))).sum := by
    change (loop17.map (M ∘ target 1)).sum = (loop17.map (M ∘ source)).sum
    rw [← List.map_map, ← List.map_map, signed_loops.2.2.2.1]
    exact ((List.rotate_perm _ _).map M).sum_eq
  have aux (cs : List Command) (hh : ∀ c ∈ cs, margin c ≤ M (source c) - M (target 2 c)) :
      (cs.map margin).sum + (cs.map (fun c => M (target 1 c))).sum ≤
      (cs.map (fun c => M (target 1 c) - M (target 2 c))).sum +
      (cs.map (fun c => M (source c))).sum := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have hc := hh c (by simp)
      have hs := ih (fun d hd => hh d (by simp [hd]))
      simp only [List.map_cons, List.sum_cons]
      omega
  have result := aux loop17 h
  omega

/-- All weak/strict inequalities are evaluated on the positive system. The signed
comparison is a sum of seven differences between the two odd boundary outputs. -/
theorem f2_forces_three_units (M : Word → ℤ)
    (weak : ∀ {u v}, Rewrite u v → M v ≤ M u)
    (strict : ∀ {u v}, F2Step u v → M v < M u) :
    3 ≤ (loop17.map (fun c => M (target 1 c) - M (target 2 c))).sum := by
  let m (c : Command) : ℤ := if ruleIndex c = 4 then 1 else 0
  have result := control_margin_budget M m (by
    intro c _
    by_cases h : ruleIndex c = 4
    · have := strict (isF2 c h); simp [m,h]; omega
    · have := weak (positive_command c); simp [m,h]; omega)
  exact (show (3 : ℤ) = (loop17.map m).sum by decide) ▸ result

#print axioms positive_command
#print axioms signed_loops
#print axioms control_margin_budget
#print axioms f2_forces_three_units

end Collatz.Wave4.RewritingAndTiles.Control

namespace Collatz.Wave4.RewritingAndTiles.Contexts

open Collatz.Wave2.Rewriting Collatz.Wave2.Rewriting.Digit
open Collatz.Wave4.RewritingAndTiles.Matrices
open Collatz.Wave3.RedTeam.Rewriting (markedSteps)

private def code : Digit → Fin 5
  | bin i => ⟨i.val, by omega⟩
  | ter j => ⟨2+j.val, by omega⟩

private def decode (a : Fin 5) : Digit :=
  if h : a.val < 2 then bin ⟨a.val,h⟩ else ter ⟨a.val-2,by omega⟩

private theorem decode_code (a : Digit) : decode (code a) = a := by
  cases a with
  | bin i => exact (by decide : ∀ i, decode (code (bin i)) = bin i) i
  | ter j => exact (by decide : ∀ j, decode (code (ter j)) = ter j) j

/-- Weights in alphabet order f,t,0,1,2,L,R. Each row stores 49 six-bit
fields, indexed by the second and third symbol of the factor. -/
private def packedRow : Nat → Nat
  | 0 => 0x200000000000000000000000b2c00c600001000e0000000043c000038600c0000173c2542
  | 1 => 0x40000000000000000000000000000000002130160040041004c40002c00090040104c6386
  | 2 => 0xa00000000000000000001101c7115175005a752450e00e38a74e00038600c01201e854714
  | 3 => 0x600000000000000000001001861041300001000e00600618a5460002c300920601d5486c8
  | 4 => 0xa01554a3500802950980800000043c040079641c4000113c23c2
  | 5 => 0x18000c00800820800800039301c0080000043c00000c000100000a3c2202
  | _ => 0

private def weight (a b c : Nat) := (packedRow a >>> (6*(7*b+c))) % 64

private inductive History
  | empty
  | one (a : Fin 5)
  | two (a b : Fin 5)

private def History.add (h : History) (c : Digit) := match h with
  | .empty => History.one (code c)
  | .one a | .two _ a => History.two a (code c)

private def History.older : History → Nat
  | .two a _ => a.val
  | _ => 6

private def History.latest : History → Nat
  | .one a | .two _ a => a.val
  | _ => 6

private def scoreFrom (h : History) : Word → Nat
  | [] => weight 5 h.latest h.older + weight 5 5 h.latest
  | d::w => weight (code d) h.latest h.older + scoreFrom (h.add d) w

/-- Sum of trigram weights over the numeral padded by two markers at either end. -/
def trigramScore := scoreFrom .empty

private def allH (P : History → Prop) := P .empty ∧
  (∀ i, P (.one i)) ∧ ∀ i j, P (.two i j)

private instance (P : History → Prop) [DecidablePred P] : Decidable (allH P) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem specH {P} (a : allH P) (h : History) : P h := by
  cases h with
  | empty => exact a.1
  | one i => exact a.2.1 i
  | two i j => exact a.2.2 i j

private def History.word : History → Word
  | .empty => []
  | .one i => [decode i]
  | .two i j => [decode i,decode j]

private theorem two_balance (h k : History) (w : Word) :
    scoreFrom h w + scoreFrom k (w.take 2) = scoreFrom k w + scoreFrom h (w.take 2) := by
  cases w with
  | nil => simp [Nat.add_comm]
  | cons a w =>
    cases w with
    | nil => simp [Nat.add_comm]
    | cons b tail =>
      cases h <;> cases k <;> simp only [List.take_succ_cons,List.take_zero,scoreFrom,History.add] <;> omega

private def Block (h : History) (l r : Word) (charge : Nat) :=
  allH fun c => 2 + scoreFrom h (r ++ c.word) ≤ charge + scoreFrom h (l ++ c.word)

private instance (h l r charge) : Decidable (Block h l r charge) :=
  inferInstanceAs (Decidable (allH _))

private theorem cut2 (w : Word) : ∃ q : History, q.word = w.take 2 := by
  cases w with
  | nil => exact ⟨.empty,rfl⟩
  | cons a w =>
    cases w with
    | nil => exact ⟨.one (code a),by simp [History.word,decode_code]⟩
    | cons b w => exact ⟨.two (code a) (code b),by simp [History.word,decode_code]⟩

private def subtotal (h : History) : Word → Nat
  | [] => 0
  | d::w => weight (code d) h.latest h.older + subtotal (h.add d) w

private def finish (h : History) : Word → History
  | [] => h
  | d::w => finish (h.add d) w

private theorem cost_append (h : History) (l w : Word) :
    scoreFrom h (l++w) = subtotal h l + scoreFrom (finish h l) w := by
  induction l generalizing h with
  | nil => simp [subtotal,finish]
  | cons a l ih => simp [scoreFrom,subtotal,finish,ih,Nat.add_assoc]

private theorem block_sound {h l r charge} (test : Block h l r charge) (w : Word) :
    2 + scoreFrom h (r++w) ≤ charge + scoreFrom h (l++w) := by
  obtain ⟨q,hq⟩ := cut2 w
  have t := specH test q
  rw [hq, cost_append, cost_append] at t
  have b := two_balance (finish h l) (finish h r) w
  rw [cost_append,cost_append]
  omega

/-- The three marked swap labels are f0, t0 and t2. -/
def isMarked (k : Nat) := k == 2 || k == 5 || k == 7

private def charge (k : Nat) := if isMarked k then 13 else 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem swap_test : ∀ (i : Fin 2) (j : Fin 3), allH fun h =>
    Block h [ter j, bin i] [bin (lowBit i j), ter (carry i j)] (charge (2+3*i.val+j.val)) := by
  decide

private theorem lead_test : ∀ (j : Fin 3), allH fun h =>
    2 + scoreFrom h (lead j) ≤ charge (8+j.val) + scoreFrom h [ter j] := by decide

private theorem even_test : Block .empty [bin 0] [] (charge 0) := by decide
private theorem odd_test : Block .empty [bin 1] [ter 2] (charge 1) := by decide

theorem trigram_step_budget {k u v} (t : TaggedStep k u v) :
    2 + trigramScore v ≤ (if isMarked k then 13 else 0) + trigramScore u := by
  change 2 + scoreFrom .empty v ≤ charge k + scoreFrom .empty u
  cases t with
  | even => exact block_sound even_test _
  | odd w => exact block_sound odd_test w
  | convert c =>
    suffices hh : ∀ h, 2 + scoreFrom h _ ≤ charge _ + scoreFrom h _ from hh .empty
    induction c with
    | swap i j w => exact fun h => block_sound (specH (swap_test i j) h) w
    | leading j => exact specH (lead_test j)
    | outer d _ ih =>
      intro h
      specialize ih (h.add d)
      simp only [scoreFrom]
      omega

/-- Finite form of the combined lower frequency 2/13 for arbitrary full paths
with their actual rule labels. -/
theorem trigram_frequency (p : Nat → Word) (label : Nat → Nat) (N : Nat)
    (steps : ∀ i < N, TaggedStep (label i) (p i) (p (i+1))) :
    2*N + trigramScore (p N) ≤ trigramScore (p 0) + 13*markedSteps (fun i => isMarked (label i)) N := by
  induction N with
  | zero => simp [markedSteps]
  | succ n ih =>
    have prev := ih (fun i hi => steps i (by omega))
    have last := trigram_step_budget (steps n (by omega))
    cases hb : isMarked (label n) <;> simp only [markedSteps,hb,Bool.false_eq_true,↓reduceIte] <;>
      simp only [hb,Bool.false_eq_true,↓reduceIte] at last <;> omega

#print axioms trigram_step_budget
#print axioms trigram_frequency

end Collatz.Wave4.RewritingAndTiles.Contexts

namespace Collatz.Wave4.RewritingAndTiles.Arithmetic

open Collatz.Wave2.Rewriting
open Collatz.Wave2.Rewriting.Digit
open Collatz.Wave4.RewritingAndTiles.Matrices

/-- A ternary digit can create at most two binary digits when it reaches the left end. -/
def mass : Word → ℕ
  | [] => 0
  | bin _ :: w => mass w + 1
  | ter _ :: w => mass w + 2

/-- Each ternary digit is charged for crossing the digits to its left. -/
def conversionBudget : Word → ℕ
  | [] => 0
  | bin _ :: w => conversionBudget w + 1
  | ter _ :: w => conversionBudget w + mass w + 3

private theorem convert_drop {k u v} (h : TaggedConvert k u v) :
    mass v ≤ mass u ∧ conversionBudget v < conversionBudget u := by
  induction h with
  | swap => simp [mass, conversionBudget]; omega
  | leading j => fin_cases j <;> decide
  | outer d _ ih => cases d <;> simp [mass, conversionBudget] <;> omega

private theorem conv_tag {k u v} (h : TaggedConvert k u v) : 2 ≤ k := by
  induction h with
  | swap => omega
  | leading => omega
  | outer _ _ ih => exact ih

private theorem tagged_budget {k u v} (h : TaggedStep k u v) :
    (k = 1 ∧ mass v = mass u + 1 ∧ conversionBudget v = conversionBudget u + mass u + 1) ∨
    (k ≠ 1 ∧ mass v ≤ mass u ∧ conversionBudget v < conversionBudget u) := by
  cases h with
  | even => right; simp [mass,conversionBudget]
  | odd => left; simp [mass, conversionBudget]; omega
  | convert c => right; exact ⟨by have := conv_tag c; omega,convert_drop c⟩

def occurrences (tags : ℕ → ℕ) (pred : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => occurrences tags pred n + (if pred (tags n) then 1 else 0)

/-- Across all scheduling choices, the number of odd-boundary steps grows at
least on the square-root scale. The estimate includes the exact initial-word terms. -/
theorem odd_boundary_budget (p : ℕ → Word) (tags : ℕ → ℕ) (N : ℕ)
    (h : ∀ i < N, TaggedStep (tags i) (p i) (p (i+1))) :
    let o := occurrences tags (· == 1) N
    mass (p N) ≤ mass (p 0) + o ∧
    2*(N + conversionBudget (p N)) ≤ 2*conversionBudget (p 0) +
      o*(2*mass (p 0) + o + 3) := by
  induction N with
  | zero => simp [occurrences]
  | succ n ih =>
    obtain ⟨hm,hp⟩ := ih (fun i hi => h i (by omega))
    rcases tagged_budget (h n (by omega)) with ⟨ht,hs,hw⟩ | ⟨ht,hs,hw⟩
    · simp only [occurrences, ht, beq_self_eq_true, ↓reduceIte, hs, hw]
      constructor
      · omega
      · nlinarith only [hm,hp]
    · simp only [occurrences, beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero]
      exact ⟨by omega,by omega⟩

def binaryDigits : Word → ℕ
  | [] => 0
  | bin _ :: w => binaryDigits w + 1
  | ter _ :: w => binaryDigits w

private theorem conversion_supply {k u v} (h : TaggedConvert k u v) :
    binaryDigits v ≤ binaryDigits u + (if 8 ≤ k then 2 else 0) := by
  induction h with
  | swap i j w => simp [binaryDigits]
  | leading j => fin_cases j <;> decide
  | outer d _ ih => cases d <;> simp [binaryDigits] <;> omega

/-- The left boundary supplies every binary digit consumed by either arithmetic
step, apart from the stock in the starting word. -/
theorem leading_boundary_supply (p : ℕ → Word) (tags : ℕ → ℕ) (N : ℕ)
    (h : ∀ i < N, TaggedStep (tags i) (p i) (p (i+1))) :
    occurrences tags (· < 2) N + binaryDigits (p N) ≤
      binaryDigits (p 0) + 2*occurrences tags (8 ≤ ·) N := by
  induction N with
  | zero => simp [occurrences]
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    generalize hw : p n = u
    generalize hz : p (n+1) = v
    have hh := h n (by omega)
    rw [hw,hz] at hh
    rw [hw] at prev
    generalize ht : tags n = k at hh
    simp only [occurrences,ht,decide_eq_true_eq]
    cases hh with
    | even => simp [binaryDigits] at *; omega
    | odd => simp [binaryDigits] at *; omega
    | convert c =>
      have := conv_tag c
      have hb := conversion_supply c
      split_ifs at * <;> omega

#print axioms odd_boundary_budget
#print axioms leading_boundary_supply

end Collatz.Wave4.RewritingAndTiles.Arithmetic

namespace Collatz.Wave4.RewritingAndTiles.Contexts

open Collatz.Wave2.Rewriting Collatz.Wave2.Rewriting.Digit
open Collatz.Wave4.RewritingAndTiles.Matrices

private def alternating (a b : Digit) : Nat → Word
  | 0 => []
  | n+1 => a :: b :: alternating a b n

private theorem shift (a b : Digit) (n : Nat) :
    alternating a b n ++ [a] = a :: alternating b a n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [alternating, List.cons_append, ih]

private theorem rotate_pairs (M : Word → Nat) (C : Nat)
    (rot : ∀ a w, M (w++[a]) ≤ M (a::w) + C) (a b : Digit) (n : Nat) :
    M (alternating b a (n+1)) ≤ M (alternating a b (n+1)) + C := by
  simpa only [alternating,List.cons_append,shift] using rot a (b::alternating a b n)

private theorem prefixed {k u v} (p : Word) (h : TaggedConvert k u v) :
    TaggedConvert k (p++u) (p++v) := by
  induction p with
  | nil => exact h
  | cons d _ ih => exact .outer d ih

private theorem sweep (M : Word → Nat) (x y z t : Digit) (s : Nat)
    (h : ∀ (p w : Word), s + M (p++z::t::w) ≤ M (p++x::y::w)) (n : Nat) (p : Word) :
    n*s + M (p++alternating z t n) ≤ M (p++alternating x y n) := by
  induction n generalizing p with
  | zero => simp [alternating]
  | succ n ih =>
    have h₁ := h p (alternating x y n)
    have h₂ := ih (p++[z,t])
    simp only [List.append_assoc,List.cons_append,List.nil_append] at h₂
    simp only [alternating,Nat.succ_mul]
    omega

/-- Four swaps alone obstruct any natural relative score having bounded cost
for moving one endpoint digit to the opposite end. In particular every
finite-range additive factor potential with bounded boundary terms has this
property. Only labels 3, 5, 6 need weak inequalities and label 4 is f2. -/
theorem bounded_rotation_obstruction (M : Word → Nat) (C : Nat)
    (rot : ∀ a w, M (w++[a]) ≤ M (a::w)+C)
    (weak : ∀ k u v, k=3 ∨ k=5 ∨ k=6 → TaggedStep k u v → M v ≤ M u) :
    ¬ (∀ u v, TaggedStep 4 u v → M v < M u) := by
  intro strict
  let n := 4*C
  have s₀ := sweep M (ter 2) (bin 0) (bin 0) (ter 1) 1
    (fun p w => by
      have t := strict _ _ (.convert (prefixed p (TaggedConvert.swap 0 2 w)))
      change M (p++bin 0::ter 1::w) < M (p++ter 2::bin 0::w) at t
      exact by omega) (n+1) []
  have s₁ := sweep M (ter 1) (bin 0) (bin 1) (ter 0) 0
    (fun p w => by
      rw [Nat.zero_add]
      exact weak 3 _ _ (by decide) (.convert (prefixed p (TaggedConvert.swap 0 1 w)))) (n+1) []
  have s₂ := sweep M (ter 0) (bin 1) (bin 1) (ter 1) 0
    (fun p w => by
      rw [Nat.zero_add]
      exact weak 5 _ _ (by decide) (.convert (prefixed p (TaggedConvert.swap 1 0 w)))) (n+1) []
  have s₃ := sweep M (ter 1) (bin 1) (bin 0) (ter 2) 0
    (fun p w => by
      rw [Nat.zero_add]
      exact weak 6 _ _ (by decide) (.convert (prefixed p (TaggedConvert.swap 1 1 w)))) (n+1) []
  simp only [List.nil_append,Nat.mul_one,Nat.mul_zero,Nat.zero_add] at s₀ s₁ s₂ s₃
  have r₀ := rotate_pairs M C rot (bin 0) (ter 1) n
  have r₁ := rotate_pairs M C rot (bin 1) (ter 0) n
  have r₂ := rotate_pairs M C rot (bin 1) (ter 1) n
  have r₃ := rotate_pairs M C rot (bin 0) (ter 2) n
  dsimp only [n] at *
  omega

#print axioms bounded_rotation_obstruction

end Collatz.Wave4.RewritingAndTiles.Contexts

namespace Collatz.Wave4.RewritingAndTiles.Contexts

open Collatz.Wave2.Rewriting Collatz.Wave2.Rewriting.Digit
open Collatz.Wave4.RewritingAndTiles.Matrices

/-- Sum of the weights of the complete factors of a given positive length. -/
def factorScore (width : Nat) (weightFn : Word → Nat) : Word → Nat
  | [] => 0
  | a::w => (if width ≤ (a::w).length then weightFn ((a::w).take width) else 0)
      + factorScore width weightFn w

private theorem short_score {width : Nat} (g : Word → Nat) (w : Word) (h : w.length < width) :
    factorScore width g w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h₁ : ¬ width ≤ (a::w).length := by omega
    have h₂ : w.length < width := by simp at h; omega
    simp only [factorScore,ite_eq_right h₁,ih h₂,Nat.add_zero]

private theorem append_cost (k B : Nat) (g : Word → Nat) (bound : ∀ w, g w ≤ B)
    (w : Word) (d : Digit) : factorScore k g (w++[d]) ≤ factorScore k g w+B := by
  induction w with
  | nil =>
    simp only [List.nil_append,factorScore,List.length_singleton,Nat.add_zero,Nat.zero_add]
    split <;> simp [bound]
  | cons a w ih =>
    by_cases h : k ≤ (a::w).length
    · have h' : k ≤ (a :: (w++[d])).length := by simpa using
        (show k ≤ (w.length+1)+1 by simpa using Nat.le_succ_of_le h)
      have eq : (a::(w++[d])).take k = (a::w).take k :=
        List.take_append_of_le_length (l₂ := [d]) h
      simp only [List.cons_append,factorScore,ite_eq_left h,ite_eq_left h',eq]
      omega
    · have hs : (w++[d]).length < k := by simpa using Nat.lt_of_not_ge h
      simp only [List.cons_append,factorScore,ite_eq_right h,short_score g _ hs]
      have := bound ((a::(w++[d])).take k)
      split <;> omega

/-- At every finite width, additive factor counts fail already on four swaps,
even when weights and the width can be chosen arbitrarily. -/
theorem factor_score_obstruction (width B : Nat) (g : Word → Nat) (bound : ∀ w, g w ≤ B)
    (weak : ∀ k u v, k=3 ∨ k=5 ∨ k=6 → TaggedStep k u v →
      factorScore width g v ≤ factorScore width g u) :
    ¬ (∀ u v, TaggedStep 4 u v → factorScore width g v < factorScore width g u) := by
  apply bounded_rotation_obstruction _ B _ weak
  intro a w
  have h := append_cost width B g bound w a
  simp only [factorScore]
  omega

#print axioms factor_score_obstruction

end Collatz.Wave4.RewritingAndTiles.Contexts

namespace Collatz.Wave4.RewritingAndTiles.Matrices

open Collatz.Wave2.Rewriting
open Collatz.Wave2.Rewriting.Digit
open Collatz.Wave3.RedTeam.Rewriting (Interpretation)

/-- This five-dimensional additive reader pays one unit for an odd update;
the commuting swaps are the only updates that can increase its score. -/
def nineMatrix : Interpretation 4 where
  start := 3
  color := row 0 1 1 2 0
  mult := fun _ => 1
  cost := fun q => match q.val with
    | 0 => row 3 7 8 9 6
    | 1 => row 0 1 8 5 0
    | 2 => row 0 4 8 6 3
    | _ => row 0 8 8 6 7
  positive := fun _ => by decide

private def debt (k : Nat) := if k = 2 ∨ k = 7 then 6 else 0
private def bill (k : Nat) := if k = 1 then 1 else 0

private theorem nine_slope (w : Word) : slope nineMatrix w = 1 := by
  induction w with
  | nil => rfl
  | cons d w h => change 1 * slope nineMatrix w = 1; rw [h]

private abbrev Local (k) (q : Fin 4) (a b : Word) :=
  (run nineMatrix b (0,q)).1 + bill k ≤ (run nineMatrix a (0,q)).1 + debt k

private theorem nine_append {k a b} (h : ∀ q, Local k q a b) (w) :
    score nineMatrix (b++w) + bill k ≤ score nineMatrix (a++w) + debt k := by
  let s := run nineMatrix w (0,nineMatrix.start)
  have hh := h s.2
  simp only [score,run_append]
  change (run nineMatrix b (s.1,s.2)).1 + _ ≤ (run nineMatrix a (s.1,s.2)).1 + _
  rw [run_offset nineMatrix b,run_offset nineMatrix a,nine_slope,nine_slope]
  omega

private theorem nine_next {k d u v}
    (h : score nineMatrix (d::v) + bill k ≤ score nineMatrix (d::u) + debt k) (e : Digit) :
    score nineMatrix (e::d::v) + bill k ≤ score nineMatrix (e::d::u) + debt k := by
  change 1*score nineMatrix (d::v) + nineMatrix.cost (nineMatrix.color d) e + _ ≤
    1*score nineMatrix (d::u) + nineMatrix.cost (nineMatrix.color d) e + _
  omega

theorem commuting_swap_step_budget {k u v} (h : TaggedStep k u v) :
    score nineMatrix v + (if k = 1 then 1 else 0) ≤
      score nineMatrix u + (if k = 2 ∨ k = 7 then 6 else 0) := by
  change score nineMatrix v + bill k ≤ score nineMatrix u + debt k
  cases h with
  | even => exact nine_append (by decide : ∀ q, Local 0 q [bin 0] []) _
  | odd => exact nine_append (by decide : ∀ q, Local 1 q [bin 1] [ter 2]) _
  | convert c =>
    let P (k : Nat) (u v : Word) := score nineMatrix v + bill k ≤ score nineMatrix u + debt k
    suffices aux : P k u v ∧ ∀ d, P k (d::u) (d::v) from aux.1
    induction c with
    | swap i j w =>
      have h : ∀ (i : Fin 2) (j : Fin 3) q, Both (Local (2+3*i.val+j.val) q)
        [ter j,bin i] [bin (lowBit i j),ter (carry i j)] := by decide
      exact ⟨nine_append (fun q => (h i j q).1) w, fun d => by
        cases d with
        | bin a => exact nine_append (fun q => (h i j q).2.1 a) w
        | ter a => exact nine_append (fun q => (h i j q).2.2 a) w⟩
    | leading j =>
      have h : ∀ j : Fin 3, Both (P (8+j.val)) [ter j] (lead j) := by decide
      exact ⟨(h j).1, fun d => by
        cases d with
        | bin a => exact (h j).2.1 a
        | ter a => exact (h j).2.2 a⟩
    | outer d _ ih => exact ⟨ih.2 d, fun e => nine_next (ih.2 d) e⟩

private theorem nine_secondary {k u v} (hs : TaggedStep k u v) (hk : k ≠ 1) :
    conversionWeight v < conversionWeight u := by
  cases hs with
  | even => simp [conversionWeight]
  | odd => contradiction
  | convert c =>
    apply (conversion_sound (u := u) (v := v) ?_).2
    induction c with
    | swap i j w => exact .swap i j w
    | leading j => exact .leading j
    | outer d _ ih => exact .outer d (ih hk)

def NineSteps (u v : Word) := ∃ k, k ≠ 2 ∧ k ≠ 7 ∧ TaggedStep k u v

/-- Retains the entire Wave 3 eight-rule subsystem and t0 → 1t. -/
theorem nine_step_terminates : WellFounded (fun v u => NineSteps u v) := by
  let key (u : Word) := (score nineMatrix u, conversionWeight u)
  apply Subrelation.wf (r := InvImage (Prod.Lex Nat.lt Nat.lt) key) _ (InvImage.wf key
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
  rintro v u ⟨k,ha,hb,h⟩
  have b := commuting_swap_step_budget h
  simp [ha,hb] at b
  change Prod.Lex Nat.lt Nat.lt (score nineMatrix v, _) (score nineMatrix u, _)
  by_cases h1 : k = 1
  · simp [h1] at b
    exact Prod.Lex.left _ _ (by omega)
  · simp [h1] at b
    rcases b.lt_or_eq with lt | eq
    · exact Prod.Lex.left _ _ lt
    · rw [eq]; exact Prod.Lex.right _ (nine_secondary h h1)

/-- Every finite trace charges odd updates to the two commuting swaps alone. -/
theorem commuting_swap_trace_budget (p : Nat → Word) (tags : Nat → Nat) (N : Nat)
    (h : ∀ i < N, TaggedStep (tags i) (p i) (p (i+1))) :
    Arithmetic.occurrences tags (· = 1) N + score nineMatrix (p N) ≤
      score nineMatrix (p 0) + 6 * Arithmetic.occurrences tags (fun k => k = 2 ∨ k = 7) N := by
  induction N with
  | zero => simp [Arithmetic.occurrences]
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    have step := commuting_swap_step_budget (h n (by omega))
    simp only [Arithmetic.occurrences,decide_eq_true_eq]
    split_ifs at step ⊢ <;> omega

#print axioms commuting_swap_step_budget
#print axioms nine_step_terminates
#print axioms commuting_swap_trace_budget

end Collatz.Wave4.RewritingAndTiles.Matrices

namespace Collatz.Wave4.RewritingAndTiles.Arithmetic

open Collatz.Wave2.Rewriting
open Collatz.Wave2.Rewriting.Digit
open Collatz.Wave4.RewritingAndTiles.Matrices

/-- Binary logarithm plus twice the dyadic valuation of the shifted numeral. -/
noncomputable def bitBudget (w : Word) :=
  Nat.log 2 (value w + 1) + 2 * multiplicity 2 (value w + 1)

private theorem odd_bit_drop (w : Word) : bitBudget (ter 2 :: w) < bitBudget (bin 1 :: w) := by
  let z := value w + 1
  have hz : z ≠ 0 := Nat.succ_ne_zero _
  have hlog : Nat.log 2 (3*z) ≤ Nat.log 2 (2*z) + 1 := by
    rw [← Nat.log_mul_base (by decide : 1 < 2) (Nat.mul_ne_zero (by decide) hz)]
    exact Nat.log_mono_right (by omega)
  have ht : value (ter 2 :: w)+1 = 3*z := by simp [z,value]; omega
  have hb : value (bin 1 :: w)+1 = 2*z := by simp [z,value]; omega
  rw [bitBudget,bitBudget,ht,hb,Nat.multiplicity_mul (by decide : 3 ≠ 0) hz,
      Nat.multiplicity_mul (by decide : 2 ≠ 0) hz, multiplicity_primes (by decide : 2 ≠ 3),
      Nat.multiplicity_self (by decide : 1 < 2)]
  omega

private theorem even_bit_growth (w : Word) : bitBudget w ≤ 3 * bitBudget (bin 0 :: w) := by
  have hlog : Nat.log 2 (value w+1) ≤ Nat.log 2 (value (bin 0::w)+1) :=
    Nat.log_mono_right (by simp [value]; omega)
  have hv := multiplicity_le_nat_log (p:=2) (value w+1)
  simp only [bitBudget]
  omega

private theorem convert_value {k u v} (h : TaggedConvert k u v) : value v = value u := by
  apply (conversion_sound (u:=u) (v:=v) _).1
  induction h with
  | swap => exact .swap _ _ _
  | leading => exact .leading _
  | outer d _ ih => exact .outer d ih

/-- Between even-boundary uses the arithmetic rank pays for every odd step.
An even step can enlarge it by at most a factor of three. -/
theorem even_boundary_budget (p : ℕ → Word) (tags : ℕ → ℕ) (N : ℕ)
    (h : ∀ i < N, TaggedStep (tags i) (p i) (p (i+1))) :
    occurrences tags (· == 1) N + bitBudget (p N) ≤
      3^(occurrences tags (· == 0) N) * bitBudget (p 0) := by
  induction N with
  | zero => simp [occurrences]
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    generalize hw : p n = u
    generalize hz : p (n+1) = v
    have hh := h n (by omega)
    rw [hw,hz] at hh
    rw [hw] at prev
    generalize ht : tags n = k at hh
    simp only [occurrences,ht]
    cases hh with
    | even =>
      simp only [Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero, pow_succ]
      have hg := even_bit_growth v
      simp only [Nat.mul_right_comm (3^_) 3 _]
      omega
    | odd w =>
      have hg := odd_bit_drop w
      simp only [Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega
    | convert hc =>
      have hk := conv_tag hc
      have eqv : bitBudget _ = bitBudget _ := congrArg
        (fun z => Nat.log 2 (z+1)+2*multiplicity 2 (z+1)) (convert_value hc)
      have h₁ : k ≠ 1 := by omega
      have h₀ : k ≠ 0 := by omega
      simpa [h₀, h₁, eqv] using prev

#print axioms even_boundary_budget

end Collatz.Wave4.RewritingAndTiles.Arithmetic

namespace Collatz.Wave4.RewritingAndTiles.Arithmetic

open Collatz.Wave2.Rewriting
open Collatz.Wave4.RewritingAndTiles.Matrices

/-- The odd arithmetic rule alone suffices as the strict target for a weak full rank. -/
theorem conjecture_of_relative_odd {α : Type*} [PartialOrder α] [WellFoundedLT α]
    (M : Word → α) (weak : ∀ {u v}, Rewrite u v → M v ≤ M u)
    (strict : ∀ {u v}, TaggedStep 1 u v → M v < M u) : Collatz.Conjecture := by
  apply Relative.conjecture_of_relative_rank M (fun u v => conversionBudget v < conversionBudget u)
    (measure conversionBudget).wf (fun h => weak h)
  intro u v h
  obtain ⟨k,hk⟩ := rewrite_iff_tagged.mp h
  rcases tagged_budget hk with ⟨rfl,_,_⟩ | ⟨_,_,hd⟩
  · exact .inr (strict hk)
  · exact .inl hd

/-- Weakly orienting all steps and strictly orienting the three omitted
swaps suffices over the same class of well-founded partial orders. -/
theorem conjecture_of_relative_three {α : Type*} [PartialOrder α] [WellFoundedLT α]
    (M : Word → α) (weak : ∀ {u v}, Rewrite u v → M v ≤ M u)
    (strict : ∀ {k u v}, Contexts.isMarked k = true → TaggedStep k u v → M v < M u) :
    Collatz.Conjecture := by
  apply Relative.conjecture_of_relative_rank M
    (fun u v => Contexts.trigramScore v < Contexts.trigramScore u)
    (measure Contexts.trigramScore).wf (fun h => weak h)
  intro u v h
  obtain ⟨k,hk⟩ := rewrite_iff_tagged.mp h
  cases hm : Contexts.isMarked k with
  | true => exact .inr (strict hm hk)
  | false =>
    have := Contexts.trigram_step_budget hk
    simp [hm] at this
    exact .inl (by omega)

#print axioms conjecture_of_relative_odd
#print axioms conjecture_of_relative_three

end Collatz.Wave4.RewritingAndTiles.Arithmetic

namespace Collatz.Wave4.RewritingAndTiles.Contexts

open Collatz.Wave2.Rewriting Collatz.Wave2.Rewriting.Digit
open Collatz.Wave4.RewritingAndTiles.Matrices

private structure Sample where
  tag : Nat
  src : Word
  dst : Word
  step : TaggedStep tag src dst

private def ev (w : Word) : Sample := ⟨_,_,_,.even w⟩
private def od (w : Word) : Sample := ⟨_,_,_,.odd w⟩
private def sw (i : Fin 2) (j : Fin 3) (p w : Word) : Sample :=
  ⟨_,_,_,.convert (prefixed p (TaggedConvert.swap i j w))⟩
private def ld (j : Fin 3) (p : Word) : Sample :=
  ⟨_,_,_,.convert (prefixed p (TaggedConvert.leading j))⟩

/-- The 39 local rows of an integral dual circuit, with multiplicity. -/
private def samples : List Sample := [
  ev [bin 0, ter 0],
  ev [ter 1, ter 1],
  ev [ter 0],
  ev [ter 1],
  ev [ter 1, bin 0],
  ev [bin 1, bin 0],
  od [ter 0],
  od [ter 0],
  od [],
  od [bin 0],
  od [ter 2, bin 0],
  od [ter 2, bin 0],
  od [bin 0, bin 0],
  od [bin 1, bin 0],
  od [bin 1, bin 0],
  sw 0 0 [bin 1, bin 0] [],
  sw 0 0 [bin 0, bin 1] [bin 0, bin 0],
  sw 0 1 [] [],
  sw 0 1 [bin 0] [],
  sw 0 1 [] [bin 0],
  sw 0 2 [ter 2] [ter 1],
  sw 0 2 [ter 2] [],
  sw 0 2 [] [],
  sw 0 2 [] [],
  sw 0 2 [] [bin 0],
  sw 0 2 [] [bin 0],
  sw 1 2 [] [],
  sw 1 2 [] [],
  sw 1 2 [] [bin 0],
  sw 1 2 [] [bin 0],
  ld 0 [ter 2],
  ld 0 [ter 2],
  ld 0 [],
  ld 1 [ter 1],
  ld 1 [],
  ld 1 [ter 2, bin 0],
  ld 2 [],
  ld 2 [bin 1],
  ld 2 [bin 1]]

private def triples : List Nat → List Nat
  | a::b::c::w => (49*a+7*b+c)::triples (b::c::w)
  | _ => []

/-- Coordinates of the contiguous trigrams, with the two padded endpoints. -/
def paddedTrigrams (w : Word) := triples ([5,5] ++ w.reverse.map (fun d => (code d).val) ++ [6,6])

def signedTrigramScore (g : Nat → ℤ) (w : Word) := ((paddedTrigrams w).map g).sum

private def flattened (m : Sample → Word) (s : List Sample) := s.flatMap (paddedTrigrams ∘ m)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem balance_features : (flattened Sample.src samples).Perm (flattened Sample.dst samples) := by
  decide

private theorem aggregate (g : Nat → ℤ) (f : Sample → Word) (l : List Sample) :
    (l.map (signedTrigramScore g ∘ f)).sum = ((flattened f l).map g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simpa [signedTrigramScore,flattened] using
      (congrArg (fun t => ((paddedTrigrams (f x)).map g).sum + t) ih)

private theorem sum_le (g : Nat → ℤ) (l : List Sample)
    (h : ∀ k u v, TaggedStep k u v → signedTrigramScore g v ≤ signedTrigramScore g u) :
    (l.map (signedTrigramScore g ∘ Sample.dst)).sum ≤ (l.map (signedTrigramScore g ∘ Sample.src)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => exact add_le_add (h _ _ _ x.step) ih

private theorem each_ties (g : Nat → ℤ) (l : List Sample)
    (h : ∀ k u v, TaggedStep k u v → signedTrigramScore g v ≤ signedTrigramScore g u)
    (eq : (l.map (signedTrigramScore g ∘ Sample.dst)).sum = (l.map (signedTrigramScore g ∘ Sample.src)).sum)
    (r : Sample) (mem : r ∈ l) : signedTrigramScore g r.dst = signedTrigramScore g r.src := by
  induction l with
  | nil => simp at mem
  | cons x l ih =>
    have h₁ := h _ _ _ x.step
    have h₂ := sum_le g l h
    simp only [List.map_cons,List.sum_cons,Function.comp_apply] at eq
    rcases List.mem_cons.mp mem with h' | h'
    · subst r; omega
    · exact ih (by omega) h'

/-- A weakly decreasing signed padded-trigram potential ties an actual instance
of each of these nine rule labels, including both dynamics and f2. -/
theorem padded_trigram_ties (g : Nat → ℤ)
    (weak : ∀ k u v, TaggedStep k u v → signedTrigramScore g v ≤ signedTrigramScore g u)
    (k : Nat) (hk : k ∈ [0,1,2,3,4,7,8,9,10]) :
    ∃ u v, TaggedStep k u v ∧ signedTrigramScore g v = signedTrigramScore g u := by
  have sub : [0,1,2,3,4,7,8,9,10] ⊆ samples.map Sample.tag := by decide
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (sub hk)
  refine ⟨_,_,r.step,each_ties g samples weak ?_ r hr⟩
  rw [aggregate,aggregate]
  exact (balance_features.map g).sum_eq.symm

#print axioms padded_trigram_ties

private theorem aggregate_budget (g : Nat → ℤ) (a b : ℤ)
    (h : ∀ k u v, TaggedStep k u v → a + signedTrigramScore g v ≤
      (if isMarked k then b else 0) + signedTrigramScore g u) (l : List Sample) :
    (l.length : ℤ)*a + (l.map (signedTrigramScore g ∘ Sample.dst)).sum ≤
      (l.countP (isMarked ∘ Sample.tag) : ℤ)*b + (l.map (signedTrigramScore g ∘ Sample.src)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h _ _ _ x.step
    cases hm : isMarked x.tag <;>
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,List.map_cons,
        List.sum_cons,Function.comp_apply,List.countP_cons,hm,ite_false,ite_true,
        Bool.false_eq_true,Nat.add_zero] at * <;> omega

/-- The bound 2/13 is optimal for all signed padded-trigram interpretations.
The dual's 39 steps carry six marks. -/
theorem padded_trigram_frequency_ceiling (g : Nat → ℤ) (a b : ℤ)
    (h : ∀ k u v, TaggedStep k u v → a + signedTrigramScore g v ≤
      (if isMarked k then b else 0) + signedTrigramScore g u) : 13*a ≤ 2*b := by
  have eq₁ : samples.length = 39 := by decide
  have eq₂ : samples.countP (isMarked ∘ Sample.tag) = 6 := by decide
  have hh := aggregate_budget g a b h samples
  rw [eq₁,eq₂,aggregate,aggregate,(balance_features.map g).sum_eq] at hh
  norm_num at hh
  omega

#print axioms padded_trigram_frequency_ceiling

end Collatz.Wave4.RewritingAndTiles.Contexts

namespace Collatz.Wave4.RewritingAndTiles.Matrices

open Collatz.Wave2.Rewriting
open Collatz.Wave2.Rewriting.Digit

/-- The first two-state max-plus stage in Yolcu–Aaronson–Heule's T-08
certificate. The missing entry in the lower left of f contributes no term. -/
private def arcticDigit : Digit → Nat × Nat → Nat × Nat
  | bin i, (x,y) => (max x y, if i = 0 then y+1 else max x (y+1))
  | ter j, (x,y) => if j = 0 then (max (x+1) (y+1), max (x+1) (y+2))
    else if j = 1 then (max x (y+1),max (x+1) (y+2))
    else (max x (y+1),max x (y+2))

private def arcticRead : Word → Nat × Nat → Nat
  | [], s => s.1
  | d::w, s => arcticRead w (arcticDigit d s)

/-- The published right boundary selects the first column. Initial (2,0)
is a finite substitute satisfying the required two boundary comparisons. -/
def arcticScore (w : Word) := arcticRead w (2,0)

private theorem arctic_lipschitz (w : Word) (a b : Nat × Nat) (c : Nat)
    (hx : a.1 ≤ b.1+c) (hy : a.2 ≤ b.2+c) :
    arcticRead w a ≤ arcticRead w b + c := by
  induction w generalizing a b with
  | nil => exact hx
  | cons d w ih =>
    apply ih <;> cases d with
    | bin i => fin_cases i <;> simp [arcticDigit] <;> omega
    | ter j => fin_cases j <;> simp [arcticDigit] <;> omega

private theorem arctic_conversion {k u v} (h : TaggedConvert k u v) (s : Nat × Nat) :
    arcticRead v s + (if k = 8 then 1 else 0) ≤
      arcticRead u s + (if k = 7 then 1 else 0) := by
  induction h generalizing s with
  | swap i j w =>
    have hk : 2+3*i.val+j.val ≠ 8 := by omega
    simp only [hk,↓reduceIte,Nat.add_zero,arcticRead]
    apply arctic_lipschitz <;> fin_cases i <;> fin_cases j <;>
      simp [arcticDigit,carry,lowBit] <;> omega
  | leading j =>
    fin_cases j <;> simp [arcticRead,arcticDigit,lead]
  | outer d _ ih => exact ih _

theorem arctic_step_budget {k u v} (h : TaggedStep k u v) :
    arcticScore v + (if k = 8 then 1 else 0) ≤
      arcticScore u + (if k = 7 then 1 else 0) := by
  cases h with
  | even =>
    exact arctic_lipschitz _ (2,0) (arcticDigit (bin 0) (2,0)) 0 (by decide) (by decide)
  | odd =>
    exact arctic_lipschitz _ (arcticDigit (ter 2) (2,0)) (arcticDigit (bin 1) (2,0))
      0 (by decide) (by decide)
  | convert c => exact arctic_conversion c _

/-- This ten-rule subsystem adds both f0 and t0 to the Wave 3 eight-rule
subsystem. Max-plus handles L0, the natural matrix handles the other rules. -/
theorem t2_deletion_terminates : WellFounded (fun v u => Except 7 u v) := by
  let key (w : Word) := (arcticScore w,score l0Matrix w)
  apply Subrelation.wf (r := InvImage (Prod.Lex Nat.lt Nat.lt) key) _ (InvImage.wf key
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
  rintro v u ⟨k,hk,h⟩
  have b := arctic_step_budget h
  simp [hk] at b
  change Prod.Lex Nat.lt Nat.lt (arcticScore v,_) (arcticScore u,_)
  by_cases h8 : k = 8
  · simp [h8] at b; exact Prod.Lex.left _ _ (by omega)
  · simp [h8] at b
    rcases b.lt_or_eq with lt | eq
    · exact Prod.Lex.left _ _ lt
    · rw [eq]; exact Prod.Lex.right _ (l0_deletion_strict ⟨k,h8,h⟩)

theorem t2_recurrent (p : Nat → Word) (hp : ∀ i, Rewrite (p i) (p (i+1))) (N : Nat) :
    ∃ i ≥ N, TaggedStep 7 (p i) (p (i+1)) := recurrent t2_deletion_terminates p hp N

/-- Each leading-zero rewrite needs one unit of initial score or one t2 swap. -/
theorem arctic_trace_budget (p : Nat → Word) (tags : Nat → Nat) (N : Nat)
    (h : ∀ i < N, TaggedStep (tags i) (p i) (p (i+1))) :
    Arithmetic.occurrences tags (· = 8) N + arcticScore (p N) ≤
      arcticScore (p 0) + Arithmetic.occurrences tags (· = 7) N := by
  induction N with
  | zero => simp [Arithmetic.occurrences]
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    have step := arctic_step_budget (h n (by omega))
    simp only [Arithmetic.occurrences,decide_eq_true_eq]
    split_ifs at step ⊢ <;> omega

#print axioms arctic_step_budget
#print axioms t2_deletion_terminates
#print axioms t2_recurrent
#print axioms arctic_trace_budget

end Collatz.Wave4.RewritingAndTiles.Matrices

namespace Collatz.Wave4.RewritingAndTiles.Control

open Collatz.Wave2.Rewriting
open Collatz.Wave3.RedTeam.Rewriting

private theorem targets_same (c : Command) (hc : ruleIndex c ≠ 1) : target 1 c = target 2 c := by
  cases c <;> simp_all [target,ruleIndex]

/-- The signed odd rule itself must increase the rank at an actual occurrence on the
17-loop. Summed over its seven occurrences, the net increase is at least three units. -/
theorem minus_odd_net_increase (M : Word → ℤ)
    (weak : ∀ {u v}, Rewrite u v → M v ≤ M u)
    (strict : ∀ {u v}, F2Step u v → M v < M u) :
    let gain (c : Command) := if ruleIndex c = 1 then M (target 1 c) - M (source c) else 0
    3 ≤ (loop17.map gain).sum ∧
    ∃ c ∈ loop17, ruleIndex c = 1 ∧ M (source c) < M (target 1 c) := by
  let gain (c : Command) := if ruleIndex c = 1 then M (target 1 c) - M (source c) else 0
  let mark (c : Command) : ℤ := if ruleIndex c = 4 then 1 else 0
  change 3 ≤ (loop17.map gain).sum ∧ _
  have step (c : Command) : mark c + M (target 1 c) ≤ M (source c) + gain c := by
    by_cases odd : ruleIndex c = 1
    · simp [mark,gain,odd]
    · have he := targets_same c odd
      by_cases ex : ruleIndex c = 4
      · have := strict (isF2 c ex); simp [mark,gain,ex,he]; omega
      · have := weak (positive_command c); simpa [mark,gain,odd,ex,he]
  have total (cs : List Command) :
      (cs.map mark).sum + (cs.map (M ∘ target 1)).sum ≤
      (cs.map (M ∘ source)).sum + (cs.map gain).sum := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons,List.sum_cons,Function.comp_apply]
      have := step c
      omega
  have eqsum : (loop17.map (M ∘ target 1)).sum = (loop17.map (M ∘ source)).sum := by
    rw [← List.map_map, ← List.map_map, signed_loops.2.2.2.1]
    exact ((List.rotate_perm _ _).map M).sum_eq
  have hh := total loop17
  rw [eqsum, show (loop17.map mark).sum = 3 by decide] at hh
  have bound : 3 ≤ (loop17.map gain).sum := by omega
  refine ⟨bound, ?_⟩
  by_contra! hn
  have aux (cs : List Command) (h : ∀ c ∈ cs, gain c ≤ 0) : (cs.map gain).sum ≤ 0 := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have := h c (by simp)
      have := ih (fun d hd => h d (by simp [hd]))
      simp only [List.map_cons,List.sum_cons]
      omega
  have neg := aux loop17 (by intro c hc; dsimp only [gain]; split_ifs with h
                             · have := hn c hc h; omega
                             · exact le_rfl)
  omega

#print axioms minus_odd_net_increase

end Collatz.Wave4.RewritingAndTiles.Control

namespace Collatz.Wave4.RewritingAndTiles.Matrices

open Collatz.Wave2.Rewriting
open Collatz.Wave2.Rewriting.Digit

private def digitBit : Digit → Nat
  | bin i => i.val
  | ter j => if j = 2 then 1 else 0

/-- One exactly when the most significant digit is t or ternary 2. -/
def leadingBit : Word → Nat
  | [] => 0
  | [d] => digitBit d
  | _::e::w => leadingBit (e::w)

/-- The tagged t0 swap changes the leading bit exactly at the most significant end. -/
def leadingT0 (k : Nat) (u v : Word) :=
  k = 5 ∧ leadingBit u = 1 ∧ leadingBit v = 0

private theorem nonempty_ends {k u v} (h : TaggedConvert k u v) : u ≠ [] ∧ v ≠ [] := by
  cases h with
  | swap => simp
  | leading j => fin_cases j <;> decide
  | outer => simp

private theorem leadingBit_cons (d : Digit) {w : Word} (h : w ≠ []) :
    leadingBit (d::w) = leadingBit w := by
  cases w with
  | nil => contradiction
  | cons => rfl

private theorem leading_conv_balance {k u v} (h : TaggedConvert k u v) :
    leadingBit v + (if k = 10 then 1 else 0) +
      (if k = 5 ∧ leadingBit u = 1 ∧ leadingBit v = 0 then 1 else 0) =
      leadingBit u + (if k = 8 then 1 else 0) := by
  induction h with
  | swap i j w =>
    cases w with
    | nil => exact (by decide : ∀ (i : Fin 2) (j : Fin 3),
        leadingBit [bin (lowBit i j),ter (carry i j)] +
        (if 2+3*i.val+j.val = 10 then 1 else 0) +
        (if 2+3*i.val+j.val = 5 ∧ leadingBit [ter j,bin i] = 1 ∧
          leadingBit [bin (lowBit i j),ter (carry i j)] = 0 then 1 else 0) =
        leadingBit [ter j,bin i] + (if 2+3*i.val+j.val = 8 then 1 else 0)) i j
    | cons d w =>
      change leadingBit (d::w) + _ + (if _ ∧ leadingBit (d::w) = 1 ∧ leadingBit (d::w) = 0 then 1 else 0) =
        leadingBit (d::w) + _
      have h10 : 2+3*i.val+j.val ≠ 10 := by omega
      have h8 : 2+3*i.val+j.val ≠ 8 := by omega
      have noDrop : ¬ (2+3*i.val+j.val = 5 ∧ leadingBit (d::w) = 1 ∧
          leadingBit (d::w) = 0) := by rintro ⟨_,h1,h0⟩; omega
      simp [h10,h8,noDrop]
  | leading j => fin_cases j <;> decide
  | outer d h ih => simpa only [leadingBit_cons d (nonempty_ends h).1,
      leadingBit_cons d (nonempty_ends h).2] using ih

instance (k u v) : Decidable (leadingT0 k u v) := by unfold leadingT0; infer_instance

private theorem bit_append_pair (p : Word) (a b : Digit) :
    leadingBit (p ++ [a,b]) = leadingBit [b] := by
  induction p with
  | nil => rfl
  | cons d p ih =>
    simp only [List.cons_append,leadingBit_cons d (by simp : p++[a,b] ≠ []), ih]

private theorem leading_t0_witness {k u v} (h : TaggedConvert k u v) (flag : leadingT0 k u v) :
    ∃ p : Word, u = p ++ [ter 0,bin 1] ∧ v = p ++ [bin 1,ter 1] := by
  induction h with
  | swap i j w =>
    obtain ⟨hk,hu,hv⟩ := flag
    have hij : i = 1 ∧ j = 0 := (by decide : ∀ (i : Fin 2) (j : Fin 3),
      2+3*i.val+j.val = 5 → i = 1 ∧ j = 0) i j hk
    obtain ⟨rfl,rfl⟩ := hij
    cases w with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons d w =>
      change leadingBit (d::w) = 1 at hu
      change leadingBit (d::w) = 0 at hv
      omega
  | leading j => have := flag.1; omega
  | outer d h ih =>
    simp only [leadingT0,leadingBit_cons d (nonempty_ends h).1,
      leadingBit_cons d (nonempty_ends h).2] at flag
    obtain ⟨p,hp,hq⟩ := ih flag
    exact ⟨d::p,congrArg (List.cons d) hp,congrArg (List.cons d) hq⟩

theorem leading_t0_iff_end {u v} (h : TaggedStep 5 u v) :
    leadingT0 5 u v ↔ ∃ p : Word, u = p ++ [ter 0,bin 1] ∧ v = p ++ [bin 1,ter 1] := by
  constructor
  · intro flag
    cases h with
    | convert c => exact leading_t0_witness c flag
  · rintro ⟨p,rfl,rfl⟩
    simp only [leadingT0,bit_append_pair]
    decide

#print axioms leading_t0_iff_end

theorem leading_bit_balance {k u v} (h : TaggedStep k u v) :
    leadingBit v + (if k = 10 then 1 else 0) + (if leadingT0 k u v then 1 else 0) =
      leadingBit u + (if k = 8 then 1 else 0) := by
  cases h with
  | even => cases v <;> simp [leadingBit,leadingT0,digitBit]
  | odd w => cases w <;> simp [leadingBit,leadingT0,digitBit]
  | convert c => exact leading_conv_balance c

/-- L0 creates the leading bit, while L2 and t0 at the leading edge consume it. -/
theorem leading_bit_trace (p : Nat → Word) (tags : Nat → Nat) (N : Nat)
    (h : ∀ i < N, TaggedStep (tags i) (p i) (p (i+1))) :
    leadingBit (p N) + Arithmetic.occurrences tags (· = 10) N +
      Arithmetic.occurrences id (fun i => leadingT0 (tags i) (p i) (p (i+1))) N =
    leadingBit (p 0) + Arithmetic.occurrences tags (· = 8) N := by
  induction N with
  | zero => simp [Arithmetic.occurrences]
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    have step := leading_bit_balance (h n (by omega))
    simp only [Arithmetic.occurrences,id_eq,decide_eq_true_eq]
    omega

#print axioms leading_bit_balance
#print axioms leading_bit_trace

end Collatz.Wave4.RewritingAndTiles.Matrices

namespace Collatz.Wave4.RewritingAndTiles.Matrices

open Collatz.Wave2.Rewriting
open Collatz.Wave2.Rewriting.Digit

private inductive PrefixState where
  | start | loneF | low | middle | high
  deriving DecidableEq

private instance : Fintype PrefixState where
  elems := {.start,.loneF,.low,.middle,.high}
  complete q := by cases q <;> decide

private def changePrefix (d : Digit) : PrefixState → PrefixState
  | .start => row .loneF .high .low .middle .high d
  | .loneF => row .low .middle .low .low .middle d
  | .low => .low
  | .middle => .middle
  | .high => .high

private def readPrefix (w : Word) := w.foldr changePrefix .start

private def prefixCost : PrefixState → Nat
  | .middle => 1
  | .high => 2
  | _ => 0

def leadingCost (w : Word) := prefixCost (readPrefix w)

theorem leading_cost_le_two (w : Word) : leadingCost w ≤ 2 :=
  (by decide : ∀ q : PrefixState, prefixCost q ≤ 2) (readPrefix w)

private def leadMode (k : Nat) : Fin 3 := if k = 8 then 2 else if k = 9 ∨ k = 10 then 1 else 0

private abbrev EachDigit (P : Digit → Prop) :=
  (∀ i : Fin 2, P (bin i)) ∧ ∀ j : Fin 3, P (ter j)

private abbrev Ordered (m : Fin 3) (a b : PrefixState) :=
  prefixCost b + (if m = 1 then 1 else 0) ≤ prefixCost a + (if m = 2 then 2 else 0)

private abbrev Safe (m : Fin 3) (a b : PrefixState) :=
  Ordered m a b ∧ EachDigit (fun d => Ordered m (changePrefix d a) (changePrefix d b)) ∧
  EachDigit (fun d => EachDigit
    (fun e => Ordered m (changePrefix e (changePrefix d a)) (changePrefix e (changePrefix d b))))

set_option maxRecDepth 1800 in
private theorem safe_closed : ∀ (m : Fin 3) (a b : PrefixState), Safe m a b →
    EachDigit (fun d => Safe m (changePrefix d a) (changePrefix d b)) := by decide

private theorem convert_prefix {k u v} (h : TaggedConvert k u v) :
    Safe (leadMode k) (readPrefix u) (readPrefix v) := by
  induction h with
  | swap i j w =>
    exact (by decide : ∀ (i : Fin 2) (j : Fin 3) (q : PrefixState),
      Safe (leadMode (2+3*i.val+j.val)) (changePrefix (ter j) (changePrefix (bin i) q))
        (changePrefix (bin (lowBit i j)) (changePrefix (ter (carry i j)) q))) i j (readPrefix w)
  | leading j =>
    exact (by decide : ∀ j : Fin 3, Safe (leadMode (8+j.val))
      (readPrefix [ter j]) (readPrefix (lead j))) j
  | outer d _ ih =>
    have hs := safe_closed _ _ _ ih
    cases d with
    | bin i => exact hs.1 i
    | ter j => exact hs.2 j

theorem leading_cost_step {k u v} (h : TaggedStep k u v) :
    leadingCost v + (if k = 9 ∨ k = 10 then 1 else 0) ≤
      leadingCost u + (if k = 8 then 2 else 0) := by
  cases h with
  | even => exact (by decide : ∀ q, Ordered 0 (changePrefix (bin 0) q) q) (readPrefix _)
  | odd w => exact (by decide : ∀ q,
        Ordered 0 (changePrefix (bin 1) q) (changePrefix (ter 2) q)) (readPrefix w)
  | convert c =>
    have hh := (convert_prefix c).1
    change prefixCost _ + _ ≤ prefixCost _ + _
    simp only [leadMode] at hh
    split_ifs at hh ⊢ <;> simp_all [Ordered]

theorem leading_group_trace (p : Nat → Word) (tags : Nat → Nat) (N : Nat)
    (h : ∀ i < N, TaggedStep (tags i) (p i) (p (i+1))) :
    leadingCost (p N) + Arithmetic.occurrences tags (fun k => k = 9 ∨ k = 10) N ≤
      leadingCost (p 0) + 2*Arithmetic.occurrences tags (· = 8) N := by
  induction N with
  | zero => simp [Arithmetic.occurrences]
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    have step := leading_cost_step (h n (by omega))
    simp only [Arithmetic.occurrences,decide_eq_true_eq]
    split_ifs at step ⊢ <;> omega

#print axioms leading_cost_le_two
#print axioms leading_cost_step
#print axioms leading_group_trace

end Collatz.Wave4.RewritingAndTiles.Matrices

namespace Collatz.Wave4.RewritingAndTiles.Matrices

open Collatz.Wave2.Rewriting
open Arithmetic (occurrences binaryDigits mass conversionBudget)

private theorem conv_binary_exact {k u v} (h : TaggedConvert k u v) :
    binaryDigits v = binaryDigits u + (if k = 8 then 1 else 0) +
      2*(if k = 9 ∨ k = 10 then 1 else 0) := by
  induction h with
  | swap i j w =>
    have h8 : 2+3*i.val+j.val ≠ 8 := by omega
    have h9 : 2+3*i.val+j.val ≠ 9 := by omega
    have h10 : 2+3*i.val+j.val ≠ 10 := by omega
    simp [binaryDigits,h8,h9,h10]
  | leading j => fin_cases j <;> decide
  | outer d _ ih => cases d <;> simp [binaryDigits,ih]; omega

private theorem tagged_binary_exact {k u v} (h : TaggedStep k u v) :
    binaryDigits v + (if k < 2 then 1 else 0) =
      binaryDigits u + (if k = 8 then 1 else 0) + 2*(if k = 9 ∨ k = 10 then 1 else 0) := by
  cases h with
  | even => simp [binaryDigits]
  | odd => simp [binaryDigits]
  | convert c =>
    have hc : 2 ≤ k := by
      induction c with
      | swap => omega
      | leading => omega
      | outer _ _ ih => exact ih
    simpa [show ¬ k < 2 by omega] using conv_binary_exact c

/-- L0 supplies one binary digit; each other leading rule supplies two.
Each boundary arithmetic step consumes exactly one. -/
theorem binary_supply_exact (p : Nat → Word) (tags : Nat → Nat) (N : Nat)
    (h : ∀ i < N, TaggedStep (tags i) (p i) (p (i+1))) :
    occurrences tags (· < 2) N + binaryDigits (p N) =
      binaryDigits (p 0) + occurrences tags (· = 8) N +
        2*occurrences tags (fun k => k = 9 ∨ k = 10) N := by
  induction N with
  | zero => simp [occurrences]
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    have step := tagged_binary_exact (h n (by omega))
    simp only [occurrences,decide_eq_true_eq]
    omega

private theorem odd_le_dynamic (tags : Nat → Nat) (N : Nat) :
    occurrences tags (· == 1) N ≤ occurrences tags (· < 2) N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [occurrences,beq_iff_eq,decide_eq_true_eq]
    split_ifs <;> omega

#print axioms binary_supply_exact

/-- The number of odd arithmetic steps is at most five times the number of
leading-zero rules, apart from an explicit initial-word term. -/
theorem odd_le_leading_zero (p : Nat → Word) (tags : Nat → Nat) (N : Nat)
    (h : ∀ i < N, TaggedStep (tags i) (p i) (p (i+1))) :
    occurrences tags (· == 1) N ≤ binaryDigits (p 0) +
      2*leadingCost (p 0) + 5*occurrences tags (· = 8) N := by
  have h1 := odd_le_dynamic tags N
  have hs := binary_supply_exact p tags N h
  have hg := leading_group_trace p tags N h
  omega

/-- The all-schedule quadratic inequality forces the individual number of t2
swaps to grow at least on the square-root scale along any infinite trace. -/
theorem t2_quadratic_budget (p : Nat → Word) (tags : Nat → Nat) (N : Nat)
    (h : ∀ i < N, TaggedStep (tags i) (p i) (p (i+1))) :
    let b := binaryDigits (p 0) + 2*leadingCost (p 0) +
      5*(arcticScore (p 0) + occurrences tags (· = 7) N)
    2*(N + conversionBudget (p N)) ≤ 2*conversionBudget (p 0) +
      b*(2*mass (p 0)+b+3) := by
  dsimp only
  let o := occurrences tags (· == 1) N
  let b := binaryDigits (p 0) + 2*leadingCost (p 0) +
      5*(arcticScore (p 0) + occurrences tags (· = 7) N)
  have hL := odd_le_leading_zero p tags N h
  have hA := arctic_trace_budget p tags N h
  have hob : o ≤ b := by dsimp [o,b]; omega
  have hu := (Arithmetic.odd_boundary_budget p tags N h).2
  exact hu.trans (Nat.add_le_add_left (Nat.mul_le_mul hob
      (show 2*mass (p 0)+o+3 ≤ 2*mass (p 0)+b+3 by omega)) _)

#print axioms odd_le_leading_zero
#print axioms t2_quadratic_budget

end Collatz.Wave4.RewritingAndTiles.Matrices

namespace Collatz.Wave4.RewritingAndTiles.Contexts.Four

open Collatz.Wave2.Rewriting Collatz.Wave2.Rewriting.Digit
open Collatz.Wave4.RewritingAndTiles.Matrices
open Collatz.Wave3.RedTeam.Rewriting (markedSteps)

/-- Each row fixes the first two symbols of a four-gram. Its 49 unsigned
16-bit fields give the weights for the last two symbols in ft012LR order.
The common multiplier for the primal LP certificate is 6256. -/
private def packed : Nat → Nat
  | 0 => 0xc0c000002b20000000000000000491c0000713e491c491c6f04491c0f5c00004e04411867e00f5c45c42ce8000000bc180836ac352047600a40000047500f900f900f900f90
  | 1 => 0xb5000000000000000000000000000000000000000000000000000004c7c000055474c7c4c7c55474dc01d1800006d46539018ac67f418e0000000004478391863ec39180000000000003488000000001c700000018c0000018c3e380000018c018c
  | 2 => 0x1a340000000000000000000000000000000000000000000000000000003400000db802fc00001d9601ac04ac0000437643042ce0000004ac000000000d20018c0000018c0000334800006b6c3348334856ec43fc000000000000397c000000000000
  | 3 => 0x4a40000000004a404a40000000047460470000041f4000008ac0000323826d808ac08ac28640000000019a4018c0000018c12740000000000000000000000000000
  | 4 => 0x3df0000000003df0000000000000154443984c44046c439800fa0000060005cc00003a34048802b200000a9e23c202b20a9e02b20000000002b20600164802b2167c
  | 6 => 0x520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 7 => 0x1cf0000039b623a81f8437041fb8000000001a9e0000000018640000000000003ea833145884000037c0060c0000000000001720346427d4052000003ae00000000003200000
  | 8 => 0xcb800000000000000000000000000000000000000000000000000000000000000000000000003490144147e000064b247340cb85f600cec0cb800004fa4444470a444440cb8000000002f060000000016ee00001d6c00001d6c5a181d6c1d6c1d6c
  | 9 => 0x38e4000000000000000000000000000000000000000000000000000000340000000000b200000fde01ac0000000043763e582dc400000000000000000d20018c0000018c0000000000002aa000000000162010b43ea0000039187b4c3d4839183ea0
  | 10 => 0x1b9e000000000000000000000000000000000000000000000000000000000000000000000000000000000ea000004e160000000048c40ea039240000682c58dc306c3ea058dc031800001818000000000000127423300000495035f431d049503204
  | 11 => 0x34000000000000000000000000000000000000000000000000000000df00002b7f00df00002f6900df00b200000000444a4cf60000444a000000000068014400003578000000df0000000021ef00df000000df00740000007a000010b0007a10e4
  | 13 => 0x10b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 14 => 0x29c800003f3e2930250c3c8c2540000000001a9e0000000018640000000000003ea8331459dc000037c012e40000058805881ca839ec2d5c052000003ae00000000003200000
  | 15 => 0x9d80000047700000398047704dc07c6000057fa3ae4000052a800340000000042ec378c63ec378c0000064000002c9c000007cc148408000000000000003cac000000000000
  | 16 => 0x1580000000000000000000000000000000000000000000000000000000000000000007e00000fde01780000000043763e582f84000000002c60000039802dec2c602dec2c60000000002aa000000000162010b407140000018c43c00714018c0714
  | 17 => 0x1f8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e320470000038e00000000000002db01e60000004241fb8413c0000563c3e243e243e2450981f8800003e582afc26d83e58270c
  | 18 => 0xc46000045e20c460b6745e20c460000000011e443984c44010c43980000000001780144000035ac00000000000000001d78000000000000000c00000012000010480012107c
  | 20 => 0x5bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 21 => 0x1cf0000039b6279e23ae370423ae3cac00005dbe3cac3cac5b843cac144200003ea833145884000037c0060c0000000003f61d6034642e14052000003ed00000000007100000
  | 22 => 0x8cb0000000008cb014400000000502e375400004adc01c0018c000046043aa465783aa4018c000000003488000000001c7000000158000001583e04000001580158
  | 23 => 0x1f8400000000000000000000000000000000000000000000000000000034000006a802fc0000168601ac0000000043763e582dc4000000004a8c000057ac4c184a8c4c184a8c1e2c00004f401e2c1e2c3ac02ee00588000000004234043000000588
  | 24 => 0x12b00000000000000000000000000000000000000000000000000000000000000000000000000000018c3460000073d625c025c06e84346029fc00005778482829fc2e2049b40318000019a4018c0000018c127412b0000038d02574215038d02184
  | 25 => 0x95a0000000000000000000000000000000000000000000000000000000000003df0000000003df0000000000000129243984c4401ba44d602e60000034e042a02e6385e02e60000000007ec2110000007ec0000000000000000042a14a6000014a6
  | 28 => 0xc0c00000000000000000000000000000000000000000000000000004f16000045bc430a430a430a430a4a080000722a4a084a08717c4a08000000003ea831bc588400003668383200000c06235241f6406a52aa00bc000037c00000000000000000
  | 29 => 0x1596000000000000000000000000000000000000000000000000000048ca0000519553004fd7519551fa04380000546c3ab00000630a0000219a000066125ab285865ab2219a30b20000653a389e3cb64d223cb633da000033da7086324e33da33da
  | 30 => 0x346800000000000000000000000000000000000000000000000000003fc800004d4c42903f945d2a414038e0000077aa77386864343438e05f7000006c9060fc5f7060fc5f7000000000382400000000253010b43a2400003a2476d03a243a243a24
  | 31 => 0x43980000000000000000000000000000000000000000000000000000527e0000540a4f664f66540a540a0000000047460470000041f4000000000000298c1e2c000000001fb8611c000077a85f905e045f9070780000000000000000000000000000
  | 32 => 0x212a0000000000000000000000000000000000000000000000000000000000003df0000000003df000002bde0000411c6f76782230446f7628e200002de82db428e2621c2c700000000007ec235a000007ec00002a9a00002aa02de83e643e903e64
  | 35 => 0x22d20cc408a0202008d400000000047e0000000002440000000000003ea833485a10000037f400000000000000001720346427d40520000053f0000000341c300000
  | 36 => 0xa85000000000299004f000001930792000065f2396c000060a000000000000042ec378c63ec378c000015c4000036fc0b8e15c4201215c40034000000003ce0003400000034
  | 37 => 0x231800000cf81baa18ae1cd62490000000005afa3e582f8417840000000000000b94000000000000000000000000148000000000000010b405bc00000000426805bc000005bc
  | 38 => 0x3f76047000003a240000000000004b083bb81c00217c3bb80318000018180000000000001274000000002c2c18d014ac2c2c14e0
  | 39 => 0x7ec0000328c00000000328c00000000000010d8462c4ed80000462c00000000000000000000343400000b64000000002488012e0000012e015000000f82000011c00f8211c0
  | 40 => 0x23e00f602864184c000000000000079600000000041e0000000000004c622c2c00004710000000000000000000002c941784000000000000235700000000000010800000000019a055bc000002bc0000
  | _ => 0

private def wt (a b c d : Nat) := (packed (7*a+b) >>> (16*(7*c+d))) % 65536

private inductive H
  | nil | one (a : Fin 5) | two (a b : Fin 5) | three (a b c : Fin 5)

private def H.add (h : H) (d : Digit) := match h with
  | .nil => H.one (code d)
  | .one a => H.two a (code d)
  | .two a b | .three _ a b => H.three a b (code d)

private def H.last : H → Nat
  | .one a | .two _ a | .three _ _ a => a.val
  | _ => 6

private def H.prev : H → Nat
  | .two a _ | .three _ a _ => a.val
  | _ => 6

private def H.first : H → Nat
  | .three a _ _ => a.val
  | _ => 6

private def valueFrom (h : H) : Word → Nat
  | [] => wt 5 h.last h.prev h.first + wt 5 5 h.last h.prev + wt 5 5 5 h.last
  | d::w => wt (code d) h.last h.prev h.first + valueFrom (h.add d) w

/-- Sum of the weights of the four-grams with three implicit markers per end. -/
def fourgramScore := valueFrom .nil

private def All (P : H → Prop) := P .nil ∧ (∀ i, P (.one i)) ∧
  (∀ i j, P (.two i j)) ∧ ∀ i j k, P (.three i j k)

private instance (P : H → Prop) [DecidablePred P] : Decidable (All P) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private theorem every {P} (t : All P) (h : H) : P h := by
  cases h with
  | nil => exact t.1
  | one i => exact t.2.1 i
  | two i j => exact t.2.2.1 i j
  | three i j k => exact t.2.2.2 i j k

private def H.word : H → Word
  | .nil => []
  | .one a => [decode a]
  | .two a b => [decode a,decode b]
  | .three a b c => [decode a,decode b,decode c]

private theorem truncates (w : Word) : ∃ s : H, s.word = w.take 3 := by
  cases w with
  | nil => exact ⟨.nil,rfl⟩
  | cons a w =>
    cases w with
    | nil => exact ⟨.one (code a),by simp [H.word,decode_code]⟩
    | cons b w =>
      cases w with
      | nil => exact ⟨.two (code a) (code b),by simp [H.word,decode_code]⟩
      | cons c w => exact ⟨.three (code a) (code b) (code c),by simp [H.word,decode_code]⟩

private theorem reset (h : H) (a b c) : ((h.add a).add b).add c = .three (code a) (code b) (code c) := by
  cases h <;> rfl

private theorem suffix_balance (h k : H) (w : Word) :
    valueFrom h w + valueFrom k (w.take 3) = valueFrom k w + valueFrom h (w.take 3) := by
  rcases w with _|⟨a,_|⟨b,_|⟨c,w⟩⟩⟩ <;>
    simp only [List.take_nil,List.take_succ_cons,List.take_zero,valueFrom,reset] <;> omega

private def subtotal4 (h : H) : Word → Nat
  | [] => 0
  | d::w => wt (code d) h.last h.prev h.first + subtotal4 (h.add d) w

private def finish4 (h : H) : Word → H
  | [] => h
  | d::w => finish4 (h.add d) w

private theorem split4 (h : H) (l w : Word) : valueFrom h (l++w) =
    subtotal4 h l + valueFrom (finish4 h l) w := by
  induction l generalizing h with
  | nil => simp [subtotal4,finish4]
  | cons d l ih => simp [subtotal4,finish4,valueFrom,ih,Nat.add_assoc]

private def Test (h : H) (l r : Word) (charge : Nat) := All fun s =>
  1312 + valueFrom h (r++s.word) ≤ charge + valueFrom h (l++s.word)

private instance (h l r charge) : Decidable (Test h l r charge) :=
  inferInstanceAs (Decidable (All _))

private theorem sound4 {h l r b} (t : Test h l r b) (w : Word) :
    1312 + valueFrom h (r++w) ≤ b + valueFrom h (l++w) := by
  obtain ⟨s,hs⟩ := truncates w
  have ht := every t s
  rw [hs,split4,split4] at ht
  have hb := suffix_balance (finish4 h l) (finish4 h r) w
  rw [split4,split4]
  omega

private def debit (k : Nat) := if isMarked k then 6256 else 0

private def Swap (i : Fin 2) (j : Fin 3) := All fun h =>
  Test h [ter j,bin i] [bin (lowBit i j),ter (carry i j)] (debit (2+3*i.val+j.val))

private instance (i j) : Decidable (Swap i j) := inferInstanceAs (Decidable (All _))

/-- After two letters have been read, only the nearest original digit can
affect the remaining score. The other two digits occur in the two initial
four-grams and can be minimized independently. -/
private def H.near : H → H
  | .nil => .nil
  | .one a | .two _ a | .three _ _ a => .one a

private def cost2 (h : H) (a b : Digit) :=
  wt (code a) h.last h.prev h.first + wt (code b) (code a) h.last h.prev

private def post2 (h : H) (a b : Digit) := (h.add a).add b

private theorem split_pair (h : H) (a b : Digit) (w : Word) :
    valueFrom h (a::b::w) = cost2 h a b + valueFrom (post2 h.near a b) w := by
  cases h <;> simp [valueFrom,cost2,post2,H.near,H.add,H.last,H.prev,H.first,Nat.add_assoc]

private def minRow (a b c d e r : Nat) : Nat → Nat
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => r

/-- Exact minimum of the initial two-gram-cost difference at each nearest
digit, shifted up by 131072 so all computations take place in the naturals. -/
private def credit (k : Nat) : Nat → Nat := match k with
  | 2 => minRow 123612 136468 114880 140340 120428 137936
  | 3 => minRow 131072 126216 126796 126796 130894 126796
  | 4 => minRow 132844 132844 132844 132844 132154 129760
  | 5 => minRow 146760 127816 116456 127816 131072 142828
  | 6 => minRow 139892 114582 139892 120648 113220 133746
  | _ => minRow 120998 121099 121322 129786 121099 121322

set_option maxHeartbeats 0 in
private theorem right_min : ∀ (i : Fin 2) (j : Fin 3), All fun h =>
    credit (2+3*i.val+j.val) h.near.last + cost2 h (bin (lowBit i j)) (ter (carry i j))
      ≤ 131072 + cost2 h (ter j) (bin i) := by decide

private def remaining (i : Fin 2) (j : Fin 3) (h : H) := All fun s =>
  131072 + 1312 + valueFrom (post2 h (bin (lowBit i j)) (ter (carry i j))) s.word ≤
    debit (2+3*i.val+j.val) + credit (2+3*i.val+j.val) h.last +
      valueFrom (post2 h (ter j) (bin i)) s.word

private instance (i j h) : Decidable (remaining i j h) := inferInstanceAs (Decidable (All _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem left_min : ∀ (i : Fin 2) (j : Fin 3),
    remaining i j .nil ∧ ∀ d, remaining i j (.one d) := by decide

private theorem of_every {P : H → Prop} (t : ∀ h, P h) : All P :=
  ⟨t _,fun _ => t _,fun _ _ => t _,fun _ _ _ => t _⟩

private theorem swap4 (i : Fin 2) (j : Fin 3) : Swap i j := by
  apply of_every
  intro h
  apply of_every
  intro s
  have right := every (right_min i j) h
  have left : remaining i j h.near := by
    cases h <;> first | exact (left_min i j).1 | exact (left_min i j).2 _
  have lh := every left s
  simp only [List.cons_append,List.nil_append,split_pair]
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lead4 : ∀ (j : Fin 3), All fun h =>
    1312 + valueFrom h (lead j) ≤ debit (8+j.val) + valueFrom h [ter j] := by decide

private theorem even4 : Test .nil [bin 0] [] (debit 0) := by decide
private theorem odd4 : Test .nil [bin 1] [ter 2] (debit 1) := by decide

theorem fourgram_step_budget {k u v} (t : TaggedStep k u v) :
    1312 + fourgramScore v ≤ (if isMarked k then 6256 else 0) + fourgramScore u := by
  change 1312 + valueFrom .nil v ≤ debit k + valueFrom .nil u
  cases t with
  | even => exact sound4 even4 _
  | odd w => exact sound4 odd4 w
  | convert c =>
    suffices hh : ∀ h, 1312 + valueFrom h _ ≤ debit _ + valueFrom h _ from hh .nil
    induction c with
    | swap i j w => exact fun h => sound4 (every (swap4 i j) h) w
    | leading j => exact every (lead4 j)
    | outer d _ ih =>
      intro h
      specialize ih (h.add d)
      simp only [valueFrom]
      omega

/-- Combined lower frequency 82/391 of f0, t0 and t2 in a full labeled trace.
The integer coefficients 1312 and 6256 clear all potential denominators. -/
theorem fourgram_frequency (p : Nat → Word) (label : Nat → Nat) (N : Nat)
    (steps : ∀ i < N, TaggedStep (label i) (p i) (p (i+1))) :
    1312*N + fourgramScore (p N) ≤ fourgramScore (p 0) +
      6256*markedSteps (fun i => isMarked (label i)) N := by
  induction N with
  | zero => simp [markedSteps]
  | succ n ih =>
    have prev := ih (fun i hi => steps i (by omega))
    have last := fourgram_step_budget (steps n (by omega))
    cases hb : isMarked (label n) <;> simp only [markedSteps,hb,Bool.false_eq_true,↓reduceIte] <;>
      simp only [hb,Bool.false_eq_true,↓reduceIte] at last <;> omega

#print axioms fourgram_step_budget
#print axioms fourgram_frequency

end Collatz.Wave4.RewritingAndTiles.Contexts.Four

namespace Collatz.Wave4.RewritingAndTiles.Matrices

open Collatz.Wave2.Rewriting
open Collatz.Wave2.Rewriting.Digit
open Arithmetic (occurrences binaryDigits mass conversionBudget)

private def lowDigit (both : Bool) : Digit → Nat
  | bin _ => 0
  | ter j => if j = 0 ∨ (both = true ∧ j = 1) then 1 else 0

/-- Count ternary zeroes, or all ternary zeroes and ones. -/
def lowStock (both : Bool) : Word → Nat
  | [] => 0
  | d::w => lowDigit both d + lowStock both w

def supplyTag (both : Bool) : Nat := if both then 4 else 3
def drainTag (both : Bool) (k : Nat) : Bool :=
  if both then k == 6 || k == 8 || k == 9 else k == 5 || k == 8

private abbrev Flux (both : Bool) (k : Nat) (u v : Word) :=
  lowStock both v + (if drainTag both k then 1 else 0) =
    lowStock both u + (if k == supplyTag both then 1 else 0)

private theorem low_append (b : Bool) (u v : Word) :
    lowStock b (u++v) = lowStock b u + lowStock b v := by
  induction u with
  | nil => simp [lowStock]
  | cons d w ih => simp [lowStock,ih,Nat.add_assoc]

private theorem flux_append {b k u v} (h : Flux b k u v) (w) : Flux b k (u++w) (v++w) := by
  unfold Flux at *
  rw [low_append,low_append]
  omega

private theorem flux_cons {b k u v} (h : Flux b k u v) (d) : Flux b k (d::u) (d::v) := by
  unfold Flux at *
  simp only [lowStock]
  omega

private theorem stock_step {k u v} (h : TaggedStep k u v) (b : Bool) : Flux b k u v := by
  cases h with
  | even => exact flux_append ((by decide : ∀ b : Bool, Flux b 0 [bin 0] []) b) _
  | odd => exact flux_append ((by decide : ∀ b : Bool, Flux b 1 [bin 1] [ter 2]) b) _
  | convert c =>
    induction c with
    | swap i j w =>
      exact flux_append ((by decide : ∀ (b : Bool) (i : Fin 2) (j : Fin 3),
        Flux b (2+3*i.val+j.val) [ter j,bin i] [bin (lowBit i j),ter (carry i j)]) b i j) w
    | leading j => exact (by decide : ∀ b (j : Fin 3), Flux b (8+j.val) [ter j] (lead j)) b j
    | outer d _ ih => exact flux_cons ih d

/-- L0 is a drain in both accounts. The only sources are respectively f1 and f2. -/
theorem low_ternary_flow (b : Bool) (p : Nat → Word) (tags : Nat → Nat) (N : Nat)
    (h : ∀ i < N, TaggedStep (tags i) (p i) (p (i+1))) :
    lowStock b (p N) + occurrences tags (drainTag b) N =
      lowStock b (p 0) + occurrences tags (· == supplyTag b) N := by
  induction N with
  | zero => simp [occurrences]
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    have step := stock_step (h n (by omega)) b
    unfold Flux at step
    simp only [occurrences]
    omega

private theorem zero_is_drain (b : Bool) (tags : Nat → Nat) (N : Nat) :
    occurrences tags (· = 8) N ≤ occurrences tags (drainTag b) N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    by_cases eq : tags n = 8
    · cases b <;> simpa [occurrences,drainTag,eq] using ih
    · simp [occurrences,eq]; omega

/-- Both f1 and f2 must occur on at least the square-root scale, uniformly over
schedules of an infinite trace. Choose false for f1 and true for f2. -/
theorem f1_f2_quadratic_budget (b : Bool) (p : Nat → Word) (tags : Nat → Nat) (N : Nat)
    (h : ∀ i < N, TaggedStep (tags i) (p i) (p (i+1))) :
    let cap := binaryDigits (p 0) + 2*leadingCost (p 0) +
      5*(lowStock b (p 0) + occurrences tags (· == supplyTag b) N)
    2*(N + conversionBudget (p N)) ≤ 2*conversionBudget (p 0) +
      cap*(2*mass (p 0)+cap+3) := by
  dsimp only
  let o := occurrences tags (· == 1) N
  let cap := binaryDigits (p 0) + 2*leadingCost (p 0) +
    5*(lowStock b (p 0) + occurrences tags (· == supplyTag b) N)
  have hL := odd_le_leading_zero p tags N h
  have hf := low_ternary_flow b p tags N h
  have hc := zero_is_drain b tags N
  have hob : o ≤ cap := by dsimp [o,cap]; omega
  exact ((Arithmetic.odd_boundary_budget p tags N h).2).trans
    (Nat.add_le_add_left (Nat.mul_le_mul hob
      (show 2*mass (p 0)+o+3 ≤ 2*mass (p 0)+cap+3 by omega)) _)

#print axioms low_ternary_flow
#print axioms f1_f2_quadratic_budget

end Collatz.Wave4.RewritingAndTiles.Matrices

namespace Collatz.Wave4.RewritingAndTiles.Tiles

open Collatz.Wave1.AdelicSpectral

def sixSeed : ℕ := 33792662557024021425765030872

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1200000 in
/-- A concrete path through six alphabet entries, checked in the original
shortcut clock. The masks store the earliest bit in the least significant place. -/
theorem six_tile_replay :
    let starts := (List.range 6).map (fun j => trajectory (27*j) sixSeed)
    starts.map (· % 134217728) = [67967960,96183000,59812408,43377528,127718616,97882840] ∧
    starts.map (oddCount 27) = [18,18,18,18,18,18] ∧
    starts.map (offset 27) = [9044342632,6523861096,6179110408,5060635336,6045103720,6652479592] ∧
    starts.map (fun x => (List.range 27).foldl (fun m k => m + if bit k x then 2^k else 0) 0) =
      [0x7bd7ad8,0x7adddd8,0x75bdeb8,0x6bbdb78,0x6eebbd8,0x76dedd8] ∧
    trajectory 162 sixSeed = 19546032824739813327366654498446 ∧
    trajectory 162 sixSeed % 16 = 14 := by decide

#print axioms six_tile_replay

end Collatz.Wave4.RewritingAndTiles.Tiles

namespace Collatz.Wave4.RewritingAndTiles.Matrices

open Collatz.Wave2.Rewriting
open Arithmetic (occurrences binaryDigits mass conversionBudget)

private theorem leadingBit_le_one (w : Word) : leadingBit w ≤ 1 := by
  induction w with
  | nil => decide
  | cons d w ih =>
    cases w with
    | nil =>
      cases d with
      | bin i => exact (by decide : ∀ i : Fin 2, i.val ≤ 1) i
      | ter j => exact (by decide : ∀ j : Fin 3, leadingBit [.ter j] ≤ 1) j
    | cons => exact ih

private theorem lead_partition (tags : Nat → Nat) (N : Nat) :
    occurrences tags (fun k => k = 9 ∨ k = 10) N =
      occurrences tags (· = 9) N + occurrences tags (· = 10) N ∧
    occurrences tags (· = 8) N + occurrences tags (· = 9) N ≤
      occurrences tags (drainTag true) N := by
  induction N with
  | zero => simp [occurrences]
  | succ n ih =>
    obtain ⟨ha,hb⟩ := ih
    simp only [occurrences,drainTag,↓reduceIte,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
    split_ifs <;> omega

/-- The low-ternary account pays for L0 and L1, and the leading bit bounds L2
by L0 plus one. The coefficient three sharpens the common f1/f2 bound. -/
theorem f2_quadratic_budget (p : Nat → Word) (tags : Nat → Nat) (N : Nat)
    (h : ∀ i < N, TaggedStep (tags i) (p i) (p (i+1))) :
    let cap := binaryDigits (p 0) + 2 +
      3*(lowStock true (p 0) + occurrences tags (· == 4) N)
    2*(N + conversionBudget (p N)) ≤ 2*conversionBudget (p 0) +
      cap*(2*mass (p 0)+cap+3) := by
  dsimp only
  let o := occurrences tags (· == 1) N
  let cap := binaryDigits (p 0) + 2 +
    3*(lowStock true (p 0) + occurrences tags (· == 4) N)
  have h1 := odd_le_dynamic tags N
  have hs := binary_supply_exact p tags N h
  have hb := leading_bit_trace p tags N h
  have hbit := leadingBit_le_one (p 0)
  have hf := low_ternary_flow true p tags N h
  change lowStock true (p N) + _ = lowStock true (p 0) + occurrences tags (· == 4) N at hf
  obtain ⟨hp,hd⟩ := lead_partition tags N
  have hob : o ≤ cap := by dsimp [o,cap]; omega
  exact ((Arithmetic.odd_boundary_budget p tags N h).2).trans
    (Nat.add_le_add_left (Nat.mul_le_mul hob
      (show 2*mass (p 0)+o+3 ≤ 2*mass (p 0)+cap+3 by omega)) _)

#print axioms f2_quadratic_budget

end Collatz.Wave4.RewritingAndTiles.Matrices
