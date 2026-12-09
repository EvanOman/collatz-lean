import Collatz.Wave8.SixtyPlusCircuits
import Collatz.Wave8.Wave8RedTeam

/-!
# Wave 9A

Circuit budgets, reciprocal sums over cyclic windows, integer prefix tests and
four-circuit cofactor transport. The raw descent certificate uses 54-bit lanes.
-/
namespace Collatz.Wave9A
set_option quotPrecheck false
set_option Elab.async false


section FourCircuitCarry

set_option quotPrecheck false

open Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave5A Collatz.Wave5AGrowth Collatz.Wave6.HighCircuitExclusions
open Collatz.Theory.ChebyshevAndSharpPade

local elab "fourRef% " mod:ident n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore mod.getId.eraseMacroScopes n.getId.eraseMacroScopes)

local notation "D₄" => (1584963/1000000 : ℝ)
local notation "t₄" => (584962/1000000 : ℝ)
local notation "fourNonneg" => (fourRef% Collatz.Wave6.HighCircuitExclusions
  Collatz.Wave6.HighCircuitExclusions.block_height_nonneg)
local notation "fourDelta" => (fourRef% Collatz.Wave6.HighCircuitExclusions
  Collatz.Wave6.HighCircuitExclusions.delta_microunits)
local notation "fourFactors" => (fourRef% Collatz.Wave6.HighCircuitExclusions
  Collatz.Wave6.HighCircuitExclusions.consecutive_factors)

/-- Exact integral transport from the first cofactor to the fourth, with all three shifts. -/
theorem four_circuit_cofactor_carry {x y z w v : ℕ} {a b c d : Circuit}
    (f : a.Fits x y) (g : b.Fits y z) (h : c.Fits z w) (i : d.Fits w v) :
    let A := 2^(a.fall+b.rise)
    let B := 2^(b.fall+c.rise)
    let C := 2^(c.fall+d.rise)
    (A*B*C)*cofactor d w = 3^(a.rise+b.rise+c.rise)*cofactor a x +
      3^(b.rise+c.rise)*(2^a.fall-1) + 3^c.rise*A*(2^b.fall-1) + A*B*(2^c.fall-1) := by
  dsimp only
  have three := (three_circuit_cofactors f g h).2.2
  rw [Nat.mul_assoc _ _ (cofactor d w), fourFactors h i, Nat.mul_add,
    Nat.mul_left_comm _ (3^c.rise), three]
  simp only [pow_add]
  ring

private abbrev FourPower (A J : ℕ) := ∀ {t D k m d e : ℕ}, 0 < D → 0 < d → 0 < e →
    t = 3^k*d → t+D = 2^m*e → t ≤ 2^A*(max D (max d e))^J

/- The outgoing height is bounded by log₂ t because t = 2^fall*y+1. -/
private theorem outgoingWindow {A J : ℕ} (powBound : FourPower A J)
    {x y z : ℕ} {a b : Circuit} (f : a.Fits x y) (g : b.Fits y z) :
    bitHeight y ≤ A+J*(a.fall:ℝ) ∨ bitHeight y ≤ A+J*cofactorBits a x ∨
      bitHeight y ≤ A+J*cofactorBits b y := by
  let D := 2^a.fall-1
  let t := 3^a.rise*cofactor a x
  have ff := (fourRef% Collatz.Wave5.UnconditionalCircuits Collatz.Wave5AGrowth.edge_factors) f
  have gf := (fourRef% Collatz.Wave5.UnconditionalCircuits Collatz.Wave5AGrowth.edge_factors) g
  have hp := one_lt_pow₀ (by decide : 1 < (2:ℕ)) f.choose_spec.2.1.ne'
  have hd : 0 < D := by dsimp [D]; omega
  have ht : 0 < t := Nat.mul_pos (by positivity) ff.1
  have rel := powBound hd ff.1 gf.1 rfl (fourFactors f g).symm
  have yt : y+1 ≤ t := by
    change _ ≤ 3^a.rise*cofactor a x
    rw [← ff.2.2]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) _
  have logY : bitHeight y ≤ Real.logb 2 t := by
    apply Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity : 0 < (y:ℝ)+1)
    exact_mod_cast yt
  have L {u : ℕ} := (fourRef% Collatz.Theory.ChebyshevAndSharpPade
    Collatz.Theory.ChebyshevAndSharpPade.logb_of_product) (A:=A) (J:=J) (d:=u) ht
  rcases le_total (max (cofactor a x) (cofactor b y)) D with one | two
  · rw [max_eq_left one] at rel
    have fall : Real.logb 2 D ≤ a.fall := calc
      _ ≤ Real.logb 2 ((2:ℝ)^a.fall) := Real.logb_le_logb_of_le (by norm_num)
        (by exact_mod_cast hd) (by exact_mod_cast (Nat.sub_le (2^a.fall) 1))
      _ = _ := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2), mul_one]
    left
    linarith only [logY.trans (L hd rel),mul_le_mul_of_nonneg_left fall (Nat.cast_nonneg J)]
  · rw [max_eq_right two] at rel
    rcases le_total (cofactor a x) (cofactor b y) with lo | hi
    · rw [max_eq_right lo] at rel
      exact Or.inr (Or.inr (logY.trans (L gf.1 rel)))
    · rw [max_eq_left hi] at rel
      exact Or.inr (Or.inl (logY.trans (L ff.1 rel)))

private theorem edgeLoss4 {x y : ℕ} {c : Circuit} (f : c.Fits x y) :
    bitHeight y + t₄*cofactorBits c x + (c.fall:ℝ)-1 ≤ D₄*bitHeight x := by
  have cf := (fourRef% Collatz.Wave5.UnconditionalCircuits
    Collatz.Wave5AGrowth.cofactor_bits_nonneg) f
  have h := (fourRef% Collatz.Wave6.HighCircuitExclusions
    Collatz.Wave6.HighCircuitExclusions.step_dyadic_loss) f
  linarith only [h, mul_le_mul_of_nonneg_right fourDelta.2.le (fourNonneg x),
    mul_le_mul_of_nonneg_right (show t₄ ≤ delta-1 by linarith only [fourDelta.1]) cf]

private theorem edge4 {x y : ℕ} {c : Circuit} (f : c.Fits x y) :
    bitHeight y ≤ D₄*bitHeight x :=
  ((fourRef% Collatz.Wave6.HighCircuitExclusions Collatz.Wave6.HighCircuitExclusions.block_edge)
    f).2.trans (mul_le_mul_of_nonneg_right fourDelta.2.le (fourNonneg x))

private abbrev Pays4 (a b C : ℝ) (x y z : ℕ) := bitHeight y ≤ a*bitHeight x+C ∨
    bitHeight z ≤ b*bitHeight y+C

private theorem extractPay {A J : ℕ} (sep : FourPower A J)
    {x y z : ℕ} {a b : Circuit} (f : a.Fits x y) (g : b.Fits y z) :
    let H := bitHeight
    let u := cofactorBits a x
    let v := cofactorBits b y
    let j := (J:ℝ)
    (H y ≤ A+j*(a.fall:ℝ) ∨ H y ≤ A+j*u ∨ H y ≤ A+j*v) ∧
    H y + (a.fall:ℝ)-1 ≤ D₄*H x ∧ H y+t₄*u ≤ D₄*H x ∧ H z+t₄*v ≤ D₄*H y := by
  refine ⟨outgoingWindow sep f g, ?_, ?_, ?_⟩
  · have cf := (fourRef% Collatz.Wave5.UnconditionalCircuits
      Collatz.Wave5AGrowth.cofactor_bits_nonneg) f
    linarith only [edgeLoss4 f,cf]
  · have h : (1:ℝ) ≤ a.fall := by exact_mod_cast f.choose_spec.2.1
    linarith only [edgeLoss4 f,h]
  · have h : (1:ℝ) ≤ b.fall := by exact_mod_cast g.choose_spec.2.1
    linarith only [edgeLoss4 g,h]

private theorem effPay4 {x y z : ℕ} {a b : Circuit} (f : a.Fits x y) (g : b.Fits y z) :
    Pays4 (152139458/10^8) (154318000/10^8) 8 x y z := by
  obtain ⟨hw,hf,ha,hb⟩ := extractPay (@moving_shift_effective_pow) f g
  norm_num at hw
  rcases hw with hw | hw | hw
  · left; linarith only [hw,hf,edge4 f,fourNonneg x]
  · left; linarith only [hw,ha,fourNonneg x]
  · right; linarith only [hw,hb,fourNonneg y]

private theorem pntPay4 {A : ℕ} (sep : FourPower A 9)
    {x y z : ℕ} {a b : Circuit} (f : a.Fits x y) (g : b.Fits y z) :
    Pays4 (148823407/10^8) (151996723/10^8) (A+1) x y z := by
  obtain ⟨hw,hf,ha,hb⟩ := extractPay sep f g
  norm_num at hw
  rcases hw with hw | hw | hw
  · left; linarith only [hw,hf,fourNonneg x,Nat.cast_nonneg (α:=ℝ) A]
  · left; linarith only [hw,ha,fourNonneg x,Nat.cast_nonneg (α:=ℝ) A]
  · right; linarith only [hw,hb,fourNonneg y,Nat.cast_nonneg (α:=ℝ) A]

/-- The three overlapping windows give eight possible placements of loss. -/
theorem effective_four_height {x y z w v : ℕ} {a b c d : Circuit}
    (f : a.Fits x y) (g : b.Fits y z) (h : c.Fits z w) (i : d.Fits w v) :
    bitHeight v ≤ (1558383/1000000:ℝ)^4*bitHeight x+64 := by
  rcases effPay4 f g with r | r <;> rcases effPay4 g h with s | s <;>
    rcases effPay4 h i with t | t <;>
    linarith only [r,s,t,edge4 f,edge4 g,edge4 h,edge4 i,fourNonneg x]

private theorem pntFour {A : ℕ} (sep : FourPower A 9)
    {x y z w v : ℕ} {a b c d : Circuit}
    (f : a.Fits x y) (g : b.Fits y z) (h : c.Fits z w) (i : d.Fits w v) :
    bitHeight v ≤ (1543960/1000000:ℝ)^4*bitHeight x+8*(A+1) := by
  rcases pntPay4 sep f g with r | r <;> rcases pntPay4 sep g h with s | s <;>
    rcases pntPay4 sep h i with t | t <;>
    linarith only [r,s,t,edge4 f,edge4 g,edge4 h,edge4 i,fourNonneg x,Nat.cast_nonneg (α:=ℝ) A]

private theorem fourPath {q C : ℝ} (hq : 1 < q) (hC : 0 ≤ C)
    (block : ∀ {x y z w v : ℕ} {a b c d : Circuit}, a.Fits x y → b.Fits y z →
      c.Fits z w → d.Fits w v → bitHeight v ≤ q^4*bitHeight x+C)
    {x z : ℕ} {cs : List Circuit} (p : CircuitPath x cs z) (hx : 0<x) :
    let B := delta^3*(1+C/(q^4-1))*bitHeight x*q^cs.length
    bitHeight z ≤ B ∧ (circuitOdds cs:ℝ) ≤ cs.length*B := by
  have four {u v : ℕ} {as : List Circuit} (path : CircuitPath u as v) (len : as.length = 4) :
      bitHeight v ≤ q^4*bitHeight u+C := by
    cases path with
    | nil => simp at len
    | cons f t =>
      cases t with
      | nil => simp at len
      | cons g t =>
        cases t with
        | nil => simp at len
        | cons h t =>
          cases t with
          | nil => simp at len
          | cons i t =>
            cases t with
            | nil => exact block f g h i
            | cons _ _ => simp at len
  have hh := affine_block_chain (r:=4) (by decide) (one_lt_pow₀ hq (by decide : (4:ℕ)≠0))
    hC (@four) p hx
  simpa only [show (4:ℕ)-1=3 by decide,
    Real.pow_rpow_inv_natCast (by linarith : 0 ≤ q) (by decide : (4:ℕ) ≠ 0)] using hh

theorem effective_four_overlap_growth {x z : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs z) (hx : 0 < x) :
    let q : ℝ := 1558383/1000000
    let B := delta^3*(1+64/(q^4-1))*bitHeight x*q^cs.length
    bitHeight z ≤ B ∧ (circuitOdds cs:ℝ) ≤ cs.length*B :=
  fourPath (by norm_num) (by norm_num) (@effective_four_height) p hx

theorem pnt_four_overlap_growth : ∃ B : ℝ, 0 < B ∧ ∀ {x z : ℕ} {cs : List Circuit},
    CircuitPath x cs z → 0 < x → (circuitOdds cs:ℝ) ≤
      cs.length*(B*bitHeight x*(1543960/1000000:ℝ)^cs.length) := by
  obtain ⟨A,sep⟩ := moving_shift_sharp_pow
  let C : ℝ := 8*((A:ℝ)+1)
  let q : ℝ := 1543960/1000000
  refine ⟨delta^3*(1+C/(q^4-1)), ?_, fun p hx => ?_⟩
  · have hq : 0 < q^4-1 := by norm_num [q]
    have hd : 0 < delta := by linarith only [fourDelta.1]
    have hc : 0 ≤ C := by dsimp [C]; positivity
    positivity
  · exact (fourPath (q:=q) (C:=C) (by norm_num [q]) (by dsimp [C]; positivity)
      (@pntFour A (@sep)) p hx).2


/- Peeling the path backwards uses a single cheap last edge or a cheap
penultimate edge followed by an ordinary one. -/
private theorem backwardsOverlap {q a b C : ℝ} (hq : 3/2 ≤ q) (hc : 0 ≤ C)
    (single : b ≤ q) (double : D₄*a ≤ q^2)
    (pay : ∀ {x y z : ℕ} {e f : Circuit}, e.Fits x y → f.Fits y z → Pays4 a b C x y z)
    {x z : ℕ} {cs : List Circuit} (p : CircuitPath x cs z) :
    bitHeight z ≤ 2*(bitHeight x+2*C)*q^cs.length ∧
      (circuitOdds cs:ℝ) ≤ cs.length*(2*(bitHeight x+2*C)*q^cs.length) := by
  set M := 2*(bitHeight x+2*C)
  have mp : 0 ≤ M := by dsimp [M]; linarith only [fourNonneg x,hc]
  have qp : 0 ≤ q := by linarith
  have qq : 9/4 ≤ q^2 := by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤3/2) hq]
  have heights (n : ℕ) : ∀ (u : ℕ) (ds : List Circuit), ds.length = n →
      CircuitPath x ds u → bitHeight u + 2*C ≤ M*q^n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u ds length path
      by_cases empty : ds = []
      · subst ds
        cases path
        simp only [List.length_nil] at length
        subst n
        simp only [M,pow_zero,mul_one]
        linarith only [fourNonneg x,hc]
      obtain ⟨t,e,y,split,pre,last⟩ := (fourRef% Collatz.Wave5.UnconditionalCircuits
        Collatz.Wave5A.peelLast) path empty
      have n_eq : n = t.length+1 := by simp [←length,split]
      by_cases short : t = []
      · subst t
        cases pre
        rw [n_eq]
        simp only [M, List.length_nil, Nat.zero_add, pow_one]
        have mx : 0 ≤ bitHeight x+2*C := by linarith only [fourNonneg x,hc]
        nlinarith only [edge4 last, fourNonneg x,hc,mul_le_mul_of_nonneg_right hq mx]
      obtain ⟨r,f,w,tsplit,ini,pen⟩ := (fourRef% Collatz.Wave5.UnconditionalCircuits
        Collatz.Wave5A.peelLast) pre short
      have tn : t.length = r.length+1 := by simp [tsplit]
      rcases pay pen last with left | right
      · have bound := ih r.length (by omega) w r rfl ini
        have lifted := mul_le_mul_of_nonneg_right bound (sq_nonneg q)
        have edge := mul_le_mul_of_nonneg_left left (by norm_num : 0 ≤ D₄)
        have d := mul_le_mul_of_nonneg_right double (fourNonneg w)
        have add := mul_le_mul_of_nonneg_right qq hc
        rw [n_eq,tn,pow_succ,pow_succ]
        nlinarith only [lifted,edge,edge4 last,d,add,hc]
      · have bound := ih t.length (by omega) y t rfl pre
        have lifted := mul_le_mul_of_nonneg_right bound qp
        have edge := mul_le_mul_of_nonneg_right single (fourNonneg y)
        have add := mul_le_mul_of_nonneg_right hq hc
        rw [n_eq,pow_succ]
        nlinarith only [lifted,right,edge,add]
  have bound {u : ℕ} {ds : List Circuit} (path : CircuitPath x ds u) (len : ds.length ≤ cs.length) :
      bitHeight u ≤ M*q^cs.length :=
    (show bitHeight u ≤ bitHeight u+2*C by linarith).trans ((heights _ _ _ rfl path).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ q) len) mp))
  refine ⟨bound p le_rfl, (fourRef% Collatz.Wave6.HighCircuitExclusions
    Collatz.Wave6.HighCircuitExclusions.sum_rises_le) cs _ ?_⟩
  intro c mem
  obtain ⟨t,v,rfl⟩ := List.mem_iff_append.mp mem
  obtain ⟨y,pre,post⟩ := (fourRef% Collatz.Wave6.HighCircuitExclusions
    Collatz.Wave6.HighCircuitExclusions.block_split) p
  cases post with
  | cons e _ =>
    exact ((fourRef% Collatz.Wave6.HighCircuitExclusions
      Collatz.Wave6.HighCircuitExclusions.block_edge) e).1.trans (bound pre (by simp))

theorem effective_sustained_overlap {x z : ℕ} {cs : List Circuit} (p : CircuitPath x cs z) :
    let B := 2*(bitHeight x+16)*(1552854/1000000:ℝ)^cs.length
    bitHeight z ≤ B ∧ (circuitOdds cs:ℝ) ≤ cs.length*B :=
  by
    simpa only [show (2:ℝ)*8=16 by norm_num] using backwardsOverlap (q:=1552854/1000000) (a:=152139458/10^8) (b:=154318000/10^8)
      (by norm_num) (by norm_num : (0:ℝ) ≤ 8) (by norm_num) (by norm_num) (@effPay4) p

theorem pnt_sustained_overlap : ∃ C : ℝ, 0 ≤ C ∧ ∀ {x z : ℕ} {cs : List Circuit},
    CircuitPath x cs z →
      let B := 2*(bitHeight x+2*C)*(1535838/1000000:ℝ)^cs.length
      bitHeight z ≤ B ∧ (circuitOdds cs:ℝ) ≤ cs.length*B := by
  obtain ⟨A,sep⟩ := moving_shift_sharp_pow
  refine ⟨(A:ℝ)+1, by positivity, fun p => ?_⟩
  exact backwardsOverlap (q:=1535838/1000000) (a:=148823407/10^8) (b:=151996723/10^8)
    (by norm_num) (by positivity) (by norm_num) (by norm_num) (@pntPay4 A (@sep)) p

end FourCircuitCarry


section DenominatorCuts

open Collatz.Theory Collatz.Wave7.FiftyPlusCircuits
open Collatz.Wave8.RedTeam.Ghost
set_option quotPrecheck false
set_option maxRecDepth 4096
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

local elab "ghostRef% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave8.Wave8RedTeam
      (`Collatz.Wave8.RedTeam.Ghost ++ n.getId.eraseMacroScopes))

attribute [local irreducible] entry lap

/- At the 8D entry, the cleared denominator vanishes and the numerator
is a unit modulo five. This holds after multiplying by any nonzero residue. -/
private theorem ghostCoefficient {m n : ℤ} (h : (m:ℚ)*entry = n) : (m:ZMod 5) = 0 := by
  have rel := (ghostRef% cleared)
  have eq : m*lap.b = (lap.d-lap.a)*n := by
    exact_mod_cast (show (m:ℚ)*(lap.b:ℚ) = ((lap.d-lap.a:ℤ):ℚ)*n by
      linear_combination ((lap.d-lap.a:ℤ):ℚ)*h - (m:ℚ)*rel)
  have residues := (ghostRef% coeffs) (ghostRef% modFive)
  have md := congrArg (fun k : ℤ => (k:ZMod 5)) eq
  change ((m*lap.b:ℤ):ZMod 5) = (((lap.d-lap.a)*n:ℤ):ZMod 5) at md
  rw [Int.cast_mul,Int.cast_mul,Int.cast_sub,residues.2.2,residues.1,
    residues.2.1,sub_self,zero_mul] at md
  exact (mul_eq_zero.mp md).resolve_right (by decide : (4:ZMod 5) ≠ 0)

/-- The missing prime persists at every prefix, including all symmetry-aligned cuts. -/
theorem ghost_every_prefix_nonintegral (word : List ℕ) :
    ¬ ∃ z : ℤ, word.foldl (fun y d => gap d y) entry = z := by
  rintro ⟨z,h⟩
  have rel := (ghostRef% rational_affine) word entry
  rw [h] at rel
  have hz := ghostCoefficient (m:=(3:ℤ)^word.length)
    (n:=(2:ℤ)^word.sum*z-syrOffset word) (by push_cast; linarith only [rel])
  rw [Int.cast_pow,Int.cast_ofNat] at hz
  exact (pow_ne_zero _ (by decide : (3:ZMod 5) ≠ 0)) hz

/-- With the original gap-two anchor, any nonresonant prefix has a nonintegral
real displacement. This is a condition on the actual ordered word and prefix. -/
theorem ghost_displacement_nonintegral (word : List ℕ)
    (nonresonant : (3:ZMod 5)^word.length ≠ 2^word.sum) :
    ¬ ∃ z : ℤ, 3*word.foldl (fun y d => gap d y) entry + 1 - 4*gap 2 entry = z := by
  rintro ⟨z,h⟩
  have rel := (ghostRef% rational_affine) word entry
  have anchor : 4*gap 2 entry = 3*entry+1 := by unfold gap; ring
  have h' : 3*(word.foldl (fun y d => gap d y) entry - entry) = z := by
    linarith only [h,anchor]
  let m : ℤ := 3*((3:ℤ)^word.length-2^word.sum)
  have hz := ghostCoefficient (m:=m) (n:=(2:ℤ)^word.sum*z-3*syrOffset word) (by
    dsimp [m]
    push_cast
    linear_combination (2:ℚ)^word.sum*h' - 3*rel)
  dsimp [m] at hz
  push_cast at hz
  exact nonresonant (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by decide)))

set_option exponentiation.threshold 1024 in
private theorem interiorLarge (e : ℚ) (he : (2:ℚ)^792 < e) (word : List ℕ)
    (hw : word ∈ [[2,1],[2,1,1],[2,1,1,2]]) :
    (2:ℚ)^790 < 3*word.foldl (fun y d => gap d y) e + 1 - 4*gap 2 e := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl <;>
    simp only [List.foldl_cons,List.foldl_nil,gap] <;> linarith only [he]

/-- The three interior cuts passing modulo 19 and 23 have large positive
displacement and each individually precludes any integer representative. -/
theorem ghost_three_interior_separation (word : List ℕ)
    (hw : word ∈ [[2,1],[2,1,1],[2,1,1,2]]) :
    let D := 3*word.foldl (fun y d => gap d y) entry + 1 - 4*gap 2 entry
    (2:ℚ)^790 < D ∧ ¬ ∃ z : ℤ, D = z := by
  refine ⟨interiorLarge entry entry_height word hw, ghost_displacement_nonintegral word ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> decide

end DenominatorCuts


section FourQuarterFive

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

open Collatz.Wave7.FiftyPlusCircuits Collatz.Wave8A
set_option quotPrecheck false

local elab "fiveRef% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore `Collatz.Wave8.SixtyPlusCircuits
    (`Collatz.Wave8A ++ n.getId.eraseMacroScopes))

/-- The exact translation of one quarter over the field with five elements. -/
def quarterShift5 (q : ℕ) (edit : Bool) : ZMod 5 :=
  1 + (if edit then 3 else 0) - 2^(q%4)

private def Translates5 (f : CutArc (ZMod 5)) (s : ZMod 5) :=
  f.d = f.a ∧ f.b = f.d*s ∧ f.d ≠ 0

private theorem quarterAtFive (q : ℕ) (edit : Bool) :
    Translates5 (castArc 5 (ghostQuarter q edit)) (quarterShift5 q edit) := by
  have red : castArc 5 (ghostQuarter q edit) =
      CutArc.quarter 2 2 3 4 (q%4) edit := by
    unfold ghostQuarter
    apply (fiveRef% reduceGhostQuarter) (P:=4) <;> decide +kernel
  rw [red]
  unfold quarterShift5 Translates5
  have h := Nat.mod_lt q (by decide : 0 < 4)
  generalize q%4 = n at h ⊢
  interval_cases n <;> cases edit <;> decide

private theorem composeAtFive {f g : CutArc ℤ} {a b : ZMod 5}
    (one : Translates5 (castArc 5 f) a) (two : Translates5 (castArc 5 g) b) :
    Translates5 (castArc 5 (f.thenArc g)) (a+b) := by
  rw [(fiveRef% castArc_then)]
  obtain ⟨fd,fb,fn⟩ := one
  obtain ⟨gd,gb,gn⟩ := two
  refine ⟨by simp only [CutArc.thenArc,fd,gd], ?_, mul_ne_zero gn fn⟩
  dsimp only [CutArc.thenArc]
  rw [←gd,fb,gb]
  ring

/-- At every independent length lift the four-quarter transfer modulo five
is exactly a translation. It has a fixed residue iff the displayed sum is zero. -/
theorem four_quarter_mod_five_iff (a b c d : ℕ) (i j k l : Bool) :
    let lap := (((ghostQuarter a i).thenArc (ghostQuarter b j)).thenArc
      (ghostQuarter c k)).thenArc (ghostQuarter d l)
    let r := castArc 5 lap
    (∃ x : ZMod 5, r.d*x = r.a*x+r.b) ↔
      quarterShift5 a i+quarterShift5 b j+quarterShift5 c k+quarterShift5 d l=0 := by
  have h := composeAtFive (composeAtFive (composeAtFive (quarterAtFive a i)
    (quarterAtFive b j)) (quarterAtFive c k)) (quarterAtFive d l)
  obtain ⟨hd,hb,hn⟩ := h
  dsimp only
  constructor
  · rintro ⟨x,hx⟩
    rw [←hd,hb] at hx
    exact (mul_eq_zero.mp (by linear_combination -hx)).resolve_left hn
  · intro hz
    exact ⟨0, by simp only [hb,hz,mul_zero,add_zero]⟩

/-- A nonzero total shift forbids any integral entry, with arbitrary rational
values at the other three quarter boundaries. -/
theorem four_quarter_mod_five_obstruction {a b c d : ℕ} {i j k l : Bool} {x y z w : ℚ}
    (one : (ghostQuarter a i).Fits x y) (two : (ghostQuarter b j).Fits y z)
    (three : (ghostQuarter c k).Fits z w) (four : (ghostQuarter d l).Fits w x)
    (test : quarterShift5 a i+quarterShift5 b j+quarterShift5 c k+quarterShift5 d l ≠ 0) :
    ¬ ∃ n : ℤ, x = n := by
  rintro ⟨n,rfl⟩
  let lap := (((ghostQuarter a i).thenArc (ghostQuarter b j)).thenArc
    (ghostQuarter c k)).thenArc (ghostQuarter d l)
  have full : lap.Fits (n:ℚ) n := CutArc.fits_then
    (CutArc.fits_then (CutArc.fits_then one two) three) four
  change (lap.d:ℚ)*(n:ℚ) = (lap.a:ℚ)*(n:ℚ)+lap.b at full
  have hi : lap.d*n=lap.a*n+lap.b := by exact_mod_cast full
  apply test
  apply (four_quarter_mod_five_iff a b c d i j k l).1
  refine ⟨(n:ZMod 5), ?_⟩
  have red := congrArg (fun z : ℤ => (z:ZMod 5)) hi
  simpa only [castArc, Int.cast_mul, Int.cast_add] using red

end FourQuarterFive


section LargeQuarterLifts

set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

open Collatz.Wave7.FiftyPlusCircuits
set_option quotPrecheck false

local elab "liftGhost% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave8.Wave8RedTeam
      (`Collatz.Wave8.RedTeam.Ghost ++ n.getId.eraseMacroScopes))

private theorem nearOne {r : ℚ} {T : ℝ} (er : Real.exp (-T)=(r:ℝ))
    (hT : 0<T ∧ T < 1/2^800) : (3/4:ℚ)<r ∧ r<1 := by
  constructor
  · apply (Rat.cast_lt (K:=ℝ)).mp
    norm_num only [Rat.cast_div, Rat.cast_ofNat]
    have he := Real.add_one_le_exp (-T)
    rw [er] at he
    linarith only [he,hT.2,show (1:ℝ)/2^800 < 1/4 by norm_num]
  · apply (Rat.cast_lt (K:=ℝ)).mp
    rw [Rat.cast_one,←er,Real.exp_lt_one_iff]
    linarith only [hT.1]

private theorem normalizedQuarter (a b c d : ℤ) (q : ℕ) (e : Bool) {x y : ℚ}
    (hb : (b:ℚ) ≠ 0) (hd : (d:ℚ) ≠ 0) (f : (CutArc.quarter a b c d q e).Fits x y) :
    y = ((a:ℚ)/b)^q*x + 1 +
      (if e then (47/9:ℚ) else 5)*((a:ℚ)/b)^q - 6*((c:ℚ)/d)^q := by
  cases e <;> simp only [CutArc.Fits,CutArc.quarter,Bool.false_eq_true,ite_true,ite_false,
    Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_ofNat] at f ⊢ <;>
    simp only [div_pow] <;> field_simp [hb,hd] <;> linarith only [f]

private abbrev LowerUpper (x y : ℚ) := (∀ t ≤ 1, t ≤ x → t < y) ∧
    ∀ t ≥ 2, x ≤ t → y < t

private theorem smallSlopeEdge {x y r h c : ℚ} (rh : h < r) (hp : 0 ≤ h)
    (small : r < 1/8) (cl : 5 ≤ c) (cu : c ≤ 6)
    (eq : y = r*x+1+c*r-6*h) : LowerUpper x y := by
  have rp := hp.trans_lt rh
  constructor
  · intro t ht hx
    nlinarith only [eq, mul_nonneg (sub_nonneg.mpr hx) rp.le,
      mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 1-r by linarith),
      mul_nonneg (sub_nonneg.mpr cl) rp.le,rh]
  · intro t ht hx
    nlinarith only [eq, mul_nonneg (sub_nonneg.mpr hx) rp.le,
      mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 1-r by linarith),
      mul_nonneg (sub_nonneg.mpr cu) rp.le,small,hp]

private theorem closedBand {x y z w : ℚ}
    (a : LowerUpper x y) (b : LowerUpper y z) (c : LowerUpper z w) (d : LowerUpper w x) :
    1 < x ∧ x < 2 := by
  constructor
  · by_contra! hx
    exact lt_irrefl x (d.1 x hx (c.1 x hx (b.1 x hx (a.1 x hx le_rfl).le).le).le)
  · by_contra! hx
    exact lt_irrefl x (d.2 x hx (c.2 x hx (b.2 x hx (a.2 x hx le_rfl).le).le).le)

/-- Once all four lengths are sufficiently large, all four boundary phases
lie strictly between one and two, for every edit pattern and all residue lifts. -/
theorem cofinal_quarter_lifts_in_unit_interval :
    ∃ N : ℕ, ∀ {a b c d : ℕ} {i j k l : Bool} {x y z w : ℚ},
      N ≤ a → N ≤ b → N ≤ c → N ≤ d →
      (ghostQuarter a i).Fits x y → (ghostQuarter b j).Fits y z →
      (ghostQuarter c k).Fits z w → (ghostQuarter d l).Fits w x →
      (1<x ∧ x<2) ∧ (1<y ∧ y<2) ∧ (1<z ∧ z<2) ∧ (1<w ∧ w<2) := by
  let K := (liftGhost% K)
  let S := (liftGhost% S)
  let L := (liftGhost% L)
  let r : ℚ := 3^K/2^S
  let h : ℚ := 3^L/4^L
  have gap : 0 < (S:ℝ)*Real.log 2-(K:ℝ)*Real.log 3 ∧
      (S:ℝ)*Real.log 2-(K:ℝ)*Real.log 3 < 1/2^800 := (liftGhost% closeLogs)
  have er : Real.exp ((K:ℝ)*Real.log 3-(S:ℝ)*Real.log 2) = (r:ℝ) := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Real.exp_log (by norm_num)]
    dsimp only [r]
    push_cast
    rfl
  obtain ⟨rlow,rhi⟩ := nearOne (r:=r) (T:=(S:ℝ)*Real.log 2-(K:ℝ)*Real.log 3)
    (by simpa only [neg_sub] using er) gap
  have rp : 0 < r := (by norm_num : (0:ℚ)<3/4).trans rlow
  have hsmall : h ≤ 3/4 := by
    have hl : 1 ≤ L := by decide
    simpa only [h,←div_pow,pow_one] using
      (pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 3/4) (by norm_num) hl)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℚ)<1/8) rhi
  refine ⟨n+1, ?_⟩
  have step {q : ℕ} {e : Bool} {u v : ℚ} (hq : n+1 ≤ q) (f : (ghostQuarter q e).Fits u v) :
      LowerUpper u v := by
    have hq' : 0 < q := by omega
    have sr : r^q < 1/8 := (pow_le_pow_of_le_one rp.le rhi.le (show n ≤ q by omega)).trans_lt hn
    have hp : 0 ≤ h := by dsimp [h]; positivity
    have hs : h^q < r^q := pow_lt_pow_left₀ (hsmall.trans_lt rlow) hp hq'.ne'
    have eq := normalizedQuarter _ _ _ _ q e (x:=u) (y:=v)
      (by positivity : (((2:ℤ)^S:ℤ):ℚ) ≠ 0) (by positivity : (((4:ℤ)^L:ℤ):ℚ) ≠ 0) f
    have eqa : v = r^q*u+1+(if e then (47/9:ℚ) else 5)*r^q-6*h^q := by
      simpa only [r,h,Int.cast_pow,Int.cast_ofNat] using eq
    exact smallSlopeEdge hs (pow_nonneg hp q) sr (by cases e <;> norm_num)
      (by cases e <;> norm_num) eqa
  intro a b c d i j k l x y z w ha hb hc hd f g e p
  have a' := step ha f
  have b' := step hb g
  have c' := step hc e
  have d' := step hd p
  exact ⟨closedBand a' b' c' d', closedBand b' c' d' a', closedBand c' d' a' b',
    closedBand d' a' b' c'⟩

local elab "fourCast% " name:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore `Collatz.Wave8.SixtyPlusCircuits
    (`Collatz.Wave8A ++ name.getId.eraseMacroScopes))


private theorem shiftBound {r G T : ℝ} (rp : 0 ≤ r) (gp : 0 < G)
    (ex : Real.exp T * r = 1) (sep : 1/G ≤ T) : 1 ≤ (1-r)*(G+1) := by
  have gr : 1 ≤ T*G := (div_le_iff₀ gp).mp sep
  have a := mul_le_mul_of_nonneg_right (Real.add_one_le_exp T) rp
  rw [ex] at a
  nlinarith only [mul_le_mul_of_nonneg_right a gp.le, mul_le_mul_of_nonneg_right gr rp]

private theorem upperCycle {x y z w U : ℚ}
    (a : ∀ t ≥ U, x ≤ t → y < t) (b : ∀ t ≥ U, y ≤ t → z < t)
    (c : ∀ t ≥ U, z ≤ t → w < t) (d : ∀ t ≥ U, w ≤ t → x < t) : x < U := by
  by_contra! hx
  exact lt_irrefl x (d x hx (c x hx (b x hx (a x hx le_rfl).le).le).le)

private theorem intervalLiftEdge {u v A B C G r : ℚ} (ap : 0≤A) (bp : 0≤B) (ba : B<A)
    (ar : A≤r) (rh : r≤1) (cl : 5≤C) (cu : C≤6) (gp : 0≤G)
    (sr : 1 ≤ (1-r)*(G+1)) (eq : v = A*u+1+C*A-6*B) :
    (∀ t ≤ 1, t ≤ u → t<v) ∧ ∀ t ≥ 8*(G+1), u ≤ t → v<t := by
  constructor
  · intro t ht hu
    nlinarith only [eq,mul_nonneg (sub_nonneg.mpr hu) ap,
      mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (ar.trans rh)),
      mul_nonneg (sub_nonneg.mpr cl) ap,ba]
  · intro t ht hu
    have hs := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (ar.trans rh))
    have gg := mul_nonneg (sub_nonneg.mpr ar) (show 0≤G+1 by linarith)
    nlinarith only [eq,hs,sr,gg, mul_nonneg (sub_nonneg.mpr hu) ap,
      mul_nonneg (sub_nonneg.mpr cu) ap,ar.trans rh,bp]

private theorem realLiftRange {a b c d : ℕ} {i j k l : Bool} {x y z w : ℚ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (fa : (ghostQuarter a i).Fits x y) (fb : (ghostQuarter b j).Fits y z)
    (fc : (ghostQuarter c k).Fits z w) (fd : (ghostQuarter d l).Fits w x) :
    1<x ∧ x < 8*((((liftGhost% K):ℕ):ℚ)^18+1) := by
  let K := (liftGhost% K)
  let S := (liftGhost% S)
  let L := (liftGhost% L)
  let r : ℚ := 3^K/2^S
  let h : ℚ := 3^L/4^L
  let G : ℚ := K^18
  let T : ℝ := (S:ℝ)*Real.log 2-(K:ℝ)*Real.log 3
  have gap : 0 < T ∧ T < 1/2^800 := (liftGhost% closeLogs)
  have er : Real.exp (-T) = (r:ℝ) := by
    rw [show -T = (K:ℝ)*Real.log 3-(S:ℝ)*Real.log 2 by dsimp [T]; ring, Real.exp_sub,
      Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    simp [r]
  have rp : 0 < r := by dsimp [r]; positivity
  have gp : 0 < G := by dsimp [G]; exact pow_pos (by exact_mod_cast (show 0<K by decide)) _
  obtain ⟨rr,rh⟩ := nearOne er gap
  have hl : h < r := by
    have lp : 1 ≤ L := by decide
    exact (show h ≤ 3/4 by simpa only [h,←div_pow,pow_one] using
      (pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 3/4) (by norm_num) lp)).trans_lt rr
  have sr : 1 ≤ (1-r)*(G+1) := by
    have sep := Collatz.Theory.ChebyshevAndSharpPade.two_log_power_bound_eighteen_of_two_le
      S K (by decide)
    change _ ≤ |T| at sep
    rw [abs_of_pos gap.1] at sep
    have a : 1 ≤ (1-(r:ℝ))*((G:ℝ)+1) := by
      apply shiftBound (T:=T) (by exact_mod_cast rp.le) (by exact_mod_cast gp) _ _
      · rw [←er,←Real.exp_add,add_neg_cancel,Real.exp_zero]
      · simpa [G] using sep
    exact_mod_cast a
  have step {q : ℕ} (pos : 0<q) {e : Bool} {u v : ℚ} (fit : (ghostQuarter q e).Fits u v) :
      (∀ t ≤ 1, t ≤ u → t<v) ∧ ∀ t ≥ 8*(G+1), u ≤ t → v<t := by
    have eq := normalizedQuarter _ _ _ _ q e (x:=u) (y:=v)
      (by positivity : (((2:ℤ)^S:ℤ):ℚ) ≠ 0) (by positivity : (((4:ℤ)^L:ℤ):ℚ) ≠ 0) fit
    let C : ℚ := if e then 47/9 else 5
    have eqa : v = r^q*u+1+C*r^q-6*h^q := by
      simpa only [r,h,C,Int.cast_pow,Int.cast_ofNat] using eq
    have cl : 5 ≤ C := by cases e <;> norm_num [C]
    have cu : C ≤ 6 := by cases e <;> norm_num [C]
    have rq : r^q ≤ r := by simpa only [pow_one] using pow_le_pow_of_le_one rp.le rh.le pos
    have hp : 0 ≤ h := by dsimp [h]; positivity
    have hs := pow_lt_pow_left₀ hl hp pos.ne'
    have rqp := pow_pos rp q
    have hqp := pow_nonneg hp q
    exact intervalLiftEdge rqp.le hqp hs rq rh.le cl cu gp.le sr eqa
  obtain ⟨a₁,a₂⟩ := step ha fa
  obtain ⟨b₁,b₂⟩ := step hb fb
  obtain ⟨c₁,c₂⟩ := step hc fc
  obtain ⟨d₁,d₂⟩ := step hd fd
  refine ⟨?_,upperCycle a₂ b₂ c₂ d₂⟩
  by_contra! hx
  exact lt_irrefl x (d₁ x hx (c₁ x hx (b₁ x hx (a₁ x hx le_rfl).le).le).le)

set_option exponentiation.threshold 12000

private theorem cubeVanish {M e : ℕ} (hm : M = 3^10000) (he : 10000 ≤ e) :
    (3:ZMod M)^e = 0 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [pow_add]
  have zero : (3:ZMod M)^10000 = 0 := calc
    _ = ((3^10000:ℕ):ZMod M) := by rw [Nat.cast_pow,Nat.cast_ofNat]
    _ = (M:ZMod M) := congrArg (fun n : ℕ => (n:ZMod M)) hm.symm
    _ = 0 := ZMod.natCast_self M
  rw [zero,zero_mul]

private def LiftTail (M : ℕ) (f : CutArc ℤ) (n : ℕ) : Prop :=
  let r := Collatz.Wave8A.castArc M f
  r.a = 0 ∧ r.b = r.d ∧ ∃ u : ZMod M, IsUnit u ∧ r.d = 9^n*u

private theorem liftTailOne {M q : ℕ} (hm : M = 3^10000) (hq : 0 < q) (e : Bool) :
    LiftTail M (ghostQuarter q e) 1 := by
  let K := (liftGhost% K)
  let S := (liftGhost% S)
  let L := (liftGhost% L)
  have zeroK := cubeVanish hm (e:=K) (by decide)
  have zeroL := cubeVanish hm (e:=L) (by decide)
  have cop2 : Nat.Coprime 2 M := hm ▸ (by decide : Nat.Coprime 2 3).pow_right _
  have cop4 : Nat.Coprime 4 M := hm ▸ (by decide : Nat.Coprime 4 3).pow_right _
  have two : IsUnit (2:ZMod M) := (ZMod.isUnit_iff_coprime 2 M).2
    cop2
  have four : IsUnit (4:ZMod M) := (ZMod.isUnit_iff_coprime 4 M).2
    cop4
  have red : Collatz.Wave8A.castArc M (ghostQuarter q e) =
      CutArc.quarter ((3:ZMod M)^K) (2^S) (3^L) (4^L) q e := by
    cases e <;> simp [Collatz.Wave8A.castArc,ghostQuarter,CutArc.quarter,K,S,L]
  unfold LiftTail
  rw [red,zeroK,zeroL]
  refine ⟨?_,?_,_,((two.pow S).pow q).mul ((four.pow L).pow q), ?_⟩
  · simp only [CutArc.quarter,zero_pow hq.ne',zero_mul,mul_zero]
  · simp only [CutArc.quarter,zero_pow hq.ne',zero_mul,mul_zero,add_zero,sub_zero]
  · dsimp only [CutArc.quarter]; rw [pow_one,mul_assoc]

private theorem liftTailThen {M : ℕ} {f g : CutArc ℤ} {n m : ℕ} (hf : LiftTail M f n) (hg : LiftTail M g m) :
    LiftTail M (f.thenArc g) (n+m) := by
  obtain ⟨fa,fb,u,hu,fd⟩ := hf
  obtain ⟨ga,gb,v,hv,gd⟩ := hg
  unfold LiftTail
  rw [(show Collatz.Wave8A.castArc M (f.thenArc g) = _ from (fourCast% castArc_then) M f g)]
  refine ⟨?_,?_,_,hv.mul hu, ?_⟩
  · simp only [CutArc.thenArc,ga,zero_mul]
  · simp only [CutArc.thenArc,ga,zero_mul,zero_add,gb]
  · dsimp only [CutArc.thenArc]; rw [gd,fd,pow_add]; ring

/-- All positive lifts of this edited or unedited four-quarter class fail
integrality. The final long gap-two tail forces a 3-adic residue which lies
outside the actual interval of possible positive integral entries. -/
theorem no_integral_four_quarter_lift {a b c d : ℕ} {i j k l : Bool} {x y z w : ℚ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (fa : (ghostQuarter a i).Fits x y) (fb : (ghostQuarter b j).Fits y z)
    (fc : (ghostQuarter c k).Fits z w) (fd : (ghostQuarter d l).Fits w x) :
    ¬ ∃ n : ℤ, x=n := by
  rintro ⟨n,rfl⟩
  let f := (((ghostQuarter a i).thenArc (ghostQuarter b j)).thenArc
    (ghostQuarter c k)).thenArc (ghostQuarter d l)
  generalize hm : (3^10000:ℕ) = M
  obtain ⟨lo,hi⟩ := realLiftRange ha hb hc hd fa fb fc fd
  have fixed : f.Fits (n:ℚ) n := CutArc.fits_then
    (CutArc.fits_then (CutArc.fits_then fa fb) fc) fd
  change (f.d:ℚ)*(n:ℚ) = (f.a:ℚ)*(n:ℚ)+f.b at fixed
  have eq : f.d*n=f.a*n+f.b := by exact_mod_cast fixed
  have tail : LiftTail M f 4 :=
    liftTailThen (liftTailThen (liftTailThen (liftTailOne hm.symm ha i) (liftTailOne hm.symm hb j))
      (liftTailOne hm.symm hc k)) (liftTailOne hm.symm hd l)
  obtain ⟨aa,bb,u,hu,dd⟩ := tail
  have cast := congrArg (fun t : ℤ => (t:ZMod M)) eq
  change (f.a:ZMod M) = 0 at aa
  change (f.b:ZMod M) = f.d at bb
  change (f.d:ZMod M) = 9^4*u at dd
  change ((f.d*n:ℤ):ZMod M) = ((f.a*n+f.b:ℤ):ZMod M) at cast
  rw [Int.cast_mul,Int.cast_add,Int.cast_mul,aa,zero_mul,zero_add,bb,dd] at cast
  have z : (9^4*((n:ZMod M)-1)) = 0 :=
    hu.mul_left_cancel (by linear_combination cast)
  have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (9^4*(n-1)) M).mp
    (by simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_sub,Int.cast_one]; exact z)
  have hp : 0 < 9^4*(n-1) := by
    have hh : (1:ℤ)<n := by exact_mod_cast lo
    omega
  have hi' : n < 8*((((liftGhost% K):ℕ):ℤ)^18+1) :=
    Int.cast_lt.mp (show (n:ℚ) < ((8*((((liftGhost% K):ℕ):ℤ)^18+1):ℤ):ℚ) by
      simpa only [Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_ofNat,Int.cast_one,Int.cast_natCast] using hi)
  have room : (9:ℤ)^4*(8*((((liftGhost% K):ℕ):ℤ)^18+1)) < (M:ℤ) := by rw [←hm]; decide +kernel
  have small : 9^4*(n-1) < (M:ℤ) := by omega
  exact hp.ne' (Int.eq_zero_of_dvd_of_nonneg_of_lt hp.le small dvd)

end LargeQuarterLifts

section HistoricThreshold
open Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave5A Collatz.Wave6.HighCircuitExclusions Collatz.Wave7.FiftyPlusCircuits Collatz.Wave8A

set_option quotPrecheck false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

local elab "p5% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.UnconditionalCircuits
      (`Collatz.Wave5A ++ n.getId.eraseMacroScopes))

local elab "p6% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave6.HighCircuitExclusions
      (`Collatz.Wave6.HighCircuitExclusions ++ n.getId.eraseMacroScopes))

local elab "p7% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave7.FiftyPlusCircuits
      (`Collatz.Wave7.FiftyPlusCircuits ++ n.getId.eraseMacroScopes))

local elab "p8% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave8.SixtyPlusCircuits
      (`Collatz.Wave8A ++ n.getId.eraseMacroScopes))

local notation "Open₉" => (p5% OpenBudget)
local notation "High₉" => (p5% highCount)
local notation "Linear₉" => (p8% LinearArc)


private theorem wideB46 (j : ℕ) : Open₉ 46 (j+57) (100002450+effectiveRiseBudget j 58509000) := by
  intro x y cs q low len
  by_cases short : cs.length ≤ 2
  · have charge := (p5% tail_budget) 46 2 20
      (fun i hi => by interval_cases i <;> decide +kernel) q low short
    omega
  let a := cs.take 3
  let b := cs.drop 3
  have eq : a++b=cs := List.take_append_drop _ _
  obtain ⟨z,front,back⟩ := (p6% block_split) (eq.symm ▸ q)
  have asz : a.length=3 := by simp [a]; omega
  have bsz : b.length≤j+54 := by simp [b]; omega
  have left := (p8% sparseThree) front low asz
  have right := (p8% tailTen) back left.2 bsz
  rw [←eq]
  simp only [circuitOdds,List.map_append,List.sum_append] at *
  omega

private theorem wideB39 (j : ℕ) : Open₉ 39 (j+58) (100002450+effectiveRiseBudget j 58509000) := by
  intro x y cs q low len
  by_cases short : cs.length ≤ 3
  · have charge := (p5% tail_budget) 39 3 20
      (fun i hi => by interval_cases i <;> decide +kernel) q low short
    omega
  let a := cs.take 4
  let b := cs.drop 4
  have eq : a++b=cs := List.take_append_drop _ _
  obtain ⟨z,front,back⟩ := (p6% block_split) (eq.symm ▸ q)
  have asz : a.length=4 := by simp [a]; omega
  have bsz : b.length≤j+54 := by simp [b]; omega
  have left := (p8% sparseFour) front low asz
  have right := (p8% tailTen) back left.2 bsz
  rw [←eq]
  simp only [circuitOdds,List.map_append,List.sum_append] at *
  omega

private theorem historicDeficit {B h M x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (size : cs.length≤M) (b : B≤49) (hmin : 64≤h) (hmax : h≤66) (hm : h+1≤M)
    (mm : M≤70) (big : 6586818670≤circuitOdds cs)
    (shortCap : Open₉ B h 3712000000) (longCap : Open₉ B (h+1) 5805000000) :
    (cs.length:ℝ)-(High₉ (2^B) (circuitValleys x cs):ℝ) ≤ M-(h+1:ℝ) := by
  by_cases short : cs.length ≤ h+1
  · have all := (p5% floorOfBudget) p short (lt_of_lt_of_le (by decide : 5805000000<6586818670) big) longCap
    have H : High₉ (2^B) (circuitValleys x cs)=(circuitValleys x cs).length := (p8% allHighCount) all
    rw [H,(p5% valley_len)]
    have hs : (h:ℝ)+1≤M := by exact_mod_cast hm
    linarith
  have cnt := (p7% countHigh) (T:=2^B) (B:=B) (h:=h) (E:=94000000) p (by omega)
    (by exact (show cs.length*B+h*94000000<circuitOdds cs from
      (Nat.add_le_add (Nat.mul_le_mul (size.trans mm) b) (Nat.mul_le_mul_right _ hmax)).trans_lt
        (lt_of_lt_of_le (by decide : 70*49+66*94000000<6586818670) big))) (by
      intro u v ds q low nz len
      by_cases one : ds.length≤1
      · have charge := (p5% tail_budget) B 1 1
          (fun i hi => by interval_cases i <;> decide +kernel) q low one
        omega
      by_cases small : ds.length≤54
      · have pay := (p7% excursion49_54) q (low.trans_le (Nat.pow_le_pow_right (by decide) b)) nz small
        omega
      by_cases near : ds.length ≤ h
      · have pay := shortCap q low near
        omega
      have pay := longCap q low len
      omega)
  have hc : (h:ℝ)+1≤High₉ (2^B) (circuitValleys x cs) := by exact_mod_cast cnt
  have sz : (cs.length:ℝ)≤M := by exact_mod_cast size
  linarith

private theorem finishHistoric {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 70) (floor : ∀ v∈circuitValleys x cs, 2^49 ≤ v) :
    False := by
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) floor).1
  obtain ⟨a,b,c,d⟩ := (p7% growthLogs)
  have high : 10^12 < circuitOdds cs := by
    apply linear_gap_cutoff (p:=1193652440098) (q:=753110839881) (by decide) hk pos
      ((p7% commonGap) p ne size (by decide) floor)
    · push_cast; linarith only [a,b,c,d]
    · norm_num; linarith only [a,b,c,d]
  have small : 30602300+effectiveRiseBudget 20 17909000 < 10^12 := by decide +kernel
  have f84 := (p5% floorOfBudget) p size (small.trans high)
    ((p8% from84) (m:=20) (fun q low len => open_overlap_rise_budget q len ((p5% bits_of_cap) low)))
  have big : 13*10^21 < circuitOdds cs := by
    apply linear_gap_cutoff (p:=12261796429850908150604) (q:=7736332199829210068325)
      (by decide) hk pos ((p7% commonGap) p ne size (by decide) f84)
    · push_cast; linarith only [a,b,c,d]
    · norm_num; linarith only [a,b,c,d]
  have upper := ((t8_rotation_ceilings p ne).1 (by omega)).2
  omega


private theorem historicCore {F M x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs≠[]) (size : cs.length≤M) (floor : ∀ v∈circuitValleys x cs, F≤v)
    (fpos : 0<F) (fb : F≤2^39) (lo : 67≤M) (hi : M≤69)
    (initial : (M:ℝ)/F ≤ 175/100000000000)
    (middle : ((M:ℝ)-55)/F+55/(2:ℝ)^49 ≤ 1/10000000000)
    (final : ((M:ℝ)-67)/F+1/(2:ℝ)^39+1/(2:ℝ)^46+65/(2:ℝ)^49 ≤ 1/100000000000) :
    False := by
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne fpos floor).1
  have four := (p7% cut397573379) hk pos (((p7% commonGap) p ne size fpos floor).trans_le initial)
  have count : (cs.length:ℝ)-(High₉ (2^49) (circuitValleys x cs):ℝ) ≤ M-(55:ℝ) := by
    by_cases short : cs.length≤54
    · have cheap : Open₉ 49 54 397573378 := by
        intro a b ds q low len
        by_cases nil : ds=[]
        · simp [nil,circuitOdds]
        have pay := (p7% excursion49_54) q low (List.length_pos_iff.mpr nil) len
        omega
      have all := (p5% floorOfBudget) p short (by omega : 397573378<circuitOdds cs) cheap
      have H : High₉ (2^49) (circuitValleys x cs)=(circuitValleys x cs).length := (p8% allHighCount) all
      rw [H,(p5% valley_len)]
      have hl : (67:ℝ)≤M := by exact_mod_cast lo
      linarith
    have cnt := (p7% countHigh) (h:=54) p (by omega)
      (by omega : cs.length*49+54*3120000<circuitOdds cs) (fun q l n k => (p8% linear49a) q l n k)
    have hc : (55:ℝ)≤High₉ (2^49) (circuitValleys x cs) := by exact_mod_cast cnt
    have sz : (cs.length:ℝ)≤M := by exact_mod_cast size
    linarith
  have sum := (p5% reciprocal_by_count) (T:=2^49) fpos (by decide) floor
  rw [(p5% valley_len)] at sum
  obtain ⟨l,u,a,b⟩ := (p5% narrow_logs)
  have L : (0:ℝ)<F := by exact_mod_cast fpos
  have RF : (F:ℝ)≤2^39 := by exact_mod_cast fb
  have ratio : 0≤1/(F:ℝ)-1/2^49 := by
    have h := one_div_le_one_div_of_le L (RF.trans (by norm_num : (2:ℝ)^39≤2^49))
    linarith
  have sz : (cs.length:ℝ)≤M := by exact_mod_cast size
  have big : 6586818670≤circuitOdds cs := by
    apply directed_gap_cutoff (p:=9809721694) (q:=6189245291) (P:=630138897) (Q:=397573379)
      (by decide) hk (by decide) (by push_cast; linarith only [l,u,a,b]) pos
    apply (individual_reciprocal_gap p ne).trans_le (sum.trans ?_)
    have bound := mul_le_mul_of_nonneg_right count ratio
    have lsz := div_le_div_of_nonneg_right sz (by norm_num : (0:ℝ)≤2^49)
    norm_num only [Nat.reducePow,Nat.cast_ofNat] at count bound lsz ⊢
    have mid := middle
    norm_num [logGap] at mid ⊢
    have gap : (1:ℝ)/10000000000 ≤ 630138897*Real.log 2-397573379*Real.log 3 := by linarith only [l,u,a,b]
    linear_combination (norm := (ring_nf; exact le_rfl)) bound + lsz + mid + gap
  have hlo := historicDeficit (B:=39) (h:=66) p size (by decide) (by decide) (by decide)
    (by omega) (by omega) big
    (fun q l n => (wideB39 8 q l n).trans (by decide +kernel))
    (fun q l n => (wideB39 9 q l n).trans (by decide +kernel))
  have hmid := historicDeficit (B:=46) (h:=65) p size (by decide) (by decide) (by decide)
    (by omega) (by omega) big
    (fun q l n => (wideB46 8 q l n).trans (by decide +kernel))
    (fun q l n => (wideB46 9 q l n).trans (by decide +kernel))
  have hhigh := historicDeficit (B:=49) (h:=64) p size (by decide) (by decide) (by decide)
    (by omega) (by omega) big
    (fun q l n => ((p8% ten49) 8 q l n).trans (by decide +kernel))
    (fun q l n => ((p8% ten49) 9 q l n).trans (by decide +kernel))

  have mix := (p8% fourBands) (R:=2^39) (T:=2^46) (U:=2^49) fpos fb (by decide) (by decide) _ floor
  rw [(p5% valley_len)] at mix
  have r0 : 0≤1/(F:ℝ)-1/2^39 := sub_nonneg.mpr (one_div_le_one_div_of_le L RF)
  have r1 : (0:ℝ)≤1/2^39-1/2^46 := by norm_num
  have r2 : (0:ℝ)≤1/2^46-1/2^49 := by norm_num
  have h0 := mul_le_mul_of_nonneg_right hlo r0
  have h1 := mul_le_mul_of_nonneg_right hmid r1
  have h2 := mul_le_mul_of_nonneg_right hhigh r2
  have h3 := div_le_div_of_nonneg_right sz (by norm_num : (0:ℝ)≤2^49)
  have huge : 72057431991≤circuitOdds cs := by
    apply directed_gap_cutoff (p:=103768467013) (q:=65470613321) (P:=10439860591) (Q:=6586818670)
      (by decide) hk (by decide) (by push_cast; linarith only [l,u,a,b]) pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow,Nat.cast_ofNat] at h0 h1 h2 h3 ⊢
    have fin := final
    norm_num [logGap] at fin ⊢
    have gap : (1:ℝ)/100000000000 ≤ 10439860591*Real.log 2-6586818670*Real.log 3 := by linarith only [l,u,a,b]
    linear_combination (norm := (ring_nf; exact le_rfl)) h0 + h1 + h2 + h3 + fin + gap
  apply finishHistoric p ne (size.trans (by omega))
  apply (p5% floorOfBudget) p (size.trans hi) _ ((p8% ten49) 13)
  exact lt_of_lt_of_le (by decide +kernel : 100002361+effectiveRiseBudget 13 58509000<72057431991) huge

/-- A certified valley floor of 2^37 suffices to exclude 68 maximal circuits. -/
theorem sixty_eight_of_valley_floor (floor : (p8% ValleyFloor) (2^37)) {x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs≠[]) (size : cs.length≤68) : x=1 := by
  by_contra nx
  exact historicCore p ne size (floor p ne nx) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)

/-- The same estimates reach 69 maximal circuits with a valley floor of 2^38. -/
theorem sixty_nine_of_valley_floor (floor : (p8% ValleyFloor) (2^38)) {x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs≠[]) (size : cs.length≤69) : x=1 := by
  by_contra nx
  exact historicCore p ne size (floor p ne nx) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)

/-- Transfer an exclusive raw convergence bound to the 68-circuit exclusion. -/
theorem sixty_eight_of_raw (raw : ∀ {z : ℕ}, 0<z → z<2^37 → ∃ t, iter t z=1)
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ []) (size : cs.length ≤ 68) :
    x=1 := sixty_eight_of_valley_floor (fun q nz nx => (p5% Descent.floor_of_hits) q nz nx raw) p ne size

/-- Transfer an exclusive raw convergence bound to the 69-circuit exclusion. -/
theorem sixty_nine_of_raw (raw : ∀ {z : ℕ}, 0<z → z<2^38 → ∃ t, iter t z=1)
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ []) (size : cs.length ≤ 69) :
    x=1 := sixty_nine_of_valley_floor (fun q nz nx => (p5% Descent.floor_of_hits) q nz nx raw) p ne size

end HistoricThreshold


section RawGrid
open Collatz.Theory Collatz.Wave1.AdversarialBarriers
set_option quotPrecheck false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option Elab.async false

local elab "g5% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.UnconditionalCircuits
      (`Collatz.Wave5A.Descent ++ n.getId.eraseMacroScopes))
local elab "g6% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave6.HighCircuitExclusions
      (`Collatz.Wave6.HighCircuitExclusions ++ n.getId.eraseMacroScopes))
local elab "g7% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave7.FiftyPlusCircuits
      (`Collatz.Wave7.FiftyPlusCircuits ++ n.getId.eraseMacroScopes))

local notation "unit₉" => (g6% ones)
local notation "cell₉" => (g6% lane)
local notation "U₉" => (g6% fastUnits)
local notation "I₉" => (g6% fastIndices)
local macro "grid%" : term => `(by decide +kernel)

/-- A stopping word with contracting gain retires its entire dyadic progression. -/
theorem dyadic_stopping_sieve {r c : ℕ} (drops : shortIter r c < c)
    (slope : (g5% gain) r c ≤ 2^r) (q : ℕ) :
    ∃ j, iter j (c+2^r*q) < c+2^r*q := by
  obtain ⟨j,_,_,hj⟩ := shortIter_realized r (c+2^r*q)
  refine ⟨j, ?_⟩
  rw [←hj, (g5% block_lift)]
  exact Nat.add_lt_add_of_lt_of_le drops (Nat.mul_le_mul_right q slope)

private theorem valueLane (y i : ℕ) : cell₉ y i = (y / (2^54)^i) % 2^54 := by
  induction i generalizing y with
  | zero => change y%2^54=_; rw [pow_zero,Nat.div_one]
  | succ i ih =>
    change cell₉ (y/2^54) i = _
    rw [ih, Nat.div_div_eq_div_mul, pow_succ' (2^54) i]
private theorem splitLow {i n : ℕ} (hi : i<n) (y : ℕ) :
    cell₉ (y % 2^(54*n)) i = cell₉ y i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show i+1≤n by omega)
  rw [valueLane, valueLane, pow_mul, show i+1+k=i+(k+1) by omega, pow_add,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]
private theorem splitHigh (i n y : ℕ) :
    cell₉ (y >>> (54*n)) i = cell₉ y (n+i) := by
  simp only [valueLane,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,pow_add,pow_mul]


local notation "prog₉" => (g6% progression)
local notation "guard₉" => (2^53 : ℕ)
local notation "base₉" => (2^54 : ℕ)
private def bias₉ (n a m : ℕ) := guard₉*unit₉ n-prog₉ n a m

private theorem progGuard {n a m : ℕ} (cap : a+m*n ≤ guard₉) : prog₉ n a m ≤ guard₉*unit₉ n := by
  induction n generalizing a with
  | zero => change a*0+m*0≤guard₉*0; simp
  | succ n ih =>
    rw [(g6% prog_succ),show unit₉ (n+1) = 1+base₉*unit₉ n from rfl,Nat.mul_add,Nat.mul_one]
    rw [Nat.mul_succ] at cap
    have more := ih (a:=a+m) (by omega)
    change a+base₉*prog₉ n (a+m) m ≤ guard₉ + guard₉*(base₉*unit₉ n)
    rw [Nat.mul_left_comm guard₉ base₉]
    omega

private theorem biasSucc {n a m : ℕ} (cap : a+m*(n+1) ≤ guard₉) :
    bias₉ (n+1) a m = (guard₉-a)+base₉*bias₉ n (a+m) m := by
  rw [Nat.mul_succ] at cap
  have tail := progGuard (n:=n) (a:=a+m) (m:=m) (by omega)
  unfold bias₉
  rw [(g6% prog_succ),show unit₉ (n+1) = 1+base₉*unit₉ n from rfl,Nat.mul_add,Nat.mul_one]
  change guard₉ + guard₉*(base₉*unit₉ n) - (a+base₉*prog₉ n (a+m) m) = _
  rw [Nat.mul_left_comm guard₉ base₉,Nat.mul_sub]
  omega

private theorem biasLane {n i y a m : ℕ} (hi : i<n) (cap : a+m*n≤guard₉)
    (safe : y &&& ((2^52-1)*unit₉ n) = y) :
    cell₉ (y+bias₉ n a m) i = cell₉ y i + (guard₉-(a+m*i)) := by
  induction i generalizing n y a with
  | zero =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    have top := (g6% lane_bounded) (by decide : 2^52-1 < base₉) safe (i:=0) (by omega)
    change y%base₉ ≤ 2^52-1 at top
    change (y + _) % base₉ = y % base₉ + _
    rw [biasSucc cap,Nat.mul_zero,Nat.add_zero,←Nat.add_assoc,Nat.add_mul_mod_self_left]
    rw [Nat.add_mod]
    have th : (guard₉-a)%base₉=guard₉-a := Nat.mod_eq_of_lt (by omega)
    rw [th,Nat.mod_eq_of_lt (by omega)]
  | succ i ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    have top := (g6% lane_bounded) (by decide : 2^52-1 < base₉) safe (i:=0) (by omega)
    change y%base₉ ≤ 2^52-1 at top
    have tail := congrArg (fun z => z/base₉) safe
    simp only [Nat.and_div_two_pow,((g6% mask_parts) (by decide : 2^52-1 < base₉) n).2] at tail
    have hy := Nat.mod_add_div y base₉
    have small : y%base₉+(guard₉-a)<base₉ := by omega
    have eq : (y+bias₉ (n+1) a m)/base₉ = y/base₉+bias₉ n (a+m) m := by
      rw [biasSucc cap]
      rw [show y+(guard₉-a+base₉*bias₉ n (a+m) m) =
          (y%base₉+(guard₉-a))+base₉*(y/base₉+bias₉ n (a+m) m) by rw [Nat.mul_add]; omega]
      rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt small,Nat.zero_add]
    change cell₉ ((y+bias₉ _ _ _)/base₉) i = cell₉ (y/base₉) i + _
    rw [eq,ih (by omega) (by rw [Nat.mul_succ] at cap; omega) tail,Nat.mul_succ]
    congr 2; omega

private theorem compareFlag {n i y mask a m : ℕ} (hi : i<n) (cap : a+m*n ≤ guard₉)
    (safe : y &&& ((2^52-1)*unit₉ n) = y) (live : cell₉ mask i = guard₉)
    (big : a+m*i ≤ cell₉ y i) :
    cell₉ (mask &&& (y+bias₉ n a m)) i = guard₉ := by
  have top := (g6% lane_bounded) (by decide : 2^52-1 < base₉) safe hi
  rw [(g6% lane_and),live,biasLane hi cap safe,Nat.two_pow_and,Nat.testBit_eq_decide_div_mod_eq]
  have ai := Nat.mul_le_mul_left m hi.le
  have test : (cell₉ y i + (guard₉-(a+m*i))) / 2^53 % 2 = 1 := by omega
  rw [test]
  rfl

private def ownFinish : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, _, mask, y => mask == 0 || (g5% reachesBelow) a 110 (y%base₉)
  | e+1,a,m,mask,y => mask == 0 ||
      let n := 2^e
      let bits := 54*n
      ownFinish e a m (mask % (1 <<< bits)) (y % (1 <<< bits)) &&
      ownFinish e (a+m*n) m (mask >>> bits) (y >>> bits)

private theorem ownFinishSound {e a m mask y i : ℕ} (hi : i<2^e) (live : cell₉ mask i = guard₉)
    (ok : ownFinish e a m mask y) : ∃ t, iter t (cell₉ y i)<a+m*i := by
  induction e generalizing a mask y i with
  | zero =>
    have iz : i=0 := by simpa using hi
    subst i
    have nz : mask ≠ 0 := by rintro rfl; contradiction
    change ∃ t, iter t (y%base₉)<a+m*0
    simpa only [Nat.mul_zero,Nat.add_zero] using
      (g5% reachesBelow_sound) (by simpa [ownFinish,nz] using ok :
        (g5% reachesBelow) a 110 (y%base₉) = true)
  | succ e ih =>
    have nz : mask ≠ 0 := by
      rintro rfl
      simp only [valueLane,Nat.zero_div,Nat.zero_mod] at live
      contradiction
    simp only [ownFinish,Bool.or_eq_true,beq_iff_eq,nz,false_or,Bool.and_eq_true] at ok
    by_cases first : i<2^e
    · have lo (x : ℕ) : cell₉ (x % (1 <<< (54*2^e))) i = cell₉ x i := by
        rw [Nat.shiftLeft_eq,Nat.one_mul,splitLow first]
      obtain ⟨t,ht⟩ := ih first ((lo mask).trans live) ok.1
      exact ⟨t, by rwa [lo y] at ht⟩
    · have h : i-2^e < 2^e := by rw [pow_succ,Nat.mul_two] at hi; omega
      have high (x : ℕ) : cell₉ (x >>> (54*2^e)) (i-2^e) = cell₉ x i := by
        rw [splitHigh,Nat.add_sub_of_le (by omega)]
      obtain ⟨t,ht⟩ := ih h ((high mask).trans live) ok.2
      rw [high y,Nat.add_assoc,←Nat.mul_add,Nat.add_sub_of_le (by omega)] at ht
      exact ⟨t,ht⟩

private def ownRounds (e a m units half safe bias : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, mask, y => ownFinish e a m mask y
  | k+1, mask, y => if mask == 0 then true else if y &&& safe == y then
      ownRounds e a m units half safe bias k (mask &&& (y+bias)) ((g7% packetRound) units half y)
    else ownFinish e a m mask y

private theorem ownRoundsSound {e a m k mask y i : ℕ} (hi : i<2^e)
    (cap : a+m*2^e≤guard₉) (live : cell₉ mask i = guard₉)
    (ok : ownRounds e a m (unit₉ (2^e)) ((2^53-1)*unit₉ (2^e)) ((2^52-1)*unit₉ (2^e))
      (bias₉ (2^e) a m) k mask y) : ∃ t, iter t (cell₉ y i)<a+m*i := by
  induction k generalizing mask y with
  | zero => exact ownFinishSound hi live ok
  | succ k ih =>
    have nz : mask≠0 := by
      rintro rfl
      simp only [valueLane,Nat.zero_div,Nat.zero_mod] at live
      contradiction
    simp only [ownRounds,beq_iff_eq,nz,ite_false] at ok
    split at ok
    next safe =>
      have hs := safe
      by_cases small : cell₉ y i < a+m*i
      · exact ⟨0,small⟩
      obtain ⟨t,ht⟩ := ih (compareFlag hi cap hs live (by omega)) ok
      rw [(g7% packetRound_eq),(g6% laneStep_spec) (n:=2^e) (y:=y) hs hi] at ht
      obtain ⟨j,_,_,hj⟩ := shortIter_realized 1 (cell₉ y i)
      exact ⟨j+t,by rw [(g5% raw_add),←hj]; exact ht⟩
    next => exact ownFinishSound hi live ok
private def ownScan (e cut fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,a,m,b,s => (g7% prune) a m b s ||
    let slots := 2^e
    let u := U₉ slots
    let y := b*u+s*I₉ slots
    decide (b+s*slots < 2^54 ∧ a+m*slots ≤ guard₉) &&
      ownRounds e a m u ((2^53-1)*u) ((2^52-1)*u)
        (guard₉*u-(a*u+m*I₉ slots)) fuel (guard₉*u) y
  | h+1,a,m,b,s => (g7% prune) a m b s ||
      (ownScan e cut fuel h a (2*m) (shortStep b) (if b%2=0 then s else 3*s) &&
       ownScan e cut fuel h (a+m) (2*m) (shortStep (b+s)) (if (b+s)%2=0 then s else 3*s))
private theorem ownScan_sound {e cut fuel h a m b s : ℕ} (ha : 2^28≤a)
    (pass : ownScan e cut fuel h a m b s)
    (reach : ∀ q, ∃ j, iter j (a+m*q) = b+s*q) :
    ∀ q < 2^e*2^h, (∀ u < a+m*q, 0<u → ∃ t, iter t u=1) → ∃ j, iter j (a+m*q) < a+m*q := by
  induction h generalizing a m b s with
  | zero =>
    intro q hq
    simp only [pow_zero,Nat.mul_one] at hq
    simp only [ownScan,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at pass
    rcases pass with cut | ⟨⟨cap,size⟩,pack⟩
    · exact (g7% prune_sound) ha cut (reach q)
    · intro _
      obtain ⟨j,hj⟩ := reach q
      rw [(g6% fastUnits_eq),(g6% fastIndices_eq)] at pack
      have live := (g6% lane_mask) (by decide : guard₉<2^54) hq
      obtain ⟨t,ht⟩ := ownRoundsSound (y:=prog₉ _ b s) hq size live pack
      change iter t (cell₉ ((g6% progression) (2^e) b s) q) < a+m*q at ht
      rw [(g6% progression_spec) hq cap] at ht
      exact ⟨j+t,by rw [(g5% raw_add),hj]; omega⟩
  | succ h ih =>
    intro q hq
    simp only [ownScan,Bool.or_eq_true,Bool.and_eq_true] at pass
    rcases pass with cut | ⟨p0,p1⟩
    · exact (g7% prune_sound) ha cut (reach q)
    have child (d : ℕ) : ∀ k, ∃ j, iter j ((a+m*d)+(2*m)*k) =
        shortStep (b+s*d)+(if (b+s*d)%2=0 then s else 3*s)*k := by
      intro k
      obtain ⟨j,hj⟩ := reach (d+2*k)
      obtain ⟨t,_,_,ht⟩ := shortIter_realized 1 (b+s*(d+2*k))
      refine ⟨j+t, ?_⟩
      rw [show a+m*d+2*m*k=a+m*(d+2*k) by ring, (g5% raw_add), hj, ← ht]
      change shortStep _ = _
      rw [show b+s*(d+2*k)=(b+s*d)+2*(s*k) by ring, (g5% step_lift)]
    have bound : q/2 < 2^e*2^h := by rw [pow_succ,←Nat.mul_assoc] at hq; omega
    by_cases he : q%2=0
    · have same : a+(2*m)*(q/2)=a+m*q := by rw [mul_comm 2 m,mul_assoc,show 2*(q/2)=q by omega]
      simpa only [same] using ih ha p0 (by simpa using child 0) (q/2) bound
    · have same : a+m+(2*m)*(q/2)=a+m*q := by
        rw [mul_comm 2 m,mul_assoc,add_assoc,Nat.add_comm m,←Nat.mul_succ,show (2*(q/2)).succ=q by omega]
      simpa only [same] using ih (by omega) p1 (by simpa using child 1) (q/2) bound

private theorem ownScan_join {e cut t h a m b s : ℕ}
    (l : ownScan e cut t h a (2*m) (shortStep b) (if b%2=0 then s else 3*s))
    (r : ownScan e cut t h (a+m) (2*m) (shortStep (b+s)) (if (b+s)%2=0 then s else 3*s)) :
    ownScan e cut t (h+1) a m b s := by
  simp only [ownScan,Bool.or_eq_true,Bool.and_eq_true]
  exact Or.inr ⟨l,r⟩

private theorem ownGridHits {base z e cut fuel depth : ℕ} (hz : 0 < z)
    (hb : 2^28 ≤ base) (prior : ∀ {n : ℕ}, 0<n → n<base → ∃ j, iter j n=1) (cap : z < base+3*(2^e*2^depth))
    (pass : ∀ r : Fin 3, ownScan e cut fuel depth (base+r.val) 3 (base+r.val) 3) :
    ∃ t, iter t z = 1 := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    by_cases small : z < base
    · exact prior hz small
    let r : Fin 3 := ⟨(z-base)%3, Nat.mod_lt _ (by decide)⟩
    let q := (z-base)/3
    have eq : base+r.val+3*q = z := by dsimp [r,q]; omega
    have qb : q<2^e*2^depth := by dsimp [q]; omega
    have decrease := ownScan_sound (by omega : 2^28 ≤ base+r.val)
      (pass r) (fun w => ⟨0,rfl⟩) q qb
    rw [eq] at decrease
    obtain ⟨j,hj⟩ := decrease (fun u hu hp => ih u hu hp (by omega))
    have pos (k n : ℕ) (hn : 0 < n) : 0 < iter k n := by
      induction k generalizing n with
      | zero => exact hn
      | succ k ih => apply ih; simp only [step]; split <;> omega
    obtain ⟨k,hk⟩ := ih _ hj (pos j z hz) (by omega)
    exact ⟨j+k,by rw [(g5% raw_add),hk]⟩


section RawCertificates
private theorem rawLeaf1 : ownScan 12 1073741824 80 6 1342185499 12288 6449764943 59049 := grid%
private theorem rawLeaf2 : ownScan 12 1073741824 80 6 1342191643 12288 2149931489 19683 := grid%
private theorem rawLeaf3 : ownScan 12 1073741824 80 6 1342188571 12288 6449779705 59049 := grid%
private theorem rawLeaf4 : ownScan 12 1073741824 80 6 1342194715 12288 19349427689 177147 := grid%
private theorem rawLeaf5 : ownScan 12 1073741824 80 6 1342192411 12288 19349394473 177147 := grid%
private theorem rawLeaf6 : ownScan 12 1073741824 80 6 1342189339 12288 19349350186 177147 := grid%
private theorem rawLeaf7 : ownScan 12 1073741824 80 6 1342195483 12288 58048316279 531441 := grid%
private theorem rawLeaf8 : ownScan 12 1073741824 80 6 1342190875 12288 19349372330 177147 := grid%
private theorem rawLeaf9 : ownScan 12 1073741824 80 6 1342197019 12288 6449820301 59049 := grid%
private theorem rawLeaf10 : ownScan 12 1073741824 80 6 1342186651 12288 2149923493 19683 := grid%
private theorem rawLeaf11 : ownScan 12 1073741824 80 6 1342192795 12288 6449800004 59049 := grid%
private theorem rawLeaf12 : ownScan 12 1073741824 80 6 1342188187 12288 6449777860 59049 := grid%
private theorem rawLeaf13 : ownScan 12 1073741824 80 6 1342194331 12288 19349422154 177147 := grid%
private theorem rawLeaf14 : ownScan 12 1073741824 80 6 1342191259 12288 2149930874 19683 := grid%
private theorem rawLeaf15 : ownScan 12 1073741824 80 6 1342197403 12288 6449822147 59049 := grid%
private theorem rawLeaf16 : ownScan 12 1073741824 80 6 1342186075 12288 6449767712 59049 := grid%
private theorem rawLeaf17 : ownScan 12 1073741824 80 6 1342192219 12288 2149932412 19683 := grid%
private theorem rawLeaf18 : ownScan 12 1073741824 80 6 1342187611 12288 19349325278 177147 := grid%
private theorem rawLeaf19 : ownScan 12 1073741824 80 6 1342193755 12288 6449804617 59049 := grid%
private theorem rawLeaf20 : ownScan 12 1073741824 80 6 1342190683 12288 6449789855 59049 := grid%
private theorem rawLeaf21 : ownScan 12 1073741824 80 6 1342196827 12288 2149939793 19683 := grid%
private theorem rawLeaf22 : ownScan 12 1073741824 80 6 1342194523 12288 2149936103 19683 := grid%
private theorem rawLeaf23 : ownScan 12 1073741824 80 6 1342191451 12288 2149931182 19683 := grid%
private theorem rawLeaf24 : ownScan 12 1073741824 80 6 1342197595 12288 6449823071 59049 := grid%
private theorem rawLeaf25 : ownScan 12 1073741824 80 6 1342187515 12288 6449774633 59049 := grid%
private theorem rawLeaf26 : ownScan 12 1073741824 80 6 1342193659 12288 2149934719 19683 := grid%
private theorem rawLeaf27 : ownScan 12 1073741824 80 6 1342196731 12288 2149939640 19683 := grid%
private theorem rawLeaf28 : ownScan 12 1073741824 80 6 1342192891 12288 6449800466 59049 := grid%
private theorem rawLeaf29 : ownScan 12 1073741824 80 6 1342189819 12288 19349357111 177147 := grid%
private theorem rawLeaf30 : ownScan 12 1073741824 80 6 1342195963 12288 6449815228 59049 := grid%
private theorem rawLeaf31 : ownScan 12 1073741824 80 6 1342188283 12288 6449778323 59049 := grid%
private theorem rawLeaf32 : ownScan 12 1073741824 80 6 1342194427 12288 2149935949 19683 := grid%
private theorem rawLeaf33 : ownScan 12 1073741824 80 6 1342185583 12288 19349296037 177147 := grid%
private theorem rawLeaf34 : ownScan 12 1073741824 80 6 1342191727 12288 6449794870 59049 := grid%
private theorem rawLeaf35 : ownScan 12 1073741824 80 6 1342188655 12288 6449780108 59049 := grid%
private theorem rawLeaf36 : ownScan 12 1073741824 80 6 1342194799 12288 2149936544 19683 := grid%
private theorem rawLeaf37 : ownScan 12 1073741824 80 6 1342190191 12288 2149929163 19683 := grid%
private theorem rawLeaf38 : ownScan 12 1073741824 80 6 1342196335 12288 6449817014 59049 := grid%
private theorem rawLeaf39 : ownScan 12 1073741824 80 6 1342185967 12288 19349301572 177147 := grid%
private theorem rawLeaf40 : ownScan 12 1073741824 80 6 1342192111 12288 6449796715 59049 := grid%
private theorem rawLeaf41 : ownScan 12 1073741824 80 6 1342189039 12288 6449781953 59049 := grid%
private theorem rawLeaf42 : ownScan 12 1073741824 80 6 1342195183 12288 2149937159 19683 := grid%
private theorem rawLeaf43 : ownScan 12 1073741824 80 6 1342193647 12288 2149934699 19683 := grid%
private theorem rawLeaf44 : ownScan 12 1073741824 80 6 1342190575 12288 2149929778 19683 := grid%
private theorem rawLeaf45 : ownScan 12 1073741824 80 6 1342196719 12288 6449818859 59049 := grid%
private theorem rawLeaf46 : ownScan 12 1073741824 80 6 1342186735 12288 58047937928 531441 := grid%
private theorem rawLeaf47 : ownScan 12 1073741824 80 6 1342192879 12288 19349401216 177147 := grid%
private theorem rawLeaf48 : ownScan 12 1073741824 80 6 1342189807 12288 6449785643 59049 := grid%
private theorem rawLeaf49 : ownScan 12 1073741824 80 6 1342195951 12288 19349445503 177147 := grid%
private theorem rawLeaf50 : ownScan 12 1073741824 80 6 1342188271 12288 6449778262 59049 := grid%
private theorem rawLeaf51 : ownScan 12 1073741824 80 6 1342194415 12288 19349423360 177147 := grid%
private theorem rawLeaf52 : ownScan 12 1073741824 80 6 1342191343 12288 2149931008 19683 := grid%
private theorem rawLeaf53 : ownScan 12 1073741824 80 6 1342197487 12288 6449822549 59049 := grid%
private theorem rawLeaf54 : ownScan 12 1073741824 80 6 1342185775 12288 2149922090 19683 := grid%
private theorem rawLeaf55 : ownScan 12 1073741824 80 6 1342188847 12288 6449781032 59049 := grid%
private theorem rawLeaf56 : ownScan 12 1073741824 80 6 1342194991 12288 2149936852 19683 := grid%
private theorem rawLeaf57 : ownScan 12 1073741824 80 6 1342189615 12288 6449784722 59049 := grid%
private theorem rawLeaf58 : ownScan 12 1073741824 80 6 1342195759 12288 2149938082 19683 := grid%
private theorem rawLeaf59 : ownScan 12 1073741824 80 6 1342188079 12288 2149925780 19683 := grid%
private theorem rawLeaf60 : ownScan 12 1073741824 80 6 1342194223 12288 6449806865 59049 := grid%
private theorem rawLeaf61 : ownScan 12 1073741824 80 6 1342191151 12288 19349376308 177147 := grid%
private theorem rawLeaf62 : ownScan 12 1073741824 80 6 1342197295 12288 6449821627 59049 := grid%
private theorem rawLeaf63 : ownScan 12 1073741824 80 6 1342185919 12288 6449766959 59049 := grid%
private theorem rawLeaf64 : ownScan 12 1073741824 80 6 1342192063 12288 19349389451 177147 := grid%
private theorem rawLeaf65 : ownScan 12 1073741824 80 6 1342188991 12288 19349345164 177147 := grid%
private theorem rawLeaf66 : ownScan 12 1073741824 80 6 1342195135 12288 58048301213 531441 := grid%
private theorem rawLeaf67 : ownScan 12 1073741824 80 6 1342187455 12288 2149924780 19683 := grid%
private theorem rawLeaf68 : ownScan 12 1073741824 80 6 1342193599 12288 6449803865 59049 := grid%
private theorem rawLeaf69 : ownScan 12 1073741824 80 6 1342190527 12288 19349367308 177147 := grid%
private theorem rawLeaf70 : ownScan 12 1073741824 80 6 1342196671 12288 6449818627 59049 := grid%
private theorem rawLeaf71 : ownScan 12 1073741824 80 6 1342186687 12288 2149923550 19683 := grid%
private theorem rawLeaf72 : ownScan 12 1073741824 80 6 1342192831 12288 6449800175 59049 := grid%
private theorem rawLeaf73 : ownScan 12 1073741824 80 6 1342189759 12288 2149928471 19683 := grid%
private theorem rawLeaf74 : ownScan 12 1073741824 80 6 1342188223 12288 6449778031 59049 := grid%
private theorem rawLeaf75 : ownScan 12 1073741824 80 6 1342194367 12288 19349422667 177147 := grid%
private theorem rawLeaf76 : ownScan 12 1073741824 80 6 1342191295 12288 2149930931 19683 := grid%
private theorem rawLeaf77 : ownScan 12 1073741824 80 6 1342197439 12288 6449822318 59049 := grid%
private theorem rawLeaf78 : ownScan 12 1073741824 80 6 1342187263 12288 19349320252 177147 := grid%
private theorem rawLeaf79 : ownScan 12 1073741824 80 6 1342193407 12288 58048226477 531441 := grid%
private theorem rawLeaf80 : ownScan 12 1073741824 80 6 1342190335 12288 19349364539 177147 := grid%
private theorem rawLeaf81 : ownScan 12 1073741824 80 6 1342196479 12288 6449817704 59049 := grid%
private theorem rawLeaf82 : ownScan 12 1073741824 80 6 1342192639 12288 58048193261 531441 := grid%
private theorem rawLeaf83 : ownScan 12 1073741824 80 6 1342189567 12288 174144181202 1594323 := grid%
private theorem rawLeaf84 : ownScan 12 1073741824 80 6 1342195711 12288 58048326121 531441 := grid%
private theorem rawLeaf85 : ownScan 12 1073741824 80 6 1342188031 12288 58047993971 531441 := grid%
private theorem rawLeaf86 : ownScan 12 1073741824 80 6 1342194175 12288 19349419897 177147 := grid%
private theorem rawLeaf87 : ownScan 12 1073741824 80 6 1342186111 12288 19349303645 177147 := grid%
private theorem rawLeaf88 : ownScan 12 1073741824 80 6 1342192255 12288 6449797406 59049 := grid%
private theorem rawLeaf89 : ownScan 12 1073741824 80 6 1342189183 12288 58048043795 531441 := grid%
private theorem rawLeaf90 : ownScan 12 1073741824 80 6 1342195327 12288 19349436505 177147 := grid%
private theorem rawLeaf91 : ownScan 12 1073741824 80 6 1342187647 12288 6449775263 59049 := grid%
private theorem rawLeaf92 : ownScan 12 1073741824 80 6 1342193791 12288 2149934929 19683 := grid%
private theorem rawLeaf93 : ownScan 12 1073741824 80 6 1342190719 12288 6449790025 59049 := grid%
private theorem rawLeaf94 : ownScan 12 1073741824 80 6 1342196863 12288 19349458649 177147 := grid%
private theorem rawLeaf95 : ownScan 12 1073741824 80 6 1342185631 12288 19349296726 177147 := grid%
private theorem rawLeaf96 : ownScan 12 1073741824 80 6 1342191775 12288 58048155899 531441 := grid%
private theorem rawLeaf97 : ownScan 12 1073741824 80 6 1342188703 12288 19349341013 177147 := grid%
private theorem rawLeaf98 : ownScan 12 1073741824 80 6 1342194847 12288 6449809862 59049 := grid%
private theorem rawLeaf99 : ownScan 12 1073741824 80 6 1342187167 12288 19349318870 177147 := grid%
private theorem rawLeaf100 : ownScan 12 1073741824 80 6 1342193311 12288 6449802481 59049 := grid%
private theorem rawLeaf101 : ownScan 12 1073741824 80 6 1342190239 12288 6449787719 59049 := grid%
private theorem rawLeaf102 : ownScan 12 1073741824 80 6 1342196383 12288 2149939081 19683 := grid%
private theorem rawLeaf103 : ownScan 12 1073741824 80 6 1342186399 12288 2149923089 19683 := grid%
private theorem rawLeaf104 : ownScan 12 1073741824 80 6 1342189471 12288 6449784029 59049 := grid%
private theorem rawLeaf105 : ownScan 12 1073741824 80 6 1342195615 12288 2149937851 19683 := grid%
private theorem rawLeaf106 : ownScan 12 1073741824 80 6 1342187935 12288 2149925549 19683 := grid%
private theorem rawLeaf107 : ownScan 12 1073741824 80 6 1342194079 12288 6449806172 59049 := grid%
private theorem rawLeaf108 : ownScan 12 1073741824 80 6 1342191007 12288 19349374229 177147 := grid%
private theorem rawLeaf109 : ownScan 12 1073741824 80 6 1342197151 12288 6449820934 59049 := grid%
private theorem rawLeaf110 : ownScan 12 1073741824 80 6 1342189087 12288 6449782184 59049 := grid%
private theorem rawLeaf111 : ownScan 12 1073741824 80 6 1342195231 12288 2149937236 19683 := grid%
private theorem rawLeaf112 : ownScan 12 1073741824 80 6 1342187551 12288 2149924934 19683 := grid%
private theorem rawLeaf113 : ownScan 12 1073741824 80 6 1342193695 12288 6449804327 59049 := grid%
private theorem rawLeaf114 : ownScan 12 1073741824 80 6 1342190623 12288 19349368694 177147 := grid%
private theorem rawLeaf115 : ownScan 12 1073741824 80 6 1342196767 12288 6449819089 59049 := grid%
private theorem rawLeaf116 : ownScan 12 1073741824 80 6 1342187431 12288 6449774228 59049 := grid%
private theorem rawLeaf117 : ownScan 12 1073741824 80 6 1342193575 12288 2149934584 19683 := grid%
private theorem rawLeaf118 : ownScan 12 1073741824 80 6 1342196647 12288 2149939505 19683 := grid%
private theorem rawLeaf119 : ownScan 12 1073741824 80 6 1342186663 12288 2149923512 19683 := grid%
private theorem rawLeaf120 : ownScan 12 1073741824 80 6 1342192807 12288 6449800061 59049 := grid%
private theorem rawLeaf121 : ownScan 12 1073741824 80 6 1342189735 12288 19349355896 177147 := grid%
private theorem rawLeaf122 : ownScan 12 1073741824 80 6 1342195879 12288 6449814823 59049 := grid%
private theorem rawLeaf123 : ownScan 12 1073741824 80 6 1342188199 12288 6449777918 59049 := grid%
private theorem rawLeaf124 : ownScan 12 1073741824 80 6 1342194343 12288 2149935814 19683 := grid%
private theorem rawLeaf125 : ownScan 12 1073741824 80 6 1342188775 12288 2149926895 19683 := grid%
private theorem rawLeaf126 : ownScan 12 1073741824 80 6 1342194919 12288 6449810210 59049 := grid%
private theorem rawLeaf127 : ownScan 12 1073741824 80 6 1342187239 12288 6449773304 59049 := grid%
private theorem rawLeaf128 : ownScan 12 1073741824 80 6 1342193383 12288 2149934276 19683 := grid%
private theorem rawLeaf129 : ownScan 12 1073741824 80 6 1342190311 12288 6449788066 59049 := grid%
private theorem rawLeaf130 : ownScan 12 1073741824 80 6 1342196455 12288 19349452772 177147 := grid%
private theorem rawLeaf131 : ownScan 12 1073741824 80 6 1342187623 12288 6449775149 59049 := grid%
private theorem rawLeaf132 : ownScan 12 1073741824 80 6 1342193767 12288 2149934891 19683 := grid%
private theorem rawLeaf133 : ownScan 12 1073741824 80 6 1342190695 12288 6449789911 59049 := grid%
private theorem rawLeaf134 : ownScan 12 1073741824 80 6 1342196839 12288 19349458307 177147 := grid%
private theorem rawLeaf135 : ownScan 12 1073741824 80 6 1342186855 12288 6449771458 59049 := grid%
private theorem rawLeaf136 : ownScan 12 1073741824 80 6 1342192999 12288 19349402948 177147 := grid%
private theorem rawLeaf137 : ownScan 12 1073741824 80 6 1342194535 12288 19349425091 177147 := grid%
private theorem rawLeaf138 : ownScan 12 1073741824 80 6 1342191463 12288 19349380804 177147 := grid%
private theorem rawLeaf139 : ownScan 12 1073741824 80 6 1342197607 12288 58048408133 531441 := grid%
private theorem rawLeaf140 : ownScan 12 1073741824 80 6 1342185799 12288 6449766385 59049 := grid%
private theorem rawLeaf141 : ownScan 12 1073741824 80 6 1342191943 12288 19349387729 177147 := grid%
private theorem rawLeaf142 : ownScan 12 1073741824 80 6 1342195015 12288 6449810672 59049 := grid%
private theorem rawLeaf143 : ownScan 12 1073741824 80 6 1342190407 12288 6449788529 59049 := grid%
private theorem rawLeaf144 : ownScan 12 1073741824 80 6 1342196551 12288 2149939351 19683 := grid%
private theorem rawLeaf145 : ownScan 12 1073741824 80 6 1342186567 12288 2149923359 19683 := grid%
private theorem rawLeaf146 : ownScan 12 1073741824 80 6 1342189639 12288 6449784839 59049 := grid%
private theorem rawLeaf147 : ownScan 12 1073741824 80 6 1342195783 12288 2149938121 19683 := grid%
private theorem rawLeaf148 : ownScan 12 1073741824 80 6 1342185723 12288 19349298062 177147 := grid%
private theorem rawLeaf149 : ownScan 12 1073741824 80 6 1342191867 12288 6449795545 59049 := grid%
private theorem rawLeaf150 : ownScan 12 1073741824 80 6 1342188795 12288 6449780783 59049 := grid%
private theorem rawLeaf151 : ownScan 12 1073741824 80 6 1342190331 12288 2149929388 19683 := grid%
private theorem rawLeaf152 : ownScan 12 1073741824 80 6 1342196475 12288 6449817689 59049 := grid%
private theorem rawLeaf153 : ownScan 12 1073741824 80 6 1342192635 12288 2149933079 19683 := grid%
private theorem rawLeaf154 : ownScan 12 1073741824 80 6 1342189563 12288 2149928158 19683 := grid%
private theorem rawLeaf155 : ownScan 12 1073741824 80 6 1342195707 12288 6449813999 59049 := grid%
private theorem rawLeaf156 : ownScan 12 1073741824 80 6 1342188699 12288 6449780321 59049 := grid%
private theorem rawLeaf157 : ownScan 12 1073741824 80 6 1342194843 12288 2149936615 19683 := grid%
private theorem rawLeaf158 : ownScan 12 1073741824 80 6 1342187163 12288 2149924313 19683 := grid%
private theorem rawLeaf159 : ownScan 12 1073741824 80 6 1342193307 12288 6449802464 59049 := grid%
private theorem rawLeaf160 : ownScan 12 1073741824 80 6 1342190235 12288 19349363105 177147 := grid%
private theorem rawLeaf161 : ownScan 12 1073741824 80 6 1342196379 12288 6449817226 59049 := grid%
private theorem rawLeaf162 : ownScan 12 1073741824 80 6 1342187547 12288 2149924928 19683 := grid%
private theorem rawLeaf163 : ownScan 12 1073741824 80 6 1342193691 12288 6449804309 59049 := grid%
private theorem rawLeaf164 : ownScan 12 1073741824 80 6 1342190619 12288 19349368640 177147 := grid%
private theorem rawLeaf165 : ownScan 12 1073741824 80 6 1342196763 12288 6449819071 59049 := grid%
private theorem rawLeaf166 : ownScan 12 1073741824 80 6 1342186779 12288 19349313281 177147 := grid%
private theorem rawLeaf167 : ownScan 12 1073741824 80 6 1342192923 12288 6449800618 59049 := grid%
private theorem rawLeaf168 : ownScan 12 1073741824 80 6 1342188315 12288 19349335424 177147 := grid%
private theorem rawLeaf169 : ownScan 12 1073741824 80 6 1342191387 12288 58048139132 531441 := grid%
private theorem rawLeaf170 : ownScan 12 1073741824 80 6 1342197531 12288 19349468284 177147 := grid%
private theorem rawLeaf171 : ownScan 12 1073741824 80 6 1342187355 12288 2149924621 19683 := grid%
private theorem rawLeaf172 : ownScan 12 1073741824 80 6 1342193499 12288 6449803388 59049 := grid%
private theorem rawLeaf173 : ownScan 12 1073741824 80 6 1342190427 12288 2149929542 19683 := grid%
private theorem rawLeaf174 : ownScan 12 1073741824 80 6 1342186587 12288 6449770172 59049 := grid%
private theorem rawLeaf175 : ownScan 12 1073741824 80 6 1342192731 12288 2149933232 19683 := grid%
private theorem rawLeaf176 : ownScan 12 1073741824 80 6 1342189659 12288 6449784934 59049 := grid%
private theorem rawLeaf177 : ownScan 12 1073741824 80 6 1342195803 12288 19349443376 177147 := grid%
private theorem rawLeaf178 : ownScan 12 1073741824 80 6 1342188123 12288 2149925851 19683 := grid%
private theorem rawLeaf179 : ownScan 12 1073741824 80 6 1342194267 12288 6449807078 59049 := grid%
private theorem rawLeaf180 : ownScan 12 1073741824 80 6 1342185543 12288 6449765156 59049 := grid%
private theorem rawLeaf181 : ownScan 12 1073741824 80 6 1342191687 12288 2149931560 19683 := grid%
private theorem rawLeaf182 : ownScan 12 1073741824 80 6 1342194759 12288 2149936481 19683 := grid%
private theorem rawLeaf183 : ownScan 12 1073741824 80 6 1342186311 12288 6449768846 59049 := grid%
private theorem rawLeaf184 : ownScan 12 1073741824 80 6 1342192455 12288 2149932790 19683 := grid%
private theorem rawLeaf185 : ownScan 12 1073741824 80 6 1342187847 12288 19349328680 177147 := grid%
private theorem rawLeaf186 : ownScan 12 1073741824 80 6 1342193991 12288 6449805751 59049 := grid%
private theorem rawLeaf187 : ownScan 12 1073741824 80 6 1342190919 12288 6449790989 59049 := grid%
private theorem rawLeaf188 : ownScan 12 1073741824 80 6 1342185639 12288 19349296847 177147 := grid%
private theorem rawLeaf189 : ownScan 12 1073741824 80 6 1342191783 12288 6449795140 59049 := grid%
private theorem rawLeaf190 : ownScan 12 1073741824 80 6 1342188711 12288 6449780378 59049 := grid%
private theorem rawLeaf191 : ownScan 12 1073741824 80 6 1342194855 12288 2149936634 19683 := grid%
private theorem rawLeaf192 : ownScan 12 1073741824 80 6 1342190247 12288 2149929253 19683 := grid%
private theorem rawLeaf193 : ownScan 12 1073741824 80 6 1342196391 12288 6449817284 59049 := grid%
private theorem rawLeaf194 : ownScan 12 1073741824 80 6 1342192551 12288 2149932944 19683 := grid%
private theorem rawLeaf195 : ownScan 12 1073741824 80 6 1342189479 12288 2149928023 19683 := grid%
private theorem rawLeaf196 : ownScan 12 1073741824 80 6 1342195623 12288 6449813594 59049 := grid%
private theorem rawLeaf197 : ownScan 12 1073741824 80 6 1342188903 12288 19349343899 177147 := grid%
private theorem rawLeaf198 : ownScan 12 1073741824 80 6 1342195047 12288 6449810824 59049 := grid%
private theorem rawLeaf199 : ownScan 12 1073741824 80 6 1342187367 12288 19349321755 177147 := grid%
private theorem rawLeaf200 : ownScan 12 1073741824 80 6 1342193511 12288 58048230986 531441 := grid%
private theorem rawLeaf201 : ownScan 12 1073741824 80 6 1342190439 12288 19349366042 177147 := grid%
private theorem rawLeaf202 : ownScan 12 1073741824 80 6 1342186599 12288 6449770228 59049 := grid%
private theorem rawLeaf203 : ownScan 12 1073741824 80 6 1342192743 12288 19349399258 177147 := grid%
private theorem rawLeaf204 : ownScan 12 1073741824 80 6 1342189671 12288 2149928330 19683 := grid%
private theorem rawLeaf205 : ownScan 12 1073741824 80 6 1342195815 12288 6449814515 59049 := grid%
private theorem rawLeaf206 : ownScan 12 1073741824 80 6 1342186215 12288 6449768383 59049 := grid%
private theorem rawLeaf207 : ownScan 12 1073741824 80 6 1342192359 12288 19349393723 177147 := grid%
private theorem rawLeaf208 : ownScan 12 1073741824 80 6 1342189287 12288 2149927715 19683 := grid%
private theorem rawLeaf209 : ownScan 12 1073741824 80 6 1342195431 12288 6449812670 59049 := grid%
private theorem rawLeaf210 : ownScan 12 1073741824 80 6 1342190823 12288 6449790527 59049 := grid%
private theorem rawLeaf211 : ownScan 12 1073741824 80 6 1342196967 12288 2149940017 19683 := grid%
private theorem rawLeaf212 : ownScan 12 1073741824 80 6 1342185519 12288 6449765039 59049 := grid%
private theorem rawLeaf213 : ownScan 12 1073741824 80 6 1342191663 12288 2149931521 19683 := grid%
private theorem rawLeaf214 : ownScan 12 1073741824 80 6 1342187055 12288 19349317259 177147 := grid%
private theorem rawLeaf215 : ownScan 12 1073741824 80 6 1342193199 12288 6449801944 59049 := grid%
private theorem rawLeaf216 : ownScan 12 1073741824 80 6 1342190127 12288 6449787182 59049 := grid%
private theorem rawLeaf217 : ownScan 12 1073741824 80 6 1342196271 12288 2149938902 19683 := grid%
private theorem rawLeaf218 : ownScan 12 1073741824 80 6 1342193967 12288 2149935212 19683 := grid%
private theorem rawLeaf219 : ownScan 12 1073741824 80 6 1342190895 12288 2149930291 19683 := grid%
private theorem rawLeaf220 : ownScan 12 1073741824 80 6 1342197039 12288 6449820398 59049 := grid%
private theorem rawLeaf221 : ownScan 12 1073741824 80 6 1342185711 12288 6449765960 59049 := grid%
private theorem rawLeaf222 : ownScan 12 1073741824 80 6 1342191855 12288 19349386454 177147 := grid%
private theorem rawLeaf223 : ownScan 12 1073741824 80 6 1342188783 12288 19349342167 177147 := grid%
private theorem rawLeaf224 : ownScan 12 1073741824 80 6 1342194927 12288 58048292222 531441 := grid%
private theorem rawLeaf225 : ownScan 12 1073741824 80 6 1342187247 12288 2149924447 19683 := grid%
private theorem rawLeaf226 : ownScan 12 1073741824 80 6 1342193391 12288 6449802866 59049 := grid%
private theorem rawLeaf227 : ownScan 12 1073741824 80 6 1342190319 12288 19349364311 177147 := grid%
private theorem rawLeaf228 : ownScan 12 1073741824 80 6 1342196463 12288 6449817628 59049 := grid%
private theorem rawLeaf229 : ownScan 12 1073741824 80 6 1342186479 12288 2149923217 19683 := grid%
private theorem rawLeaf230 : ownScan 12 1073741824 80 6 1342192623 12288 6449799176 59049 := grid%
private theorem rawLeaf231 : ownScan 12 1073741824 80 6 1342189551 12288 2149928138 19683 := grid%
private theorem rawLeaf232 : ownScan 12 1073741824 80 6 1342188015 12288 6449777032 59049 := grid%
private theorem rawLeaf233 : ownScan 12 1073741824 80 6 1342194159 12288 19349419670 177147 := grid%
private theorem rawLeaf234 : ownScan 12 1073741824 80 6 1342191087 12288 2149930598 19683 := grid%
private theorem rawLeaf235 : ownScan 12 1073741824 80 6 1342197231 12288 6449821319 59049 := grid%
private theorem rawLeaf236 : ownScan 12 1073741824 80 6 1342186095 12288 2149922602 19683 := grid%
private theorem rawLeaf237 : ownScan 12 1073741824 80 6 1342192239 12288 6449797331 59049 := grid%
private theorem rawLeaf238 : ownScan 12 1073741824 80 6 1342187631 12288 6449775187 59049 := grid%
private theorem rawLeaf239 : ownScan 12 1073741824 80 6 1342193775 12288 19349414135 177147 := grid%
private theorem rawLeaf240 : ownScan 12 1073741824 80 6 1342190703 12288 2149929983 19683 := grid%
private theorem rawLeaf241 : ownScan 12 1073741824 80 6 1342196847 12288 6449819474 59049 := grid%
private theorem rawLeaf242 : ownScan 12 1073741824 80 6 1342186527 12288 19349309645 177147 := grid%
private theorem rawLeaf243 : ownScan 12 1073741824 80 6 1342192671 12288 6449799406 59049 := grid%
private theorem rawLeaf244 : ownScan 12 1073741824 80 6 1342189599 12288 6449784644 59049 := grid%
private theorem rawLeaf245 : ownScan 12 1073741824 80 6 1342195743 12288 2149938056 19683 := grid%
private theorem rawLeaf246 : ownScan 12 1073741824 80 6 1342191135 12288 2149930675 19683 := grid%
private theorem rawLeaf247 : ownScan 12 1073741824 80 6 1342197279 12288 6449821550 59049 := grid%
private theorem rawLeaf248 : ownScan 12 1073741824 80 6 1342186143 12288 6449768036 59049 := grid%
private theorem rawLeaf249 : ownScan 12 1073741824 80 6 1342192287 12288 2149932520 19683 := grid%
private theorem rawLeaf250 : ownScan 12 1073741824 80 6 1342189215 12288 6449782798 59049 := grid%
private theorem rawLeaf251 : ownScan 12 1073741824 80 6 1342195359 12288 19349436968 177147 := grid%
private theorem rawLeaf252 : ownScan 12 1073741824 80 6 1342187679 12288 58047978752 531441 := grid%
private theorem rawLeaf253 : ownScan 12 1073741824 80 6 1342193823 12288 19349414824 177147 := grid%
private theorem rawLeaf254 : ownScan 12 1073741824 80 6 1342190751 12288 6449790179 59049 := grid%
private theorem rawLeaf255 : ownScan 12 1073741824 80 6 1342196895 12288 19349459111 177147 := grid%
private theorem rawLeaf256 : ownScan 12 1073741824 80 6 1342186911 12288 19349315180 177147 := grid%
private theorem rawLeaf257 : ownScan 12 1073741824 80 6 1342193055 12288 6449801251 59049 := grid%
private theorem rawLeaf258 : ownScan 12 1073741824 80 6 1342189983 12288 6449786489 59049 := grid%
private theorem rawLeaf259 : ownScan 12 1073741824 80 6 1342196127 12288 2149938671 19683 := grid%
private theorem rawLeaf260 : ownScan 12 1073741824 80 6 1342194591 12288 2149936211 19683 := grid%
private theorem rawLeaf261 : ownScan 12 1073741824 80 6 1342191519 12288 2149931290 19683 := grid%
private theorem rawLeaf262 : ownScan 12 1073741824 80 6 1342197663 12288 6449823395 59049 := grid%
private theorem rawLeaf263 : ownScan 12 1073741824 80 6 1342185663 12288 2149921910 19683 := grid%
private theorem rawLeaf264 : ownScan 12 1073741824 80 6 1342188735 12288 6449780492 59049 := grid%
private theorem rawLeaf265 : ownScan 12 1073741824 80 6 1342194879 12288 2149936672 19683 := grid%
private theorem rawLeaf266 : ownScan 12 1073741824 80 6 1342187199 12288 2149924370 19683 := grid%
private theorem rawLeaf267 : ownScan 12 1073741824 80 6 1342193343 12288 6449802635 59049 := grid%
private theorem rawLeaf268 : ownScan 12 1073741824 80 6 1342190271 12288 19349363618 177147 := grid%
private theorem rawLeaf269 : ownScan 12 1073741824 80 6 1342196415 12288 6449817397 59049 := grid%
private theorem rawLeaf270 : ownScan 12 1073741824 80 6 1342186431 12288 19349308259 177147 := grid%
private theorem rawLeaf271 : ownScan 12 1073741824 80 6 1342192575 12288 6449798944 59049 := grid%
private theorem rawLeaf272 : ownScan 12 1073741824 80 6 1342189503 12288 6449784182 59049 := grid%
private theorem rawLeaf273 : ownScan 12 1073741824 80 6 1342195647 12288 2149937902 19683 := grid%
private theorem rawLeaf274 : ownScan 12 1073741824 80 6 1342187967 12288 19349330402 177147 := grid%
private theorem rawLeaf275 : ownScan 12 1073741824 80 6 1342194111 12288 6449806325 59049 := grid%
private theorem rawLeaf276 : ownScan 12 1073741824 80 6 1342191039 12288 58048124066 531441 := grid%
private theorem rawLeaf277 : ownScan 12 1073741824 80 6 1342197183 12288 19349463262 177147 := grid%
private theorem rawLeaf278 : ownScan 12 1073741824 80 6 1342186623 12288 6449770342 59049 := grid%
private theorem rawLeaf279 : ownScan 12 1073741824 80 6 1342192767 12288 19349399600 177147 := grid%
private theorem rawLeaf280 : ownScan 12 1073741824 80 6 1342189695 12288 2149928368 19683 := grid%
private theorem rawLeaf281 : ownScan 12 1073741824 80 6 1342195839 12288 6449814629 59049 := grid%
private theorem rawLeaf282 : ownScan 12 1073741824 80 6 1342188159 12288 6449777723 59049 := grid%
private theorem rawLeaf283 : ownScan 12 1073741824 80 6 1342194303 12288 19349421743 177147 := grid%
private theorem rawLeaf284 : ownScan 12 1073741824 80 6 1342191231 12288 19349377456 177147 := grid%
private theorem rawLeaf285 : ownScan 12 1073741824 80 6 1342197375 12288 58048398089 531441 := grid%
private theorem rawLeaf286 : ownScan 12 1073741824 80 6 1342186239 12288 19349305490 177147 := grid%
private theorem rawLeaf287 : ownScan 12 1073741824 80 6 1342192383 12288 6449798021 59049 := grid%
private theorem rawLeaf288 : ownScan 12 1073741824 80 6 1342189311 12288 58048049330 531441 := grid%
private theorem rawLeaf289 : ownScan 12 1073741824 80 6 1342195455 12288 19349438350 177147 := grid%
private theorem rawLeaf290 : ownScan 12 1073741824 80 6 1342190079 12288 19349360848 177147 := grid%
private theorem rawLeaf291 : ownScan 12 1073741824 80 6 1342196223 12288 58048348265 531441 := grid%
private theorem rawLeaf292 : ownScan 12 1073741824 80 6 1342188543 12288 58048016114 531441 := grid%
private theorem rawLeaf293 : ownScan 12 1073741824 80 6 1342191615 12288 58048148974 531441 := grid%
private theorem rawLeaf294 : ownScan 12 1073741824 80 6 1342197759 12288 174145244084 1594323 := grid%

private theorem rawTable : ∀ r : Fin 3, ownScan 12 1073741824 80 18 (1342185472+r.val) 3 (1342185472+r.val) 3 := by
  intro r
  fin_cases r
  · exact (ownScan_join grid% (ownScan_join (ownScan_join (ownScan_join grid% (ownScan_join (ownScan_join (ownScan_join (ownScan_join (ownScan_join (ownScan_join (ownScan_join (ownScan_join rawLeaf1 rawLeaf2) (ownScan_join rawLeaf3 rawLeaf4)) grid%) (ownScan_join (ownScan_join (ownScan_join grid% rawLeaf5) (ownScan_join rawLeaf6 rawLeaf7)) (ownScan_join grid% (ownScan_join rawLeaf8 rawLeaf9)))) (ownScan_join grid% (ownScan_join (ownScan_join (ownScan_join rawLeaf10 rawLeaf11) grid%) (ownScan_join (ownScan_join rawLeaf12 rawLeaf13) (ownScan_join rawLeaf14 rawLeaf15))))) (ownScan_join grid% (ownScan_join (ownScan_join (ownScan_join (ownScan_join rawLeaf16 rawLeaf17) grid%) (ownScan_join (ownScan_join rawLeaf18 rawLeaf19) (ownScan_join rawLeaf20 rawLeaf21))) (ownScan_join grid% (ownScan_join (ownScan_join grid% rawLeaf22) (ownScan_join rawLeaf23 rawLeaf24)))))) (ownScan_join (ownScan_join grid% (ownScan_join (ownScan_join grid% (ownScan_join (ownScan_join rawLeaf25 rawLeaf26) (ownScan_join grid% rawLeaf27))) (ownScan_join (ownScan_join (ownScan_join grid% rawLeaf28) (ownScan_join rawLeaf29 rawLeaf30)) (ownScan_join (ownScan_join rawLeaf31 rawLeaf32) grid%)))) grid%)) grid%)) (ownScan_join (ownScan_join (ownScan_join grid% (ownScan_join (ownScan_join (ownScan_join (ownScan_join (ownScan_join (ownScan_join rawLeaf33 rawLeaf34) (ownScan_join rawLeaf35 rawLeaf36)) (ownScan_join grid% (ownScan_join rawLeaf37 rawLeaf38))) grid%) (ownScan_join (ownScan_join (ownScan_join (ownScan_join rawLeaf39 rawLeaf40) (ownScan_join rawLeaf41 rawLeaf42)) (ownScan_join (ownScan_join grid% rawLeaf43) (ownScan_join rawLeaf44 rawLeaf45))) (ownScan_join (ownScan_join (ownScan_join rawLeaf46 rawLeaf47) (ownScan_join rawLeaf48 rawLeaf49)) (ownScan_join (ownScan_join rawLeaf50 rawLeaf51) (ownScan_join rawLeaf52 rawLeaf53))))) (ownScan_join (ownScan_join (ownScan_join (ownScan_join (ownScan_join rawLeaf54 grid%) (ownScan_join rawLeaf55 rawLeaf56)) grid%) (ownScan_join (ownScan_join grid% (ownScan_join rawLeaf57 rawLeaf58)) (ownScan_join (ownScan_join rawLeaf59 rawLeaf60) (ownScan_join rawLeaf61 rawLeaf62)))) grid%))) (ownScan_join (ownScan_join (ownScan_join grid% (ownScan_join (ownScan_join (ownScan_join (ownScan_join rawLeaf63 rawLeaf64) (ownScan_join rawLeaf65 rawLeaf66)) (ownScan_join (ownScan_join rawLeaf67 rawLeaf68) (ownScan_join rawLeaf69 rawLeaf70))) (ownScan_join (ownScan_join (ownScan_join rawLeaf71 rawLeaf72) (ownScan_join rawLeaf73 grid%)) (ownScan_join (ownScan_join rawLeaf74 rawLeaf75) (ownScan_join rawLeaf76 rawLeaf77))))) (ownScan_join (ownScan_join (ownScan_join grid% (ownScan_join (ownScan_join rawLeaf78 rawLeaf79) (ownScan_join rawLeaf80 rawLeaf81))) (ownScan_join (ownScan_join (ownScan_join grid% rawLeaf82) (ownScan_join rawLeaf83 rawLeaf84)) (ownScan_join (ownScan_join rawLeaf85 rawLeaf86) grid%))) (ownScan_join (ownScan_join (ownScan_join (ownScan_join rawLeaf87 rawLeaf88) (ownScan_join rawLeaf89 rawLeaf90)) (ownScan_join (ownScan_join rawLeaf91 rawLeaf92) (ownScan_join rawLeaf93 rawLeaf94))) grid%))) (ownScan_join (ownScan_join (ownScan_join (ownScan_join (ownScan_join (ownScan_join rawLeaf95 rawLeaf96) (ownScan_join rawLeaf97 rawLeaf98)) (ownScan_join (ownScan_join rawLeaf99 rawLeaf100) (ownScan_join rawLeaf101 rawLeaf102))) (ownScan_join (ownScan_join (ownScan_join rawLeaf103 grid%) (ownScan_join rawLeaf104 rawLeaf105)) (ownScan_join (ownScan_join rawLeaf106 rawLeaf107) (ownScan_join rawLeaf108 rawLeaf109)))) (ownScan_join (ownScan_join (ownScan_join grid% (ownScan_join rawLeaf110 rawLeaf111)) (ownScan_join (ownScan_join rawLeaf112 rawLeaf113) (ownScan_join rawLeaf114 rawLeaf115))) grid%)) grid%))) (ownScan_join (ownScan_join (ownScan_join (ownScan_join grid% (ownScan_join (ownScan_join grid% (ownScan_join (ownScan_join rawLeaf116 rawLeaf117) (ownScan_join grid% rawLeaf118))) (ownScan_join (ownScan_join (ownScan_join rawLeaf119 rawLeaf120) (ownScan_join rawLeaf121 rawLeaf122)) (ownScan_join (ownScan_join rawLeaf123 rawLeaf124) grid%)))) (ownScan_join (ownScan_join (ownScan_join (ownScan_join grid% (ownScan_join rawLeaf125 rawLeaf126)) (ownScan_join (ownScan_join rawLeaf127 rawLeaf128) (ownScan_join rawLeaf129 rawLeaf130))) grid%) (ownScan_join (ownScan_join grid% (ownScan_join (ownScan_join rawLeaf131 rawLeaf132) (ownScan_join rawLeaf133 rawLeaf134))) (ownScan_join (ownScan_join (ownScan_join rawLeaf135 rawLeaf136) grid%) (ownScan_join (ownScan_join grid% rawLeaf137) (ownScan_join rawLeaf138 rawLeaf139)))))) (ownScan_join grid% (ownScan_join (ownScan_join (ownScan_join (ownScan_join (ownScan_join rawLeaf140 rawLeaf141) (ownScan_join grid% rawLeaf142)) (ownScan_join grid% (ownScan_join rawLeaf143 rawLeaf144))) (ownScan_join (ownScan_join (ownScan_join rawLeaf145 grid%) (ownScan_join rawLeaf146 rawLeaf147)) grid%)) grid%))) grid%))) grid%))
  · exact grid%
  · exact (ownScan_join grid% (ownScan_join grid% (ownScan_join (ownScan_join (ownScan_join grid% (ownScan_join (ownScan_join grid% (ownScan_join (ownScan_join (ownScan_join (ownScan_join (ownScan_join rawLeaf148 rawLeaf149) (ownScan_join rawLeaf150 grid%)) (ownScan_join grid% (ownScan_join rawLeaf151 rawLeaf152))) (ownScan_join (ownScan_join (ownScan_join grid% rawLeaf153) (ownScan_join rawLeaf154 rawLeaf155)) grid%)) grid%)) (ownScan_join (ownScan_join (ownScan_join (ownScan_join (ownScan_join grid% (ownScan_join rawLeaf156 rawLeaf157)) (ownScan_join (ownScan_join rawLeaf158 rawLeaf159) (ownScan_join rawLeaf160 rawLeaf161))) grid%) (ownScan_join (ownScan_join grid% (ownScan_join (ownScan_join rawLeaf162 rawLeaf163) (ownScan_join rawLeaf164 rawLeaf165))) (ownScan_join (ownScan_join (ownScan_join rawLeaf166 rawLeaf167) grid%) (ownScan_join (ownScan_join rawLeaf168 grid%) (ownScan_join rawLeaf169 rawLeaf170))))) (ownScan_join (ownScan_join (ownScan_join grid% (ownScan_join (ownScan_join rawLeaf171 rawLeaf172) (ownScan_join rawLeaf173 grid%))) (ownScan_join (ownScan_join (ownScan_join rawLeaf174 rawLeaf175) (ownScan_join rawLeaf176 rawLeaf177)) (ownScan_join (ownScan_join rawLeaf178 rawLeaf179) grid%))) grid%)))) grid%) (ownScan_join (ownScan_join grid% (ownScan_join (ownScan_join (ownScan_join (ownScan_join (ownScan_join (ownScan_join (ownScan_join rawLeaf180 rawLeaf181) (ownScan_join grid% rawLeaf182)) grid%) (ownScan_join (ownScan_join (ownScan_join rawLeaf183 rawLeaf184) grid%) (ownScan_join (ownScan_join rawLeaf185 rawLeaf186) (ownScan_join rawLeaf187 grid%)))) grid%) grid%) (ownScan_join (ownScan_join (ownScan_join (ownScan_join (ownScan_join (ownScan_join rawLeaf188 rawLeaf189) (ownScan_join rawLeaf190 rawLeaf191)) (ownScan_join grid% (ownScan_join rawLeaf192 rawLeaf193))) (ownScan_join (ownScan_join (ownScan_join grid% rawLeaf194) (ownScan_join rawLeaf195 rawLeaf196)) grid%)) grid%) (ownScan_join (ownScan_join (ownScan_join (ownScan_join grid% (ownScan_join rawLeaf197 rawLeaf198)) (ownScan_join (ownScan_join rawLeaf199 rawLeaf200) (ownScan_join rawLeaf201 grid%))) (ownScan_join (ownScan_join (ownScan_join rawLeaf202 rawLeaf203) (ownScan_join rawLeaf204 rawLeaf205)) grid%)) (ownScan_join (ownScan_join (ownScan_join (ownScan_join rawLeaf206 rawLeaf207) (ownScan_join rawLeaf208 rawLeaf209)) (ownScan_join grid% (ownScan_join rawLeaf210 rawLeaf211))) grid%))))) (ownScan_join (ownScan_join (ownScan_join (ownScan_join (ownScan_join (ownScan_join (ownScan_join (ownScan_join rawLeaf212 rawLeaf213) grid%) (ownScan_join (ownScan_join rawLeaf214 rawLeaf215) (ownScan_join rawLeaf216 rawLeaf217))) (ownScan_join grid% (ownScan_join (ownScan_join grid% rawLeaf218) (ownScan_join rawLeaf219 rawLeaf220)))) grid%) (ownScan_join (ownScan_join (ownScan_join (ownScan_join (ownScan_join rawLeaf221 rawLeaf222) (ownScan_join rawLeaf223 rawLeaf224)) (ownScan_join (ownScan_join rawLeaf225 rawLeaf226) (ownScan_join rawLeaf227 rawLeaf228))) (ownScan_join (ownScan_join (ownScan_join rawLeaf229 rawLeaf230) (ownScan_join rawLeaf231 grid%)) (ownScan_join (ownScan_join rawLeaf232 rawLeaf233) (ownScan_join rawLeaf234 rawLeaf235)))) (ownScan_join (ownScan_join (ownScan_join (ownScan_join rawLeaf236 rawLeaf237) grid%) (ownScan_join (ownScan_join rawLeaf238 rawLeaf239) (ownScan_join rawLeaf240 rawLeaf241))) grid%))) grid%) (ownScan_join (ownScan_join grid% (ownScan_join (ownScan_join grid% (ownScan_join (ownScan_join (ownScan_join rawLeaf242 rawLeaf243) (ownScan_join rawLeaf244 rawLeaf245)) (ownScan_join grid% (ownScan_join rawLeaf246 rawLeaf247)))) (ownScan_join (ownScan_join (ownScan_join (ownScan_join rawLeaf248 rawLeaf249) (ownScan_join rawLeaf250 rawLeaf251)) (ownScan_join (ownScan_join rawLeaf252 rawLeaf253) (ownScan_join rawLeaf254 rawLeaf255))) (ownScan_join (ownScan_join (ownScan_join rawLeaf256 rawLeaf257) (ownScan_join rawLeaf258 rawLeaf259)) (ownScan_join (ownScan_join grid% rawLeaf260) (ownScan_join rawLeaf261 rawLeaf262)))))) (ownScan_join (ownScan_join (ownScan_join (ownScan_join (ownScan_join (ownScan_join rawLeaf263 grid%) (ownScan_join rawLeaf264 rawLeaf265)) (ownScan_join (ownScan_join rawLeaf266 rawLeaf267) (ownScan_join rawLeaf268 rawLeaf269))) (ownScan_join (ownScan_join (ownScan_join rawLeaf270 rawLeaf271) (ownScan_join rawLeaf272 rawLeaf273)) (ownScan_join (ownScan_join rawLeaf274 rawLeaf275) (ownScan_join rawLeaf276 rawLeaf277)))) grid%) (ownScan_join (ownScan_join grid% (ownScan_join (ownScan_join (ownScan_join rawLeaf278 rawLeaf279) (ownScan_join rawLeaf280 rawLeaf281)) (ownScan_join (ownScan_join rawLeaf282 rawLeaf283) (ownScan_join rawLeaf284 rawLeaf285)))) (ownScan_join (ownScan_join (ownScan_join (ownScan_join rawLeaf286 rawLeaf287) (ownScan_join rawLeaf288 rawLeaf289)) grid%) (ownScan_join (ownScan_join grid% (ownScan_join rawLeaf290 rawLeaf291)) (ownScan_join (ownScan_join rawLeaf292 grid%) (ownScan_join rawLeaf293 rawLeaf294))))))))))))

/-- The new exclusive endpoint for certified raw convergence. -/
theorem raw_floor_4563410944 {z : ℕ} (hz : 0<z) (cap : z<4563410944) : ∃ t, iter t z=1 :=
  ownGridHits hz (by decide) Collatz.Wave8A.raw_floor cap rawTable
end RawCertificates

end RawGrid

section CyclicPhases
open Collatz.Theory Collatz.Wave8A
open Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option quotPrecheck false

local elab "phase5% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.UnconditionalCircuits
      (`Collatz.Wave5A.Descent ++ n.getId.eraseMacroScopes))
local elab "phase7% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave7.FiftyPlusCircuits
      (`Collatz.Wave7.FiftyPlusCircuits ++ n.getId.eraseMacroScopes))
local elab "phaseSyr% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Theory.SyracuseAndCircuits
      (`Collatz.Theory ++ n.getId.eraseMacroScopes))

private theorem phaseReach {N : ℕ} {y : ℕ → ℚ} {s : ℕ → ℕ}
    (h : ∀ j < N, (2:ℚ)^(s j) * y (j+1) = 3*y j)
    (i d : ℕ) (hi : i+d ≤ N) :
    ∃ b : ℕ, (2:ℚ)^b * y (i+d) = 3^d * y i := by
  induction d with
  | zero => exact ⟨0, by simp⟩
  | succ d ih =>
    obtain ⟨b, hb⟩ := ih (by omega)
    refine ⟨b+s (i+d), ?_⟩
    rw [pow_add, Nat.add_succ, mul_assoc, h (i+d) (by omega), pow_succ]
    linear_combination 3 * hb

private theorem phaseOrder {N : ℕ} {y : ℕ → ℚ} {s : ℕ → ℕ}
    (h : ∀ j < N, (2:ℚ)^(s j) * y (j+1) = 3*y j)
    (sep : ∀ d : Fin (N+1), 0 < d.val → 2^(3^d.val).log2 < (3:ℕ)^d.val)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) (yi : 0 < y i) (minim : y i ≤ y j) :
    y i ≤ phaseWeight i j * y j := by
  have yj := yi.trans_le minim
  by_cases ij : i ≤ j
  · obtain ⟨b, hb⟩ := phaseReach h i (j-i) (by omega)
    rw [Nat.add_sub_of_le ij] at hb
    let v : ℕ := 3^(j-i)
    have idv : (v:ℚ) = 3^(j-i) := by simp [v]
    rw [← idv] at hb
    have le : (2:ℚ)^b ≤ v := by
      apply le_of_mul_le_mul_right (a := y i) _ yi
      exact (mul_le_mul_of_nonneg_left minim (by positivity)).trans hb.le
    have exp : b ≤ v.log2 := (Nat.le_log2 (by dsimp [v]; positivity)).2 (by exact_mod_cast le)
    have hb' : (2:ℚ)^b ≤ 2^v.log2 := pow_le_pow_right₀ (by norm_num) exp
    change y i ≤ (if i ≤ j then _ else _) * y j
    rw [ite_eq_left ij]
    change y i ≤ (2:ℚ)^v.log2 / v * y j
    rw [div_mul_eq_mul_div, le_div_iff₀ (by dsimp [v]; positivity)]
    linarith only [hb, mul_le_mul_of_nonneg_right hb' yj.le]
  · have ji : j ≤ i := by omega
    obtain ⟨b,hb⟩ := phaseReach h j (i-j) (by omega)
    rw [Nat.add_sub_of_le ji] at hb
    let v : ℕ := 3^(i-j)
    have idv : (v:ℚ) = 3^(i-j) := by simp [v]
    rw [← idv] at hb
    have bound : (v:ℚ) ≤ 2^b := by
      apply le_of_mul_le_mul_right (a := y i) _ yi
      exact (mul_le_mul_of_nonneg_left minim (by dsimp [v]; positivity)).trans hb.ge
    have vn : v ≤ 2^b := by exact_mod_cast bound
    have strict : 2^v.log2 < v := sep ⟨i-j, by omega⟩ (by dsimp; omega)
    have e : v.log2+1 ≤ b := by
      by_contra! hn
      exact (not_lt_of_ge (vn.trans (Nat.pow_le_pow_right (by decide) (by omega : b ≤ v.log2)))) strict
    have hp : (2:ℚ)^(v.log2+1) ≤ 2^b := pow_le_pow_right₀ (by norm_num) e
    rw [phaseWeight, ite_eq_right ij]
    change y i ≤ (v:ℚ) / (2:ℚ)^(v.log2+1) * y j
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [hb, mul_le_mul_of_nonneg_right hp yi.le]

private theorem phaseBlock {N : ℕ} {F C : ℚ} (x : ℕ → ℚ) (s : ℕ → ℕ)
    (hf : 0 < F) (floor : ∀ j ≤ N, F ≤ x j)
    (step : ∀ j < N, (2:ℚ)^(s j)*x (j+1)=3*x j+1)
    (sep : ∀ d : Fin (N+1), 0 < d.val → 2^(3^d.val).log2 < (3:ℕ)^d.val)
    (table : ∀ i : Fin (N+1),
      ∑ j ∈ Finset.range (N+1), phaseWeight i j ≤ (N+1:ℚ)*C) :
    ∑ j ∈ Finset.range (N+1), 1 / x j ≤ (N+1:ℚ)*(C*(1+1/(3*F))^N/F) := by
  obtain ⟨y,ry,hy⟩ := rescale_odd_phase_block N x s F hf floor step
  obtain ⟨i,hi,mi⟩ := (Finset.range (N+1)).exists_min_image y ⟨0, by simp⟩
  have hif : i ≤ N := by simpa using hi
  have hp := hf.trans_le ((floor i hif).trans (ry i hif).1)
  let E := (1+1/(3*F))^N
  have est (j : ℕ) (hj : j ∈ Finset.range (N+1)) :
      1 / x j ≤ phaseWeight i j * (E/F) := by
    have hle : j ≤ N := by simpa using hj
    have xj := hf.trans_le (floor j hle)
    have w := phaseOrder hy sep hif hle hp (mi j hj)
    have wp : 0 ≤ phaseWeight i j := by
      unfold phaseWeight
      split <;> positivity
    have ycap : y j ≤ x j * E := (ry j hle).2
    have upper := ((floor i hif).trans (ry i hif).1).trans
      (w.trans (mul_le_mul_of_nonneg_left ycap wp))
    apply (div_le_iff₀ xj).2
    apply (le_of_mul_le_mul_right (a:=F) _ hf)
    field_simp [hf.ne']
    linarith only [upper]
  calc
    _ ≤ ∑ j ∈ Finset.range (N+1), phaseWeight i j * (E/F) :=
      Finset.sum_le_sum est
    _ = (∑ j ∈ Finset.range (N+1), phaseWeight i j) * (E/F) :=
      (Finset.sum_mul ..).symm
    _ ≤ _ := by
      have a := table ⟨i, by omega⟩
      dsimp only at a
      have en : 0 ≤ E/F := by dsimp [E]; positivity
      convert mul_le_mul_of_nonneg_right a en using 1
      dsimp [E]
      ring

private theorem periodicSum {α : Type*} [AddCommGroup α] {K : ℕ} (f : ℕ → α)
    (period : ∀ t, f (t+K)=f t) (j : ℕ) :
    ∑ i ∈ Finset.range K, f (j+i) = ∑ i ∈ Finset.range K, f i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have eq := Finset.sum_range_succ (fun i => f (j+i)) K
    rw [Finset.sum_range_succ'] at eq
    simp only [Nat.add_zero, period, add_left_inj] at eq
    rw [← ih]
    simpa only [Nat.succ_add, Nat.add_succ] using eq

/-- Cyclic phase estimate for any periodic odd-to-odd sequence with a common floor. -/
theorem cyclic_phase_reciprocal {K N : ℕ} {F C : ℚ} (x : ℕ → ℚ) (s : ℕ → ℕ)
    (hf : 0 < F) (floor : ∀ j, F ≤ x j) (period : ∀ t, x (t+K)=x t)
    (step : ∀ j, (2:ℚ)^(s j)*x (j+1)=3*x j+1)
    (sep : ∀ d : Fin (N+1), 0 < d.val → 2^(3^d.val).log2 < (3:ℕ)^d.val)
    (table : ∀ i : Fin (N+1), ∑ j ∈ Finset.range (N+1), phaseWeight i j ≤ (N+1:ℚ)*C) :
    ∑ j ∈ Finset.range K, 1 / x j ≤ K*(C*(1+1/(3*F))^N/F) := by
  have window (i : ℕ) :=
    phaseBlock (N:=N) (fun j => x (i+j)) (fun j => s (i+j)) hf
      (fun j _ => floor (i+j)) (fun j _ => by simpa only [Nat.add_succ] using step (i+j)) sep table
  have h := Finset.sum_le_sum (s:=Finset.range K) (fun i _ => window i)
  rw [Finset.sum_comm] at h
  have shifts (j : ℕ) : ∑ i ∈ Finset.range K, 1 / x (i+j) =
      ∑ i ∈ Finset.range K, 1 / x i := by
    simpa only [Nat.add_comm j] using periodicSum (fun i => 1 / x i) (by simp [period]) j
  simp only [shifts,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ] at h
  apply le_of_mul_le_mul_left (a:=(N:ℚ)+1) _ (by positivity)
  linarith only [h]


private theorem phaseClock (k z : ℕ) :
    ∑ i ∈ Finset.range k, syrExp (syrIter i z) = (syrPath k z).sum := by
  induction k generalizing z with
  | zero => simp [syrPath]
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simpa only [syrIter, syrPath, List.sum_cons, add_comm] using
      congrArg (· + syrExp z) (ih (syrStep z))

private theorem circuitClock {a b : ℕ} {cs : List Circuit} (p : CircuitPath a cs b) :
    (cs.flatMap Circuit.exponents).sum = circuitSteps cs := by
  induction p with
  | nil => rfl
  | @cons x y z c cs fit _ ih =>
    have hr := fit.choose_spec.1
    simp [Circuit.exponents, circuitSteps, ih] at *
    omega

private theorem phaseLogStep {u v : ℕ} (s : ℕ) (hu : 0 < u) (hv : 0 < v)
    (he : 2^s*v=3*u+1) :
    s * Real.log 2 + Real.log v - Real.log u - Real.log 3 ≤ 1/(3*(u:ℝ)) := by
  have up : (0:ℝ) < u := by exact_mod_cast hu
  have vp : (0:ℝ) < v := by exact_mod_cast hv
  have he' : (2:ℝ)^s*v=3*u+1 := by exact_mod_cast he
  have eq : (2:ℝ)^s*v = (3*(u:ℝ))*(1+1/(3*u)) := by rw [he']; field_simp
  have g := congrArg Real.log eq
  rw [Real.log_mul (by positivity) vp.ne',
      Real.log_mul (by positivity : 3*(u:ℝ) ≠ 0) (by positivity),
      Real.log_mul (by norm_num) up.ne', Real.log_pow] at g
  have h := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<1+1/(3*(u:ℝ)))
  linarith only [g,h]

/-- The cyclic inverse-height sum controls the logarithmic gap on a circuit path. -/
theorem circuit_phase_log_gap {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) :
    logGap (circuitSteps cs) (circuitOdds cs) ≤
      (∑ i ∈ Finset.range (circuitOdds cs), 1/(syrIter i x:ℝ))/3 := by
  let K := circuitOdds cs
  let u (i : ℕ) := syrIter i x
  have odd : x%2=1 := (phase5% starts_odd) p ne
  have pos (i : ℕ) : 0 < u i := by have := syrIter_odd i x odd; dsimp [u]; omega
  have next (i : ℕ) : u (i+1)=syrStep (u i) := ((phaseSyr% syr_join) i 1 x).2
  have period (i : ℕ) : u (i+K)=u i := by
    dsimp [u,K]
    rw [Nat.add_comm, ((phaseSyr% syr_join) _ _ _).2, p.syr_exponents.2]
  have one (i : ℕ) :
      syrExp (u i) * Real.log 2 + Real.log (u (i+1)) - Real.log (u i) - Real.log 3 ≤
        (1/(u i:ℝ))/3 := by
    have hh := phaseLogStep (syrExp (u i)) (pos i) (pos (i+1))
      (by rw [next]; exact syrStep_factor _)
    rwa [div_div, mul_comm (u i:ℝ) 3]
  have sum := Finset.sum_le_sum (s:=Finset.range K) (fun i _ => one i)
  have time : (∑ i ∈ Finset.range K, (syrExp (u i):ℝ)) = circuitSteps cs := by
    exact_mod_cast (phaseClock K x).trans (p.syr_exponents.1 ▸ circuitClock p)
  have rot : ∑ i ∈ Finset.range K, Real.log (u (i+1)) =
      ∑ i ∈ Finset.range K, Real.log (u i) := by
    simpa only [Nat.add_comm 1] using
      periodicSum (fun j => Real.log (u j)) (by simp [period]) 1
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, time,
    rot, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_div] at sum
  simpa only [logGap,add_sub_cancel_right] using sum

private theorem rawOddFloor {F x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (hx : x ≠ 1)
    (raw : ∀ {z : ℕ}, 0 < z → z < F → ∃ t, iter t z = 1) (i : ℕ) : F ≤ syrIter i x := by
  have odd : x%2=1 := (phase5% starts_odd) p ne
  have even := syrIter_odd i x odd
  by_contra! small
  obtain ⟨t,hit⟩ := raw (by omega) small
  have kp := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have ticks : 0 < circuitTicks cs := by rw [circuitTicks_eq]; omega
  have result := (phase5% periodic_hit) (t:=i+(syrPath i x).sum+t) ticks p.iter_eq
    (by rw [(phase5% raw_add), ← syrIter_eq_iter _ _ odd, hit])
  omega

private theorem oddFloorOfPhase {x N F : ℕ} {C : ℚ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) (hx : x ≠ 1) (hf : 0 < F)
    (raw : ∀ {z : ℕ}, 0 < z → z < F → ∃ t, iter t z = 1)
    (sep : ∀ d : Fin (N+1), 0 < d.val → 2^(3^d.val).log2 < (3:ℕ)^d.val)
    (table : ∀ i : Fin (N+1), ∑ j ∈ Finset.range (N+1), phaseWeight i j ≤ (N+1:ℚ)*C)
    (coef : C*(1+1/(3*(F:ℚ)))^N/F/3 ≤ 4619298764995572921493/10^32) :
    190537 ≤ circuitOdds cs := by
  let K := circuitOdds cs
  let S := circuitSteps cs
  let u (i : ℕ) := syrIter i x
  let c : ℝ := 4619298764995572921493/10^32
  have next (i : ℕ) : u (i+1)=syrStep (u i) := ((phaseSyr% syr_join) i 1 x).2
  have period (i : ℕ) : u (i+K)=u i := by
    dsimp [u,K]
    rw [Nat.add_comm, ((phaseSyr% syr_join) _ _ _).2, p.syr_exponents.2]
  have reciprocals := cyclic_phase_reciprocal (K:=K) (N:=N) (F:=(F:ℚ))
    (fun i => (u i:ℚ)) (fun i => syrExp (u i)) (by exact_mod_cast hf)
    (fun i => by exact_mod_cast rawOddFloor p ne hx raw i) (by simp [period])
    (fun i => by rw [next]; exact_mod_cast syrStep_factor (u i)) sep table
  have r : ∑ i ∈ Finset.range K, 1/(u i:ℝ) ≤ (K:ℝ)*((C:ℝ)*(1+1/(3*(F:ℝ)))^N/(F:ℝ)) := by
    have realBound := (Rat.cast_le (K:=ℝ)).mpr reciprocals
    push_cast at realBound
    exact realBound
  have coeff : (C:ℝ)*(1+1/(3*(F:ℝ)))^N/(F:ℝ)/3 ≤ c := by
    have realBound := (Rat.cast_le (K:=ℝ)).mpr coef
    push_cast at realBound
    exact realBound
  have gap : logGap S K ≤ K*c := by
    have a := circuit_phase_log_gap p ne
    change logGap S K ≤ (∑ i ∈ Finset.range K, 1/(u i:ℝ))/3 at a
    apply a.trans ((div_le_div_of_nonneg_right r (by norm_num : (0:ℝ) ≤ 3)).trans _)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left coeff (Nat.cast_nonneg K)
  have f := (phase5% floor_of_hits) p ne hx raw
  have pos : 0 < logGap S K := (circuit_log_gap p ne hf f).1
  obtain ⟨al,ah,bl,bh⟩ := (phase7% growthLogs)
  have lo : 0 < 111202*Real.log 3-176251*Real.log 2 := by linarith only [ah,bl]
  have hi : 0 < 125743*Real.log 2-79335*(Real.log 3+c) := by
    dsimp [c]; linarith only [al,bh]
  have kp : (0:ℝ) < K := by exact_mod_cast (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply farey_denominator_minimal (A:=S) (p:=176251) (q:=111202) (P:=125743) (Q:=79335)
    (by decide)
  · have h : 0 < (S*111202-176251*(K:ℝ))*Real.log 2 := by
      dsimp [logGap] at pos
      linarith only [mul_pos kp lo, pos]
    exact_mod_cast (sub_pos.mp ((mul_pos_iff_of_pos_right lp).mp h))
  · have h : 0 < (125743*(K:ℝ)-S*79335)*Real.log 2 := by
      dsimp [logGap] at gap
      linarith only [mul_pos kp hi,gap]
    exact_mod_cast (sub_pos.mp ((mul_pos_iff_of_pos_right lp).mp h))

private def phaseRow (n i : ℕ) : ℚ := ∑ j ∈ Finset.range n, phaseWeight i j

private theorem nextPhaseRow (n i : ℕ) : phaseRow (n+1) (i+1) =
    phaseRow (n+1) i + phaseWeight (i+1) 0 - phaseWeight i n := by
  have shift (j : ℕ) : phaseWeight (i+1) (j+1) = phaseWeight i j := by
    simp [phaseWeight]
  unfold phaseRow
  rw [Finset.sum_range_succ' (fun j => phaseWeight (i+1) j),
    Finset.sum_range_succ (fun j => phaseWeight i j)]
  simp only [shift]
  ring

/-- Reuse consecutive row sums so the kernel checks one update per anchor. -/
private def checkPhaseRows (n : ℕ) (cap : ℚ) : ℕ → ℕ → ℚ → Bool
  | _, 0, _ => true
  | i, k+1, r => decide (r ≤ cap) &&
      checkPhaseRows n cap (i+1) k (r + phaseWeight (i+1) 0 - phaseWeight i n)

private theorem phaseRows_sound {n i k : ℕ} {cap : ℚ}
    (check : checkPhaseRows n cap i k (phaseRow (n+1) i) = true) :
    ∀ t < k, phaseRow (n+1) (i+t) ≤ cap := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    simp only [checkPhaseRows, Bool.and_eq_true, decide_eq_true_eq, ← nextPhaseRow] at check
    intro t ht
    cases t with
    | zero => simpa only [Nat.add_zero] using check.1
    | succ t => simpa only [Nat.succ_add, Nat.add_succ] using ih check.2 t (by omega)

private theorem phaseTable {n : ℕ} {C : ℚ}
    (check : checkPhaseRows n ((n+1:ℚ)*C) 0 (n+1) (phaseRow (n+1) 0) = true) :
    ∀ i : Fin (n+1), ∑ j ∈ Finset.range (n+1), phaseWeight i j ≤ (n+1:ℚ)*C := by
  intro i
  simpa only [Nat.zero_add,phaseRow] using phaseRows_sound check i.val i.isLt

private theorem phasePair {i j : ℕ} (ij : i < j) :
    (2:ℚ) * phaseWeight i j * phaseWeight j i = 1 := by
  rw [phaseWeight, ite_eq_left ij.le, phaseWeight, ite_eq_right (not_le.mpr ij)]
  dsimp only
  rw [pow_succ]
  field_simp

private theorem phasePairSum (i j : ℕ) : (141421356:ℚ)/10^8 ≤
    phaseWeight i j + phaseWeight j i := by
  by_cases eq : i = j
  · subst j; norm_num [phaseWeight]
  have e : 2 * phaseWeight i j * phaseWeight j i = 1 := by
    rcases lt_or_gt_of_ne eq with h|h
    · exact phasePair h
    · linarith only [phasePair h]
  have w (i j : ℕ) : 0 ≤ phaseWeight i j := by
    unfold phaseWeight
    split <;> positivity
  by_contra! bad
  have b := mul_pos (sub_pos.mpr bad)
    (by linarith only [w i j, w j i] : 0 < (141421356:ℚ)/10^8 +
      (phaseWeight i j + phaseWeight j i))
  nlinarith only [e, b, sq_nonneg (phaseWeight i j - phaseWeight j i)]

/-- No choice of unweighted window width drives its worst-anchor coefficient below this bound. -/
theorem phase_mean_lower_bound {n : ℕ} (hn : 0 < n) {C : ℚ}
    (table : ∀ i : Fin n, ∑ j ∈ Finset.range n, phaseWeight i j ≤ (n:ℚ)*C) :
    (70710678:ℚ)/10^8 ≤ C := by
  let W := fun i j => phaseWeight i j
  have t : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, W i j) ≤
      ∑ _i ∈ Finset.range n, (n:ℚ)*C :=
    Finset.sum_le_sum (fun i hi => table ⟨i, Finset.mem_range.mp hi⟩)
  have bound : (∑ _i ∈ Finset.range n, ∑ _j ∈ Finset.range n, (141421356:ℚ)/10^8) ≤
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (W i j + W j i) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => phasePairSum i j))
  have flip : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, W j i) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, W i j := Finset.sum_comm
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    flip] at bound
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at t
  have hnr : (0:ℚ) < n := by exact_mod_cast hn
  apply le_of_mul_le_mul_left (a:=(n:ℚ)*(n:ℚ)) _ (mul_pos hnr hnr)
  linarith only [bound,t]

/-- The 36-source cutoff uses all 35 affine corrections, including blocks wrapping the cycle. -/
theorem odd_floor_of_raw_5317305095 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (hx : x ≠ 1)
    (raw : ∀ {z : ℕ}, 0 < z → z < 5317305095 → ∃ t, iter t z = 1) :
    190537 ≤ circuitOdds cs :=
  oddFloorOfPhase (N:=35) (C:=1963999721309783479/2665339502805909504)
    p ne hx (by decide) raw (by decide +kernel) (phaseTable (by decide +kernel)) (by decide +kernel)

/-- The 53-source cutoff uses the sharper average at anchor 52. -/
theorem odd_floor_of_raw_5244783413 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (hx : x ≠ 1)
    (raw : ∀ {z : ℕ}, 0 < z → z < 5244783413 → ∃ t, iter t z = 1) :
    190537 ≤ circuitOdds cs :=
  oddFloorOfPhase (N:=52) (C:=372554980464678748028054885/512584547516602770075418624)
    p ne hx (by decide) raw (by decide +kernel) (phaseTable (by decide +kernel)) (by decide +kernel)

/-- The 665-source certificate verifies all anchor sums by consecutive differences. -/
theorem odd_floor_of_raw_5208144696 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (hx : x ≠ 1)
    (raw : ∀ {z : ℕ}, 0 < z → z < 5208144696 → ∃ t, iter t z = 1) :
    190537 ≤ circuitOdds cs :=
  oddFloorOfPhase (N:=664) (C:=721739260132501967/10^18)
    p ne hx (by decide) raw (by decide +kernel) (phaseTable (by decide +kernel)) (by decide +kernel)

/-- The known raw floor leaves four shortcut/odd clock pairs strictly below 190537. -/
theorem small_odd_step_clocks {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (hx : x ≠ 1) (small : circuitOdds cs < 190537) :
    (circuitSteps cs, circuitOdds cs) = (125743,79335) ∨
    (circuitSteps cs, circuitOdds cs) = (200978,126803) ∨
    (circuitSteps cs, circuitOdds cs) = (251486,158670) ∨
    (circuitSteps cs, circuitOdds cs) = (276213,174271) := by
  have f := valley_floor p ne hx
  obtain ⟨al,ah,bl,bh⟩ := (phase7% growthLogs)
  have two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have kp : (0:ℝ) < circuitOdds cs := by
    exact_mod_cast (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have lo : (176251:ℝ)/111202 < delta := by
    rw [delta,div_lt_div_iff₀ (by norm_num) two]
    linarith only [ah,bl]
  have lower : 176251*circuitOdds cs < circuitSteps cs*111202 := by
    exact_mod_cast (div_lt_div_iff₀ (by norm_num) kp).mp
      (lo.trans (eliahou_log_ratio p ne (by decide) f).1)
  have upper : circuitSteps cs*47468 < 75235*circuitOdds cs := by
    by_contra! contrary
    have cross : 75235*(circuitOdds cs:ℝ) ≤ (circuitSteps cs:ℝ)*47468 := by exact_mod_cast contrary
    have w := Collatz.Wave6.HighCircuitExclusions.weighted_odd_gap p (by decide) f
    have len : (circuitOdds cs:ℝ)+cs.length ≤ circuitSteps cs := by exact_mod_cast p.count_bounds.2
    norm_num [logGap] at w
    have coeff : 0 ≤ 12079669248*Real.log 2 - 1 := by linarith only [al]
    have cal : (47468:ℝ)*(12079669248*Real.log 3+1) < 75235*(12079669248*Real.log 2-1) := by
      linarith only [al,bh]
    nlinarith only [mul_le_mul_of_nonneg_right cross coeff, mul_lt_mul_of_pos_right cal kp,w,len]
  let a : ℤ := (circuitSteps cs:ℤ)*31867-50508*(circuitOdds cs:ℤ)
  let b : ℤ := 75235*(circuitOdds cs:ℤ)-47468*(circuitSteps cs:ℤ)
  have k : (circuitOdds cs:ℤ) = 47468*a+31867*b := by dsimp [a,b]; ring
  have clock : (circuitSteps cs:ℤ) = 75235*a+50508*b := by dsimp [a,b]; ring
  have rb : 0 < b := by dsimp [b]; omega
  have ra : 0 < a := by omega
  have ra' : a ≤ 3 := by omega
  have rb' : b ≤ 4 := by omega
  simp only [Prod.mk.injEq]
  interval_cases a <;> interval_cases b <;> omega

private theorem phasePrefixMinimum {K : ℕ} (hk : 0 < K) (a : ℕ → ℝ)
    (per : ∀ i, a (i+K)=a i) (total : 0 ≤ ∑ j ∈ Finset.range K, a j) :
    ∃ i < K, ∀ t, 0 ≤ ∑ j ∈ Finset.range t, a (i+j) := by
  let A (j : ℕ) := ∑ k ∈ Finset.range j, a k
  have add (i j : ℕ) : A (i+j) = A i + ∑ k ∈ Finset.range j, a (i+k) :=
    Finset.sum_range_add a i j
  obtain ⟨i,hi,minim⟩ := (Finset.range K).exists_min_image A ⟨0, Finset.mem_range.mpr hk⟩
  have lower (j : ℕ) : A i ≤ A j := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases hj : j<K
      · exact minim j (Finset.mem_range.mpr hj)
      · have jl : K ≤ j := by omega
        have bound := ih (j-K) (by omega)
        have eq := add (j-K) K
        rw [Nat.sub_add_cancel jl, periodicSum a per] at eq
        linarith only [bound,eq,total]
  exact ⟨i,Finset.mem_range.mp hi,fun t => by linarith only [add i t, lower (i+t)]⟩

private theorem prefixAnchorOfGap {x T : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (base : (circuitOdds cs:ℝ)/T ≤ 3*logGap (circuitSteps cs) (circuitOdds cs)) :
    ∃ i < circuitOdds cs, ∀ t : ℕ, (t:ℝ)/T ≤
      ∑ j ∈ Finset.range t, 1/(syrIter (i+j) x:ℝ) := by
  let K := circuitOdds cs
  let u (i : ℕ) := syrIter i x
  have per (i : ℕ) : u (i+K)=u i := by
    dsimp [u,K]
    rw [Nat.add_comm, ((phaseSyr% syr_join) _ _ _).2, p.syr_exponents.2]
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have gap := circuit_phase_log_gap p ne
  let excess (i : ℕ) : ℝ := 1/(u i:ℝ)-1/(T:ℝ)
  have nonneg : 0 ≤ ∑ j ∈ Finset.range K, excess j := by
    simp only [excess, Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    dsimp only [K,u]
    rw [mul_one_div]
    linarith only [gap,base]
  obtain ⟨i,hi,h⟩ := phasePrefixMinimum (K:=K) hk excess (by intro i; simp only [excess,per]) nonneg
  refine ⟨i,hi,fun t => ?_⟩
  have bounds := h t
  simp only [excess,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at bounds
  dsimp only [u] at bounds
  rwa [mul_one_div, sub_nonneg] at bounds

/-- Every candidate below the new cutoff contains a single anchor that sustains the
    required reciprocal excess through every forward prefix, including repeated laps. -/
theorem small_clock_prefix_anchor {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (hx : x ≠ 1) (small : circuitOdds cs < 190537) :
    ∃ i < circuitOdds cs, ∀ t : ℕ, (t:ℝ)/7216102493 ≤
      ∑ j ∈ Finset.range t, 1/(syrIter (i+j) x:ℝ) := by
  apply prefixAnchorOfGap p ne
  obtain ⟨al,_,_,bh⟩ := (phase7% growthLogs)
  have h := small_odd_step_clocks p ne hx small
  simp only [Prod.mk.injEq] at h
  rcases h with h|h|h|h <;> rw [h.1,h.2] <;> norm_num [logGap] <;> linarith only [al,bh]



open Collatz.Wave1.AdversarialBarriers

private abbrev anchorScale : ℕ := 16384

private def AnchorLive (F T v : ℕ) (e : ℤ) : Prop :=
  (∀ j, F ≤ iter j v) ∧ ∃ h u : ℕ, v = 2^h*u ∧ u%2=1 ∧
    ∀ k : ℕ, (k:ℝ)*anchorScale ≤ (e:ℝ) +
      ∑ j ∈ Finset.range k, ((T*anchorScale:ℕ):ℝ)/(syrIter j u:ℝ)

private def updateCredit (F T b : ℕ) (e : ℤ) : ℤ :=
  if b%2 = 0 then e else e + (((T*anchorScale)/(max F b)+1:ℕ):ℤ) - anchorScale

private theorem stepLive {F T v b : ℕ} {e : ℤ} (hf : 0 < F) (live : AnchorLive F T v e)
    (low : b ≤ v) (par : v%2=b%2) : AnchorLive F T (shortStep v) (updateCredit F T b e) := by
  obtain ⟨stay,h,u,eq,odd,hist⟩ := live
  refine ⟨fun j => by rw [shortStep_eq_iter, ← (phase5% raw_add)]; exact stay _, ?_⟩
  by_cases ev : b%2=0
  · have hv : v%2=0 := par.trans ev
    cases h with
    | zero => simp only [pow_zero,one_mul] at eq; omega
    | succ h =>
      have vd : v=2*(2^h*u) := by rw [eq,pow_succ]; ring
      exact ⟨h,u,by rw [shortStep,ite_eq_left hv,vd]; omega,odd,by simpa [updateCredit,ev] using hist⟩
  · have hv : v%2=1 := by omega
    have hz : h=0 := by
      cases h with
      | zero => rfl
      | succ h =>
        have vd : v=2*(2^h*u) := by rw [eq,pow_succ]; ring
        omega
    subst h
    simp only [pow_zero,one_mul] at eq
    subst u
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (syrExp_pos hv).ne'
    have sf := syrStep_factor v
    rw [ha,pow_succ,show 2^a*2*syrStep v=2*(2^a*syrStep v) by ring] at sf
    refine ⟨a,syrStep v,by simp only [shortStep,ite_eq_right (by omega : v%2≠0)]; omega,
      syrStep_odd _,?_⟩
    have d : 0 < max F b := lt_of_lt_of_le hf (le_max_left ..)
    have mv : max F b ≤ v := max_le (stay 0) low
    have num : T*anchorScale ≤ ((T*anchorScale)/(max F b)+1)*v := by
      apply le_trans _ (Nat.mul_le_mul_left _ mv)
      have := Nat.div_add_mod (T*anchorScale) (max F b)
      have := Nat.mod_lt (T*anchorScale) d
      rw [Nat.add_mul,one_mul,Nat.mul_comm (_ / _) _]
      omega
    have vr : (0:ℝ)<v := by exact_mod_cast d.trans_le mv
    have pay : ((T*anchorScale:ℕ):ℝ)/(v:ℝ) ≤ (((T*anchorScale)/(max F b)+1:ℕ):ℝ) :=
      (div_le_iff₀ vr).2 (by exact_mod_cast num)
    intro k
    have hh := hist (k+1)
    rw [Finset.sum_range_succ'] at hh
    change (↑(k+1):ℝ)*anchorScale ≤ (e:ℝ) +
      ((∑ i ∈ Finset.range k, ((T*anchorScale:ℕ):ℝ)/(syrIter i (syrStep v):ℝ)) +
        ((T*anchorScale:ℕ):ℝ)/(v:ℝ)) at hh
    rw [Nat.cast_succ] at hh
    simp only [updateCredit,ite_eq_right ev,Int.cast_sub,Int.cast_add,Int.cast_natCast]
    linarith only [hh,pay]

private def anchorScan (F T : ℕ) : ℕ → ℕ → ℕ → ℤ → Bool
  | 0,b,_,e => e<0 || (phase5% reachesBelow) F 128 b
  | d+1,b,g,e =>
    e<0 || b+g*(2^(d+1)-1)<F ||
      (anchorScan F T d (shortStep b) (if b%2=0 then g else 3*g) (updateCredit F T b e) &&
       anchorScan F T d (shortStep (b+g)) (if (b+g)%2=0 then g else 3*g) (updateCredit F T (b+g) e))

private theorem anchorScan_sound {F T d b g q : ℕ} {e : ℤ} (hf : 0<F) (cert : anchorScan F T d b g e)
    (hq : q < 2^d) : ¬AnchorLive F T (b+g*q) e := by
  intro live
  have cre : 0 ≤ e := by
    obtain ⟨_,_,_,_,_,hh⟩ := live
    have h := hh 0
    simp only [Nat.cast_zero,zero_mul,Finset.range_zero,Finset.sum_empty,add_zero] at h
    exact_mod_cast h
  induction d generalizing b g q e with
  | zero =>
    have eq : q=0 := by simpa using hq
    subst q
    simp only [Nat.mul_zero,Nat.add_zero] at live
    simp only [anchorScan,decide_eq_false (not_lt.mpr cre),Bool.false_or] at cert
    obtain ⟨t,ht⟩ := (phase5% reachesBelow_sound) cert
    exact (not_lt_of_ge (live.1 t)) ht
  | succ d ih =>
    have bm : b+g*q ≤ b+g*(2^(d+1)-1) := Nat.add_le_add_left (Nat.mul_le_mul_left g (by omega)) b
    have hi := (live.1 0).trans bm
    simp only [anchorScan,decide_eq_false (not_lt.mpr cre),
      decide_eq_false (not_lt.mpr hi),Bool.false_or,Bool.and_eq_true] at cert
    have half : q/2 < 2^d := by rw [pow_succ] at hq; omega
    let r := q%2
    let a := b+g*r
    have vr : b+g*q = a+2*(g*(q/2)) := by
      dsimp [a,r]; rw [← mul_assoc 2 g, Nat.mul_comm 2 g,Nat.mul_assoc g,
        Nat.add_assoc, ← Nat.mul_add, Nat.mod_add_div]
    have par : (b+g*q)%2=a%2 := by rw [vr]; omega
    have next := stepLive hf live (by rw [vr]; omega : a ≤ b+g*q) par
    rw [vr,(phase5% step_lift)] at next
    have cr : 0 ≤ updateCredit F T a e := by
      obtain ⟨_,_,_,_,_,hh⟩ := next
      have h := hh 0
      simp only [Nat.cast_zero,zero_mul,Finset.range_zero,Finset.sum_empty,add_zero] at h
      exact_mod_cast h
    rcases (show r=0 ∨ r=1 by dsimp [r]; omega) with hr|hr
    · simp only [a,hr,Nat.mul_zero,Nat.add_zero] at next cr
      exact ih cert.1 half next cr
    · simp only [a,hr,Nat.mul_one] at next cr
      exact ih cert.2 half next cr

private theorem prefixRawStay {F x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (hx : x ≠ 1) (raw : ∀ {z : ℕ}, 0<z → z<F → ∃ t, iter t z=1) (i j : ℕ) : F ≤ iter j (syrIter i x) := by
  have odd : x%2=1 := (phase5% starts_odd) p ne
  have qodd := syrIter_odd i x odd
  have pos (k n : ℕ) (hn : 0<n) : 0 < iter k n := by
    induction k generalizing n with
    | zero => exact hn
    | succ k ih => apply ih; simp only [step]; split <;> omega
  by_contra! small
  obtain ⟨t,hit⟩ := raw (pos j _ (by omega)) small
  have ticks : 0 < circuitTicks cs := by
    rw [circuitTicks_eq]
    have := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
    omega
  have h := (phase5% periodic_hit) (t:=i+(syrPath i x).sum+(j+t)) ticks p.iter_eq
    (by rw [(phase5% raw_add), ← syrIter_eq_iter _ _ odd,(phase5% raw_add),hit])
  omega

private theorem excludeAnchor {F T x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) (hx : x ≠ 1) (raw : ∀ {z : ℕ}, 0<z → z<F → ∃ t, iter t z=1) (ht : 0<T)
    (base : (circuitOdds cs:ℝ)/T ≤ 3*logGap (circuitSteps cs) (circuitOdds cs))
    (ex : ∀ n, F ≤ n → n ≤ T → ¬AnchorLive F T n 0) : False := by
  obtain ⟨i,_,good⟩ := prefixAnchorOfGap p ne base
  let u := syrIter i x
  have odd : u%2=1 := syrIter_odd i x ((phase5% starts_odd) p ne)
  have st := prefixRawStay p ne hx raw i
  have tl : 0 < (T:ℝ) := by exact_mod_cast ht
  have ul : 0 < (u:ℝ) := by exact_mod_cast (show 0<u by omega)
  have ub : u≤T := by
    have one := good 1
    simp only [Finset.sum_range_one,Nat.add_zero,Nat.cast_one] at one
    exact_mod_cast (le_of_not_gt (fun bad => (not_lt_of_ge one) (one_div_lt_one_div_of_lt tl bad)) : (u:ℝ) ≤ T)
  apply ex u (st 0) ub
  refine ⟨st,0,u,by simp,odd,?_⟩
  intro k
  have h := mul_le_mul_of_nonneg_right (good k)
    (show 0 ≤ (T:ℝ)*anchorScale by positivity)
  have eq (j : ℕ) : syrIter j u = syrIter (i+j) x := ((phaseSyr% syr_join) i j x).2.symm
  simp only [Int.cast_zero,zero_add,eq,Nat.cast_mul]
  rw [Finset.sum_mul] at h
  have id (v : ℝ) : 1/v*((T:ℝ)*anchorScale) = ((T:ℝ)*anchorScale)/v := by ring
  simp only [id] at h
  have idL : ((k:ℝ)/T)*((T:ℝ)*anchorScale)=(k:ℝ)*anchorScale := by field_simp
  rw [idL] at h
  exact h

set_option Elab.async false
private theorem checkClock32Band0 : anchorScan (2^32) 7216102493 27 ((2^32)+0*2^27) 1 0 := by decide +kernel
private theorem checkClock32Band1 : anchorScan (2^32) 7216102493 27 ((2^32)+1*2^27) 1 0 := by decide +kernel
private theorem checkClock32Band2 : anchorScan (2^32) 7216102493 27 ((2^32)+2*2^27) 1 0 := by decide +kernel
private theorem checkClock32Band3 : anchorScan (2^32) 7216102493 27 ((2^32)+3*2^27) 1 0 := by decide +kernel
private theorem checkClock32Band4 : anchorScan (2^32) 7216102493 27 ((2^32)+4*2^27) 1 0 := by decide +kernel
private theorem checkClock32Band5 : anchorScan (2^32) 7216102493 27 ((2^32)+5*2^27) 1 0 := by decide +kernel
private theorem checkClock32Band6 : anchorScan (2^32) 7216102493 27 ((2^32)+6*2^27) 1 0 := by decide +kernel
private theorem checkClock32Band7 : anchorScan (2^32) 7216102493 27 ((2^32)+7*2^27) 1 0 := by decide +kernel
private theorem checkClock32Band8 : anchorScan (2^32) 7216102493 27 ((2^32)+8*2^27) 1 0 := by decide +kernel
private theorem checkClock32Band9 : anchorScan (2^32) 7216102493 27 ((2^32)+9*2^27) 1 0 := by decide +kernel
private theorem checkClock32Band10 : anchorScan (2^32) 7216102493 27 ((2^32)+10*2^27) 1 0 := by decide +kernel
private theorem checkClock32Band11 : anchorScan (2^32) 7216102493 27 ((2^32)+11*2^27) 1 0 := by decide +kernel
private theorem checkClock32Band12 : anchorScan (2^32) 7216102493 27 ((2^32)+12*2^27) 1 0 := by decide +kernel
private theorem checkClock32Band13 : anchorScan (2^32) 7216102493 27 ((2^32)+13*2^27) 1 0 := by decide +kernel
private theorem checkClock32Band14 : anchorScan (2^32) 7216102493 27 ((2^32)+14*2^27) 1 0 := by decide +kernel
private theorem checkClock32Band15 : anchorScan (2^32) 7216102493 27 ((2^32)+15*2^27) 1 0 := by decide +kernel
private theorem checkClock32Band16 : anchorScan (2^32) 7216102493 27 ((2^32)+16*2^27) 1 0 := by decide +kernel
private theorem checkClock32Band17 : anchorScan (2^32) 7216102493 27 ((2^32)+17*2^27) 1 0 := by decide +kernel
private theorem checkClock32Band18 : anchorScan (2^32) 7216102493 27 ((2^32)+18*2^27) 1 0 := by decide +kernel
private theorem checkClock32Band19 : anchorScan (2^32) 7216102493 27 ((2^32)+19*2^27) 1 0 := by decide +kernel
private theorem checkClock32Band20 : anchorScan (2^32) 7216102493 27 ((2^32)+20*2^27) 1 0 := by decide +kernel
private theorem checkClock32Band21 : anchorScan (2^32) 7216102493 27 ((2^32)+21*2^27) 1 0 := by decide +kernel
private theorem checkClock32 : ∀ i : Fin 22,
    anchorScan (2^32) 7216102493 27 (2^32+i.val*2^27) 1 0 := by
  intro i
  fin_cases i
  · exact checkClock32Band0
  · exact checkClock32Band1
  · exact checkClock32Band2
  · exact checkClock32Band3
  · exact checkClock32Band4
  · exact checkClock32Band5
  · exact checkClock32Band6
  · exact checkClock32Band7
  · exact checkClock32Band8
  · exact checkClock32Band9
  · exact checkClock32Band10
  · exact checkClock32Band11
  · exact checkClock32Band12
  · exact checkClock32Band13
  · exact checkClock32Band14
  · exact checkClock32Band15
  · exact checkClock32Band16
  · exact checkClock32Band17
  · exact checkClock32Band18
  · exact checkClock32Band19
  · exact checkClock32Band20
  · exact checkClock32Band21

/-- Absolute odd integrality and a forward excess sieve suffice at the 32-bit raw floor. -/
theorem odd_floor_of_raw_two_pow_32 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (hx : x ≠ 1)
    (raw : ∀ {z : ℕ}, 0<z → z<2^32 → ∃ t, iter t z=1) : 190537 ≤ circuitOdds cs := by
  by_contra! small
  apply excludeAnchor (T:=7216102493) p ne hx raw (by decide)
  · obtain ⟨al,_,_,bh⟩ := (phase7% growthLogs)
    have h := small_odd_step_clocks p ne hx small
    simp only [Prod.mk.injEq] at h
    rcases h with h|h|h|h <;> rw [h.1,h.2] <;> norm_num [logGap] <;> linarith only [al,bh]
  · intro u lo hi live
    let i := (u-2^32)/2^27
    let q := (u-2^32)%2^27
    have il : i<22 := by dsimp [i] at *; omega
    have eql : 2^32+i*2^27+1*q=u := by dsimp [i,q]; omega
    exact anchorScan_sound (by decide) (checkClock32 ⟨i,il⟩)
      (by dsimp [q]; omega : q<2^27) (eql ▸ live)


end CyclicPhases

section CircuitExclusion
open Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave5A Collatz.Wave6.HighCircuitExclusions Collatz.Wave7.FiftyPlusCircuits Collatz.Wave8A

set_option quotPrecheck false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

local elab "p5% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.UnconditionalCircuits
      (`Collatz.Wave5A ++ n.getId.eraseMacroScopes))

local elab "p6% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave6.HighCircuitExclusions
      (`Collatz.Wave6.HighCircuitExclusions ++ n.getId.eraseMacroScopes))

local elab "p7% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave7.FiftyPlusCircuits
      (`Collatz.Wave7.FiftyPlusCircuits ++ n.getId.eraseMacroScopes))

local elab "p8% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave8.SixtyPlusCircuits
      (`Collatz.Wave8A ++ n.getId.eraseMacroScopes))

local notation "Open₉" => (p5% OpenBudget)
local notation "High₉" => (p5% highCount)
local notation "Linear₉" => (p8% LinearArc)


private def memo9 := (p8% addCap) (p8% fiveMemo) 34 6 150
private theorem memo9_sound : (p8% MemoSound) memo9 :=
  (p8% addCap_sound) (fun h x p l => (p8% fiveMemo_sound) h x p l)
    (fun q l n => (p8% six34_from_progressions) q l n)


local elab "packed3% " v:num s:num e:num : term => do
  let hint := (p8% planHint) memo9 (3+e.getNat+2) 3 v.getNat s.getNat e.getNat 58
  pure <| (p8% quoteHint) hint
local macro "compact3_cell " name:ident code:ident v:num s:num e:num : command =>
  `(section
    private noncomputable def $code : (p8% PrefixHint) := packed3% $v $s $e
    private theorem $name : (p8% PacketBound) 3 $v $s $e 58 :=
      (p8% checkedCover) (hint:=$code) memo9_sound (by decide +kernel)
    end)
compact3_cell spc0 plc0 1 4 47
compact3_cell spc1 plc1 3 8 46
compact3_cell spc2 plc2 7 16 45
compact3_cell spc3 plc3 15 32 44
compact3_cell spc4 plc4 31 64 43
compact3_cell spc5 plc5 63 128 42
compact3_cell spc6 plc6 127 256 41
compact3_cell spc7 plc7 255 512 40
compact3_cell spc8 plc8 511 1024 39
compact3_cell spc9 plc9 1023 2048 38
compact3_cell spc10 plc10 2047 8192 36
compact3_cell spc11 plc11 6143 8192 36
compact3_cell spc12 plc12 4095 16384 35
compact3_cell spc13 plc13 12287 16384 35
compact3_cell spc14 plc14 8191 32768 34
compact3_cell spc15 plc15 24575 32768 34
compact3_cell spc16 plc16 16383 131072 32
compact3_cell spc17 plc17 81919 131072 32
compact3_cell spc18 plc18 49151 65536 33
compact3_cell spc19 plc19 32767 131072 32
compact3_cell spc20 plc20 98303 262144 31
compact3_cell spc21 plc21 229375 262144 31
compact3_cell spc22 plc22 65535 524288 30
compact3_cell spc23 plc23 327679 524288 30
compact3_cell spc24 plc24 196607 262144 31
compact3_cell spc25 plc25 131071 524288 30
compact3_cell spc26 plc26 393215 1048576 29
compact3_cell spc27 plc27 917503 1048576 29
compact3_cell spc28 plc28 262143 4194304 27
compact3_cell spc29 plc29 2359295 4194304 27
compact3_cell spc30 plc30 1310719 2097152 28
compact3_cell spc31 plc31 786431 1048576 29
compact3_cell spc32 plc32 524287 2097152 28
compact3_cell spc33 plc33 1572863 8388608 26
compact3_cell spc34 plc34 5767167 8388608 26
compact3_cell spc35 plc35 3670015 4194304 27
compact3_cell spc36 plc36 1048575 16777216 25
compact3_cell spc37 plc37 9437183 16777216 25
compact3_cell spc38 plc38 5242879 8388608 26
compact3_cell spc39 plc39 3145727 4194304 27
compact3_cell spc40 plc40 2097151 8388608 26
compact3_cell spc41 plc41 6291455 33554432 24
compact3_cell spc42 plc42 23068671 33554432 24
compact3_cell spc43 plc43 14680063 16777216 25
compact3_cell spc44 plc44 4194303 67108864 23
compact3_cell spc45 plc45 37748735 67108864 23
compact3_cell spc46 plc46 20971519 33554432 24
compact3_cell spc47 plc47 12582911 16777216 25
compact3_cell spc48 plc48 8388607 33554432 24
compact3_cell spc49 plc49 25165823 268435456 21
compact3_cell spc50 plc50 159383551 268435456 21
compact3_cell spc51 plc51 92274687 134217728 22
compact3_cell spc52 plc52 58720255 67108864 23
compact3_cell spc53 plc53 16777215 268435456 21
compact3_cell spc54 plc54 150994943 268435456 21
compact3_cell spc55 plc55 83886079 134217728 22
compact3_cell spc56 plc56 50331647 67108864 23
compact3_cell spc57 plc57 33554431 134217728 22
compact3_cell spc58 plc58 100663295 536870912 20
compact3_cell spc59 plc59 369098751 536870912 20
compact3_cell spc60 plc60 234881023 268435456 21
compact3_cell spc61 plc61 67108863 536870912 20
compact3_cell spc62 plc62 335544319 536870912 20
compact3_cell spc63 plc63 201326591 268435456 21
compact3_cell spc64 plc64 134217727 536870912 20
compact3_cell spc65 plc65 402653183 1073741824 19
compact3_cell spc66 plc66 939524095 1073741824 19
compact3_cell spc67 plc67 268435455 1073741824 19
compact3_cell spc68 plc68 805306367 1073741824 19
compact3_cell spc69 plc69 536870911 1073741824 19
compact3_cell spc70 plc70 1073741823 2147483648 18
compact3_cell spc71 plc71 2147483647 4294967296 17
compact3_cell spc72 plc72 4294967295 8589934592 16
compact3_cell spc73 plc73 8589934591 17179869184 15
compact3_cell spc74 plc74 17179869183 34359738368 14
compact3_cell spc75 plc75 34359738367 68719476736 13
compact3_cell spc76 plc76 68719476735 68719476736 13

private theorem compactRow3 : (p8% PrefixCap) 49 3 92 :=
  (p8% allOddCover) (e:=48) (k:=92) (by decide) (by decide) ((p8% splitPacket) spc0 ((p8% splitPacket) spc1 ((p8% splitPacket) spc2 ((p8% splitPacket) spc3 ((p8% splitPacket) spc4 ((p8% splitPacket) spc5 ((p8% splitPacket) spc6 ((p8% splitPacket) spc7 ((p8% splitPacket) spc8 ((p8% splitPacket) spc9 ((p8% splitPacket) ((p8% splitPacket) spc10 spc11) ((p8% splitPacket) ((p8% splitPacket) spc12 spc13) ((p8% splitPacket) ((p8% splitPacket) spc14 spc15) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc16 spc17) spc18) ((p8% splitPacket) ((p8% splitPacket) spc19 ((p8% splitPacket) spc20 spc21)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc22 spc23) spc24) ((p8% splitPacket) ((p8% splitPacket) spc25 ((p8% splitPacket) spc26 spc27)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc28 spc29) spc30) spc31) ((p8% splitPacket) ((p8% splitPacket) spc32 ((p8% splitPacket) ((p8% splitPacket) spc33 spc34) spc35)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc36 spc37) spc38) spc39) ((p8% splitPacket) ((p8% splitPacket) spc40 ((p8% splitPacket) ((p8% splitPacket) spc41 spc42) spc43)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc44 spc45) spc46) spc47) ((p8% splitPacket) ((p8% splitPacket) spc48 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc49 spc50) spc51) spc52)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc53 spc54) spc55) spc56) ((p8% splitPacket) ((p8% splitPacket) spc57 ((p8% splitPacket) ((p8% splitPacket) spc58 spc59) spc60)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc61 spc62) spc63) ((p8% splitPacket) ((p8% splitPacket) spc64 ((p8% splitPacket) spc65 spc66)) ((p8% splitPacket) ((p8% splitPacket) spc67 spc68) ((p8% splitPacket) spc69 ((p8% splitPacket) spc70 ((p8% splitPacket) spc71 ((p8% splitPacket) spc72 ((p8% splitPacket) spc73 ((p8% splitPacket) spc74 ((p8% splitPacket) spc75 spc76)))))))))))))))))))))))))))))))))))
private def memoStage3 := (p8% addCap) memo9 49 3 92
private theorem memoStage3_sound : (p8% MemoSound) memoStage3 :=
  (p8% addCap_sound) (fun h x p l => memo9_sound h x p l) (fun q l n => compactRow3 q l n)

local elab "packed4% " v:num s:num e:num : term => do
  let hint := (p8% planHint) memoStage3 (4+e.getNat+2) 4 v.getNat s.getNat e.getNat 42
  pure <| (p8% quoteHint) hint
local macro "compact4_cell " name:ident code:ident v:num s:num e:num : command =>
  `(section
    private noncomputable def $code : (p8% PrefixHint) := packed4% $v $s $e
    private theorem $name : (p8% PacketBound) 4 $v $s $e 42 :=
      (p8% checkedCover) (hint:=$code) memoStage3_sound (by decide +kernel)
    end)
compact4_cell spc77 plc77 1 4 40
compact4_cell spc78 plc78 3 8 39
compact4_cell spc79 plc79 7 16 38
compact4_cell spc80 plc80 15 32 37
compact4_cell spc81 plc81 31 64 36
compact4_cell spc82 plc82 63 128 35
compact4_cell spc83 plc83 127 256 34
compact4_cell spc84 plc84 255 512 33
compact4_cell spc85 plc85 511 1024 32
compact4_cell spc86 plc86 1023 2048 31
compact4_cell spc87 plc87 2047 4096 30
compact4_cell spc88 plc88 4095 8192 29
compact4_cell spc89 plc89 8191 16384 28
compact4_cell spc90 plc90 16383 65536 26
compact4_cell spc91 plc91 49151 131072 25
compact4_cell spc92 plc92 114687 524288 23
compact4_cell spc93 plc93 376831 1048576 22
compact4_cell spc94 plc94 901119 8388608 19
compact4_cell spc95 plc95 5095423 268435456 14
compact4_cell spc96 plc96 139313151 268435456 14
compact4_cell spc97 plc97 72204287 134217728 15
compact4_cell spc98 plc98 38649855 67108864 16
compact4_cell spc99 plc99 21872639 33554432 17
compact4_cell spc100 plc100 13484031 16777216 18
compact4_cell spc101 plc101 2998271 4194304 20
compact4_cell spc102 plc102 1949695 2097152 21
compact4_cell spc103 plc103 245759 262144 24
compact4_cell spc104 plc104 32767 262144 24
compact4_cell spc105 plc105 163839 524288 23
compact4_cell spc106 plc106 425983 1048576 22
compact4_cell spc107 plc107 950271 2097152 21
compact4_cell spc108 plc108 1998847 8388608 19
compact4_cell spc109 plc109 6193151 16777216 18
compact4_cell spc110 plc110 14581759 67108864 16
compact4_cell spc111 plc111 48136191 268435456 14
compact4_cell spc112 plc112 182353919 268435456 14
compact4_cell spc113 plc113 115245055 134217728 15
compact4_cell spc114 plc114 31358975 33554432 17
compact4_cell spc115 plc115 4095999 4194304 20
compact4_cell spc116 plc116 98303 131072 25
compact4_cell spc117 plc117 65535 262144 24
compact4_cell spc118 plc118 196607 524288 23
compact4_cell spc119 plc119 458751 1048576 22
compact4_cell spc120 plc120 983039 2097152 21
compact4_cell spc121 plc121 2031615 4194304 20
compact4_cell spc122 plc122 4128767 33554432 17
compact4_cell spc123 plc123 20905983 67108864 16
compact4_cell spc124 plc124 54460415 134217728 15
compact4_cell spc125 plc125 121569279 268435456 14
compact4_cell spc126 plc126 255787007 268435456 14
compact4_cell spc127 plc127 12517375 16777216 18
compact4_cell spc128 plc128 8323071 8388608 19
compact4_cell spc129 plc129 131071 1048576 22
compact4_cell spc130 plc130 655359 4194304 20
compact4_cell spc131 plc131 2752511 67108864 16
compact4_cell spc132 plc132 36306943 268435456 14
compact4_cell spc133 plc133 170524671 268435456 14
compact4_cell spc134 plc134 103415807 134217728 15
compact4_cell spc135 plc135 19529727 33554432 17
compact4_cell spc136 plc136 11141119 16777216 18
compact4_cell spc137 plc137 6946815 8388608 19
compact4_cell spc138 plc138 1703935 2097152 21
compact4_cell spc139 plc139 393215 1048576 22
compact4_cell spc140 plc140 917503 1048576 22
compact4_cell spc141 plc141 262143 2097152 21
compact4_cell spc142 plc142 1310719 2097152 21
compact4_cell spc143 plc143 786431 2097152 21
compact4_cell spc144 plc144 1835007 134217728 15
compact4_cell spc145 plc145 68943871 268435456 14
compact4_cell spc146 plc146 203161599 268435456 14
compact4_cell spc147 plc147 35389439 67108864 16
compact4_cell spc148 plc148 18612223 33554432 17
compact4_cell spc149 plc149 10223615 16777216 18
compact4_cell spc150 plc150 6029311 8388608 19
compact4_cell spc151 plc151 3932159 4194304 20
compact4_cell spc152 plc152 524287 4194304 20
compact4_cell spc153 plc153 2621439 8388608 19
compact4_cell spc154 plc154 6815743 33554432 17
compact4_cell spc155 plc155 23592959 134217728 15
compact4_cell spc156 plc156 90701823 268435456 14
compact4_cell spc157 plc157 224919551 268435456 14
compact4_cell spc158 plc158 57147391 67108864 16
compact4_cell spc159 plc159 15204351 16777216 18
compact4_cell spc160 plc160 1572863 4194304 20
compact4_cell spc161 plc161 3670015 4194304 20
compact4_cell spc162 plc162 1048575 8388608 19
compact4_cell spc163 plc163 5242879 8388608 19
compact4_cell spc164 plc164 3145727 8388608 19
compact4_cell spc165 plc165 7340031 16777216 18
compact4_cell spc166 plc166 15728639 268435456 14
compact4_cell spc167 plc167 149946367 268435456 14
compact4_cell spc168 plc168 82837503 134217728 15
compact4_cell spc169 plc169 49283071 67108864 16
compact4_cell spc170 plc170 32505855 33554432 17
compact4_cell spc171 plc171 2097151 16777216 18
compact4_cell spc172 plc172 10485759 268435456 14
compact4_cell spc173 plc173 144703487 268435456 14
compact4_cell spc174 plc174 77594623 134217728 15
compact4_cell spc175 plc175 44040191 67108864 16
compact4_cell spc176 plc176 27262975 33554432 17
compact4_cell spc177 plc177 6291455 16777216 18
compact4_cell spc178 plc178 14680063 16777216 18
compact4_cell spc179 plc179 4194303 33554432 17
compact4_cell spc180 plc180 20971519 33554432 17
compact4_cell spc181 plc181 12582911 33554432 17
compact4_cell spc182 plc182 29360127 134217728 15
compact4_cell spc183 plc183 96468991 268435456 14
compact4_cell spc184 plc184 230686719 268435456 14
compact4_cell spc185 plc185 62914559 67108864 16
compact4_cell spc186 plc186 8388607 67108864 16
compact4_cell spc187 plc187 41943039 134217728 15
compact4_cell spc188 plc188 109051903 268435456 14
compact4_cell spc189 plc189 243269631 268435456 14
compact4_cell spc190 plc190 25165823 67108864 16
compact4_cell spc191 plc191 58720255 67108864 16
compact4_cell spc192 plc192 16777215 134217728 15
compact4_cell spc193 plc193 83886079 134217728 15
compact4_cell spc194 plc194 50331647 134217728 15
compact4_cell spc195 plc195 117440511 268435456 14
compact4_cell spc196 plc196 251658239 268435456 14
compact4_cell spc197 plc197 33554431 268435456 14
compact4_cell spc198 plc198 167772159 268435456 14
compact4_cell spc199 plc199 100663295 268435456 14
compact4_cell spc200 plc200 234881023 268435456 14
compact4_cell spc201 plc201 67108863 536870912 13
compact4_cell spc202 plc202 335544319 536870912 13
compact4_cell spc203 plc203 201326591 268435456 14
compact4_cell spc204 plc204 134217727 536870912 13
compact4_cell spc205 plc205 402653183 536870912 13
compact4_cell spc206 plc206 268435455 1073741824 12
compact4_cell spc207 plc207 805306367 1073741824 12
compact4_cell spc208 plc208 536870911 2147483648 11
compact4_cell spc209 plc209 1610612735 2147483648 11
compact4_cell spc210 plc210 1073741823 2147483648 11
compact4_cell spc211 plc211 2147483647 4294967296 10
compact4_cell spc212 plc212 4294967295 4294967296 10

private theorem compactRow4 : (p8% PrefixCap) 42 4 108 :=
  (p8% allOddCover) (e:=41) (k:=108) (by decide) (by decide) ((p8% splitPacket) spc77 ((p8% splitPacket) spc78 ((p8% splitPacket) spc79 ((p8% splitPacket) spc80 ((p8% splitPacket) spc81 ((p8% splitPacket) spc82 ((p8% splitPacket) spc83 ((p8% splitPacket) spc84 ((p8% splitPacket) spc85 ((p8% splitPacket) spc86 ((p8% splitPacket) spc87 ((p8% splitPacket) spc88 ((p8% splitPacket) spc89 ((p8% splitPacket) ((p8% splitPacket) spc90 ((p8% splitPacket) spc91 ((p8% splitPacket) ((p8% splitPacket) spc92 ((p8% splitPacket) spc93 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc94 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc95 spc96) spc97) spc98) spc99) spc100)) spc101) spc102))) spc103))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc104 ((p8% splitPacket) spc105 ((p8% splitPacket) spc106 ((p8% splitPacket) spc107 ((p8% splitPacket) ((p8% splitPacket) spc108 ((p8% splitPacket) spc109 ((p8% splitPacket) ((p8% splitPacket) spc110 ((p8% splitPacket) ((p8% splitPacket) spc111 spc112) spc113)) spc114))) spc115))))) spc116) ((p8% splitPacket) ((p8% splitPacket) spc117 ((p8% splitPacket) spc118 ((p8% splitPacket) spc119 ((p8% splitPacket) spc120 ((p8% splitPacket) spc121 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc122 ((p8% splitPacket) spc123 ((p8% splitPacket) spc124 ((p8% splitPacket) spc125 spc126)))) spc127) spc128)))))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc129 ((p8% splitPacket) ((p8% splitPacket) spc130 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc131 ((p8% splitPacket) ((p8% splitPacket) spc132 spc133) spc134)) spc135) spc136) spc137)) spc138)) ((p8% splitPacket) spc139 spc140)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc141 spc142) ((p8% splitPacket) spc143 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc144 ((p8% splitPacket) spc145 spc146)) spc147) spc148) spc149) spc150) spc151))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc152 ((p8% splitPacket) spc153 ((p8% splitPacket) ((p8% splitPacket) spc154 ((p8% splitPacket) ((p8% splitPacket) spc155 ((p8% splitPacket) spc156 spc157)) spc158)) spc159))) ((p8% splitPacket) spc160 spc161)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc162 spc163) ((p8% splitPacket) spc164 ((p8% splitPacket) spc165 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc166 spc167) spc168) spc169) spc170)))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc171 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc172 spc173) spc174) spc175) spc176)) ((p8% splitPacket) spc177 spc178)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc179 spc180) ((p8% splitPacket) spc181 ((p8% splitPacket) ((p8% splitPacket) spc182 ((p8% splitPacket) spc183 spc184)) spc185))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc186 ((p8% splitPacket) spc187 ((p8% splitPacket) spc188 spc189))) ((p8% splitPacket) spc190 spc191)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc192 spc193) ((p8% splitPacket) spc194 ((p8% splitPacket) spc195 spc196))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc197 spc198) ((p8% splitPacket) spc199 spc200)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc201 spc202) spc203) ((p8% splitPacket) ((p8% splitPacket) spc204 spc205) ((p8% splitPacket) ((p8% splitPacket) spc206 spc207) ((p8% splitPacket) ((p8% splitPacket) spc208 spc209) ((p8% splitPacket) spc210 ((p8% splitPacket) spc211 spc212)))))))))))))))))))))))))))))))
private def memoStage4 := (p8% addCap) memoStage3 42 4 108
private theorem memoStage4_sound : (p8% MemoSound) memoStage4 :=
  (p8% addCap_sound) (fun h x p l => memoStage3_sound h x p l) (fun q l n => compactRow4 q l n)

local elab "packed5% " v:num s:num e:num : term => do
  let hint := (p8% planHint) memoStage4 (5+e.getNat+2) 5 v.getNat s.getNat e.getNat 28
  pure <| (p8% quoteHint) hint
local macro "compact5_cell " name:ident code:ident v:num s:num e:num : command =>
  `(section
    private noncomputable def $code : (p8% PrefixHint) := packed5% $v $s $e
    private theorem $name : (p8% PacketBound) 5 $v $s $e 28 :=
      (p8% checkedCover) (hint:=$code) memoStage4_sound (by decide +kernel)
    end)
compact5_cell spc213 plc213 1 4 36
compact5_cell spc214 plc214 3 8 35
compact5_cell spc215 plc215 7 16 34
compact5_cell spc216 plc216 15 32 33
compact5_cell spc217 plc217 31 64 32
compact5_cell spc218 plc218 63 128 31
compact5_cell spc219 plc219 127 256 30
compact5_cell spc220 plc220 255 512 29
compact5_cell spc221 plc221 511 1024 28
compact5_cell spc222 plc222 1023 2048 27
compact5_cell spc223 plc223 2047 4096 26
compact5_cell spc224 plc224 4095 8192 25
compact5_cell spc225 plc225 8191 16384 24
compact5_cell spc226 plc226 16383 32768 23
compact5_cell spc227 plc227 32767 65536 22
compact5_cell spc228 plc228 65535 131072 21
compact5_cell spc229 plc229 131071 262144 20
compact5_cell spc230 plc230 262143 524288 19
compact5_cell spc231 plc231 524287 1048576 18
compact5_cell spc232 plc232 1048575 2097152 17
compact5_cell spc233 plc233 2097151 4194304 16
compact5_cell spc234 plc234 4194303 8388608 15
compact5_cell spc235 plc235 8388607 16777216 14
compact5_cell spc236 plc236 16777215 33554432 13
compact5_cell spc237 plc237 33554431 67108864 12
compact5_cell spc238 plc238 67108863 134217728 11
compact5_cell spc239 plc239 134217727 134217728 11

private theorem compactRow5 : (p8% PrefixCap) 38 5 122 :=
  (p8% allOddCover) (e:=37) (k:=122) (by decide) (by decide) ((p8% splitPacket) spc213 ((p8% splitPacket) spc214 ((p8% splitPacket) spc215 ((p8% splitPacket) spc216 ((p8% splitPacket) spc217 ((p8% splitPacket) spc218 ((p8% splitPacket) spc219 ((p8% splitPacket) spc220 ((p8% splitPacket) spc221 ((p8% splitPacket) spc222 ((p8% splitPacket) spc223 ((p8% splitPacket) spc224 ((p8% splitPacket) spc225 ((p8% splitPacket) spc226 ((p8% splitPacket) spc227 ((p8% splitPacket) spc228 ((p8% splitPacket) spc229 ((p8% splitPacket) spc230 ((p8% splitPacket) spc231 ((p8% splitPacket) spc232 ((p8% splitPacket) spc233 ((p8% splitPacket) spc234 ((p8% splitPacket) spc235 ((p8% splitPacket) spc236 ((p8% splitPacket) spc237 ((p8% splitPacket) spc238 spc239))))))))))))))))))))))))))
private def memoStage5 := (p8% addCap) memoStage4 38 5 122
private theorem memoStage5_sound : (p8% MemoSound) memoStage5 :=
  (p8% addCap_sound) (fun h x p l => memoStage4_sound h x p l) (fun q l n => compactRow5 q l n)

local elab "packed6% " v:num s:num e:num : term => do
  let hint := (p8% planHint) memoStage5 (6+e.getNat+2) 6 v.getNat s.getNat e.getNat 15
  pure <| (p8% quoteHint) hint
local macro "compact6_cell " name:ident code:ident v:num s:num e:num : command =>
  `(section
    private noncomputable def $code : (p8% PrefixHint) := packed6% $v $s $e
    private theorem $name : (p8% PacketBound) 6 $v $s $e 15 :=
      (p8% checkedCover) (hint:=$code) memoStage5_sound (by decide +kernel)
    end)
compact6_cell spc240 plc240 1 4 34
compact6_cell spc241 plc241 3 8 33
compact6_cell spc242 plc242 7 16 32
compact6_cell spc243 plc243 15 32 31
compact6_cell spc244 plc244 31 64 30
compact6_cell spc245 plc245 63 128 29
compact6_cell spc246 plc246 127 256 28
compact6_cell spc247 plc247 255 1024 26
compact6_cell spc248 plc248 767 1024 26
compact6_cell spc249 plc249 511 2048 25
compact6_cell spc250 plc250 1535 2048 25
compact6_cell spc251 plc251 1023 4096 24
compact6_cell spc252 plc252 3071 4096 24
compact6_cell spc253 plc253 2047 8192 23
compact6_cell spc254 plc254 6143 8192 23
compact6_cell spc255 plc255 4095 16384 22
compact6_cell spc256 plc256 12287 16384 22
compact6_cell spc257 plc257 8191 32768 21
compact6_cell spc258 plc258 24575 32768 21
compact6_cell spc259 plc259 16383 65536 20
compact6_cell spc260 plc260 49151 65536 20
compact6_cell spc261 plc261 32767 131072 19
compact6_cell spc262 plc262 98303 131072 19
compact6_cell spc263 plc263 65535 262144 18
compact6_cell spc264 plc264 196607 262144 18
compact6_cell spc265 plc265 131071 524288 17
compact6_cell spc266 plc266 393215 524288 17
compact6_cell spc267 plc267 262143 1048576 16
compact6_cell spc268 plc268 786431 1048576 16
compact6_cell spc269 plc269 524287 1048576 16
compact6_cell spc270 plc270 1048575 2097152 15
compact6_cell spc271 plc271 2097151 4194304 14
compact6_cell spc272 plc272 4194303 8388608 13
compact6_cell spc273 plc273 8388607 16777216 12
compact6_cell spc274 plc274 16777215 33554432 11
compact6_cell spc275 plc275 33554431 33554432 11

private theorem compactRow6 : (p8% PrefixCap) 36 6 135 :=
  (p8% allOddCover) (e:=35) (k:=135) (by decide) (by decide) ((p8% splitPacket) spc240 ((p8% splitPacket) spc241 ((p8% splitPacket) spc242 ((p8% splitPacket) spc243 ((p8% splitPacket) spc244 ((p8% splitPacket) spc245 ((p8% splitPacket) spc246 ((p8% splitPacket) ((p8% splitPacket) spc247 spc248) ((p8% splitPacket) ((p8% splitPacket) spc249 spc250) ((p8% splitPacket) ((p8% splitPacket) spc251 spc252) ((p8% splitPacket) ((p8% splitPacket) spc253 spc254) ((p8% splitPacket) ((p8% splitPacket) spc255 spc256) ((p8% splitPacket) ((p8% splitPacket) spc257 spc258) ((p8% splitPacket) ((p8% splitPacket) spc259 spc260) ((p8% splitPacket) ((p8% splitPacket) spc261 spc262) ((p8% splitPacket) ((p8% splitPacket) spc263 spc264) ((p8% splitPacket) ((p8% splitPacket) spc265 spc266) ((p8% splitPacket) ((p8% splitPacket) spc267 spc268) ((p8% splitPacket) spc269 ((p8% splitPacket) spc270 ((p8% splitPacket) spc271 ((p8% splitPacket) spc272 ((p8% splitPacket) spc273 ((p8% splitPacket) spc274 spc275))))))))))))))))))))))))
private def memoStage6 := (p8% addCap) memoStage5 36 6 135
private theorem memoStage6_sound : (p8% MemoSound) memoStage6 :=
  (p8% addCap_sound) (fun h x p l => memoStage5_sound h x p l) (fun q l n => compactRow6 q l n)

local elab "packed7% " v:num s:num e:num : term => do
  let hint := (p8% planHint) memoStage6 (7+e.getNat+2) 7 v.getNat s.getNat e.getNat 0
  pure <| (p8% quoteHint) hint
local macro "compact7_cell " name:ident code:ident v:num s:num e:num : command =>
  `(section
    private noncomputable def $code : (p8% PrefixHint) := packed7% $v $s $e
    private theorem $name : (p8% PacketBound) 7 $v $s $e 0 :=
      (p8% checkedCover) (hint:=$code) memoStage6_sound (by decide +kernel)
    end)
compact7_cell spc276 plc276 1 4 33
compact7_cell spc277 plc277 3 8 32
compact7_cell spc278 plc278 7 16 31
compact7_cell spc279 plc279 15 64 29
compact7_cell spc280 plc280 47 128 28
compact7_cell spc281 plc281 111 256 27
compact7_cell spc282 plc282 239 2048 24
compact7_cell spc283 plc283 1263 8192 22
compact7_cell spc284 plc284 5359 16384 21
compact7_cell spc285 plc285 13551 32768 20
compact7_cell spc286 plc286 29935 131072 18
compact7_cell spc287 plc287 95471 262144 17
compact7_cell spc288 plc288 226543 1048576 15
compact7_cell spc289 plc289 750831 4194304 13
compact7_cell spc290 plc290 2847983 4194304 13
compact7_cell spc291 plc291 1799407 2097152 14
compact7_cell spc292 plc292 488687 524288 16
compact7_cell spc293 plc293 62703 65536 19
compact7_cell spc294 plc294 3311 4096 23
compact7_cell spc295 plc295 751 1024 25
compact7_cell spc296 plc296 495 512 26
compact7_cell spc297 plc297 31 256 27
compact7_cell spc298 plc298 159 4096 23
compact7_cell spc299 plc299 2207 8192 22
compact7_cell spc300 plc300 6303 16384 21
compact7_cell spc301 plc301 14495 32768 20
compact7_cell spc302 plc302 30879 65536 19
compact7_cell spc303 plc303 63647 524288 16
compact7_cell spc304 plc304 325791 1048576 15
compact7_cell spc305 plc305 850079 2097152 14
compact7_cell spc306 plc306 1898655 4194304 13
compact7_cell spc307 plc307 3995807 4194304 13
compact7_cell spc308 plc308 194719 262144 17
compact7_cell spc309 plc309 129183 131072 18
compact7_cell spc310 plc310 1183 2048 24
compact7_cell spc311 plc311 671 1024 25
compact7_cell spc312 plc312 415 512 26
compact7_cell spc313 plc313 95 128 28
compact7_cell spc314 plc314 63 512 26
compact7_cell spc315 plc315 319 8192 22
compact7_cell spc316 plc316 4415 16384 21
compact7_cell spc317 plc317 12607 32768 20
compact7_cell spc318 plc318 28991 65536 19
compact7_cell spc319 plc319 61759 131072 18
compact7_cell spc320 plc320 127295 1048576 15
compact7_cell spc321 plc321 651583 2097152 14
compact7_cell spc322 plc322 1700159 2097152 14
compact7_cell spc323 plc323 389439 524288 16
compact7_cell spc324 plc324 258367 262144 17
compact7_cell spc325 plc325 2367 4096 23
compact7_cell spc326 plc326 1343 2048 24
compact7_cell spc327 plc327 831 1024 25
compact7_cell spc328 plc328 191 512 26
compact7_cell spc329 plc329 447 2048 24
compact7_cell spc330 plc330 1471 16384 21
compact7_cell spc331 plc331 9663 65536 19
compact7_cell spc332 plc332 42431 1048576 15
compact7_cell spc333 plc333 566719 4194304 13
compact7_cell spc334 plc334 2663871 4194304 13
compact7_cell spc335 plc335 1615295 2097152 14
compact7_cell spc336 plc336 304575 524288 16
compact7_cell spc337 plc337 173503 262144 17
compact7_cell spc338 plc338 107967 131072 18
compact7_cell spc339 plc339 26047 32768 20
compact7_cell spc340 plc340 5567 8192 22
compact7_cell spc341 plc341 3519 4096 23
compact7_cell spc342 plc342 959 1024 25
compact7_cell spc343 plc343 127 1024 25
compact7_cell spc344 plc344 639 2048 24
compact7_cell spc345 plc345 1663 4096 23
compact7_cell spc346 plc346 3711 16384 21
compact7_cell spc347 plc347 11903 32768 20
compact7_cell spc348 plc348 28287 2097152 14
compact7_cell spc349 plc349 1076863 4194304 13
compact7_cell spc350 plc350 3174015 4194304 13
compact7_cell spc351 plc351 552575 1048576 15
compact7_cell spc352 plc352 290431 524288 16
compact7_cell spc353 plc353 159359 262144 17
compact7_cell spc354 plc354 93823 131072 18
compact7_cell spc355 plc355 61055 65536 19
compact7_cell spc356 plc356 7807 8192 22
compact7_cell spc357 plc357 383 2048 24
compact7_cell spc358 plc358 1407 131072 18
compact7_cell spc359 plc359 66943 131072 18
compact7_cell spc360 plc360 34175 65536 19
compact7_cell spc361 plc361 17791 32768 20
compact7_cell spc362 plc362 9599 16384 21
compact7_cell spc363 plc363 5503 8192 22
compact7_cell spc364 plc364 3455 4096 23
compact7_cell spc365 plc365 895 4096 23
compact7_cell spc366 plc366 2943 32768 20
compact7_cell spc367 plc367 19327 131072 18
compact7_cell spc368 plc368 84863 2097152 14
compact7_cell spc369 plc369 1133439 2097152 14
compact7_cell spc370 plc370 609151 1048576 15
compact7_cell spc371 plc371 347007 524288 16
compact7_cell spc372 plc372 215935 262144 17
compact7_cell spc373 plc373 52095 65536 19
compact7_cell spc374 plc374 11135 16384 21
compact7_cell spc375 plc375 7039 8192 22
compact7_cell spc376 plc376 1919 2048 24
compact7_cell spc377 plc377 255 4096 23
compact7_cell spc378 plc378 2303 8192 22
compact7_cell spc379 plc379 6399 32768 20
compact7_cell spc380 plc380 22783 131072 18
compact7_cell spc381 plc381 88319 262144 17
compact7_cell spc382 plc382 219391 262144 17
compact7_cell spc383 plc383 55551 65536 19
compact7_cell spc384 plc384 14591 16384 21
compact7_cell spc385 plc385 1279 4096 23
compact7_cell spc386 plc386 3327 8192 22
compact7_cell spc387 plc387 7423 32768 20
compact7_cell spc388 plc388 23807 65536 19
compact7_cell spc389 plc389 56575 2097152 14
compact7_cell spc390 plc390 1105151 2097152 14
compact7_cell spc391 plc391 580863 1048576 15
compact7_cell spc392 plc392 318719 524288 16
compact7_cell spc393 plc393 187647 262144 17
compact7_cell spc394 plc394 122111 131072 18
compact7_cell spc395 plc395 15615 16384 21
compact7_cell spc396 plc396 767 2048 24
compact7_cell spc397 plc397 1791 4096 23
compact7_cell spc398 plc398 3839 8192 22
compact7_cell spc399 plc399 7935 65536 19
compact7_cell spc400 plc400 40703 131072 18
compact7_cell spc401 plc401 106239 524288 16
compact7_cell spc402 plc402 368383 2097152 14
compact7_cell spc403 plc403 1416959 4194304 13
compact7_cell spc404 plc404 3514111 4194304 13
compact7_cell spc405 plc405 892671 1048576 15
compact7_cell spc406 plc406 237311 262144 17
compact7_cell spc407 plc407 24319 32768 20
compact7_cell spc408 plc408 16127 16384 21
compact7_cell spc409 plc409 511 4096 23
compact7_cell spc410 plc410 2559 16384 21
compact7_cell spc411 plc411 10751 32768 20
compact7_cell spc412 plc412 27135 262144 17
compact7_cell spc413 plc413 158207 524288 16
compact7_cell spc414 plc414 420351 1048576 15
compact7_cell spc415 plc415 944639 4194304 13
compact7_cell spc416 plc416 3041791 4194304 13
compact7_cell spc417 plc417 1993215 2097152 14
compact7_cell spc418 plc418 92671 131072 18
compact7_cell spc419 plc419 59903 65536 19
compact7_cell spc420 plc420 6655 8192 22
compact7_cell spc421 plc421 1535 16384 21
compact7_cell spc422 plc422 9727 32768 20
compact7_cell spc423 plc423 26111 65536 19
compact7_cell spc424 plc424 58879 262144 17
compact7_cell spc425 plc425 189951 262144 17
compact7_cell spc426 plc426 124415 131072 18
compact7_cell spc427 plc427 5631 8192 22
compact7_cell spc428 plc428 3583 8192 22
compact7_cell spc429 plc429 7679 16384 21
compact7_cell spc430 plc430 15871 131072 18
compact7_cell spc431 plc431 81407 262144 17
compact7_cell spc432 plc432 212479 1048576 15
compact7_cell spc433 plc433 736767 2097152 14
compact7_cell spc434 plc434 1785343 2097152 14
compact7_cell spc435 plc435 474623 524288 16
compact7_cell spc436 plc436 48639 65536 19
compact7_cell spc437 plc437 32255 32768 20
compact7_cell spc438 plc438 1023 32768 20
compact7_cell spc439 plc439 17407 131072 18
compact7_cell spc440 plc440 82943 262144 17
compact7_cell spc441 plc441 214015 262144 17
compact7_cell spc442 plc442 50175 65536 19
compact7_cell spc443 plc443 9215 16384 21
compact7_cell spc444 plc444 5119 32768 20
compact7_cell spc445 plc445 21503 65536 19
compact7_cell spc446 plc446 54271 524288 16
compact7_cell spc447 plc447 316415 1048576 15
compact7_cell spc448 plc448 840703 2097152 14
compact7_cell spc449 plc449 1889279 2097152 14
compact7_cell spc450 plc450 185343 262144 17
compact7_cell spc451 plc451 119807 131072 18
compact7_cell spc452 plc452 13311 16384 21
compact7_cell spc453 plc453 3071 8192 22
compact7_cell spc454 plc454 7167 65536 19
compact7_cell spc455 plc455 39935 131072 18
compact7_cell spc456 plc456 105471 1048576 15
compact7_cell spc457 plc457 629759 4194304 13
compact7_cell spc458 plc458 2726911 4194304 13
compact7_cell spc459 plc459 1678335 2097152 14
compact7_cell spc460 plc460 367615 524288 16
compact7_cell spc461 plc461 236543 262144 17
compact7_cell spc462 plc462 23551 32768 20
compact7_cell spc463 plc463 15359 16384 21
compact7_cell spc464 plc464 2047 16384 21
compact7_cell spc465 plc465 10239 32768 20
compact7_cell spc466 plc466 26623 262144 17
compact7_cell spc467 plc467 157695 524288 16
compact7_cell spc468 plc468 419839 4194304 13
compact7_cell spc469 plc469 2516991 4194304 13
compact7_cell spc470 plc470 1468415 2097152 14
compact7_cell spc471 plc471 944127 1048576 15
compact7_cell spc472 plc472 92159 131072 18
compact7_cell spc473 plc473 59391 65536 19
compact7_cell spc474 plc474 6143 32768 20
compact7_cell spc475 plc475 22527 65536 19
compact7_cell spc476 plc476 55295 262144 17
compact7_cell spc477 plc477 186367 262144 17
compact7_cell spc478 plc478 120831 131072 18
compact7_cell spc479 plc479 14335 131072 18
compact7_cell spc480 plc480 79871 262144 17
compact7_cell spc481 plc481 210943 2097152 14
compact7_cell spc482 plc482 1259519 2097152 14
compact7_cell spc483 plc483 735231 1048576 15
compact7_cell spc484 plc484 473087 524288 16
compact7_cell spc485 plc485 47103 65536 19
compact7_cell spc486 plc486 30719 32768 20
compact7_cell spc487 plc487 4095 65536 19
compact7_cell spc488 plc488 36863 262144 17
compact7_cell spc489 plc489 167935 262144 17
compact7_cell spc490 plc490 102399 131072 18
compact7_cell spc491 plc491 20479 65536 19
compact7_cell spc492 plc492 53247 524288 16
compact7_cell spc493 plc493 315391 1048576 15
compact7_cell spc494 plc494 839679 2097152 14
compact7_cell spc495 plc495 1888255 2097152 14
compact7_cell spc496 plc496 184319 262144 17
compact7_cell spc497 plc497 118783 131072 18
compact7_cell spc498 plc498 12287 32768 20
compact7_cell spc499 plc499 28671 65536 19
compact7_cell spc500 plc500 61439 262144 17
compact7_cell spc501 plc501 192511 524288 16
compact7_cell spc502 plc502 454655 1048576 15
compact7_cell spc503 plc503 978943 4194304 13
compact7_cell spc504 plc504 3076095 4194304 13
compact7_cell spc505 plc505 2027519 2097152 14
compact7_cell spc506 plc506 126975 131072 18
compact7_cell spc507 plc507 8191 65536 19
compact7_cell spc508 plc508 40959 524288 16
compact7_cell spc509 plc509 303103 2097152 14
compact7_cell spc510 plc510 1351679 4194304 13
compact7_cell spc511 plc511 3448831 4194304 13
compact7_cell spc512 plc512 827391 1048576 15
compact7_cell spc513 plc513 172031 262144 17
compact7_cell spc514 plc514 106495 131072 18
compact7_cell spc515 plc515 24575 262144 17
compact7_cell spc516 plc516 155647 262144 17
compact7_cell spc517 plc517 90111 131072 18
compact7_cell spc518 plc518 57343 131072 18
compact7_cell spc519 plc519 122879 524288 16
compact7_cell spc520 plc520 385023 1048576 15
compact7_cell spc521 plc521 909311 2097152 14
compact7_cell spc522 plc522 1957887 2097152 14
compact7_cell spc523 plc523 253951 262144 17
compact7_cell spc524 plc524 16383 262144 17
compact7_cell spc525 plc525 147455 262144 17
compact7_cell spc526 plc526 81919 1048576 15
compact7_cell spc527 plc527 606207 2097152 14
compact7_cell spc528 plc528 1654783 2097152 14
compact7_cell spc529 plc529 344063 524288 16
compact7_cell spc530 plc530 212991 262144 17
compact7_cell spc531 plc531 49151 131072 18
compact7_cell spc532 plc532 114687 524288 16
compact7_cell spc533 plc533 376831 1048576 15
compact7_cell spc534 plc534 901119 4194304 13
compact7_cell spc535 plc535 2998271 4194304 13
compact7_cell spc536 plc536 1949695 2097152 14
compact7_cell spc537 plc537 245759 262144 17
compact7_cell spc538 plc538 32767 262144 17
compact7_cell spc539 plc539 163839 524288 16
compact7_cell spc540 plc540 425983 1048576 15
compact7_cell spc541 plc541 950271 2097152 14
compact7_cell spc542 plc542 1998847 4194304 13
compact7_cell spc543 plc543 4095999 4194304 13
compact7_cell spc544 plc544 98303 524288 16
compact7_cell spc545 plc545 360447 524288 16
compact7_cell spc546 plc546 229375 1048576 15
compact7_cell spc547 plc547 753663 2097152 14
compact7_cell spc548 plc548 1802239 2097152 14
compact7_cell spc549 plc549 491519 524288 16
compact7_cell spc550 plc550 65535 1048576 15
compact7_cell spc551 plc551 589823 1048576 15
compact7_cell spc552 plc552 327679 1048576 15
compact7_cell spc553 plc553 851967 2097152 14
compact7_cell spc554 plc554 1900543 2097152 14
compact7_cell spc555 plc555 196607 524288 16
compact7_cell spc556 plc556 458751 1048576 15
compact7_cell spc557 plc557 983039 2097152 14
compact7_cell spc558 plc558 2031615 4194304 13
compact7_cell spc559 plc559 4128767 4194304 13
compact7_cell spc560 plc560 131071 1048576 15
compact7_cell spc561 plc561 655359 4194304 13
compact7_cell spc562 plc562 2752511 4194304 13
compact7_cell spc563 plc563 1703935 2097152 14
compact7_cell spc564 plc564 393215 2097152 14
compact7_cell spc565 plc565 1441791 2097152 14
compact7_cell spc566 plc566 917503 2097152 14
compact7_cell spc567 plc567 1966079 2097152 14
compact7_cell spc568 plc568 262143 4194304 13
compact7_cell spc569 plc569 2359295 4194304 13
compact7_cell spc570 plc570 1310719 2097152 14
compact7_cell spc571 plc571 786431 2097152 14
compact7_cell spc572 plc572 1835007 4194304 13
compact7_cell spc573 plc573 3932159 4194304 13
compact7_cell spc574 plc574 524287 4194304 13
compact7_cell spc575 plc575 2621439 4194304 13
compact7_cell spc576 plc576 1572863 4194304 13
compact7_cell spc577 plc577 3670015 4194304 13
compact7_cell spc578 plc578 1048575 8388608 12
compact7_cell spc579 plc579 5242879 8388608 12
compact7_cell spc580 plc580 3145727 4194304 13
compact7_cell spc581 plc581 2097151 8388608 12
compact7_cell spc582 plc582 6291455 16777216 11
compact7_cell spc583 plc583 14680063 16777216 11
compact7_cell spc584 plc584 4194303 16777216 11
compact7_cell spc585 plc585 12582911 16777216 11
compact7_cell spc586 plc586 8388607 16777216 11
compact7_cell spc587 plc587 16777215 33554432 10
compact7_cell spc588 plc588 33554431 33554432 10

private theorem compactRow7 : (p8% PrefixCap) 35 7 150 :=
  (p8% allOddCover) (e:=34) (k:=150) (by decide) (by decide) ((p8% splitPacket) spc276 ((p8% splitPacket) spc277 ((p8% splitPacket) spc278 ((p8% splitPacket) ((p8% splitPacket) spc279 ((p8% splitPacket) spc280 ((p8% splitPacket) spc281 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc282 ((p8% splitPacket) ((p8% splitPacket) spc283 ((p8% splitPacket) spc284 ((p8% splitPacket) spc285 ((p8% splitPacket) ((p8% splitPacket) spc286 ((p8% splitPacket) spc287 ((p8% splitPacket) ((p8% splitPacket) spc288 ((p8% splitPacket) ((p8% splitPacket) spc289 spc290) spc291)) spc292))) spc293)))) spc294)) spc295) spc296)))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc297 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc298 ((p8% splitPacket) spc299 ((p8% splitPacket) spc300 ((p8% splitPacket) spc301 ((p8% splitPacket) spc302 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc303 ((p8% splitPacket) spc304 ((p8% splitPacket) spc305 ((p8% splitPacket) spc306 spc307)))) spc308) spc309)))))) spc310) spc311) spc312)) spc313) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc314 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc315 ((p8% splitPacket) spc316 ((p8% splitPacket) spc317 ((p8% splitPacket) spc318 ((p8% splitPacket) spc319 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc320 ((p8% splitPacket) spc321 spc322)) spc323) spc324)))))) spc325) spc326) spc327)) ((p8% splitPacket) spc328 ((p8% splitPacket) ((p8% splitPacket) spc329 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc330 ((p8% splitPacket) ((p8% splitPacket) spc331 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc332 ((p8% splitPacket) ((p8% splitPacket) spc333 spc334) spc335)) spc336) spc337) spc338)) spc339)) spc340) spc341)) spc342))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc343 ((p8% splitPacket) spc344 ((p8% splitPacket) spc345 ((p8% splitPacket) ((p8% splitPacket) spc346 ((p8% splitPacket) spc347 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc348 ((p8% splitPacket) spc349 spc350)) spc351) spc352) spc353) spc354) spc355))) spc356)))) ((p8% splitPacket) ((p8% splitPacket) spc357 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc358 spc359) spc360) spc361) spc362) spc363) spc364)) ((p8% splitPacket) ((p8% splitPacket) spc365 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc366 ((p8% splitPacket) ((p8% splitPacket) spc367 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc368 spc369) spc370) spc371) spc372)) spc373)) spc374) spc375)) spc376))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc377 ((p8% splitPacket) spc378 ((p8% splitPacket) ((p8% splitPacket) spc379 ((p8% splitPacket) ((p8% splitPacket) spc380 ((p8% splitPacket) spc381 spc382)) spc383)) spc384))) ((p8% splitPacket) spc385 ((p8% splitPacket) spc386 ((p8% splitPacket) ((p8% splitPacket) spc387 ((p8% splitPacket) spc388 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc389 spc390) spc391) spc392) spc393) spc394))) spc395)))) ((p8% splitPacket) spc396 ((p8% splitPacket) spc397 ((p8% splitPacket) spc398 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc399 ((p8% splitPacket) spc400 ((p8% splitPacket) ((p8% splitPacket) spc401 ((p8% splitPacket) ((p8% splitPacket) spc402 ((p8% splitPacket) spc403 spc404)) spc405)) spc406))) spc407) spc408))))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc409 ((p8% splitPacket) ((p8% splitPacket) spc410 ((p8% splitPacket) spc411 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc412 ((p8% splitPacket) spc413 ((p8% splitPacket) spc414 ((p8% splitPacket) ((p8% splitPacket) spc415 spc416) spc417)))) spc418) spc419))) spc420)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc421 ((p8% splitPacket) spc422 ((p8% splitPacket) spc423 ((p8% splitPacket) ((p8% splitPacket) spc424 spc425) spc426)))) spc427) ((p8% splitPacket) spc428 ((p8% splitPacket) spc429 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc430 ((p8% splitPacket) spc431 ((p8% splitPacket) ((p8% splitPacket) spc432 ((p8% splitPacket) spc433 spc434)) spc435))) spc436) spc437))))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc438 ((p8% splitPacket) ((p8% splitPacket) spc439 ((p8% splitPacket) spc440 spc441)) spc442)) spc443) ((p8% splitPacket) ((p8% splitPacket) spc444 ((p8% splitPacket) spc445 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc446 ((p8% splitPacket) spc447 ((p8% splitPacket) spc448 spc449))) spc450) spc451))) spc452)) ((p8% splitPacket) spc453 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc454 ((p8% splitPacket) spc455 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc456 ((p8% splitPacket) ((p8% splitPacket) spc457 spc458) spc459)) spc460) spc461))) spc462) spc463))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc464 ((p8% splitPacket) spc465 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc466 ((p8% splitPacket) spc467 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc468 spc469) spc470) spc471))) spc472) spc473))) ((p8% splitPacket) ((p8% splitPacket) spc474 ((p8% splitPacket) spc475 ((p8% splitPacket) ((p8% splitPacket) spc476 spc477) spc478))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc479 ((p8% splitPacket) spc480 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc481 spc482) spc483) spc484))) spc485) spc486))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc487 ((p8% splitPacket) ((p8% splitPacket) spc488 spc489) spc490)) ((p8% splitPacket) spc491 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc492 ((p8% splitPacket) spc493 ((p8% splitPacket) spc494 spc495))) spc496) spc497))) ((p8% splitPacket) spc498 ((p8% splitPacket) spc499 ((p8% splitPacket) ((p8% splitPacket) spc500 ((p8% splitPacket) spc501 ((p8% splitPacket) spc502 ((p8% splitPacket) ((p8% splitPacket) spc503 spc504) spc505)))) spc506)))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc507 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc508 ((p8% splitPacket) ((p8% splitPacket) spc509 ((p8% splitPacket) spc510 spc511)) spc512)) spc513) spc514)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc515 spc516) spc517) ((p8% splitPacket) spc518 ((p8% splitPacket) ((p8% splitPacket) spc519 ((p8% splitPacket) spc520 ((p8% splitPacket) spc521 spc522))) spc523)))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc524 spc525) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc526 ((p8% splitPacket) spc527 spc528)) spc529) spc530)) ((p8% splitPacket) spc531 ((p8% splitPacket) ((p8% splitPacket) spc532 ((p8% splitPacket) spc533 ((p8% splitPacket) ((p8% splitPacket) spc534 spc535) spc536))) spc537))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc538 ((p8% splitPacket) spc539 ((p8% splitPacket) spc540 ((p8% splitPacket) spc541 ((p8% splitPacket) spc542 spc543))))) ((p8% splitPacket) ((p8% splitPacket) spc544 spc545) ((p8% splitPacket) ((p8% splitPacket) spc546 ((p8% splitPacket) spc547 spc548)) spc549))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc550 spc551) ((p8% splitPacket) spc552 ((p8% splitPacket) spc553 spc554))) ((p8% splitPacket) spc555 ((p8% splitPacket) spc556 ((p8% splitPacket) spc557 ((p8% splitPacket) spc558 spc559))))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc560 ((p8% splitPacket) ((p8% splitPacket) spc561 spc562) spc563)) ((p8% splitPacket) ((p8% splitPacket) spc564 spc565) ((p8% splitPacket) spc566 spc567))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc568 spc569) spc570) ((p8% splitPacket) spc571 ((p8% splitPacket) spc572 spc573))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc574 spc575) ((p8% splitPacket) spc576 spc577)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) spc578 spc579) spc580) ((p8% splitPacket) ((p8% splitPacket) spc581 ((p8% splitPacket) spc582 spc583)) ((p8% splitPacket) ((p8% splitPacket) spc584 spc585) ((p8% splitPacket) spc586 ((p8% splitPacket) spc587 spc588))))))))))))))))))))))))
private def memoStage7 := (p8% addCap) memoStage6 35 7 150
private theorem memoStage7_sound : (p8% MemoSound) memoStage7 :=
  (p8% addCap_sound) (fun h x p l => memoStage6_sound h x p l) (fun q l n => compactRow7 q l n)

/-- Seven maximal circuits below 2^35 have at most 150 rises and finish below 2^84. -/
theorem seven_circuit_low_prefix {x y : ℕ} {cs : List Circuit} (p : CircuitPath x cs y)
    (low : x<2^35) (len : cs.length=7) : circuitOdds cs≤150 ∧ y<2^84 :=
  compactRow7 p low len


local elab "eightHint% " v:num s:num e:num : term => do
  let hint := (p8% planHint) memoStage7 (8+e.getNat+2) 8 v.getNat s.getNat e.getNat 0
  pure <| (p8% quoteHint) hint
local macro "eight_cell " name:ident code:ident v:num s:num e:num : command =>
  `(section
    private noncomputable def $code : (p8% PrefixHint) := eightHint% $v $s $e
    private theorem $name : (p8% PacketBound) 8 $v $s $e 0 :=
      (p8% checkedCover) (hint:=$code) memoStage7_sound (by decide +kernel)
    end)
eight_cell cyc8p0 cyc8h0 1 16 30
eight_cell cyc8p1 cyc8h1 9 64 28
eight_cell cyc8p2 cyc8h2 41 256 26
eight_cell cyc8p3 cyc8h3 169 4096 22
eight_cell cyc8p4 cyc8h4 2217 16384 20
eight_cell cyc8p5 cyc8h5 10409 32768 19
eight_cell cyc8p6 cyc8h6 26793 65536 18
eight_cell cyc8p7 cyc8h7 59561 131072 17
eight_cell cyc8p8 cyc8h8 125097 131072 17
eight_cell cyc8p9 cyc8h9 6313 8192 21
eight_cell cyc8p10 cyc8h10 1193 2048 23
eight_cell cyc8p11 cyc8h11 681 16384 20
eight_cell cyc8p12 cyc8h12 8873 32768 19
eight_cell cyc8p13 cyc8h13 25257 65536 18
eight_cell cyc8p14 cyc8h14 58025 131072 17
eight_cell cyc8p15 cyc8h15 123561 131072 17
eight_cell cyc8p16 cyc8h16 4777 8192 21
eight_cell cyc8p17 cyc8h17 2729 65536 18
eight_cell cyc8p18 cyc8h18 35497 131072 17
eight_cell cyc8p19 cyc8h19 101033 131072 17
eight_cell cyc8p20 cyc8h20 19113 32768 19
eight_cell cyc8p21 cyc8h21 10921 131072 17
eight_cell cyc8p22 cyc8h22 76457 131072 17
eight_cell cyc8p23 cyc8h23 43689 524288 15
eight_cell cyc8p24 cyc8h24 305833 524288 15
eight_cell cyc8p25 cyc8h25 174761 2097152 13
eight_cell cyc8p26 cyc8h26 1223337 2097152 13
eight_cell cyc8p27 cyc8h27 699049 4194304 12
eight_cell cyc8p28 cyc8h28 2796201 16777216 10
eight_cell cyc8p29 cyc8h29 11184809 16777216 10
eight_cell cyc8p30 cyc8h30 6990505 8388608 11
eight_cell cyc8p31 cyc8h31 1747625 2097152 13
eight_cell cyc8p32 cyc8h32 436905 1048576 14
eight_cell cyc8p33 cyc8h33 961193 1048576 14
eight_cell cyc8p34 cyc8h34 109225 262144 16
eight_cell cyc8p35 cyc8h35 240297 262144 16
eight_cell cyc8p36 cyc8h36 27305 65536 18
eight_cell cyc8p37 cyc8h37 60073 131072 17
eight_cell cyc8p38 cyc8h38 125609 131072 17
eight_cell cyc8p39 cyc8h39 6825 16384 20
eight_cell cyc8p40 cyc8h40 15017 32768 19
eight_cell cyc8p41 cyc8h41 31401 131072 17
eight_cell cyc8p42 cyc8h42 96937 131072 17
eight_cell cyc8p43 cyc8h43 64169 65536 18
eight_cell cyc8p44 cyc8h44 1705 4096 22
eight_cell cyc8p45 cyc8h45 3753 8192 21
eight_cell cyc8p46 cyc8h46 7849 16384 20
eight_cell cyc8p47 cyc8h47 16041 32768 19
eight_cell cyc8p48 cyc8h48 32425 131072 17
eight_cell cyc8p49 cyc8h49 97961 131072 17
eight_cell cyc8p50 cyc8h50 65193 65536 18
eight_cell cyc8p51 cyc8h51 425 1024 24
eight_cell cyc8p52 cyc8h52 937 2048 23
eight_cell cyc8p53 cyc8h53 1961 65536 18
eight_cell cyc8p54 cyc8h54 34729 65536 18
eight_cell cyc8p55 cyc8h55 18345 32768 19
eight_cell cyc8p56 cyc8h56 10153 16384 20
eight_cell cyc8p57 cyc8h57 6057 8192 21
eight_cell cyc8p58 cyc8h58 4009 4096 22
eight_cell cyc8p59 cyc8h59 105 128 27
eight_cell cyc8p60 cyc8h60 25 32 29
eight_cell cyc8p61 cyc8h61 5 64 28
eight_cell cyc8p62 cyc8h62 37 256 26
eight_cell cyc8p63 cyc8h63 165 1024 24
eight_cell cyc8p64 cyc8h64 677 4096 22
eight_cell cyc8p65 cyc8h65 2725 16384 20
eight_cell cyc8p66 cyc8h66 10917 65536 18
eight_cell cyc8p67 cyc8h67 43685 262144 16
eight_cell cyc8p68 cyc8h68 174757 1048576 14
eight_cell cyc8p69 cyc8h69 699045 4194304 12
eight_cell cyc8p70 cyc8h70 2796197 4194304 12
eight_cell cyc8p71 cyc8h71 1747621 2097152 13
eight_cell cyc8p72 cyc8h72 436901 524288 15
eight_cell cyc8p73 cyc8h73 109221 131072 17
eight_cell cyc8p74 cyc8h74 27301 32768 19
eight_cell cyc8p75 cyc8h75 6821 8192 21
eight_cell cyc8p76 cyc8h76 1701 2048 23
eight_cell cyc8p77 cyc8h77 421 512 25
eight_cell cyc8p78 cyc8h78 101 128 27
eight_cell cyc8p79 cyc8h79 21 128 27
eight_cell cyc8p80 cyc8h80 85 128 27
eight_cell cyc8p81 cyc8h81 53 128 27
eight_cell cyc8p82 cyc8h82 117 256 26
eight_cell cyc8p83 cyc8h83 245 512 25
eight_cell cyc8p84 cyc8h84 501 1024 24
eight_cell cyc8p85 cyc8h85 1013 2048 23
eight_cell cyc8p86 cyc8h86 2037 4096 22
eight_cell cyc8p87 cyc8h87 4085 8192 21
eight_cell cyc8p88 cyc8h88 8181 16384 20
eight_cell cyc8p89 cyc8h89 16373 32768 19
eight_cell cyc8p90 cyc8h90 32757 65536 18
eight_cell cyc8p91 cyc8h91 65525 131072 17
eight_cell cyc8p92 cyc8h92 131061 262144 16
eight_cell cyc8p93 cyc8h93 262133 524288 15
eight_cell cyc8p94 cyc8h94 524277 1048576 14
eight_cell cyc8p95 cyc8h95 1048565 2097152 13
eight_cell cyc8p96 cyc8h96 2097141 2097152 13
eight_cell cyc8p97 cyc8h97 13 32 29
eight_cell cyc8p98 cyc8h98 29 64 28
eight_cell cyc8p99 cyc8h99 61 128 27
eight_cell cyc8p100 cyc8h100 125 256 26
eight_cell cyc8p101 cyc8h101 253 512 25
eight_cell cyc8p102 cyc8h102 509 1024 24
eight_cell cyc8p103 cyc8h103 1021 2048 23
eight_cell cyc8p104 cyc8h104 2045 4096 22
eight_cell cyc8p105 cyc8h105 4093 8192 21
eight_cell cyc8p106 cyc8h106 8189 16384 20
eight_cell cyc8p107 cyc8h107 16381 32768 19
eight_cell cyc8p108 cyc8h108 32765 65536 18
eight_cell cyc8p109 cyc8h109 65533 131072 17
eight_cell cyc8p110 cyc8h110 131069 262144 16
eight_cell cyc8p111 cyc8h111 262141 524288 15
eight_cell cyc8p112 cyc8h112 524285 1048576 14
eight_cell cyc8p113 cyc8h113 1048573 2097152 13
eight_cell cyc8p114 cyc8h114 2097149 4194304 12
eight_cell cyc8p115 cyc8h115 4194301 8388608 11
eight_cell cyc8p116 cyc8h116 8388605 8388608 11
eight_cell cyc8p117 cyc8h117 3 128 27
eight_cell cyc8p118 cyc8h118 67 256 26
eight_cell cyc8p119 cyc8h119 195 512 25
eight_cell cyc8p120 cyc8h120 451 8192 21
eight_cell cyc8p121 cyc8h121 4547 16384 20
eight_cell cyc8p122 cyc8h122 12739 32768 19
eight_cell cyc8p123 cyc8h123 29123 524288 15
eight_cell cyc8p124 cyc8h124 291267 1048576 14
eight_cell cyc8p125 cyc8h125 815555 2097152 13
eight_cell cyc8p126 cyc8h126 1864131 4194304 12
eight_cell cyc8p127 cyc8h127 3961283 4194304 12
eight_cell cyc8p128 cyc8h128 160195 262144 16
eight_cell cyc8p129 cyc8h129 94659 131072 17
eight_cell cyc8p130 cyc8h130 61891 65536 18
eight_cell cyc8p131 cyc8h131 2499 4096 22
eight_cell cyc8p132 cyc8h132 1475 2048 23
eight_cell cyc8p133 cyc8h133 963 1024 24
eight_cell cyc8p134 cyc8h134 35 256 26
eight_cell cyc8p135 cyc8h135 163 1024 24
eight_cell cyc8p136 cyc8h136 675 4096 22
eight_cell cyc8p137 cyc8h137 2723 16384 20
eight_cell cyc8p138 cyc8h138 10915 65536 18
eight_cell cyc8p139 cyc8h139 43683 262144 16
eight_cell cyc8p140 cyc8h140 174755 1048576 14
eight_cell cyc8p141 cyc8h141 699043 2097152 13
eight_cell cyc8p142 cyc8h142 1747619 2097152 13
eight_cell cyc8p143 cyc8h143 436899 524288 15
eight_cell cyc8p144 cyc8h144 109219 131072 17
eight_cell cyc8p145 cyc8h145 27299 32768 19
eight_cell cyc8p146 cyc8h146 6819 8192 21
eight_cell cyc8p147 cyc8h147 1699 2048 23
eight_cell cyc8p148 cyc8h148 419 512 25
eight_cell cyc8p149 cyc8h149 99 256 26
eight_cell cyc8p150 cyc8h150 227 256 26
eight_cell cyc8p151 cyc8h151 19 128 27
eight_cell cyc8p152 cyc8h152 83 512 25
eight_cell cyc8p153 cyc8h153 339 2048 23
eight_cell cyc8p154 cyc8h154 1363 8192 21
eight_cell cyc8p155 cyc8h155 5459 32768 19
eight_cell cyc8p156 cyc8h156 21843 131072 17
eight_cell cyc8p157 cyc8h157 87379 524288 15
eight_cell cyc8p158 cyc8h158 349523 2097152 13
eight_cell cyc8p159 cyc8h159 1398099 8388608 11
eight_cell cyc8p160 cyc8h160 5592403 8388608 11
eight_cell cyc8p161 cyc8h161 3495251 4194304 12
eight_cell cyc8p162 cyc8h162 873811 1048576 14
eight_cell cyc8p163 cyc8h163 218451 262144 16
eight_cell cyc8p164 cyc8h164 54611 65536 18
eight_cell cyc8p165 cyc8h165 13651 16384 20
eight_cell cyc8p166 cyc8h166 3411 4096 22
eight_cell cyc8p167 cyc8h167 851 1024 24
eight_cell cyc8p168 cyc8h168 211 256 26
eight_cell cyc8p169 cyc8h169 51 64 28
eight_cell cyc8p170 cyc8h170 11 32 29
eight_cell cyc8p171 cyc8h171 27 2048 23
eight_cell cyc8p172 cyc8h172 1051 16384 20
eight_cell cyc8p173 cyc8h173 9243 65536 18
eight_cell cyc8p174 cyc8h174 42011 65536 18
eight_cell cyc8p175 cyc8h175 25627 32768 19
eight_cell cyc8p176 cyc8h176 5147 8192 21
eight_cell cyc8p177 cyc8h177 3099 4096 22
eight_cell cyc8p178 cyc8h178 539 1024 24
eight_cell cyc8p179 cyc8h179 283 2048 23
eight_cell cyc8p180 cyc8h180 1307 131072 17
eight_cell cyc8p181 cyc8h181 66843 131072 17
eight_cell cyc8p182 cyc8h182 34075 65536 18
eight_cell cyc8p183 cyc8h183 17691 32768 19
eight_cell cyc8p184 cyc8h184 9499 16384 20
eight_cell cyc8p185 cyc8h185 5403 8192 21
eight_cell cyc8p186 cyc8h186 3355 4096 22
eight_cell cyc8p187 cyc8h187 795 4096 22
eight_cell cyc8p188 cyc8h188 2843 8192 21
eight_cell cyc8p189 cyc8h189 6939 65536 18
eight_cell cyc8p190 cyc8h190 39707 131072 17
eight_cell cyc8p191 cyc8h191 105243 131072 17
eight_cell cyc8p192 cyc8h192 23323 32768 19
eight_cell cyc8p193 cyc8h193 15131 16384 20
eight_cell cyc8p194 cyc8h194 1819 131072 17
eight_cell cyc8p195 cyc8h195 67355 131072 17
eight_cell cyc8p196 cyc8h196 34587 65536 18
eight_cell cyc8p197 cyc8h197 18203 131072 17
eight_cell cyc8p198 cyc8h198 83739 131072 17
eight_cell cyc8p199 cyc8h199 50971 262144 16
eight_cell cyc8p200 cyc8h200 182043 262144 16
eight_cell cyc8p201 cyc8h201 116507 2097152 13
eight_cell cyc8p202 cyc8h202 1165083 4194304 12
eight_cell cyc8p203 cyc8h203 3262235 8388608 11
eight_cell cyc8p204 cyc8h204 7456539 16777216 10
eight_cell cyc8p205 cyc8h205 15845147 16777216 10
eight_cell cyc8p206 cyc8h206 640795 2097152 13
eight_cell cyc8p207 cyc8h207 1689371 2097152 13
eight_cell cyc8p208 cyc8h208 378651 1048576 14
eight_cell cyc8p209 cyc8h209 902939 1048576 14
eight_cell cyc8p210 cyc8h210 247579 524288 15
eight_cell cyc8p211 cyc8h211 509723 524288 15
eight_cell cyc8p212 cyc8h212 10011 65536 18
eight_cell cyc8p213 cyc8h213 42779 131072 17
eight_cell cyc8p214 cyc8h214 108315 131072 17
eight_cell cyc8p215 cyc8h215 26395 32768 19
eight_cell cyc8p216 cyc8h216 5915 65536 18
eight_cell cyc8p217 cyc8h217 38683 131072 17
eight_cell cyc8p218 cyc8h218 104219 131072 17
eight_cell cyc8p219 cyc8h219 22299 32768 19
eight_cell cyc8p220 cyc8h220 14107 16384 20
eight_cell cyc8p221 cyc8h221 3867 8192 21
eight_cell cyc8p222 cyc8h222 7963 16384 20
eight_cell cyc8p223 cyc8h223 16155 32768 19
eight_cell cyc8p224 cyc8h224 32539 65536 18
eight_cell cyc8p225 cyc8h225 65307 131072 17
eight_cell cyc8p226 cyc8h226 130843 131072 17
eight_cell cyc8p227 cyc8h227 155 256 26
eight_cell cyc8p228 cyc8h228 91 128 27
eight_cell cyc8p229 cyc8h229 59 64 28
eight_cell cyc8p230 cyc8h230 7 64 28
eight_cell cyc8p231 cyc8h231 39 128 27
eight_cell cyc8p232 cyc8h232 103 2048 23
eight_cell cyc8p233 cyc8h233 1127 4096 22
eight_cell cyc8p234 cyc8h234 3175 65536 18
eight_cell cyc8p235 cyc8h235 35943 65536 18
eight_cell cyc8p236 cyc8h236 19559 32768 19
eight_cell cyc8p237 cyc8h237 11367 16384 20
eight_cell cyc8p238 cyc8h238 7271 8192 21
eight_cell cyc8p239 cyc8h239 615 1024 24
eight_cell cyc8p240 cyc8h240 359 2048 23
eight_cell cyc8p241 cyc8h241 1383 4096 22
eight_cell cyc8p242 cyc8h242 3431 16384 20
eight_cell cyc8p243 cyc8h243 11623 32768 19
eight_cell cyc8p244 cyc8h244 28007 131072 17
eight_cell cyc8p245 cyc8h245 93543 131072 17
eight_cell cyc8p246 cyc8h246 60775 65536 18
eight_cell cyc8p247 cyc8h247 7527 8192 21
eight_cell cyc8p248 cyc8h248 871 131072 17
eight_cell cyc8p249 cyc8h249 66407 131072 17
eight_cell cyc8p250 cyc8h250 33639 65536 18
eight_cell cyc8p251 cyc8h251 17255 32768 19
eight_cell cyc8p252 cyc8h252 9063 16384 20
eight_cell cyc8p253 cyc8h253 4967 8192 21
eight_cell cyc8p254 cyc8h254 2919 4096 22
eight_cell cyc8p255 cyc8h255 1895 16384 20
eight_cell cyc8p256 cyc8h256 10087 32768 19
eight_cell cyc8p257 cyc8h257 26471 131072 17
eight_cell cyc8p258 cyc8h258 92007 131072 17
eight_cell cyc8p259 cyc8h259 59239 65536 18
eight_cell cyc8p260 cyc8h260 5991 8192 21
eight_cell cyc8p261 cyc8h261 3943 131072 17
eight_cell cyc8p262 cyc8h262 69479 131072 17
eight_cell cyc8p263 cyc8h263 36711 65536 18
eight_cell cyc8p264 cyc8h264 20327 32768 19
eight_cell cyc8p265 cyc8h265 12135 262144 16
eight_cell cyc8p266 cyc8h266 143207 262144 16
eight_cell cyc8p267 cyc8h267 77671 4194304 12
eight_cell cyc8p268 cyc8h268 2174823 16777216 10
eight_cell cyc8p269 cyc8h269 10563431 16777216 10
eight_cell cyc8p270 cyc8h270 6369127 8388608 11
eight_cell cyc8p271 cyc8h271 1126247 2097152 13
eight_cell cyc8p272 cyc8h272 601959 2097152 13
eight_cell cyc8p273 cyc8h273 1650535 2097152 13
eight_cell cyc8p274 cyc8h274 339815 1048576 14
eight_cell cyc8p275 cyc8h275 864103 1048576 14
eight_cell cyc8p276 cyc8h276 208743 524288 15
eight_cell cyc8p277 cyc8h277 470887 524288 15
eight_cell cyc8p278 cyc8h278 44903 131072 17
eight_cell cyc8p279 cyc8h279 110439 131072 17
eight_cell cyc8p280 cyc8h280 28519 131072 17
eight_cell cyc8p281 cyc8h281 94055 131072 17
eight_cell cyc8p282 cyc8h282 61287 65536 18
eight_cell cyc8p283 cyc8h283 8039 16384 20
eight_cell cyc8p284 cyc8h284 16231 32768 19
eight_cell cyc8p285 cyc8h285 32615 65536 18
eight_cell cyc8p286 cyc8h286 65383 131072 17
eight_cell cyc8p287 cyc8h287 130919 131072 17
eight_cell cyc8p288 cyc8h288 231 256 26
eight_cell cyc8p289 cyc8h289 23 512 25
eight_cell cyc8p290 cyc8h290 279 1024 24
eight_cell cyc8p291 cyc8h291 791 2048 23
eight_cell cyc8p292 cyc8h292 1815 32768 19
eight_cell cyc8p293 cyc8h293 18199 65536 18
eight_cell cyc8p294 cyc8h294 50967 131072 17
eight_cell cyc8p295 cyc8h295 116503 2097152 13
eight_cell cyc8p296 cyc8h296 1165079 2097152 13
eight_cell cyc8p297 cyc8h297 640791 1048576 14
eight_cell cyc8p298 cyc8h298 378647 524288 15
eight_cell cyc8p299 cyc8h299 247575 262144 16
eight_cell cyc8p300 cyc8h300 10007 16384 20
eight_cell cyc8p301 cyc8h301 5911 8192 21
eight_cell cyc8p302 cyc8h302 3863 4096 22
eight_cell cyc8p303 cyc8h303 151 512 25
eight_cell cyc8p304 cyc8h304 407 512 25
eight_cell cyc8p305 cyc8h305 87 256 26
eight_cell cyc8p306 cyc8h306 215 512 25
eight_cell cyc8p307 cyc8h307 471 1024 24
eight_cell cyc8p308 cyc8h308 983 4096 22
eight_cell cyc8p309 cyc8h309 3031 32768 19
eight_cell cyc8p310 cyc8h310 19415 1048576 14
eight_cell cyc8p311 cyc8h311 543703 4194304 12
eight_cell cyc8p312 cyc8h312 2640855 4194304 12
eight_cell cyc8p313 cyc8h313 1592279 2097152 13
eight_cell cyc8p314 cyc8h314 281559 524288 15
eight_cell cyc8p315 cyc8h315 150487 262144 16
eight_cell cyc8p316 cyc8h316 84951 131072 17
eight_cell cyc8p317 cyc8h317 52183 65536 18
eight_cell cyc8p318 cyc8h318 11223 16384 20
eight_cell cyc8p319 cyc8h319 7127 8192 21
eight_cell cyc8p320 cyc8h320 2007 2048 23
eight_cell cyc8p321 cyc8h321 55 1024 24
eight_cell cyc8p322 cyc8h322 567 2048 23
eight_cell cyc8p323 cyc8h323 1591 4096 22
eight_cell cyc8p324 cyc8h324 3639 65536 18
eight_cell cyc8p325 cyc8h325 36407 131072 17
eight_cell cyc8p326 cyc8h326 101943 262144 16
eight_cell cyc8p327 cyc8h327 233015 4194304 12
eight_cell cyc8p328 cyc8h328 2330167 8388608 11
eight_cell cyc8p329 cyc8h329 6524471 8388608 11
eight_cell cyc8p330 cyc8h330 1281591 2097152 13
eight_cell cyc8p331 cyc8h331 757303 1048576 14
eight_cell cyc8p332 cyc8h332 495159 524288 15
eight_cell cyc8p333 cyc8h333 20023 32768 19
eight_cell cyc8p334 cyc8h334 11831 16384 20
eight_cell cyc8p335 cyc8h335 7735 8192 21
eight_cell cyc8p336 cyc8h336 311 512 25
eight_cell cyc8p337 cyc8h337 183 256 26
eight_cell cyc8p338 cyc8h338 119 128 27
eight_cell cyc8p339 cyc8h339 15 1024 24
eight_cell cyc8p340 cyc8h340 527 4096 22
eight_cell cyc8p341 cyc8h341 2575 8192 21
eight_cell cyc8p342 cyc8h342 6671 32768 19
eight_cell cyc8p343 cyc8h343 23055 65536 18
eight_cell cyc8p344 cyc8h344 55823 131072 17
eight_cell cyc8p345 cyc8h345 121359 262144 16
eight_cell cyc8p346 cyc8h346 252431 1048576 14
eight_cell cyc8p347 cyc8h347 776719 2097152 13
eight_cell cyc8p348 cyc8h348 1825295 2097152 13
eight_cell cyc8p349 cyc8h349 514575 524288 15
eight_cell cyc8p350 cyc8h350 14863 16384 20
eight_cell cyc8p351 cyc8h351 1551 2048 23
eight_cell cyc8p352 cyc8h352 271 1024 24
eight_cell cyc8p353 cyc8h353 783 1024 24
eight_cell cyc8p354 cyc8h354 143 1024 24
eight_cell cyc8p355 cyc8h355 655 8192 21
eight_cell cyc8p356 cyc8h356 4751 16384 20
eight_cell cyc8p357 cyc8h357 12943 2097152 13
eight_cell cyc8p358 cyc8h358 1061519 4194304 12
eight_cell cyc8p359 cyc8h359 3158671 4194304 12
eight_cell cyc8p360 cyc8h360 537231 1048576 14
eight_cell cyc8p361 cyc8h361 275087 524288 15
eight_cell cyc8p362 cyc8h362 144015 262144 16
eight_cell cyc8p363 cyc8h363 78479 131072 17
eight_cell cyc8p364 cyc8h364 45711 65536 18
eight_cell cyc8p365 cyc8h365 29327 32768 19
eight_cell cyc8p366 cyc8h366 2703 4096 22
eight_cell cyc8p367 cyc8h367 1679 2048 23
eight_cell cyc8p368 cyc8h368 399 512 25
eight_cell cyc8p369 cyc8h369 79 256 26
eight_cell cyc8p370 cyc8h370 207 1024 24
eight_cell cyc8p371 cyc8h371 719 2048 23
eight_cell cyc8p372 cyc8h372 1743 4096 22
eight_cell cyc8p373 cyc8h373 3791 8192 21
eight_cell cyc8p374 cyc8h374 7887 32768 19
eight_cell cyc8p375 cyc8h375 24271 262144 16
eight_cell cyc8p376 cyc8h376 155343 8388608 11
eight_cell cyc8p377 cyc8h377 4349647 8388608 11
eight_cell cyc8p378 cyc8h378 2252495 4194304 12
eight_cell cyc8p379 cyc8h379 1203919 2097152 13
eight_cell cyc8p380 cyc8h380 679631 1048576 14
eight_cell cyc8p381 cyc8h381 417487 524288 15
eight_cell cyc8p382 cyc8h382 89807 131072 17
eight_cell cyc8p383 cyc8h383 57039 65536 18
eight_cell cyc8p384 cyc8h384 16079 16384 20
eight_cell cyc8p385 cyc8h385 463 512 25
eight_cell cyc8p386 cyc8h386 47 128 27
eight_cell cyc8p387 cyc8h387 111 256 26
eight_cell cyc8p388 cyc8h388 239 4096 22
eight_cell cyc8p389 cyc8h389 2287 32768 19
eight_cell cyc8p390 cyc8h390 18671 131072 17
eight_cell cyc8p391 cyc8h391 84207 131072 17
eight_cell cyc8p392 cyc8h392 51439 65536 18
eight_cell cyc8p393 cyc8h393 10479 16384 20
eight_cell cyc8p394 cyc8h394 6383 8192 21
eight_cell cyc8p395 cyc8h395 1263 32768 19
eight_cell cyc8p396 cyc8h396 17647 131072 17
eight_cell cyc8p397 cyc8h397 83183 131072 17
eight_cell cyc8p398 cyc8h398 50415 65536 18
eight_cell cyc8p399 cyc8h399 9455 16384 20
eight_cell cyc8p400 cyc8h400 5359 32768 19
eight_cell cyc8p401 cyc8h401 21743 131072 17
eight_cell cyc8p402 cyc8h402 87279 131072 17
eight_cell cyc8p403 cyc8h403 54511 65536 18
eight_cell cyc8p404 cyc8h404 13551 65536 18
eight_cell cyc8p405 cyc8h405 46319 131072 17
eight_cell cyc8p406 cyc8h406 111855 131072 17
eight_cell cyc8p407 cyc8h407 29935 262144 16
eight_cell cyc8p408 cyc8h408 161007 262144 16
eight_cell cyc8p409 cyc8h409 95471 524288 15
eight_cell cyc8p410 cyc8h410 357615 524288 15
eight_cell cyc8p411 cyc8h411 226543 2097152 13
eight_cell cyc8p412 cyc8h412 1275119 2097152 13
eight_cell cyc8p413 cyc8h413 750831 4194304 12
eight_cell cyc8p414 cyc8h414 2847983 8388608 11
eight_cell cyc8p415 cyc8h415 7042287 16777216 10
eight_cell cyc8p416 cyc8h416 15430895 16777216 10
eight_cell cyc8p417 cyc8h417 1799407 2097152 13
eight_cell cyc8p418 cyc8h418 488687 1048576 14
eight_cell cyc8p419 cyc8h419 1012975 1048576 14
eight_cell cyc8p420 cyc8h420 62703 131072 17
eight_cell cyc8p421 cyc8h421 128239 131072 17
eight_cell cyc8p422 cyc8h422 3311 16384 20
eight_cell cyc8p423 cyc8h423 11503 65536 18
eight_cell cyc8p424 cyc8h424 44271 131072 17
eight_cell cyc8p425 cyc8h425 109807 131072 17
eight_cell cyc8p426 cyc8h426 27887 32768 19
eight_cell cyc8p427 cyc8h427 7407 8192 21
eight_cell cyc8p428 cyc8h428 751 8192 21
eight_cell cyc8p429 cyc8h429 4847 16384 20
eight_cell cyc8p430 cyc8h430 13039 65536 18
eight_cell cyc8p431 cyc8h431 45807 131072 17
eight_cell cyc8p432 cyc8h432 111343 131072 17
eight_cell cyc8p433 cyc8h433 29423 32768 19
eight_cell cyc8p434 cyc8h434 2799 4096 22
eight_cell cyc8p435 cyc8h435 1775 2048 23
eight_cell cyc8p436 cyc8h436 495 8192 21
eight_cell cyc8p437 cyc8h437 4591 32768 19
eight_cell cyc8p438 cyc8h438 20975 65536 18
eight_cell cyc8p439 cyc8h439 53743 65536 18
eight_cell cyc8p440 cyc8h440 12783 16384 20
eight_cell cyc8p441 cyc8h441 2543 4096 22
eight_cell cyc8p442 cyc8h442 1519 2048 23
eight_cell cyc8p443 cyc8h443 1007 1024 24
eight_cell cyc8p444 cyc8h444 31 256 26
eight_cell cyc8p445 cyc8h445 159 8192 21
eight_cell cyc8p446 cyc8h446 4255 16384 20
eight_cell cyc8p447 cyc8h447 12447 131072 17
eight_cell cyc8p448 cyc8h448 77983 131072 17
eight_cell cyc8p449 cyc8h449 45215 65536 18
eight_cell cyc8p450 cyc8h450 28831 32768 19
eight_cell cyc8p451 cyc8h451 2207 32768 19
eight_cell cyc8p452 cyc8h452 18591 65536 18
eight_cell cyc8p453 cyc8h453 51359 131072 17
eight_cell cyc8p454 cyc8h454 116895 131072 17
eight_cell cyc8p455 cyc8h455 10399 16384 20
eight_cell cyc8p456 cyc8h456 6303 32768 19
eight_cell cyc8p457 cyc8h457 22687 65536 18
eight_cell cyc8p458 cyc8h458 55455 131072 17
eight_cell cyc8p459 cyc8h459 120991 131072 17
eight_cell cyc8p460 cyc8h460 14495 131072 17
eight_cell cyc8p461 cyc8h461 80031 131072 17
eight_cell cyc8p462 cyc8h462 47263 65536 18
eight_cell cyc8p463 cyc8h463 30879 131072 17
eight_cell cyc8p464 cyc8h464 96415 131072 17
eight_cell cyc8p465 cyc8h465 63647 1048576 14
eight_cell cyc8p466 cyc8h466 587935 1048576 14
eight_cell cyc8p467 cyc8h467 325791 2097152 13
eight_cell cyc8p468 cyc8h468 1374367 2097152 13
eight_cell cyc8p469 cyc8h469 850079 2097152 13
eight_cell cyc8p470 cyc8h470 1898655 16777216 10
eight_cell cyc8p471 cyc8h471 10287263 16777216 10
eight_cell cyc8p472 cyc8h472 6092959 8388608 11
eight_cell cyc8p473 cyc8h473 3995807 4194304 12
eight_cell cyc8p474 cyc8h474 194719 524288 15
eight_cell cyc8p475 cyc8h475 456863 524288 15
eight_cell cyc8p476 cyc8h476 129183 262144 16
eight_cell cyc8p477 cyc8h477 260255 262144 16
eight_cell cyc8p478 cyc8h478 1183 4096 22
eight_cell cyc8p479 cyc8h479 3231 32768 19
eight_cell cyc8p480 cyc8h480 19615 65536 18
eight_cell cyc8p481 cyc8h481 52383 131072 17
eight_cell cyc8p482 cyc8h482 117919 131072 17
eight_cell cyc8p483 cyc8h483 11423 16384 20
eight_cell cyc8p484 cyc8h484 7327 8192 21
eight_cell cyc8p485 cyc8h485 671 2048 23
eight_cell cyc8p486 cyc8h486 1695 8192 21
eight_cell cyc8p487 cyc8h487 5791 16384 20
eight_cell cyc8p488 cyc8h488 13983 131072 17
eight_cell cyc8p489 cyc8h489 79519 131072 17
eight_cell cyc8p490 cyc8h490 46751 65536 18
eight_cell cyc8p491 cyc8h491 30367 32768 19
eight_cell cyc8p492 cyc8h492 3743 4096 22
eight_cell cyc8p493 cyc8h493 415 2048 23
eight_cell cyc8p494 cyc8h494 1439 8192 21
eight_cell cyc8p495 cyc8h495 5535 32768 19
eight_cell cyc8p496 cyc8h496 21919 65536 18
eight_cell cyc8p497 cyc8h497 54687 65536 18
eight_cell cyc8p498 cyc8h498 13727 16384 20
eight_cell cyc8p499 cyc8h499 3487 4096 22
eight_cell cyc8p500 cyc8h500 927 1024 24
eight_cell cyc8p501 cyc8h501 95 2048 23
eight_cell cyc8p502 cyc8h502 1119 4096 22
eight_cell cyc8p503 cyc8h503 3167 32768 19
eight_cell cyc8p504 cyc8h504 19551 65536 18
eight_cell cyc8p505 cyc8h505 52319 262144 16
eight_cell cyc8p506 cyc8h506 183391 1048576 14
eight_cell cyc8p507 cyc8h507 707679 4194304 12
eight_cell cyc8p508 cyc8h508 2804831 4194304 12
eight_cell cyc8p509 cyc8h509 1756255 2097152 13
eight_cell cyc8p510 cyc8h510 445535 524288 15
eight_cell cyc8p511 cyc8h511 117855 131072 17
eight_cell cyc8p512 cyc8h512 11359 16384 20
eight_cell cyc8p513 cyc8h513 7263 8192 21
eight_cell cyc8p514 cyc8h514 607 1024 24
eight_cell cyc8p515 cyc8h515 351 8192 21
eight_cell cyc8p516 cyc8h516 4447 65536 18
eight_cell cyc8p517 cyc8h517 37215 262144 16
eight_cell cyc8p518 cyc8h518 168287 2097152 13
eight_cell cyc8p519 cyc8h519 1216863 2097152 13
eight_cell cyc8p520 cyc8h520 692575 1048576 14
eight_cell cyc8p521 cyc8h521 430431 524288 15
eight_cell cyc8p522 cyc8h522 102751 131072 17
eight_cell cyc8p523 cyc8h523 20831 32768 19
eight_cell cyc8p524 cyc8h524 12639 16384 20
eight_cell cyc8p525 cyc8h525 2399 4096 22
eight_cell cyc8p526 cyc8h526 1375 2048 23
eight_cell cyc8p527 cyc8h527 863 2048 23
eight_cell cyc8p528 cyc8h528 1887 2048 23
eight_cell cyc8p529 cyc8h529 223 512 25
eight_cell cyc8p530 cyc8h530 479 4096 22
eight_cell cyc8p531 cyc8h531 2527 16384 20
eight_cell cyc8p532 cyc8h532 10719 32768 19
eight_cell cyc8p533 cyc8h533 27103 65536 18
eight_cell cyc8p534 cyc8h534 59871 262144 16
eight_cell cyc8p535 cyc8h535 190943 524288 15
eight_cell cyc8p536 cyc8h536 453087 2097152 13
eight_cell cyc8p537 cyc8h537 1501663 8388608 11
eight_cell cyc8p538 cyc8h538 5695967 8388608 11
eight_cell cyc8p539 cyc8h539 3598815 4194304 12
eight_cell cyc8p540 cyc8h540 977375 1048576 14
eight_cell cyc8p541 cyc8h541 125407 131072 17
eight_cell cyc8p542 cyc8h542 6623 8192 21
eight_cell cyc8p543 cyc8h543 1503 2048 23
eight_cell cyc8p544 cyc8h544 991 1024 24
eight_cell cyc8p545 cyc8h545 63 4096 22
eight_cell cyc8p546 cyc8h546 2111 65536 18
eight_cell cyc8p547 cyc8h547 34879 524288 15
eight_cell cyc8p548 cyc8h548 297023 1048576 14
eight_cell cyc8p549 cyc8h549 821311 2097152 13
eight_cell cyc8p550 cyc8h550 1869887 4194304 12
eight_cell cyc8p551 cyc8h551 3967039 4194304 12
eight_cell cyc8p552 cyc8h552 165951 262144 16
eight_cell cyc8p553 cyc8h553 100415 131072 17
eight_cell cyc8p554 cyc8h554 18495 32768 19
eight_cell cyc8p555 cyc8h555 10303 16384 20
eight_cell cyc8p556 cyc8h556 6207 8192 21
eight_cell cyc8p557 cyc8h557 1087 2048 23
eight_cell cyc8p558 cyc8h558 575 4096 22
eight_cell cyc8p559 cyc8h559 2623 4096 22
eight_cell cyc8p560 cyc8h560 1599 8192 21
eight_cell cyc8p561 cyc8h561 5695 16384 20
eight_cell cyc8p562 cyc8h562 13887 65536 18
eight_cell cyc8p563 cyc8h563 46655 131072 17
eight_cell cyc8p564 cyc8h564 112191 2097152 13
eight_cell cyc8p565 cyc8h565 1160767 2097152 13
eight_cell cyc8p566 cyc8h566 636479 1048576 14
eight_cell cyc8p567 cyc8h567 374335 524288 15
eight_cell cyc8p568 cyc8h568 243263 262144 16
eight_cell cyc8p569 cyc8h569 30271 32768 19
eight_cell cyc8p570 cyc8h570 3647 4096 22
eight_cell cyc8p571 cyc8h571 319 8192 21
eight_cell cyc8p572 cyc8h572 4415 16384 20
eight_cell cyc8p573 cyc8h573 12607 32768 19
eight_cell cyc8p574 cyc8h574 28991 65536 18
eight_cell cyc8p575 cyc8h575 61759 131072 17
eight_cell cyc8p576 cyc8h576 127295 1048576 14
eight_cell cyc8p577 cyc8h577 651583 2097152 13
eight_cell cyc8p578 cyc8h578 1700159 4194304 12
eight_cell cyc8p579 cyc8h579 3797311 8388608 11
eight_cell cyc8p580 cyc8h580 7991615 8388608 11
eight_cell cyc8p581 cyc8h581 389439 524288 15
eight_cell cyc8p582 cyc8h582 258367 262144 16
eight_cell cyc8p583 cyc8h583 2367 4096 22
eight_cell cyc8p584 cyc8h584 1343 2048 23
eight_cell cyc8p585 cyc8h585 831 1024 24
eight_cell cyc8p586 cyc8h586 191 1024 24
eight_cell cyc8p587 cyc8h587 703 65536 18
eight_cell cyc8p588 cyc8h588 33471 65536 18
eight_cell cyc8p589 cyc8h589 17087 32768 19
eight_cell cyc8p590 cyc8h590 8895 16384 20
eight_cell cyc8p591 cyc8h591 4799 8192 21
eight_cell cyc8p592 cyc8h592 2751 4096 22
eight_cell cyc8p593 cyc8h593 1727 2048 23
eight_cell cyc8p594 cyc8h594 447 4096 22
eight_cell cyc8p595 cyc8h595 2495 8192 21
eight_cell cyc8p596 cyc8h596 6591 16384 20
eight_cell cyc8p597 cyc8h597 14783 32768 19
eight_cell cyc8p598 cyc8h598 31167 131072 17
eight_cell cyc8p599 cyc8h599 96703 131072 17
eight_cell cyc8p600 cyc8h600 63935 65536 18
eight_cell cyc8p601 cyc8h601 1471 65536 18
eight_cell cyc8p602 cyc8h602 34239 131072 17
eight_cell cyc8p603 cyc8h603 99775 131072 17
eight_cell cyc8p604 cyc8h604 17855 32768 19
eight_cell cyc8p605 cyc8h605 9663 131072 17
eight_cell cyc8p606 cyc8h606 75199 131072 17
eight_cell cyc8p607 cyc8h607 42431 2097152 13
eight_cell cyc8p608 cyc8h608 1091007 2097152 13
eight_cell cyc8p609 cyc8h609 566719 4194304 12
eight_cell cyc8p610 cyc8h610 2663871 8388608 11
eight_cell cyc8p611 cyc8h611 6858175 16777216 10
eight_cell cyc8p612 cyc8h612 15246783 16777216 10
eight_cell cyc8p613 cyc8h613 1615295 2097152 13
eight_cell cyc8p614 cyc8h614 304575 1048576 14
eight_cell cyc8p615 cyc8h615 828863 1048576 14
eight_cell cyc8p616 cyc8h616 173503 524288 15
eight_cell cyc8p617 cyc8h617 435647 524288 15
eight_cell cyc8p618 cyc8h618 107967 262144 16
eight_cell cyc8p619 cyc8h619 239039 262144 16
eight_cell cyc8p620 cyc8h620 26047 65536 18
eight_cell cyc8p621 cyc8h621 58815 131072 17
eight_cell cyc8p622 cyc8h622 124351 131072 17
eight_cell cyc8p623 cyc8h623 5567 16384 20
eight_cell cyc8p624 cyc8h624 13759 32768 19
eight_cell cyc8p625 cyc8h625 30143 131072 17
eight_cell cyc8p626 cyc8h626 95679 131072 17
eight_cell cyc8p627 cyc8h627 62911 65536 18
eight_cell cyc8p628 cyc8h628 3519 8192 21
eight_cell cyc8p629 cyc8h629 7615 32768 19
eight_cell cyc8p630 cyc8h630 23999 65536 18
eight_cell cyc8p631 cyc8h631 56767 131072 17
eight_cell cyc8p632 cyc8h632 122303 131072 17
eight_cell cyc8p633 cyc8h633 15807 16384 20
eight_cell cyc8p634 cyc8h634 959 16384 20
eight_cell cyc8p635 cyc8h635 9151 32768 19
eight_cell cyc8p636 cyc8h636 25535 65536 18
eight_cell cyc8p637 cyc8h637 58303 131072 17
eight_cell cyc8p638 cyc8h638 123839 131072 17
eight_cell cyc8p639 cyc8h639 5055 8192 21
eight_cell cyc8p640 cyc8h640 3007 4096 22
eight_cell cyc8p641 cyc8h641 1983 2048 23
eight_cell cyc8p642 cyc8h642 127 2048 23
eight_cell cyc8p643 cyc8h643 1151 4096 22
eight_cell cyc8p644 cyc8h644 3199 16384 20
eight_cell cyc8p645 cyc8h645 11391 65536 18
eight_cell cyc8p646 cyc8h646 44159 131072 17
eight_cell cyc8p647 cyc8h647 109695 131072 17
eight_cell cyc8p648 cyc8h648 27775 32768 19
eight_cell cyc8p649 cyc8h649 7295 8192 21
eight_cell cyc8p650 cyc8h650 639 32768 19
eight_cell cyc8p651 cyc8h651 17023 131072 17
eight_cell cyc8p652 cyc8h652 82559 131072 17
eight_cell cyc8p653 cyc8h653 49791 65536 18
eight_cell cyc8p654 cyc8h654 8831 16384 20
eight_cell cyc8p655 cyc8h655 4735 8192 21
eight_cell cyc8p656 cyc8h656 2687 4096 22
eight_cell cyc8p657 cyc8h657 1663 16384 20
eight_cell cyc8p658 cyc8h658 9855 65536 18
eight_cell cyc8p659 cyc8h659 42623 131072 17
eight_cell cyc8p660 cyc8h660 108159 131072 17
eight_cell cyc8p661 cyc8h661 26239 32768 19
eight_cell cyc8p662 cyc8h662 5759 8192 21
eight_cell cyc8p663 cyc8h663 3711 32768 19
eight_cell cyc8p664 cyc8h664 20095 131072 17
eight_cell cyc8p665 cyc8h665 85631 131072 17
eight_cell cyc8p666 cyc8h666 52863 65536 18
eight_cell cyc8p667 cyc8h667 11903 65536 18
eight_cell cyc8p668 cyc8h668 44671 131072 17
eight_cell cyc8p669 cyc8h669 110207 131072 17
eight_cell cyc8p670 cyc8h670 28287 2097152 13
eight_cell cyc8p671 cyc8h671 1076863 4194304 12
eight_cell cyc8p672 cyc8h672 3174015 8388608 11
eight_cell cyc8p673 cyc8h673 7368319 16777216 10
eight_cell cyc8p674 cyc8h674 15756927 16777216 10
eight_cell cyc8p675 cyc8h675 552575 2097152 13
eight_cell cyc8p676 cyc8h676 1601151 2097152 13
eight_cell cyc8p677 cyc8h677 290431 1048576 14
eight_cell cyc8p678 cyc8h678 814719 1048576 14
eight_cell cyc8p679 cyc8h679 159359 524288 15
eight_cell cyc8p680 cyc8h680 421503 524288 15
eight_cell cyc8p681 cyc8h681 93823 262144 16
eight_cell cyc8p682 cyc8h682 224895 262144 16
eight_cell cyc8p683 cyc8h683 61055 131072 17
eight_cell cyc8p684 cyc8h684 126591 131072 17
eight_cell cyc8p685 cyc8h685 7807 16384 20
eight_cell cyc8p686 cyc8h686 15999 131072 17
eight_cell cyc8p687 cyc8h687 81535 131072 17
eight_cell cyc8p688 cyc8h688 48767 65536 18
eight_cell cyc8p689 cyc8h689 32383 32768 19
eight_cell cyc8p690 cyc8h690 383 8192 21
eight_cell cyc8p691 cyc8h691 4479 8192 21
eight_cell cyc8p692 cyc8h692 2431 8192 21
eight_cell cyc8p693 cyc8h693 6527 16384 20
eight_cell cyc8p694 cyc8h694 14719 32768 19
eight_cell cyc8p695 cyc8h695 31103 262144 16
eight_cell cyc8p696 cyc8h696 162175 524288 15
eight_cell cyc8p697 cyc8h697 424319 2097152 13
eight_cell cyc8p698 cyc8h698 1472895 2097152 13
eight_cell cyc8p699 cyc8h699 948607 1048576 14
eight_cell cyc8p700 cyc8h700 96639 131072 17
eight_cell cyc8p701 cyc8h701 63871 65536 18
eight_cell cyc8p702 cyc8h702 1407 131072 17
eight_cell cyc8p703 cyc8h703 66943 262144 16
eight_cell cyc8p704 cyc8h704 198015 2097152 13
eight_cell cyc8p705 cyc8h705 1246591 4194304 12
eight_cell cyc8p706 cyc8h706 3343743 4194304 12
eight_cell cyc8p707 cyc8h707 722303 1048576 14
eight_cell cyc8p708 cyc8h708 460159 524288 15
eight_cell cyc8p709 cyc8h709 34175 65536 18
eight_cell cyc8p710 cyc8h710 17791 32768 19
eight_cell cyc8p711 cyc8h711 9599 16384 20
eight_cell cyc8p712 cyc8h712 5503 8192 21
eight_cell cyc8p713 cyc8h713 3455 4096 22
eight_cell cyc8p714 cyc8h714 895 4096 22
eight_cell cyc8p715 cyc8h715 2943 32768 19
eight_cell cyc8p716 cyc8h716 19327 131072 17
eight_cell cyc8p717 cyc8h717 84863 2097152 13
eight_cell cyc8p718 cyc8h718 1133439 8388608 11
eight_cell cyc8p719 cyc8h719 5327743 8388608 11
eight_cell cyc8p720 cyc8h720 3230591 4194304 12
eight_cell cyc8p721 cyc8h721 609151 1048576 14
eight_cell cyc8p722 cyc8h722 347007 524288 15
eight_cell cyc8p723 cyc8h723 215935 262144 16
eight_cell cyc8p724 cyc8h724 52095 65536 18
eight_cell cyc8p725 cyc8h725 11135 16384 20
eight_cell cyc8p726 cyc8h726 7039 8192 21
eight_cell cyc8p727 cyc8h727 1919 2048 23
eight_cell cyc8p728 cyc8h728 255 16384 20
eight_cell cyc8p729 cyc8h729 8447 16384 20
eight_cell cyc8p730 cyc8h730 4351 32768 19
eight_cell cyc8p731 cyc8h731 20735 524288 15
eight_cell cyc8p732 cyc8h732 282879 2097152 13
eight_cell cyc8p733 cyc8h733 1331455 2097152 13
eight_cell cyc8p734 cyc8h734 807167 1048576 14
eight_cell cyc8p735 cyc8h735 151807 262144 16
eight_cell cyc8p736 cyc8h736 86271 131072 17
eight_cell cyc8p737 cyc8h737 53503 65536 18
eight_cell cyc8p738 cyc8h738 12543 16384 20
eight_cell cyc8p739 cyc8h739 2303 8192 21
eight_cell cyc8p740 cyc8h740 6399 32768 19
eight_cell cyc8p741 cyc8h741 22783 131072 17
eight_cell cyc8p742 cyc8h742 88319 262144 16
eight_cell cyc8p743 cyc8h743 219391 524288 15
eight_cell cyc8p744 cyc8h744 481535 2097152 13
eight_cell cyc8p745 cyc8h745 1530111 4194304 12
eight_cell cyc8p746 cyc8h746 3627263 4194304 12
eight_cell cyc8p747 cyc8h747 1005823 1048576 14
eight_cell cyc8p748 cyc8h748 55551 65536 18
eight_cell cyc8p749 cyc8h749 14591 16384 20
eight_cell cyc8p750 cyc8h750 1279 4096 22
eight_cell cyc8p751 cyc8h751 3327 8192 21
eight_cell cyc8p752 cyc8h752 7423 32768 19
eight_cell cyc8p753 cyc8h753 23807 65536 18
eight_cell cyc8p754 cyc8h754 56575 4194304 12
eight_cell cyc8p755 cyc8h755 2153727 8388608 11
eight_cell cyc8p756 cyc8h756 6348031 8388608 11
eight_cell cyc8p757 cyc8h757 1105151 2097152 13
eight_cell cyc8p758 cyc8h758 580863 1048576 14
eight_cell cyc8p759 cyc8h759 318719 524288 15
eight_cell cyc8p760 cyc8h760 187647 262144 16
eight_cell cyc8p761 cyc8h761 122111 131072 17
eight_cell cyc8p762 cyc8h762 15615 16384 20
eight_cell cyc8p763 cyc8h763 767 8192 21
eight_cell cyc8p764 cyc8h764 4863 16384 20
eight_cell cyc8p765 cyc8h765 13055 32768 19
eight_cell cyc8p766 cyc8h766 29439 131072 17
eight_cell cyc8p767 cyc8h767 94975 131072 17
eight_cell cyc8p768 cyc8h768 62207 65536 18
eight_cell cyc8p769 cyc8h769 2815 4096 22
eight_cell cyc8p770 cyc8h770 1791 8192 21
eight_cell cyc8p771 cyc8h771 5887 32768 19
eight_cell cyc8p772 cyc8h772 22271 65536 18
eight_cell cyc8p773 cyc8h773 55039 131072 17
eight_cell cyc8p774 cyc8h774 120575 131072 17
eight_cell cyc8p775 cyc8h775 14079 16384 20
eight_cell cyc8p776 cyc8h776 3839 16384 20
eight_cell cyc8p777 cyc8h777 12031 32768 19
eight_cell cyc8p778 cyc8h778 28415 131072 17
eight_cell cyc8p779 cyc8h779 93951 131072 17
eight_cell cyc8p780 cyc8h780 61183 65536 18
eight_cell cyc8p781 cyc8h781 7935 131072 17
eight_cell cyc8p782 cyc8h782 73471 131072 17
eight_cell cyc8p783 cyc8h783 40703 262144 16
eight_cell cyc8p784 cyc8h784 171775 262144 16
eight_cell cyc8p785 cyc8h785 106239 1048576 14
eight_cell cyc8p786 cyc8h786 630527 1048576 14
eight_cell cyc8p787 cyc8h787 368383 2097152 13
eight_cell cyc8p788 cyc8h788 1416959 4194304 12
eight_cell cyc8p789 cyc8h789 3514111 8388608 11
eight_cell cyc8p790 cyc8h790 7708415 16777216 10
eight_cell cyc8p791 cyc8h791 16097023 16777216 10
eight_cell cyc8p792 cyc8h792 892671 2097152 13
eight_cell cyc8p793 cyc8h793 1941247 2097152 13
eight_cell cyc8p794 cyc8h794 237311 524288 15
eight_cell cyc8p795 cyc8h795 499455 524288 15
eight_cell cyc8p796 cyc8h796 24319 65536 18
eight_cell cyc8p797 cyc8h797 57087 131072 17
eight_cell cyc8p798 cyc8h798 122623 131072 17
eight_cell cyc8p799 cyc8h799 16127 32768 19
eight_cell cyc8p800 cyc8h800 32511 131072 17
eight_cell cyc8p801 cyc8h801 98047 131072 17
eight_cell cyc8p802 cyc8h802 65279 65536 18
eight_cell cyc8p803 cyc8h803 511 16384 20
eight_cell cyc8p804 cyc8h804 8703 65536 18
eight_cell cyc8p805 cyc8h805 41471 131072 17
eight_cell cyc8p806 cyc8h806 107007 131072 17
eight_cell cyc8p807 cyc8h807 25087 32768 19
eight_cell cyc8p808 cyc8h808 4607 8192 21
eight_cell cyc8p809 cyc8h809 2559 32768 19
eight_cell cyc8p810 cyc8h810 18943 131072 17
eight_cell cyc8p811 cyc8h811 84479 131072 17
eight_cell cyc8p812 cyc8h812 51711 65536 18
eight_cell cyc8p813 cyc8h813 10751 65536 18
eight_cell cyc8p814 cyc8h814 43519 131072 17
eight_cell cyc8p815 cyc8h815 109055 131072 17
eight_cell cyc8p816 cyc8h816 27135 524288 15
eight_cell cyc8p817 cyc8h817 289279 524288 15
eight_cell cyc8p818 cyc8h818 158207 1048576 14
eight_cell cyc8p819 cyc8h819 682495 1048576 14
eight_cell cyc8p820 cyc8h820 420351 2097152 13
eight_cell cyc8p821 cyc8h821 1468927 2097152 13
eight_cell cyc8p822 cyc8h822 944639 8388608 11
eight_cell cyc8p823 cyc8h823 5138943 16777216 10
eight_cell cyc8p824 cyc8h824 13527551 16777216 10
eight_cell cyc8p825 cyc8h825 3041791 4194304 12
eight_cell cyc8p826 cyc8h826 1993215 2097152 13
eight_cell cyc8p827 cyc8h827 92671 262144 16
eight_cell cyc8p828 cyc8h828 223743 262144 16
eight_cell cyc8p829 cyc8h829 59903 131072 17
eight_cell cyc8p830 cyc8h830 125439 131072 17
eight_cell cyc8p831 cyc8h831 6655 16384 20
eight_cell cyc8p832 cyc8h832 14847 131072 17
eight_cell cyc8p833 cyc8h833 80383 131072 17
eight_cell cyc8p834 cyc8h834 47615 65536 18
eight_cell cyc8p835 cyc8h835 31231 32768 19
eight_cell cyc8p836 cyc8h836 1535 16384 20
eight_cell cyc8p837 cyc8h837 9727 32768 19
eight_cell cyc8p838 cyc8h838 26111 65536 18
eight_cell cyc8p839 cyc8h839 58879 524288 15
eight_cell cyc8p840 cyc8h840 321023 4194304 12
eight_cell cyc8p841 cyc8h841 2418175 4194304 12
eight_cell cyc8p842 cyc8h842 1369599 2097152 13
eight_cell cyc8p843 cyc8h843 845311 1048576 14
eight_cell cyc8p844 cyc8h844 189951 262144 16
eight_cell cyc8p845 cyc8h845 124415 131072 17
eight_cell cyc8p846 cyc8h846 5631 32768 19
eight_cell cyc8p847 cyc8h847 22015 32768 19
eight_cell cyc8p848 cyc8h848 13823 1048576 14
eight_cell cyc8p849 cyc8h849 538111 2097152 13
eight_cell cyc8p850 cyc8h850 1586687 2097152 13
eight_cell cyc8p851 cyc8h851 275967 524288 15
eight_cell cyc8p852 cyc8h852 144895 262144 16
eight_cell cyc8p853 cyc8h853 79359 131072 17
eight_cell cyc8p854 cyc8h854 46591 65536 18
eight_cell cyc8p855 cyc8h855 30207 32768 19
eight_cell cyc8p856 cyc8h856 3583 8192 21
eight_cell cyc8p857 cyc8h857 7679 16384 20
eight_cell cyc8p858 cyc8h858 15871 131072 17
eight_cell cyc8p859 cyc8h859 81407 262144 16
eight_cell cyc8p860 cyc8h860 212479 1048576 14
eight_cell cyc8p861 cyc8h861 736767 4194304 12
eight_cell cyc8p862 cyc8h862 2833919 8388608 11
eight_cell cyc8p863 cyc8h863 7028223 8388608 11
eight_cell cyc8p864 cyc8h864 1785343 2097152 13
eight_cell cyc8p865 cyc8h865 474623 524288 15
eight_cell cyc8p866 cyc8h866 48639 65536 18
eight_cell cyc8p867 cyc8h867 32255 32768 19
eight_cell cyc8p868 cyc8h868 1023 32768 19
eight_cell cyc8p869 cyc8h869 17407 131072 17
eight_cell cyc8p870 cyc8h870 82943 262144 16
eight_cell cyc8p871 cyc8h871 214015 4194304 12
eight_cell cyc8p872 cyc8h872 2311167 4194304 12
eight_cell cyc8p873 cyc8h873 1262591 2097152 13
eight_cell cyc8p874 cyc8h874 738303 1048576 14
eight_cell cyc8p875 cyc8h875 476159 524288 15
eight_cell cyc8p876 cyc8h876 50175 65536 18
eight_cell cyc8p877 cyc8h877 9215 2097152 13
eight_cell cyc8p878 cyc8h878 1057791 2097152 13
eight_cell cyc8p879 cyc8h879 533503 1048576 14
eight_cell cyc8p880 cyc8h880 271359 524288 15
eight_cell cyc8p881 cyc8h881 140287 262144 16
eight_cell cyc8p882 cyc8h882 74751 131072 17
eight_cell cyc8p883 cyc8h883 41983 65536 18
eight_cell cyc8p884 cyc8h884 25599 65536 18
eight_cell cyc8p885 cyc8h885 58367 65536 18
eight_cell cyc8p886 cyc8h886 5119 32768 19
eight_cell cyc8p887 cyc8h887 21503 65536 18
eight_cell cyc8p888 cyc8h888 54271 524288 15
eight_cell cyc8p889 cyc8h889 316415 1048576 14
eight_cell cyc8p890 cyc8h890 840703 2097152 13
eight_cell cyc8p891 cyc8h891 1889279 8388608 11
eight_cell cyc8p892 cyc8h892 6083583 8388608 11
eight_cell cyc8p893 cyc8h893 3986431 4194304 12
eight_cell cyc8p894 cyc8h894 185343 262144 16
eight_cell cyc8p895 cyc8h895 119807 131072 17
eight_cell cyc8p896 cyc8h896 13311 16384 20
eight_cell cyc8p897 cyc8h897 3071 16384 20
eight_cell cyc8p898 cyc8h898 11263 32768 19
eight_cell cyc8p899 cyc8h899 27647 131072 17
eight_cell cyc8p900 cyc8h900 93183 131072 17
eight_cell cyc8p901 cyc8h901 60415 65536 18
eight_cell cyc8p902 cyc8h902 7167 131072 17
eight_cell cyc8p903 cyc8h903 72703 131072 17
eight_cell cyc8p904 cyc8h904 39935 262144 16
eight_cell cyc8p905 cyc8h905 171007 262144 16
eight_cell cyc8p906 cyc8h906 105471 2097152 13
eight_cell cyc8p907 cyc8h907 1154047 2097152 13
eight_cell cyc8p908 cyc8h908 629759 16777216 10
eight_cell cyc8p909 cyc8h909 9018367 16777216 10
eight_cell cyc8p910 cyc8h910 4824063 8388608 11
eight_cell cyc8p911 cyc8h911 2726911 4194304 12
eight_cell cyc8p912 cyc8h912 1678335 2097152 13
eight_cell cyc8p913 cyc8h913 367615 1048576 14
eight_cell cyc8p914 cyc8h914 891903 1048576 14
eight_cell cyc8p915 cyc8h915 236543 524288 15
eight_cell cyc8p916 cyc8h916 498687 524288 15
eight_cell cyc8p917 cyc8h917 23551 65536 18
eight_cell cyc8p918 cyc8h918 56319 131072 17
eight_cell cyc8p919 cyc8h919 121855 131072 17
eight_cell cyc8p920 cyc8h920 15359 32768 19
eight_cell cyc8p921 cyc8h921 31743 131072 17
eight_cell cyc8p922 cyc8h922 97279 131072 17
eight_cell cyc8p923 cyc8h923 64511 65536 18
eight_cell cyc8p924 cyc8h924 2047 32768 19
eight_cell cyc8p925 cyc8h925 18431 131072 17
eight_cell cyc8p926 cyc8h926 83967 131072 17
eight_cell cyc8p927 cyc8h927 51199 65536 18
eight_cell cyc8p928 cyc8h928 10239 65536 18
eight_cell cyc8p929 cyc8h929 43007 131072 17
eight_cell cyc8p930 cyc8h930 108543 131072 17
eight_cell cyc8p931 cyc8h931 26623 524288 15
eight_cell cyc8p932 cyc8h932 288767 524288 15
eight_cell cyc8p933 cyc8h933 157695 1048576 14
eight_cell cyc8p934 cyc8h934 681983 1048576 14
eight_cell cyc8p935 cyc8h935 419839 16777216 10
eight_cell cyc8p936 cyc8h936 8808447 16777216 10
eight_cell cyc8p937 cyc8h937 4614143 8388608 11
eight_cell cyc8p938 cyc8h938 2516991 4194304 12
eight_cell cyc8p939 cyc8h939 1468415 2097152 13
eight_cell cyc8p940 cyc8h940 944127 2097152 13
eight_cell cyc8p941 cyc8h941 1992703 2097152 13
eight_cell cyc8p942 cyc8h942 92159 262144 16
eight_cell cyc8p943 cyc8h943 223231 262144 16
eight_cell cyc8p944 cyc8h944 59391 131072 17
eight_cell cyc8p945 cyc8h945 124927 131072 17
eight_cell cyc8p946 cyc8h946 6143 2097152 13
eight_cell cyc8p947 cyc8h947 1054719 2097152 13
eight_cell cyc8p948 cyc8h948 530431 1048576 14
eight_cell cyc8p949 cyc8h949 268287 524288 15
eight_cell cyc8p950 cyc8h950 137215 262144 16
eight_cell cyc8p951 cyc8h951 71679 131072 17
eight_cell cyc8p952 cyc8h952 38911 131072 17
eight_cell cyc8p953 cyc8h953 104447 131072 17
eight_cell cyc8p954 cyc8h954 22527 65536 18
eight_cell cyc8p955 cyc8h955 55295 524288 15
eight_cell cyc8p956 cyc8h956 317439 1048576 14
eight_cell cyc8p957 cyc8h957 841727 4194304 12
eight_cell cyc8p958 cyc8h958 2938879 4194304 12
eight_cell cyc8p959 cyc8h959 1890303 2097152 13
eight_cell cyc8p960 cyc8h960 186367 262144 16
eight_cell cyc8p961 cyc8h961 120831 131072 17
eight_cell cyc8p962 cyc8h962 14335 131072 17
eight_cell cyc8p963 cyc8h963 79871 262144 16
eight_cell cyc8p964 cyc8h964 210943 2097152 13
eight_cell cyc8p965 cyc8h965 1259519 8388608 11
eight_cell cyc8p966 cyc8h966 5453823 8388608 11
eight_cell cyc8p967 cyc8h967 3356671 4194304 12
eight_cell cyc8p968 cyc8h968 735231 1048576 14
eight_cell cyc8p969 cyc8h969 473087 524288 15
eight_cell cyc8p970 cyc8h970 47103 65536 18
eight_cell cyc8p971 cyc8h971 30719 32768 19
eight_cell cyc8p972 cyc8h972 4095 2097152 13
eight_cell cyc8p973 cyc8h973 1052671 2097152 13
eight_cell cyc8p974 cyc8h974 528383 1048576 14
eight_cell cyc8p975 cyc8h975 266239 524288 15
eight_cell cyc8p976 cyc8h976 135167 262144 16
eight_cell cyc8p977 cyc8h977 69631 262144 16
eight_cell cyc8p978 cyc8h978 200703 262144 16
eight_cell cyc8p979 cyc8h979 36863 1048576 14
eight_cell cyc8p980 cyc8h980 561151 4194304 12
eight_cell cyc8p981 cyc8h981 2658303 4194304 12
eight_cell cyc8p982 cyc8h982 1609727 2097152 13
eight_cell cyc8p983 cyc8h983 299007 524288 15
eight_cell cyc8p984 cyc8h984 167935 262144 16
eight_cell cyc8p985 cyc8h985 102399 131072 17
eight_cell cyc8p986 cyc8h986 20479 65536 18
eight_cell cyc8p987 cyc8h987 53247 524288 15
eight_cell cyc8p988 cyc8h988 315391 1048576 14
eight_cell cyc8p989 cyc8h989 839679 8388608 11
eight_cell cyc8p990 cyc8h990 5033983 8388608 11
eight_cell cyc8p991 cyc8h991 2936831 4194304 12
eight_cell cyc8p992 cyc8h992 1888255 2097152 13
eight_cell cyc8p993 cyc8h993 184319 262144 16
eight_cell cyc8p994 cyc8h994 118783 131072 17
eight_cell cyc8p995 cyc8h995 12287 131072 17
eight_cell cyc8p996 cyc8h996 77823 131072 17
eight_cell cyc8p997 cyc8h997 45055 65536 18
eight_cell cyc8p998 cyc8h998 28671 131072 17
eight_cell cyc8p999 cyc8h999 94207 131072 17
eight_cell cyc8p1000 cyc8h1000 61439 524288 15
eight_cell cyc8p1001 cyc8h1001 323583 524288 15
eight_cell cyc8p1002 cyc8h1002 192511 1048576 14
eight_cell cyc8p1003 cyc8h1003 716799 1048576 14
eight_cell cyc8p1004 cyc8h1004 454655 2097152 13
eight_cell cyc8p1005 cyc8h1005 1503231 2097152 13
eight_cell cyc8p1006 cyc8h1006 978943 4194304 12
eight_cell cyc8p1007 cyc8h1007 3076095 16777216 10
eight_cell cyc8p1008 cyc8h1008 11464703 16777216 10
eight_cell cyc8p1009 cyc8h1009 7270399 8388608 11
eight_cell cyc8p1010 cyc8h1010 2027519 2097152 13
eight_cell cyc8p1011 cyc8h1011 126975 262144 16
eight_cell cyc8p1012 cyc8h1012 258047 262144 16
eight_cell cyc8p1013 cyc8h1013 8191 131072 17
eight_cell cyc8p1014 cyc8h1014 73727 131072 17
eight_cell cyc8p1015 cyc8h1015 40959 1048576 14
eight_cell cyc8p1016 cyc8h1016 565247 1048576 14
eight_cell cyc8p1017 cyc8h1017 303103 2097152 13
eight_cell cyc8p1018 cyc8h1018 1351679 4194304 12
eight_cell cyc8p1019 cyc8h1019 3448831 8388608 11
eight_cell cyc8p1020 cyc8h1020 7643135 16777216 10
eight_cell cyc8p1021 cyc8h1021 16031743 16777216 10
eight_cell cyc8p1022 cyc8h1022 827391 2097152 13
eight_cell cyc8p1023 cyc8h1023 1875967 2097152 13
eight_cell cyc8p1024 cyc8h1024 172031 524288 15
eight_cell cyc8p1025 cyc8h1025 434175 524288 15
eight_cell cyc8p1026 cyc8h1026 106495 262144 16
eight_cell cyc8p1027 cyc8h1027 237567 262144 16
eight_cell cyc8p1028 cyc8h1028 24575 2097152 13
eight_cell cyc8p1029 cyc8h1029 1073151 4194304 12
eight_cell cyc8p1030 cyc8h1030 3170303 4194304 12
eight_cell cyc8p1031 cyc8h1031 548863 1048576 14
eight_cell cyc8p1032 cyc8h1032 286719 524288 15
eight_cell cyc8p1033 cyc8h1033 155647 262144 16
eight_cell cyc8p1034 cyc8h1034 90111 524288 15
eight_cell cyc8p1035 cyc8h1035 352255 2097152 13
eight_cell cyc8p1036 cyc8h1036 1400831 2097152 13
eight_cell cyc8p1037 cyc8h1037 876543 1048576 14
eight_cell cyc8p1038 cyc8h1038 221183 524288 15
eight_cell cyc8p1039 cyc8h1039 483327 524288 15
eight_cell cyc8p1040 cyc8h1040 57343 131072 17
eight_cell cyc8p1041 cyc8h1041 122879 524288 15
eight_cell cyc8p1042 cyc8h1042 385023 1048576 14
eight_cell cyc8p1043 cyc8h1043 909311 2097152 13
eight_cell cyc8p1044 cyc8h1044 1957887 8388608 11
eight_cell cyc8p1045 cyc8h1045 6152191 8388608 11
eight_cell cyc8p1046 cyc8h1046 4055039 4194304 12
eight_cell cyc8p1047 cyc8h1047 253951 262144 16
eight_cell cyc8p1048 cyc8h1048 16383 4194304 12
eight_cell cyc8p1049 cyc8h1049 2113535 4194304 12
eight_cell cyc8p1050 cyc8h1050 1064959 2097152 13
eight_cell cyc8p1051 cyc8h1051 540671 1048576 14
eight_cell cyc8p1052 cyc8h1052 278527 524288 15
eight_cell cyc8p1053 cyc8h1053 147455 1048576 14
eight_cell cyc8p1054 cyc8h1054 671743 1048576 14
eight_cell cyc8p1055 cyc8h1055 409599 1048576 14
eight_cell cyc8p1056 cyc8h1056 933887 2097152 13
eight_cell cyc8p1057 cyc8h1057 1982463 2097152 13
eight_cell cyc8p1058 cyc8h1058 81919 1048576 14
eight_cell cyc8p1059 cyc8h1059 606207 4194304 12
eight_cell cyc8p1060 cyc8h1060 2703359 8388608 11
eight_cell cyc8p1061 cyc8h1061 6897663 8388608 11
eight_cell cyc8p1062 cyc8h1062 1654783 2097152 13
eight_cell cyc8p1063 cyc8h1063 344063 524288 15
eight_cell cyc8p1064 cyc8h1064 212991 262144 16
eight_cell cyc8p1065 cyc8h1065 49151 262144 16
eight_cell cyc8p1066 cyc8h1066 180223 262144 16
eight_cell cyc8p1067 cyc8h1067 114687 1048576 14
eight_cell cyc8p1068 cyc8h1068 638975 1048576 14
eight_cell cyc8p1069 cyc8h1069 376831 2097152 13
eight_cell cyc8p1070 cyc8h1070 1425407 2097152 13
eight_cell cyc8p1071 cyc8h1071 901119 8388608 11
eight_cell cyc8p1072 cyc8h1072 5095423 16777216 10
eight_cell cyc8p1073 cyc8h1073 13484031 16777216 10
eight_cell cyc8p1074 cyc8h1074 2998271 4194304 12
eight_cell cyc8p1075 cyc8h1075 1949695 2097152 13
eight_cell cyc8p1076 cyc8h1076 245759 524288 15
eight_cell cyc8p1077 cyc8h1077 507903 524288 15
eight_cell cyc8p1078 cyc8h1078 32767 524288 15
eight_cell cyc8p1079 cyc8h1079 294911 524288 15
eight_cell cyc8p1080 cyc8h1080 163839 1048576 14
eight_cell cyc8p1081 cyc8h1081 688127 1048576 14
eight_cell cyc8p1082 cyc8h1082 425983 2097152 13
eight_cell cyc8p1083 cyc8h1083 1474559 2097152 13
eight_cell cyc8p1084 cyc8h1084 950271 2097152 13
eight_cell cyc8p1085 cyc8h1085 1998847 8388608 11
eight_cell cyc8p1086 cyc8h1086 6193151 16777216 10
eight_cell cyc8p1087 cyc8h1087 14581759 16777216 10
eight_cell cyc8p1088 cyc8h1088 4095999 4194304 12
eight_cell cyc8p1089 cyc8h1089 98303 2097152 13
eight_cell cyc8p1090 cyc8h1090 1146879 2097152 13
eight_cell cyc8p1091 cyc8h1091 622591 2097152 13
eight_cell cyc8p1092 cyc8h1092 1671167 2097152 13
eight_cell cyc8p1093 cyc8h1093 360447 2097152 13
eight_cell cyc8p1094 cyc8h1094 1409023 4194304 12
eight_cell cyc8p1095 cyc8h1095 3506175 4194304 12
eight_cell cyc8p1096 cyc8h1096 884735 1048576 14
eight_cell cyc8p1097 cyc8h1097 229375 1048576 14
eight_cell cyc8p1098 cyc8h1098 753663 2097152 13
eight_cell cyc8p1099 cyc8h1099 1802239 8388608 11
eight_cell cyc8p1100 cyc8h1100 5996543 8388608 11
eight_cell cyc8p1101 cyc8h1101 3899391 4194304 12
eight_cell cyc8p1102 cyc8h1102 491519 524288 15
eight_cell cyc8p1103 cyc8h1103 65535 2097152 13
eight_cell cyc8p1104 cyc8h1104 1114111 2097152 13
eight_cell cyc8p1105 cyc8h1105 589823 2097152 13
eight_cell cyc8p1106 cyc8h1106 1638399 4194304 12
eight_cell cyc8p1107 cyc8h1107 3735551 4194304 12
eight_cell cyc8p1108 cyc8h1108 327679 1048576 14
eight_cell cyc8p1109 cyc8h1109 851967 2097152 13
eight_cell cyc8p1110 cyc8h1110 1900543 4194304 12
eight_cell cyc8p1111 cyc8h1111 3997695 8388608 11
eight_cell cyc8p1112 cyc8h1112 8191999 8388608 11
eight_cell cyc8p1113 cyc8h1113 196607 1048576 14
eight_cell cyc8p1114 cyc8h1114 720895 1048576 14
eight_cell cyc8p1115 cyc8h1115 458751 2097152 13
eight_cell cyc8p1116 cyc8h1116 1507327 2097152 13
eight_cell cyc8p1117 cyc8h1117 983039 2097152 13
eight_cell cyc8p1118 cyc8h1118 2031615 4194304 12
eight_cell cyc8p1119 cyc8h1119 4128767 16777216 10
eight_cell cyc8p1120 cyc8h1120 12517375 16777216 10
eight_cell cyc8p1121 cyc8h1121 8323071 8388608 11
eight_cell cyc8p1122 cyc8h1122 131071 2097152 13
eight_cell cyc8p1123 cyc8h1123 1179647 2097152 13
eight_cell cyc8p1124 cyc8h1124 655359 4194304 12
eight_cell cyc8p1125 cyc8h1125 2752511 16777216 10
eight_cell cyc8p1126 cyc8h1126 11141119 16777216 10
eight_cell cyc8p1127 cyc8h1127 6946815 8388608 11
eight_cell cyc8p1128 cyc8h1128 1703935 2097152 13
eight_cell cyc8p1129 cyc8h1129 393215 4194304 12
eight_cell cyc8p1130 cyc8h1130 2490367 8388608 11
eight_cell cyc8p1131 cyc8h1131 6684671 8388608 11
eight_cell cyc8p1132 cyc8h1132 1441791 4194304 12
eight_cell cyc8p1133 cyc8h1133 3538943 4194304 12
eight_cell cyc8p1134 cyc8h1134 917503 2097152 13
eight_cell cyc8p1135 cyc8h1135 1966079 4194304 12
eight_cell cyc8p1136 cyc8h1136 4063231 8388608 11
eight_cell cyc8p1137 cyc8h1137 8257535 8388608 11
eight_cell cyc8p1138 cyc8h1138 262143 4194304 12
eight_cell cyc8p1139 cyc8h1139 2359295 8388608 11
eight_cell cyc8p1140 cyc8h1140 6553599 8388608 11
eight_cell cyc8p1141 cyc8h1141 1310719 8388608 11
eight_cell cyc8p1142 cyc8h1142 5505023 8388608 11
eight_cell cyc8p1143 cyc8h1143 3407871 4194304 12
eight_cell cyc8p1144 cyc8h1144 786431 2097152 13
eight_cell cyc8p1145 cyc8h1145 1835007 16777216 10
eight_cell cyc8p1146 cyc8h1146 10223615 16777216 10
eight_cell cyc8p1147 cyc8h1147 6029311 8388608 11
eight_cell cyc8p1148 cyc8h1148 3932159 4194304 12
eight_cell cyc8p1149 cyc8h1149 524287 4194304 12
eight_cell cyc8p1150 cyc8h1150 2621439 8388608 11
eight_cell cyc8p1151 cyc8h1151 6815743 16777216 10
eight_cell cyc8p1152 cyc8h1152 15204351 16777216 10
eight_cell cyc8p1153 cyc8h1153 1572863 8388608 11
eight_cell cyc8p1154 cyc8h1154 5767167 8388608 11
eight_cell cyc8p1155 cyc8h1155 3670015 8388608 11
eight_cell cyc8p1156 cyc8h1156 7864319 8388608 11
eight_cell cyc8p1157 cyc8h1157 1048575 16777216 10
eight_cell cyc8p1158 cyc8h1158 9437183 16777216 10
eight_cell cyc8p1159 cyc8h1159 5242879 8388608 11
eight_cell cyc8p1160 cyc8h1160 3145727 8388608 11
eight_cell cyc8p1161 cyc8h1161 7340031 16777216 10
eight_cell cyc8p1162 cyc8h1162 15728639 16777216 10
eight_cell cyc8p1163 cyc8h1163 2097151 16777216 10
eight_cell cyc8p1164 cyc8h1164 10485759 16777216 10
eight_cell cyc8p1165 cyc8h1165 6291455 16777216 10
eight_cell cyc8p1166 cyc8h1166 14680063 16777216 10
eight_cell cyc8p1167 cyc8h1167 4194303 16777216 10
eight_cell cyc8p1168 cyc8h1168 12582911 16777216 10
eight_cell cyc8p1169 cyc8h1169 8388607 16777216 10
eight_cell cyc8p1170 cyc8h1170 16777215 33554432 9
eight_cell cyc8p1171 cyc8h1171 33554431 33554432 9

/-- Eight circuits from below 2^34 finish below 2^84 with at most 150 odd steps. -/
theorem eight_circuit_low_prefix {x y : ℕ} {cs : List Circuit} (p : CircuitPath x cs y)
    (low : x<2^34) (len : cs.length=8) : circuitOdds cs≤150 ∧ y<2^84 :=
  (p8% allOddCover) (e:=33) (k:=150) (by decide) (by decide) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p0 ((p8% splitPacket) ((p8% splitPacket) cyc8p1 ((p8% splitPacket) ((p8% splitPacket) cyc8p2 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p3 ((p8% splitPacket) ((p8% splitPacket) cyc8p4 ((p8% splitPacket) cyc8p5 ((p8% splitPacket) cyc8p6 ((p8% splitPacket) cyc8p7 cyc8p8)))) cyc8p9)) cyc8p10) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p11 ((p8% splitPacket) cyc8p12 ((p8% splitPacket) cyc8p13 ((p8% splitPacket) cyc8p14 cyc8p15)))) cyc8p16) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p17 ((p8% splitPacket) cyc8p18 cyc8p19)) cyc8p20) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p21 cyc8p22) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p23 cyc8p24) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p25 cyc8p26) ((p8% splitPacket) ((p8% splitPacket) cyc8p27 ((p8% splitPacket) ((p8% splitPacket) cyc8p28 cyc8p29) cyc8p30)) cyc8p31)) ((p8% splitPacket) cyc8p32 cyc8p33))) ((p8% splitPacket) cyc8p34 cyc8p35))) ((p8% splitPacket) cyc8p36 ((p8% splitPacket) cyc8p37 cyc8p38)))) ((p8% splitPacket) cyc8p39 ((p8% splitPacket) cyc8p40 ((p8% splitPacket) ((p8% splitPacket) cyc8p41 cyc8p42) cyc8p43))))) ((p8% splitPacket) cyc8p44 ((p8% splitPacket) cyc8p45 ((p8% splitPacket) cyc8p46 ((p8% splitPacket) cyc8p47 ((p8% splitPacket) ((p8% splitPacket) cyc8p48 cyc8p49) cyc8p50))))))) ((p8% splitPacket) cyc8p51 ((p8% splitPacket) cyc8p52 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p53 cyc8p54) cyc8p55) cyc8p56) cyc8p57) cyc8p58))))) cyc8p59)) cyc8p60)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p61 ((p8% splitPacket) ((p8% splitPacket) cyc8p62 ((p8% splitPacket) ((p8% splitPacket) cyc8p63 ((p8% splitPacket) ((p8% splitPacket) cyc8p64 ((p8% splitPacket) ((p8% splitPacket) cyc8p65 ((p8% splitPacket) ((p8% splitPacket) cyc8p66 ((p8% splitPacket) ((p8% splitPacket) cyc8p67 ((p8% splitPacket) ((p8% splitPacket) cyc8p68 ((p8% splitPacket) ((p8% splitPacket) cyc8p69 cyc8p70) cyc8p71)) cyc8p72)) cyc8p73)) cyc8p74)) cyc8p75)) cyc8p76)) cyc8p77)) cyc8p78)) ((p8% splitPacket) ((p8% splitPacket) cyc8p79 cyc8p80) ((p8% splitPacket) cyc8p81 ((p8% splitPacket) cyc8p82 ((p8% splitPacket) cyc8p83 ((p8% splitPacket) cyc8p84 ((p8% splitPacket) cyc8p85 ((p8% splitPacket) cyc8p86 ((p8% splitPacket) cyc8p87 ((p8% splitPacket) cyc8p88 ((p8% splitPacket) cyc8p89 ((p8% splitPacket) cyc8p90 ((p8% splitPacket) cyc8p91 ((p8% splitPacket) cyc8p92 ((p8% splitPacket) cyc8p93 ((p8% splitPacket) cyc8p94 ((p8% splitPacket) cyc8p95 cyc8p96))))))))))))))))) ((p8% splitPacket) cyc8p97 ((p8% splitPacket) cyc8p98 ((p8% splitPacket) cyc8p99 ((p8% splitPacket) cyc8p100 ((p8% splitPacket) cyc8p101 ((p8% splitPacket) cyc8p102 ((p8% splitPacket) cyc8p103 ((p8% splitPacket) cyc8p104 ((p8% splitPacket) cyc8p105 ((p8% splitPacket) cyc8p106 ((p8% splitPacket) cyc8p107 ((p8% splitPacket) cyc8p108 ((p8% splitPacket) cyc8p109 ((p8% splitPacket) cyc8p110 ((p8% splitPacket) cyc8p111 ((p8% splitPacket) cyc8p112 ((p8% splitPacket) cyc8p113 ((p8% splitPacket) cyc8p114 ((p8% splitPacket) cyc8p115 cyc8p116))))))))))))))))))))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p117 ((p8% splitPacket) cyc8p118 ((p8% splitPacket) cyc8p119 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p120 ((p8% splitPacket) cyc8p121 ((p8% splitPacket) cyc8p122 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p123 ((p8% splitPacket) cyc8p124 ((p8% splitPacket) cyc8p125 ((p8% splitPacket) cyc8p126 cyc8p127)))) cyc8p128) cyc8p129) cyc8p130)))) cyc8p131) cyc8p132) cyc8p133)))) ((p8% splitPacket) ((p8% splitPacket) cyc8p134 ((p8% splitPacket) ((p8% splitPacket) cyc8p135 ((p8% splitPacket) ((p8% splitPacket) cyc8p136 ((p8% splitPacket) ((p8% splitPacket) cyc8p137 ((p8% splitPacket) ((p8% splitPacket) cyc8p138 ((p8% splitPacket) ((p8% splitPacket) cyc8p139 ((p8% splitPacket) ((p8% splitPacket) cyc8p140 ((p8% splitPacket) cyc8p141 cyc8p142)) cyc8p143)) cyc8p144)) cyc8p145)) cyc8p146)) cyc8p147)) cyc8p148)) ((p8% splitPacket) cyc8p149 cyc8p150))) ((p8% splitPacket) ((p8% splitPacket) cyc8p151 ((p8% splitPacket) ((p8% splitPacket) cyc8p152 ((p8% splitPacket) ((p8% splitPacket) cyc8p153 ((p8% splitPacket) ((p8% splitPacket) cyc8p154 ((p8% splitPacket) ((p8% splitPacket) cyc8p155 ((p8% splitPacket) ((p8% splitPacket) cyc8p156 ((p8% splitPacket) ((p8% splitPacket) cyc8p157 ((p8% splitPacket) ((p8% splitPacket) cyc8p158 ((p8% splitPacket) ((p8% splitPacket) cyc8p159 cyc8p160) cyc8p161)) cyc8p162)) cyc8p163)) cyc8p164)) cyc8p165)) cyc8p166)) cyc8p167)) cyc8p168)) cyc8p169)) ((p8% splitPacket) cyc8p170 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p171 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p172 ((p8% splitPacket) ((p8% splitPacket) cyc8p173 cyc8p174) cyc8p175)) cyc8p176) cyc8p177)) cyc8p178) ((p8% splitPacket) ((p8% splitPacket) cyc8p179 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p180 cyc8p181) cyc8p182) cyc8p183) cyc8p184) cyc8p185) cyc8p186)) ((p8% splitPacket) ((p8% splitPacket) cyc8p187 ((p8% splitPacket) cyc8p188 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p189 ((p8% splitPacket) cyc8p190 cyc8p191)) cyc8p192) cyc8p193))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p194 cyc8p195) cyc8p196) ((p8% splitPacket) ((p8% splitPacket) cyc8p197 cyc8p198) ((p8% splitPacket) ((p8% splitPacket) cyc8p199 cyc8p200) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p201 ((p8% splitPacket) cyc8p202 ((p8% splitPacket) cyc8p203 ((p8% splitPacket) cyc8p204 cyc8p205)))) ((p8% splitPacket) cyc8p206 cyc8p207)) ((p8% splitPacket) cyc8p208 cyc8p209)) ((p8% splitPacket) cyc8p210 cyc8p211))))) ((p8% splitPacket) ((p8% splitPacket) cyc8p212 ((p8% splitPacket) cyc8p213 cyc8p214)) cyc8p215)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p216 ((p8% splitPacket) cyc8p217 cyc8p218)) cyc8p219) cyc8p220)) ((p8% splitPacket) cyc8p221 ((p8% splitPacket) cyc8p222 ((p8% splitPacket) cyc8p223 ((p8% splitPacket) cyc8p224 ((p8% splitPacket) cyc8p225 cyc8p226))))))))) cyc8p227) cyc8p228) cyc8p229))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p230 ((p8% splitPacket) cyc8p231 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p232 ((p8% splitPacket) cyc8p233 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p234 cyc8p235) cyc8p236) cyc8p237) cyc8p238))) cyc8p239) ((p8% splitPacket) ((p8% splitPacket) cyc8p240 ((p8% splitPacket) cyc8p241 ((p8% splitPacket) ((p8% splitPacket) cyc8p242 ((p8% splitPacket) cyc8p243 ((p8% splitPacket) ((p8% splitPacket) cyc8p244 cyc8p245) cyc8p246))) cyc8p247))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p248 cyc8p249) cyc8p250) cyc8p251) cyc8p252) cyc8p253) cyc8p254) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p255 ((p8% splitPacket) cyc8p256 ((p8% splitPacket) ((p8% splitPacket) cyc8p257 cyc8p258) cyc8p259))) cyc8p260) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p261 cyc8p262) cyc8p263) cyc8p264) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p265 cyc8p266) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p267 ((p8% splitPacket) ((p8% splitPacket) cyc8p268 cyc8p269) cyc8p270)) cyc8p271) ((p8% splitPacket) cyc8p272 cyc8p273)) ((p8% splitPacket) cyc8p274 cyc8p275)) ((p8% splitPacket) cyc8p276 cyc8p277))) ((p8% splitPacket) cyc8p278 cyc8p279)) ((p8% splitPacket) ((p8% splitPacket) cyc8p280 cyc8p281) cyc8p282))) ((p8% splitPacket) cyc8p283 ((p8% splitPacket) cyc8p284 ((p8% splitPacket) cyc8p285 ((p8% splitPacket) cyc8p286 cyc8p287))))))))) cyc8p288))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p289 ((p8% splitPacket) cyc8p290 ((p8% splitPacket) cyc8p291 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p292 ((p8% splitPacket) cyc8p293 ((p8% splitPacket) cyc8p294 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p295 cyc8p296) cyc8p297) cyc8p298) cyc8p299)))) cyc8p300) cyc8p301) cyc8p302)))) ((p8% splitPacket) cyc8p303 cyc8p304)) ((p8% splitPacket) cyc8p305 ((p8% splitPacket) cyc8p306 ((p8% splitPacket) cyc8p307 ((p8% splitPacket) ((p8% splitPacket) cyc8p308 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p309 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p310 ((p8% splitPacket) ((p8% splitPacket) cyc8p311 cyc8p312) cyc8p313)) cyc8p314) cyc8p315) cyc8p316) cyc8p317)) cyc8p318) cyc8p319)) cyc8p320))))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p321 ((p8% splitPacket) cyc8p322 ((p8% splitPacket) cyc8p323 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p324 ((p8% splitPacket) cyc8p325 ((p8% splitPacket) cyc8p326 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p327 ((p8% splitPacket) cyc8p328 cyc8p329)) cyc8p330) cyc8p331) cyc8p332)))) cyc8p333) cyc8p334) cyc8p335)))) cyc8p336) cyc8p337) cyc8p338))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p339 ((p8% splitPacket) ((p8% splitPacket) cyc8p340 ((p8% splitPacket) cyc8p341 ((p8% splitPacket) ((p8% splitPacket) cyc8p342 ((p8% splitPacket) cyc8p343 ((p8% splitPacket) cyc8p344 ((p8% splitPacket) cyc8p345 ((p8% splitPacket) ((p8% splitPacket) cyc8p346 ((p8% splitPacket) cyc8p347 cyc8p348)) cyc8p349))))) cyc8p350))) cyc8p351)) ((p8% splitPacket) cyc8p352 cyc8p353)) ((p8% splitPacket) ((p8% splitPacket) cyc8p354 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p355 ((p8% splitPacket) cyc8p356 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p357 ((p8% splitPacket) cyc8p358 cyc8p359)) cyc8p360) cyc8p361) cyc8p362) cyc8p363) cyc8p364) cyc8p365))) cyc8p366) cyc8p367)) cyc8p368)) ((p8% splitPacket) cyc8p369 ((p8% splitPacket) ((p8% splitPacket) cyc8p370 ((p8% splitPacket) cyc8p371 ((p8% splitPacket) cyc8p372 ((p8% splitPacket) cyc8p373 ((p8% splitPacket) ((p8% splitPacket) cyc8p374 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p375 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p376 cyc8p377) cyc8p378) cyc8p379) cyc8p380) cyc8p381)) cyc8p382) cyc8p383)) cyc8p384))))) cyc8p385))) ((p8% splitPacket) cyc8p386 ((p8% splitPacket) cyc8p387 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p388 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p389 ((p8% splitPacket) ((p8% splitPacket) cyc8p390 cyc8p391) cyc8p392)) cyc8p393) cyc8p394)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p395 ((p8% splitPacket) ((p8% splitPacket) cyc8p396 cyc8p397) cyc8p398)) cyc8p399) ((p8% splitPacket) ((p8% splitPacket) cyc8p400 ((p8% splitPacket) ((p8% splitPacket) cyc8p401 cyc8p402) cyc8p403)) ((p8% splitPacket) ((p8% splitPacket) cyc8p404 ((p8% splitPacket) cyc8p405 cyc8p406)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p407 cyc8p408) ((p8% splitPacket) ((p8% splitPacket) cyc8p409 cyc8p410) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p411 cyc8p412) ((p8% splitPacket) ((p8% splitPacket) cyc8p413 ((p8% splitPacket) cyc8p414 ((p8% splitPacket) cyc8p415 cyc8p416))) cyc8p417)) ((p8% splitPacket) cyc8p418 cyc8p419)))) ((p8% splitPacket) cyc8p420 cyc8p421))))) ((p8% splitPacket) ((p8% splitPacket) cyc8p422 ((p8% splitPacket) ((p8% splitPacket) cyc8p423 ((p8% splitPacket) cyc8p424 cyc8p425)) cyc8p426)) cyc8p427))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p428 ((p8% splitPacket) cyc8p429 ((p8% splitPacket) ((p8% splitPacket) cyc8p430 ((p8% splitPacket) cyc8p431 cyc8p432)) cyc8p433))) cyc8p434) cyc8p435)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p436 ((p8% splitPacket) ((p8% splitPacket) cyc8p437 ((p8% splitPacket) cyc8p438 cyc8p439)) cyc8p440)) cyc8p441) cyc8p442) cyc8p443))))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p444 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p445 ((p8% splitPacket) cyc8p446 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p447 cyc8p448) cyc8p449) cyc8p450))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p451 ((p8% splitPacket) cyc8p452 ((p8% splitPacket) cyc8p453 cyc8p454))) cyc8p455) ((p8% splitPacket) ((p8% splitPacket) cyc8p456 ((p8% splitPacket) cyc8p457 ((p8% splitPacket) cyc8p458 cyc8p459))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p460 cyc8p461) cyc8p462) ((p8% splitPacket) ((p8% splitPacket) cyc8p463 cyc8p464) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p465 cyc8p466) ((p8% splitPacket) ((p8% splitPacket) cyc8p467 cyc8p468) ((p8% splitPacket) cyc8p469 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p470 cyc8p471) cyc8p472) cyc8p473)))) ((p8% splitPacket) cyc8p474 cyc8p475)) ((p8% splitPacket) cyc8p476 cyc8p477))))))) ((p8% splitPacket) cyc8p478 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p479 ((p8% splitPacket) cyc8p480 ((p8% splitPacket) cyc8p481 cyc8p482))) cyc8p483) cyc8p484))) ((p8% splitPacket) cyc8p485 ((p8% splitPacket) ((p8% splitPacket) cyc8p486 ((p8% splitPacket) cyc8p487 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p488 cyc8p489) cyc8p490) cyc8p491))) cyc8p492))) ((p8% splitPacket) ((p8% splitPacket) cyc8p493 ((p8% splitPacket) ((p8% splitPacket) cyc8p494 ((p8% splitPacket) ((p8% splitPacket) cyc8p495 ((p8% splitPacket) cyc8p496 cyc8p497)) cyc8p498)) cyc8p499)) cyc8p500))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p501 ((p8% splitPacket) cyc8p502 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p503 ((p8% splitPacket) cyc8p504 ((p8% splitPacket) ((p8% splitPacket) cyc8p505 ((p8% splitPacket) ((p8% splitPacket) cyc8p506 ((p8% splitPacket) ((p8% splitPacket) cyc8p507 cyc8p508) cyc8p509)) cyc8p510)) cyc8p511))) cyc8p512) cyc8p513))) cyc8p514) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p515 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p516 ((p8% splitPacket) ((p8% splitPacket) cyc8p517 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p518 cyc8p519) cyc8p520) cyc8p521)) cyc8p522)) cyc8p523) cyc8p524)) cyc8p525) cyc8p526) ((p8% splitPacket) cyc8p527 cyc8p528))) ((p8% splitPacket) cyc8p529 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p530 ((p8% splitPacket) ((p8% splitPacket) cyc8p531 ((p8% splitPacket) cyc8p532 ((p8% splitPacket) cyc8p533 ((p8% splitPacket) ((p8% splitPacket) cyc8p534 ((p8% splitPacket) cyc8p535 ((p8% splitPacket) ((p8% splitPacket) cyc8p536 ((p8% splitPacket) ((p8% splitPacket) cyc8p537 cyc8p538) cyc8p539)) cyc8p540))) cyc8p541)))) cyc8p542)) cyc8p543) cyc8p544)))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p545 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p546 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p547 ((p8% splitPacket) cyc8p548 ((p8% splitPacket) cyc8p549 ((p8% splitPacket) cyc8p550 cyc8p551)))) cyc8p552) cyc8p553)) cyc8p554) cyc8p555) cyc8p556)) cyc8p557) ((p8% splitPacket) ((p8% splitPacket) cyc8p558 cyc8p559) ((p8% splitPacket) ((p8% splitPacket) cyc8p560 ((p8% splitPacket) cyc8p561 ((p8% splitPacket) ((p8% splitPacket) cyc8p562 ((p8% splitPacket) cyc8p563 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p564 cyc8p565) cyc8p566) cyc8p567) cyc8p568))) cyc8p569))) cyc8p570))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p571 ((p8% splitPacket) cyc8p572 ((p8% splitPacket) cyc8p573 ((p8% splitPacket) cyc8p574 ((p8% splitPacket) cyc8p575 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p576 ((p8% splitPacket) cyc8p577 ((p8% splitPacket) cyc8p578 ((p8% splitPacket) cyc8p579 cyc8p580)))) cyc8p581) cyc8p582)))))) cyc8p583) cyc8p584) cyc8p585)) ((p8% splitPacket) ((p8% splitPacket) cyc8p586 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p587 cyc8p588) cyc8p589) cyc8p590) cyc8p591) cyc8p592) cyc8p593)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p594 ((p8% splitPacket) cyc8p595 ((p8% splitPacket) cyc8p596 ((p8% splitPacket) cyc8p597 ((p8% splitPacket) ((p8% splitPacket) cyc8p598 cyc8p599) cyc8p600))))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p601 ((p8% splitPacket) cyc8p602 cyc8p603)) cyc8p604) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p605 cyc8p606) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p607 cyc8p608) ((p8% splitPacket) ((p8% splitPacket) cyc8p609 ((p8% splitPacket) cyc8p610 ((p8% splitPacket) cyc8p611 cyc8p612))) cyc8p613)) ((p8% splitPacket) cyc8p614 cyc8p615)) ((p8% splitPacket) cyc8p616 cyc8p617)) ((p8% splitPacket) cyc8p618 cyc8p619))) ((p8% splitPacket) cyc8p620 ((p8% splitPacket) cyc8p621 cyc8p622)))) ((p8% splitPacket) cyc8p623 ((p8% splitPacket) cyc8p624 ((p8% splitPacket) ((p8% splitPacket) cyc8p625 cyc8p626) cyc8p627)))) ((p8% splitPacket) cyc8p628 ((p8% splitPacket) ((p8% splitPacket) cyc8p629 ((p8% splitPacket) cyc8p630 ((p8% splitPacket) cyc8p631 cyc8p632))) cyc8p633)))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p634 ((p8% splitPacket) cyc8p635 ((p8% splitPacket) cyc8p636 ((p8% splitPacket) cyc8p637 cyc8p638)))) cyc8p639) cyc8p640) cyc8p641)))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p642 ((p8% splitPacket) cyc8p643 ((p8% splitPacket) ((p8% splitPacket) cyc8p644 ((p8% splitPacket) ((p8% splitPacket) cyc8p645 ((p8% splitPacket) cyc8p646 cyc8p647)) cyc8p648)) cyc8p649))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p650 ((p8% splitPacket) ((p8% splitPacket) cyc8p651 cyc8p652) cyc8p653)) cyc8p654) cyc8p655) cyc8p656) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p657 ((p8% splitPacket) ((p8% splitPacket) cyc8p658 ((p8% splitPacket) cyc8p659 cyc8p660)) cyc8p661)) cyc8p662) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p663 ((p8% splitPacket) ((p8% splitPacket) cyc8p664 cyc8p665) cyc8p666)) ((p8% splitPacket) ((p8% splitPacket) cyc8p667 ((p8% splitPacket) cyc8p668 cyc8p669)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p670 ((p8% splitPacket) cyc8p671 ((p8% splitPacket) cyc8p672 ((p8% splitPacket) cyc8p673 cyc8p674)))) ((p8% splitPacket) cyc8p675 cyc8p676)) ((p8% splitPacket) cyc8p677 cyc8p678)) ((p8% splitPacket) cyc8p679 cyc8p680)) ((p8% splitPacket) cyc8p681 cyc8p682)) ((p8% splitPacket) cyc8p683 cyc8p684)))) ((p8% splitPacket) cyc8p685 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p686 cyc8p687) cyc8p688) cyc8p689)))))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p690 cyc8p691) ((p8% splitPacket) cyc8p692 ((p8% splitPacket) cyc8p693 ((p8% splitPacket) cyc8p694 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p695 ((p8% splitPacket) cyc8p696 ((p8% splitPacket) ((p8% splitPacket) cyc8p697 cyc8p698) cyc8p699))) cyc8p700) cyc8p701))))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p702 ((p8% splitPacket) cyc8p703 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p704 ((p8% splitPacket) cyc8p705 cyc8p706)) cyc8p707) cyc8p708))) cyc8p709) cyc8p710) cyc8p711) cyc8p712) cyc8p713)) ((p8% splitPacket) ((p8% splitPacket) cyc8p714 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p715 ((p8% splitPacket) ((p8% splitPacket) cyc8p716 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p717 ((p8% splitPacket) ((p8% splitPacket) cyc8p718 cyc8p719) cyc8p720)) cyc8p721) cyc8p722) cyc8p723)) cyc8p724)) cyc8p725) cyc8p726)) cyc8p727))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p728 cyc8p729) ((p8% splitPacket) ((p8% splitPacket) cyc8p730 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p731 ((p8% splitPacket) ((p8% splitPacket) cyc8p732 cyc8p733) cyc8p734)) cyc8p735) cyc8p736) cyc8p737)) cyc8p738)) ((p8% splitPacket) cyc8p739 ((p8% splitPacket) ((p8% splitPacket) cyc8p740 ((p8% splitPacket) ((p8% splitPacket) cyc8p741 ((p8% splitPacket) cyc8p742 ((p8% splitPacket) cyc8p743 ((p8% splitPacket) ((p8% splitPacket) cyc8p744 ((p8% splitPacket) cyc8p745 cyc8p746)) cyc8p747)))) cyc8p748)) cyc8p749))) ((p8% splitPacket) cyc8p750 ((p8% splitPacket) cyc8p751 ((p8% splitPacket) ((p8% splitPacket) cyc8p752 ((p8% splitPacket) cyc8p753 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p754 ((p8% splitPacket) cyc8p755 cyc8p756)) cyc8p757) cyc8p758) cyc8p759) cyc8p760) cyc8p761))) cyc8p762)))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p763 ((p8% splitPacket) cyc8p764 ((p8% splitPacket) cyc8p765 ((p8% splitPacket) ((p8% splitPacket) cyc8p766 cyc8p767) cyc8p768)))) cyc8p769) ((p8% splitPacket) ((p8% splitPacket) cyc8p770 ((p8% splitPacket) ((p8% splitPacket) cyc8p771 ((p8% splitPacket) cyc8p772 ((p8% splitPacket) cyc8p773 cyc8p774))) cyc8p775)) ((p8% splitPacket) ((p8% splitPacket) cyc8p776 ((p8% splitPacket) cyc8p777 ((p8% splitPacket) ((p8% splitPacket) cyc8p778 cyc8p779) cyc8p780))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p781 cyc8p782) ((p8% splitPacket) ((p8% splitPacket) cyc8p783 cyc8p784) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p785 cyc8p786) ((p8% splitPacket) ((p8% splitPacket) cyc8p787 ((p8% splitPacket) cyc8p788 ((p8% splitPacket) cyc8p789 ((p8% splitPacket) cyc8p790 cyc8p791)))) ((p8% splitPacket) cyc8p792 cyc8p793))) ((p8% splitPacket) cyc8p794 cyc8p795)))) ((p8% splitPacket) cyc8p796 ((p8% splitPacket) cyc8p797 cyc8p798))) ((p8% splitPacket) cyc8p799 ((p8% splitPacket) ((p8% splitPacket) cyc8p800 cyc8p801) cyc8p802))))))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p803 ((p8% splitPacket) ((p8% splitPacket) cyc8p804 ((p8% splitPacket) cyc8p805 cyc8p806)) cyc8p807)) cyc8p808) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p809 ((p8% splitPacket) ((p8% splitPacket) cyc8p810 cyc8p811) cyc8p812)) ((p8% splitPacket) ((p8% splitPacket) cyc8p813 ((p8% splitPacket) cyc8p814 cyc8p815)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p816 cyc8p817) ((p8% splitPacket) ((p8% splitPacket) cyc8p818 cyc8p819) ((p8% splitPacket) ((p8% splitPacket) cyc8p820 cyc8p821) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p822 ((p8% splitPacket) cyc8p823 cyc8p824)) cyc8p825) cyc8p826)))) ((p8% splitPacket) cyc8p827 cyc8p828)) ((p8% splitPacket) cyc8p829 cyc8p830)))) ((p8% splitPacket) cyc8p831 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p832 cyc8p833) cyc8p834) cyc8p835)))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p836 ((p8% splitPacket) cyc8p837 ((p8% splitPacket) cyc8p838 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p839 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p840 cyc8p841) cyc8p842) cyc8p843)) cyc8p844) cyc8p845)))) ((p8% splitPacket) ((p8% splitPacket) cyc8p846 cyc8p847) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p848 ((p8% splitPacket) cyc8p849 cyc8p850)) cyc8p851) cyc8p852) cyc8p853) cyc8p854) cyc8p855))) ((p8% splitPacket) cyc8p856 ((p8% splitPacket) cyc8p857 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p858 ((p8% splitPacket) cyc8p859 ((p8% splitPacket) ((p8% splitPacket) cyc8p860 ((p8% splitPacket) ((p8% splitPacket) cyc8p861 ((p8% splitPacket) cyc8p862 cyc8p863)) cyc8p864)) cyc8p865))) cyc8p866) cyc8p867))))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p868 ((p8% splitPacket) ((p8% splitPacket) cyc8p869 ((p8% splitPacket) cyc8p870 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p871 cyc8p872) cyc8p873) cyc8p874) cyc8p875))) cyc8p876)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p877 cyc8p878) cyc8p879) cyc8p880) cyc8p881) cyc8p882) cyc8p883) ((p8% splitPacket) cyc8p884 cyc8p885))) ((p8% splitPacket) ((p8% splitPacket) cyc8p886 ((p8% splitPacket) cyc8p887 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p888 ((p8% splitPacket) cyc8p889 ((p8% splitPacket) cyc8p890 ((p8% splitPacket) ((p8% splitPacket) cyc8p891 cyc8p892) cyc8p893)))) cyc8p894) cyc8p895))) cyc8p896)) ((p8% splitPacket) ((p8% splitPacket) cyc8p897 ((p8% splitPacket) cyc8p898 ((p8% splitPacket) ((p8% splitPacket) cyc8p899 cyc8p900) cyc8p901))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p902 cyc8p903) ((p8% splitPacket) ((p8% splitPacket) cyc8p904 cyc8p905) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p906 cyc8p907) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p908 cyc8p909) cyc8p910) cyc8p911) cyc8p912)) ((p8% splitPacket) cyc8p913 cyc8p914)) ((p8% splitPacket) cyc8p915 cyc8p916)))) ((p8% splitPacket) cyc8p917 ((p8% splitPacket) cyc8p918 cyc8p919))) ((p8% splitPacket) cyc8p920 ((p8% splitPacket) ((p8% splitPacket) cyc8p921 cyc8p922) cyc8p923))))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p924 ((p8% splitPacket) ((p8% splitPacket) cyc8p925 cyc8p926) cyc8p927)) ((p8% splitPacket) ((p8% splitPacket) cyc8p928 ((p8% splitPacket) cyc8p929 cyc8p930)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p931 cyc8p932) ((p8% splitPacket) ((p8% splitPacket) cyc8p933 cyc8p934) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p935 cyc8p936) cyc8p937) cyc8p938) cyc8p939) ((p8% splitPacket) cyc8p940 cyc8p941)))) ((p8% splitPacket) cyc8p942 cyc8p943)) ((p8% splitPacket) cyc8p944 cyc8p945)))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p946 cyc8p947) cyc8p948) cyc8p949) cyc8p950) cyc8p951) ((p8% splitPacket) cyc8p952 cyc8p953)) ((p8% splitPacket) cyc8p954 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p955 ((p8% splitPacket) cyc8p956 ((p8% splitPacket) ((p8% splitPacket) cyc8p957 cyc8p958) cyc8p959))) cyc8p960) cyc8p961))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p962 ((p8% splitPacket) cyc8p963 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p964 ((p8% splitPacket) ((p8% splitPacket) cyc8p965 cyc8p966) cyc8p967)) cyc8p968) cyc8p969))) cyc8p970) cyc8p971))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p972 cyc8p973) cyc8p974) cyc8p975) cyc8p976) ((p8% splitPacket) cyc8p977 cyc8p978)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p979 ((p8% splitPacket) ((p8% splitPacket) cyc8p980 cyc8p981) cyc8p982)) cyc8p983) cyc8p984) cyc8p985)) ((p8% splitPacket) cyc8p986 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p987 ((p8% splitPacket) cyc8p988 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p989 cyc8p990) cyc8p991) cyc8p992))) cyc8p993) cyc8p994))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p995 cyc8p996) cyc8p997) ((p8% splitPacket) ((p8% splitPacket) cyc8p998 cyc8p999) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p1000 cyc8p1001) ((p8% splitPacket) ((p8% splitPacket) cyc8p1002 cyc8p1003) ((p8% splitPacket) ((p8% splitPacket) cyc8p1004 cyc8p1005) ((p8% splitPacket) ((p8% splitPacket) cyc8p1006 ((p8% splitPacket) ((p8% splitPacket) cyc8p1007 cyc8p1008) cyc8p1009)) cyc8p1010)))) ((p8% splitPacket) cyc8p1011 cyc8p1012))))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p1013 cyc8p1014) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p1015 cyc8p1016) ((p8% splitPacket) ((p8% splitPacket) cyc8p1017 ((p8% splitPacket) cyc8p1018 ((p8% splitPacket) cyc8p1019 ((p8% splitPacket) cyc8p1020 cyc8p1021)))) ((p8% splitPacket) cyc8p1022 cyc8p1023))) ((p8% splitPacket) cyc8p1024 cyc8p1025)) ((p8% splitPacket) cyc8p1026 cyc8p1027))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p1028 ((p8% splitPacket) cyc8p1029 cyc8p1030)) cyc8p1031) cyc8p1032) cyc8p1033) ((p8% splitPacket) ((p8% splitPacket) cyc8p1034 ((p8% splitPacket) ((p8% splitPacket) cyc8p1035 cyc8p1036) cyc8p1037)) ((p8% splitPacket) cyc8p1038 cyc8p1039))) ((p8% splitPacket) cyc8p1040 ((p8% splitPacket) ((p8% splitPacket) cyc8p1041 ((p8% splitPacket) cyc8p1042 ((p8% splitPacket) cyc8p1043 ((p8% splitPacket) ((p8% splitPacket) cyc8p1044 cyc8p1045) cyc8p1046)))) cyc8p1047)))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p1048 cyc8p1049) cyc8p1050) cyc8p1051) cyc8p1052) ((p8% splitPacket) ((p8% splitPacket) cyc8p1053 cyc8p1054) ((p8% splitPacket) cyc8p1055 ((p8% splitPacket) cyc8p1056 cyc8p1057)))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p1058 ((p8% splitPacket) ((p8% splitPacket) cyc8p1059 ((p8% splitPacket) cyc8p1060 cyc8p1061)) cyc8p1062)) cyc8p1063) cyc8p1064)) ((p8% splitPacket) ((p8% splitPacket) cyc8p1065 cyc8p1066) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p1067 cyc8p1068) ((p8% splitPacket) ((p8% splitPacket) cyc8p1069 cyc8p1070) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p1071 ((p8% splitPacket) cyc8p1072 cyc8p1073)) cyc8p1074) cyc8p1075))) ((p8% splitPacket) cyc8p1076 cyc8p1077)))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p1078 cyc8p1079) ((p8% splitPacket) ((p8% splitPacket) cyc8p1080 cyc8p1081) ((p8% splitPacket) ((p8% splitPacket) cyc8p1082 cyc8p1083) ((p8% splitPacket) cyc8p1084 ((p8% splitPacket) ((p8% splitPacket) cyc8p1085 ((p8% splitPacket) cyc8p1086 cyc8p1087)) cyc8p1088))))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p1089 cyc8p1090) ((p8% splitPacket) cyc8p1091 cyc8p1092)) ((p8% splitPacket) ((p8% splitPacket) cyc8p1093 ((p8% splitPacket) cyc8p1094 cyc8p1095)) cyc8p1096)) ((p8% splitPacket) ((p8% splitPacket) cyc8p1097 ((p8% splitPacket) cyc8p1098 ((p8% splitPacket) ((p8% splitPacket) cyc8p1099 cyc8p1100) cyc8p1101))) cyc8p1102))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p1103 cyc8p1104) ((p8% splitPacket) cyc8p1105 ((p8% splitPacket) cyc8p1106 cyc8p1107))) ((p8% splitPacket) cyc8p1108 ((p8% splitPacket) cyc8p1109 ((p8% splitPacket) cyc8p1110 ((p8% splitPacket) cyc8p1111 cyc8p1112))))) ((p8% splitPacket) ((p8% splitPacket) cyc8p1113 cyc8p1114) ((p8% splitPacket) ((p8% splitPacket) cyc8p1115 cyc8p1116) ((p8% splitPacket) cyc8p1117 ((p8% splitPacket) cyc8p1118 ((p8% splitPacket) ((p8% splitPacket) cyc8p1119 cyc8p1120) cyc8p1121)))))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p1122 cyc8p1123) ((p8% splitPacket) ((p8% splitPacket) cyc8p1124 ((p8% splitPacket) ((p8% splitPacket) cyc8p1125 cyc8p1126) cyc8p1127)) cyc8p1128)) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p1129 ((p8% splitPacket) cyc8p1130 cyc8p1131)) ((p8% splitPacket) cyc8p1132 cyc8p1133)) ((p8% splitPacket) cyc8p1134 ((p8% splitPacket) cyc8p1135 ((p8% splitPacket) cyc8p1136 cyc8p1137))))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p1138 ((p8% splitPacket) cyc8p1139 cyc8p1140)) ((p8% splitPacket) ((p8% splitPacket) cyc8p1141 cyc8p1142) cyc8p1143)) ((p8% splitPacket) cyc8p1144 ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p1145 cyc8p1146) cyc8p1147) cyc8p1148))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p1149 ((p8% splitPacket) cyc8p1150 ((p8% splitPacket) cyc8p1151 cyc8p1152))) ((p8% splitPacket) ((p8% splitPacket) cyc8p1153 cyc8p1154) ((p8% splitPacket) cyc8p1155 cyc8p1156))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p1157 cyc8p1158) cyc8p1159) ((p8% splitPacket) cyc8p1160 ((p8% splitPacket) cyc8p1161 cyc8p1162))) ((p8% splitPacket) ((p8% splitPacket) ((p8% splitPacket) cyc8p1163 cyc8p1164) ((p8% splitPacket) cyc8p1165 cyc8p1166)) ((p8% splitPacket) ((p8% splitPacket) cyc8p1167 cyc8p1168) ((p8% splitPacket) cyc8p1169 ((p8% splitPacket) cyc8p1170 cyc8p1171)))))))))))))))))))))))) p low len

private theorem compactRow8 : (p8% PrefixCap) 34 8 3400 := by
  intro x y cs p low len
  have z := eight_circuit_low_prefix p low len
  exact ⟨z.1.trans (by decide),z.2⟩

private theorem ten35 (j : ℕ) : Open₉ 35 (j+61) (100002450+effectiveRiseBudget j 58509000) := by
  intro x y cs path cap len
  by_cases short : cs.length ≤ 6
  · have h := (p5% tail_budget) 35 6 60
      (fun j hj => by interval_cases j <;> decide +kernel) path cap short
    omega
  let a := cs.take 7
  let b := cs.drop 7
  have split : a++b=cs := List.take_append_drop _ _
  obtain ⟨z,left,right⟩ := (p6% block_split) (split.symm ▸ path)
  have alen : a.length=7 := by simp [a]; omega
  have blen : b.length ≤ j+54 := by simp [b]; omega
  have first := seven_circuit_low_prefix left cap alen
  have rest := (p8% tailTen) right first.2 blen
  rw [←split]
  simp only [circuitOdds,List.map_append,List.sum_append] at *
  omega

/-- Any nonempty positive closed path with at most 65 maximal circuits starts at one. -/
theorem sixty_five_circuit_exclusion {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 65) : x=1 := by
  by_cases short : cs.length ≤ 64
  · exact sixty_four_circuit_exclusion p ne short
  by_contra nx
  have floor : (p8% ValleyFloor) 1342185472 := fun q nz n v hv => valley_floor q nz n v hv
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) (floor p ne nx)).1
  have sz : (cs.length:ℝ) ≤ 65 := by exact_mod_cast size
  have five : ∀ j, Open₉ 36 (j+55) (30602450+effectiveRiseBudget j 17909000) :=
    fun j => (p8% strengthenedTail) (r:=5) (B:=36) (fun t h => (p8% prefix_five_84) t h) j
  have cheap : Linear₉ 36 55 1700000 :=
    (p8% extendLinear) (k:=51) (E:=820000) (fun q low nz len => (p7% excursion36_51) q low nz len)
      ((p8% eight36) 2) (by decide) (by decide +kernel)
  have cheap54 : Linear₉ 36 54 1000000 :=
    (p8% extendLinear) (k:=51) (E:=820000) (fun q low nz len => (p7% excursion36_51) q low nz len)
      ((p8% eight36) 1) (by decide) (by decide +kernel)
  have cheap57 : Linear₉ 36 57 1700000 :=
    (p8% extendLinear) (k:=55) (E:=1700000) cheap (five 2) le_rfl (by decide +kernel)
  have nine (j : ℕ) : Open₉ 36 (j+57) (57002450+effectiveRiseBudget j 33354000) := by
    intro x y ds q low len
    have cap := (p8% prefix_five_84) ((p8% from84) ((p8% prefix9) (m:=j)
      (fun pp sm sz => open_overlap_rise_budget pp sz ((p5% bits_of_cap) sm))))
      (by omega) q low len
    omega
  have ar58 : Linear₉ 36 58 1700000 :=
    (p8% extendLinear) (k:=57) (E:=1700000) cheap57 (nine 1) le_rfl (by decide +kernel)
  have ar59 : Linear₉ 36 59 1750000 :=
    (p8% extendLinear) (k:=58) (E:=1700000) ar58 ((p8% tenTail) 0) (by decide) (by decide +kernel)
  have ar60 : Linear₉ 36 60 2700000 :=
    (p8% extendLinear) (k:=59) (E:=1750000) ar59 ((p8% tenTail) 1) (by decide) (by decide +kernel)

  have seed := odd_steps_through_one_hundred_one p ne nx (by omega)
  have one : 64497107 ≤ circuitOdds cs := by
    by_contra! small
    have count := (p8% countCompleted) (B:=36) (h:=49) p ne (by omega)
      (by omega : cs.length*36+49*219000 < _) (by omega) (by decide) (by decide) (fun q low nz len => (p7% excursion36_49) q low nz len)
    have high : (50:ℝ) ≤ High₉ (2^36) (circuitValleys x cs) := by exact_mod_cast count
    have mix := (p5% reciprocal_by_count) (T:=2^36) (by decide) (by decide) (floor p ne nx)
    rw [(p5% valley_len)] at mix
    apply small.not_ge
    apply (p7% cut64497107) hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow] at high
    norm_num
    linarith only [high,sz]
  have two : 118212940 ≤ circuitOdds cs := by
    by_contra! small
    have count := (p8% countCompleted) (B:=36) (h:=54) p ne (by omega)
      (by omega : cs.length*36+54*1000000 < _) (by omega) (by decide) (by decide) cheap54
    have high : (55:ℝ) ≤ High₉ (2^36) (circuitValleys x cs) := by exact_mod_cast count
    have mix := (p5% reciprocal_by_count) (T:=2^36) (by decide) (by decide) (floor p ne nx)
    rw [(p5% valley_len)] at mix
    apply small.not_ge
    apply (p7% cut118212940) hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow] at high
    norm_num
    linarith only [high,sz]
  have big : 171928773 ≤ circuitOdds cs := by
    by_contra! small
    have count := (p8% countCompleted) (B:=36) (h:=59) p ne (by omega)
      (by omega : cs.length*36+59*1750000 < _) (by omega) (by decide) (by decide) ar59
    have high : (60:ℝ) ≤ High₉ (2^36) (circuitValleys x cs) := by exact_mod_cast count
    have mix := (p5% reciprocal_by_count) (T:=2^36) (by decide) (by decide) (floor p ne nx)
    rw [(p5% valley_len)] at mix
    apply small.not_ge
    apply (p7% cut171928773) hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow] at high
    norm_num
    linarith only [high,sz]

  have four : 397573379 ≤ circuitOdds cs := by
    by_contra! small
    have hu := (p8% countCompleted) (B:=49) (h:=55) p ne (by omega)
      (by omega : cs.length*49+55*3120000 < _) (by omega) (by decide) (by decide) (fun q l n b => (p8% linear49a) q l n b)
    have ht := (p8% countCompleted) (B:=36) (h:=60) p ne (by omega)
      (by omega : cs.length*36+60*2700000 < _) (by omega) (by decide) (by decide) ar60
    have hr := (p8% countCompletedCapped) (B:=35) (h:=62) (E:=2750000) p ne (by omega)
      (by omega : cs.length*35+62*2750000 < _) ((p8% closedFalls) p ne (by omega)) (by decide) (by
        intro u v ds q low nz len
        by_cases small : ds.length ≤ 60
        · have pay := ar60 q (low.trans_le (by decide : 2^35≤2^36)) nz small
          omega
        have pay := (ten35 1 q low len).trans (by decide +kernel : _ ≤ 158511450)
        omega)
    have med : (61:ℝ) ≤ High₉ (2^36) (circuitValleys x cs) := by exact_mod_cast ht
    have top : (56:ℝ) ≤ High₉ (2^49) (circuitValleys x cs) := by exact_mod_cast hu
    have lower : (63:ℝ) ≤ High₉ (2^35) (circuitValleys x cs) := by exact_mod_cast hr
    have mix := (p8% fourBands) (R:=2^35) (T:=2^36) (U:=2^49) (by decide) (by decide) (by decide)
      (by decide) _ (floor p ne nx)
    rw [(p5% valley_len)] at mix
    apply small.not_ge
    apply (p7% cut397573379) hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow] at med top lower
    norm_num
    linarith only [med,top,lower,sz]
  have all35 := (p8% closingAtTenth) (B:=35) p ne size four
    (fun v hv => (by decide : 4≤1342185472).trans (floor p ne nx v hv)) (by decide)
    (fun q low len => (ten35 4 q low len).trans (by decide +kernel))
    (fun q low len => (ten35 3 q low len).trans (by decide +kernel))
  have ar61 : Linear₉ 36 61 5000000 :=
    (p8% extendLinear) (k:=60) (E:=2700000) ar60 ((p8% tenTail) 2) (by decide) (by decide +kernel)
  have ar49 : Linear₉ 49 58 5500000 :=
    (p8% extendLinear) (k:=57) (E:=5500000) (fun q l n b => (p8% linear49b) q l n b) ((p8% ten49) 2) le_rfl (by decide +kernel)
  have pair : 63 ≤ High₉ (2^36) (circuitValleys x cs) ∧
      60 ≤ High₉ (2^49) (circuitValleys x cs) := by
    by_cases small : 3*circuitOdds cs ≤ 4*553000000
    · have safe := (p8% closedFallsAtFour) p ne (fun v hv => (by decide : 4≤1342185472).trans (floor p ne nx v hv)) small
      constructor
      · apply (p8% countCompletedCapped) (B:=36) (h:=62) (E:=6370000) p ne (by omega)
          (by omega : cs.length*36+62*6370000 < _) safe (by decide)
        intro u v ds q low nz len
        by_cases s : ds.length ≤ 61
        · have pay := ar61 q low nz s; omega
        have pay := ((p8% tenTail) 3 q low len).trans (by decide +kernel : _ ≤ 394510905)
        omega
      · apply (p8% countCompletedCapped) (B:=49) (h:=59) (E:=6690000) p ne (by omega)
          (by omega : cs.length*49+59*6690000 < _) safe (by decide)
        intro u v ds q low nz len
        by_cases s : ds.length ≤ 58
        · have pay := ar49 q low nz s; omega
        have pay := ((p8% ten49) 3 q low len).trans (by decide +kernel : _ ≤ 394510816)
        omega
    · have a36 : Linear₉ 36 63 10200000 :=
        (p8% extendLinear) (k:=61) (E:=5000000) ar61 ((p8% tenTail) 4) (by decide) (by decide +kernel)
      have a49 : Linear₉ 49 60 11000000 :=
        (p8% extendLinear) (k:=58) (E:=5500000) ar49 ((p8% ten49) 4) (by decide) (by decide +kernel)
      constructor
      · exact (p7% countHigh) (h:=62) p (by omega)
          (by omega : cs.length*36+62*10200000 < _) a36
      · exact (p7% countHigh) (h:=59) p (by omega)
          (by omega : cs.length*49+59*11000000 < _) a49
  have med : (63:ℝ) ≤ High₉ (2^36) (circuitValleys x cs) := by exact_mod_cast pair.1
  have top : (60:ℝ) ≤ High₉ (2^49) (circuitValleys x cs) := by exact_mod_cast pair.2
  have mix := (p7% twiceDiscounted) (T:=2^36) (U:=2^49) (by decide) (by decide) (by decide)
    _ all35
  rw [(p5% valley_len)] at mix
  obtain ⟨a,b,c,d⟩ := (p5% narrow_logs)
  have final : 6586818670 ≤ circuitOdds cs := by
    apply directed_gap_cutoff (p:=9809721694) (q:=6189245291) (P:=630138897) (Q:=397573379)
      (by decide) hk (by decide) (by push_cast; linarith only [a,b,c,d]) pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow] at med top
    norm_num [logGap]
    linarith only [a,b,c,d,med,top,sz]
  apply (p8% finish65) p ne (by omega)
  apply (p5% floorOfBudget) p size _ ((p8% ten49) 9)
  exact lt_of_lt_of_le (by decide +kernel : 100002361+effectiveRiseBudget 9 58509000 < 6586818670) final


private theorem fromPrefix66 {B n C : ℕ} (b : B≤49) (ns : n≤8)
    (pre : (p8% PrefixCap) B n C) (j : ℕ) :
    Open₉ B (j+54+n) (100002300+C+effectiveRiseBudget j 58509000) := by
  intro x y cs q low len
  by_cases short : cs.length<n
  · have cheap := (p5% tail_budget) 49 7 200
      (fun i hi => by interval_cases i <;> decide +kernel) q
      (low.trans_le (Nat.pow_le_pow_right (by decide) b)) (by omega)
    omega
  let a := cs.take n
  let t := cs.drop n
  have eq : a++t=cs := List.take_append_drop _ _
  obtain ⟨z,front,back⟩ := (p6% block_split) (eq.symm ▸ q)
  have la : a.length=n := by simp [a]; omega
  have lb : t.length≤j+54 := by simp [t]; omega
  have first := pre front low la
  have tail := (p8% tailTen) back first.2 lb
  rw [←eq]
  simp only [circuitOdds,List.map_append,List.sum_append] at *
  omega

private theorem count66 {x B h E : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs≠[]) (size : cs.length=66) (four : 397573379≤circuitOdds cs)
    (floor : ∀v∈circuitValleys x cs, 4≤v) (b : B≤49) (lo : 60≤h) (hi : h≤64)
    (elo : 6100000≤E) (pay : 394543672≤h*E) (ep : h*E≤397000000)
    (short : Open₉ B (h-1) 259000000) (mid : Open₉ B h 394510905)
    (big : Open₉ B (h+1) 618135191) :
    h+1≤High₉ (2^B) (circuitValleys x cs) := by
  by_cases sm : 3*circuitOdds cs≤4*553000000
  · have charge : cs.length*B+h*E<circuitOdds cs := by
      rw [size]
      have q := Nat.mul_le_mul_left 66 b
      omega
    apply (p8% countCompletedCapped) (h:=h) (E:=E) p ne (by omega) charge
      ((p8% closedFallsAtFour) p ne floor sm) b
    intro x y ds q low nz len
    by_cases s : ds.length≤54
    · have old := (p7% excursion49_54) q (low.trans_le (Nat.pow_le_pow_right (by decide) b)) nz s
      have rate := Nat.mul_le_mul_left ds.length elo
      omega
    by_cases before : ds.length<h
    · have cost := short q low (by omega)
      have rate := Nat.mul_le_mul_left ds.length elo
      omega
    have cost := mid q low len
    have el : ds.length = h := by omega
    rw [el]
    omega
  · have charge : cs.length*B+h*11000000<circuitOdds cs := by
      rw [size]
      have bb := Nat.mul_le_mul_left 66 b
      omega
    apply (p7% countHigh) (B:=B) (h:=h) (E:=11000000) p (by omega) charge
    intro x y ds q low nz len
    by_cases one : ds.length≤1
    · have cost := (p5% tail_budget) B 1 1
        (fun i hi => by interval_cases i <;> decide +kernel) q low one
      omega
    by_cases s : ds.length≤54
    · have old := (p7% excursion49_54) q (low.trans_le (Nat.pow_le_pow_right (by decide) b)) nz s
      omega
    by_cases before : ds.length≤h
    · have cost := mid q low before
      omega
    have cost := big q low len
    omega

private theorem highCons66 (B v : ℕ) (vs : List ℕ) :
    High₉ B (v::vs)=(if B≤v then 1 else 0)+High₉ B vs := rfl

private theorem highNil66 (B : ℕ) : High₉ B []=0 := rfl

private theorem sixBands66 (vs : List ℕ) (floor : ∀v∈vs, 2^34≤v) :
    (vs.map (fun v : ℕ => 1/(v:ℝ))).sum * 2^49 +
    16384*(High₉ (2^35) vs:ℝ) + 8192*(High₉ (2^36) vs:ℝ) + 6144*(High₉ (2^38) vs:ℝ) + 1920*(High₉ (2^42) vs:ℝ) + 127*(High₉ (2^49) vs:ℝ) ≤
    32768*(vs.length:ℝ) := by
  induction vs with
  | nil => simp [highNil66]
  | cons v vs ih =>
    have tail := ih (fun z hz => floor z (List.mem_cons_of_mem _ hz))
    have base := floor v (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,highCons66]
    by_cases g5 : 2^49≤v
    · have g1 : 2^35≤v := by omega
      have g2 : 2^36≤v := by omega
      have g3 : 2^38≤v := by omega
      have g4 : 2^42≤v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^49) (by exact_mod_cast g5 : (2:ℝ)^49≤v)
      simp only [ite_eq_left g1,ite_eq_left g2,ite_eq_left g3,ite_eq_left g4,ite_eq_left g5,Nat.cast_add,Nat.cast_one]
      linarith only [tail,step]
    by_cases g4 : 2^42≤v
    · have g1 : 2^35≤v := by omega
      have g2 : 2^36≤v := by omega
      have g3 : 2^38≤v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^42) (by exact_mod_cast g4 : (2:ℝ)^42≤v)
      simp only [ite_eq_left g1,ite_eq_left g2,ite_eq_left g3,ite_eq_left g4,ite_eq_right g5,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
      linarith only [tail,step]
    by_cases g3 : 2^38≤v
    · have g1 : 2^35≤v := by omega
      have g2 : 2^36≤v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^38) (by exact_mod_cast g3 : (2:ℝ)^38≤v)
      simp only [ite_eq_left g1,ite_eq_left g2,ite_eq_left g3,ite_eq_right g4,ite_eq_right g5,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
      linarith only [tail,step]
    by_cases g2 : 2^36≤v
    · have g1 : 2^35≤v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^36) (by exact_mod_cast g2 : (2:ℝ)^36≤v)
      simp only [ite_eq_left g1,ite_eq_left g2,ite_eq_right g3,ite_eq_right g4,ite_eq_right g5,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
      linarith only [tail,step]
    by_cases g1 : 2^35≤v
    · have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^35) (by exact_mod_cast g1 : (2:ℝ)^35≤v)
      simp only [ite_eq_left g1,ite_eq_right g2,ite_eq_right g3,ite_eq_right g4,ite_eq_right g5,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
      linarith only [tail,step]
    have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^34) (by exact_mod_cast base : (2:ℝ)^34≤v)
    simp only [ite_eq_right g1,ite_eq_right g2,ite_eq_right g3,ite_eq_right g4,ite_eq_right g5,Nat.cast_add,Nat.cast_zero]
    linarith only [tail,step]

private theorem close66 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs≠[])
    (size : cs.length=66) (four : 397573379≤circuitOdds cs)
    (floor : ∀v∈circuitValleys x cs, 4≤v)
    (full : Open₉ 34 66 620000000) (front : Open₉ 34 65 396000000) :
    ∀v∈circuitValleys x cs, 2^34≤v := by
  have stBound := (p8% stepsAtFour) p ne floor
  intro v hv
  by_contra! low
  obtain ⟨a,b,rfl,ha,hb⟩ := (p5% rotateAt) p hv
  have q := (p5% joinPath) hb ha
  have co : circuitOdds (b++a) = circuitOdds (a++b) := by simp [circuitOdds,Nat.add_comm]
  have fs : circuitSteps (b++a) = circuitSteps (a++b) := by simp [circuitSteps,Nat.add_comm]
  have sz : (b++a).length=66 := by simpa [Nat.add_comm] using size
  have nz : b++a ≠ [] := by simpa [and_comm] using ne
  have upper := full q low sz.le
  obtain ⟨t,c,y,split,init,last⟩ := (p5% peelLast) q nz
  have shorter : t.length≤65 := by rw [split] at sz; simp at sz; omega
  have paid := front init low shorter
  have count := init.count_bounds.2
  have odds : circuitOdds (b++a)=circuitOdds t+c.rise := by rw [split]; simp [circuitOdds]
  have st : circuitSteps (b++a)=circuitSteps t+(c.rise+c.fall) := by rw [split]; simp [circuitSteps]
  have hf : c.fall ≤ 553000000 := by omega
  have lastSmall := (p8% lastRise) last (low.trans_le (by decide : 2^34≤2^49)) hf
  omega

private theorem last66 {C x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs≠[]) (size : cs.length=66) (four : 397573379≤circuitOdds cs)
    (floor : ∀v∈circuitValleys x cs, 4≤v) (cmax : C≤1000000)
    (a8 : (p8% PrefixCap) 34 8 C)
    (a3 : (p8% PrefixCap) 49 3 92)
    (a4 : (p8% PrefixCap) 42 4 108)
    (a5 : (p8% PrefixCap) 38 5 122)
    (a6 : (p8% PrefixCap) 36 6 135)
    (a7 : (p8% PrefixCap) 35 7 150)
    (finish : (∀v∈circuitValleys x cs, 2^49≤v) → False) : False := by
  have f := close66 p ne size four floor
    (fun q l n => (fromPrefix66 (by decide) (by decide) (fun q l n => a8 q l n) 4 q l n).trans
      (by have ar : 100002300+1000000+effectiveRiseBudget 4 58509000≤620000000 := by decide +kernel
          omega))
    (fun q l n => (fromPrefix66 (by decide) (by decide) (fun q l n => a8 q l n) 3 q l n).trans
      (by have ar : 100002300+1000000+effectiveRiseBudget 3 58509000≤396000000 := by decide +kernel
          omega))
  have t49 := count66 (B:=49) (h:=60) (E:=6575834) p ne size four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => (fromPrefix66 (by decide) (by decide) (fun q l n => a3 q l n) 2 q l n).trans (by decide +kernel))
    (fun q l n => (fromPrefix66 (by decide) (by decide) (fun q l n => a3 q l n) 3 q l n).trans (by decide +kernel))
    (fun q l n => (fromPrefix66 (by decide) (by decide) (fun q l n => a3 q l n) 4 q l n).trans (by decide +kernel))
  have r49 : (61:ℝ) ≤ High₉ (2^49) (circuitValleys x cs) := by exact_mod_cast t49
  have t42 := count66 (B:=42) (h:=61) (E:=6468033) p ne size four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => (fromPrefix66 (by decide) (by decide) (fun q l n => a4 q l n) 2 q l n).trans (by decide +kernel))
    (fun q l n => (fromPrefix66 (by decide) (by decide) (fun q l n => a4 q l n) 3 q l n).trans (by decide +kernel))
    (fun q l n => (fromPrefix66 (by decide) (by decide) (fun q l n => a4 q l n) 4 q l n).trans (by decide +kernel))
  have r42 : (62:ℝ) ≤ High₉ (2^42) (circuitValleys x cs) := by exact_mod_cast t42
  have t38 := count66 (B:=38) (h:=62) (E:=6363710) p ne size four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => (fromPrefix66 (by decide) (by decide) (fun q l n => a5 q l n) 2 q l n).trans (by decide +kernel))
    (fun q l n => (fromPrefix66 (by decide) (by decide) (fun q l n => a5 q l n) 3 q l n).trans (by decide +kernel))
    (fun q l n => (fromPrefix66 (by decide) (by decide) (fun q l n => a5 q l n) 4 q l n).trans (by decide +kernel))
  have r38 : (63:ℝ) ≤ High₉ (2^38) (circuitValleys x cs) := by exact_mod_cast t38
  have t36 := count66 (B:=36) (h:=63) (E:=6262699) p ne size four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => (fromPrefix66 (by decide) (by decide) (fun q l n => a6 q l n) 2 q l n).trans (by decide +kernel))
    (fun q l n => (fromPrefix66 (by decide) (by decide) (fun q l n => a6 q l n) 3 q l n).trans (by decide +kernel))
    (fun q l n => (fromPrefix66 (by decide) (by decide) (fun q l n => a6 q l n) 4 q l n).trans (by decide +kernel))
  have r36 : (64:ℝ) ≤ High₉ (2^36) (circuitValleys x cs) := by exact_mod_cast t36
  have t35 := count66 (B:=35) (h:=64) (E:=6164844) p ne size four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => (fromPrefix66 (by decide) (by decide) (fun q l n => a7 q l n) 2 q l n).trans (by decide +kernel))
    (fun q l n => (fromPrefix66 (by decide) (by decide) (fun q l n => a7 q l n) 3 q l n).trans (by decide +kernel))
    (fun q l n => (fromPrefix66 (by decide) (by decide) (fun q l n => a7 q l n) 4 q l n).trans (by decide +kernel))
  have r35 : (65:ℝ) ≤ High₉ (2^35) (circuitValleys x cs) := by exact_mod_cast t35

  have mix := sixBands66 _ f
  rw [(p5% valley_len),size] at mix
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) floor).1
  obtain ⟨l,u,a,b⟩ := (p5% narrow_logs)
  have big : 6586818670≤circuitOdds cs := by
    apply directed_gap_cutoff (p:=9809721694) (q:=6189245291) (P:=630138897) (Q:=397573379)
      (by decide) hk (by decide) (by push_cast; linarith only [l,u,a,b]) pos
    apply (individual_reciprocal_gap p ne).trans_le
    norm_num only [logGap,Nat.cast_ofNat]
    norm_num only [Nat.reducePow,Nat.cast_ofNat] at mix r35 r36 r38 r42 r49
    linarith only [mix,r35,r36,r38,r42,r49,l,u,a,b]
  apply finish
  apply (p5% floorOfBudget) p size.le _ (fromPrefix66 (by decide) (by decide) (fun q l n => a3 q l n) 9)
  exact lt_of_lt_of_le (by decide +kernel : 100002300+92+effectiveRiseBudget 9 58509000<6586818670) big

private theorem gateway66 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs≠[]) (size : cs.length=66) (floor : ∀ v∈circuitValleys x cs, 4563410944≤v) :
    397573379≤circuitOdds cs := by
  have nx : x≠1 := by
    have mem : x∈circuitValleys x cs := by cases cs <;> simp_all [circuitValleys]
    have xlow := floor x mem
    omega
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) floor).1
  have sz : (cs.length:ℝ) ≤ 66 := by exact_mod_cast size.le
  have five : ∀ j, Open₉ 36 (j+55) (30602450+effectiveRiseBudget j 17909000) :=
    fun j => (p8% strengthenedTail) (r:=5) (B:=36) (fun t h => (p8% prefix_five_84) t h) j
  have cheap : Linear₉ 36 55 1700000 :=
    (p8% extendLinear) (k:=51) (E:=820000) (fun q low nz len => (p7% excursion36_51) q low nz len)
      ((p8% eight36) 2) (by decide) (by decide +kernel)
  have cheap54 : Linear₉ 36 54 1000000 :=
    (p8% extendLinear) (k:=51) (E:=820000) (fun q low nz len => (p7% excursion36_51) q low nz len)
      ((p8% eight36) 1) (by decide) (by decide +kernel)
  have cheap57 : Linear₉ 36 57 1700000 :=
    (p8% extendLinear) (k:=55) (E:=1700000) cheap (five 2) le_rfl (by decide +kernel)
  have nine (j : ℕ) : Open₉ 36 (j+57) (57002450+effectiveRiseBudget j 33354000) := by
    intro x y ds q low len
    have cap := (p8% prefix_five_84) ((p8% from84) ((p8% prefix9) (m:=j)
      (fun pp sm sz => open_overlap_rise_budget pp sz ((p5% bits_of_cap) sm))))
      (by omega) q low len
    omega
  have ar58 : Linear₉ 36 58 1700000 :=
    (p8% extendLinear) (k:=57) (E:=1700000) cheap57 (nine 1) le_rfl (by decide +kernel)
  have ar59 : Linear₉ 36 59 1750000 :=
    (p8% extendLinear) (k:=58) (E:=1700000) ar58 ((p8% tenTail) 0) (by decide) (by decide +kernel)
  have ar60 : Linear₉ 36 60 2700000 :=
    (p8% extendLinear) (k:=59) (E:=1750000) ar59 ((p8% tenTail) 1) (by decide) (by decide +kernel)

  have seed := odd_steps_through_one_hundred_one p ne nx (by omega)
  have one : 64497107 ≤ circuitOdds cs := by
    by_contra! small
    have count := (p8% countCompleted) (B:=36) (h:=49) p ne (by omega)
      (by omega : cs.length*36+49*219000 < _) (by omega) (by decide) (by decide) (fun q low nz len => (p7% excursion36_49) q low nz len)
    have high : (50:ℝ) ≤ High₉ (2^36) (circuitValleys x cs) := by exact_mod_cast count
    have mix := (p5% reciprocal_by_count) (T:=2^36) (by decide) (by decide) floor
    rw [(p5% valley_len)] at mix
    apply small.not_ge
    apply (p7% cut64497107) hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow] at high
    norm_num
    linarith only [high,sz]
  have two : 118212940 ≤ circuitOdds cs := by
    by_contra! small
    have count := (p8% countCompleted) (B:=36) (h:=54) p ne (by omega)
      (by omega : cs.length*36+54*1000000 < _) (by omega) (by decide) (by decide) cheap54
    have high : (55:ℝ) ≤ High₉ (2^36) (circuitValleys x cs) := by exact_mod_cast count
    have mix := (p5% reciprocal_by_count) (T:=2^36) (by decide) (by decide) floor
    rw [(p5% valley_len)] at mix
    apply small.not_ge
    apply (p7% cut118212940) hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow] at high
    norm_num
    linarith only [high,sz]
  have big : 171928773 ≤ circuitOdds cs := by
    by_contra! small
    have count := (p8% countCompleted) (B:=36) (h:=59) p ne (by omega)
      (by omega : cs.length*36+59*1750000 < _) (by omega) (by decide) (by decide) ar59
    have high : (60:ℝ) ≤ High₉ (2^36) (circuitValleys x cs) := by exact_mod_cast count
    have mix := (p5% reciprocal_by_count) (T:=2^36) (by decide) (by decide) floor
    rw [(p5% valley_len)] at mix
    apply small.not_ge
    apply (p7% cut171928773) hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow] at high
    norm_num
    linarith only [high,sz]

  have four : 397573379 ≤ circuitOdds cs := by
    by_contra! small
    have hu := (p8% countCompleted) (B:=49) (h:=55) p ne (by omega)
      (by omega : cs.length*49+55*3120000 < _) (by omega) (by decide) (by decide) (fun q l n b => (p8% linear49a) q l n b)
    have ht := (p8% countCompleted) (B:=36) (h:=60) p ne (by omega)
      (by omega : cs.length*36+60*2700000 < _) (by omega) (by decide) (by decide) ar60

    have med : (61:ℝ) ≤ High₉ (2^36) (circuitValleys x cs) := by exact_mod_cast ht
    have top : (56:ℝ) ≤ High₉ (2^49) (circuitValleys x cs) := by exact_mod_cast hu
    have mix := (p7% twiceDiscounted) (T:=2^36) (U:=2^49) (by decide) (by decide) (by decide)
      _ floor
    rw [(p5% valley_len)] at mix
    apply small.not_ge
    apply (p7% cut397573379) hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow] at med top
    norm_num
    linarith only [med,top,sz]
  exact four

/-- The 66-circuit exclusion from the finite low-valley inputs. -/
theorem sixty_six_of_valley_floor (floor : (p8% ValleyFloor) 4563410944)
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs≠[]) (size : cs.length≤66) : x=1 := by
  by_cases sm : cs.length≤65
  · exact sixty_five_circuit_exclusion p ne sm
  by_contra nx
  have len : cs.length=66 := by omega
  have f := floor p ne nx
  exact last66 p ne len (gateway66 p ne len f)
    (fun v hv => (by decide : 4≤4563410944).trans (f v hv)) (by decide : 3400≤1000000)
    (fun q l n => compactRow8 q l n) (fun q l n => compactRow3 q l n)
    (fun q l n => compactRow4 q l n) (fun q l n => compactRow5 q l n)
    (fun q l n => compactRow6 q l n) (fun q l n => compactRow7 q l n)
    (fun all49 => finishHistoric p ne (by omega) all49)

/-- The certified raw grid and finite low-valley rows exclude every size through 66. -/
theorem sixty_six_circuit_exclusion {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 66) : x=1 :=
  sixty_six_of_valley_floor (fun q nz nx => (p5% Descent.floor_of_hits) q nz nx raw_floor_4563410944)
    p ne size
end CircuitExclusion



open Collatz.Theory in
/-- Every nontrivial positive cycle has at least 190,537 odd steps per lap. -/
theorem odd_floor_all_lengths_190537 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (hx : x ≠ 1) : 190537 ≤ circuitOdds cs :=
  odd_floor_of_raw_two_pow_32 p ne hx (fun hz h => raw_floor_4563410944 hz
    (h.trans_le (by decide : 2^32 ≤ 4563410944)))

#print axioms four_circuit_cofactor_carry
#print axioms effective_four_height
#print axioms effective_four_overlap_growth
#print axioms pnt_four_overlap_growth
#print axioms effective_sustained_overlap
#print axioms pnt_sustained_overlap
#print axioms ghost_every_prefix_nonintegral
#print axioms ghost_displacement_nonintegral
#print axioms ghost_three_interior_separation
#print axioms four_quarter_mod_five_iff
#print axioms four_quarter_mod_five_obstruction
#print axioms cofinal_quarter_lifts_in_unit_interval
#print axioms no_integral_four_quarter_lift
#print axioms sixty_eight_of_valley_floor
#print axioms sixty_nine_of_valley_floor
#print axioms sixty_eight_of_raw
#print axioms sixty_nine_of_raw
#print axioms dyadic_stopping_sieve
#print axioms raw_floor_4563410944
#print axioms cyclic_phase_reciprocal
#print axioms circuit_phase_log_gap
#print axioms phase_mean_lower_bound
#print axioms odd_floor_of_raw_5317305095
#print axioms odd_floor_of_raw_5244783413
#print axioms odd_floor_of_raw_5208144696
#print axioms small_odd_step_clocks
#print axioms small_clock_prefix_anchor
#print axioms odd_floor_of_raw_two_pow_32
#print axioms seven_circuit_low_prefix
#print axioms eight_circuit_low_prefix
#print axioms sixty_five_circuit_exclusion
#print axioms sixty_six_of_valley_floor
#print axioms sixty_six_circuit_exclusion
#print axioms odd_floor_all_lengths_190537
end Collatz.Wave9A
