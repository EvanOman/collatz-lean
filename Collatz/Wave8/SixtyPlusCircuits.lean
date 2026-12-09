import Collatz.Wave7.FiftyPlusCircuits
import Collatz.Theory.ChebyshevAndSharpPade

/-!
# Wave 8A circuit exclusions

The final declarations prove raw convergence below 1,342,185,472, at least
79,335 odd steps at every nontrivial cycle length, and exclusion through
64 maximal circuits. Earlier sections prove the rotation ceilings, modular
families and finite certificates used in those conclusions.
-/

namespace Collatz.Wave8A

open Collatz.Theory
open Collatz.Wave7.FiftyPlusCircuits

-- BEGIN CLOSING EXCURSIONS
section ClosingExcursions
open Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability Collatz.Wave5A
open Collatz.Wave6.HighCircuitExclusions
set_option quotPrecheck false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

local elab "ex5% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.UnconditionalCircuits
      (`Collatz.Wave5A ++ n.getId.eraseMacroScopes))
local elab "ex6% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave6.HighCircuitExclusions
      (`Collatz.Wave6.HighCircuitExclusions ++ n.getId.eraseMacroScopes))
local elab "ex7% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave7.FiftyPlusCircuits
      (`Collatz.Wave7.FiftyPlusCircuits ++ n.getId.eraseMacroScopes))
local notation "Open₈" => (ex5% OpenBudget)

private def LinearArc (B n E : ℕ) : Prop :=
  ∀ {x y cs}, CircuitPath x cs y → x<2^B → 0<cs.length → cs.length ≤ n →
    circuitOdds cs ≤ B+(cs.length-1)*E

private theorem extendLinear {B n k C E F : ℕ} (prev : LinearArc B k E)
    (openPath : Open₈ B n C) (slopes : E ≤ F) (room : C ≤ B+k*F) : LinearArc B n F := by
  intro x y cs p low ne len
  by_cases short : cs.length ≤ k
  · exact (prev p low ne short).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ slopes) _)
  · exact (openPath p low len).trans <| room.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right F (by omega)) _)

private def closeD : ℕ := 3^32768
private def closeA : ℕ := Nat.powMod ((closeD+1)/2) 50000 closeD

private theorem closingCal : closeA*2^50000 ≡ 1 [MOD closeD] ∧
    (ex5% gapWalk) closeD (2^50049) closeA 11061 (closeD-1) := by decide +kernel

set_option exponentiation.threshold 100000 in
private theorem lastRise {x y : ℕ} {c : Circuit} (p : c.Fits y x)
    (cap : x<2^49) (hf : c.fall ≤ 553000000) : c.rise ≤ 32767 := by
  by_contra! hr
  obtain ⟨d,_,_,_,eq,_⟩ := p
  have div : closeD ∣ 2^c.fall*x+1 := eq ▸ dvd_mul_of_dvd_left (pow_dvd_pow 3 hr) d
  have md : 2^c.fall*x ≡ closeD-1 [MOD closeD] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [show closeD-1+1=closeD by exact Nat.sub_add_cancel (show 1 ≤ closeD from Nat.pow_pos (by decide : 0<3))]
    exact (Nat.modEq_zero_iff_dvd.mpr div).trans (by simp [Nat.ModEq])
  let j := c.fall/50000
  let r := c.fall%50000
  have jl : j<11061 := by dsimp [j]; omega
  have rl : r<50000 := Nat.mod_lt _ (by decide)
  have eq' : 50000*j+r=c.fall := Nat.div_add_mod ..
  have inv := closingCal.1.pow j
  have resid : 2^r*x ≡ (closeD-1)*closeA^j [MOD closeD] := by
    calc
      2^r*x ≡ (closeA*2^50000)^j*(2^r*x) [MOD closeD] := by simpa only [one_pow,one_mul] using (inv.mul_right (2^r*x)).symm
      _ = closeA^j*(2^c.fall*x) := by rw [mul_pow,←pow_mul,←eq',pow_add]; ring
      _ ≡ _ [MOD closeD] := by simpa only [Nat.mul_comm (closeD-1)] using md.mul_left (closeA^j)
  have lo := (ex5% gapWalk_spec) closingCal.2 jl
  have hi : 2^r*x < 2^50049 := by
    calc
      _ < 2^r*2^49 := Nat.mul_lt_mul_of_pos_left cap (by positivity)
      _ ≤ _ := by rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (not_lt_of_ge ((resid.symm ▸ lo).trans (Nat.mod_le ..))) hi

private theorem closingFloor {B x m : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ m) (big : 397573379 ≤ circuitOdds cs)
    (b49 : B ≤ 49) (full : Open₈ B m 553000000) (front : Open₈ B (m-1) 353000000) :
    ∀ v∈circuitValleys x cs, 2^B ≤ v := by
  intro v hv
  by_contra! low
  obtain ⟨a,b,rfl,ha,hb⟩ := (ex5% rotateAt) p hv
  have q := (ex5% joinPath) hb ha
  have co : circuitOdds (b++a) = circuitOdds (a++b) := by simp [circuitOdds,add_comm]
  have len : (b++a).length ≤ m := by simpa [add_comm] using size
  have nz : b++a ≠ [] := by simpa [and_comm] using ne
  have upper := full q low len
  have cmp := (q.eliahou_bounds nz (by decide : 0<1) ((ex5% allValleysPos) q)).2
  have steps : circuitSteps (b++a) ≤ 2*circuitOdds (b++a) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    simpa only [one_pow,Nat.mul_one,show 3*1+1=2^2 by decide,pow_mul] using cmp
  obtain ⟨t,c,y,split,init,last⟩ := (ex5% peelLast) q nz
  have shorter : t.length ≤ m-1 := by rw [split] at len; simp at len; omega
  have paid := front init low shorter
  have count := init.count_bounds.2
  have odds : circuitOdds (b++a) = circuitOdds t+c.rise := by rw [split]; simp [circuitOdds]
  have st : circuitSteps (b++a) = circuitSteps t+(c.rise+c.fall) := by rw [split]; simp [circuitSteps]
  have hf : c.fall ≤ 553000000 := by omega
  have lastSmall := lastRise last (low.trans_le (Nat.pow_le_pow_right (by decide) b49)) hf
  omega

private abbrev BoundedFalls (cs : List Circuit) := ∀ c∈cs, c.fall ≤ 553000000

private theorem closedFalls {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (bound : circuitOdds cs ≤ 553000000) : BoundedFalls cs := by
  have cmp := (p.eliahou_bounds ne (by decide : 0<1) ((ex5% allValleysPos) p)).2
  have st : circuitSteps cs ≤ 2*circuitOdds cs := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    simpa only [one_pow,Nat.mul_one,show 3*1+1=2^2 by decide,pow_mul] using cmp
  have parts (ds : List Circuit) : circuitSteps ds=circuitOdds ds+(ds.map Circuit.fall).sum := by
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      simp [circuitSteps,circuitOdds,add_assoc,add_left_comm] at ih ⊢
  intro c hc
  have elem := List.le_sum_of_mem (List.mem_map_of_mem (f:=Circuit.fall) hc)
  rw [parts] at st
  omega

private theorem stepsAtFour {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (floor : ∀ v∈circuitValleys x cs, 4 ≤ v) :
    4*circuitSteps cs ≤ 7*circuitOdds cs := by
  have cmp := (p.eliahou_bounds ne (by decide : 0<4) floor).2
  have h : (2:ℕ)^(circuitSteps cs+2*circuitOdds cs) ≤ 13^circuitOdds cs := by
    simpa only [pow_add,pow_mul, show (2:ℕ)^2=4 by decide, show (3:ℕ)*4+1=13 by decide] using cmp
  have hp : (2:ℕ)^((circuitSteps cs+2*circuitOdds cs)*4) ≤ 2^(15*circuitOdds cs) := calc
    _ = (2^(circuitSteps cs+2*circuitOdds cs))^4 := pow_mul _ _ _
    _ ≤ (13^circuitOdds cs)^4 := Nat.pow_le_pow_left h _
    _ = (13^4)^circuitOdds cs := by rw [←pow_mul, Nat.mul_comm (circuitOdds cs), pow_mul]
    _ ≤ (2^15)^circuitOdds cs := Nat.pow_le_pow_left (by decide) _
    _ = _ := (pow_mul _ _ _).symm
  have stBound := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hp
  omega

private theorem closedFallsAtFour {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (floor4 : ∀ v∈circuitValleys x cs, 4 ≤ v)
    (hK : 3*circuitOdds cs≤4*553000000) : BoundedFalls cs := by
  have st := stepsAtFour p ne floor4
  have parts (ds : List Circuit) : circuitSteps ds=circuitOdds ds+(ds.map Circuit.fall).sum := by
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      simp [circuitSteps,circuitOdds,add_assoc,add_left_comm] at ih ⊢
  intro c hc
  have elem := List.le_sum_of_mem (List.mem_map_of_mem (f:=Circuit.fall) hc)
  rw [parts] at st
  omega

private abbrev FrontCharge (B h E : ℕ) := ∀ {u v : ℕ} {ds : List Circuit},
  CircuitPath u ds v → u<2^B → 0<ds.length → ds.length≤h →
    circuitOdds ds+32767 ≤ B+ds.length*E

private theorem endLinear {B h E x y : ℕ} {ds : List Circuit} (b49 : B ≤ 49)
    (pay : FrontCharge B h E)
    (p : CircuitPath x ds y) (low : x<2^B) (terminal : y<2^B)
    (safe : BoundedFalls ds) (ne : 0<ds.length) (len : ds.length ≤ h+1) :
    circuitOdds ds ≤ B+(ds.length-1)*E := by
  obtain ⟨t,c,v,rfl,front,last⟩ := (ex5% peelLast) p (List.length_pos_iff.mp ne)
  by_cases empty : t=[]
  · subst t
    have base := (ex5% tail_budget) B 1 1
      (fun _ hj => (ex6% weight_at_most) hj (by decide)) p low (by simp)
    simpa using base
  have hp := pay front low (List.length_pos_iff.mpr empty) (by simpa using len)
  have fin := lastRise last (terminal.trans_le (Nat.pow_le_pow_right (by decide) b49))
    (safe c (by simp))
  have odd : circuitOdds (t++[c])=circuitOdds t+c.rise := by simp [circuitOdds]
  simp only [odd,List.length_append,List.length_singleton,Nat.add_sub_cancel]
  omega

private theorem endExcursions {B E h x z : ℕ} {cs : List Circuit} (p : CircuitPath x cs z)
    (start : x<2^B) (finish : z<2^B) (safe : BoundedFalls cs)
    (few : (ex5% highCount) (2^B) (circuitValleys x cs) ≤ h)
    (b49 : B ≤ 49) (pay : FrontCharge B h E) :
    circuitOdds cs ≤ cs.length*B+(ex5% highCount) (2^B) (circuitValleys x cs)*E := by
  suffices go : ∀ n {u v : ℕ} {ds : List Circuit}, ds.length ≤ n → CircuitPath u ds v →
      u<2^B → v<2^B → BoundedFalls ds → (ex5% highCount) (2^B) (circuitValleys u ds) ≤ h →
      circuitOdds ds ≤ ds.length*B+(ex5% highCount) (2^B) (circuitValleys u ds)*E from
    go cs.length le_rfl p start finish safe few
  intro n
  induction n with
  | zero =>
    intro u v ds depth path low last bound count
    cases ds with
    | nil => exact Nat.zero_le _
    | cons => simp at depth
  | succ n ih =>
    intro u v ds depth path low final bound few
    cases path with
    | nil => exact Nat.zero_le _
    | @cons x y z c cs f tail =>
      obtain ⟨a,b,v,e,front,rest,last,cnt⟩ := (ex6% split_highs) (T:=2^B) tail
      have count : (ex5% highCount) (2^B) (circuitValleys u (c::cs)) =
          a.length+(ex5% highCount) (2^B) (circuitValleys v b) := by
        change (if 2^B ≤ u then 1 else 0) + (ex5% highCount) (2^B) (circuitValleys (c.next u) cs)=_
        rw [f.next_eq,ite_eq_right (by omega),Nat.zero_add,cnt]
      have vlow : v<2^B := by
        rcases last with rfl | l
        · cases rest; exact final
        · exact l
      have init := endLinear b49 pay (CircuitPath.cons f front) low vlow
        (fun i mem => bound i (by rw [e]; simpa [List.mem_append,or_assoc] using
          (show i=c ∨ i∈a ∨ i∈b from (List.mem_cons.mp mem).elim Or.inl (fun h => Or.inr (Or.inl h)))))
        (by simp) (by rw [count] at few; simp; omega)
      have next := ih (by simp only [List.length_cons,e,List.length_append] at depth; omega)
        rest vlow final (fun i mem => bound i (by simp [e,mem])) (by omega)
      rw [count]
      simp only [e,List.length_cons,List.length_append,Nat.succ_mul,Nat.add_mul]
      simp only [List.length_cons,Nat.add_sub_cancel] at init
      simp only [circuitOdds,List.map_cons,List.sum_cons,List.map_append,List.sum_append] at init next ⊢
      omega

private theorem countCompletedCapped {B E h x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (long : h+1 ≤ cs.length) (charge : cs.length*B+h*E < circuitOdds cs)
    (safe : BoundedFalls cs) (b49 : B ≤ 49) (pay : FrontCharge B h E) :
    h+1 ≤ (ex5% highCount) (2^B) (circuitValleys x cs) := by
  by_cases all : ∀ v∈circuitValleys x cs, 2^B ≤ v
  · have aux (vs : List ℕ) (hv : ∀ v∈vs, 2^B ≤ v) :
        (ex5% highCount) (2^B) vs=vs.length := by
      induction vs with
      | nil => rfl
      | cons v vs ih =>
        change (if 2^B ≤ v then 1 else 0)+(ex5% highCount) (2^B) vs=vs.length+1
        rw [ite_eq_left (hv v (by simp)),ih (fun w hw => hv w (by simp [hw]))]; omega
    rw [aux _ all,(ex5% valley_len)]; exact long
  push Not at all
  obtain ⟨v,mem,low⟩ := all
  obtain ⟨a,b,rfl,pa,pb⟩ := (ex5% rotateAt) p mem
  have q := (ex5% joinPath) pb pa
  have eq : (ex5% highCount) (2^B) (circuitValleys x (a++b)) =
      (ex5% highCount) (2^B) (circuitValleys v (b++a)) := by
    rw [(ex7% valleysAppend) pa,(ex7% valleysAppend) pb,(ex7% highAppend),(ex7% highAppend),Nat.add_comm]
  rw [eq]
  by_contra! few
  have eo : circuitOdds (b++a)=circuitOdds (a++b) := by simp [circuitOdds,add_comm]
  have el : (b++a).length=(a++b).length := by simp [add_comm]
  have sf : BoundedFalls (b++a) := by
    intro c hc
    exact safe c (by simpa only [List.mem_append,or_comm] using hc)
  have e := endExcursions q low low sf (show (ex5% highCount) (2^B) _ ≤ h by omega) b49 pay
  rw [eo,el] at e
  exact (not_le_of_gt charge) (e.trans (Nat.add_le_add_left (Nat.mul_le_mul_right E (by omega)) _))

private theorem countCompleted {B E h x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (long : h+1 ≤ cs.length) (charge : cs.length*B+h*E < circuitOdds cs)
    (bound : circuitOdds cs ≤ 553000000) (b49 : B ≤ 49) (reserve : 32767 ≤ E) (arc : LinearArc B h E) :
    h+1 ≤ (ex5% highCount) (2^B) (circuitValleys x cs) := by
  apply countCompletedCapped p ne long charge (closedFalls p ne bound) b49
  intro u v ds q low nz len
  have hp := arc q low nz len
  have e := congrArg (·*E) (show ds.length-1+1=ds.length by omega)
  simp only [Nat.add_mul,one_mul] at e
  omega

private abbrev highAt := (ex5% highCount)

private theorem allHighCount {T : ℕ} {vs : List ℕ} (all : ∀ v∈vs, T ≤ v) :
    highAt T vs=vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change (if T ≤ v then 1 else 0)+highAt T vs=vs.length+1
    rw [ite_eq_left (all v (by simp)),ih (fun w hw => all w (by simp [hw]))]; omega

end ClosingExcursions
-- END CLOSING EXCURSIONS

-- BEGIN GHOST
section ThirdCutFamilies

/-- The obstruction computed from forward and return arcs over a residue ring. -/
def ThirdCutResidue {R : Type*} [CommRing R] (f g : CutArc R) : Prop :=
  f.d * g.d - f.a * g.a = 0 ∧ 3 * ((g.d - g.a) * f.b + (f.a - f.d) * g.b) ≠ 0

/-- Each quarter of the original convergent word depends on its length modulo 18 at 19. -/
def quarter19 (q : ℕ) (edit : Bool) : CutArc (ZMod 19) :=
  CutArc.quarter 13 15 2 6 (q % 18) edit

/-- At 23 all four bases have order 11. -/
def quarter23 (q : ℕ) (edit : Bool) : CutArc (ZMod 23) :=
  CutArc.quarter 4 18 4 18 (q % 11) edit

/-- Reduce all three denominator-cleared coefficients together. -/
def castArc (p : ℕ) (f : CutArc ℤ) : CutArc (ZMod p) := ⟨f.a, f.b, f.d⟩

private theorem castArc_then (p : ℕ) (f g : CutArc ℤ) :
    castArc p (f.thenArc g) = (castArc p f).thenArc (castArc p g) := by
  simp [castArc, CutArc.thenArc]

private theorem periodicPower {R : Type*} [Monoid R] {x : R} {P : ℕ}
    (h : x^P = 1) (n : ℕ) : x^n = x^(n % P) := by
  calc
    x^n = x^(n%P+P*(n/P)) := congrArg (x^·) (Nat.mod_add_div ..).symm
    _ = _ := by rw [pow_add, pow_mul, h, one_pow, mul_one]

private theorem reduceGhostQuarter (k s l q : ℕ) (edit : Bool) (p P T : ℕ)
    (A B C D : ZMod p)
    (p3 : (3 : ZMod p)^P = 1) (p2 : (2 : ZMod p)^P = 1) (p4 : (4 : ZMod p)^P = 1)
    (hA : (3 : ZMod p)^(k%P) = A) (hB : (2 : ZMod p)^(s%P) = B)
    (hC : (3 : ZMod p)^(l%P) = C) (hD : (4 : ZMod p)^(l%P) = D)
    (tA : A^T = 1) (tB : B^T = 1) (tC : C^T = 1) (tD : D^T = 1) :
    castArc p (CutArc.quarter (3^k) (2^s) (3^l) (4^l) q edit) =
      CutArc.quarter A B C D (q%T) edit := by
  have transfer : castArc p (CutArc.quarter (3^k) (2^s) (3^l) (4^l) q edit) =
      CutArc.quarter ((3 : ZMod p)^k) (2^s) (3^l) (4^l) q edit := by
    cases edit <;> simp [castArc, CutArc.quarter]
  rw [transfer, periodicPower p3 k, periodicPower p2 s, periodicPower p3 l,
    periodicPower p4 l, hA, hB, hC, hD]
  simp only [CutArc.quarter, periodicPower tA q, periodicPower tB q,
    periodicPower tC q, periodicPower tD q]

private theorem ghostQuarter19 (q : ℕ) (edit : Bool) :
    castArc 19 (ghostQuarter q edit) = quarter19 q edit := by
  unfold ghostQuarter quarter19
  apply reduceGhostQuarter (P := 18) <;> decide +kernel

private theorem ghostQuarter23 (q : ℕ) (edit : Bool) :
    castArc 23 (ghostQuarter q edit) = quarter23 q edit := by
  unfold ghostQuarter quarter23
  apply reduceGhostQuarter (P := 22) <;> decide +kernel

/-- A common triple of integer representatives for the two displacements. -/
def RepresentsCuts (s : ℤ) (u v w : ℚ) : Prop :=
  ∃ U V W : ℤ, 3*v+s-4*u = ((3*V+s-4*U : ℤ) : ℚ) ∧
    3*w+s-4*u = ((3*W+s-4*U : ℤ) : ℚ)

private theorem noIntegerCuts {p : ℕ} {f g : CutArc ℤ} {u v w : ℚ}
    (forward : f.Fits v w) (back : g.Fits w v)
    (res : ThirdCutResidue (castArc p f) (castArc p g)) (s : ℤ) :
    ¬ RepresentsCuts s u v w := by
  apply three_boundary_obstruction forward back (p := p) (sign := s)
  · simpa [castArc] using res.1
  · simpa [castArc] using res.2

/-- Any residue tuple passing the mod-19 test rejects all its lifts. The third
quarter is the forward arc. Each edit bit can be chosen independently. -/
theorem third_cut_family19 {a b c d : ℕ} {i j k l : Bool} {x u v w y : ℚ}
    (one : (ghostQuarter a i).Fits x y) (two : (ghostQuarter b j).Fits y v)
    (three : (ghostQuarter c k).Fits v w) (four : (ghostQuarter d l).Fits w x)
    (test : ThirdCutResidue (quarter19 c k)
      (((quarter19 d l).thenArc (quarter19 a i)).thenArc (quarter19 b j))) (s : ℤ) :
    ¬ RepresentsCuts s u v w := by
  apply noIntegerCuts (p := 19) three (CutArc.fits_then (CutArc.fits_then four one) two) _ s
  simpa only [castArc_then, ghostQuarter19] using test

/-- The analogous mod-23 family uses the second quarter as the forward arc. -/
theorem third_cut_family23 {a b c d : ℕ} {i j k l : Bool} {x u v w y : ℚ}
    (one : (ghostQuarter a i).Fits x v) (two : (ghostQuarter b j).Fits v w)
    (three : (ghostQuarter c k).Fits w y) (four : (ghostQuarter d l).Fits y x)
    (test : ThirdCutResidue (quarter23 b j)
      (((quarter23 c k).thenArc (quarter23 d l)).thenArc (quarter23 a i))) (s : ℤ) :
    ¬ RepresentsCuts s u v w := by
  apply noIntegerCuts (p := 23) two (CutArc.fits_then (CutArc.fits_then three four) one) _ s
  simpa only [castArc_then, ghostQuarter23] using test

/-- Four independent residue constraints lift the first Wave 7A fixture. -/
theorem third_cut_lifts19 {a b c d : ℕ} {x u v w y : ℚ}
    (ha : a%18=1) (hb : b%18=2) (hc : c%18=1) (hd : d%18=2)
    (one : (ghostQuarter a true).Fits x y) (two : (ghostQuarter b false).Fits y v)
    (three : (ghostQuarter c true).Fits v w) (four : (ghostQuarter d false).Fits w x) :
    ¬ RepresentsCuts 1 u v w := by
  apply third_cut_family19 one two three four _ 1
  simp only [ThirdCutResidue, quarter19, ha, hb, hc, hd]
  decide +kernel

/-- Four independent residue constraints lift the second fixture, including
every (14,1,1,39) shift by multiples of 11. -/
theorem third_cut_lifts23 {a b c d : ℕ} {x u v w y : ℚ}
    (ha : a%11=3) (hb : b%11=1) (hc : c%11=1) (hd : d%11=6)
    (one : (ghostQuarter a true).Fits x v) (two : (ghostQuarter b true).Fits v w)
    (three : (ghostQuarter c false).Fits w y) (four : (ghostQuarter d false).Fits y x) :
    ¬ RepresentsCuts 1 u v w := by
  apply third_cut_family23 one two three four _ 1
  simp only [ThirdCutResidue, quarter23, ha, hb, hc, hd]
  decide +kernel

/-- Every exact repetition in the mod-19 family also preserves the zero
displacement at the old opposite boundary. -/
theorem repeated_zero_family {a b : ℕ} {u x y v w : ℚ}
    (ha : a%18=1) (hb : b%18=2) (anchor : 4*u=3*x+1)
    (one : (ghostQuarter a true).Fits x y) (two : (ghostQuarter b false).Fits y v)
    (three : (ghostQuarter a true).Fits v w) (four : (ghostQuarter b false).Fits w x) :
    3*v+1-4*u=0 ∧ ¬ RepresentsCuts 1 u v w := by
  refine ⟨?_, third_cut_lifts19 ha hb ha hb one two three four⟩
  let f := (ghostQuarter a true).thenArc (ghostQuarter b false)
  have h₁ : (f.d : ℚ)*v = f.a*x+f.b := CutArc.fits_then one two
  have h₂ : (f.d : ℚ)*x = f.a*v+f.b := CutArc.fits_then three four
  have hsum : 0 < (f.d : ℚ) + f.a := by
    dsimp only [f,CutArc.thenArc,ghostQuarter,CutArc.quarter]
    positivity
  have rel : ((f.d : ℚ)+f.a)*(v-x) = 0 := by linear_combination h₁ - h₂
  have coincide := (mul_eq_zero.mp rel).resolve_left hsum.ne'
  linarith

/-- The same test retains every integer signed itinerary at every pair of
cuts, including cyclic rotations and coincident cuts. -/
theorem signed_family_control {p : ℕ} {f g : CutArc ℤ} (U V W : ℤ)
    (forward : f.Fits V W) (back : g.Fits W V) :
    RepresentsCuts (-1) U V W ∧ ¬ ThirdCutResidue (castArc p f) (castArc p g) := by
  refine ⟨⟨U, V, W, by push_cast; ring, by push_cast; ring⟩, ?_⟩
  intro res
  exact noIntegerCuts (u := (U : ℚ)) forward back res (-1)
    ⟨U, V, W, by push_cast; ring, by push_cast; ring⟩

private theorem rationalLap (f g h k : CutArc ℤ)
    (df : f.d ≠ 0) (dg : g.d ≠ 0) (dh : h.d ≠ 0) (dk : k.d ≠ 0)
    (different : let m := ((f.thenArc g).thenArc h).thenArc k; m.d ≠ m.a) :
    ∃ x y z w : ℚ, f.Fits x y ∧ g.Fits y z ∧ h.Fits z w ∧ k.Fits w x := by
  let m := ((f.thenArc g).thenArc h).thenArc k
  have den : (m.d : ℚ) - m.a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast different)
  let x : ℚ := m.b / ((m.d : ℚ) - m.a)
  have fixed : m.Fits x x := by unfold CutArc.Fits x; field_simp; ring
  let eval (f : CutArc ℤ) (u : ℚ) := ((f.a : ℚ)*u+f.b)/f.d
  have edge (f : CutArc ℤ) (u : ℚ) (nz : f.d ≠ 0) : f.Fits u (eval f u) := by
    unfold CutArc.Fits eval
    field_simp
  let y := eval f x
  let z := eval g y
  let w := eval h z
  have A : f.Fits x y := edge f x df
  have B : g.Fits y z := edge g y dg
  have C : h.Fits z w := edge h z dh
  have D := edge k w dk
  have lap : m.Fits x (eval k w) := CutArc.fits_then (CutArc.fits_then (CutArc.fits_then A B) C) D
  have nz : (m.d : ℚ) ≠ 0 := by
    exact_mod_cast mul_ne_zero dk (mul_ne_zero dh (mul_ne_zero dg df))
  exact ⟨x,y,z,w,A,B,C,mul_left_cancel₀ nz (lap.trans fixed.symm) ▸ D⟩

private theorem quarterLapDistinct (k s l a b c d : ℕ) (i j m n : Bool)
    (hs : 0 < s) (ht : 0 < a+b+c+d) :
    let Q := CutArc.quarter ((3 : ℤ)^k) (2^s) (3^l) (4^l)
    let lap := ((((Q a i).thenArc (Q b j)).thenArc (Q c m)).thenArc (Q d n))
    lap.d ≠ lap.a := by
  dsimp only [CutArc.thenArc, CutArc.quarter]
  intro eq
  let H := (4 : ℤ)^l
  let scale := (9 : ℤ)^4 * H^(a+b+c+d)
  have hn : scale ≠ 0 := by dsimp [scale,H]; positivity
  have hprod : scale*((2 : ℤ)^s)^(a+b+c+d) = scale*((3 : ℤ)^k)^(a+b+c+d) := by
    dsimp [scale,H]
    simp only [pow_add]
    linear_combination eq
  have hmod := congrArg (fun z : ℤ => (z : ZMod 2)) (mul_left_cancel₀ hn hprod)
  simp [Int.cast_pow, hs.ne', show (2 : ZMod 2) = 0 by decide,
    show (3 : ZMod 2) = 1 by decide] at hmod
  omega

/-- Every nonempty four-quarter word of these forms has an actual rational
lap. Its unscaled total slope is an odd power product over an even one. -/
theorem family_laps_exist (a b c d : ℕ) (i j k l : Bool) (ht : 0 < a+b+c+d) :
    ∃ x y z w : ℚ, (ghostQuarter a i).Fits x y ∧ (ghostQuarter b j).Fits y z ∧
      (ghostQuarter c k).Fits z w ∧ (ghostQuarter d l).Fits w x := by
  have nz (q : ℕ) (e : Bool) : (ghostQuarter q e).d ≠ 0 := by
    dsimp only [ghostQuarter,CutArc.quarter]
    positivity
  apply rationalLap _ _ _ _ (nz _ _) (nz _ _) (nz _ _) (nz _ _)
  unfold ghostQuarter
  exact quarterLapDistinct _ _ _ a b c d i j k l (by decide) ht

end ThirdCutFamilies

/-- Rescale any block of consecutive odd steps to exact multiplicative phases.
The common upper factor accounts for every affine correction in the block. -/
theorem rescale_odd_phase_block (n : ℕ) (x : ℕ → ℚ) (s : ℕ → ℕ) (F : ℚ)
    (pos : 0 < F) (floor : ∀ j ≤ n, F ≤ x j)
    (step : ∀ j < n, (2 : ℚ)^(s j) * x (j+1) = 3*x j+1) :
    ∃ y : ℕ → ℚ, (∀ j ≤ n, x j ≤ y j ∧ y j ≤ x j*(1+1/(3*F))^n) ∧
      ∀ j < n, (2 : ℚ)^(s j) * y (j+1) = 3*y j := by
  let e (i : ℕ) := 1+1/(3*x i)
  let scale (j : ℕ) := ∏ i ∈ Finset.Ico j n, e i
  have xp (i : ℕ) (h : i ≤ n) := pos.trans_le (floor i h)
  have e_one (i : ℕ) (h : i ≤ n) : 1 ≤ e i := by
    dsimp [e]
    have := xp i h
    exact le_add_of_nonneg_right (by positivity)
  have e_upper (i : ℕ) (h : i ≤ n) : e i ≤ 1+1/(3*F) := by
    dsimp [e]
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [floor i h])
  refine ⟨fun j => x j * scale j, ?_, ?_⟩
  · intro j hj
    have low : 1 ≤ scale j := Finset.one_le_prod₀ fun i hi =>
      e_one i (Finset.mem_Ico.mp hi).2.le
    have high : scale j ≤ (1+1/(3*F))^n := calc
      scale j ≤ ∏ _i ∈ Finset.Ico j n, (1+1/(3*F)) := Finset.prod_le_prod₀
        (fun i hi => (zero_le_one.trans (e_one i (Finset.mem_Ico.mp hi).2.le)))
        (fun i hi => e_upper i (Finset.mem_Ico.mp hi).2.le)
      _ = (1+1/(3*F))^(n-j) := by rw [Finset.prod_const,Nat.card_Ico]
      _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity))
        (Nat.sub_le _ _)
    exact ⟨le_mul_of_one_le_right (xp j hj).le low, mul_le_mul_of_nonneg_left high (xp j hj).le⟩
  · intro j hj
    change (2 : ℚ)^(s j) * (x (j+1) * scale (j+1)) = 3 * (x j * scale j)
    have eq : scale j = e j * scale (j+1) := Finset.prod_eq_prod_Ico_succ_bot hj _
    have hx := (xp j hj.le).ne'
    rw [← mul_assoc,step j hj,eq]
    dsimp only [e]
    field_simp

/-- The reciprocal of the representative of (3^{j-i}) in the dyadic interval [1,2). -/
def phaseWeight (i j : ℕ) : ℚ :=
  if i ≤ j then
    let v : ℕ := 3^(j-i)
    (2 : ℚ)^v.log2 / v
  else
    let v : ℕ := 3^(i-j)
    (v : ℚ) / (2 : ℚ)^(v.log2+1)

def phaseMean36 (i : ℕ) : ℚ := ((List.range 36).map (phaseWeight i)).sum / 36

/-- The worst anchor is attained at 11, including both endpoints of the 36-term window. -/
theorem phase_mean_36_exact :
    (∀ i : Fin 36, phaseMean36 i ≤ 1963999721309783479/2665339502805909504) ∧
    phaseMean36 11 = 1963999721309783479/2665339502805909504 := by decide +kernel
-- END GHOST

section SparsePrefix

set_option quotPrecheck false

open Collatz.Wave4.CycleArcStability
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

local elab "prefix5% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.UnconditionalCircuits
      (`Collatz.Wave5A ++ n.getId.eraseMacroScopes))
local elab "prefix6% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave6.HighCircuitExclusions
      (`Collatz.Wave6.HighCircuitExclusions ++ n.getId.eraseMacroScopes))

private theorem pairEnd {x z : ℕ} {cs : List Circuit} (p : CircuitPath x cs z)
    (len : cs.length = 2) (low : x < 2^49) : circuitOdds cs ≤ 61 ∧ z < 2^84 := by
  obtain ⟨a,b,rfl⟩ : ∃ a b : Circuit, cs=[a,b] := by
    cases cs with
    | nil => simp at len
    | cons a cs =>
      cases cs with
      | nil => simp at len
      | cons b cs => simpa using (show cs = [] from List.length_eq_zero_iff.mp (by simpa using len))
  cases p with | cons f p =>
    cases p with | cons g p =>
      cases p
      have rises := (prefix5% row49) f g low
      have cap := (prefix5% pair_fraction) f g rises
      have h := cap.trans (Nat.mul_le_mul_left (4*3^61) low)
      have h' := h.trans (by decide : 4*3^61*2^49 ≤ 9*2^61*2^84)
      exact ⟨by simpa [circuitOdds] using rises, Nat.le_of_mul_le_mul_left h' (by decide)⟩

private theorem liftEdge {x y : ℕ} {c : Circuit} (fit : c.Fits x y) (u q : ℕ) :
    c.Fits (x+2^(c.rise+c.fall+1)*u*q) (y+2*3^c.rise*u*q) := by
  obtain ⟨a, hr, hf, hx, hy, odd⟩ := fit
  refine ⟨a+2^c.fall*2*u*q,hr,hf,?_,?_,?_⟩
  · rw [show x + 2^(c.rise+c.fall+1)*u*q + 1 = x+1 + 2^(c.rise+c.fall+1)*u*q by omega,hx]
    simp only [pow_add,pow_one]
    ring
  · rw [Nat.mul_add,Nat.mul_add]
    rw [show 2^c.fall*y+2^c.fall*(2*3^c.rise*u*q)+1 =
         (2^c.fall*y+1)+2^c.fall*(2*3^c.rise*u*q) by omega,hy]
    ring
  · simp [mul_assoc,Nat.add_mod,odd]

private theorem riseCap {x y v d q k : ℕ} {c : Circuit} (fit : c.Fits x y)
    (eq : x = v+d*q) (hd : 2^(k+1) ∣ d) (hv : ¬2^(k+1) ∣ v+1) : c.rise ≤ k := by
  by_contra! h
  have dx : 2^(k+1) ∣ x+1 := fit.choose_spec.2.2.1 ▸
    dvd_mul_of_dvd_left (pow_dvd_pow 2 h) _
  have dd := dvd_mul_of_dvd_left hd q
  apply hv
  rw [eq,show v+d*q+1=(v+1)+d*q by omega] at dx
  exact (Nat.dvd_add_iff_left dd).2 dx

private theorem riseFraction {x y k : ℕ} {c : Circuit} (fit : c.Fits x y) (h : c.rise ≤ k) :
    3*2^k*(y+1) ≤ 2*3^k*(x+1) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  have base := (prefix5% one_fraction) fit
  have lift := Nat.mul_le_mul base (Nat.pow_le_pow_left (by decide : 2 ≤ 3) u)
  simpa only [pow_add,mul_assoc,mul_left_comm,mul_comm] using lift

private def liveStride (e stride : ℕ) := if e=0 then 0 else stride

/-- The isolated low bit is a power of two. Its residue at 163 indexes this
byte table. Every proposed circuit is verified by exact factorization. -/
private def lowExponent (v : ℕ) : ℕ :=
  let table :=
    110936657300104122607488078898614058708404294876163137535473866820231109536615574210406678975858332644500102542469841201442695190079575704653460482616705024679032128735095575144963435245708349687068857256268992822609225428423457756446005625597351645693055414470449075977189309276484482124787190820858394207711175539825653689827367242291002432237438324263486074371928727531764370500861684678656
  (table >>> (8*((v-(v &&& (v-1)))%163))) &&& 255

private def packetEdge (v : ℕ) : Circuit :=
  let k := lowExponent (v+1)
  ⟨k,lowExponent (3^k*((v+1) >>> k)-1)⟩

private abbrev PrefixMemo := ℕ → ℕ → ℕ → Bool
private abbrev MemoSound (memo : PrefixMemo) : Prop := ∀ {n top cost x y : ℕ} {cs : List Circuit},
    memo n top cost = true → x ≤ top → CircuitPath x cs y → cs.length=n →
      cost+circuitOdds cs ≤ 150 ∧ y<2^84

private def saved (memo : PrefixMemo) (n top cost : ℕ) : Bool :=
  decide (n=0 ∧ top<2^84 ∧ cost≤150) || memo n top cost ||
    decide (n=2 ∧ top<2^49 ∧ cost+61≤150)

private theorem saved_sound {memo : PrefixMemo} (h : MemoSound memo) : MemoSound (saved memo) := by
  intro n top cost x y cs hit cap p len
  simp only [saved,Bool.or_eq_true,decide_eq_true_eq] at hit
  rcases hit with (⟨rfl,lo,room⟩ | saved) | ⟨rfl,lo,room⟩
  · obtain rfl := List.length_eq_zero_iff.mp len
    cases p
    exact ⟨by simpa [circuitOdds] using room,cap.trans_lt lo⟩
  · exact h saved cap p len
  · have z := pairEnd p len (cap.trans_lt lo)
    exact ⟨by omega,z.2⟩

private def invWord (a n : ℕ) : ℕ :=
  let step := fun z => (z*(2+n-(a*z)%n))%n
  step (step (step (step (step (step 1)))))

private def witnessQ (v d n : ℕ) : ℕ :=
  let t := d-(d &&& (d-1))
  if t=0 ∨ ¬t ∣ v+1 then 0 else
    (n-(((v+1)/t)*invWord (d/t) n)%n)%n

private def excludesLarger (v d n k r : ℕ) : Bool :=
  let t := d-(d &&& (d-1))
  let A := d/t
  let B := (v+1)/t
  decide (¬2^(k+1) ∣ v+1+d*r) &&
    (decide (2^(k+1) ∣ d ∧ r=0) ||
      decide (0<t ∧ t*A=d ∧ t*B=v+1 ∧ t*n ∣ 2^(k+1) ∧
        n.gcd A=1 ∧ r<n ∧ n ∣ B+A*r))

private theorem excludesLarger_sound {v d n k r q x y : ℕ} {c : Circuit}
    (ok : excludesLarger v d n k r) (fit : c.Fits x y) (hx : x=v+d*q) (hq : q<n) :
    c.rise ≤ k := by
  simp only [excludesLarger,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨miss,cheap|full⟩ := ok
  · rcases cheap with ⟨hd,rfl⟩
    exact riseCap fit hx hd (by simpa using miss)
  · let t := d-(d &&& (d-1))
    let A := d/t
    let B := (v+1)/t
    obtain ⟨ht,hd,hb,per,cop,hr,root⟩ :
        0<t ∧ t*A=d ∧ t*B=v+1 ∧ t*n ∣ 2^(k+1) ∧ n.gcd A=1 ∧ r<n ∧ n∣B+A*r := full
    by_contra! big
    have hxpow : 2^(k+1) ∣ x+1 := fit.choose_spec.2.2.1 ▸
      dvd_mul_of_dvd_left (pow_dvd_pow 2 big) _
    have heq : x+1=t*(B+A*q) := by
      rw [hx,Nat.mul_add,←Nat.mul_assoc,hb,hd]; omega
    have hdiv := per.trans hxpow
    rw [heq] at hdiv
    have modq := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mul_dvd_mul_left ht hdiv)
    have modr := Nat.modEq_zero_iff_dvd.mpr root
    have congr := Nat.ModEq.cancel_left_of_coprime cop ((modq.trans modr.symm).add_left_cancel' B)
    change q%n=r%n at congr
    rw [Nat.mod_eq_of_lt hq,Nat.mod_eq_of_lt hr] at congr
    apply miss
    rwa [←congr,show v+1+d*q=x+1 by omega]

private theorem nextUpper {x y k top : ℕ} {c : Circuit} (f : c.Fits x y) (hk : c.rise≤k)
    (cap : x≤top) : y ≤ (3^k*(top+1)-1)/2^(k+1) := by
  obtain ⟨a,hr,hf,hx,hy,_⟩ := f
  have base : 2^(c.rise+1)*y+1 ≤ 3^c.rise*(x+1) := by
    have lower := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<2) hf)
    have p : 0 < (2:ℕ)^c.rise := by positivity
    calc
      _ ≤ 2^c.rise*(2*y+1) := by
        rw [pow_succ,Nat.mul_add,mul_one,←Nat.mul_assoc]; omega
      _ ≤ 2^c.rise*(2^c.fall*y+1) := Nat.mul_le_mul_left _ (by simpa using Nat.add_le_add_right lower 1)
      _ = _ := by rw [hy,hx]; ring
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  have scaled := Nat.mul_le_mul base (Nat.pow_le_pow_left (by decide : 2≤3) j)
  rw [Nat.add_mul] at scaled
  have hp : 0 < (2:ℕ)^j := by positivity
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  have bound : 2^(c.rise+j+1)*y+2^j ≤ 3^(c.rise+j)*(x+1) := by
    simpa only [pow_add,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using scaled
  have grow := Nat.mul_le_mul_left (3^(c.rise+j)) (Nat.add_le_add_right cap 1)
  rw [Nat.mul_comm y]; omega

private abbrev PrefixCap (b m k : ℕ) : Prop := ∀ {x y : ℕ} {cs : List Circuit},
    CircuitPath x cs y → x<2^b → cs.length=m → circuitOdds cs≤k ∧ y<2^84

private theorem one53 : PrefixCap 53 1 53 := by
  intro x y cs p low len
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp len
  cases p with | cons f tail =>
    cases tail
    have hpos : 0 < f.choose := by
      by_contra! z
      have := f.choose_spec.2.2.1
      simp [Nat.eq_zero_of_le_zero z] at this
    have hr : a.rise ≤ 53 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.le_mul_of_pos_right _ hpos).trans (f.choose_spec.2.2.1 ▸ low))
    have H := (riseFraction f hr).trans
      ((Nat.mul_le_mul_left (2*3^53) low).trans (by decide : 2*3^53*2^53 ≤ 3*2^53*2^84))
    exact ⟨by simpa [circuitOdds] using hr,Nat.le_of_mul_le_mul_left H (by decide)⟩

private def addCap (memo : PrefixMemo) (b m k : ℕ) : PrefixMemo := fun n top cost =>
  decide (n=m ∧ top<2^b ∧ cost+k≤150) || memo n top cost

private theorem addCap_sound {memo : PrefixMemo} (known : MemoSound memo) {b m k : ℕ}
    (hcap : PrefixCap b m k) : MemoSound (addCap memo b m k) := by
  intro n top cost x y cs pass bound path len
  simp only [addCap,Bool.or_eq_true] at pass
  rcases pass with hit|old
  · obtain ⟨rfl,hx,room⟩ := of_decide_eq_true hit
    have h := hcap path (bound.trans_lt hx) len
    exact ⟨by omega,h.2⟩
  · exact known old bound path len

private def baseMemo : PrefixMemo := addCap (fun _ _ _ => false) 53 1 53
private theorem baseMemo_sound : MemoSound baseMemo :=
  addCap_sound (fun h => by contradiction) one53

private abbrev PacketBound (n v d e cost : ℕ) : Prop :=
  ∀ {q y : ℕ} {cs : List Circuit}, q<2^e → CircuitPath (v+d*q) cs y → cs.length=n →
    cost+circuitOdds cs≤150 ∧ y<2^84

private theorem splitPacket {n v d e cost : ℕ} (left : PacketBound n v (2*d) e cost)
    (right : PacketBound n (v+d) (2*d) e cost) : PacketBound n v d (e+1) cost := by
  intro q y cs h p len
  have sm : q/2<2^e := by rw [pow_succ] at h; omega
  have rem := Nat.mod_add_div q 2
  by_cases b : q%2=0
  · have addr : v+2*d*(q/2)=v+d*q := by
      calc
        _ = v+d*(2*(q/2)) := by ring
        _ = _ := by congr 2; omega
    exact left sm (addr.symm ▸ p) len
  · have addr : v+d+2*d*(q/2)=v+d*q := by
      calc
        _ = v+d*(1+2*(q/2)) := by ring
        _ = _ := by congr 2; omega
    exact right sm (addr.symm ▸ p) len

private inductive PrefixHint
  | saved
  | bound (k r : ℕ)
  | edge (k f a w u : ℕ) (tail : PrefixHint)
  | split (left right : PrefixHint)

private def checkHint (memo : PrefixMemo) : PrefixHint → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | .saved, n,v,s,e,cost => saved memo n (v+liveStride e s*(2^e-1)) cost
  | .bound K r, n,v,s,e,cost =>
    let d := liveStride e s
    let top := v+d*(2^e-1)
    decide (0<n) && saved memo (n-1) ((3^K*(top+1)-1)/2^(K+1)) (cost+K) &&
      excludesLarger v d (2^e) K r
  | .edge k f a w u tail, n,v,s,e,cost =>
    decide (0<n ∧ 0<k ∧ 0<f ∧ v+1=2^k*a ∧ 2^f*w+1=3^k*a ∧ w%2=1 ∧
      2^(k+f+1)*u=liveStride e s) &&
      checkHint memo tail (n-1) w (2*3^k*u) e (cost+k)
  | .split left right,n,v,s,e,cost =>
    decide (0<e) && checkHint memo left n v (2*s) (e-1) cost &&
      checkHint memo right n (v+s) (2*s) (e-1) cost

private theorem checkedCover {memo : PrefixMemo} (known : MemoSound memo) {hint : PrefixHint}
    {n v s e cost : ℕ} (pass : checkHint memo hint n v s e cost = true) :
    PacketBound n v s e cost := by
  induction hint generalizing n v s e cost with
  | split left right ih jh =>
    simp only [checkHint,Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pass.1.1)
    exact splitPacket (ih pass.1.2) (jh pass.2)
  | saved =>
    intro q y cs hq p len
    have eq : v+s*q=v+liveStride e s*q := by by_cases h : e=0 <;> simp_all [liveStride]
    exact saved_sound known pass (eq.trans_le (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (by omega : q≤2^e-1)) _)) p len
  | bound K r =>
    intro q y cs hq p len
    simp only [checkHint,Bool.and_eq_true,decide_eq_true_eq] at pass
    have eq : v+s*q=v+liveStride e s*q := by by_cases h : e=0 <;> simp_all [liveStride]
    have top := eq.trans_le (Nat.add_le_add_left
      (Nat.mul_le_mul_left (liveStride e s) (by omega : q≤2^e-1)) v)
    cases p with
    | nil => simp_all
    | @cons _ _ _ a tail fit path =>
      have h := excludesLarger_sound pass.2 fit eq hq
      have out := saved_sound known pass.1.2 (nextUpper fit h top) path
        (by simp only [List.length_cons] at len; omega)
      simp only [circuitOdds,List.map_cons,List.sum_cons] at out ⊢
      exact ⟨by omega,out.2⟩
  | edge k f a w u tail ih =>
    intro q y cs hq p len
    simp only [checkHint,Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨⟨nonempty,hk,hf,hx,hw,odd,hd⟩,recur⟩ := pass
    have eq : v+s*q=v+liveStride e s*q := by by_cases h : e=0 <;> simp_all [liveStride]
    let c : Circuit := ⟨k,f⟩
    have edge : c.Fits v w := ⟨a,hk,hf,hx,hw,odd⟩
    have lift := liftEdge edge u q
    change c.Fits (v+2^(k+f+1)*u*q) (w+2*3^k*u*q) at lift
    rw [hd,←eq] at lift
    cases p with
    | nil => simp_all
    | @cons _ z _ c' rest fit path =>
      have actual := scanArc_spec (CircuitPath.cons fit (.nil z))
      have computed := scanArc_spec (CircuitPath.cons lift (.nil _))
      have same := actual.symm.trans computed
      have ar : c'.rise=k := by simpa [circuitOdds,c] using congrArg Prod.fst same
      have ey := congrArg Prod.snd same
      change z=w+2*3^k*u*q at ey
      rw [ey] at path
      have out := ih recur hq path (by simp only [List.length_cons] at len; omega)
      simp only [circuitOdds,List.map_cons,List.sum_cons] at out ⊢
      exact ⟨by omega,out.2⟩

private def planHint (memo : PrefixMemo) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → PrefixHint
  | 0,_,_,_,_,_ => .saved
  | fuel+1,n,v,s,e,cost =>
    let d := liveStride e s
    let top := v+d*(2^e-1)
    if saved memo n top cost then .saved else
    let r := witnessQ v d (2^e)
    let K := lowExponent (v+1+d*r)
    if saved memo (n-1) ((3^K*(top+1)-1)/2^(K+1)) (cost+K) then .bound K r else
    let c := packetEdge v
    let period := 2^(c.rise+c.fall+1)
    if period ∣ d then
      let u := d/period
      let w := c.next v
      .edge c.rise c.fall ((v+1)/2^c.rise) w u
        (planHint memo fuel (n-1) w (2*3^c.rise*u) e (cost+c.rise))
    else .split (planHint memo fuel n v (2*d) (e-1) cost)
      (planHint memo fuel n (v+d) (2*d) (e-1) cost)

private def quoteHint : PrefixHint → Lean.Expr
  | .saved => Lean.mkConst ``PrefixHint.saved
  | .bound k r => Lean.mkApp2 (Lean.mkConst ``PrefixHint.bound) (Lean.mkNatLit k) (Lean.mkNatLit r)
  | .edge k f a w u tail =>
      Lean.mkAppN (Lean.mkConst ``PrefixHint.edge)
        #[Lean.mkNatLit k,Lean.mkNatLit f,Lean.mkNatLit a,Lean.mkNatLit w,Lean.mkNatLit u,quoteHint tail]
  | .split l r => Lean.mkApp2 (Lean.mkConst ``PrefixHint.split) (quoteHint l) (quoteHint r)

/-- Produce finite witnesses. The kernel checks their stated arcs, dyadic
splits, height bounds and modular inversions in `checkedCover`. -/
local elab "packetHints% " m:num v:num d:num e:num cost:num : term => do
  let memo := [(54,1,54),(53,2,70),(46,3,89),(39,4,109),(36,5,130)].take (m.getNat-1)
    |>.foldl (fun f (b,j,k) => addCap f b j k) baseMemo
  return quoteHint (planHint memo (m.getNat+e.getNat+2) m.getNat v.getNat d.getNat e.getNat cost.getNat)

private theorem allOddCover {e m k : ℕ} (hk : k≤150) (hm : m≠0)
    (cover : PacketBound m 1 2 e (150-k)) : PrefixCap (e+1) m k := by
  intro x y cs path low len
  have odd : x%2=1 := by
    cases path with
    | nil => simp_all
    | cons fit tail =>
      obtain ⟨a,rpos,_,eq,_,_⟩ := fit
      have dvd : 2 ∣ x+1 := eq ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
      omega
  let q := x/2
  have eq : 1+2*q=x := by dsimp [q]; omega
  have room : q<2^e := by dsimp [q]; rw [pow_succ] at low; omega
  have h := cover room (eq.symm ▸ path) len
  exact ⟨by omega,h.2⟩

/- The finite cover splits along the low bits of the progression index. Each
leaf starts from normalized integer arguments to bound kernel reduction. -/
local macro "packet_cell " decl:ident m:num v:num d:num e:num cost:num known:ident : command =>
  `(private theorem $decl : PacketBound $m $v $d $e $cost :=
      checkedCover (hint:=packetHints% $m $v $d $e $cost) $known (by decide +kernel))

packet_cell prefix1c0 1 1 2 53 96 baseMemo_sound

private theorem coverOne : PacketBound 1 1 2 53 96 :=
  prefix1c0

private theorem sparseOne : PrefixCap 54 1 54 :=
  allOddCover (e:=53) (by decide) (by decide) coverOne
private def oneMemo := addCap baseMemo 54 1 54
private theorem oneMemo_sound : MemoSound oneMemo := addCap_sound baseMemo_sound sparseOne

packet_cell prefix2c0 2 1 4 51 80 oneMemo_sound
packet_cell prefix2c1 2 3 8 50 80 oneMemo_sound
packet_cell prefix2c2 2 7 16 49 80 oneMemo_sound
packet_cell prefix2c3 2 15 32 48 80 oneMemo_sound
packet_cell prefix2c4 2 31 64 47 80 oneMemo_sound
packet_cell prefix2c5 2 63 128 46 80 oneMemo_sound
packet_cell prefix2c6 2 127 256 45 80 oneMemo_sound
packet_cell prefix2c7 2 255 512 44 80 oneMemo_sound
packet_cell prefix2c8 2 511 1024 43 80 oneMemo_sound
packet_cell prefix2c9 2 1023 2048 42 80 oneMemo_sound
packet_cell prefix2c10 2 2047 4096 41 80 oneMemo_sound
packet_cell prefix2c11 2 4095 8192 40 80 oneMemo_sound
packet_cell prefix2c12 2 8191 16384 39 80 oneMemo_sound
packet_cell prefix2c13 2 16383 32768 38 80 oneMemo_sound
packet_cell prefix2c14 2 32767 65536 37 80 oneMemo_sound
packet_cell prefix2c15 2 65535 131072 36 80 oneMemo_sound
packet_cell prefix2c16 2 131071 262144 35 80 oneMemo_sound
packet_cell prefix2c17 2 262143 524288 34 80 oneMemo_sound
packet_cell prefix2c18 2 524287 1048576 33 80 oneMemo_sound
packet_cell prefix2c19 2 1048575 2097152 32 80 oneMemo_sound
packet_cell prefix2c20 2 2097151 4194304 31 80 oneMemo_sound
packet_cell prefix2c21 2 4194303 8388608 30 80 oneMemo_sound
packet_cell prefix2c22 2 8388607 16777216 29 80 oneMemo_sound
packet_cell prefix2c23 2 16777215 33554432 28 80 oneMemo_sound
packet_cell prefix2c24 2 33554431 67108864 27 80 oneMemo_sound
packet_cell prefix2c25 2 67108863 134217728 26 80 oneMemo_sound
packet_cell prefix2c26 2 134217727 268435456 25 80 oneMemo_sound
packet_cell prefix2c27 2 268435455 536870912 24 80 oneMemo_sound
packet_cell prefix2c28 2 536870911 536870912 24 80 oneMemo_sound

private theorem coverTwo : PacketBound 2 1 2 52 80 :=
  (splitPacket prefix2c0 (splitPacket prefix2c1 (splitPacket prefix2c2 (splitPacket prefix2c3 (splitPacket prefix2c4 (splitPacket prefix2c5 (splitPacket prefix2c6 (splitPacket prefix2c7 (splitPacket prefix2c8 (splitPacket prefix2c9 (splitPacket prefix2c10 (splitPacket prefix2c11 (splitPacket prefix2c12 (splitPacket prefix2c13 (splitPacket prefix2c14 (splitPacket prefix2c15 (splitPacket prefix2c16 (splitPacket prefix2c17 (splitPacket prefix2c18 (splitPacket prefix2c19 (splitPacket prefix2c20 (splitPacket prefix2c21 (splitPacket prefix2c22 (splitPacket prefix2c23 (splitPacket prefix2c24 (splitPacket prefix2c25 (splitPacket prefix2c26 (splitPacket prefix2c27 prefix2c28))))))))))))))))))))))))))))

private theorem sparseTwo : PrefixCap 53 2 70 :=
  allOddCover (e:=52) (by decide) (by decide) coverTwo
private def twoMemo := addCap oneMemo 53 2 70
private theorem twoMemo_sound : MemoSound twoMemo := addCap_sound oneMemo_sound sparseTwo

packet_cell prefix3c0 3 1 4 44 61 twoMemo_sound
packet_cell prefix3c1 3 3 8 43 61 twoMemo_sound
packet_cell prefix3c2 3 7 16 42 61 twoMemo_sound
packet_cell prefix3c3 3 15 32 41 61 twoMemo_sound
packet_cell prefix3c4 3 31 64 40 61 twoMemo_sound
packet_cell prefix3c5 3 63 128 39 61 twoMemo_sound
packet_cell prefix3c6 3 127 256 38 61 twoMemo_sound
packet_cell prefix3c7 3 255 512 37 61 twoMemo_sound
packet_cell prefix3c8 3 511 1024 36 61 twoMemo_sound
packet_cell prefix3c9 3 1023 2048 35 61 twoMemo_sound
packet_cell prefix3c10 3 2047 4096 34 61 twoMemo_sound
packet_cell prefix3c11 3 4095 8192 33 61 twoMemo_sound
packet_cell prefix3c12 3 8191 16384 32 61 twoMemo_sound
packet_cell prefix3c13 3 16383 65536 30 61 twoMemo_sound
packet_cell prefix3c14 3 49151 65536 30 61 twoMemo_sound
packet_cell prefix3c15 3 32767 262144 28 61 twoMemo_sound
packet_cell prefix3c16 3 163839 524288 27 61 twoMemo_sound
packet_cell prefix3c17 3 425983 1048576 26 61 twoMemo_sound
packet_cell prefix3c18 3 950271 2097152 25 61 twoMemo_sound
packet_cell prefix3c19 3 1998847 2097152 25 61 twoMemo_sound
packet_cell prefix3c20 3 98303 131072 29 61 twoMemo_sound
packet_cell prefix3c21 3 65535 262144 28 61 twoMemo_sound
packet_cell prefix3c22 3 196607 524288 27 61 twoMemo_sound
packet_cell prefix3c23 3 458751 1048576 26 61 twoMemo_sound
packet_cell prefix3c24 3 983039 2097152 25 61 twoMemo_sound
packet_cell prefix3c25 3 2031615 2097152 25 61 twoMemo_sound
packet_cell prefix3c26 3 131071 1048576 26 61 twoMemo_sound
packet_cell prefix3c27 3 655359 2097152 25 61 twoMemo_sound
packet_cell prefix3c28 3 1703935 2097152 25 61 twoMemo_sound
packet_cell prefix3c29 3 393215 1048576 26 61 twoMemo_sound
packet_cell prefix3c30 3 917503 1048576 26 61 twoMemo_sound
packet_cell prefix3c31 3 262143 2097152 25 61 twoMemo_sound
packet_cell prefix3c32 3 1310719 2097152 25 61 twoMemo_sound
packet_cell prefix3c33 3 786431 2097152 25 61 twoMemo_sound
packet_cell prefix3c34 3 1835007 2097152 25 61 twoMemo_sound
packet_cell prefix3c35 3 524287 2097152 25 61 twoMemo_sound
packet_cell prefix3c36 3 1572863 8388608 23 61 twoMemo_sound
packet_cell prefix3c37 3 5767167 8388608 23 61 twoMemo_sound
packet_cell prefix3c38 3 3670015 4194304 24 61 twoMemo_sound
packet_cell prefix3c39 3 1048575 33554432 21 61 twoMemo_sound
packet_cell prefix3c40 3 17825791 67108864 20 61 twoMemo_sound
packet_cell prefix3c41 3 51380223 67108864 20 61 twoMemo_sound
packet_cell prefix3c42 3 9437183 16777216 22 61 twoMemo_sound
packet_cell prefix3c43 3 5242879 8388608 23 61 twoMemo_sound
packet_cell prefix3c44 3 3145727 4194304 24 61 twoMemo_sound
packet_cell prefix3c45 3 2097151 8388608 23 61 twoMemo_sound
packet_cell prefix3c46 3 6291455 33554432 21 61 twoMemo_sound
packet_cell prefix3c47 3 23068671 67108864 20 61 twoMemo_sound
packet_cell prefix3c48 3 56623103 134217728 19 61 twoMemo_sound
packet_cell prefix3c49 3 123731967 134217728 19 61 twoMemo_sound
packet_cell prefix3c50 3 14680063 16777216 22 61 twoMemo_sound
packet_cell prefix3c51 3 4194303 67108864 20 61 twoMemo_sound
packet_cell prefix3c52 3 37748735 268435456 18 61 twoMemo_sound
packet_cell prefix3c53 3 171966463 268435456 18 61 twoMemo_sound
packet_cell prefix3c54 3 104857599 134217728 19 61 twoMemo_sound
packet_cell prefix3c55 3 20971519 33554432 21 61 twoMemo_sound
packet_cell prefix3c56 3 12582911 16777216 22 61 twoMemo_sound
packet_cell prefix3c57 3 8388607 33554432 21 61 twoMemo_sound
packet_cell prefix3c58 3 25165823 536870912 17 61 twoMemo_sound
packet_cell prefix3c59 3 293601279 536870912 17 61 twoMemo_sound
packet_cell prefix3c60 3 159383551 268435456 18 61 twoMemo_sound
packet_cell prefix3c61 3 92274687 134217728 19 61 twoMemo_sound
packet_cell prefix3c62 3 58720255 67108864 20 61 twoMemo_sound
packet_cell prefix3c63 3 16777215 1073741824 16 61 twoMemo_sound
packet_cell prefix3c64 3 553648127 1073741824 16 61 twoMemo_sound
packet_cell prefix3c65 3 285212671 536870912 17 61 twoMemo_sound
packet_cell prefix3c66 3 150994943 268435456 18 61 twoMemo_sound
packet_cell prefix3c67 3 83886079 134217728 19 61 twoMemo_sound
packet_cell prefix3c68 3 50331647 67108864 20 61 twoMemo_sound
packet_cell prefix3c69 3 33554431 134217728 19 61 twoMemo_sound
packet_cell prefix3c70 3 100663295 536870912 17 61 twoMemo_sound
packet_cell prefix3c71 3 369098751 2147483648 15 61 twoMemo_sound
packet_cell prefix3c72 3 1442840575 2147483648 15 61 twoMemo_sound
packet_cell prefix3c73 3 905969663 1073741824 16 61 twoMemo_sound
packet_cell prefix3c74 3 234881023 268435456 18 61 twoMemo_sound
packet_cell prefix3c75 3 67108863 1073741824 16 61 twoMemo_sound
packet_cell prefix3c76 3 603979775 2147483648 15 61 twoMemo_sound
packet_cell prefix3c77 3 1677721599 4294967296 14 61 twoMemo_sound
packet_cell prefix3c78 3 3825205247 4294967296 14 61 twoMemo_sound
packet_cell prefix3c79 3 335544319 536870912 17 61 twoMemo_sound
packet_cell prefix3c80 3 201326591 268435456 18 61 twoMemo_sound
packet_cell prefix3c81 3 134217727 536870912 17 61 twoMemo_sound
packet_cell prefix3c82 3 402653183 4294967296 14 61 twoMemo_sound
packet_cell prefix3c83 3 2550136831 4294967296 14 61 twoMemo_sound
packet_cell prefix3c84 3 1476395007 2147483648 15 61 twoMemo_sound
packet_cell prefix3c85 3 939524095 1073741824 16 61 twoMemo_sound
packet_cell prefix3c86 3 268435455 8589934592 13 61 twoMemo_sound
packet_cell prefix3c87 3 4563402751 8589934592 13 61 twoMemo_sound
packet_cell prefix3c88 3 2415919103 4294967296 14 61 twoMemo_sound
packet_cell prefix3c89 3 1342177279 2147483648 15 61 twoMemo_sound
packet_cell prefix3c90 3 805306367 1073741824 16 61 twoMemo_sound
packet_cell prefix3c91 3 536870911 2147483648 15 61 twoMemo_sound
packet_cell prefix3c92 3 1610612735 8589934592 13 61 twoMemo_sound
packet_cell prefix3c93 3 5905580031 8589934592 13 61 twoMemo_sound
packet_cell prefix3c94 3 3758096383 4294967296 14 61 twoMemo_sound
packet_cell prefix3c95 3 1073741823 17179869184 12 61 twoMemo_sound
packet_cell prefix3c96 3 9663676415 17179869184 12 61 twoMemo_sound
packet_cell prefix3c97 3 5368709119 8589934592 13 61 twoMemo_sound
packet_cell prefix3c98 3 3221225471 4294967296 14 61 twoMemo_sound
packet_cell prefix3c99 3 2147483647 8589934592 13 61 twoMemo_sound
packet_cell prefix3c100 3 6442450943 17179869184 12 61 twoMemo_sound
packet_cell prefix3c101 3 15032385535 17179869184 12 61 twoMemo_sound
packet_cell prefix3c102 3 4294967295 17179869184 12 61 twoMemo_sound
packet_cell prefix3c103 3 12884901887 17179869184 12 61 twoMemo_sound
packet_cell prefix3c104 3 8589934591 17179869184 12 61 twoMemo_sound
packet_cell prefix3c105 3 17179869183 34359738368 11 61 twoMemo_sound
packet_cell prefix3c106 3 34359738367 68719476736 10 61 twoMemo_sound
packet_cell prefix3c107 3 68719476735 137438953472 9 61 twoMemo_sound
packet_cell prefix3c108 3 137438953471 137438953472 9 61 twoMemo_sound

private theorem coverThree : PacketBound 3 1 2 45 61 :=
  (splitPacket prefix3c0 (splitPacket prefix3c1 (splitPacket prefix3c2 (splitPacket prefix3c3 (splitPacket prefix3c4 (splitPacket prefix3c5 (splitPacket prefix3c6 (splitPacket prefix3c7 (splitPacket prefix3c8 (splitPacket prefix3c9 (splitPacket prefix3c10 (splitPacket prefix3c11 (splitPacket prefix3c12 (splitPacket (splitPacket prefix3c13 prefix3c14)
    (splitPacket (splitPacket (splitPacket prefix3c15 (splitPacket prefix3c16 (splitPacket prefix3c17 (splitPacket prefix3c18 prefix3c19)))) prefix3c20)
    (splitPacket (splitPacket prefix3c21 (splitPacket prefix3c22 (splitPacket prefix3c23 (splitPacket prefix3c24 prefix3c25))))
    (splitPacket (splitPacket (splitPacket prefix3c26 (splitPacket prefix3c27 prefix3c28))
    (splitPacket prefix3c29 prefix3c30))
    (splitPacket (splitPacket (splitPacket prefix3c31 prefix3c32)
    (splitPacket prefix3c33 prefix3c34))
    (splitPacket (splitPacket prefix3c35 (splitPacket (splitPacket prefix3c36 prefix3c37) prefix3c38))
    (splitPacket (splitPacket (splitPacket (splitPacket (splitPacket prefix3c39 (splitPacket prefix3c40 prefix3c41)) prefix3c42) prefix3c43) prefix3c44)
    (splitPacket (splitPacket prefix3c45 (splitPacket (splitPacket prefix3c46 (splitPacket prefix3c47 (splitPacket prefix3c48 prefix3c49))) prefix3c50))
    (splitPacket (splitPacket (splitPacket (splitPacket prefix3c51 (splitPacket (splitPacket prefix3c52 prefix3c53) prefix3c54)) prefix3c55) prefix3c56)
    (splitPacket (splitPacket prefix3c57 (splitPacket (splitPacket (splitPacket (splitPacket prefix3c58 prefix3c59) prefix3c60) prefix3c61) prefix3c62))
    (splitPacket (splitPacket (splitPacket (splitPacket (splitPacket (splitPacket prefix3c63 prefix3c64) prefix3c65) prefix3c66) prefix3c67) prefix3c68)
    (splitPacket (splitPacket prefix3c69 (splitPacket (splitPacket prefix3c70 (splitPacket (splitPacket prefix3c71 prefix3c72) prefix3c73)) prefix3c74))
    (splitPacket (splitPacket (splitPacket (splitPacket prefix3c75 (splitPacket prefix3c76 (splitPacket prefix3c77 prefix3c78))) prefix3c79) prefix3c80)
    (splitPacket (splitPacket prefix3c81 (splitPacket (splitPacket (splitPacket prefix3c82 prefix3c83) prefix3c84) prefix3c85))
    (splitPacket (splitPacket (splitPacket (splitPacket (splitPacket prefix3c86 prefix3c87) prefix3c88) prefix3c89) prefix3c90)
    (splitPacket (splitPacket prefix3c91 (splitPacket (splitPacket prefix3c92 prefix3c93) prefix3c94))
    (splitPacket (splitPacket (splitPacket (splitPacket prefix3c95 prefix3c96) prefix3c97) prefix3c98)
    (splitPacket (splitPacket prefix3c99 (splitPacket prefix3c100 prefix3c101))
    (splitPacket (splitPacket prefix3c102 prefix3c103)
    (splitPacket prefix3c104 (splitPacket prefix3c105 (splitPacket prefix3c106 (splitPacket prefix3c107 prefix3c108))))))))))))))))))))))))))))))))))))

private theorem sparseThree : PrefixCap 46 3 89 :=
  allOddCover (e:=45) (by decide) (by decide) coverThree
private def threeMemo := addCap twoMemo 46 3 89
private theorem threeMemo_sound : MemoSound threeMemo := addCap_sound twoMemo_sound sparseThree

packet_cell prefix4c0 4 1 4 37 41 threeMemo_sound
packet_cell prefix4c1 4 3 8 36 41 threeMemo_sound
packet_cell prefix4c2 4 7 16 35 41 threeMemo_sound
packet_cell prefix4c3 4 15 32 34 41 threeMemo_sound
packet_cell prefix4c4 4 31 64 33 41 threeMemo_sound
packet_cell prefix4c5 4 63 128 32 41 threeMemo_sound
packet_cell prefix4c6 4 127 256 31 41 threeMemo_sound
packet_cell prefix4c7 4 255 512 30 41 threeMemo_sound
packet_cell prefix4c8 4 511 1024 29 41 threeMemo_sound
packet_cell prefix4c9 4 1023 2048 28 41 threeMemo_sound
packet_cell prefix4c10 4 2047 4096 27 41 threeMemo_sound
packet_cell prefix4c11 4 4095 8192 26 41 threeMemo_sound
packet_cell prefix4c12 4 8191 16384 25 41 threeMemo_sound
packet_cell prefix4c13 4 16383 32768 24 41 threeMemo_sound
packet_cell prefix4c14 4 32767 65536 23 41 threeMemo_sound
packet_cell prefix4c15 4 65535 131072 22 41 threeMemo_sound
packet_cell prefix4c16 4 131071 262144 21 41 threeMemo_sound
packet_cell prefix4c17 4 262143 524288 20 41 threeMemo_sound
packet_cell prefix4c18 4 524287 1048576 19 41 threeMemo_sound
packet_cell prefix4c19 4 1048575 2097152 18 41 threeMemo_sound
packet_cell prefix4c20 4 2097151 4194304 17 41 threeMemo_sound
packet_cell prefix4c21 4 4194303 8388608 16 41 threeMemo_sound
packet_cell prefix4c22 4 8388607 16777216 15 41 threeMemo_sound
packet_cell prefix4c23 4 16777215 33554432 14 41 threeMemo_sound
packet_cell prefix4c24 4 33554431 67108864 13 41 threeMemo_sound
packet_cell prefix4c25 4 67108863 134217728 12 41 threeMemo_sound
packet_cell prefix4c26 4 134217727 268435456 11 41 threeMemo_sound
packet_cell prefix4c27 4 268435455 536870912 10 41 threeMemo_sound
packet_cell prefix4c28 4 536870911 1073741824 9 41 threeMemo_sound
packet_cell prefix4c29 4 1073741823 2147483648 8 41 threeMemo_sound
packet_cell prefix4c30 4 2147483647 2147483648 8 41 threeMemo_sound

private theorem coverFour : PacketBound 4 1 2 38 41 :=
  (splitPacket prefix4c0 (splitPacket prefix4c1 (splitPacket prefix4c2 (splitPacket prefix4c3 (splitPacket prefix4c4 (splitPacket prefix4c5 (splitPacket prefix4c6 (splitPacket prefix4c7 (splitPacket prefix4c8 (splitPacket prefix4c9 (splitPacket prefix4c10 (splitPacket prefix4c11 (splitPacket prefix4c12 (splitPacket prefix4c13 (splitPacket prefix4c14 (splitPacket prefix4c15 (splitPacket prefix4c16 (splitPacket prefix4c17 (splitPacket prefix4c18 (splitPacket prefix4c19 (splitPacket prefix4c20 (splitPacket prefix4c21 (splitPacket prefix4c22 (splitPacket prefix4c23 (splitPacket prefix4c24 (splitPacket prefix4c25 (splitPacket prefix4c26 (splitPacket prefix4c27 (splitPacket prefix4c28 (splitPacket prefix4c29 prefix4c30))))))))))))))))))))))))))))))

private theorem sparseFour : PrefixCap 39 4 109 :=
  allOddCover (e:=38) (by decide) (by decide) coverFour
private def fourMemo := addCap threeMemo 39 4 109
private theorem fourMemo_sound : MemoSound fourMemo := addCap_sound threeMemo_sound sparseFour

packet_cell prefix5c0 5 1 4 34 20 fourMemo_sound
packet_cell prefix5c1 5 3 8 33 20 fourMemo_sound
packet_cell prefix5c2 5 7 16 32 20 fourMemo_sound
packet_cell prefix5c3 5 15 32 31 20 fourMemo_sound
packet_cell prefix5c4 5 31 64 30 20 fourMemo_sound
packet_cell prefix5c5 5 63 128 29 20 fourMemo_sound
packet_cell prefix5c6 5 127 256 28 20 fourMemo_sound
packet_cell prefix5c7 5 255 512 27 20 fourMemo_sound
packet_cell prefix5c8 5 511 1024 26 20 fourMemo_sound
packet_cell prefix5c9 5 1023 2048 25 20 fourMemo_sound
packet_cell prefix5c10 5 2047 4096 24 20 fourMemo_sound
packet_cell prefix5c11 5 4095 8192 23 20 fourMemo_sound
packet_cell prefix5c12 5 8191 16384 22 20 fourMemo_sound
packet_cell prefix5c13 5 16383 32768 21 20 fourMemo_sound
packet_cell prefix5c14 5 32767 65536 20 20 fourMemo_sound
packet_cell prefix5c15 5 65535 131072 19 20 fourMemo_sound
packet_cell prefix5c16 5 131071 262144 18 20 fourMemo_sound
packet_cell prefix5c17 5 262143 524288 17 20 fourMemo_sound
packet_cell prefix5c18 5 524287 1048576 16 20 fourMemo_sound
packet_cell prefix5c19 5 1048575 2097152 15 20 fourMemo_sound
packet_cell prefix5c20 5 2097151 4194304 14 20 fourMemo_sound
packet_cell prefix5c21 5 4194303 8388608 13 20 fourMemo_sound
packet_cell prefix5c22 5 8388607 16777216 12 20 fourMemo_sound
packet_cell prefix5c23 5 16777215 33554432 11 20 fourMemo_sound
packet_cell prefix5c24 5 33554431 67108864 10 20 fourMemo_sound
packet_cell prefix5c25 5 67108863 134217728 9 20 fourMemo_sound
packet_cell prefix5c26 5 134217727 134217728 9 20 fourMemo_sound

private theorem coverFive : PacketBound 5 1 2 35 20 :=
  (splitPacket prefix5c0 (splitPacket prefix5c1 (splitPacket prefix5c2 (splitPacket prefix5c3 (splitPacket prefix5c4 (splitPacket prefix5c5 (splitPacket prefix5c6 (splitPacket prefix5c7 (splitPacket prefix5c8 (splitPacket prefix5c9 (splitPacket prefix5c10 (splitPacket prefix5c11 (splitPacket prefix5c12 (splitPacket prefix5c13 (splitPacket prefix5c14 (splitPacket prefix5c15 (splitPacket prefix5c16 (splitPacket prefix5c17 (splitPacket prefix5c18 (splitPacket prefix5c19 (splitPacket prefix5c20 (splitPacket prefix5c21 (splitPacket prefix5c22 (splitPacket prefix5c23 (splitPacket prefix5c24 (splitPacket prefix5c25 prefix5c26))))))))))))))))))))))))))

private theorem sparseFive : PrefixCap 36 5 130 :=
  allOddCover (e:=35) (by decide) (by decide) coverFive
-- BEGIN SIX PACKETS
private def fiveMemo := addCap fourMemo 36 5 130
private theorem fiveMemo_sound : MemoSound fiveMemo := addCap_sound fourMemo_sound sparseFive

packet_cell prefix6c0 6 63 256 26 0 fiveMemo_sound
packet_cell prefix6c1 6 191 512 25 0 fiveMemo_sound
packet_cell prefix6c2 6 447 2048 23 0 fiveMemo_sound
packet_cell prefix6c3 6 1471 16384 20 0 fiveMemo_sound
packet_cell prefix6c4 6 9663 65536 18 0 fiveMemo_sound
packet_cell prefix6c5 6 42431 1048576 14 0 fiveMemo_sound
packet_cell prefix6c6 6 566719 2097152 13 0 fiveMemo_sound
packet_cell prefix6c7 6 1615295 2097152 13 0 fiveMemo_sound
packet_cell prefix6c8 6 304575 524288 15 0 fiveMemo_sound
packet_cell prefix6c9 6 173503 262144 16 0 fiveMemo_sound
packet_cell prefix6c10 6 107967 131072 17 0 fiveMemo_sound
packet_cell prefix6c11 6 26047 32768 19 0 fiveMemo_sound
packet_cell prefix6c12 6 5567 8192 21 0 fiveMemo_sound
packet_cell prefix6c13 6 3519 4096 22 0 fiveMemo_sound
packet_cell prefix6c14 6 959 1024 24 0 fiveMemo_sound
packet_cell prefix6c15 6 127 1024 24 0 fiveMemo_sound
packet_cell prefix6c16 6 639 2048 23 0 fiveMemo_sound
packet_cell prefix6c17 6 1663 4096 22 0 fiveMemo_sound
packet_cell prefix6c18 6 3711 16384 20 0 fiveMemo_sound
packet_cell prefix6c19 6 11903 32768 19 0 fiveMemo_sound
packet_cell prefix6c20 6 28287 2097152 13 0 fiveMemo_sound
packet_cell prefix6c21 6 1076863 4194304 12 0 fiveMemo_sound
packet_cell prefix6c22 6 3174015 4194304 12 0 fiveMemo_sound
packet_cell prefix6c23 6 552575 1048576 14 0 fiveMemo_sound
packet_cell prefix6c24 6 290431 524288 15 0 fiveMemo_sound
packet_cell prefix6c25 6 159359 262144 16 0 fiveMemo_sound
packet_cell prefix6c26 6 93823 131072 17 0 fiveMemo_sound
packet_cell prefix6c27 6 61055 65536 18 0 fiveMemo_sound
packet_cell prefix6c28 6 7807 8192 21 0 fiveMemo_sound
packet_cell prefix6c29 6 383 1024 24 0 fiveMemo_sound
packet_cell prefix6c30 6 895 1024 24 0 fiveMemo_sound
packet_cell prefix6c31 6 255 2048 23 0 fiveMemo_sound
packet_cell prefix6c32 6 1279 4096 22 0 fiveMemo_sound
packet_cell prefix6c33 6 3327 8192 21 0 fiveMemo_sound
packet_cell prefix6c34 6 7423 32768 19 0 fiveMemo_sound
packet_cell prefix6c35 6 23807 65536 18 0 fiveMemo_sound
packet_cell prefix6c36 6 56575 131072 17 0 fiveMemo_sound
packet_cell prefix6c37 6 122111 131072 17 0 fiveMemo_sound
packet_cell prefix6c38 6 15615 16384 20 0 fiveMemo_sound
packet_cell prefix6c39 6 767 2048 23 0 fiveMemo_sound
packet_cell prefix6c40 6 1791 4096 22 0 fiveMemo_sound
packet_cell prefix6c41 6 3839 8192 21 0 fiveMemo_sound
packet_cell prefix6c42 6 7935 65536 18 0 fiveMemo_sound
packet_cell prefix6c43 6 40703 131072 17 0 fiveMemo_sound
packet_cell prefix6c44 6 106239 524288 15 0 fiveMemo_sound
packet_cell prefix6c45 6 368383 2097152 13 0 fiveMemo_sound
packet_cell prefix6c46 6 1416959 4194304 12 0 fiveMemo_sound
packet_cell prefix6c47 6 3514111 4194304 12 0 fiveMemo_sound
packet_cell prefix6c48 6 892671 1048576 14 0 fiveMemo_sound
packet_cell prefix6c49 6 237311 262144 16 0 fiveMemo_sound
packet_cell prefix6c50 6 24319 32768 19 0 fiveMemo_sound
packet_cell prefix6c51 6 16127 16384 20 0 fiveMemo_sound
packet_cell prefix6c52 6 511 4096 22 0 fiveMemo_sound
packet_cell prefix6c53 6 2559 16384 20 0 fiveMemo_sound
packet_cell prefix6c54 6 10751 32768 19 0 fiveMemo_sound
packet_cell prefix6c55 6 27135 262144 16 0 fiveMemo_sound
packet_cell prefix6c56 6 158207 524288 15 0 fiveMemo_sound
packet_cell prefix6c57 6 420351 1048576 14 0 fiveMemo_sound
packet_cell prefix6c58 6 944639 4194304 12 0 fiveMemo_sound
packet_cell prefix6c59 6 3041791 4194304 12 0 fiveMemo_sound
packet_cell prefix6c60 6 1993215 2097152 13 0 fiveMemo_sound
packet_cell prefix6c61 6 92671 131072 17 0 fiveMemo_sound
packet_cell prefix6c62 6 59903 65536 18 0 fiveMemo_sound
packet_cell prefix6c63 6 6655 8192 21 0 fiveMemo_sound
packet_cell prefix6c64 6 1535 4096 22 0 fiveMemo_sound
packet_cell prefix6c65 6 3583 8192 21 0 fiveMemo_sound
packet_cell prefix6c66 6 7679 16384 20 0 fiveMemo_sound
packet_cell prefix6c67 6 15871 131072 17 0 fiveMemo_sound
packet_cell prefix6c68 6 81407 262144 16 0 fiveMemo_sound
packet_cell prefix6c69 6 212479 262144 16 0 fiveMemo_sound
packet_cell prefix6c70 6 48639 65536 18 0 fiveMemo_sound
packet_cell prefix6c71 6 32255 32768 19 0 fiveMemo_sound
packet_cell prefix6c72 6 1023 8192 21 0 fiveMemo_sound
packet_cell prefix6c73 6 5119 32768 19 0 fiveMemo_sound
packet_cell prefix6c74 6 21503 65536 18 0 fiveMemo_sound
packet_cell prefix6c75 6 54271 262144 16 0 fiveMemo_sound
packet_cell prefix6c76 6 185343 262144 16 0 fiveMemo_sound
packet_cell prefix6c77 6 119807 131072 17 0 fiveMemo_sound
packet_cell prefix6c78 6 13311 16384 20 0 fiveMemo_sound
packet_cell prefix6c79 6 3071 8192 21 0 fiveMemo_sound
packet_cell prefix6c80 6 7167 65536 18 0 fiveMemo_sound
packet_cell prefix6c81 6 39935 131072 17 0 fiveMemo_sound
packet_cell prefix6c82 6 105471 1048576 14 0 fiveMemo_sound
packet_cell prefix6c83 6 629759 4194304 12 0 fiveMemo_sound
packet_cell prefix6c84 6 2726911 4194304 12 0 fiveMemo_sound
packet_cell prefix6c85 6 1678335 2097152 13 0 fiveMemo_sound
packet_cell prefix6c86 6 367615 524288 15 0 fiveMemo_sound
packet_cell prefix6c87 6 236543 262144 16 0 fiveMemo_sound
packet_cell prefix6c88 6 23551 32768 19 0 fiveMemo_sound
packet_cell prefix6c89 6 15359 16384 20 0 fiveMemo_sound
packet_cell prefix6c90 6 2047 16384 20 0 fiveMemo_sound
packet_cell prefix6c91 6 10239 32768 19 0 fiveMemo_sound
packet_cell prefix6c92 6 26623 262144 16 0 fiveMemo_sound
packet_cell prefix6c93 6 157695 524288 15 0 fiveMemo_sound
packet_cell prefix6c94 6 419839 4194304 12 0 fiveMemo_sound
packet_cell prefix6c95 6 2516991 4194304 12 0 fiveMemo_sound
packet_cell prefix6c96 6 1468415 2097152 13 0 fiveMemo_sound
packet_cell prefix6c97 6 944127 1048576 14 0 fiveMemo_sound
packet_cell prefix6c98 6 92159 131072 17 0 fiveMemo_sound
packet_cell prefix6c99 6 59391 65536 18 0 fiveMemo_sound
packet_cell prefix6c100 6 6143 16384 20 0 fiveMemo_sound
packet_cell prefix6c101 6 14335 131072 17 0 fiveMemo_sound
packet_cell prefix6c102 6 79871 262144 16 0 fiveMemo_sound
packet_cell prefix6c103 6 210943 262144 16 0 fiveMemo_sound
packet_cell prefix6c104 6 47103 65536 18 0 fiveMemo_sound
packet_cell prefix6c105 6 30719 32768 19 0 fiveMemo_sound
packet_cell prefix6c106 6 4095 32768 19 0 fiveMemo_sound
packet_cell prefix6c107 6 20479 65536 18 0 fiveMemo_sound
packet_cell prefix6c108 6 53247 262144 16 0 fiveMemo_sound
packet_cell prefix6c109 6 184319 262144 16 0 fiveMemo_sound
packet_cell prefix6c110 6 118783 131072 17 0 fiveMemo_sound
packet_cell prefix6c111 6 12287 32768 19 0 fiveMemo_sound
packet_cell prefix6c112 6 28671 65536 18 0 fiveMemo_sound
packet_cell prefix6c113 6 61439 262144 16 0 fiveMemo_sound
packet_cell prefix6c114 6 192511 524288 15 0 fiveMemo_sound
packet_cell prefix6c115 6 454655 1048576 14 0 fiveMemo_sound
packet_cell prefix6c116 6 978943 4194304 12 0 fiveMemo_sound
packet_cell prefix6c117 6 3076095 4194304 12 0 fiveMemo_sound
packet_cell prefix6c118 6 2027519 2097152 13 0 fiveMemo_sound
packet_cell prefix6c119 6 126975 131072 17 0 fiveMemo_sound
packet_cell prefix6c120 6 8191 65536 18 0 fiveMemo_sound
packet_cell prefix6c121 6 40959 524288 15 0 fiveMemo_sound
packet_cell prefix6c122 6 303103 2097152 13 0 fiveMemo_sound
packet_cell prefix6c123 6 1351679 4194304 12 0 fiveMemo_sound
packet_cell prefix6c124 6 3448831 4194304 12 0 fiveMemo_sound
packet_cell prefix6c125 6 827391 1048576 14 0 fiveMemo_sound
packet_cell prefix6c126 6 172031 262144 16 0 fiveMemo_sound
packet_cell prefix6c127 6 106495 131072 17 0 fiveMemo_sound
packet_cell prefix6c128 6 24575 131072 17 0 fiveMemo_sound
packet_cell prefix6c129 6 90111 131072 17 0 fiveMemo_sound
packet_cell prefix6c130 6 57343 131072 17 0 fiveMemo_sound
packet_cell prefix6c131 6 122879 262144 16 0 fiveMemo_sound
packet_cell prefix6c132 6 253951 262144 16 0 fiveMemo_sound
packet_cell prefix6c133 6 16383 262144 16 0 fiveMemo_sound
packet_cell prefix6c134 6 147455 262144 16 0 fiveMemo_sound
packet_cell prefix6c135 6 81919 262144 16 0 fiveMemo_sound
packet_cell prefix6c136 6 212991 262144 16 0 fiveMemo_sound
packet_cell prefix6c137 6 49151 131072 17 0 fiveMemo_sound
packet_cell prefix6c138 6 114687 524288 15 0 fiveMemo_sound
packet_cell prefix6c139 6 376831 1048576 14 0 fiveMemo_sound
packet_cell prefix6c140 6 901119 4194304 12 0 fiveMemo_sound
packet_cell prefix6c141 6 2998271 4194304 12 0 fiveMemo_sound
packet_cell prefix6c142 6 1949695 2097152 13 0 fiveMemo_sound
packet_cell prefix6c143 6 245759 262144 16 0 fiveMemo_sound
packet_cell prefix6c144 6 32767 262144 16 0 fiveMemo_sound
packet_cell prefix6c145 6 163839 524288 15 0 fiveMemo_sound
packet_cell prefix6c146 6 425983 1048576 14 0 fiveMemo_sound
packet_cell prefix6c147 6 950271 2097152 13 0 fiveMemo_sound
packet_cell prefix6c148 6 1998847 4194304 12 0 fiveMemo_sound
packet_cell prefix6c149 6 4095999 4194304 12 0 fiveMemo_sound
packet_cell prefix6c150 6 98303 524288 15 0 fiveMemo_sound
packet_cell prefix6c151 6 360447 524288 15 0 fiveMemo_sound
packet_cell prefix6c152 6 229375 262144 16 0 fiveMemo_sound
packet_cell prefix6c153 6 65535 1048576 14 0 fiveMemo_sound
packet_cell prefix6c154 6 589823 1048576 14 0 fiveMemo_sound
packet_cell prefix6c155 6 327679 524288 15 0 fiveMemo_sound
packet_cell prefix6c156 6 196607 524288 15 0 fiveMemo_sound
packet_cell prefix6c157 6 458751 1048576 14 0 fiveMemo_sound
packet_cell prefix6c158 6 983039 2097152 13 0 fiveMemo_sound
packet_cell prefix6c159 6 2031615 4194304 12 0 fiveMemo_sound
packet_cell prefix6c160 6 4128767 4194304 12 0 fiveMemo_sound
packet_cell prefix6c161 6 131071 1048576 14 0 fiveMemo_sound
packet_cell prefix6c162 6 655359 4194304 12 0 fiveMemo_sound
packet_cell prefix6c163 6 2752511 4194304 12 0 fiveMemo_sound
packet_cell prefix6c164 6 1703935 2097152 13 0 fiveMemo_sound
packet_cell prefix6c165 6 393215 2097152 13 0 fiveMemo_sound
packet_cell prefix6c166 6 1441791 2097152 13 0 fiveMemo_sound
packet_cell prefix6c167 6 917503 1048576 14 0 fiveMemo_sound
packet_cell prefix6c168 6 262143 2097152 13 0 fiveMemo_sound
packet_cell prefix6c169 6 1310719 2097152 13 0 fiveMemo_sound
packet_cell prefix6c170 6 786431 2097152 13 0 fiveMemo_sound
packet_cell prefix6c171 6 1835007 4194304 12 0 fiveMemo_sound
packet_cell prefix6c172 6 3932159 4194304 12 0 fiveMemo_sound
packet_cell prefix6c173 6 524287 4194304 12 0 fiveMemo_sound
packet_cell prefix6c174 6 2621439 4194304 12 0 fiveMemo_sound
packet_cell prefix6c175 6 1572863 4194304 12 0 fiveMemo_sound
packet_cell prefix6c176 6 3670015 4194304 12 0 fiveMemo_sound
packet_cell prefix6c177 6 1048575 8388608 11 0 fiveMemo_sound
packet_cell prefix6c178 6 5242879 8388608 11 0 fiveMemo_sound
packet_cell prefix6c179 6 3145727 4194304 12 0 fiveMemo_sound
packet_cell prefix6c180 6 2097151 8388608 11 0 fiveMemo_sound
packet_cell prefix6c181 6 6291455 8388608 11 0 fiveMemo_sound
packet_cell prefix6c182 6 4194303 16777216 10 0 fiveMemo_sound
packet_cell prefix6c183 6 12582911 16777216 10 0 fiveMemo_sound
packet_cell prefix6c184 6 8388607 33554432 9 0 fiveMemo_sound
packet_cell prefix6c185 6 25165823 33554432 9 0 fiveMemo_sound
packet_cell prefix6c186 6 16777215 33554432 9 0 fiveMemo_sound
packet_cell prefix6c187 6 33554431 67108864 8 0 fiveMemo_sound
packet_cell prefix6c188 6 67108863 67108864 8 0 fiveMemo_sound

private theorem highSixCover : PacketBound 6 63 64 28 0 :=
  (splitPacket
    (splitPacket prefix6c0 (splitPacket prefix6c1 (splitPacket
    (splitPacket prefix6c2 (splitPacket (splitPacket
    (splitPacket prefix6c3 (splitPacket
    (splitPacket prefix6c4 (splitPacket (splitPacket (splitPacket
    (splitPacket prefix6c5 (splitPacket prefix6c6 prefix6c7)) prefix6c8) prefix6c9) prefix6c10)) prefix6c11)) prefix6c12) prefix6c13)) prefix6c14))) (splitPacket (splitPacket
    (splitPacket prefix6c15 (splitPacket prefix6c16
    (splitPacket prefix6c17 (splitPacket
    (splitPacket prefix6c18 (splitPacket prefix6c19 (splitPacket (splitPacket (splitPacket (splitPacket (splitPacket
    (splitPacket prefix6c20 (splitPacket prefix6c21 prefix6c22)) prefix6c23) prefix6c24) prefix6c25) prefix6c26) prefix6c27))) prefix6c28)))) (splitPacket prefix6c29 prefix6c30)) (splitPacket (splitPacket
    (splitPacket prefix6c31 (splitPacket prefix6c32
    (splitPacket prefix6c33 (splitPacket
    (splitPacket prefix6c34 (splitPacket prefix6c35 (splitPacket prefix6c36 prefix6c37))) prefix6c38))))
    (splitPacket prefix6c39 (splitPacket prefix6c40
    (splitPacket prefix6c41 (splitPacket (splitPacket
    (splitPacket prefix6c42 (splitPacket prefix6c43 (splitPacket
    (splitPacket prefix6c44 (splitPacket
    (splitPacket prefix6c45 (splitPacket prefix6c46 prefix6c47)) prefix6c48)) prefix6c49))) prefix6c50) prefix6c51))))) (splitPacket (splitPacket
    (splitPacket prefix6c52 (splitPacket
    (splitPacket prefix6c53 (splitPacket prefix6c54 (splitPacket (splitPacket
    (splitPacket prefix6c55 (splitPacket prefix6c56
    (splitPacket prefix6c57 (splitPacket (splitPacket prefix6c58 prefix6c59) prefix6c60)))) prefix6c61) prefix6c62))) prefix6c63))
    (splitPacket prefix6c64 (splitPacket prefix6c65
    (splitPacket prefix6c66 (splitPacket (splitPacket
    (splitPacket prefix6c67 (splitPacket prefix6c68 prefix6c69)) prefix6c70) prefix6c71))))) (splitPacket (splitPacket
    (splitPacket prefix6c72 (splitPacket
    (splitPacket prefix6c73 (splitPacket prefix6c74 (splitPacket (splitPacket prefix6c75 prefix6c76) prefix6c77))) prefix6c78))
    (splitPacket prefix6c79 (splitPacket (splitPacket
    (splitPacket prefix6c80 (splitPacket prefix6c81 (splitPacket (splitPacket
    (splitPacket prefix6c82 (splitPacket (splitPacket prefix6c83 prefix6c84) prefix6c85)) prefix6c86) prefix6c87))) prefix6c88) prefix6c89))) (splitPacket (splitPacket
    (splitPacket prefix6c90 (splitPacket prefix6c91 (splitPacket (splitPacket
    (splitPacket prefix6c92 (splitPacket prefix6c93 (splitPacket (splitPacket (splitPacket prefix6c94 prefix6c95) prefix6c96) prefix6c97))) prefix6c98) prefix6c99)))
    (splitPacket prefix6c100 (splitPacket (splitPacket
    (splitPacket prefix6c101 (splitPacket prefix6c102 prefix6c103)) prefix6c104) prefix6c105))) (splitPacket (splitPacket
    (splitPacket prefix6c106 (splitPacket prefix6c107 (splitPacket (splitPacket prefix6c108 prefix6c109) prefix6c110)))
    (splitPacket prefix6c111 (splitPacket prefix6c112 (splitPacket
    (splitPacket prefix6c113 (splitPacket prefix6c114
    (splitPacket prefix6c115 (splitPacket (splitPacket prefix6c116 prefix6c117) prefix6c118)))) prefix6c119)))) (splitPacket (splitPacket
    (splitPacket prefix6c120 (splitPacket (splitPacket
    (splitPacket prefix6c121 (splitPacket
    (splitPacket prefix6c122 (splitPacket prefix6c123 prefix6c124)) prefix6c125)) prefix6c126) prefix6c127)) (splitPacket (splitPacket prefix6c128 prefix6c129)
    (splitPacket prefix6c130 (splitPacket prefix6c131 prefix6c132)))) (splitPacket (splitPacket (splitPacket (splitPacket prefix6c133 prefix6c134) (splitPacket prefix6c135 prefix6c136))
    (splitPacket prefix6c137 (splitPacket
    (splitPacket prefix6c138 (splitPacket prefix6c139 (splitPacket (splitPacket prefix6c140 prefix6c141) prefix6c142))) prefix6c143))) (splitPacket (splitPacket
    (splitPacket prefix6c144 (splitPacket prefix6c145
    (splitPacket prefix6c146 (splitPacket prefix6c147 (splitPacket prefix6c148 prefix6c149))))) (splitPacket (splitPacket prefix6c150 prefix6c151) prefix6c152)) (splitPacket (splitPacket (splitPacket (splitPacket prefix6c153 prefix6c154) prefix6c155)
    (splitPacket prefix6c156 (splitPacket prefix6c157
    (splitPacket prefix6c158 (splitPacket prefix6c159 prefix6c160))))) (splitPacket (splitPacket
    (splitPacket prefix6c161 (splitPacket (splitPacket prefix6c162 prefix6c163) prefix6c164)) (splitPacket (splitPacket prefix6c165 prefix6c166) prefix6c167)) (splitPacket (splitPacket (splitPacket prefix6c168 prefix6c169)
    (splitPacket prefix6c170 (splitPacket prefix6c171 prefix6c172))) (splitPacket (splitPacket (splitPacket prefix6c173 prefix6c174) (splitPacket prefix6c175 prefix6c176)) (splitPacket (splitPacket (splitPacket prefix6c177 prefix6c178) prefix6c179) (splitPacket (splitPacket prefix6c180 prefix6c181) (splitPacket (splitPacket prefix6c182 prefix6c183) (splitPacket (splitPacket prefix6c184 prefix6c185)
    (splitPacket prefix6c186 (splitPacket prefix6c187 prefix6c188))))))))))))))))))))
-- END SIX PACKETS

private theorem prefix_five_84 {m A : ℕ} (tail : (prefix5% OpenBudget) 84 m A)
    (room : 1000 ≤ A) : (prefix5% OpenBudget) 36 (m+5) (150+A) := by
  intro x y cs path cap len
  by_cases short : cs.length ≤ 4
  · have small := (prefix5% tail_budget) 36 4 20
      (fun j hj => by interval_cases j <;> decide +kernel) path cap short
    omega
  let a := cs.take 5
  let b := cs.drop 5
  have split : a++b=cs := List.take_append_drop _ _
  obtain ⟨z,left,right⟩ := (prefix6% block_split) (split.symm ▸ path)
  have alen : a.length=5 := by simp [a]; omega
  have blen : b.length ≤ m := by simp [b]; omega
  have init := sparseFive left cap alen
  have last := tail right init.2 blen
  rw [←split]
  simpa only [circuitOdds,List.map_append,List.sum_append] using
    ((Nat.add_le_add init.1 last).trans (Nat.add_le_add_right (by decide : 130≤150) A))

-- BEGIN SIX PREFIX
private theorem lowAfterSmallRise {x y : ℕ} {a : Circuit} (fit : a.Fits x y)
    (small : x < 2^34) (short : a.rise ≤ 5) : y < 2^36 := by
  obtain ⟨d, _, fall, start, finish, _⟩ := fit
  have f : 2 ≤ 2^a.fall := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) fall
  have h : (2*y+1)*2^a.rise ≤ 3^a.rise*(x+1) := calc
    _ ≤ (2^a.fall*y+1)*2^a.rise :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ f) _)
    _ = _ := by rw [finish,start]; ring
  generalize a.rise=k at short h
  interval_cases k <;> norm_num at h <;> omega

private theorem six34_from_progressions : PrefixCap 34 6 150 := by
  intro x z cs p low len
  have path := p
  cases p with
  | nil => simp at len
  | @cons x y z a ds fit rest =>
    by_cases short : a.rise ≤ 5
    · have h := sparseFive rest (lowAfterSmallRise fit low short) (by simpa using len)
      simp only [circuitOdds,List.map_cons,List.sum_cons] at h ⊢
      exact ⟨by omega,h.2⟩
    · have mult : 64 ∣ x+1 := fit.choose_spec.2.2.1 ▸
        dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 6 ≤ a.rise)) _
      have eq : 63+64*(x/64)=x := by omega
      have h := highSixCover (q:=x/64) (by omega) (eq.symm ▸ path) len
      simpa only [Nat.zero_add] using h

private theorem prefix_six_84 {m A : ℕ} (tail : (prefix5% OpenBudget) 84 m A)
    (room : 1000 ≤ A) : (prefix5% OpenBudget) 34 (m+6) (150+A) := by
  intro x y cs path cap len
  by_cases short : cs.length ≤ 5
  · have small := (prefix5% tail_budget) 34 5 25
      (fun j hj => by interval_cases j <;> decide +kernel) path cap short
    omega
  let a := cs.take 6
  let b := cs.drop 6
  have split : a++b=cs := List.take_append_drop _ _
  obtain ⟨z,left,right⟩ := (prefix6% block_split) (split.symm ▸ path)
  have alen : a.length=6 := by simp [a]; omega
  have blen : b.length ≤ m := by simp [b]; omega
  have init := six34_from_progressions left cap alen
  have last := tail right init.2 blen
  rw [←split]
  simpa only [circuitOdds,List.map_append,List.sum_append] using Nat.add_le_add init.1 last
-- END SIX PREFIX

end SparsePrefix

-- BEGIN ROTATION
section Rotation

set_option quotPrecheck false
set_option maxRecDepth 8192

open Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave5A Collatz.Wave5AGrowth Collatz.Wave6.HighCircuitExclusions
open Collatz.Theory.PadeSmoothSeparation Collatz.Theory.ChebyshevAndSharpPade

local elab "rotDecl% " mod:ident n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore mod.getId.eraseMacroScopes n.getId.eraseMacroScopes)

local notation "δbounds" => (rotDecl% Collatz.Wave6.HighCircuitExclusions
  Collatz.Wave6.HighCircuitExclusions.delta_microunits)
local notation "edgeR" => (rotDecl% Collatz.Wave6.HighCircuitExclusions
  Collatz.Wave6.HighCircuitExclusions.block_edge)
local notation "hnR" => (rotDecl% Collatz.Wave6.HighCircuitExclusions
  Collatz.Wave6.HighCircuitExclusions.block_height_nonneg)

private abbrev MaxPower (A J : ℕ) : Prop := ∀ {t D k m d e : ℕ},
  0 < D → 0 < d → 0 < e → t = 3^k*d → t+D = 2^m*e → t ≤ 2^A*(max D (max d e))^J

private abbrev Window (A J : ℝ) := ∀ {x y z : ℕ} {a b : Circuit},
  a.Fits x y → b.Fits y z → bitHeight x ≤ A+J*(a.fall:ℝ) ∨
    bitHeight x ≤ A+J*max (cofactorBits a x) (cofactorBits b y)

/- Taking logarithms of the full numerator 3^k d retains the first rise. -/
private theorem scaledWindow {A J : ℕ} {B L : ℝ} (sep : MaxPower A J)
    (coef : J + (delta-1) ≤ delta*L) (offset : A ≤ delta*B) : Window B L := by
  intro x y z a b f g
  let D := 2^a.fall-1
  let t := 3^a.rise*cofactor a x
  let M := max D (max (cofactor a x) (cofactor b y))
  let R := max (a.fall:ℝ) (max (cofactorBits a x) (cofactorBits b y))
  have d := δbounds
  have dp : 0 < delta := by linarith [d.1]
  have dz : 0 ≤ delta-1 := by linarith [d.1]
  have ca := (rotDecl% Collatz.Wave6.HighCircuitExclusions
    Collatz.Wave6.HighCircuitExclusions.cofactor_pos_of_fit) f
  have cb := (rotDecl% Collatz.Wave6.HighCircuitExclusions
    Collatz.Wave6.HighCircuitExclusions.cofactor_pos_of_fit) g
  have dd : 0 < D := by
    have := one_lt_pow₀ (by decide : 1 < (2:ℕ)) f.choose_spec.2.1.ne'
    dsimp [D]; omega
  have tp : 0 < t := Nat.mul_pos (by positivity) ca
  have mp : 0 < M := dd.trans_le (le_max_left ..)
  have eq := (rotDecl% Collatz.Wave6.HighCircuitExclusions
    Collatz.Wave6.HighCircuitExclusions.consecutive_factors) f g
  have base : (1:ℝ) < 2 := by norm_num
  have fall : Real.logb 2 D ≤ a.fall := calc
    _ ≤ Real.logb 2 ((2:ℝ)^a.fall) := Real.logb_le_logb_of_le base (by exact_mod_cast dd)
      (by exact_mod_cast (Nat.sub_le (2^a.fall) 1))
    _ = _ := by rw [Real.logb_pow, Real.logb_self_eq_one base, mul_one]
  have maxCap : Real.logb 2 M ≤ R := by
    rcases le_total (max (cofactor a x) (cofactor b y)) D with hh | hh
    · simpa only [M,max_eq_left hh] using fall.trans (le_max_left .. : (a.fall:ℝ) ≤ R)
    · dsimp only [M]; rw [max_eq_right hh]
      rcases le_total (cofactor a x) (cofactor b y) with he | he
      · rw [max_eq_right he]
        exact (le_max_right ..).trans (le_max_right .. : _ ≤ R)
      · rw [max_eq_left he]
        exact (le_max_left ..).trans (le_max_right .. : _ ≤ R)
  have ht : Real.logb 2 t ≤ A+J*R :=
    ((rotDecl% Collatz.Theory.ChebyshevAndSharpPade
      Collatz.Theory.ChebyshevAndSharpPade.logb_of_product) tp mp (sep dd ca cb rfl eq.symm)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left maxCap (Nat.cast_nonneg J)))
  have cf : cofactorBits a x ≤ R := (le_max_left ..).trans (le_max_right ..)
  have first := (rotDecl% Collatz.Wave5.UnconditionalCircuits Collatz.Wave5AGrowth.height_factor) f
  have id : Real.logb 2 t = (a.rise:ℝ)*delta+cofactorBits a x := by
    simp only [t, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.logb_mul
      (by positivity : (3:ℝ)^a.rise ≠ 0) (by exact_mod_cast ca.ne' : (cofactor a x:ℝ) ≠ 0), Real.logb_pow]
    rfl
  rw [id] at ht
  have rp : 0 ≤ R := (Nat.cast_nonneg _).trans (le_max_left ..)
  have bound : bitHeight x ≤ B+L*R := by
    apply le_of_mul_le_mul_left (a:=delta) _ dp
    nlinarith only [ht,offset,mul_le_mul_of_nonneg_left cf dz,
      mul_le_mul_of_nonneg_right coef rp,congrArg (delta*·) first]
  rcases le_total (max (cofactorBits a x) (cofactorBits b y)) (a.fall:ℝ) with h | h
  · exact Or.inl (by simpa only [R,max_eq_left h] using bound)
  · exact Or.inr (by simpa only [R,max_eq_right h] using bound)

private theorem directWindow {x y z : ℕ} {a b : Circuit} (f : a.Fits x y) (g : b.Fits y z) :
    bitHeight x ≤ 2610+14*(a.fall:ℝ) ∨
    bitHeight x ≤ 15*max (cofactorBits a x) (cofactorBits b y) := by
  apply Or.imp id (by simp) (circuitWindow_of_movingShift (A:=2610) (B:=14) (F:=0) (C:=15)
    (by norm_num) ?_ f g)
  intro t D k m d e ht hD _ _ hd he hT hV
  simpa using logb_window_of_pow_window ht hD (moving_shift_effective_window hD hd he hT hV)

/-- Composition of the exponent-fifteen alternative with Wave 6A's general
overlap theorem. Its named specialization uses different window constants. -/
theorem direct_window_triple {x y z w : ℕ} {a b c : Circuit}
    (f : a.Fits x y) (g : b.Fits y z) (h : c.Fits z w) :
    bitHeight w ≤ delta^2*(delta-(delta-1)/15)*bitHeight x+delta^2*(1+(delta-1)/15*2610) :=
  three_circuit_of_separation_windows (by norm_num) (by norm_num) (by norm_num)
    f g h (directWindow f g) (directWindow g h)

private theorem effectiveWindow : Window 110 (921/100) := by
  intro x y z a b f g
  have d := δbounds
  exact scaledWindow (B:=110) (L:=921/100) (@moving_shift_effective_pow) (by push_cast; linarith [d.1])
    (by push_cast; linarith [d.1]) f g

/- Keep the constant on both branches of the moving-shift estimate. It costs
an additive error at either edge while retaining the exponent J. -/
private theorem paidEdge {A J : ℝ} (hJ : 1 ≤ J) (win : Window A J)
    {x y z : ℕ} {a b : Circuit} (f : a.Fits x y) (g : b.Fits y z) :
    let s := (delta-1)/(J:ℝ)
    let C := 1+s*A
    bitHeight y ≤ (delta-s)*bitHeight x+C ∨
      bitHeight z ≤ delta*bitHeight y-s*bitHeight x+C := by
  let s := (delta-1)/(J:ℝ)
  have d := δbounds
  have jp : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have sp : 0 ≤ s := div_nonneg (by linarith [d.1]) (by linarith)
  have id : s*J=delta-1 := div_mul_cancel₀ _ (by linarith)
  have ha := (rotDecl% Collatz.Wave6.HighCircuitExclusions
    Collatz.Wave6.HighCircuitExclusions.step_dyadic_loss) f
  have hb := (rotDecl% Collatz.Wave6.HighCircuitExclusions
    Collatz.Wave6.HighCircuitExclusions.step_dyadic_loss) g
  have uf := (rotDecl% Collatz.Wave6.HighCircuitExclusions
    Collatz.Wave6.HighCircuitExclusions.paid_nonnegative) f
  have oneA : (1:ℝ) ≤ a.fall := by exact_mod_cast f.choose_spec.2.1
  have oneB : (1:ℝ) ≤ b.fall := by exact_mod_cast g.choose_spec.2.1
  change bitHeight y ≤ (delta-s)*bitHeight x+(1+s*A) ∨
    bitHeight z ≤ delta*bitHeight y-s*bitHeight x+(1+s*A)
  rcases win f g with gap | cof
  · left
    have ss : s*J ≤ 1 := by rw [id]; linarith [d.2]
    nlinarith only [mul_le_mul_of_nonneg_left gap sp,ha,uf,
      mul_le_mul_of_nonneg_right ss (Nat.cast_nonneg (α:=ℝ) a.fall)]
  · have cost := mul_le_mul_of_nonneg_left cof sp
    rw [mul_add, ← mul_assoc, id] at cost
    rcases le_total (cofactorBits a x) (cofactorBits b y) with hh | hh
    · right
      rw [max_eq_right hh] at cost
      linarith only [cost,hb,oneB]
    · left
      rw [max_eq_left hh] at cost
      nlinarith only [cost,ha,oneA]

private theorem maxPowerTriple {A J : ℝ} (hA : 0 ≤ A) (hJ : 1 ≤ J) (win : Window A J)
    {x y z w : ℕ} {a b c : Circuit}
    (f : a.Fits x y) (g : b.Fits y z) (h : c.Fits z w) :
    let s := (delta-1)/(J:ℝ)
    bitHeight w ≤ delta^2*(delta-s)*bitHeight x+(delta+1)*(1+s*A) := by
  let s := (delta-1)/(J:ℝ)
  let C := 1+s*A
  have d := δbounds
  have dp : 0 ≤ delta := by linarith [d.1]
  have jp : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have sp : 0 ≤ s := div_nonneg (by linarith [d.1]) (by linarith)
  have ks : 0 ≤ delta-s := by
    have := div_le_self (by linarith [d.1] : 0 ≤ delta-1) jp
    dsimp [s]; linarith
  have cp : 0 ≤ C := add_nonneg zero_le_one (mul_nonneg sp hA)
  have dsq : delta^2 ≤ delta+1 := by
    have hi := pow_le_pow_left₀ dp d.2.le 2
    linarith [d.1]
  have dx := (edgeR f).2
  have dy := (edgeR g).2
  have dz := (edgeR h).2
  change bitHeight w ≤ delta^2*(delta-s)*bitHeight x+(delta+1)*C
  rcases paidEdge hJ win f g with e1 | e2
  · change bitHeight y ≤ (delta-s)*bitHeight x+C at e1
    nlinarith only [dz,mul_le_mul_of_nonneg_left dy dp,
      mul_le_mul_of_nonneg_left e1 (sq_nonneg delta),mul_le_mul_of_nonneg_right dsq cp]
  rcases paidEdge hJ win g h with e3 | e4
  · change bitHeight z ≤ (delta-s)*bitHeight y+C at e3
    nlinarith only [dz,mul_le_mul_of_nonneg_left e3 dp,
      mul_le_mul_of_nonneg_left dx (mul_nonneg dp ks),cp]
  · change bitHeight z ≤ delta*bitHeight y-s*bitHeight x+C at e2
    change bitHeight w ≤ delta*bitHeight z-s*bitHeight y+C at e4
    have pos : 0 ≤ delta^2-s := by nlinarith only [ks, mul_nonneg dp (by linarith [d.1] : 0 ≤ delta-1)]
    have gain := mul_nonneg (mul_nonneg (mul_nonneg dp (by linarith [d.2] : 0 ≤ 2-delta)) sp) (hnR x)
    nlinarith only [e4,mul_le_mul_of_nonneg_left e2 dp,mul_le_mul_of_nonneg_left dx pos,gain]

private theorem tripleCoeff {j q : ℝ} (hj : 1 ≤ j)
    (chk : (1584963/1000000:ℝ)^2 * ((1584963/1000000)-(1584963/1000000-1)/j) ≤ q^3) :
    delta^2*(delta-(delta-1)/j) ≤ q^3 := by
  have d := δbounds
  have dp : 0 ≤ delta := by linarith [d.1]
  have jp : 0 < j := by linarith
  apply le_trans _ chk
  apply mul_le_mul (pow_le_pow_left₀ dp d.2.le 2) _ _ (sq_nonneg _)
  · apply (le_of_mul_le_mul_right (a:=j) _ jp)
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ jp.ne',div_mul_cancel₀ _ jp.ne']
    nlinarith only [mul_nonneg (sub_nonneg.mpr d.2.le) (sub_nonneg.mpr hj)]
  · have := div_le_self (by linarith [d.1] : 0 ≤ delta-1) hj
    linarith

/-- T8's exponent fourteen, used at both boundaries with its additive constant. -/
theorem effective_triple_height {x y z w : ℕ} {a b c : Circuit}
    (f : a.Fits x y) (g : b.Fits y z) (h : c.Fits z w) :
    bitHeight w ≤ (1563503/1000000:ℝ)^3*bitHeight x+21 := by
  have cap := maxPowerTriple (by norm_num) (by norm_num) effectiveWindow f g h
  have coeff := tripleCoeff (j:=921/100) (q:=1563503/1000000) (by norm_num) (by norm_num)
  have d := δbounds
  have add : (delta+1)*(1+(delta-1)/(921/100)*110) ≤ 21 := calc
    _ ≤ (1584963/1000000+1:ℝ)*(1+(1584963/1000000-1)/(921/100)*110) :=
      mul_le_mul (by linarith [d.2]) (by linarith [d.2]) (by linarith [d.1]) (by norm_num)
    _ ≤ _ := by norm_num
  exact cap.trans (add_le_add (mul_le_mul_of_nonneg_right coeff (hnR x)) add)

private theorem triplePath {q C : ℝ} (hq : 1 < q) (hC : 0 ≤ C)
    (block : ∀ {u v z w : ℕ} {a b c : Circuit}, a.Fits u v → b.Fits v z → c.Fits z w →
      bitHeight w ≤ q^3*bitHeight u+C)
    {x z : ℕ} {cs : List Circuit} (p : CircuitPath x cs z) (hx : 0 < x) :
    let B := delta^2 * (1+C/(q^3-1)) * bitHeight x * q^cs.length
    bitHeight z ≤ B ∧ (circuitOdds cs:ℝ) ≤ cs.length*B := by
  have trip {u v : ℕ} {as : List Circuit} (path : CircuitPath u as v) (len : as.length = 3) :
      bitHeight v ≤ q^3*bitHeight u+C := by
    cases path with
    | nil => simp at len
    | cons f r =>
      cases r with
      | nil => simp at len
      | cons g l =>
        cases l with
        | nil => simp at len
        | cons h t =>
          cases t with
          | nil => exact block f g h
          | cons _ _ => simp at len
  have cap := affine_block_chain (r:=3) (by decide) (one_lt_pow₀ hq (by decide : (3:ℕ)≠0))
    hC (@trip) p hx
  simpa only [show (3:ℕ)-1=2 by decide,
    Real.pow_rpow_inv_natCast (by linarith : 0 ≤ q) (by decide : (3:ℕ) ≠ 0)] using cap

theorem effective_overlap_growth {x z : ℕ} {cs : List Circuit} (p : CircuitPath x cs z) (hx : 0<x) :
    let q : ℝ := 1563503/1000000
    let B := delta^2*(1+21/(q^3-1))*bitHeight x*q^cs.length
    bitHeight z ≤ B ∧ (circuitOdds cs:ℝ) ≤ cs.length*B :=
  triplePath (by norm_num) (by norm_num) (@effective_triple_height) p hx

/-- The PNT supplies a uniform constant at the smaller triple base. -/
theorem pnt_overlap_growth : ∃ B : ℝ, 0 < B ∧ ∀ {x z : ℕ} {cs : List Circuit},
    CircuitPath x cs z → 0 < x → (circuitOdds cs:ℝ) ≤
      cs.length*(B*bitHeight x*(1552056/1000000:ℝ)^cs.length) := by
  obtain ⟨A, sep⟩ := moving_shift_sharp_pow
  let C := (delta+1)*(1+(delta-1)/(605/100)*A)
  have d := δbounds
  have dp : 0 < delta := by linarith [d.1]
  have ds : 0 ≤ delta-1 := by linarith [d.1]
  have cp : 0 ≤ C := by dsimp [C]; positivity
  have coeff := tripleCoeff (j:=605/100) (q:=1552056/1000000) (by norm_num) (by norm_num)
  have h {u v z w : ℕ} {a b c : Circuit} (f : a.Fits u v) (g : b.Fits v z) (h : c.Fits z w) :
      bitHeight w ≤ (1552056/1000000:ℝ)^3*bitHeight u+C := by
    have win : Window (A:ℝ) (605/100) := by
      intro x y z a b f g
      exact scaledWindow (B:=(A:ℝ)) (L:=605/100) (@sep) (by push_cast; linarith [d.1])
        (by nlinarith only [mul_nonneg ds (Nat.cast_nonneg (α:=ℝ) A)]) f g
    have cap := maxPowerTriple (Nat.cast_nonneg _) (by norm_num) win f g h
    exact cap.trans (add_le_add (mul_le_mul_of_nonneg_right coeff (hnR u)) le_rfl)
  refine ⟨delta^2*(1+C/((1552056/1000000:ℝ)^3-1)), ?_, fun p hx => ?_⟩
  · have : (0:ℝ) < (1552056/1000000:ℝ)^3-1 := by norm_num
    positivity
  · exact (triplePath (by norm_num) cp (@h) p hx).2

local notation "next₁" => (rotDecl% Collatz.Wave7.FiftyPlusCircuits
  Collatz.Wave7.FiftyPlusCircuits.next₁)
private def next₂ (u : ℕ) := 2448595*u/1000000 + 10
private def next₃ (u : ℕ) := 3822049*u/1000000 + 22

local notation "upperRound" => (rotDecl% Collatz.Wave7.FiftyPlusCircuits
  Collatz.Wave7.FiftyPlusCircuits.upperRound)
local notation "oneHeight" => (rotDecl% Collatz.Wave7.FiftyPlusCircuits
  Collatz.Wave7.FiftyPlusCircuits.oneHeight)

/-- Keeping the first rise also sharpens T8's effective pair slope. -/
theorem effective_pair_height {x y z : ℕ} {a b : Circuit}
    (f : a.Fits x y) (g : b.Fits y z) : bitHeight z ≤ (2448595/1000000:ℝ)*bitHeight x+9 := by
  have hi := δbounds.2
  have lo := δbounds.1
  have cap := twoCircuit_of_separation_window (A:=110) (L:=921/100)
    (by norm_num) f g (effectiveWindow f g)
  have hs : delta^2-(delta-1)/(921/100) ≤ 2448595/1000000 := by
    nlinarith only [mul_self_lt_mul_self (by linarith only [lo] : 0 ≤ delta) hi, lo]
  linarith only [cap, mul_le_mul_of_nonneg_right hs (hnR x),hi]

private theorem pairHeight {x y z u : ℕ} {a b : Circuit} (f : a.Fits x y) (g : b.Fits y z)
    (h : bitHeight x ≤ u) : bitHeight z ≤ next₂ u := by
  have h₁ := effective_pair_height f g
  have h₂ := upperRound 2448595 1000000 u (by decide)
  simp only [next₂, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h₂ ⊢
  linarith

private theorem tripleHeight {x y z w u : ℕ} {a b c : Circuit}
    (f : a.Fits x y) (g : b.Fits y z) (h : c.Fits z w)
    (start : bitHeight x ≤ u) : bitHeight w ≤ next₃ u := by
  have rounded := upperRound 3822049 1000000 u (by decide)
  have coeff : (1563503/1000000:ℝ)^3 ≤ 3822049/1000000 := by norm_num
  have estimate := mul_le_mul coeff start
    ((rotDecl% Collatz.Wave6.HighCircuitExclusions
      Collatz.Wave6.HighCircuitExclusions.block_height_nonneg) x) (by norm_num)
  simp only [next₃, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at rounded ⊢
  linarith only [effective_triple_height f g h, rounded, estimate]

private def riseSum : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | n+1, a, b, c => a + riseSum n b c (min (next₁ c) (min (next₂ b) (next₃ a)))

/-- Integer majorant of the sum of rise lengths starting below a bit-height cap. -/
def effectiveRiseBudget (m bits : ℕ) : ℕ :=
  riseSum m bits (next₁ bits) (min (next₁ (next₁ bits)) (next₂ bits))

private theorem riseSum_bounds {m a b c x z : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs z) (sz : cs.length ≤ m) (ha : bitHeight x ≤ a)
    (hb : ∀ {i : Circuit} {y : ℕ} (_ : i.Fits x y), bitHeight y ≤ b)
    (hc : ∀ {i j : Circuit} {y v : ℕ} (_ : i.Fits x y) (_ : j.Fits y v), bitHeight v ≤ c) :
    circuitOdds cs ≤ riseSum m a b c := by
  induction m generalizing a b c x cs with
  | zero => obtain rfl : cs = [] := List.length_eq_zero_iff.mp (by omega)
            simp [circuitOdds, riseSum]
  | succ m ih =>
    cases p with
    | nil => simp [circuitOdds]
    | @cons x y z i cs f tail =>
      have h₀ := (rotDecl% Collatz.Wave6.HighCircuitExclusions
        Collatz.Wave6.HighCircuitExclusions.block_edge) f
      have hr : i.rise ≤ a := by exact_mod_cast h₀.1.trans ha
      apply Nat.add_le_add hr
      apply ih tail (by simpa using sz) (hb f) (fun g => hc f g)
      intro j k v w g h
      rw [Nat.cast_min, Nat.cast_min]
      exact le_min (oneHeight h (hc f g))
        (le_min (pairHeight g h (hb f)) (tripleHeight f g h ha))

theorem open_overlap_rise_budget {m bits x z : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs z) (sz : cs.length ≤ m) (base : bitHeight x ≤ bits) :
    circuitOdds cs ≤ effectiveRiseBudget m bits := by
  apply riseSum_bounds p sz base (fun f => oneHeight f base)
  intro i j y v f g
  rw [Nat.cast_min]
  exact le_min (oneHeight g (oneHeight f base)) (pairHeight f g base)

/-- Rotation converts any violation of the open budget into a common valley floor. -/
private theorem overlap_rotated_floor {m bits x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (size : cs.length ≤ m) (big : effectiveRiseBudget m bits < circuitOdds cs) :
    ∀ v ∈ circuitValleys x cs, 2^bits ≤ v := by
  intro v hv
  by_contra! small
  obtain ⟨a,b,rfl,pre,post⟩ := (rotDecl% Collatz.Wave5.UnconditionalCircuits
    Collatz.Wave5A.rotateAt) p hv
  have turn := (rotDecl% Collatz.Wave5.UnconditionalCircuits Collatz.Wave5A.joinPath) post pre
  have cap : bitHeight v ≤ bits := by
    change Real.logb 2 ((v:ℝ)+1) ≤ bits
    have bound := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity : 0 < (v:ℝ)+1)
      (by exact_mod_cast (show v+1 ≤ 2^bits by omega) : (v:ℝ)+1 ≤ (2:ℝ)^bits)
    simpa only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2), mul_one] using bound
  have cost := open_overlap_rise_budget turn (by simpa [List.length_append, add_comm] using size) cap
  rw [show circuitOdds (b++a) = circuitOdds (a++b) by simp [circuitOdds, add_comm]] at cost
  omega

private theorem finiteBudget {m bits x U P Q : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ m) (old : circuitOdds cs < U)
    (coprime : IsCoprime (Q:ℤ) (P:ℤ)) (qbig : U ≤ Q) (cross : 2*m*Q ≤ 2^bits)
    (res : |(P:ℝ)*Real.log 2-Q*Real.log 3| ≤ 1/(10*(U:ℝ))) :
    circuitOdds cs ≤ effectiveRiseBudget m bits := by
  by_contra! big
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have hu : (0:ℝ) < U := by exact_mod_cast hk.trans old
  have hq : (0:ℝ) < Q := by exact_mod_cast hk.trans (old.trans_le qbig)
  have gap := EffectiveIrrationality.finite_gap_of_coprime_approximant (S:=(circuitSteps cs:ℤ))
    (K:=(circuitOdds cs:ℤ)) (u:=Real.log 2) (v:=Real.log 3) (G:=1/(2*(Q:ℝ))) coprime
    (by exact_mod_cast hk) (by exact_mod_cast old.trans_le qbig) (Real.log_pos (by norm_num)) (by
      push_cast
      have cal := mul_le_mul (by exact_mod_cast old.le : (circuitOdds cs:ℝ) ≤ U) res
        (abs_nonneg _) hu.le
      have qid : (Q:ℝ)*(1/(2*Q))=1/2 := by field_simp
      have uid : (U:ℝ)*(1/(10*U))=1/10 := by field_simp
      rw [qid]; rw [uid] at cal
      linarith only [cal,Real.log_two_gt_d9])
  push_cast at gap
  obtain ⟨pos,_,hi⟩ := circuit_log_gap p ne (by positivity) (overlap_rotated_floor p size big)
  change _ ≤ |logGap _ _| at gap
  rw [abs_of_pos pos] at gap
  have combined := (div_lt_div_iff₀ (by positivity : 0 < 2*(Q:ℝ))
    (by positivity : (0:ℝ) < ((2^bits:ℕ):ℝ))).mp (gap.trans_lt hi)
  have fail : 2^bits < 2*cs.length*Q := by
    rw [one_mul] at combined
    convert (show 2^bits < cs.length*(2*Q) by exact_mod_cast combined) using 1; ring
  exact (not_lt_of_ge cross) (fail.trans_le (Nat.mul_le_mul_right Q (Nat.mul_le_mul_left 2 size)))

/-- The T8 unit-prefactor inequality gives an integer valley test at exponent eighteen. -/
theorem eighteen_valley_test {x N : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (hk : 2 ≤ circuitOdds cs) (hn : 0<N)
    (floor : ∀ v ∈ circuitValleys x cs, N ≤ v) : N < cs.length * (circuitOdds cs)^18 := by
  obtain ⟨pos, _, high⟩ := circuit_log_gap p ne hn floor
  have low := two_log_power_bound_eighteen_of_two_le (circuitSteps cs) (circuitOdds cs) hk
  change _ ≤ |logGap _ _| at low
  rw [abs_of_pos pos] at low
  have gap := (div_lt_div_iff₀ (by positivity : 0 < (circuitOdds cs:ℝ)^18)
    (by exact_mod_cast hn : (0:ℝ) < N)).mp (low.trans_lt high)
  simpa only [one_mul, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_lt] using gap

private theorem eighteenBudget {m bits x U V : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ m) (old : circuitOdds cs < U)
    (check : 1 ≤ effectiveRiseBudget m bits ∧ m*U^18 ≤ 2^bits ∧ effectiveRiseBudget m bits < V) :
    circuitOdds cs < V := by
  apply lt_of_le_of_lt _ check.2.2
  by_contra! big
  have base := check.1
  have test := eighteen_valley_test p ne (by omega) (by positivity) (overlap_rotated_floor p size big)
  have high := Nat.mul_le_mul size (Nat.pow_le_pow_left old.le 18)
  have cross := check.2.1
  omega

private def finiteScale : ℕ := 10 ^ 255
private def floorNineEighths : ℕ :=
  117783035656383454538794109470521705068480712564733141107348638794807720528133786929641528638208114949935615070203674283679447744586647971007591486629326935414142825881648428787826281817046899394115090287498329176573822409983297969313684866976958025828691
private def floor256Over243 : ℕ :=
  52116001139014018361630787052784021366548285768294774291968407759677509664512890478827841902689056396161702834776157157644140756412445350997356659244220642430006720710064645625587814769328588250273949338936426036185004212628095864181820410319972005191212

set_option maxRecDepth 8192 in
private theorem log_nine_eighths_enclosure :
    (floorNineEighths : ℝ) / finiteScale ≤ 2 * Real.log 3 - 3 * Real.log 2 ∧
    2 * Real.log 3 - 3 * Real.log 2 ≤ (floorNineEighths + 1 : ℝ) / finiteScale := by
  have h := EffectiveIrrationality.log_enclose_rational (u := 1/9) (n := 280)
    (lo := (floorNineEighths : ℚ) / finiteScale)
    (hi := (floorNineEighths + 1 : ℚ) / finiteScale) (by norm_num) (by norm_num) (by decide +kernel)
  have he : 1 - ((1/9 : ℚ) : ℝ) = 2^3 / 3^2 := by norm_num
  rw [he, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Rat.cast_add, Nat.cast_ofNat] at h
  constructor <;> linarith [h.1, h.2]

set_option maxRecDepth 8192 in
private theorem log_256_243_enclosure :
    (floor256Over243 : ℝ) / finiteScale ≤ 8 * Real.log 2 - 5 * Real.log 3 ∧
    8 * Real.log 2 - 5 * Real.log 3 ≤ (floor256Over243 + 1 : ℝ) / finiteScale := by
  have h := EffectiveIrrationality.log_enclose_rational (u := 13/256) (n := 208)
    (lo := (floor256Over243 : ℚ) / finiteScale)
    (hi := (floor256Over243 + 1 : ℚ) / finiteScale) (by norm_num) (by norm_num) (by decide +kernel)
  have he : 1 - ((13/256 : ℚ) : ℝ) = 3^5 / 2^8 := by norm_num
  rw [he, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Rat.cast_add, Nat.cast_ofNat] at h
  constructor <;> linarith [h.1, h.2]

private theorem rotation_logs :
    ((floorNineEighths:ℝ)/10^255 ≤ 2*Real.log 3-3*Real.log 2 ∧
     2*Real.log 3-3*Real.log 2 ≤ (floorNineEighths+1:ℝ)/10^255) ∧
    ((floor256Over243:ℝ)/10^255 ≤ 8*Real.log 2-5*Real.log 3 ∧
     8*Real.log 2-5*Real.log 3 ≤ (floor256Over243+1:ℝ)/10^255) := by
  simpa only [finiteScale, Nat.cast_pow, Nat.cast_ofNat] using
    And.intro log_nine_eighths_enclosure log_256_243_enclosure

theorem overlap_base_comparisons :
    (1563503/1000000:ℝ) < 1.57175 ∧ (1563503/1000000:ℝ) < Real.sqrt (24704/10000) ∧
    (1552056/1000000:ℝ) < 1.56435 ∧ (1552056/1000000:ℝ) < Real.sqrt (24472/10000) :=
  ⟨by norm_num, Real.lt_sqrt_of_sq_lt (by norm_num), by norm_num, Real.lt_sqrt_of_sq_lt (by norm_num)⟩

/-- Strict odd-step caps for all nonempty closed paths through each length.
The first cap uses exponent eighteen; the second uses a finite determinant. -/
theorem t8_rotation_ceilings {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ []) :
    (cs.length ≤ 100 → circuitOdds cs < 62880659463064718560933 ∧
      circuitOdds cs < 4351452849961374434704) ∧
    (cs.length ≤ 150 → circuitOdds cs < 455764713117840159687943375071764 ∧
      circuitOdds cs < 29318556700738394087332971661840) ∧
    (cs.length ≤ 200 → circuitOdds cs < 3000034967759513811413625237190812122903973 ∧
      circuitOdds cs < 189117696086951022772085742347560159461496) ∧
    (cs.length ≤ 300 → circuitOdds cs < 112404671420571404216590592152513936314626398550083634596402523 ∧
      circuitOdds cs < 6785336481938489794829998677486926035597969959233935297972355) ∧
    (cs.length ≤ 400 → circuitOdds cs < 3791462820189321455481770756213723621163176673020667902881350546846959103471923386 ∧
      circuitOdds cs < 224056205229497816568540249988970957968194201498846406069571729064170954935193017) ∧
    (cs.length ≤ 500 → circuitOdds cs < 120745295534199614694136723482703401296471469009094244047391866903307985924374714503062216259717801246 ∧
      circuitOdds cs < 7091942306616338057020990206086530997773727046605097543018897369426597122977775376772907694363748232) ∧
    (cs.length ≤ 600 → circuitOdds cs < 3698755184948621273361891819338434760623597262293762627803344515123067808924667779857690055505925700087677397721402302529 ∧
      circuitOdds cs < 214408708500192073380032488942691312801364680960977987136488104529733048933483870102471762486668129719703152085321343392) := by
  obtain ⟨⟨a,b⟩,c,d⟩ := rotation_logs
  unfold floorNineEighths at a b
  unfold floor256Over243 at c d
  push_cast at a b c d
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro size
    have seed := rotation_odd_ceiling (W:=176004028080358375521) (b:=3806)
      p ne size (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have step0 := eighteenBudget (bits:=1432) (V:=65713290786811197125104)
      p ne size seed (by decide +kernel)
    have step1 := eighteenBudget (bits:=1372) (V:=62969029589033168712116)
      p ne size step0 (by decide +kernel)
    have step2 := eighteenBudget (bits:=1370) (V:=62880659463064718560933)
      p ne size step1 (by decide +kernel)
    refine ⟨step2,lt_of_le_of_lt (finiteBudget (bits:=89) (P:=2727782575569043909543559)
      (Q:=1721039188200292347893905) p ne size step2
      (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel) ?_)
      (by decide +kernel)⟩
    rw [abs_le]
    constructor <;> linarith only [a,b,c,d]
  · intro size
    have seed := rotation_odd_ceiling (W:=1786477716683315076710459730566) (b:=5427)
      p ne size (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have step0 := eighteenBudget (bits:=2040) (V:=474097285480032487198787087562146)
      p ne size seed (by decide +kernel)
    have step1 := eighteenBudget (bits:=1962) (V:=456027077248457433761067130407431)
      p ne size step0 (by decide +kernel)
    have step2 := eighteenBudget (bits:=1961) (V:=455764713117840159687943375071764)
      p ne size step1 (by decide +kernel)
    refine ⟨step2,lt_of_le_of_lt (finiteBudget (bits:=120) (P:=3789838685449795842677579543142393)
      (Q:=2391121987886415887128773352409848) p ne size step2
      (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel) ?_)
      (by decide +kernel)⟩
    rw [abs_le]
    constructor <;> linarith only [a,b,c,d]
  · intro size
    have seed := rotation_odd_ceiling (W:=18133122673470192911619059446531252755444) (b:=7041)
      p ne size (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have step0 := eighteenBudget (bits:=2645) (V:=3113756571649893791567371923176767155437441)
      p ne size seed (by decide +kernel)
    have step1 := eighteenBudget (bits:=2549) (V:=3001089533044608637928224774037529474405544)
      p ne size step0 (by decide +kernel)
    have step2 := eighteenBudget (bits:=2548) (V:=3000034967759513811413625237190812122903973)
      p ne size step1 (by decide +kernel)
    refine ⟨step2,lt_of_le_of_lt (finiteBudget (bits:=154) (P:=49640751450516424688384944890954638315952916)
      (Q:=31319827079776296150692564373472726097745399) p ne size step2
      (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel) ?_)
      (by decide +kernel)⟩
    rw [abs_le]
    constructor <;> linarith only [a,b,c,d]
  · intro size
    have seed := rotation_odd_ceiling (W:=1868196662754749837014860456355887994780462367310634632769258) (b:=10259)
      p ne size (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have step0 := eighteenBudget (bits:=3852) (V:=116409961598635558605794648183155757457431339518615623761092949)
      p ne size seed (by decide +kernel)
    have step1 := eighteenBudget (bits:=3720) (V:=112431165403596886320354276365348998629529102181302094402672007)
      p ne size step0 (by decide +kernel)
    have step2 := eighteenBudget (bits:=3719) (V:=112404671420571404216590592152513936314626398550083634596402523)
      p ne size step1 (by decide +kernel)
    refine ⟨step2,lt_of_le_of_lt (finiteBudget (bits:=218) (P:=830341152090954301820310400079955726114089240281898879288130935)
      (Q:=523886938468985857873941286095792852119092176957705856203363869) p ne size step2
      (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel) ?_)
      (by decide +kernel)⟩
    rw [abs_le]
    constructor <;> linarith only [a,b,c,d]
  · intro size
    have seed := rotation_odd_ceiling (W:=192474227058215880832359796303491623258689600250491295249867846818833308933262422) (b:=13469)
      p ne size (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have step0 := eighteenBudget (bits:=5057) (V:=3923113174408937575451032032675963162916500378638854112239714048569932526770256448)
      p ne size seed (by decide +kernel)
    have step1 := eighteenBudget (bits:=4888) (V:=3792192040910482962944235281951837832859754646058237019848675782174345350157839843)
      p ne size step0 (by decide +kernel)
    have step2 := eighteenBudget (bits:=4887) (V:=3791462820189321455481770756213723621163176673020667902881350546846959103471923386)
      p ne size step1 (by decide +kernel)
    refine ⟨step2,lt_of_le_of_lt (finiteBudget (bits:=282) (P:=10486334756823866801665448641740375839661183610774536201462188895488425502255971310)
      (Q:=6616140603990691330381941321455441759719243296092131359787143146502697769325733659) p ne size step2
      (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel) ?_)
      (by decide +kernel)⟩
    rw [abs_le]
    constructor <;> linarith only [a,b,c,d]
  · intro size
    have seed := rotation_odd_ceiling (W:=19829993715453366870061397078679430967536439610940592753428929108107905781877761031150372920837315803) (b:=16675)
      p ne size (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have step0 := eighteenBudget (bits:=6259) (V:=124830128736147658724521144267579905010418502807290234524774697014425213619390028265650271247672503611)
      p ne size seed (by decide +kernel)
    have step1 := eighteenBudget (bits:=6054) (V:=120745295534199614694136723482703401296471469009094244047391866903307985924374714503062216259717801246)
      p ne size step0 (by decide +kernel)
    refine ⟨step1,lt_of_le_of_lt (finiteBudget (bits:=349) (P:=911603958004252067107668992586520159682773886360145046145428516023983191823989793599086213637854653849)
      (Q:=575158060578387991140875854633275080422219549235178460078884809295049879241524951494547145598001899140) p ne size step1
      (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel) ?_)
      (by decide +kernel)⟩
    rw [abs_le]
    constructor <;> linarith only [a,b,c,d]
  · intro size
    have seed := rotation_odd_ceiling (W:=2043019768231015315248035130376795138427936443385805642736569384392893513943350359621383689873629537771510081757155294522) (b:=19879)
      p ne size (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have step0 := eighteenBudget (bits:=7461) (V:=3822550667201578688338452739535542141859102912539877714717733715517143755005603171353875267062616722562342543325866892267)
      p ne size seed (by decide +kernel)
    have step1 := eighteenBudget (bits:=7220) (V:=3699202636775223181142214209476407609103105765495537210354083679315439105093113048527447502324117804734837307859715011916)
      p ne size step0 (by decide +kernel)
    have step2 := eighteenBudget (bits:=7219) (V:=3698755184948621273361891819338434760623597262293762627803344515123067808924667779857690055505925700087677397721402302529)
      p ne size step1 (by decide +kernel)
    refine ⟨step2,lt_of_le_of_lt (finiteBudget (bits:=412) (P:=9312066641917828578723988416068576355512914212374757325752961847367912456340999829497076744519795689611763984117479414576)
      (Q:=5875259911626204768761029272165536082775190349643465924970912801713553522756801840581945478342253715835216991465738583549) p ne size step2
      (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel) ?_)
      (by decide +kernel)⟩
    rw [abs_le]
    constructor <;> linarith only [a,b,c,d]

end Rotation

-- END ROTATION

-- BEGIN EXCLUSION
section ClosedExclusions
open Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability Collatz.Wave5A
open Collatz.Wave6.HighCircuitExclusions
set_option quotPrecheck false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

local elab "ex5% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.UnconditionalCircuits
      (`Collatz.Wave5A ++ n.getId.eraseMacroScopes))
local elab "ex6% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave6.HighCircuitExclusions
      (`Collatz.Wave6.HighCircuitExclusions ++ n.getId.eraseMacroScopes))
local elab "ex7% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave7.FiftyPlusCircuits
      (`Collatz.Wave7.FiftyPlusCircuits ++ n.getId.eraseMacroScopes))
local elab "exUnits% " b:num m:num s:num : term => do
  let B := b.getNat
  let M := m.getNat
  let stride := s.getNat
  let units := (List.range (B / stride + 1)).map fun i => Id.run do
    let k := stride*i+1
    let t := stride-1
    if B<k || B+t+2*k<M-t then return 0
    let h := M-t-k
    let a := (3:Nat)^k
    let mut bits := 1
    let mut x := 1
    for _ in List.range (h.log2+1) do
      bits := min h (2*bits)
      let modulus := (1:Nat) <<< bits
      let mask := modulus-1
      let residue := ((a &&& mask)*x) &&& mask
      x := (x*(2+modulus-residue)) &&& mask
    return x
  Lean.Meta.mkListLit (Lean.mkConst `Nat) (units.map Lean.mkNatLit)


local notation "Open₈" => (ex5% OpenBudget)

private noncomputable def unitsSeventh : List ℕ := exUnits% 6143000 7380001 550000
private theorem rowSeventh : (ex5% PairCeiling) 6143000 7380001 :=
  (ex7% groupedWith_sound) (s:=550000) (units:=unitsSeventh)
    (by decide) (by decide) (by decide +kernel)

private noncomputable def unitsEighth : List ℕ := exUnits% 10461000 12730017 1040000
private theorem rowEighth : (ex5% PairCeiling) 10461000 12730017 :=
  (ex7% groupedWith_sound) (s:=1040000) (units:=unitsEighth)
    (by decide) (by decide) (by decide +kernel)

private theorem transferBits {J B H r : ℕ} (hr : 3^(J%1000) ≤ 2^r)
    (room : 1585*(J/1000)+r+B ≤ J+H) : 4*3^J*2^B ≤ 9*2^J*2^H := by
  have hp : (3:ℕ)^J ≤ 2^(1585*(J/1000)+r) := calc
    _ = (3^1000)^(J/1000)*3^(J%1000) := by rw [←pow_mul, ←pow_add, Nat.div_add_mod]
    _ ≤ (2^1585)^(J/1000)*2^r := Nat.mul_le_mul
      (Nat.pow_le_pow_left (by decide +kernel : (3:ℕ)^1000 ≤ 2^1585) _) hr
    _ = _ := by rw [←pow_mul, ←pow_add]
  calc
    _ = 4*(3^J*2^B) := by ac_rfl
    _ ≤ 4*(2^(1585*(J/1000)+r)*2^B) := by gcongr
    _ ≤ 9*2^(J+H) := by
      rw [←pow_add]
      exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by decide) room)
    _ = _ := by rw [pow_add]; ac_rfl

/- Four smaller powers keep each exponentiation within the stock kernel's
primitive numeral limit. -/
private def halfPower (b n : ℕ) := b^(n/2)*b^(n-n/2)

private theorem halfPower_eq (b n : ℕ) : halfPower b n=b^n := by
  unfold halfPower
  rw [←pow_add, show n/2+(n-n/2)=n by omega]

private def splitPower (b n : ℕ) := halfPower b (n/2)*halfPower b (n-n/2)

private theorem splitPower_eq (b n : ℕ) : splitPower b n=b^n := by
  simp only [splitPower,halfPower_eq,←pow_add,show n/2+(n-n/2)=n by omega]

private def wideWindow (word needle length : ℕ) : ℕ → ℕ
  | 0 => splitPower 2 length-1
  | j+1 => wideWindow word needle length j &&&
      ((word >>> j) ^^^ (if needle.testBit j then 0 else splitPower 2 length-1))

private theorem wideWindow_eq (w n l h : ℕ) :
    wideWindow w n l h = (ex5% windowMask) w n l h := by
  induction h with
  | zero => exact congrArg (·-1) (splitPower_eq 2 l)
  | succ h ih =>
    change wideWindow w n l h &&& _ = (ex5% windowMask) w n l h &&& _
    rw [ih,splitPower_eq]

private def wideFast (B k h u guard : ℕ) : Bool :=
  let t := B-k+guard
  let w := h-t
  let T := splitPower 2 t
  decide (t ≤ h ∧ splitPower 2 (B-k) ≤ u%T) &&
    decide (wideWindow (u*splitPower 2 w) (u/T) h w=0)

private theorem wideFast_eq (B k h u g : ℕ) :
    wideFast B k h u g = (ex5% fastRow) B k h u g := by
  simp only [wideFast,wideWindow_eq,splitPower_eq]
  rfl

private def wideCell (B M k u : ℕ) : Bool :=
  let h := M-k
  decide (B+2*k < M) ||
    (decide (u < splitPower 2 h ∧ splitPower 3 k*u % splitPower 2 h = 1 % splitPower 2 h) &&
      wideFast B k h u (M-B-(B.log2+4)))

private theorem wideCell_sound {B M k u : ℕ} (ok : wideCell B M k u) :
    (ex5% cellCheck) B M k u := by
  simp only [wideCell,splitPower_eq,wideFast_eq,Bool.or_eq_true,Bool.and_eq_true] at ok
  change (decide (B+2*k<M) || (decide (u<2^(M-k) ∧ 3^k*u%2^(M-k)=1%2^(M-k)) &&
    ((((((ex5% fastRow) B k (M-k) u (M-B-(B.log2+4))) || _) || _) || _) || _ || _))) = true
  simp only [Bool.or_eq_true,Bool.and_eq_true]
  tauto

private def wideGroups (B M stride : ℕ) (units : List ℕ) : Bool :=
  (List.range (B/stride+1)).all fun i =>
    let k := stride*i+1
    let t := stride-1
    decide (B<k) || wideCell (B+t) (M-t) k (units[i]?.getD 0)

private theorem wideGroups_sound {B M stride : ℕ} {units : List ℕ}
    (ok : wideGroups B M stride units) : (ex7% groupedWith) B M stride units := by
  simp only [wideGroups,List.all_eq_true,Bool.or_eq_true] at ok
  change (List.range (B/stride+1)).all (fun i =>
    decide (B<stride*i+1) || (ex5% cellCheck) (B+(stride-1)) (M-(stride-1))
      (stride*i+1) (units[i]?.getD 0)) = true
  simp only [List.all_eq_true,Bool.or_eq_true]
  intro i hi
  exact (ok i hi).imp_right wideCell_sound

private noncomputable def unitsNinth : List ℕ := exUnits% 17909000 26400001 4200000

private theorem rowNinth : (ex5% PairCeiling) 17909000 26400001 :=
  (ex7% groupedWith_sound) (s:=4200000) (units:=unitsNinth) (by decide) (by decide)
    (wideGroups_sound (by decide +kernel))

private theorem prefix9 {m A : ℕ} (tail : Open₈ 33354000 m A) :
    Open₈ 17909000 (m+2) (26400000+A) :=
  (ex5% prefixPair) rowNinth (transferBits (r:=0) (by decide) (by decide)) (by omega) tail

private theorem prefix7 {m A : ℕ} (tail : Open₈ 10461000 m A) :
    Open₈ 6143000 (m+2) (7380000+A) :=
  (ex5% prefixPair) rowSeventh (transferBits (r:=0) (by decide) (by decide)) (by omega) tail

private theorem prefix8 {m A : ℕ} (tail : Open₈ 17909000 m A) :
    Open₈ 10461000 (m+2) (12730016+A) :=
  (ex5% prefixPair) rowEighth (transferBits (r:=26) (by decide) (by decide)) (by omega) tail

private theorem from84 {m A : ℕ} (tail : Open₈ 17909000 m A) :
    Open₈ 84 (m+50) (30602300+A) := by
  intro x y cs p cap len
  have h := (ex7% fivePairs) ((ex7% prefix3738000) (prefix7 (prefix8 tail))) p cap len
  simpa only [← Nat.add_assoc] using h

private theorem eight36 (m : ℕ) :
    Open₈ 36 (m+53) (30602404+effectiveRiseBudget m 17909000) := by
  intro x y cs p cap len
  have h := (ex7% via36) (from84 (m:=m) (fun q low sz => open_overlap_rise_budget q sz
    ((ex5% bits_of_cap) low))) (by omega) p cap len
  omega

private theorem eight49 (m : ℕ) :
    Open₈ 49 (m+52) (30602361+effectiveRiseBudget m 17909000) := by
  intro x y cs p cap len
  have h := (ex6% extend49) (from84 (m:=m) (fun q low sz => open_overlap_rise_budget q sz
    ((ex5% bits_of_cap) low))) p cap len
  omega

private theorem linear36a : LinearArc 36 56 3100000 :=
  extendLinear (k:=55) (E:=3100000) (fun p cap ne len => (ex7% excursion36_55) p cap ne len) (eight36 3)
    le_rfl (by decide +kernel)

private theorem linear49a : LinearArc 49 55 3120000 :=
  extendLinear (k:=54) (E:=3120000) (fun p cap ne len => (ex7% excursion49_54) p cap ne len) (eight49 3)
    le_rfl (by decide +kernel)

private theorem linear49b : LinearArc 49 57 5500000 :=
  extendLinear (k:=55) (E:=3120000) linear49a (eight49 5) (by decide) (by decide +kernel)

/- A low 49-bit valley suffices to close the contradiction through 65 circuits.
The 84-bit step uses a lower approximant with a 22-digit denominator. -/
private theorem finish65 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 65) (floor : ∀ v∈circuitValleys x cs, 2^49 ≤ v) :
    False := by
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) floor).1
  obtain ⟨a,b,c,d⟩ := (ex7% growthLogs)
  have high : 10^12 < circuitOdds cs := by
    apply linear_gap_cutoff (p:=1193652440098) (q:=753110839881) (by decide) hk pos
      ((ex7% commonGap) p ne size (by decide) floor)
    · push_cast; linarith only [a,b,c,d]
    · norm_num; linarith only [a,b,c,d]
  have small : 30602300+effectiveRiseBudget 15 17909000 < 10^12 := by decide +kernel
  have f84 := (ex5% floorOfBudget) p size (small.trans high)
    (from84 (m:=15) (fun q low len => open_overlap_rise_budget q len ((ex5% bits_of_cap) low)))
  have big : 13*10^21 < circuitOdds cs := by
    apply linear_gap_cutoff (p:=12261796429850908150604) (q:=7736332199829210068325)
      (by decide) hk pos ((ex7% commonGap) p ne size (by decide) f84)
    · push_cast; linarith only [a,b,c,d]
    · norm_num; linarith only [a,b,c,d]
  have upper := ((t8_rotation_ceilings p ne).1 (by omega)).2
  omega

private abbrev ValleyFloor (F : ℕ) := ∀ {u : ℕ} {ds : List Circuit},
  CircuitPath u ds u → ds ≠ [] → u ≠ 1 → ∀ v∈circuitValleys u ds, F ≤ v

private theorem earlyBound {F M x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) (nx : x ≠ 1) (size : cs.length ≤ M)
    (floor : ValleyFloor F) (hF : 0<F) (hT : F ≤ 2^36) (lo : 53 ≤ M) (hi : M ≤ 65)
    (r1 : ((M:ℝ)-49)/F+49/2^36 ≤ 12/1000000000)
    (r : ((M:ℝ)-51)/F+51/2^36 ≤ 87/10000000000)
    (r2 : ((M:ℝ)-53)/F+53/2^36 ≤ 525/100000000000) :
    171928773 ≤ circuitOdds cs := by
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne hF (floor p ne nx)).1
  have big := odd_steps_through_one_hundred_one p ne nx (by omega)
  have g₁ := (ex7% excursionGap) (F:=F) (T:=2^36) (h:=48) p ne nx size hF hT
    (by omega) floor (by omega : M*36+48*219000 < _) (fun q low nz sz => (ex7% excursion36_49) q low nz sz)
  have one := (ex7% cut64497107) hk pos (g₁.trans_le (by norm_num at r1 ⊢; exact r1))
  have g₂ := (ex7% excursionGap) (F:=F) (T:=2^36) (h:=50) p ne nx size hF hT
    (by omega) floor (by omega : M*36+50*820000 < _) (fun q low nz sz => (ex7% excursion36_51) q low nz sz)
  have two := (ex7% cut118212940) hk pos (g₂.trans_le (by norm_num at r ⊢; exact r))
  have g₃ := (ex7% excursionGap) (F:=F) (T:=2^36) (h:=52) p ne nx size hF hT
    (by omega) floor (by omega : M*36+52*2000000 < _) (fun q low nz sz => (ex7% excursion36_53) q low nz sz)
  exact (ex7% cut171928773) hk pos (g₃.trans_le (by norm_num at r2 ⊢; exact r2))

/-- Eight grouped pairs and simultaneous 36- and 49-bit counts close all 58 lengths. -/
theorem fifty_eight_of_floor (floor : ValleyFloor 1247401429) {x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) (size : cs.length ≤ 58) : x=1 := by
  by_cases short : cs.length ≤ 56
  · exact fifty_six_circuit_exclusion p ne short
  by_contra nx
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) (floor p ne nx)).1
  have big := earlyBound p ne nx size floor (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)
  have ht := (ex7% countHigh) (h:=55) p (by omega)
    (by omega : cs.length*36+55*3100000 < _) linear36a
  have hu := (ex7% countHigh) (h:=54) p (by omega)
    (by omega : cs.length*49+54*3120000 < _) linear49a
  have med : (56:ℝ) ≤ (ex5% highCount) (2^36) (circuitValleys x cs) := by exact_mod_cast ht
  have top : (55:ℝ) ≤ (ex5% highCount) (2^49) (circuitValleys x cs) := by exact_mod_cast hu
  have mixed := (ex7% twiceDiscounted) (T:=2^36) (U:=2^49) (by decide) (by decide) (by decide)
    (circuitValleys x cs) (floor p ne nx)
  rw [(ex5% valley_len)] at mixed
  have sz : (cs.length:ℝ) ≤ 58 := by exact_mod_cast size
  have four : 397573379 ≤ circuitOdds cs := by
    apply (ex7% cut397573379) hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mixed.trans ?_)
    norm_num only [Nat.reducePow] at med top
    norm_num
    linarith only [med,top,sz]
  have all36 := (ex5% floorOfBudget) p size
    (lt_of_lt_of_le (by decide +kernel : 30602404+effectiveRiseBudget 5 17909000 < 397573379) four)
    (eight36 5)
  have hu' := (ex7% countHigh) (h:=56) p (by omega)
    (by omega : cs.length*49+56*5500000 < _) linear49b
  have top' : (57:ℝ) ≤ (ex5% highCount) (2^49) (circuitValleys x cs) := by exact_mod_cast hu'
  have sum := (ex5% reciprocal_by_count) (T:=2^49) (by decide) (by decide) all36
  rw [(ex5% valley_len)] at sum
  obtain ⟨a,b,c,d⟩ := (ex5% narrow_logs)
  have five : 6586818670 ≤ circuitOdds cs := by
    apply directed_gap_cutoff (p:=9809721694) (q:=6189245291) (P:=630138897) (Q:=397573379)
      (by decide) hk (by decide) (by push_cast; linarith only [a,b,c,d]) pos
    apply (individual_reciprocal_gap p ne).trans_le (sum.trans ?_)
    norm_num only [Nat.reducePow] at top'
    norm_num [logGap]
    linarith only [a,b,c,d,top',sz]
  apply finish65 p ne (by omega)
  exact (ex5% floorOfBudget) p size
    (lt_of_lt_of_le (by decide +kernel : 30602361+effectiveRiseBudget 6 17909000 < 6586818670) five)
    (eight49 6)

private theorem strengthenedTail {r B : ℕ}
    (pref : ∀ {m A : ℕ}, Open₈ 84 m A → 1000 ≤ A → Open₈ B (m+r) (150+A)) (j : ℕ) :
    Open₈ B ((j+50)+r) (30602450+effectiveRiseBudget j 17909000) := by
  intro x y cs q low len
  have h := pref (from84 (m:=j) (fun pp sm sz => open_overlap_rise_budget pp sz
    ((ex5% bits_of_cap) sm))) (by omega) q low len
  omega

/- Both end valleys are low on each completed excursion. The bounded terminal
fall removes one more charge before each of the two determinant jumps. -/
/-- Nine grouped pairs and a five-circuit sparse prefix suffice through 62 circuits. -/
theorem sixty_two_of_floor
    (floor : ValleyFloor 1247401429) {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 62) : x=1 := by
  by_cases short : cs.length ≤ 58
  · exact fifty_eight_of_floor floor p ne short
  have sz : (cs.length:ℝ) ≤ 62 := by exact_mod_cast size
  by_contra nx
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) (floor p ne nx)).1
  have five : ∀ j, Open₈ 36 (j+55) (30602450+effectiveRiseBudget j 17909000) :=
    fun j => strengthenedTail (r:=5) (B:=36) (fun t h => prefix_five_84 t h) j
  have cheap : LinearArc 36 55 1700000 :=
    extendLinear (k:=51) (E:=820000) (fun q low nz len => (ex7% excursion36_51) q low nz len)
      (eight36 2) (by decide) (by decide +kernel)
  have ar58 : LinearArc 36 58 2250000 :=
    extendLinear (k:=55) (E:=1700000) cheap (five 3) (by decide) (by decide +kernel)
  have cheap54 : LinearArc 36 54 1000000 :=
    extendLinear (k:=51) (E:=820000) (fun q low nz len => (ex7% excursion36_51) q low nz len)
      (eight36 1) (by decide) (by decide +kernel)
  have cheap57 : LinearArc 36 57 1700000 :=
    extendLinear (k:=55) (E:=1700000) cheap (five 2) le_rfl (by decide +kernel)
  have seed := odd_steps_through_one_hundred_one p ne nx (by omega)
  have g₁ := (ex7% excursionGap) (F:=1247401429) (T:=2^36) (h:=48) p ne nx size
    (by decide) (by decide) (by decide) floor (by omega : 62*36+48*219000 < _)
    (fun q low nz len => (ex7% excursion36_49) q low nz len)
  have one := (ex7% cut64497107) hk pos (g₁.trans_le (by norm_num))
  have g₂ := (ex7% excursionGap) (F:=1247401429) (T:=2^36) (h:=53) p ne nx size
    (by decide) (by decide) (by decide) floor (by omega : 62*36+53*1000000 < _) cheap54
  have two := (ex7% cut118212940) hk pos (g₂.trans_le (by norm_num))
  have g₃ := (ex7% excursionGap) (F:=1247401429) (T:=2^36) (h:=56) p ne nx size
    (by decide) (by decide) (by decide) floor (by omega : 62*36+56*1700000 < _) cheap57
  have big := (ex7% cut171928773) hk pos (g₃.trans_le (by norm_num))
  have nine (j : ℕ) : Open₈ 36 (j+57) (57002450+effectiveRiseBudget j 33354000) := by
    intro x y ds q low len
    have cap := prefix_five_84 (from84 (prefix9 (m:=j)
      (fun pp sm sz => open_overlap_rise_budget pp sz ((ex5% bits_of_cap) sm))))
      (by omega) q low len
    omega
  have ar59 : LinearArc 36 59 2500000 :=
    extendLinear (k:=58) (E:=2250000) ar58 (nine 2) (by decide) (by decide +kernel)
  have four : 397573379 ≤ circuitOdds cs := by
    by_contra! small
    have hu := countCompleted (B:=49) (h:=55) p ne (by omega)
      (by omega : cs.length*49+55*3120000 < _) (by omega) (by decide) (by decide) linear49a
    have med : (cs.length:ℝ)-2 ≤ highAt (2^36) (circuitValleys x cs) := by
      by_cases near : cs.length ≤ 59
      · have ff := (ex5% floorOfBudget) p near
          (lt_of_lt_of_le (by decide +kernel :
            57002450+effectiveRiseBudget 2 33354000<171928773) big) (nine 2)
        rw [allHighCount ff,(ex5% valley_len)]
        linarith
      have ht := countCompleted (B:=36) (h:=59) p ne (by omega)
        (by omega : cs.length*36+59*2500000 < _) (by omega) (by decide) (by decide) ar59
      have med' : (60:ℝ) ≤ highAt (2^36) (circuitValleys x cs) := by exact_mod_cast ht
      linarith only [med',sz]
    have top : (56:ℝ) ≤ highAt (2^49) (circuitValleys x cs) := by exact_mod_cast hu
    have mix := (ex7% twiceDiscounted) (T:=2^36) (U:=2^49) (by decide) (by decide) (by decide)
      _ (floor p ne nx)
    rw [(ex5% valley_len)] at mix
    apply small.not_ge
    apply (ex7% cut397573379) hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    dsimp only [highAt] at med top
    norm_num only [Nat.reducePow] at med top
    norm_num
    linarith only [med,top,sz]
  have all36 := closingFloor p ne size four (B:=36) (by decide)
    (fun q low len => (nine 5 q low len).trans (by decide +kernel))
    (fun q low len => (nine 4 q low len).trans (by decide +kernel))
  have h49 := (ex7% countHigh) (h:=56) p (by omega)
    (by omega : cs.length*49+56*5500000 < _) linear49b
  have top : (57:ℝ) ≤ (ex5% highCount) (2^49) (circuitValleys x cs) := by exact_mod_cast h49
  have mix := (ex5% reciprocal_by_count) (T:=2^49) (by decide) (by decide) all36
  rw [(ex5% valley_len)] at mix
  obtain ⟨a,b,c,d⟩ := (ex5% narrow_logs)
  have final : 6586818670 ≤ circuitOdds cs := by
    apply directed_gap_cutoff (p:=9809721694) (q:=6189245291) (P:=630138897) (Q:=397573379)
      (by decide) hk (by decide) (by push_cast; linarith only [a,b,c,d]) pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow] at top
    norm_num [logGap]
    linarith only [a,b,c,d,top,sz]
  apply finish65 p ne (by omega)
  apply (ex5% floorOfBudget) p size _ (eight49 10)
  exact lt_of_lt_of_le (by decide +kernel : 30602361+effectiveRiseBudget 10 17909000 < 6586818670) final

-- EXCLUSION PROOFS

-- BEGIN SIXTY THREE
private noncomputable def unitsTenth : List ℕ := exUnits% 33354000 43000001 4800000

private theorem rowTenth : (ex5% PairCeiling) 33354000 43000001 :=
  (ex7% groupedWith_sound) (s:=4800000) (units:=unitsTenth) (by decide) (by decide)
    (wideGroups_sound (by decide +kernel))

private theorem tenTail (j : ℕ) :
    Open₈ 36 (j+59) (100002450+effectiveRiseBudget j 58509000) := by
  intro x y cs p low len
  have ten : Open₈ 33354000 (j+2) (43000000+effectiveRiseBudget j 58509000) :=
    (ex5% prefixPair) rowTenth (transferBits (r:=0) (by decide) (by decide)) (by omega)
      (fun pp sm sz => open_overlap_rise_budget pp sz ((ex5% bits_of_cap) sm))
  have cap := prefix_five_84 (from84 (prefix9 ten)) (by omega) p low len
  omega

private theorem closingAtTenth {B m x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (len : cs.length ≤ m) (big : 397573379 ≤ circuitOdds cs)
    (floor : ∀ v∈circuitValleys x cs, 4 ≤ v) (b49 : B ≤ 49)
    (full : Open₈ B m 618135191) (front : Open₈ B (m-1) 394510905) :
    ∀ v∈circuitValleys x cs, 2^B ≤ v := by
  have stBound := stepsAtFour p ne floor
  intro v hv
  by_contra! low
  obtain ⟨a,b,rfl,ha,hb⟩ := (ex5% rotateAt) p hv
  have q := (ex5% joinPath) hb ha
  have co : circuitOdds (b++a) = circuitOdds (a++b) := by simp [circuitOdds,Nat.add_comm]
  have fs : circuitSteps (b++a) = circuitSteps (a++b) := by simp [circuitSteps,Nat.add_comm]
  have sz : (b++a).length ≤ m := by simpa [Nat.add_comm] using len
  have nz : b++a ≠ [] := by simpa [and_comm] using ne
  have upper := full q low sz
  obtain ⟨t,c,y,split,init,last⟩ := (ex5% peelLast) q nz
  have shorter : t.length ≤ m-1 := by rw [split] at sz; simp at sz; omega
  have paid := front init low shorter
  have count := init.count_bounds.2
  have odds : circuitOdds (b++a)=circuitOdds t+c.rise := by rw [split]; simp [circuitOdds]
  have st : circuitSteps (b++a)=circuitSteps t+(c.rise+c.fall) := by rw [split]; simp [circuitSteps]
  have hf : c.fall ≤ 553000000 := by omega
  have lastSmall := lastRise last (low.trans_le (Nat.pow_le_pow_right (by decide) b49)) hf
  omega

/-- Ten grouped pairs and a bound on total falls suffice through 63 circuits. -/
theorem sixty_three_of_floor (floor : ValleyFloor 1247401429) {x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) (size : cs.length ≤ 63) : x=1 := by
  by_cases short : cs.length ≤ 62
  · exact sixty_two_of_floor floor p ne short
  have sz : (cs.length:ℝ) ≤ 63 := by exact_mod_cast size
  by_contra nx
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) (floor p ne nx)).1
  have five : ∀ j, Open₈ 36 (j+55) (30602450+effectiveRiseBudget j 17909000) :=
    fun j => strengthenedTail (r:=5) (B:=36) (fun t h => prefix_five_84 t h) j
  have cheap : LinearArc 36 55 1700000 :=
    extendLinear (k:=51) (E:=820000) (fun q low nz len => (ex7% excursion36_51) q low nz len)
      (eight36 2) (by decide) (by decide +kernel)
  have cheap54 : LinearArc 36 54 1000000 :=
    extendLinear (k:=51) (E:=820000) (fun q low nz len => (ex7% excursion36_51) q low nz len)
      (eight36 1) (by decide) (by decide +kernel)
  have cheap57 : LinearArc 36 57 1700000 :=
    extendLinear (k:=55) (E:=1700000) cheap (five 2) le_rfl (by decide +kernel)
  have nine (j : ℕ) : Open₈ 36 (j+57) (57002450+effectiveRiseBudget j 33354000) := by
    intro x y ds q low len
    have cap := prefix_five_84 (from84 (prefix9 (m:=j)
      (fun pp sm sz => open_overlap_rise_budget pp sz ((ex5% bits_of_cap) sm))))
      (by omega) q low len
    omega
  have ar58 : LinearArc 36 58 1700000 :=
    extendLinear (k:=57) (E:=1700000) cheap57 (nine 1) le_rfl (by decide +kernel)
  have ar59 : LinearArc 36 59 2500000 :=
    extendLinear (k:=58) (E:=1700000) ar58 (nine 2) (by decide) (by decide +kernel)
  have ar60 : LinearArc 36 60 2700000 :=
    extendLinear (k:=59) (E:=2500000) ar59 (tenTail 1) (by decide) (by decide +kernel)
  have seed := odd_steps_through_one_hundred_one p ne nx (by omega)
  have g₁ := (ex7% excursionGap) (F:=1247401429) (T:=2^36) (h:=48) p ne nx size
    (by decide) (by decide) (by decide) floor (by omega : 63*36+48*219000 < _)
    (fun q low nz len => (ex7% excursion36_49) q low nz len)
  have one := (ex7% cut64497107) hk pos (g₁.trans_le (by norm_num))
  have g₂ := (ex7% excursionGap) (F:=1247401429) (T:=2^36) (h:=53) p ne nx size
    (by decide) (by decide) (by decide) floor (by omega : 63*36+53*1000000 < _) cheap54
  have two := (ex7% cut118212940) hk pos (g₂.trans_le (by norm_num))
  have g₃ := (ex7% excursionGap) (F:=1247401429) (T:=2^36) (h:=57) p ne nx size
    (by decide) (by decide) (by decide) floor (by omega : 63*36+57*1700000 < _) ar58
  have big := (ex7% cut171928773) hk pos (g₃.trans_le (by norm_num))
  have four : 397573379 ≤ circuitOdds cs := by
    by_contra! small
    have hu := countCompleted (B:=49) (h:=55) p ne (by omega)
      (by omega : cs.length*49+55*3120000 < _) (by omega) (by decide) (by decide) linear49a
    have ht := countCompleted (B:=36) (h:=60) p ne (by omega)
      (by omega : cs.length*36+60*2700000 < _) (by omega) (by decide) (by decide) ar60
    have med : (61:ℝ) ≤ highAt (2^36) (circuitValleys x cs) := by exact_mod_cast ht
    have top : (56:ℝ) ≤ highAt (2^49) (circuitValleys x cs) := by exact_mod_cast hu
    have mix := (ex7% twiceDiscounted) (T:=2^36) (U:=2^49) (by decide) (by decide) (by decide)
      _ (floor p ne nx)
    rw [(ex5% valley_len)] at mix
    apply small.not_ge
    apply (ex7% cut397573379) hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    dsimp only [highAt] at med top
    norm_num only [Nat.reducePow] at med top
    norm_num
    linarith only [med,top,sz]
  have all36 := closingAtTenth (B:=36) p ne size four
    (fun v hv => (by decide : 4≤1247401429).trans (floor p ne nx v hv)) (by decide)
    (fun q low len => (tenTail 4 q low len).trans (by decide +kernel))
    (fun q low len => (tenTail 3 q low len).trans (by decide +kernel))
  have h49 := (ex7% countHigh) (h:=56) p (by omega)
    (by omega : cs.length*49+56*5500000 < _) linear49b
  have top : (57:ℝ) ≤ (ex5% highCount) (2^49) (circuitValleys x cs) := by exact_mod_cast h49
  have mix := (ex5% reciprocal_by_count) (T:=2^49) (by decide) (by decide) all36
  rw [(ex5% valley_len)] at mix
  obtain ⟨a,b,c,d⟩ := (ex5% narrow_logs)
  have final : 6586818670 ≤ circuitOdds cs := by
    apply directed_gap_cutoff (p:=9809721694) (q:=6189245291) (P:=630138897) (Q:=397573379)
      (by decide) hk (by decide) (by push_cast; linarith only [a,b,c,d]) pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow] at top
    norm_num [logGap]
    linarith only [a,b,c,d,top,sz]
  apply finish65 p ne (by omega)
  apply (ex5% floorOfBudget) p size _ (eight49 11)
  exact lt_of_lt_of_le (by decide +kernel : 30602361+effectiveRiseBudget 11 17909000 < 6586818670) final
-- END SIXTY THREE

-- BEGIN SIXTY FOUR
private theorem fourBands {F R T U : ℕ} (fp : 0<F) (fr : F≤R) (rt : R≤T) (tu : T≤U)
    (vs : List ℕ) (floor : ∀ v∈vs, F≤v) :
    (vs.map (fun (v : ℕ) => 1/(v:ℝ))).sum ≤
      ((vs.length:ℝ)-highAt R vs)/F + ((highAt R vs:ℝ)-highAt T vs)/R +
      ((highAt T vs:ℝ)-highAt U vs)/T + (highAt U vs:ℝ)/U := by
  have rp := fp.trans_le fr
  have tp := rp.trans_le rt
  have up := tp.trans_le tu
  induction vs with
  | nil =>
    change (0:ℝ) ≤ (0-0)/F+(0-0)/R+(0-0)/T+0/U
    simp
  | cons v vs ih =>
    have tail := ih (fun w hw => floor w (List.mem_cons_of_mem _ hw))
    have ld := floor v (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    change 1/(v:ℝ)+_ ≤ ((_+1)-((if R≤v then 1 else 0)+highAt R vs:ℕ))/F +
      ((((if R≤v then 1 else 0)+highAt R vs:ℕ):ℝ)-((if T≤v then 1 else 0)+highAt T vs:ℕ))/R +
      ((((if T≤v then 1 else 0)+highAt T vs:ℕ):ℝ)-((if U≤v then 1 else 0)+highAt U vs:ℕ))/T +
      (((if U≤v then 1 else 0)+highAt U vs:ℕ):ℝ)/U
    by_cases hi : U≤v
    · simp only [ite_eq_left hi,ite_eq_left (tu.trans hi),ite_eq_left (rt.trans (tu.trans hi)),
        Nat.cast_add,Nat.cast_one]
      have head := one_div_le_one_div_of_le (by exact_mod_cast up : (0:ℝ)<U)
        (by exact_mod_cast hi : (U:ℝ)≤v)
      convert add_le_add head tail using 1
      ring
    by_cases med : T≤v
    · simp only [ite_eq_right hi,ite_eq_left med,ite_eq_left (rt.trans med),zero_add,Nat.cast_add,Nat.cast_one]
      have head := one_div_le_one_div_of_le (by exact_mod_cast tp : (0:ℝ)<T)
        (by exact_mod_cast med : (T:ℝ)≤v)
      convert add_le_add head tail using 1
      ring
    by_cases mid : R≤v
    · simp only [ite_eq_right hi,ite_eq_right med,ite_eq_left mid,zero_add,Nat.cast_add,Nat.cast_one]
      have head := one_div_le_one_div_of_le (by exact_mod_cast rp : (0:ℝ)<R)
        (by exact_mod_cast mid : (R:ℝ)≤v)
      convert add_le_add head tail using 1
      ring
    · simp only [ite_eq_right hi,ite_eq_right med,ite_eq_right mid,zero_add]
      have head := one_div_le_one_div_of_le (by exact_mod_cast fp : (0:ℝ)<F)
        (by exact_mod_cast ld : (F:ℝ)≤v)
      convert add_le_add head tail using 1
      ring

private theorem tailTen {j : ℕ} : Open₈ 84 (j+54) (100002300+effectiveRiseBudget j 58509000) := by
  intro x y cs p low len
  have ten : Open₈ 33354000 (j+2) (43000000+effectiveRiseBudget j 58509000) :=
    (ex5% prefixPair) rowTenth (transferBits (r:=0) (by decide) (by decide)) (by omega)
      (fun pp sm sz => open_overlap_rise_budget pp sz ((ex5% bits_of_cap) sm))
  have cap := from84 (prefix9 ten) p low len
  omega

private theorem ten34 (j : ℕ) : Open₈ 34 (j+60) (100002450+effectiveRiseBudget j 58509000) := by
  intro x y cs p low len
  have cap := prefix_six_84 (tailTen (j:=j)) (by omega) p low len
  omega

private theorem ten49 (j : ℕ) : Open₈ 49 (j+56) (100002361+effectiveRiseBudget j 58509000) := by
  intro x y cs p low len
  have cap := (ex6% extend49) (tailTen (j:=j)) p low len
  omega

/-- Six circuits from a 34-bit valley and ten grouped pairs exclude a closed
path of up to 64 circuits under the verified descent floor. -/
theorem sixty_four_of_floor (floor : ValleyFloor 1342185472) {x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) (size : cs.length ≤ 64) : x=1 := by
  by_cases short : cs.length ≤ 63
  · exact sixty_three_of_floor (fun q nz nx v mem => (by decide : 1247401429≤1342185472).trans
      (floor q nz nx v mem)) p ne short
  have sz : (cs.length:ℝ) ≤ 64 := by exact_mod_cast size
  by_contra nx
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) (floor p ne nx)).1
  have five : ∀ j, Open₈ 36 (j+55) (30602450+effectiveRiseBudget j 17909000) :=
    fun j => strengthenedTail (r:=5) (B:=36) (fun t h => prefix_five_84 t h) j
  have cheap : LinearArc 36 55 1700000 :=
    extendLinear (k:=51) (E:=820000) (fun q low nz len => (ex7% excursion36_51) q low nz len)
      (eight36 2) (by decide) (by decide +kernel)
  have cheap54 : LinearArc 36 54 1000000 :=
    extendLinear (k:=51) (E:=820000) (fun q low nz len => (ex7% excursion36_51) q low nz len)
      (eight36 1) (by decide) (by decide +kernel)
  have cheap57 : LinearArc 36 57 1700000 :=
    extendLinear (k:=55) (E:=1700000) cheap (five 2) le_rfl (by decide +kernel)
  have nine (j : ℕ) : Open₈ 36 (j+57) (57002450+effectiveRiseBudget j 33354000) := by
    intro x y ds q low len
    have cap := prefix_five_84 (from84 (prefix9 (m:=j)
      (fun pp sm sz => open_overlap_rise_budget pp sz ((ex5% bits_of_cap) sm))))
      (by omega) q low len
    omega
  have ar58 : LinearArc 36 58 1700000 :=
    extendLinear (k:=57) (E:=1700000) cheap57 (nine 1) le_rfl (by decide +kernel)
  have ar59 : LinearArc 36 59 1750000 :=
    extendLinear (k:=58) (E:=1700000) ar58 (tenTail 0) (by decide) (by decide +kernel)
  have ar60 : LinearArc 36 60 2700000 :=
    extendLinear (k:=59) (E:=1750000) ar59 (tenTail 1) (by decide) (by decide +kernel)
  have seed := odd_steps_through_one_hundred_one p ne nx (by omega)
  have g₁ := (ex7% excursionGap) (F:=1342185472) (T:=2^36) (h:=48) p ne nx size
    (by decide) (by decide) (by decide) floor (by omega : 64*36+48*219000 < _)
    (fun q low nz len => (ex7% excursion36_49) q low nz len)
  have one := (ex7% cut64497107) hk pos (g₁.trans_le (by norm_num))
  have g₂ := (ex7% excursionGap) (F:=1342185472) (T:=2^36) (h:=53) p ne nx size
    (by decide) (by decide) (by decide) floor (by omega : 64*36+53*1000000 < _) cheap54
  have two := (ex7% cut118212940) hk pos (g₂.trans_le (by norm_num))
  have g₃ := (ex7% excursionGap) (F:=1342185472) (T:=2^36) (h:=58) p ne nx size
    (by decide) (by decide) (by decide) floor (by omega : 64*36+58*1750000 < _) ar59
  have big := (ex7% cut171928773) hk pos (g₃.trans_le (by norm_num))
  have four : 397573379 ≤ circuitOdds cs := by
    by_contra! small
    have hu := countCompleted (B:=49) (h:=55) p ne (by omega)
      (by omega : cs.length*49+55*3120000 < _) (by omega) (by decide) (by decide) linear49a
    have ht := countCompleted (B:=36) (h:=60) p ne (by omega)
      (by omega : cs.length*36+60*2700000 < _) (by omega) (by decide) (by decide) ar60
    have hr := countCompletedCapped (B:=34) (h:=61) (E:=2750000) p ne (by omega)
      (by omega : cs.length*34+61*2750000 < _) (closedFalls p ne (by omega)) (by decide) (by
        intro u v ds q low nz len
        by_cases small : ds.length ≤ 60
        · have pay := ar60 q (low.trans_le (by decide : 2^34≤2^36)) nz small
          omega
        have pay := (ten34 1 q low len).trans (by decide +kernel : _ ≤ 158511450)
        omega)
    have med : (61:ℝ) ≤ highAt (2^36) (circuitValleys x cs) := by exact_mod_cast ht
    have top : (56:ℝ) ≤ highAt (2^49) (circuitValleys x cs) := by exact_mod_cast hu
    have lower : (62:ℝ) ≤ highAt (2^34) (circuitValleys x cs) := by exact_mod_cast hr
    have mix := fourBands (R:=2^34) (T:=2^36) (U:=2^49) (by decide) (by decide) (by decide)
      (by decide) _ (floor p ne nx)
    rw [(ex5% valley_len)] at mix
    apply small.not_ge
    apply (ex7% cut397573379) hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow] at med top lower
    norm_num
    linarith only [med,top,lower,sz]
  have floor4 := fun v hv => (by decide : 4≤1342185472).trans (floor p ne nx v hv)
  have all34 := closingAtTenth (B:=34) p ne size four floor4 (by decide)
    (fun q low len => (ten34 4 q low len).trans (by decide +kernel))
    (fun q low len => (ten34 3 q low len).trans (by decide +kernel))
  have ar61 : LinearArc 36 61 5000000 :=
    extendLinear (k:=60) (E:=2700000) ar60 (tenTail 2) (by decide) (by decide +kernel)
  have ar49 : LinearArc 49 58 5500000 :=
    extendLinear (k:=57) (E:=5500000) linear49b (ten49 2) le_rfl (by decide +kernel)
  have pair : 63 ≤ highAt (2^36) (circuitValleys x cs) ∧
      60 ≤ highAt (2^49) (circuitValleys x cs) := by
    by_cases small : 3*circuitOdds cs ≤ 4*553000000
    · have safe := closedFallsAtFour p ne floor4 small
      constructor
      · apply countCompletedCapped (B:=36) (h:=62) (E:=6370000) p ne (by omega)
          (by omega : cs.length*36+62*6370000 < _) safe (by decide)
        intro u v ds q low nz len
        by_cases s : ds.length ≤ 61
        · have pay := ar61 q low nz s; omega
        have pay := (tenTail 3 q low len).trans (by decide +kernel : _ ≤ 394510905)
        omega
      · apply countCompletedCapped (B:=49) (h:=59) (E:=6690000) p ne (by omega)
          (by omega : cs.length*49+59*6690000 < _) safe (by decide)
        intro u v ds q low nz len
        by_cases s : ds.length ≤ 58
        · have pay := ar49 q low nz s; omega
        have pay := (ten49 3 q low len).trans (by decide +kernel : _ ≤ 394510816)
        omega
    · have a36 : LinearArc 36 63 10200000 :=
        extendLinear (k:=61) (E:=5000000) ar61 (tenTail 4) (by decide) (by decide +kernel)
      have a49 : LinearArc 49 60 11000000 :=
        extendLinear (k:=58) (E:=5500000) ar49 (ten49 4) (by decide) (by decide +kernel)
      constructor
      · exact (ex7% countHigh) (h:=62) p (by omega)
          (by omega : cs.length*36+62*10200000 < _) a36
      · exact (ex7% countHigh) (h:=59) p (by omega)
          (by omega : cs.length*49+59*11000000 < _) a49
  have med : (63:ℝ) ≤ highAt (2^36) (circuitValleys x cs) := by exact_mod_cast pair.1
  have top : (60:ℝ) ≤ highAt (2^49) (circuitValleys x cs) := by exact_mod_cast pair.2
  have mix := (ex7% twiceDiscounted) (T:=2^36) (U:=2^49) (by decide) (by decide) (by decide)
    _ all34
  rw [(ex5% valley_len)] at mix
  obtain ⟨a,b,c,d⟩ := (ex5% narrow_logs)
  have final : 6586818670 ≤ circuitOdds cs := by
    apply directed_gap_cutoff (p:=9809721694) (q:=6189245291) (P:=630138897) (Q:=397573379)
      (by decide) hk (by decide) (by push_cast; linarith only [a,b,c,d]) pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    dsimp only [highAt] at med top
    norm_num only [Nat.reducePow] at med top
    norm_num [logGap]
    linarith only [a,b,c,d,med,top,sz]
  apply finish65 p ne (by omega)
  apply (ex5% floorOfBudget) p size _ (ten49 8)
  exact lt_of_lt_of_le (by decide +kernel : 100002361+effectiveRiseBudget 8 58509000 < 6586818670) final
-- END SIXTY FOUR


end ClosedExclusions
-- END EXCLUSION

-- BEGIN DESCENT
section Descent

open Collatz.Wave1.AdversarialBarriers
set_option quotPrecheck false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

local elab "seven₈% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave7.FiftyPlusCircuits
      (`Collatz.Wave7.FiftyPlusCircuits ++ n.getId.eraseMacroScopes))

local elab "five₈% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.UnconditionalCircuits
      (`Collatz.Wave5A.Descent ++ n.getId.eraseMacroScopes))

local elab "six₈% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave6.HighCircuitExclusions
      (`Collatz.Wave6.HighCircuitExclusions ++ n.getId.eraseMacroScopes))

local notation "scan₈" => (seven₈% scan)
local notation "join₈" => (seven₈% scan_join)
local macro "C%" : term => `(by decide +kernel)

/-- Divide the new band into three interleaved progressions, each covered by
the inverse-prefix checker. Every recursive appeal is to a smaller raw start. -/
private theorem grid_hits {z slots fuel depth : ℕ} (hz : 0 < z)
    (cap : z < 2^30+3*(slots*2^depth))
    (pass : ∀ r : Fin 3, scan₈ slots fuel depth (2^30+r.val) 3 (2^30+r.val) 3) :
    ∃ t, iter t z = 1 := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    by_cases small : z < 2^30
    · exact hits_below_packed_limit hz small
    let r : Fin 3 := ⟨(z-2^30)%3, Nat.mod_lt _ (by decide)⟩
    let q := (z-2^30)/3
    have eq : 2^30+r.val+3*q = z := by dsimp [r,q]; omega
    have qb : q<slots*2^depth := by dsimp [q]; omega
    have decrease := (seven₈% scan_sound) (by omega : 2^28 ≤ 2^30+r.val)
      (pass r) (fun w => ⟨0,rfl⟩) q qb
    rw [eq] at decrease
    obtain ⟨j,hj⟩ := decrease (fun u hu hp => ih u hu hp (by omega))
    have pos (k n : ℕ) (hn : 0 < n) : 0 < iter k n := by
      induction k generalizing n with
      | zero => exact hn
      | succ k ih => apply ih; simp only [step]; split <;> omega
    obtain ⟨k,hk⟩ := ih _ hj (pos j z hz) (by omega)
    exact ⟨j+k,by rw [(five₈% raw_add),hk]⟩

-- BEGIN GRID
private theorem band_27 : scan₈ 10923 420 5 1073741851 768 9172943090 6561 := C%
private theorem band_411 : scan₈ 10923 420 5 1073742235 768 3057648790 2187 := C%
private theorem band_603 : scan₈ 10923 420 5 1073742427 768 3057649337 2187 := C%
private theorem band_507 : scan₈ 10923 420 5 1073742331 768 3057649064 2187 := C%
private theorem band_111 : scan₈ 10923 420 5 1073741935 768 3057647935 2187 := C%
private theorem band_495 : scan₈ 10923 420 5 1073742319 768 9172947086 6561 := C%
private theorem band_303 : scan₈ 10923 420 5 1073742127 768 3057648482 2187 := C%
private theorem band_447 : scan₈ 10923 420 5 1073742271 768 9172946675 6561 := C%
private theorem band_255 : scan₈ 10923 420 5 1073742079 768 27518835104 19683 := C%
private theorem band_639 : scan₈ 10923 420 5 1073742463 768 9172948315 6561 := C%
private theorem band_159 : scan₈ 10923 420 5 1073741983 768 9172944215 6561 := C%
private theorem band_543 : scan₈ 10923 420 5 1073742367 768 3057649165 2187 := C%
private theorem band_423 : scan₈ 10923 420 5 1073742247 768 3057648824 2187 := C%
private theorem band_231 : scan₈ 10923 420 5 1073742055 768 3057648277 2187 := C%
private theorem band_615 : scan₈ 10923 420 5 1073742439 768 9172948112 6561 := C%
private theorem band_327 : scan₈ 10923 420 5 1073742151 768 3057648551 2187 := C%
private theorem band_251 : scan₈ 10923 420 5 1073742075 768 3057648335 2187 := C%
private theorem band_155 : scan₈ 10923 420 5 1073741979 768 3057648061 2187 := C%
private theorem band_539 : scan₈ 10923 420 5 1073742363 768 9172947464 6561 := C%
private theorem band_347 : scan₈ 10923 420 5 1073742171 768 3057648608 2187 := C%
private theorem band_71 : scan₈ 10923 420 5 1073741895 768 3057647822 2187 := C%
private theorem band_167 : scan₈ 10923 420 5 1073741991 768 3057648095 2187 := C%
private theorem band_359 : scan₈ 10923 420 5 1073742183 768 9172945925 6561 := C%
private theorem band_743 : scan₈ 10923 420 5 1073742567 768 3057649735 2187 := C%
private theorem band_47 : scan₈ 10923 420 5 1073741871 768 3057647753 2187 := C%
private theorem band_239 : scan₈ 10923 420 5 1073742063 768 9172944899 6561 := C%
private theorem band_623 : scan₈ 10923 420 5 1073742447 768 3057649393 2187 := C%
private theorem band_287 : scan₈ 10923 420 5 1073742111 768 3057648436 2187 := C%
private theorem band_671 : scan₈ 10923 420 5 1073742495 768 9172948589 6561 := C%
private theorem band_191 : scan₈ 10923 420 5 1073742015 768 9172944488 6561 := C%
private theorem band_383 : scan₈ 10923 420 5 1073742207 768 9172946128 6561 := C%
private theorem band_767 : scan₈ 10923 420 5 1073742591 768 27518848226 19683 := C%

private theorem completeGrid : ∀ r : Fin 3,
    scan₈ 10923 420 13 (2^30+r.val) 3 (2^30+r.val) 3 := by
  intro r
  fin_cases r
  · exact (join₈ C% (join₈ (join₈ (join₈ C% (join₈ (join₈ (join₈ (join₈ band_27 band_411) (join₈ C% band_603)) (join₈ (join₈ C% band_507) C%)) C%)) (join₈ (join₈ (join₈ C% (join₈ (join₈ band_111 band_495) (join₈ band_303 C%))) (join₈ (join₈ (join₈ C% band_447) (join₈ band_255 band_639)) (join₈ (join₈ band_159 band_543) C%))) (join₈ (join₈ (join₈ (join₈ C% band_423) (join₈ band_231 band_615)) (join₈ C% (join₈ band_327 C%))) C%))) C%))
  · exact C%
  · exact (join₈ C% (join₈ C% (join₈ (join₈ (join₈ C% (join₈ (join₈ C% (join₈ band_251 C%)) (join₈ (join₈ band_155 band_539) (join₈ band_347 C%)))) C%) (join₈ (join₈ C% (join₈ (join₈ (join₈ band_71 C%) C%) (join₈ (join₈ band_167 C%) (join₈ band_359 band_743)))) (join₈ (join₈ (join₈ (join₈ band_47 C%) (join₈ band_239 band_623)) C%) (join₈ (join₈ C% (join₈ band_287 band_671)) (join₈ (join₈ band_191 C%) (join₈ band_383 band_767))))))))

-- END GRID

/-- Every positive ordinary Collatz start below the exclusive grid endpoint reaches one. -/
theorem raw_floor {z : ℕ} (hz : 0 < z) (cap : z < 1342185472) :
    ∃ t, iter t z = 1 := grid_hits hz (by omega) completeGrid

theorem valley_floor {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (hx : x ≠ 1) : ∀ v ∈ circuitValleys x cs, 1342185472 ≤ v :=
  (five₈% floor_of_hits) p ne hx raw_floor

/-- The sum of the maximal odd-run lengths, in the notation of the statement. -/
abbrev totalOddSteps := circuitOdds

theorem odd_floor_all_lengths_79335 (x : ℕ) (cs : List Circuit)
    (ne : cs ≠ []) (p : CircuitPath x cs x) (hx : x ≠ 1) : 79335 ≤ totalOddSteps cs :=
  (odd_step_thresholds p ne).1 fun v mem =>
    (by decide : 1247401429 ≤ 1342185472).trans (valley_floor p ne hx v mem)


open Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave6.HighCircuitExclusions

/-- Two further directed Farey cutoffs at the larger certified floor. -/
theorem high_length_odd_floors {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (hx : x ≠ 1) :
    (cs.length ≤ 4918 → 190537 ≤ circuitOdds cs) ∧
    (cs.length ≤ 117 → 10781274 ≤ circuitOdds cs) := by
  have f := valley_floor p ne hx
  have pos := (circuit_log_gap p ne (by decide) f).1
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  constructor
  · intro sz
    obtain ⟨a,b,c,d⟩ := (seven₈% growthLogs)
    apply directed_gap_cutoff (p:=176251) (q:=111202) (P:=125743) (Q:=79335)
      (by decide) hk (by decide) (by push_cast; linarith only [a,b,c,d]) pos
    apply ((seven₈% commonGap) p ne sz (by decide) f).trans_le
    norm_num [logGap]; linarith only [a,b,c,d]
  · intro sz
    have prior := (high_circuit_odd_floors p ne hx).2 (by omega)
    have gap := (seven₈% excursionGap) (F:=1342185472) (T:=2^40) (h:=30)
      p ne hx sz (by decide) (by decide) (by decide) valley_floor
      (show 117*40+30*6000 < circuitOdds cs by omega)
      (fun q low len bound => (six₈% excursion40) q low len (by omega))
    exact (seven₈% cut10781274) hk pos (gap.trans_le (by norm_num))

end Descent

-- END DESCENT

-- BEGIN CONCLUSIONS
/-- Every nonempty closed path of up to 62 maximal circuits starts at one. -/
theorem sixty_two_circuit_exclusion {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 62) : x = 1 :=
  sixty_two_of_floor (fun q nz nx v mem =>
    (by decide : 1247401429 ≤ 1342185472).trans (valley_floor q nz nx v mem)) p ne size

-- BEGIN SIXTY THREE CONCLUSION
/-- Every nonempty closed path through 63 maximal circuits starts at one. -/
theorem sixty_three_circuit_exclusion {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 63) : x=1 :=
  sixty_three_of_floor (fun q nz nx v mem =>
    (by decide : 1247401429 ≤ 1342185472).trans (valley_floor q nz nx v mem)) p ne size
-- END SIXTY THREE CONCLUSION

/-- Every nonempty closed path through 64 maximal circuits starts at one. -/
theorem sixty_four_circuit_exclusion {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 64) : x=1 :=
  sixty_four_of_floor (fun q nz nx v mem => valley_floor q nz nx v mem) p ne size

-- END CONCLUSIONS

-- AUDIT GHOST
#print axioms third_cut_family19
#print axioms third_cut_family23
#print axioms third_cut_lifts19
#print axioms third_cut_lifts23
#print axioms repeated_zero_family
#print axioms signed_family_control
#print axioms family_laps_exist
#print axioms rescale_odd_phase_block
#print axioms phase_mean_36_exact
-- AUDIT ROTATION
#print axioms direct_window_triple
#print axioms effective_pair_height
#print axioms effective_triple_height
#print axioms effective_overlap_growth
#print axioms pnt_overlap_growth
#print axioms open_overlap_rise_budget
#print axioms eighteen_valley_test
#print axioms overlap_base_comparisons
#print axioms t8_rotation_ceilings
-- AUDIT SIXTY THREE
#print axioms sixty_three_of_floor
#print axioms sixty_three_circuit_exclusion
-- AUDIT EXCLUSION
#print axioms sixty_four_of_floor
#print axioms sixty_four_circuit_exclusion
#print axioms fifty_eight_of_floor
#print axioms sixty_two_of_floor
-- AUDIT DESCENT
#print axioms sixty_two_circuit_exclusion
#print axioms raw_floor
#print axioms valley_floor
#print axioms odd_floor_all_lengths_79335
#print axioms high_length_odd_floors

end Collatz.Wave8A
