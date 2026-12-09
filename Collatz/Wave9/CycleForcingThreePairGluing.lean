import Collatz.Wave8.CycleForcingOrderEightRepair

namespace Collatz.Wave9.CycleForcingThreePairGluing

namespace Pairs

open Collatz.Wave5.CycleForcingLatticeAndGluing (giantK giantS giant_power_gap)
open Collatz.Wave7.CycleForcingModLockedSphere (pairDen factor154 phi25 unequal_pair_quotient)
open Collatz.Wave8.CycleForcingOrderEightRepair (rawPair coupled_pair_identity chartA chartB)
open Collatz.Theory (Circuit circuitOdds circuitSteps circuitOffset)

/-- All solutions of the two independent order-four contrast equations compressed
to a single congruence. The two displayed vectors form the full integral kernel. -/
theorem contrast_lattice (A B x y : ℤ) (cp : IsCoprime B A) (hB : B ≠ 0) :
    B^2+A^2 ∣ A*x+B*y ↔ ∃ q r : ℤ, x=q*A+r*B ∧ y=q*B-r*A := by
  constructor
  · rintro ⟨q,h⟩
    have eqn : A*(x-q*A) = B*(q*B-y) := by linear_combination h
    obtain ⟨r,hr⟩ := cp.dvd_mul_left_iff.mp (eqn ▸ dvd_mul_right B (q*B-y))
    refine ⟨q,r,by linarith only [hr],?_⟩
    rw [hr] at eqn
    apply mul_left_cancel₀ hB
    linear_combination eqn
  · rintro ⟨q,r,rfl,rfl⟩
    exact ⟨q, by ring⟩

/-- No nonzero contrast from this open box can solve the order-eight congruence. -/
theorem short_contrast_obstruction (A B x y : ℤ) (cp : IsCoprime B A)
    (hA : 0 < A) (hB : A < B) (hx : |x| < A) (hy : |y| < A)
    (hd : B^2+A^2 ∣ A*x+B*y) : x = 0 ∧ y = 0 := by
  obtain ⟨q,r,ex,ey⟩ := (contrast_lattice _ _ _ _ cp (ne_of_gt (hA.trans hB))).mp hd
  have hx2 : x^2 < A^2 := sq_lt_sq' (abs_lt.mp hx).1 (abs_lt.mp hx).2
  have hy2 : y^2 < B^2 := sq_lt_sq' (abs_lt.mp (hy.trans hB)).1 (abs_lt.mp (hy.trans hB)).2
  have norm : x^2+y^2 = (B^2+A^2)*(q^2+r^2) := by rw [ex,ey]; ring
  have Tpos : 0 < B^2+A^2 := by positivity
  have h : q^2+r^2 < 1 := by
    by_contra! ge
    nlinarith only [hx2,hy2,norm,mul_nonneg Tpos.le (sub_nonneg.mpr ge)]
  have vanish : q=0 ∧ r=0 := by
    constructor
    all_goals by_contra nz; have := sq_pos_of_ne_zero nz; nlinarith [sq_nonneg q,sq_nonneg r]
  simpa [vanish.1,vanish.2] using And.intro ex ey

/-- For three independent type symbols the alternating balance fails for
every onto coloring of the four phases. -/
theorem three_symbols_unbalanced :
    ∀ a b c d : Fin 3, (∀ t : Fin 3, t=a ∨ t=b ∨ t=c ∨ t=d) →
      ∃ t : Fin 3, ([a,c].count t) ≠ ([b,d].count t) := by decide +kernel

/-- The chronological four-phase numerator isolates both physical contrasts.
The factor A² is a unit modulo T for the coprime powers in the chart. -/
theorem four_phase_contrasts (A B U V W Z : ℤ) :
    B^2+A^2 ∣ (A^3*U + A^2*B*V + A*B^2*W + B^3*Z) -
      A^2*(A*(U-W)+B*(V-Z)) := ⟨A*W+B*Z, by ring⟩

/-- Every one-fall offset contrast for a fixed total rise lies strictly
between −3^R and 3^R, regardless of the positions selected. -/
theorem physical_contrast_bound (R r s : ℕ) (hr : r≤R) (hs : s≤R) :
    |rawPair r (R-r) 1 - rawPair s (R-s) 1| < (3:ℤ)^R := by
  have form (i : ℕ) (hi : i≤R) : rawPair i (R-i) 1 =
      (3:ℤ)^R + 2^i*3^(R-i)-2^(R+1) := by
    rw [show R+1 = (i+(R-i))+1 by omega]
    have h : (3:ℤ)^R = 3^i*3^(R-i) := by rw [←pow_add,show i+(R-i)=R by omega]
    simp only [rawPair,pow_add,pow_one,h]
    ring
  have small (i : ℕ) (hi : i≤R) : (2:ℤ)^i*3^(R-i) ≤ 3^R := by
    calc (2:ℤ)^i*3^(R-i) ≤ (3:ℤ)^i*3^(R-i) := by gcongr; norm_num
         _ = _ := by rw [←pow_add,show i+(R-i)=R by omega]
  rw [form r hr,form s hs]
  have pr : (0:ℤ) < 2^r*3^(R-r) := by positivity
  have ps : (0:ℤ) < 2^s*3^(R-s) := by positivity
  have := small r hr
  have := small s hs
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

private theorem gap_positive (t h n : ℕ) (hn : 0<n) :
    0 < rawPair t (h+n) 1 - rawPair (t+n) h 1 := by
  rw [Collatz.Wave8.CycleForcingOrderEightRepair.coupled_offset_difference]
  have hp : (2:ℤ)^n < 3^n := pow_lt_pow_left₀ (by decide) (by decide) hn.ne'
  positivity

/-- The two successive physical gaps at three distinct rises have different
2-adic valuations. Thus the three offsets cannot form an arithmetic progression. -/
theorem physical_triple (t h n m : ℕ) (hn : 0<n) (hm : 0<m) :
    let u := rawPair t ((h+m)+n) 1
    let v := rawPair (t+n) (h+m) 1
    let w := rawPair ((t+n)+m) h 1
    w < v ∧ v < u ∧ u+w ≠ 2*v := by
  intro u v w
  have du := Collatz.Wave8.CycleForcingOrderEightRepair.coupled_offset_difference t (h+m) n
  have dw := Collatz.Wave8.CycleForcingOrderEightRepair.coupled_offset_difference (t+n) h m
  change u-v = _ at du
  change v-w = _ at dw
  refine ⟨sub_pos.mp (gap_positive _ _ _ hm),sub_pos.mp (gap_positive _ _ _ hn),?_⟩
  intro eqn
  have neq : 3^(h+m)*((3:ℤ)^n-2^n) = 2^n*(3^h*(3^m-2^m)) := by
    apply mul_left_cancel₀ (pow_ne_zero t (by decide : (2:ℤ) ≠ 0))
    rw [pow_add (2:ℤ)] at dw
    linear_combination -du + dw + eqn
  have H := congrArg (fun z : ℤ => (z : ZMod 2)) neq
  push_cast at H
  simp [show (3:ZMod 2)=1 by decide,show (2:ZMod 2)=0 by decide,hn.ne',hm.ne'] at H

private def f77 : List ℤ := [1, 1, 0, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 1, 0, 0, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 0, 0, 1, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 1]
private def entry (h : Fin 23) (p : Fin 4) (q : Fin 25) : ℤ :=
  let j := (25*p.val+76*q.val)%100
  if j<h.val then 0 else f77[j-h.val]?.getD 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
/-- The coefficient vector used for the convolution is the actual Wave 7F
degree-154 factor, written in the squared variables A,B. -/
theorem factor_coefficients {a b : ℤ} (ha : 0<a) (hab : a<b) :
    Collatz.Wave7.CycleForcingModLockedSphere.form (a^2) (b^2) f77 = factor154 a b := by
  let A := a^2
  let B := b^2
  have hl : A < B := pow_lt_pow_left₀ hab ha.le (by decide)
  have hp : 0 < A := sq_pos_of_pos ha
  have hq : 0 < B := hp.trans hl
  have n : 0 < pairDen A B := by unfold pairDen; positivity
  have hd := (unequal_pair_quotient ha hab 0 0).1
  apply mul_right_cancel₀ n.ne'
  change _ = factor154 a b * pairDen (a^2) (b^2)
  rw [←hd]
  change Collatz.Wave7.CycleForcingModLockedSphere.form A B f77 * pairDen A B = b^200-a^200
  rw [show b^200-a^200 = B^100-A^100 by dsimp [A,B]; ring]
  norm_num [Collatz.Wave7.CycleForcingModLockedSphere.form,f77,pairDen]
  ring

set_option maxRecDepth 5000 in
private theorem basis_checks :
    (∀ (h : Fin 23) (p : Fin 4) (q : Fin 25),
       entry h p q + entry h 0 0 = entry h p 0 + entry h 0 q) ∧
    (∀ (h : Fin 23) (q : Fin 25),
       entry h 0 q + entry h 2 q = entry h 1 q + entry h 3 q) := by decide +kernel

private def pick (u v w : ℤ) (a : Fin 3) := if a=0 then u else if a=1 then v else w

private theorem rectangle_labels (u v w : ℤ) (hv : v<u) (hw : w<v) (hap : u+w≠2*v) :
    ∀ a b c d : Fin 3, a≠b →
      pick u v w a + pick u v w d = pick u v w b + pick u v w c → a=c ∧ b=d := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> norm_num [pick] <;> omega

/-- For a degree-at-most-99 offset polynomial divisible by f77, convolution
with its 23 quotient coefficients gives exactly this hypothesis. All three
physical rise types force the period-four contrasts to vanish, even when
the type depends jointly on both CRT coordinates. -/
theorem mixed_phase_rigidity (u v w : ℤ) (hv : v<u) (hw : w<v) (hap : u+w≠2*v)
    (color : Fin 4 → Fin 25 → Fin 3) (onto : ∀ t, ∃ p q, color p q=t)
    (coeff : Fin 23 → ℤ)
    (expansion : ∀ p q, pick u v w (color p q) = ∑ h, coeff h * entry h p q) :
    ∀ p q, color p q = color 0 q := by
  let f := fun p q => pick u v w (color p q)
  have rectangle (p q) : f p q + f 0 0 = f p 0 + f 0 q := by
    simp only [f,expansion,←Finset.sum_add_distrib,←mul_add]
    exact Finset.sum_congr rfl (fun h _ => by rw [basis_checks.1])
  have balance (q) : f 0 q + f 2 q = f 1 q + f 3 q := by
    simp only [f,expansion,←Finset.sum_add_distrib,←mul_add]
    exact Finset.sum_congr rfl (fun h _ => by rw [basis_checks.2])
  intro p q
  by_contra ne
  have pin (i j k l) (diff : color i j ≠ color k j) :
      color i j = color i l ∧ color k j = color k l := by
    apply rectangle_labels u v w hv hw hap _ _ _ _ diff
    change f i j + f k l = f k j + f i l
    linear_combination rectangle i j + rectangle k l - rectangle k j - rectangle i l
  have fixed (i l) : color i l = color i q := by
    by_cases d : color i q = color 0 q
    · exact (pin p q i l (by rwa [d])).2.symm
    · exact (pin i q 0 l d).1.symm
  have allTypes : ∀ t : Fin 3, ∃ i : Fin 4, color i q=t := by
    intro t
    obtain ⟨i,j,h⟩ := onto t
    exact ⟨i,(fixed i j).symm.trans h⟩
  have colonto : ∀ t : Fin 3, t=color 0 q ∨ t=color 1 q ∨ t=color 2 q ∨ t=color 3 q := by
    intro t
    obtain ⟨i,h⟩ := allTypes t
    fin_cases i <;> simp_all
  obtain ⟨t,fail⟩ := three_symbols_unbalanced _ _ _ _ colonto
  apply fail
  by_cases d : color 0 q = color 1 q
  · have rest : color 2 q = color 3 q := by
      by_contra nr
      have pin' := rectangle_labels u v w hv hw hap _ _ _ _ nr (show f 2 q+f 0 q=f 3 q+f 1 q by linarith only [balance q])
      exact nr (pin'.1.trans (d.symm.trans pin'.2.symm))
    rw [d,rest]
  · obtain ⟨eq0,eq1⟩ := rectangle_labels u v w hv hw hap _ _ _ _ d (balance q)
    rw [eq0,←eq1]
    simp [List.count_cons,add_comm]

private def fullEntry (h : Fin 21) (p : Fin 4) (q : Fin 25) : ℤ :=
  entry ⟨h,by omega⟩ p q + entry ⟨h.val+2,by omega⟩ p q

/-- Every coefficient sequence divisible by F(X)(1+X²) repeats at period
25. This symbolic obstruction allows arbitrarily many physical types. -/
theorem full_symbolic_period (coeff : Fin 21 → ℤ) (p : Fin 4) (q : Fin 25) :
    (∑ h, coeff h * fullEntry h p q) = ∑ h, coeff h * fullEntry h 0 q := by
  have rep : ∀ (h : Fin 21) (i : Fin 4) (j : Fin 25),
      fullEntry h i j = fullEntry h 0 j := by decide +kernel
  exact Finset.sum_congr rfl (fun h _ => by rw [rep h p q])

private theorem odd_exponents (e d : ℕ) (x y : ℤ) (hx : (x : ZMod 2)=1)
    (hy : (y : ZMod 2)=1) (eqn : 2^e*x=2^d*y) : e=d := by
  have bound (i j : ℕ) (u v : ℤ) (odd : (u : ZMod 2)=1)
      (eq1 : 2^i*u=2^j*v) : j ≤ i := by
    by_contra! gt
    have eq2 : u = 2^(j-i)*v := by
      apply mul_left_cancel₀ (pow_ne_zero i (by decide : (2:ℤ) ≠ 0))
      rw [←mul_assoc,←pow_add,show i+(j-i)=j by omega]
      exact eq1
    have red := congrArg (fun z : ℤ => (z : ZMod 2)) eq2
    push_cast at red
    simp [odd,show (2:ZMod 2)=0 by decide,show j-i≠0 by omega] at red
  exact Nat.le_antisymm (bound d e y x hy eqn.symm) (bound e d x y hx eqn)

private def gapUnit (h f : ℕ) : ℤ := (2^f-1)*3^h-2^(h+f)

private theorem raw_gap (r h f : ℕ) : rawPair r h f-3^(r+h) = 2^r*gapUnit h f := by
  simp only [rawPair,gapUnit,pow_add]; ring

/-- A normalized physical offset identifies its gauge, rise split, and internal
fall. A periodic complete weight sequence cannot hide a longer primitive
period in these physical data. The second fall follows from successive gauges. -/
theorem physical_weight_injective (r h f e s k g d : ℕ)
    (hr : 0<r) (hh : 0<h) (hf : 0<f) (hs : 0<s) (hk : 0<k) (hg : 0<g)
    (sums : r+h=s+k) (eqn : (2:ℤ)^e*rawPair r h f=2^d*rawPair s k g) :
    e=d ∧ r=s ∧ h=k ∧ f=g := by
  have two : (2:ZMod 2)=0 := by decide
  have three : (3:ZMod 2)=1 := by decide
  have rawOdd (i j l : ℕ) (hi : 0 < i) : ((rawPair i j l : ℤ) : ZMod 2)=1 := by
    unfold rawPair
    push_cast
    simp [two,three,hi.ne']
  have gapOdd (j l : ℕ) (hl : 0<l) : ((gapUnit j l : ℤ) : ZMod 2)=1 := by
    unfold gapUnit
    push_cast
    simp [two,three,hl.ne']
  have ed := odd_exponents e d _ _ (rawOdd _ _ _ hr) (rawOdd _ _ _ hs) eqn
  subst d
  have same := mul_left_cancel₀ (pow_ne_zero e (by decide : (2:ℤ)≠0)) eqn
  have scaled : (2:ℤ)^r*gapUnit h f=2^s*gapUnit k g := by rw [←raw_gap,←raw_gap,sums,same]
  have rs := odd_exponents r s _ _ (gapOdd _ _ hf) (gapOdd _ _ hg) scaled
  subst s
  have hEq : h=k := by omega
  subst k
  have pos : (2:ℤ)^h < 3^h := pow_lt_pow_left₀ (by decide) (by decide) hh.ne'
  have powers : (2:ℤ)^(r+f) = 2^(r+g) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr pos.ne')
    unfold rawPair at same
    linarith only [same]
  have := pow_right_injective₀ (by decide : 0<(2:ℤ)) (by decide) powers
  exact ⟨rfl,rfl,rfl,by omega⟩

/-- For every four-cell relation the binary flag and the three physical
offsets balance separately, even if the flag varies on both CRT coordinates. -/
theorem flag_separation (A a b c d delta : ℤ) (hA : Odd A)
    (ha : Odd a) (hb : Odd b) (hc : Odd c) (hd : Odd d)
    (lo : -2 ≤ delta) (hi : delta ≤ 2)
    (balance : 2*(a+b-c-d)=A*delta) : delta=0 ∧ a+b=c+d := by
  obtain ⟨i,hi'⟩ := hA
  have cp : IsCoprime (4:ℤ) A := ⟨i^2,1-2*i,by rw [hi']; ring⟩
  obtain ⟨e,he⟩ := ha
  obtain ⟨f,hf⟩ := hb
  obtain ⟨g,hg⟩ := hc
  obtain ⟨h,hh⟩ := hd
  have dvd : (4:ℤ) ∣ A*delta := ⟨e+f-g-h,by linarith only [balance,he,hf,hg,hh]⟩
  obtain ⟨v,hv⟩ := cp.dvd_mul_left_iff.mp dvd
  have z : delta=0 := by omega
  rw [z,mul_zero] at balance
  exact ⟨z,by omega⟩

/-- A binary rectangle-additive table varies on at most one CRT coordinate. -/
theorem binary_axes (g : Fin 4 → Fin 25 → Fin 2)
    (rect : ∀ p q, (g p q : ℕ)+g 0 0 = g p 0 + (g 0 q : ℕ)) :
    (∀ p q, g p q = g 0 q) ∨ (∀ p q, g p q = g p 0) := by
  by_cases same : ∀ p, g p 0 = g 0 0
  · left
    intro p q
    apply Fin.ext
    have h := rect p q
    rw [same p] at h
    omega
  · push Not at same
    obtain ⟨p,hp⟩ := same
    right
    intro i j
    have hj : g 0 j = g 0 0 := by
      have h := rect p j
      have hn : (g p 0).val ≠ (g 0 0).val := fun e => hp (Fin.ext e)
      apply Fin.ext
      omega
    apply Fin.ext
    have h := rect i j
    rw [hj] at h
    omega

/-- The four nonconstant balanced binary phase masks select an adjacent
pair. Their quotient by A+B is one of these four units modulo B²+A². -/
theorem adjacent_units (A B : ℤ) (cp : IsCoprime A B) :
    let T := B^2+A^2
    IsCoprime T (A^2) ∧ IsCoprime T (A*B) ∧ IsCoprime T (B^2) ∧
      IsCoprime T (A^2-A*B+B^2) := by
  intro T
  have ca : IsCoprime T A := by
    simpa only [T,pow_two] using (cp.symm.pow_left (m := 2)).add_mul_right_left A
  have cb : IsCoprime T B := by
    simpa only [T,pow_two,add_comm] using (cp.pow_left (m := 2)).add_mul_right_left B
  refine ⟨ca.pow_right,ca.mul_right cb,cb.pow_right,?_⟩
  rw [show A^2-A*B+B^2 = -(A*B)+T*1 by dsimp [T]; ring]
  exact (ca.mul_right cb).neg_right.add_mul_left_right 1

private def mark (j : ℕ) : ℕ := if j%4=0 ∨ j%4=3 then 1 else 0
private def base (j : ℕ) := giantK + min ((j%25)/5) 2
private def disp (j : ℕ) := 1-mark j
private def val25 (U V W : ℤ) (j : ℕ) :=
  if j%25 < 5 then U else if j%25 < 10 then V else W
private def weight (A U V W : ℤ) (j : ℕ) := 2*val25 U V W j - (mark j : ℤ)*A
def baseP (t : ℕ) := rawPair t (2*giantK-t) 1

def circuit (i : ℕ) : Circuit :=
  let j := i/2
  let r := base j + mark j
  let f := 1+mark j
  if i%2=0 then ⟨r,f⟩ else ⟨2*giantK-r, 2*(giantS-giantK)+disp (j+1)-disp j-f⟩

theorem primitive_chart :
    (∀ i : Fin 200, 0 < (circuit i.val).rise ∧ 0 < (circuit i.val).fall) ∧
    (∀ h : Fin 200, 0 < h.val → ∃ i : Fin 200, circuit i.val ≠ circuit (i.val+h.val)) := by
  decide +kernel

private def U := baseP giantK
private def V := baseP (giantK+1)
private def W := baseP (giantK+2)

/-- The physical transfer includes both values of the inter-pair cut gauge. -/
theorem three_pair_transfer (j : ℕ) :
    (2:ℤ)^disp j * rawPair (circuit (2*j)).rise (circuit (2*j+1)).rise
      (circuit (2*j)).fall = weight chartA U V W j := by
  have e : (2*j)%2=0 := by omega
  have o : (2*j+1)%2≠0 := by omega
  have a : (2*j)/2=j := by omega
  have b : (2*j+1)/2=j := by omega
  have v : baseP (base j) = val25 U V W j := by
    unfold val25
    split_ifs with h t
    · have : base j = giantK := by unfold base; omega
      rw [this]; rfl
    · have : base j = giantK+1 := by unfold base; omega
      rw [this]; rfl
    · have : base j = giantK+2 := by unfold base; omega
      rw [this]; rfl
  have sm : base j < 2*giantK := by
    have g : 2 < giantK := by decide
    unfold base; omega
  have fix := coupled_pair_identity (base j) (2*giantK-(base j+1))
  rw [show 2*giantK-(base j+1)+1=2*giantK-base j by omega,
      show base j+(2*giantK-(base j+1))+1=2*giantK by omega] at fix
  simp only [circuit,e,o,a,b,ite_true,ite_false,disp,weight,←v]
  rcases (show mark j=0 ∨ mark j=1 by unfold mark; split_ifs <;> simp) with h|h
  · simp [h,baseP]
  · simpa [h,baseP,chartA] using fix

private def mom (w : ℕ → ℤ) (A B : ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, j => A*mom w A B n j + B^n*w (j+n)

private theorem mom_cat (w : ℕ → ℤ) (A B : ℤ) (n h j : ℕ) :
    mom w A B (n+h) j = A^h*mom w A B n j + B^n*mom w A B h (j+n) := by
  induction h with
  | zero => simp [mom]
  | succ h ih =>
    change A*mom w A B (n+h) j + B^(n+h)*w (j+(n+h)) = _
    rw [ih,mom,pow_add,pow_succ,Nat.add_assoc]
    ring

private theorem mom_period {w : ℕ → ℤ} {h : ℕ} (per : ∀ j, w (j+h) = w j)
    (A B : ℤ) (n j : ℕ) : mom w A B n (j+h) = mom w A B n j := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [mom, ih, show j+h+n=j+n+h by omega, per]

private theorem mom_cross {w : ℕ → ℤ} {h : ℕ} (short : ∀ j, w (j+h) = w j)
    (long : ∀ j, w (j+100) = w j) (A B : ℤ) :
    (B^h-A^h)*mom w A B 100 0 = (B^100-A^100)*mom w A B h 0 := by
  have l := mom_cat w A B 100 h 0
  have r := mom_cat w A B h 100 0
  rw [Nat.zero_add, Nat.add_comm 100 h, mom_period long A B h 0] at l
  rw [mom_period short A B 100 0] at r
  linarith only [l,r]


private def short25 (A B U V W : ℤ) :=
  U*A^20 + V*A^15*B^5 + W*(A^10*B^10+A^5*B^15+B^20)

def numerator (A B U V W : ℤ) :=
  2*(B^2+A^2)*short25 A B U V W - A*(A^2-A*B+B^2)*phi25 A B

private theorem mom_linear (A B U V W : ℤ) (n j : ℕ) :
    mom (weight A U V W) A B n j =
    2*mom (val25 U V W) A B n j-A*mom (fun i => (mark i : ℤ)) A B n j := by
  induction n with
  | zero => simp [mom]
  | succ n ih => simp only [mom,ih,weight]; ring

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem periodic_quotients {a b : ℤ} (ha : 0<a) (hab : a<b) (U V W : ℤ) :
    let A := a^2
    let B := b^2
    mom (val25 U V W) A B 100 0 = factor154 a b*((B^2+A^2)*short25 A B U V W) ∧
    mom (fun i => (mark i : ℤ)) A B 100 0 =
      factor154 a b*((A^2-A*B+B^2)*phi25 A B) := by
  intro A B
  let F := factor154 a b
  have pos : 0 < A := sq_pos_of_pos ha
  have lt : A < B := pow_lt_pow_left₀ hab ha.le (by decide)
  have den : B^100-A^100 = F*pairDen A B := by
    simpa only [A,B,← pow_mul] using (unequal_pair_quotient ha hab 0 0).1
  have ce := mom_cross (w := fun i => (mark i : ℤ)) (h := 4)
    (fun j => by simp [mark]) (fun j => by simp [mark,Nat.add_mod]) A B
  have co := mom_cross (w := val25 U V W) (h := 25)
    (fun j => by simp [val25]) (fun j => by simp [val25,Nat.add_mod]) A B
  have short4 : mom (fun i => (mark i : ℤ)) A B 4 0 = (B+A)*(A^2-A*B+B^2) := by
    norm_num [mom,mark]; ring
  have short : mom (val25 U V W) A B 25 0 =
      (A^4+A^3*B+A^2*B^2+A*B^3+B^4)*short25 A B U V W := by
    norm_num [mom,val25,short25]; ring
  rw [den,short4] at ce
  rw [den,short] at co
  have ne (h : ℕ) (nz : h ≠ 0) : B^h-A^h ≠ 0 :=
    (sub_pos.mpr (pow_lt_pow_left₀ lt pos.le nz)).ne'
  have e : mom (fun i => (mark i : ℤ)) A B 100 0 =
      F*((A^2-A*B+B^2)*phi25 A B) := by
    apply mul_left_cancel₀ (ne 4 (by decide))
    rw [ce]; unfold pairDen phi25; ring
  have o : mom (val25 U V W) A B 100 0 = F*((B^2+A^2)*short25 A B U V W) := by
    apply mul_left_cancel₀ (ne 25 (by decide))
    rw [co]; unfold pairDen; ring
  exact ⟨o,e⟩

private theorem quotient {a b : ℤ} (ha : 0<a) (hab : a<b) (U V W : ℤ) :
    let A := a^2
    let B := b^2
    mom (weight A U V W) A B 100 0 = factor154 a b*numerator A B U V W := by
  intro A B
  obtain ⟨o,e⟩ := periodic_quotients ha hab U V W
  rw [mom_linear,e,o]
  unfold numerator; ring

/-- Full T cancellation for the three-rise control with constant gauge zero.
The three actual offsets are 2U−A, 2V−A, 2W−A by the pair identity. -/
theorem constant_gauge_quotient {a b : ℤ} (ha : 0<a) (hab : a<b) (U V W : ℤ) :
    let A := a^2
    let B := b^2
    mom (val25 (2*U-A) (2*V-A) (2*W-A)) A B 100 0 =
      factor154 a b*(B^2+A^2)*(2*short25 A B U V W-A*phi25 A B) := by
  intro A B
  rw [(periodic_quotients ha hab (2*U-A) (2*V-A) (2*W-A)).1]
  unfold short25 phi25
  ring

/-- All three long physical offsets drop out at order eight for the control
chart. The remaining term is a unit for the actual powers of two and three. -/
theorem three_component_coprime (U V W : ℤ) :
    IsCoprime (chartB^2+chartA^2) (numerator chartA chartB U V W) := by
  let A := chartA
  let B := chartB
  let T := B^2+A^2
  let J := B^5*(B^5+A^5)*(B^8-B^6*A^2+B^4*A^4-B^2*A^6+A^8)
  have f : phi25 A B = A^20+T*J := by unfold phi25; dsimp [T,J]; ring
  have cp : IsCoprime A B := (show IsCoprime (3:ℤ) 2 from ⟨1,-1,by decide⟩).pow
  have ca : IsCoprime T A := by
    simpa only [T,pow_two] using (cp.symm.pow_left (m := 2)).add_mul_right_left A
  have cb : IsCoprime T B := by
    simpa only [T,pow_two,add_comm] using (cp.pow_left (m := 2)).add_mul_right_left B
  have u : IsCoprime T (A^22*B) := ca.pow_right.mul_right cb
  let q := 2*short25 A B U V W-A^21-A*(A^2-A*B+B^2)*J
  have e : numerator A B U V W = A^22*B + T*q := by
    unfold numerator; rw [f]; dsimp [T,q]; ring
  change IsCoprime T (numerator A B U V W)
  rw [e]
  exact u.add_mul_left_right q

private def physicalWord := (List.range 200).map circuit

def rotation (i : Fin 200) := physicalWord.rotate i.val

private theorem base_counts : circuitOdds physicalWord = 200*giantK ∧
    circuitSteps physicalWord = 200*giantS ∧ ∀ c ∈ physicalWord, 6 ≤ c.rise := by decide +kernel

private theorem long_first_rise (c : Circuit) (cs : List Circuit) (hr : 6≤c.rise) :
    7*(3:ℚ)^circuitOdds (c::cs) ≤ 8*(circuitOffset (c::cs) : ℚ) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hr
  have h : 8*(2:ℚ)^c.rise ≤ 3^c.rise := by
    rw [ht,pow_add,pow_add]
    have h0 : (2:ℚ)^t ≤ 3^t := by gcongr; norm_num
    nlinarith only [h0,pow_nonneg (by norm_num : (0:ℚ)≤2) t]
  have diff : (2:ℕ)^c.rise ≤ 3^c.rise := Nat.pow_le_pow_left (by decide) _
  have cp : circuitOdds (c::cs) = c.rise + circuitOdds cs := rfl
  simp only [cp,circuitOffset,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub diff,Nat.cast_ofNat,pow_add]
  have h1 := mul_le_mul_of_nonneg_left h (show (0:ℚ)≤3^circuitOdds cs by positivity)
  nlinarith only [h1, show (0:ℚ) ≤ 2^c.rise*2^c.fall*(circuitOffset cs : ℚ) by positivity]

private theorem power_gap_200 (a b : ℚ) (ha : 0<a) (hb : 0<b)
    (hn : 2^90*b < (2^90+1)*a) :
    8*2^82*(b^200-a^200) < 7*a^200 := by
  let R := ((2:ℚ)^90+1)/2^90
  have small : 8*(2:ℚ)^82*(R^200-1)<7 := by decide +kernel
  have step : b < R*a := by dsimp only [R]; linarith only [hn]
  have high := pow_lt_pow_left₀ step hb.le (by decide : 200 ≠ 0)
  rw [mul_pow] at high
  have fin := mul_lt_mul_of_pos_right small (pow_pos ha 200)
  linarith only [fin,high]

private theorem floor_from_signature (c : Circuit) (tail : List Circuit) (k s : ℕ)
    (hfirst : 6 ≤ c.rise)
    (hk : circuitOdds (c::tail) = 200*k) (hs : circuitSteps (c::tail) = 200*s)
    (hgap : (3:ℕ)^k < 2^s) (hnear : (2:ℕ)^90*2^s < (2^90+1)*3^k) :
    (2:ℚ)^82 < (circuitOffset (c::tail) : ℚ) /
      (2^circuitSteps (c::tail)-3^circuitOdds (c::tail)) := by
  let a := (3:ℚ)^k
  let b := (2:ℚ)^s
  have ha : 0<a := by dsimp [a]; positivity
  have hb : 0<b := by dsimp [b]; positivity
  have hl : a<b := by dsimp only [a,b]; exact_mod_cast hgap
  have hn : 2^90*b < (2^90+1)*a := by dsimp only [a,b]; exact_mod_cast hnear
  have bound := power_gap_200 a b ha hb hn
  have first := long_first_rise c tail hfirst
  rw [hk,Nat.mul_comm 200 k,pow_mul] at first
  change 7*a^200 ≤ _ at first
  rw [hs,hk,Nat.mul_comm 200 s,Nat.mul_comm 200 k,pow_mul,pow_mul]
  change (2:ℚ)^82 < _/(b^200-a^200)
  apply (lt_div_iff₀ (sub_pos.mpr (pow_lt_pow_left₀ hl ha.le (by decide)))).mpr
  linarith only [bound,first]

/-- Every one of the 200 actual rational fixed cuts clears the stronger floor. -/
theorem every_valley_above (i : Fin 200) :
    (2:ℚ)^82 < (circuitOffset (rotation i) : ℚ) /
      (2^circuitSteps (rotation i)-3^circuitOdds (rotation i)) := by
  have perm := List.rotate_perm physicalWord i.val
  change List.Perm (rotation i) physicalWord at perm
  have hk := (perm.map Circuit.rise).sum_eq
  have hs := (perm.map (fun c => c.rise+c.fall)).sum_eq
  change circuitOdds (rotation i) = circuitOdds physicalWord at hk
  change circuitSteps (rotation i) = circuitSteps physicalWord at hs
  rcases e : rotation i with _|⟨c,cs⟩
  · have hlen := perm.length_eq
    rw [e,show physicalWord.length=200 by simp [physicalWord]] at hlen
    contradiction
  · rw [e] at perm hk hs
    have hr := base_counts.2.2 c (perm.mem_iff.mp List.mem_cons_self)
    exact floor_from_signature _ _ _ _ hr (hk.trans base_counts.1) (hs.trans base_counts.2.1)
      giant_power_gap.1 giant_power_gap.2


private def chartPair (j : ℕ) := [circuit (2*j),circuit (2*j+1)]
private def chartPrefix : ℕ → List Circuit
  | 0 => []
  | n+1 => chartPrefix n ++ chartPair n

private theorem count_pair : ∀ j : Fin 100, circuitOdds (chartPair j.val) = 2*giantK ∧
    circuitSteps (chartPair j.val)+disp j.val = 2*giantS+disp (j.val+1) := by decide +kernel

private theorem int_pair (c d : Circuit) : (circuitOffset [c,d] : ℤ) =
    rawPair c.rise d.rise c.fall := by
  have p (n : ℕ) : (2:ℕ)^n ≤ 3^n := Nat.pow_le_pow_left (by decide) _
  simp [circuitOffset,circuitOdds,rawPair,Nat.cast_sub (p _)]

private theorem cat_offset (x y : List Circuit) :
    circuitOffset (x++y) =
    3^(circuitOdds y)*circuitOffset x + 2^(circuitSteps x)*circuitOffset y := by
  induction x with
  | nil => simp [circuitOffset,circuitSteps]
  | cons c x ih =>
    simp only [List.cons_append,circuitOffset,circuitOdds,circuitSteps,List.map_append,
      List.sum_append,List.map_cons,List.sum_cons,pow_add] at *
    rw [ih]
    ring

private theorem prefix_correct (n : ℕ) (hn : n≤100) :
    circuitSteps (chartPrefix n) = 2*giantS*n+disp n ∧
    (circuitOffset (chartPrefix n) : ℤ) =
      mom (weight chartA U V W) chartA chartB n 0 := by
  induction n with
  | zero => exact ⟨by decide,by simp [chartPrefix,circuitOffset,mom]⟩
  | succ n ih =>
    obtain ⟨steps,offset⟩ := ih (by omega)
    have ⟨k,s⟩ := count_pair ⟨n,by omega⟩
    change circuitSteps (chartPair n)+disp n = 2*giantS+disp (n+1) at s
    change circuitOdds (chartPair n) = 2*giantK at k
    have lens (x y : List Circuit) : circuitSteps (x++y)=circuitSteps x+circuitSteps y := by
      simp [circuitSteps]
    constructor
    · rw [chartPrefix,lens,steps,Nat.mul_succ]
      omega
    · simp only [chartPrefix,cat_offset,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
        k,steps,pow_add,offset,mom,Nat.zero_add]
      rw [pow_mul (2:ℤ) (2*giantS) n]
      change chartA*_ + chartB^n*2^disp n*(circuitOffset (chartPair n) : ℤ) = _
      rw [chartPair,int_pair,mul_assoc (chartB^n) (2^disp n),three_pair_transfer]

/-- The degree-154 certificate holds for the exact chronological offset of
the 200 physical circuits at the unshifted origin. -/
theorem physical_quotient :
    let a := (3:ℤ)^giantK
    let b := (2:ℤ)^giantS
    (circuitOffset (rotation 0) : ℤ) = factor154 a b * numerator chartA chartB U V W := by
  intro a b
  have ha : 0<a := by dsimp [a]; positivity
  have hl : a<b := by dsimp only [a,b]; exact_mod_cast giant_power_gap.1
  have hp := quotient ha hl U V W
  have eA : a^2=chartA := by rw [chartA,Nat.mul_comm,pow_mul]
  have eB : b^2=chartB := by rw [chartB,Nat.mul_comm,pow_mul]
  rw [eA,eB] at hp
  rw [show rotation 0 = chartPrefix 100 by decide +kernel]
  exact (prefix_correct 100 (by decide)).2.trans hp

end Pairs

namespace Cuts

open Collatz.Theory Collatz.Wave7.CycleForcingModLockedSphere
open Collatz.Wave8.CycleForcingOrderEightRepair (RampSignature floorTrace floorTrace_sound)
open Collatz.Wave6.CycleForcingSphereGluing (IncomingDepth FirstBelow)
open Collatz.Wave5.CycleForcingLatticeAndGluing (circuitBits giantK giantS)
open Collatz.Wave1.AdelicSpectral.RationalWords (follows follows_iff)

/-- Lock an initial list of complete circuits, balance its two budgets in the
next circuit, then perform the certified disjoint interior fall moves. -/
def pinnedArc (left : Bool) (last : ℕ) (front : List Circuit) (donors : List ℕ) :
    List Circuit := Id.run do
  let base := lockedArc true left last
  let n := front.length+1
  let head := base.take n
  let balance : Circuit :=
    ⟨circuitOdds head-circuitOdds front, (head.map Circuit.fall).sum-(front.map Circuit.fall).sum⟩
  return (front ++ [balance] ++ base.drop n).zipIdx.map fun (c,i) =>
    ⟨c.rise,c.fall+(if i+1 ∈ donors then 1 else 0)-(if i ∈ donors then 1 else 0)⟩

private def powM (m a n : ℕ) : ZMod m := Nat.powMod a n m

private theorem powM_eq (m a n : ℕ) : powM m a n = (a : ZMod m)^n := by
  simp [powM, Nat.powMod_def, ZMod.natCast_mod]

private def modArc (m : ℕ) : List Circuit → ZMod m × ZMod m
  | [] => (1,0)
  | c::cs =>
    let p := modArc m cs
    let a := powM m 3 c.rise
    (a*p.1, p.1*(a-powM m 2 c.rise)+powM m 2 (c.rise+c.fall)*p.2)

private theorem modArc_eq (m : ℕ) (cs : List Circuit) :
    modArc m cs = ((3 : ZMod m)^circuitOdds cs, (circuitOffset cs : ZMod m)) := by
  induction cs with
  | nil => simp [modArc, circuitOdds, circuitOffset]
  | cons c cs ih =>
    have h : 2^c.rise ≤ 3^c.rise := Nat.pow_le_pow_left (by decide) _
    simp [modArc, ih, powM_eq, circuitOdds, circuitOffset, Nat.cast_sub h, pow_add]

/-- The test includes the odd endpoint after the tenth circuit. Both complete
arc transfers use the product 385 * 13 * 17. Ticks are on the ordinary clock. -/
def TenPass (arc : List Circuit) (incoming x target d tick state : ℕ) : Prop :=
  let cs := arc.take 10
  let last := iter (circuitTicks cs) x
  follows (circuitBits cs) 1 x last ∧ last % 2 = 1 ∧
    ArcClosesMod 85085 arc x target ∧ IncomingDepth incoming x d ∧
    FirstBelow (2^71) x tick ∧ iter tick x = state

private theorem ten_of_checks (arc : List Circuit) (incoming x target d tick state : ℕ)
    (digits : follows (circuitBits (arc.take 10)) 1 x (iter (circuitTicks (arc.take 10)) x))
    (odd : iter (circuitTicks (arc.take 10)) x % 2 = 1)
    (transfer : powM 85085 2 (circuitSteps arc)*target =
      (modArc 85085 arc).1*x+(modArc 85085 arc).2)
    (pass : (Nat.powMod 2 incoming (3^d)*x+1) % 3^d = 0)
    (fail : (Nat.powMod 2 incoming (3^(d+1))*x+1) % 3^(d+1) ≠ 0)
    (crossing : floorTrace (2^71) tick x = some (tick,state)) :
    TenPass arc incoming x target d tick state := by
  refine ⟨digits, odd, ?_, ?_, floorTrace_sound crossing⟩
  · simpa only [powM_eq, modArc_eq, Nat.cast_ofNat, ArcClosesMod] using transfer
  · have residue (m : ℕ) : (2^incoming*x+1)%m = (Nat.powMod 2 incoming m*x+1)%m := by
      have h : Nat.powMod 2 incoming m ≡ 2^incoming [MOD m] := by simp [Nat.ModEq,Nat.powMod_def]
      exact ((h.mul_right x).add_right 1).symm
    exact ⟨Nat.dvd_of_mod_eq_zero ((residue _).trans pass),
      fun h => fail ((residue _).symm.trans (Nat.mod_eq_zero_of_dvd h))⟩

def cutX : ℕ := 1446521466903074413793550847
def cutY : ℕ := 629192085674622880333487359
def lastA : ℕ := 109429300692989313286366760593
def lastB : ℕ := 109614473142116784653424906249

def arcA : List Circuit :=
  pinnedArc true lastA
    [⟨9,1⟩,⟨1,1⟩,⟨4,1⟩,⟨2,1⟩,⟨5,1⟩,⟨1,2⟩,⟨2,3⟩,⟨1,1⟩,⟨1,1⟩,⟨9,3⟩]
    [12,24,32,36,42,46,48]

def arcB : List Circuit :=
  pinnedArc false lastB
    [⟨8,2⟩,⟨8,2⟩,⟨9,2⟩,⟨9,2⟩,⟨10,2⟩,⟨1,1⟩,⟨1,1⟩,⟨1,1⟩,⟨1,2⟩,⟨1,2⟩]
    [12,16,22,24,28,32,34,38,42,44]

set_option maxRecDepth 5000 in
/-- Both arrivals have exactly eighty ternary digits. Both ten-circuit
departures, composite modular transfers and first floor crossings hold. -/
theorem ten_circuit_lift :
    TenPass arcA lastB cutX cutY 80 237 1516774235553702384203 ∧
    TenPass arcB lastA cutY cutX 80 285 1428279742153640268127 := by
  constructor <;> apply ten_of_checks <;>
    first | exact (follows_iff _ _ _ _ (by decide)).mpr (by decide +kernel)
          | decide +kernel

/-- These reshaped arcs have the original 169-circuit totals and satisfy the
prefix slope bound, and their anchors meet the original height-box bounds. -/
theorem ten_circuit_signature :
    RampSignature arcA 84 giantK (84*giantS+1) ∧
    RampSignature arcB 85 giantK (85*giantS-1) ∧
    2^71 ≤ cutY ∧ cutY < 5296673413428764729312537490 ∧
    2*cutY ≤ cutX ∧ cutX < 3*cutY ∧
    (arcA.getLast?).map Circuit.fall = some lastA ∧
    (arcB.getLast?).map Circuit.fall = some lastB := by
  unfold RampSignature
  decide +kernel

end Cuts
namespace Sphere

open Collatz.Wave8.CycleForcingOrderEightRepair
open Collatz.Wave1.AdelicSpectral.RationalWords

/-- The first representative of a dyadic residue at or above the height lower bound. -/
def firstLift (d lower : ℕ) (r : ZMod (2^d)) : ℕ :=
  lower + (r - lower).val

/-- The height window has at most one lift. The closed-endpoint test also
applies when the shifted residue interval wraps through zero. -/
theorem unique_window_lift (d lo hi x : ℕ) (r : ZMod (2^d)) (width : hi < lo+2^d) :
    (lo ≤ x ∧ x ≤ hi ∧ (x : ZMod (2^d)) = r) ↔
      x = firstLift d lo r ∧ firstLift d lo r ≤ hi := by
  constructor
  · rintro ⟨le,top,rfl⟩
    have small : x-lo < 2^d := by omega
    have eqn : firstLift d lo (x : ZMod (2^d)) = x := by
      rw [firstLift, ← Nat.cast_sub le, ZMod.val_natCast_of_lt small]
      omega
    exact ⟨eqn.symm,eqn.le.trans top⟩
  · rintro ⟨rfl,top⟩
    refine ⟨Nat.le_add_right _ _,top,?_⟩
    rw [firstLift, Nat.cast_add, ZMod.natCast_zmod_val]
    abel

/-- Exact interval projection of an arbitrary chronological edit list. Its
odd sites must be the actual sites of the word, including moves near the cut. -/
theorem signed_window_projection (w : List Bool) (es : List UnitEdit) (lo hi x : ℕ)
    (sites : oddSites w 0 = es.map UnitEdit.after) (width : hi < lo+2^w.length) :
    let v := (3 : ZMod (2^w.length))⁻¹
    let r := siteSum v (es.map UnitEdit.before) 0 + editSum v es 0
    (lo ≤ x ∧ x ≤ hi ∧ ∃ y, follows w 1 x y) ↔
      x = firstLift w.length lo r ∧ firstLift w.length lo r ≤ hi := by
  intro v r
  have word := bidirectional_dyadic_prefix w es (x : ℤ) sites
  simp only [Int.cast_natCast] at word
  rw [← word]
  exact unique_window_lift _ _ _ _ r width

/-- Chronological odd rank inside a repeated mechanical block. -/
def rankAt {b k : ℕ} (i : Fin b × Fin k) : ℕ := i.1.val*k+i.2.val

/-- The interval applies directly to the sum in chronological rank order.
Moving an arbitrary rank to the left halves its mechanical weight. -/
theorem unrestricted_geometric_projection (k s b budget : ℕ) (hk : 0 < k)
    (hb : 0 < b) (cop : k.Coprime s) (edits : Finset (Fin b × Fin k))
    (hc : edits.card ≤ budget) (right : Fin b × Fin k → Bool)
    (ell u : ℝ) (he : 0 < ell)
    (hlo : ell ≤ b*((s:ℝ)*Real.log 2-k*Real.log 3))
    (hhi : (b:ℝ)*(s*Real.log 2-k*Real.log 3) ≤ u) (hu : u < 1) :
    let L := (b:ℝ)*(s*Real.log 2-k*Real.log 3)
    let G := (b:ℝ)*(1/(2*(Real.log 2/k)))
    let g := fun i : Fin b × Fin k => (2:ℝ)^(rankAt i*s/k)/3^(rankAt i)
    let X := (∑ i, movedWeight edits right g i)/(3*(Real.exp L-1))
    (G-budget/2)*(1-u)/(3*u) ≤ X ∧ X ≤ (G+b/2+budget)/(3*ell*(1-u)) := by
  classical
  intro L G g X
  let q : Fin k ≃ Fin k := Equiv.ofBijective _ (grid_residues_bijective k s hk cop)
  let e := Equiv.prodCongr (Equiv.refl (Fin b)) q
  let phase := fun i : Fin b × Fin k => (rankAt (e.symm i) : ℝ)/((b:ℝ)*k)
  have hp (i) : 0 ≤ phase i ∧ phase i ≤ 1 := by
    have bound : rankAt (e.symm i) < b*k := by
      calc
        _ < ((e.symm i).1.val+1)*k := by
          simp only [rankAt,Nat.add_mul,Nat.one_mul]
          exact Nat.add_lt_add_left (e.symm i).2.isLt _
        _ ≤ _ := Nat.mul_le_mul_right _ (e.symm i).1.isLt
    dsimp only [phase]
    constructor
    · positivity
    · apply (div_le_one (by positivity)).mpr
      exact_mod_cast bound.le
  let grid := fun i : Fin b × Fin k => Real.exp (-(Real.log 2/k))^(i.2 : ℕ)
  have sum_eq : (∑ i, movedWeight edits right g i) =
      ∑ i, Real.exp (phase i*L) *
        movedWeight (edits.map e.toEmbedding) (fun j => right (e.symm j)) grid i := by
    apply Fintype.sum_equiv e
    intro i
    have rem : (rankAt i*s)%k = (e i).2.val := by
      change ((i.1.val*k+i.2.val)*s)%k = i.2.val*s%k
      rw [Nat.add_mul, Nat.mul_right_comm _ k s, Nat.mul_add_mod_self_right]
    have base : g i = Real.exp (phase (e i)*L)*grid (e i) := by
      simpa only [g, phase, Equiv.symm_apply_apply, grid, ← rem, L] using
        mechanical_grid_weight (rankAt i) k s b hk hb
    have mem : e i ∈ edits.map e.toEmbedding ↔ i ∈ edits := by simp
    simp only [movedWeight, mem, Equiv.symm_apply_apply, base]
    split_ifs <;> ring
  have heights := bidirectional_geometric_interval k b budget hk
    (edits.map e.toEmbedding) (by simpa using hc) (fun j => right (e.symm j))
    phase hp ell L u he hlo hhi hu
  simpa only [X, sum_eq, G, grid] using heights

open Collatz.Wave5.CycleForcingLatticeAndGluing (giantK giantS)
open Collatz.Wave6.CycleForcingSphereGluing (FirstBelow)

private def site (j : ℕ) := j*giantS/giantK

/-- Every move is an adjacent swap with an originally vacant slot. Distinct
endpoints ensure that all the swaps can be applied simultaneously. -/
def admissible (ms : List (ℕ × Bool)) : Prop :=
  (∀ z ∈ ms, 0 < z.1 ∧ z.1+1 < 60*giantK ∧ (if z.2 then site z.1+1 < site (z.1+1)
    else site (z.1-1)+1 < site z.1)) ∧
    (ms.flatMap fun z => [site z.1, if z.2 then site z.1+1 else site z.1-1]).Nodup

def longestMoves : List (ℕ × Bool) :=
  ([29,30,32,41,42,49,56,61,66,68,70,75,83,85,92,95,107] : List ℕ).map (·,true) ++
  ([35,36,40,52,55,64,65,72,74,77,79,88,89,91,98,100,101,103,105,106] : List ℕ).map (·,false)

def thousandMoves : List (ℕ × Bool) :=
  ([42,52,54,56,58,68,70,75,78,90,104] : List ℕ).map (·,true) ++
  ([18,30,33,35,36,40,45,47,60,62,64,67,72,77,84,93,95,103] : List ℕ).map (·,false)

def CheckedPrefix (x n tick value : ℕ) (ms : List (ℕ × Bool)) : Prop :=
  3105531192521262986938876367792943026032072394566930231 ≤ x ∧
  x ≤ 3105531192521262986938876440975910103507601931926457126 ∧
  ms.length ≤ 44 ∧ admissible ms ∧
  prescribedBits n ms = shortcutInputs n x ∧
  prescribedBits (n+1) ms ≠ shortcutInputs (n+1) x ∧
  FirstBelow (2^71) x tick ∧ Collatz.iter tick x = value

/-- The 171-bit survivor uses 37 swaps, including left swaps at ranks 35 and 36. -/
theorem longest_prefix_replay :
    CheckedPrefix 3105531192521262986938876439112411280817509164681944059
      171 935 1816932621147711533128 longestMoves := by
  unfold CheckedPrefix admissible
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,
    by decide +kernel,?_⟩
  exact floorTrace_sound (fuel := 935) (by decide +kernel)

/-- A second bounded integer follows its 165-bit word and stays above the
floor for more than a thousand ordinary ticks. -/
theorem thousand_tick_replay :
    CheckedPrefix 3105531192521262986938876409174687721480233188664957947
      165 1111 1557200776197898750412 thousandMoves := by
  unfold CheckedPrefix admissible
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,
    by decide +kernel,?_⟩
  exact floorTrace_sound (fuel := 1111) (by decide +kernel)

private def remote171 : List (ℕ × Bool) := ([
  2526150063839627957503464000,2608422932863380440978478000,
  2629510880303510084948022000,2632060005753670336858464000] : List ℕ).map (·,true)

private def remote165 : List (ℕ × Bool) := ([
  2496977042678049264615117000,2514588065103410079366627000,
  2605014335169951122863962000,2613752930290916997402633000] : List ℕ).map (·,true)

private def delta (m : ℕ) (z : ℕ × Bool) : ZMod m :=
  let p := site z.1
  let q := if z.2 then p+1 else p-1
  ((2:ZMod m)^q-2^p)*3^(60*giantK-1-z.1)

private def padded (active : List (ℕ × Bool)) : List (ℕ × Bool) :=
  active ++ ((((List.range 100).map (·+300)).filter fun j => site j+2 == site (j+1)).drop 4
    |>.take (52-active.length) |>.map (·,true))

open Collatz.Wave6.CycleForcingSphereGluing (IsMask InShiftedLattice bitValue centered_mask_iff
  centered_mask_norm)

/-- Centered affine lattice coordinates of the conditioned length-52 chart.
All active moves, including the four remote switches, precede the free inactive signs. -/
def Decoded (active : List (ℕ × Bool)) : Prop :=
  let m := norm45mod
  let chart := padded active
  let w := fun i : Fin 52 => ((delta m (chart[i.val]?.getD (0,true))).val : ℤ)
  let v := fun i : Fin 52 => 2*bitValue (decide (i.val<active.length))-1
  chart.length = 52 ∧ admissible chart ∧ active.length ≤ 44 ∧
  repeatedBlockFactor m = 0 ∧ (2:ZMod m)^(60*giantS) = 3^(60*giantK) ∧
  InShiftedLattice w 0 m 1 v 1 0 ∧ (∑ i, v i^2)+1=53

private theorem decoded_checks (active : List (ℕ × Bool))
    (len : (padded active).length = 52) (ok : admissible (padded active))
    (budget : active.length ≤ 44)
    (mask : IsMask (fun i : Fin 52 => ((delta norm45mod
      ((padded active)[i.val]?.getD (0,true))).val : ℤ))
      0 norm45mod (fun i => decide (i.val<active.length))) : Decoded active :=
  ⟨len,ok,budget,by decide +kernel,by decide +kernel,
    (centered_mask_iff _ _ _ 1 (by decide) _).mpr mask, centered_mask_norm _⟩

/-- Both projected integers have full seven-prime modular completions at squared norm 53. -/
theorem conditioned_sphere_points :
    Decoded (longestMoves++remote171) ∧ Decoded (thousandMoves++remote165) := by
  constructor <;> apply decoded_checks <;>
    first | unfold admissible; decide +kernel | unfold IsMask; decide +kernel | decide +kernel

/-- For the two completed words the determinant vanishes modulo 5 or 7. The
repetition factor kills any baseline offset, leaving a nonzero edited offset. -/
theorem residual_primes :
    (repeatedBlockFactor 5 = 0 ∧ (2:ZMod 5)^(60*giantS) = 3^(60*giantK) ∧
      ((longestMoves++remote171).map (delta 5)).sum = 2) ∧
    (repeatedBlockFactor 7 = 0 ∧ (2:ZMod 7)^(60*giantS) = 3^(60*giantK) ∧
      ((thousandMoves++remote165).map (delta 7)).sum = 6) := by decide +kernel

end Sphere

end Collatz.Wave9.CycleForcingThreePairGluing

#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Pairs.four_phase_contrasts
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Pairs.physical_triple
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Pairs.factor_coefficients
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Pairs.mixed_phase_rigidity
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Pairs.full_symbolic_period
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Pairs.physical_weight_injective
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Pairs.constant_gauge_quotient
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Pairs.physical_contrast_bound
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Pairs.flag_separation
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Pairs.binary_axes
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Pairs.adjacent_units
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Pairs.contrast_lattice
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Pairs.short_contrast_obstruction
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Pairs.three_symbols_unbalanced
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Pairs.primitive_chart
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Pairs.three_pair_transfer
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Pairs.three_component_coprime
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Pairs.every_valley_above
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Pairs.physical_quotient
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Cuts.ten_circuit_lift
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Cuts.ten_circuit_signature
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Sphere.unique_window_lift
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Sphere.signed_window_projection
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Sphere.unrestricted_geometric_projection
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Sphere.longest_prefix_replay
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Sphere.thousand_tick_replay
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Sphere.conditioned_sphere_points
#print axioms Collatz.Wave9.CycleForcingThreePairGluing.Sphere.residual_primes
